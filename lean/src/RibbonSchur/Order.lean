import RibbonSchur.Descent
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}
variable {L s u w z : Nat}

variable {A B R W : Parts}

-- splitSum assigns each label to one of two piles, preserving input order.
-- chop cuts an already ordered word at one of its gaps, endpoints allowed.
def splitSum : Parts → Both → Nat
  | [], F => F [] []
  | x::t, F => splitSum t (fun A B => F (x::A) B + F A (x::B))

def chop : Parts → Both → Nat
  | [], F => F [] []
  | x::t, F => F [] (x::t) + chop t (fun A B => F (x::A) B)

theorem split_congr (R : Parts) (F J : Both) (h : ∀ A B, R.Perm (A++B) → F A B=J A B) :
    splitSum R F=splitSum R J := by
  induction R generalizing F J with
  | nil => exact h _ _ .nil
  | cons x t ih =>
    rw [splitSum,splitSum]
    apply ih
    intro A B p
    rw [h _ _ (p.cons x),h _ _ ((p.cons x).trans (middle _ _ _))]

theorem split_add (R : Parts) (F J : Both) :
    splitSum R (fun A B => F A B+J A B)=splitSum R F+splitSum R J := by
  induction R generalizing F J with
  | nil => rfl
  | cons x t ih =>
    rw [splitSum,splitSum,splitSum,← ih]
    exact split_congr _ _ _ (fun _ _ _ => quad _ _ _ _)

theorem split_mul (R : Parts) (c : Nat) (F : Both) :
    splitSum R (fun A B => c*F A B)=c*splitSum R F := by
  induction R generalizing F with
  | nil => rfl
  | cons x t ih =>
    rw [splitSum,splitSum,← ih]
    exact split_congr _ _ _ (fun _ _ _ => (Nat.mul_add _ _ _).symm)

theorem chop_congr (R : Parts) (F J : Both) (h : ∀ A B, R=A++B → F A B=J A B) :
    chop R F=chop R J := by
  induction R generalizing F J with
  | nil => exact h _ _ rfl
  | cons x t ih =>
    rw [chop,chop,h [] _ rfl]
    exact congrArg (J [] (x::t)+·) (ih _ _ (fun A B p => h _ _ (congrArg (x::·) p)))

theorem chop_add (R : Parts) (F J : Both) :
    chop R (fun A B => F A B+J A B)=chop R F+chop R J := by
  induction R generalizing F J with
  | nil => rfl
  | cons x t ih =>
    rw [chop,chop,chop,ih (fun A B => F (x::A) B) (fun A B => J (x::A) B),quad]

theorem chop_mul (R : Parts) (c : Nat) (F : Both) :
    chop R (fun A B => c*F A B)=c*chop R F := by
  induction R generalizing F with
  | nil => rfl
  | cons x t ih =>
    rw [chop,chop,ih (fun A B => F (x::A) B),Nat.mul_add]

theorem chop_zero (R : Parts) : chop R (fun _ _ => 0)=0 := by
  induction R with
  | nil => rfl
  | cons _ _ ih => rw [chop,Nat.zero_add,ih]

theorem ins_chop (x : Nat) (R : Parts) (F : Both) :
    ins x R (fun v => chop v F)=chop R (put x F) := by
  induction R generalizing F with
  | nil => exact Nat.add_comm _ _
  | cons a t ih =>
    let G := fun A B => F (a::A) B
    change (F [] (x::a::t)+chop (a::t) (fun A B => F (x::A) B))+
      ins x t (fun w => F [] (a::w)+chop w G)=
      (F [x] (a::t)+(F [] (x::a::t)+ins x t (fun w => F [] (a::w))))+
      chop t (fun A B => (F (x::a::A) B+ins x A (fun W => G W B))+ins x B (G A))
    rw [chop,ins_add x t (fun w => F [] (a::w)) (fun w => chop w G),ih]
    have e : chop t (fun A B => (F (x::a::A) B+ins x A (fun W => G W B))+ins x B (G A)) =
        chop t (fun A B => F (x::a::A) B)+chop t (put x G) := by
      rw [← chop_add]
      exact chop_congr _ _ _ (fun _ _ _ => Nat.add_assoc _ _ _)
    rw [e]
    have alg (u v w l r : Nat) : u+(v+w)+(l+r)=v+(u+l)+(w+r) := by
      rw [Nat.add_left_comm u v,← Nat.add_assoc v u,← Nat.add_assoc v u,quad]
    exact alg _ _ _ _ _

theorem orbit_chop (R : Parts) (F : Both) :
    orbit R (fun L => chop L F)=two R F := by
  induction R generalizing F with
  | nil => rfl
  | cons a t ih =>
    exact (orbit_congr t _ _ (fun L _ => ins_chop a L F)).trans (ih (put a F))

theorem ins_orbit (x : Nat) (A B : Parts) (F : Both) :
    ins x A (fun W => orbit B (F W))=orbit B (fun V => ins x A (fun W => F W V)) := by
  induction A generalizing F with
  | nil => rfl
  | cons y t ih =>
    rw [ins, ih (fun W V => F (y::W) V)]
    exact (orbit_add B (F (x::y::t)) (fun V => ins x t (fun W => F (y::W) V))).symm

theorem two_split (R : Parts) (F : Both) :
    two R F = splitSum R (fun A B => orbit A (fun W => orbit B (F W))) := by
  induction R generalizing F with
  | nil => rfl
  | cons a t ih =>
    rw [two,ih,splitSum]
    apply split_congr
    intro A B _
    rw [orbit,← orbit_add]
    apply orbit_congr
    intro W _
    unfold put
    rw [orbit_add,ins_orbit a W B F];rfl

abbrev Three := Parts → Parts → Parts → Nat
def triple (R : Parts) (F : Three) :=
  splitSum R (fun A T => splitSum T (F A))

theorem triple_congr (R : Parts) (F J : Three)
    (h : ∀ A B C, F A B C=J A B C) : triple R F=triple R J :=
  split_congr _ _ _ (fun A _ _ => split_congr _ _ _ (fun B C _ => h A B C))

theorem triple_cons (x : Nat) (R : Parts) (F : Three) :
    triple (x::R) F=triple R (fun A B C => F (x::A) B C + (F A (x::B) C + F A B (x::C))) := by
  unfold triple
  rw [splitSum]
  apply split_congr
  intro A T _
  rw [split_add];rfl

theorem triple_swap (R : Parts) (F : Three) :
    triple R F=triple R (fun A B C => F B A C) := by
  induction R generalizing F with
  | nil => rfl
  | cons a t ih =>
    rw [triple_cons,triple_cons,ih]
    exact triple_congr _ _ _ (fun _ _ _ => Nat.add_left_comm _ _ _)

def atom (R : Parts) (v : Nat) : Nat := match R with
  | [] => v
  | _::_ => 0

def groups (w : Parts → Nat) (m : Nat) : Nat → Parts → (Parts → Nat) → Nat
  | 0, R, f => atom R (f [])
  | k+1, R, f => splitSum R (fun A B =>
      w A * groups w m k B (fun W => f (sumL A/m::W)))

def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fact k

theorem fact_pos (k : Nat) : 0<fact k := by
  induction k with
  | zero => exact Nat.succ_pos _
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) ih

variable (wt : Parts → Nat) (m : Nat)

theorem groups_add (k : Nat) (R : Parts) (f g : Parts → Nat) :
    groups wt m k R (fun W => f W+g W)=groups wt m k R f+groups wt m k R g := by
  induction k generalizing R f g with
  | zero => cases R <;> rfl
  | succ k ih =>
    rw [groups,groups,groups,← split_add]
    apply split_congr
    intro A B _
    rw [ih B (fun W => f (sumL A/m::W)) (fun W => g (sumL A/m::W)),Nat.mul_add]

theorem mul_left (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [← mulAssoc,← mulAssoc,Nat.mul_comm a b]

theorem triple_weight (R : Parts) (F : Three) :
    splitSum R (fun A T => wt A * splitSum T (fun B C => wt B * F A B C)) =
    splitSum R (fun B T => wt B * splitSum T (fun A C => wt A * F A B C)) := by
  let J := fun A B C => wt A*(wt B*F A B C)
  refine Eq.trans ?_ ((triple_swap R J).trans ?_)
  · exact split_congr _ _ _ (fun A T _ => (split_mul T (wt A) (fun B C => wt B * F A B C)).symm)
  · apply split_congr
    intro B T _
    rw [← split_mul]
    exact split_congr _ _ _ (fun A C _ => mul_left _ _ _)

-- Mark one of the k+1 blocks. Exchanging two whole labelled blocks
-- preserves the product of their inner weights.
theorem insert_block (k : Nat) (R : Parts) (f : Parts → Nat) :
    splitSum R (fun A B => wt A * groups wt m k B (fun W => ins (sumL A/m) W f)) =
      (k+1)*groups wt m (k+1) R f := by
  induction k generalizing R f with
  | zero => rw [Nat.one_mul];rfl
  | succ k ih =>
    let G := fun A B C => groups wt m k C (fun W => ins (sumL A/m) W (fun v => f (sumL B/m::v)))
    have h : splitSum R (fun A B => wt A * groups wt m (k+1) B (fun W => ins (sumL A/m) W f)) =
        groups wt m (k+1+1) R f+
          splitSum R (fun A T => wt A*splitSum T (fun B C => wt B * G A B C)) := by
      rw [groups.eq_2 wt m R f (k+1),← split_add]
      apply split_congr
      intro A T _
      rw [← Nat.mul_add,groups,groups,← split_add]
      apply congrArg (wt A * ·)
      apply split_congr
      intro B C _
      unfold G
      rw [← Nat.mul_add,← groups_add]
      rfl
    rw [h,triple_weight, Nat.succ_mul (k+1),Nat.add_comm ((k+1)*_)]
    apply congrArg (groups wt m (k+1+1) R f + ·)
    rw [groups.eq_2 wt m R f (k+1),← split_mul]
    apply split_congr
    intro B T _
    exact (congrArg (wt B * ·) (ih T (fun v => f (sumL B/m::v)))).trans (mul_left _ _ _)

theorem groups_symm (k : Nat) (R : Parts) (f : Parts → Nat) :
    groups wt m k R (fun W => orbit W f)=fact k * groups wt m k R f := by
  induction k generalizing R f with
  | zero => rw [fact,Nat.one_mul];rfl
  | succ k ih =>
    rw [groups,fact,Nat.mul_comm (k+1),mulAssoc,← insert_block,← split_mul]
    apply split_congr
    intro A B _
    exact (congrArg (wt A * ·) (ih B (fun v => ins (sumL A/m) v f))).trans (mul_left _ _ _)

theorem sum_pos_head (h : AllPos (a::R)) : 0<sumL (a::R) :=
  Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _)

theorem pos_split (A B : Parts) (h : AllPos (A++B)) : AllPos A ∧ AllPos B := by
  induction A with
  | nil => exact ⟨True.intro,h⟩
  | cons a t ih =>
    obtain ⟨p,q⟩ := ih h.2
    exact ⟨⟨h.1,p⟩,q⟩

theorem groups_congr (hm : 0<m) (ok : ∀ A, wt A≠0 → A≠[] ∧ m ∣ sumL A)
    (k q : Nat) (R : Parts) (f g : Parts → Nat) (pos : AllPos R) (e : sumL R=m*q)
    (h : ∀ W, AllPos W → sumL W=q → f W=g W) :
    groups wt m k R f=groups wt m k R g := by
  induction k generalizing R f g q with
  | zero =>
    cases R with
    | nil =>
      have z : q=0 := Nat.eq_of_mul_eq_mul_left hm e.symm
      exact h _ True.intro z.symm
    | cons _ _ => rfl
  | succ k ih =>
    rw [groups,groups]
    apply split_congr
    intro A B hp
    cases Nat.decEq (wt A) 0 with
    | isTrue z => rw [z,Nat.zero_mul,Nat.zero_mul]
    | isFalse z =>
      obtain ⟨ne,dv⟩ := ok A z
      have eq := (sum_perm hp).symm.trans e
      rw [sum_append] at eq
      have db := ndvd_add_cancel dv (show m ∣ sumL A + sumL B from ⟨q,eq⟩)
      have u : sumL A/m+sumL B/m=q :=
        Nat.eq_of_mul_eq_mul_left hm (by rw [Nat.mul_add,mul_div_cancel_dvd hm dv,mul_div_cancel_dvd hm db,eq])
      obtain ⟨pa,pb⟩ := pos_split A B (pos_perm hp pos)
      have v : 0<sumL A/m := by
        apply npos_of_mul_pos_right (a:=m)
        rw [mul_div_cancel_dvd hm dv]
        cases A with
        | nil => exact False.elim (ne rfl)
        | cons _ _ => exact sum_pos_head pa
      apply congrArg (wt A * ·)
      exact ih _ B _ _ pb (mul_div_cancel_dvd hm db).symm (fun W p s =>
        h _ ⟨v,p⟩ ((congrArg (sumL A/m+·) s).trans u))

theorem group_lift (hm : 0<m) (ok : ∀ A, wt A≠0 → A≠[] ∧ m ∣ sumL A)
    (k q : Nat) (R : Parts) (f g : Parts → Nat) (pos : AllPos R) (e : sumL R=m*q)
    (h : ∀ W, AllPos W → sumL W=q → orbit W f=orbit W g) :
    groups wt m k R f=groups wt m k R g := by
  apply Nat.eq_of_mul_eq_mul_left (fact_pos k)
  rw [← groups_symm,← groups_symm]
  exact groups_congr wt m hm ok k q R _ _ pos e h

theorem orbit_scale (R : Parts) (c : Nat) (f : Parts → Nat) :
    orbit R (fun W => c*f W)=c*orbit R f := by
  induction R generalizing f with
  | nil => rfl
  | cons a t ih => exact (orbit_congr t _ _ (fun W _ => ins_mul a W c f)).trans (ih _)

theorem orbit_scale_r (R : Parts) (c : Nat) (f : Parts → Nat) :
    orbit R (fun W => f W*c)=orbit R f*c := by
  exact (orbit_congr R _ _ (fun W _ => Nat.mul_comm (f W) c)).trans
    ((orbit_scale R c f).trans (Nat.mul_comm _ _))

def pack : Nat → Parts → (Parts → Nat) → Nat
  | 0, R, f => atom R (f [])
  | k+1, R, f => chop R (fun A B =>
      wt A * pack k B (fun W => f (sumL A/m::W)))

theorem orbit_atom (R : Parts) (v : Nat) : orbit R (fun W => atom W v)=atom R v := by
  cases R with
  | nil => rfl
  | cons a t =>
    refine (orbit_congr _ _ (fun _ => 0) ?_).trans (orbit_zero _)
    intro W p
    cases W with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.succ_pos _) (length_perm p))
    | cons _ _ => rfl

theorem orbit_pack (k : Nat) (R : Parts) (f : Parts → Nat) :
    orbit R (fun W => pack wt m k W f)=groups (fun A => orbit A wt) m k R f := by
  induction k generalizing R f with
  | zero => exact orbit_atom R (f [])
  | succ k ih =>
    let F := fun A B => wt A * pack wt m k B (fun W => f (sumL A/m::W))
    refine ((orbit_chop R F).trans (two_split R F)).trans ?_
    rw [groups]
    apply split_congr
    intro A B _
    rw [← ih B,← orbit_scale_r A _ wt]
    apply orbit_congr
    intro W p
    unfold F
    rw [sum_perm p,orbit_scale]

theorem pack_scale (k : Nat) (R : Parts) (c : Nat) (f : Parts → Nat) :
    pack wt m k R (fun U => c*f U)=c*pack wt m k R f := by
  induction k generalizing R f with
  | zero => cases R with
    | nil => rfl
    | cons _ _ => exact (Nat.mul_zero _).symm
  | succ k ih =>
    rw [pack,pack,← chop_mul]
    apply chop_congr
    intro A B _
    rw [ih B (fun W => f (sumL A/m::W)),mul_left]

theorem range_succ (k : Nat) (f : Nat → Nat) :
    rangeSum (k+1) f=f 0+rangeSum k (fun i => f (i+1)) := by
  induction k with
  | zero => exact Nat.zero_add _
  | succ k ih => rw [rangeSum,ih,rangeSum.eq_2 (fun i => f (i+1)) k,Nat.add_assoc]

theorem range_chop (k : Nat) (L : Parts) (F : Nat → Both) :
    rangeSum k (fun i => chop L (F i)) = chop L (fun A B => rangeSum k (fun i => F i A B)) := by
  induction k with
  | zero => exact (chop_zero L).symm
  | succ k ih =>
    rw [rangeSum,ih,← chop_add]
    rfl
end RibbonSchur
