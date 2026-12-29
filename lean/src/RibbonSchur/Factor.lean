import RibbonSchur.Order
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}
variable {L s u w z : Nat}

variable {A B R W : Parts} {q j i : Nat}

def outer (m : Nat) (X : Cut) : Cut := fun i => X (m*i)

theorem ins_map (p : Nat → Nat) (a : Nat) (R : Parts) (f : Parts → Nat) :
    ins (p a) (R.map p) f=ins a R (fun w => f (w.map p)) := by
  induction R generalizing f with
  | nil => rfl
  | cons x t ih => exact congrArg (f (p a::p x::t.map p)+·) (ih (fun w => f (p x::w)))

theorem orbit_map (p : Nat → Nat) (R : Parts) (f : Parts → Nat) :
    orbit (R.map p) f = orbit R (fun w => f (w.map p)) := by
  induction R generalizing f with
  | nil => rfl
  | cons a t ih =>
    exact (ih (fun w => ins (p a) w f)).trans (orbit_congr t _ _ (fun w _ => ins_map p a w f))

theorem valid_scale (X : Cut) (m s : Nat) (R : Parts) :
    valid X (m*s) (R.map (m*·)) = valid (outer m X) s R := by
  induction R generalizing s with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons x t =>
      change bit (X (m*s+m*a))*valid X (m*s+m*a) ((x::t).map (m*·)) = _
      rw [← Nat.mul_add,ih]
      rfl

theorem tag_outer (X : Cut) (m q : Nat) (R : Parts) :
    tag (m*q) X (R.map (m*·)) = tag q (outer m X) R := by
  unfold tag
  rw [orbit_map]
  exact orbit_congr _ _ _ (fun w _ => valid_scale X m 0 w)

theorem outer_row (hm : 0<m) (hq : 0<q) (Y : Cut) (i : Nat) :
    row q i (outer m Y)=row (m*q) (m*i) Y := by
  have mq := Nat.mul_pos hm hq
  obtain ⟨z,hz⟩ := mod_spec i q hq
  have rem : m*i%(m*q)=m*(i%q) := mod_unique (q:=z)
    (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt i hq) hm)
    (by rw [mulAssoc,← Nat.mul_add,← hz])
  cases Nat.eq_zero_or_pos (i%q) with
  | inl e =>
    rw [row0 hq _ ((rem0 hq).mp e),row0 mq _ ((rem0 mq).mp (by rw [rem,e,Nat.mul_zero]))]
  | inr v =>
    have b : 0<bar q i := sub_pos0 (Nat.mod_lt _ hq)
    rw [row_mod (outer m Y) (small (Nat.mod_lt i hq)).symm,
      row_mod Y (rem.trans (small (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt i hq) hm)).symm),
      row_pair _ v b (bar_sum hq i),
      row_pair _ (Nat.mul_pos hm v) (Nat.mul_pos hm b) (by rw [← Nat.mul_add,bar_sum hq])]
    rfl

theorem outer_average (h : Tests (m*q) X Ys) (hm : 0<m) (hq : 0<q) :
    Tests q (outer m X) (Ys.map (outer m)) := by
  intro R pos eq len test
  have scale (R : Parts) (p : AllPos R) : AllPos (R.map (m*·)) ∧ sumL (R.map (m*·))=m*sumL R := by
    induction R with
    | nil => exact ⟨True.intro,rfl⟩
    | cons a t ih =>
      obtain ⟨pt,st⟩ := ih p.2
      exact ⟨⟨Nat.mul_pos hm p.1,pt⟩,(congrArg (m*a+·) st).trans (Nat.mul_add _ _ _).symm⟩
  obtain ⟨p,e⟩ := scale R pos
  exact mean_map (outer m) (fun Z => tag q Z R)
    (mean_transfer (h _ p (e.trans (congrArg (m*·) eq))
      (by rw [map_len];exact within_lift len (ndvd_mul_left q m))
      (tests_map (outer m) (m*·) (fun Z => tag_outer Z m q R)
        (fun Z i j => by rw [outer_row hm hq,outer_row hm hq]) (map_len _ _) test))
      (fun Z => tag_outer Z m q R))

def Inner (n m : Nat) (X Y : Cut) :=
  ∀ i, 0<i → i<n → ¬ m ∣ i → Y i=X (i%m)

theorem inner_of (hm : 0<m) (mn : m<n) (per : Q n X m m)
    (com : Common n X Ys m) (hy : Y ∈ X::Ys) : Inner n m X Y := by
  intro i hp hl off
  have z : H n Y i=H n X i := by
    cases hy with
    | head => rfl
    | tail _ h => exact fixed_of (fun u => off (com _ u)) h
  have e := z.trans (Q_eq hm hm (ndvd_refl _) per off (small (Nat.mod_lt i hm)).symm)
  have r := Nat.pos_of_ne_zero (off_rem hm off)
  have g : bit (Y i) = bit (X (i%m)) :=
    (Fst_in Y hp hl).symm.trans
      ((congrArg l e).trans (Fst_in X r (Nat.lt_trans (Nat.mod_lt _ hm) mn)))
  have inj (a b : Bool) : bit a=bit b → a=b := by cases a <;> cases b <;> decide
  exact inj _ _ g

-- Boundary n is always a permitted endpoint.
def terminal (n : Nat) (X : Cut) : Cut := fun i => if i=n then true else X i

theorem end_walk (X : Cut) (pos : AllPos R) (e : s+sumL R=n) :
    walk (terminal n X) s R=valid X s R := by
  induction R generalizing s with
  | nil => rfl
  | cons a t ih =>
    change s+(a+sumL t)=n at e
    rw [← Nat.add_assoc] at e
    cases t with
    | nil =>
      change s+a=n at e
      rw [walk,e]
      unfold terminal
      rw [ite_eq_left rfl]
      rfl
    | cons b t =>
      have v := Nat.add_lt_add_left (sum_pos_head pos.2) (s+a)
      rw [e,Nat.add_zero] at v
      rw [walk,ih pos.2 e]
      unfold terminal
      rw [ite_eq_right (Nat.ne_of_lt v)]
      rfl

theorem orbit_walk (X : Cut) (pos : AllPos R) (e : sumL R=n) :
    orbit R (walk (terminal n X) 0)=tag n X R :=
  orbit_congr R _ _ (fun _ p => end_walk X (pos_perm p pos)
    ((Nat.zero_add _).trans ((sum_perm p).symm.trans e)))

-- First return to a multiple of m. The last position does not use an inner bit.
def block (m : Nat) (X : Cut) (s : Nat) : Parts → Nat
  | [] => 0
  | a::R => if (s+a)%m=0 then atom R 1
            else bit (X ((s+a)%m)) * block m X (s+a) R

theorem block_dvd (hm : 0<m) (h : block m X s R≠0) : m ∣ s+sumL R := by
  induction R generalizing s with
  | nil => exact False.elim (h rfl)
  | cons a t ih =>
    change m ∣ s+(a+sumL t)
    rw [← Nat.add_assoc]
    rw [block] at h
    split at h
    · rename_i e
      cases t with
      | nil => exact (rem0 hm).mp e
      | cons _ _ => exact False.elim (h rfl)
    · apply ih
      intro u
      rw [u,Nat.mul_zero] at h
      exact h rfl

theorem weight_ok (hm : 0<m) (X : Cut) (R : Parts) (h : orbit R (block m X 0) ≠ 0) :
    R≠[] ∧ m ∣ sumL R := by
  refine ⟨fun e => h (by rw [e];rfl),?_⟩
  cases Nat.decEq (sumL R%m) 0 with
  | isTrue e => exact (rem0 hm).mp e
  | isFalse e =>
    apply False.elim
    apply h
    refine (orbit_congr R _ (fun _ => 0) ?_).trans (orbit_zero R)
    intro W p
    cases Nat.decEq (block m X 0 W) 0 with
    | isTrue u => exact u
    | isFalse u =>
      have v := block_dvd hm u
      rw [Nat.zero_add,← sum_perm p] at v
      exact False.elim (e ((rem0 hm).mpr v))

def after (n m : Nat) (Y : Cut) (j s : Nat) (A B : Parts) :=
  bit (terminal n Y (m*j+(s+sumL A))) * walk (terminal n Y) (m*j+(s+sumL A)) B

theorem chop_atom (R : Parts) (F : Both) :
    chop R (fun A B => atom A 1 * F A B)=F [] R := by
  cases R with
  | nil => exact Nat.one_mul _
  | cons a R =>
    rw [chop,show atom [] 1=1 from rfl,Nat.one_mul]
    have e : chop R (fun A B => atom (a::A) 1 * F (a::A) B)=0 :=
      (chop_congr R _ (fun _ _ => 0) (fun _ _ _ => Nat.zero_mul _)).trans (chop_zero _)
    rw [e,Nat.add_zero]

theorem block_step (X : Cut) (m s a : Nat) (R : Parts) (F : Both) :
    chop (a::R) (fun A B => block m X s A * F A B) =
      if (s+a)%m=0 then F [a] R
      else bit (X ((s+a)%m))*chop R (fun A B => block m X (s+a) A * F (a::A) B) := by
  rw [chop,show block m X s []=0 from rfl,Nat.zero_mul,Nat.zero_add]
  split
  · rename_i e
    refine Eq.trans ?_ (chop_atom R (fun A B => F (a::A) B))
    apply chop_congr
    intro A B _
    rw [block,ite_eq_left e]
  · rename_i e
    rw [← chop_mul]
    apply chop_congr
    intro A B _
    rw [block,ite_eq_right e,mulAssoc]

theorem first_visit (hm : 0<m) (mn : m ∣ n) (h : Inner n m X Y)
    (pos : AllPos R) (ne : R≠[]) (eq : m*j+(s+sumL R)=n) :
    walk (terminal n Y) (m*j+s) R =
      chop R (fun A B => block m X s A * after n m Y j s A B) := by
  induction R generalizing s with
  | nil => exact False.elim (ne rfl)
  | cons a R ih =>
    change m*j+(s+(a+sumL R))=n at eq
    rw [← Nat.add_assoc s,← Nat.add_assoc] at eq
    rw [walk,block_step X m s a R (after n m Y j s),Nat.add_assoc (m*j) s a]
    split
    · rfl
    · rename_i off
      have no : ¬m ∣ m*j+(s+a) := fun v => off ((rem0 hm).mpr (ndvd_add_cancel (ndvd_mul_right m j) v))
      have lt : m*j+(s+a)<n := Nat.lt_of_le_of_ne
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq eq)) (fun e => no (e.symm ▸ mn))
      have rne : R≠[] := by
        intro e
        subst R
        exact Nat.ne_of_lt lt eq
      have v : terminal n Y (m*j+(s+a)) = X ((s+a)%m) := by
        unfold terminal
        rw [ite_eq_right (Nat.ne_of_lt lt),h _ (off_pos no) lt no,rem_add hm _ (ndvd_mul_right _ _)]
      rw [v,ih pos.2 rne ((Nat.add_assoc _ _ _).symm.trans eq)]
      apply congrArg (bit (X ((s+a)%m))*·)
      apply chop_congr
      intro A B _
      unfold after
      change _ * (bit (terminal n Y (m*j+(s+a+sumL A))) * walk _ (m*j+(s+a+sumL A)) B) =
        _ * (bit (terminal n Y (m*j+(s+(a+sumL A)))) * walk _ (m*j+(s+(a+sumL A))) B)
      rw [Nat.add_assoc s]

def accum (m : Nat) (X : Cut) (k : Nat) (R : Parts) (f : Parts → Nat) :=
  rangeSum k (fun i => pack (block m X 0) m i R f)

theorem accum_nil (X : Cut) (m k : Nat) (f : Parts → Nat) :
    accum m X (k+1) [] f=f [] := by
  induction k with
  | zero => exact Nat.zero_add _
  | succ k ih =>
    unfold accum at *
    rw [rangeSum,ih]
    change f []+0*_=f []
    rw [Nat.zero_mul,Nat.add_zero]

theorem accum_step (X : Cut) (m k a : Nat) (R : Parts) (Z : Cut) (j : Nat) :
    accum m X (k+1) (a::R) (walk Z j) =
      chop (a::R) (fun A B => block m X 0 A *
        (bit (Z (j+sumL A/m))*accum m X k B (walk Z (j+sumL A/m)))) := by
  unfold accum
  rw [range_succ]
  change 0+rangeSum k (fun i => chop (a::R) (fun A B =>
    block m X 0 A * pack (block m X 0) m i B (fun W => walk Z j (sumL A/m::W)))) = _
  rw [Nat.zero_add,range_chop]
  apply chop_congr
  intro A B _
  rw [← range_mul,← range_mul]
  apply range_congr
  intro i _
  rw [← pack_scale _ m i B (bit (Z (j+sumL A/m))) (walk Z (j+sumL A/m))]
  rfl

theorem terminal_outer (hm : 0<m) (q : Nat) (Y : Cut) (j : Nat) :
    terminal q (outer m Y) j = terminal (m*q) Y (m*j) := by
  unfold terminal outer
  cases Nat.decEq j q with
  | isTrue e => rw [e,ite_eq_left rfl,ite_eq_left rfl]
  | isFalse e => rw [ite_eq_right e,ite_eq_right (fun p => e (Nat.eq_of_mul_eq_mul_left hm p))]

theorem pack_recover (hm : 0<m) (h : Inner (m*q) m X Y) (k : Nat) (hk : R.length<k)
    (pos : AllPos R) (eq : m*j+sumL R=m*q) :
    accum m X k R (walk (terminal q (outer m Y)) j)=walk (terminal (m*q) Y) (m*j) R := by
  induction k generalizing R j with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ k ih =>
    cases R with
    | nil => rw [accum_nil];rfl
    | cons a R =>
      have visit := first_visit (j:=j) (s:=0) hm (ndvd_mul_right _ _) h pos
        (by intro bad; cases bad) (by rw [Nat.zero_add]; exact eq)
      rw [Nat.add_zero] at visit
      rw [accum_step,visit]
      apply chop_congr
      intro A B e
      cases Nat.decEq (block m X 0 A) 0 with
      | isTrue z => rw [z,Nat.zero_mul,Nat.zero_mul]
      | isFalse z =>
        have pa : 0<A.length := by
          cases A with
          | nil => exact False.elim (z rfl)
          | cons _ _ => exact Nat.succ_pos _
        rw [e,append_len] at hk
        have lt : B.length<k := Nat.lt_of_lt_of_le
          (by have v := Nat.add_lt_add_right pa B.length; rw [Nat.zero_add] at v;exact v)
          (Nat.le_of_lt_succ hk)
        have dv := block_dvd hm z
        rw [Nat.zero_add] at dv
        have u : m*(j+sumL A/m)=m*j+sumL A := by rw [Nat.mul_add,mul_div_cancel_dvd hm dv]
        rw [e] at pos eq
        rw [sum_append,← Nat.add_assoc,← u] at eq
        rw [ih lt (pos_split A B pos).2 eq,terminal_outer hm,u]
        unfold after
        rw [Nat.zero_add]

theorem tag_blocks (hm : 0<m) (h : Inner (m*q) m X Y) (pos : AllPos R) (e : sumL R=m*q) :
    tag (m*q) Y R=rangeSum (R.length+1) (fun i =>
      groups (fun A => orbit A (block m X 0)) m i R (walk (terminal q (outer m Y)) 0)) := by
  let F := walk (terminal q (outer m Y)) 0
  rw [← orbit_walk Y pos e]
  have u : orbit R (walk (terminal (m*q) Y) 0)=
      orbit R (fun W => accum m X (R.length+1) W F) := by
    apply orbit_congr
    intro W p
    exact (pack_recover (j:=0) hm h _ (by rw [← length_perm p];exact Nat.lt_succ_self _)
      (pos_perm p pos) (by rw [Nat.mul_zero,Nat.zero_add,← sum_perm p,e])).symm
  rw [u]
  unfold accum
  rw [orbit_range]
  apply range_congr
  intro i _
  exact orbit_pack _ _ _ _ _

theorem outer_congr (hm : 0<m) (X Y Z : Cut) (hy : Inner (m*q) m X Y)
    (hz : Inner (m*q) m X Z) (eq : EquivAt q (outer m Y) (outer m Z)) :
    EquivAt (m*q) Y Z := by
  intro R pos e
  rw [tag_blocks hm hz pos e,tag_blocks hm hy pos e]
  apply range_congr
  intro i _
  apply group_lift _ _ hm (weight_ok hm X) i q R _ _ pos e
  intro W p h
  rw [orbit_walk _ p h,orbit_walk _ p h]
  exact eq _ p h
end RibbonSchur
