import RibbonSharp.Exact
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSharp
open RibbonSchur RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n k m D i a b q r s : Nat} {X Y : Cut} {R : List Nat} {f : Nat → Nat}

def top (a b : Nat) : Nat := if a≤b then b else a
theorem top_le : top a b≤m ↔ a≤m ∧ b≤m := by
  unfold top
  cases Nat.decLe a b with
  | isTrue l => rw [ite_eq_left l]; exact ⟨fun v => ⟨Nat.le_trans l v,v⟩,fun v => v.2⟩
  | isFalse l =>
    rw [ite_eq_right l]
    exact ⟨fun v => ⟨v,Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge l)) v⟩,fun v => v.1⟩

-- maximum of f 0, ..., f (k-1)
def peak (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => top (peak f k) (f k)
theorem peak_le (k : Nat) : peak f k≤m ↔ ∀ x, x<k → f x≤m := by
  induction k with
  | zero => exact ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h),fun _ => Nat.zero_le _⟩
  | succ k ih =>
    refine ⟨fun h x l => ?_,fun h => top_le.mpr ⟨ih.mpr (fun x l => h x (Nat.lt_succ_of_lt l)),h k (Nat.lt_succ_self k)⟩⟩
    obtain ⟨u,v⟩ := top_le.mp h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with
    | inl w => exact ih.mp u x w
    | inr w => rw [w]; exact v

-- Length plus one of the longest admissible list of quotients r1,...,ri with
-- m = r1 ... ri s and 3<=s; zero when there is none.
def climb : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | t+1, q, m => top (if 3≤m then 1 else 0) (peak (fun r =>
      if 2≤r ∧ ¬(q=2 ∧ r=2) ∧ r*(m/r)=m ∧ 0<climb t r (m/r) then climb t r (m/r)+1 else 0) (m+1))

-- the depth: B n = max {3} ∪ {i+4 : Adm n i}
def B (n : Nat) : Nat := top 3 (peak (fun e =>
  if 4≤e ∧ e*(n/e)=n ∧ 0<climb n (if e=4 then 2 else e) (n/e) then climb n (if e=4 then 2 else e) (n/e)+3 else 0) (n+1))

theorem climb_le (t : Nat) (q m : Nat) (hm : 0<m) (l : m≤t) :
    climb t q m≤D ↔ ∀ R s, Good q R → 3≤s → m=prod R*s → R.length+1≤D := by
  induction t generalizing q m D with
  | zero => exact False.elim (Nat.not_lt_of_ge l hm)
  | succ t ih =>
    have back {t' q' m' : Nat} (ih : ∀ {D}, climb t' q' m'≤D ↔ ∀ R s, Good q' R → 3≤s → m'=prod R*s → R.length+1≤D)
        (p : climb t' q' m'=0) (R : List Nat) (s : Nat) (g : Good q' R) (hs : 3≤s) (e : m'=prod R*s) : False :=
      Nat.not_succ_le_zero _ ((ih (D:=0)).mp (Nat.le_of_eq p) R s g hs e)
    rw [climb]
    refine top_le.trans ?_
    constructor
    · rintro ⟨u,v'⟩ R s g hs e
      have v := (peak_le _).mp v'
      cases R with
      | nil =>
        rw [prod,Nat.one_mul] at e
        rw [ite_eq_left (e ▸ hs)] at u
        exact u
      | cons r R =>
        rw [prod,mulAssoc] at e
        have rp : 0<r := Nat.lt_of_lt_of_le (Nat.succ_pos 1) g.1
        have mr : m/r=prod R*s := by rw [e]; exact mul_div_self _ rp
        have mp : 0<m/r := by rw [mr]; exact npos_of_mul_pos_right (e ▸ hm)
        have eq : r*(m/r)=m := by rw [mr]; exact e.symm
        have lt : m/r<m := by
          have w := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) g.1) mp
          rw [Nat.one_mul,eq] at w; exact w
        have lm : m/r≤t := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt l)
        have rm : r≤m := by
          have w := Nat.mul_le_mul_left r mp
          rw [Nat.mul_one,eq] at w; exact w
        have c : 0<climb t r (m/r) := Nat.pos_of_ne_zero (fun z => back (fun {D} => ih (D:=D) r (m/r) mp lm) z R s g.2.2 hs mr)
        have w := v r (Nat.lt_succ_of_le rm)
        rw [ite_eq_left ⟨g.1,g.2.1,eq,c⟩] at w
        cases D with
        | zero => exact False.elim (Nat.not_succ_le_zero _ w)
        | succ D => exact Nat.succ_le_succ ((ih (D:=D) r (m/r) mp lm).mp (Nat.le_of_succ_le_succ w) R s g.2.2 hs mr)
    · intro h
      constructor
      · split
        · rename_i u; exact h [] m True.intro u (Nat.one_mul m).symm
        · exact Nat.zero_le _
      · refine (peak_le _).mpr (fun r _ => ?_)
        split
        · rename_i u
          obtain ⟨r2,no,eq,c⟩ := u
          have rp : 0<r := Nat.lt_of_lt_of_le (Nat.succ_pos 1) r2
          have mp : 0<m/r := npos_of_mul_pos_right (eq ▸ hm)
          have lt : m/r<m := by
            have w := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) r2) mp
            rw [Nat.one_mul,eq] at w; exact w
          have lm : m/r≤t := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt l)
          have key (R : List Nat) (s : Nat) (g : Good r R) (hs : 3≤s) (e : m/r=prod R*s) : R.length+1+1≤D :=
            h (r::R) s ⟨r2,no,g⟩ hs (by rw [prod,mulAssoc,← e]; exact eq.symm)
          cases D with
          | succ D =>
            exact Nat.succ_le_succ ((ih (D:=D) r (m/r) mp lm).mpr (fun R s g hs e => Nat.le_of_succ_le_succ (key R s g hs e)))
          | zero =>
            have z := (ih (D:=0) r (m/r) mp lm).mpr (fun R s g hs e => False.elim (Nat.not_succ_le_zero _ (key R s g hs e)))
            exact False.elim (Nat.not_lt_of_ge z c)
        · exact Nat.zero_le _

-- B n is the least depth covering the chains.
theorem covers_iff (hn : 0<n) : Covers n D ↔ B n≤D := by
  unfold B
  refine Iff.trans ?_ top_le.symm
  constructor
  · rintro ⟨h3,h⟩
    refine ⟨h3,(peak_le _).mpr (fun e _ => ?_)⟩
    by_cases u : 4≤e ∧ e*(n/e)=n ∧ 0<climb n (if e=4 then 2 else e) (n/e)
    · rw [ite_eq_left u]
      obtain ⟨e4,eq,_⟩ := u
      have mp : 0<n/e := npos_of_mul_pos_right (eq ▸ hn)
      have ln : n/e≤n := by
        have w := Nat.mul_le_mul_right (n/e) (Nat.lt_of_lt_of_le (Nat.succ_pos 3) e4)
        rw [Nat.one_mul,eq] at w; exact w
      obtain ⟨d,rfl⟩ := Nat.le.dest h3
      rw [Nat.add_comm 3 d]
      apply Nat.add_le_add_right
      apply (climb_le n _ _ mp ln).mpr
      intro R s g hs m
      have w := h R.length ⟨e,s,R,e4,hs,rfl,g,by rw [mulAssoc,← m]; exact eq.symm⟩
      rw [Nat.add_comm 3 d] at w
      exact Nat.le_of_not_lt (fun v => Nat.not_lt_of_ge w (Nat.add_lt_add_right v 3))
    · rw [ite_eq_right u]; exact Nat.zero_le _
  · rintro ⟨h3,h'⟩
    have h := (peak_le _).mp h'
    refine ⟨h3,fun i a => ?_⟩
    obtain ⟨e,s,R,e4,hs,l,g,m⟩ := a
    rw [mulAssoc] at m
    have ep : 0<e := Nat.lt_of_lt_of_le (Nat.succ_pos 3) e4
    have q : n/e=prod R*s := by rw [m]; exact mul_div_self _ ep
    have mp : 0<n/e := by rw [q]; exact npos_of_mul_pos_right (m ▸ hn)
    have eq : e*(n/e)=n := by rw [q]; exact m.symm
    have ln : n/e≤n := by
      have w := Nat.mul_le_mul_right (n/e) ep
      rw [Nat.one_mul,eq] at w; exact w
    have en : e≤n := by
      have w := Nat.mul_le_mul_left e mp
      rw [Nat.mul_one,eq] at w; exact w
    have big := (climb_le (D:=climb n (if e=4 then 2 else e) (n/e)) n _ _ mp ln).mp (Nat.le_refl _) R s g hs q
    have w := h e (Nat.lt_succ_of_le en)
    rw [ite_eq_left ⟨e4,eq,Nat.lt_of_lt_of_le (Nat.succ_pos _) big⟩] at w
    rw [← l]
    exact Nat.le_trans (Nat.add_le_add_right big 3) w

-- d_sep(n) = B(n) for n>=5.
theorem separation_depth (h : 5≤n) : Separates n D ↔ B n≤D :=
  (exact_separation h).trans (covers_iff (Nat.lt_of_lt_of_le (Nat.succ_pos 4) h))
-- d_exp(n) = B(n) for n>=3 with this normalisation (B 3 = B 4 = 3 here).
theorem exposure_depth (h : 3≤n) : Exposes n D ↔ B n≤D :=
  (exact_exposure h).trans (covers_iff (Nat.lt_of_lt_of_le (Nat.succ_pos 2) h))

theorem flips (n : Nat) (Y : Cut) (e : ∀ a, 0<a → a<n → Y a=X a) (hn : 0<n) : EqualCounts n X Y := fun R p q => by
  have v := tag_inside hn e R p q
  rw [tag_eq_count,tag_eq_count] at v
  exact Nat.eq_of_mul_eq_mul_left (mult_pos _) v
theorem flips' (n : Nat) (Y : Cut) (e : ∀ a b, a+b=n → 0<a → 0<b → Y a=X b) (hn : 0<n) : EqualCounts n X Y := fun R p q => by
  have v := tag_reflect hn e R p q
  rw [tag_eq_count,tag_eq_count] at v
  exact Nat.eq_of_mul_eq_mul_left (mult_pos _) v

theorem pair_bits (x y u v : Bool) (h : bit x+bit y=bit u+bit v) : (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  revert h; cases x <;> cases y <;> cases u <;> cases v <;> decide

theorem pair_read (m : ∀ L, AllPos L → sumL L=n → L.length≤2 → count Y L=count X L) (pa : 0<a) (pb : 0<b)
    (e : a+b=n) : bit (Y a)+bit (Y b)=bit (X a)+bit (X b) := by
  have c := m [a,b] ⟨pa,pb,True.intro⟩ ((congrArg (a+·) (Nat.add_zero b)).trans e) (Nat.le_refl 2)
  have t : tag n Y [a,b]=tag n X [a,b] := by rw [tag_eq_count,tag_eq_count,c]
  rw [tag_pair,tag_pair] at t
  exact t

theorem two_small (D : Nat) (hn : 2≤n) (s : Separates n D) : 2≤D := by
  apply Nat.lt_of_not_ge
  intro l
  obtain ⟨m,e⟩ := Nat.le.dest hn
  rw [Nat.add_comm] at e
  subst n
  have pos : AllPos [1,m+1] := ⟨Nat.succ_pos 0,Nat.succ_pos _,True.intro⟩
  have sum : sumL [1,m+1]=m+2 := (congrArg (1+·) (Nat.add_zero _)).trans (Nat.add_comm _ _)
  have u := s none' one' (by
    intro L p e b
    cases L with
    | nil => exact Nat.noConfusion e
    | cons a t =>
      cases t with
      | nil => rfl
      | cons c t => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_trans b l)))) _ pos sum
  have w : tag (m+2) one' [1,m+1]=tag (m+2) none' [1,m+1] := by rw [tag_eq_count,tag_eq_count,u]
  rw [tag_pair,tag_pair] at w
  change 1+_=0 at w
  rw [Nat.add_comm] at w
  exact Nat.noConfusion w

-- The two exceptional weights: two parts separate although exposure needs three.
theorem separation_three : Separates 3 D ↔ 2≤D := by
  refine ⟨two_small D (Nat.le_succ 2),fun l X Y m => ?_⟩
  have r := pair_read (fun L p e b => m L p e (Nat.le_trans b l)) (a:=1) (b:=2) (Nat.succ_pos 0) (Nat.succ_pos 1) rfl
  cases pair_bits _ _ _ _ r with
  | inl e =>
    apply flips 3 Y _ (Nat.succ_pos 2)
    intro a pa la
    rcases below la with u | u
    · rw [u]; exact e.2
    · rcases below u with u | u
      · rw [u]; exact e.1
      · exact False.elim (Nat.not_lt_of_ge pa u)
  | inr e =>
    apply flips' 3 Y _ (Nat.succ_pos 2)
    intro a b v pa pb
    have la : a<3 := by rw [← v]; exact Nat.lt_add_of_pos_right pb
    rcases below la with u | u
    · rw [u] at v ⊢; rw [show b=1 from cancel (a:=2) v]; exact e.2
    · rcases below u with u | u
      · rw [u] at v ⊢; rw [show b=2 from cancel (a:=1) v]; exact e.1
      · exact False.elim (Nat.not_lt_of_ge pa u)

theorem separation_four : Separates 4 D ↔ 2≤D := by
  refine ⟨two_small D (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)),fun l X Y m => ?_⟩
  have m' := fun L p e b => m L p e (Nat.le_trans b l)
  have r := pair_read m' (a:=1) (b:=3) (Nat.succ_pos 0) (Nat.succ_pos 2) rfl
  have c : Y 2=X 2 := by
    have r := pair_read m' (a:=2) (b:=2) (Nat.succ_pos 1) (Nat.succ_pos 1) rfl
    exact (pair_bits _ _ _ _ r).elim And.left And.left
  cases pair_bits _ _ _ _ r with
  | inl e =>
    apply flips 4 Y _ (Nat.succ_pos 3)
    intro a pa la
    rcases below la with u | u
    · rw [u]; exact e.2
    · rcases below u with u | u
      · rw [u]; exact c
      · rcases below u with u | u
        · rw [u]; exact e.1
        · exact False.elim (Nat.not_lt_of_ge pa u)
  | inr e =>
    apply flips' 4 Y _ (Nat.succ_pos 3)
    intro a b v pa pb
    have la : a<4 := by rw [← v]; exact Nat.lt_add_of_pos_right pb
    rcases below la with u | u
    · rw [u] at v ⊢; rw [show b=1 from cancel (a:=3) v]; exact e.2
    · rcases below u with u | u
      · rw [u] at v ⊢; rw [show b=2 from cancel (a:=2) v]; exact c
      · rcases below u with u | u
        · rw [u] at v ⊢; rw [show b=3 from cancel (a:=1) v]; exact e.1
        · exact False.elim (Nat.not_lt_of_ge pa u)

-- sample values computed by the kernel
theorem values : B 3=3 ∧ B 4=3 ∧ B 5=3 ∧ B 12=4 ∧ B 15=4 ∧ B 24=4 ∧ B 30=5 ∧ B 36=5 ∧ B 72=6 ∧ B 180=7 := by
  decide +kernel
end RibbonSharp
