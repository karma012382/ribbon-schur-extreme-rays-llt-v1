import RibbonSchur.Main
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSharp
open RibbonSchur RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n k m s a j M : Nat} {X Y Z : Cut} {W R : Parts} {c : Nat → Nat} {N : Nat → Bool}

-- Remove from X every cut whose colour lies in N.
def rub (c : Nat → Nat) (N : Nat → Bool) (X : Cut) : Cut := fun x => if N (c x) then false else X x
def only (k : Nat) : Nat → Bool := fun j => decide (j=k)

-- Colours of the proper partial sums of a word.
def seen (c : Nat → Nat) (s : Nat) : Parts → Parts
  | [] => []
  | [_] => []
  | x::y::t => c (s+x) :: seen c (s+x) (y::t)

def meets (c : Nat → Nat) (W : Parts) (k : Nat) : Nat := if 0<occ k (seen c 0 W) then 1 else 0
-- one if colours 0,...,m-1 all occur, zero otherwise
def allMet (c : Nat → Nat) (W : Parts) : Nat → Nat
  | 0 => 1
  | m+1 => allMet c W m * meets c W m

theorem bit_rub (k : Nat) (x : Nat) :
    bit (rub c (only k) X x)=if k=c x then 0 else bit (X x) := by
  unfold rub only
  cases Nat.decEq k (c x) with
  | isTrue e => rw [ite_eq_left e,ite_eq_left (decide_eq_true e.symm)]; rfl
  | isFalse e => rw [ite_eq_right e,ite_eq_right (fun h => e (of_decide_eq_true h).symm)]

theorem valid_rub (k : Nat) (W : Parts) (s : Nat) :
    valid (rub c (only k) X) s W=if 0<occ k (seen c s W) then 0 else valid X s W := by
  induction W generalizing s with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t =>
      rw [valid,valid,ih,bit_rub,seen,occ]
      cases Nat.decEq k (c (s+x)) with
      | isTrue e => rw [ite_eq_left e,ite_eq_left e,ite_eq_left (Nat.succ_pos _),Nat.zero_mul]
      | isFalse e =>
        rw [ite_eq_right e,ite_eq_right e]
        split
        · exact Nat.mul_zero _
        · rfl

theorem split_met (k : Nat) (W : Parts) :
    valid X 0 W=valid X 0 W*meets c W k+valid (rub c (only k) X) 0 W := by
  rw [valid_rub,meets]
  split
  · rw [Nat.mul_one,Nat.add_zero]
  · rw [Nat.mul_zero,Nat.zero_add]

-- Words that are valid and meet the first m colours.
def full (c : Nat → Nat) (X : Cut) (R : Parts) (m : Nat) := orbit R (fun W => valid X 0 W*allMet c W m)

theorem full_zero (n : Nat) (X : Cut) (R : Parts) : full c X R 0=tag n X R :=
  orbit_congr R _ _ (fun _ _ => Nat.mul_one _)

theorem full_step (X : Cut) (R : Parts) (m : Nat) :
    full c X R m=full c X R (m+1)+full c (rub c (only m) X) R m := by
  unfold full
  rw [← orbit_add]
  apply orbit_congr
  intro W _
  rw [allMet,← mulAssoc,Nat.mul_comm (valid X 0 W*allMet c W m),← mulAssoc,Nat.mul_comm (meets c W m),
    ← addMul,← split_met]

theorem tag_same (n : Nat) (h : ∀ x, X x=Y x) (R : Parts) : tag n X R=tag n Y R := by
  have g (W : Parts) : ∀ s, valid X s W=valid Y s W := by
    induction W with
    | nil => exact fun _ => rfl
    | cons x t ih =>
      cases t with
      | nil => exact fun _ => rfl
      | cons y t => intro s; rw [valid,valid,h,ih]
  exact orbit_congr _ _ _ (fun W _ => g W 0)

def add (N : Nat → Bool) (k : Nat) : Nat → Bool := fun j => if j=k then true else N j
theorem rub_rub (N : Nat → Bool) (k x : Nat) : rub c N (rub c (only k) X) x=rub c (add N k) X x := by
  unfold rub only add
  cases Nat.decEq (c x) k with
  | isTrue e =>
    rw [ite_eq_left (decide_eq_true e),ite_eq_left (ite_eq_left e)]
    split <;> rfl
  | isFalse e =>
    rw [ite_eq_right (fun h => e (of_decide_eq_true h)),ite_eq_right (c:=c x=k) e]

theorem add_self (N : Nat → Bool) (k : Nat) : add N k k=true := ite_eq_left rfl
theorem add_other (N : Nat → Bool) (k : Nat) (h : N j=true) : add N k j=true := by
  unfold add
  split
  · rfl
  · exact h

-- If every nonempty removal of colours below m gives equal counts then the two
-- counts differ exactly by the words meeting all m colours.
theorem exclusion (n : Nat) (R : Parts) (m : Nat) (X Y : Cut)
    (h : ∀ N : Nat → Bool, (∃ j, j<m ∧ N j=true) → tag n (rub c N X) R=tag n (rub c N Y) R) :
    tag n X R+full c Y R m=tag n Y R+full c X R m := by
  induction m generalizing X Y with
  | zero => rw [full_zero n,full_zero n,Nat.add_comm]
  | succ m ih =>
    have a := ih X Y (fun N ⟨j,l,e⟩ => h N ⟨j,Nat.lt_succ_of_lt l,e⟩)
    have b := ih (rub c (only m) X) (rub c (only m) Y) (fun N _ => by
      rw [tag_same n (rub_rub N m) R,tag_same n (rub_rub (X:=Y) N m) R]
      exact h _ ⟨m,Nat.lt_succ_self m,add_self N m⟩)
    rw [h (only m) ⟨m,Nat.lt_succ_self m,decide_eq_true rfl⟩] at b
    have e := cancel b
    rw [full_step X,full_step Y,e,← Nat.add_assoc,← Nat.add_assoc] at a
    exact nadd_right_cancel a

theorem seen_len (c : Nat → Nat) (W : Parts) (s x : Nat) : (seen c s (x::W)).length=W.length := by
  induction W generalizing s x with
  | nil => rfl
  | cons y t ih => exact congrArg Nat.succ (ih _ _)

theorem met_all (m : Nat) (h : allMet c W m≠0) : ∀ j, j<m → 0<occ j (seen c 0 W) := by
  induction m with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ m ih =>
    intro j l
    rw [allMet] at h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with
    | inl u => exact ih (fun e => h (by rw [e,Nat.zero_mul])) j u
    | inr u =>
      rw [u]
      cases Nat.eq_zero_or_pos (occ m (seen c 0 W)) with
      | inr p => exact p
      | inl p =>
        apply False.elim
        apply h
        unfold meets
        rw [ite_eq_right (fun q => Nat.ne_of_gt q p),Nat.mul_zero]

theorem pigeon (m : Nat) (K : Parts) (h : ∀ j, j<m → 0<occ j K) : m≤K.length := by
  induction m generalizing K with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have p := pick_perm (h m (Nat.lt_succ_self m))
    rw [length_perm p]
    apply Nat.succ_le_succ
    apply ih
    intro j l
    have v := h j (Nat.lt_succ_of_lt l)
    rw [occ_perm j p,occ,ite_eq_right (Nat.ne_of_lt l)] at v
    exact v

theorem full_short (X : Cut) (R : Parts) (m : Nat) (l : R.length≤m) (p : 0<m) : full c X R m=0 := by
  refine (orbit_congr R _ (fun _ => 0) ?_).trans (orbit_zero R)
  intro W q
  cases Nat.decEq (allMet c W m) 0 with
  | isTrue e => rw [e,Nat.mul_zero]
  | isFalse e =>
    apply False.elim
    have v := pigeon m _ (met_all m e)
    rw [length_perm q] at l
    cases W with
    | nil => exact Nat.not_lt_of_ge v p
    | cons x t =>
      rw [seen_len] at v
      exact Nat.not_lt_of_ge v l

-- Words with at most m parts miss one of m colours.
theorem short_equal (n : Nat) (R : Parts) (m : Nat) (X Y : Cut) (l : R.length≤m) (p : 0<m)
    (h : ∀ N : Nat → Bool, (∃ j, j<m ∧ N j=true) → tag n (rub c N X) R=tag n (rub c N Y) R) :
    tag n X R=tag n Y R := by
  have e := exclusion n R m X Y h
  rw [full_short X R m l p,full_short Y R m l p] at e
  exact e
end RibbonSharp
