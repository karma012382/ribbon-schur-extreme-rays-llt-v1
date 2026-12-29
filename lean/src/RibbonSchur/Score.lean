import RibbonSchur.Sparse
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 8000000
namespace RibbonSchur
open Pairs Pairs.BitPair Algebra
variable {n d i j a b : Nat} {X Y : Cut} {f g : Nat → Nat}

theorem sum_vanish (p : ∀ i, i<n → f i=0) : rangeSum n f=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rangeSum,ih (fun i u => p i (Nat.lt_succ_of_lt u)),p n (Nat.lt_succ_self _)]

theorem vanish_term (h : rangeSum n f=0) (l : i<n) : f i=0 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    rw [rangeSum] at h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with
    | inl u => exact ih (Nat.eq_zero_of_add_eq_zero_right h) u
    | inr u => rw [u]; exact Nat.eq_zero_of_add_eq_zero_left h

theorem sum_bound (p : ∀ i, f i≤a) (k : Nat) : rangeSum k f ≤ k*a := by
  induction k with
  | zero => rw [rangeSum,Nat.zero_mul]; exact Nat.le_refl _
  | succ k ih => rw [rangeSum,Nat.succ_mul]; exact Nat.add_le_add ih (p k)

def endpoint (x y : BitPair) : Nat :=
  match x with
  | empty => size y
  | full => 2-size y
  | _ => 0

def slack4 (s x y z w : BitPair) : Nat := high s x y z w - low s x y z w
def localLoss (n : Nat) (X Y : Cut) (i j : Nat) :=
  if row n i X=up ∧ row n j X=up then
    slack4 (row n (i+j) X) (row n i Y) (row n j Y)
      (row n (i+j) Y) (flip (row n (i+bar n j) Y))
  else 0

def firstLoss (n : Nat) (X Y : Cut) :=
  rangeSum n (fun i => endpoint (row n i X) (row n i Y) + rangeSum n (localLoss n X Y i))

theorem first_zero (n : Nat) (X : Cut) : firstLoss n X X=0 := by
  apply sum_vanish
  intro i _
  have e (x : BitPair) : endpoint x x=0 := by cases x <;> rfl
  rw [e,Nat.zero_add]
  apply sum_vanish
  intro j _
  unfold localLoss
  split
  · rename_i h
    rw [slack4,h.1,h.2,target,Nat.sub_self]
  · rfl

theorem size_up (hn : 0<n) (h : firstLoss n X Y=0) (pos : row n a X=up) :
    size (row n a Y)=1 := by
  cases Nat.decEq (size (row n a Y)) 1 with
  | isTrue e => exact e
  | isFalse u =>
    have step (j) (p : row n j X=up) : row n (j+a) X=up := by
      have f := vanish_term h (Nat.mod_lt a hn)
      have g : localLoss n X Y (a%n) (j%n)=0 :=
        vanish_term (Nat.eq_zero_of_add_eq_zero_left f) (Nat.mod_lt j hn)
      rw [Nat.add_comm j a]
      unfold localLoss at g
      rw [row_mod X (small (Nat.mod_lt a hn)),row_mod X (small (Nat.mod_lt j hn)),
          ite_eq_left (And.intro pos p),row_mod X (rem_sum hn a j).symm,
          row_mod Y (small (Nat.mod_lt a hn))] at g
      cases bpDec (row n (a+j) X) up with
      | isTrue q => exact q
      | isFalse q =>
        have z := local_slack _ (row n a Y) (row n (j%n) Y) (row n (a%n+j%n) Y)
          (flip (row n (a%n+bar n (j%n)) Y)) q
        exact False.elim (u (z.2 (Nat.le_antisymm z.1 (Nat.le_of_sub_eq_zero g))))
    have loop (r) : row n (a*(r+1)) X=up := by
      induction r with
      | zero => rw [Nat.mul_one]; exact pos
      | succ r ih => rw [Nat.mul_succ]; exact step _ ih
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have bad := loop r
    rw [row0 hn _ (ndvd_mul_left _ _)] at bad
    exact False.elim (Eq.mpr (congrArg isUp bad) True.intro)

theorem sizes_zero (hn : 0<n) (h : firstLoss n X Y=0) (i : Nat) :
    size (row n i Y)=size (row n i X) := by
  have u : endpoint (row n (i%n) X) (row n (i%n) Y)=0 :=
    by
      have q := vanish_term h (Nat.mod_lt i hn)
      exact Nat.eq_zero_of_add_eq_zero_right q
  rw [row_mod X (small (Nat.mod_lt i hn)),row_mod Y (small (Nat.mod_lt i hn))] at u
  cases e : row n i X with
  | empty => rw [e] at u; exact u
  | full => rw [e] at u; exact Nat.le_antisymm (C_le _) (Nat.le_of_sub_eq_zero u)
  | up => exact size_up hn h e
  | down =>
    have g := size_up hn h (a:=bar n i) (by rw [row_bar hn X,e];rfl)
    rw [row_bar hn Y,size_flip] at g
    exact g

theorem tight_sum (k : Nat) (h : ∀ i, f i≤g i) :
    rangeSum k f≤rangeSum k g ∧ (rangeSum k f=rangeSum k g → ∀ i, i<k → f i=g i) := by
  induction k with
  | zero => exact ⟨Nat.le_refl _,fun _ i b => False.elim (Nat.not_lt_zero i b)⟩
  | succ k ih =>
    rw [rangeSum,rangeSum]
    refine ⟨Nat.add_le_add ih.1 (h k),?_⟩
    intro e i l
    cases Nat.lt_or_eq_of_le ih.1 with
    | inl u => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le u (h k)) e)
    | inr u =>
      rw [u] at e
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with
      | inl w => exact ih.2 u _ w
      | inr w => rw [w]; exact cancel e

def triDigit (n : Nat) (X Y : Cut) (i j : Nat) :=
  if T n i j X ≤ otherT (row n i X) (row n j X) (flip (row n (i+j) X))
  then T n i j Y else 6-T n i j Y

def secondLoss (n : Nat) (X Y : Cut) := rangeSum n (fun i => rangeSum n (triDigit n X Y i))

theorem six_bound (n i j : Nat) (Y : Cut) : T n i j Y ≤ 6 := by
  have b (x y z : BitPair) : tri x y z ≤ 6 := by cases x <;> cases y <;> cases z <;> decide
  exact b _ _ _

theorem second_bound (n : Nat) (X Y : Cut) : secondLoss n X Y ≤ n*(n*6) := by
  apply sum_bound
  intro i
  apply sum_bound
  intro j
  unfold triDigit
  split
  · exact six_bound _ _ _ _
  · exact Nat.sub_le _ _

theorem tri_min (hn : 0<n) (h : firstLoss n X Y=0) (i j : Nat) :
    triDigit n X X i j ≤ triDigit n X Y i j ∧
    (triDigit n X X i j=triDigit n X Y i j → T n i j Y=T n i j X) := by
  have u := tri_choice _ _ _ _ _ _ (sizes_zero hn h i) (sizes_zero hn h j)
    (show size (flip (row n (i+j) Y))=size (flip (row n (i+j) X)) by
      rw [size_flip,size_flip,sizes_zero hn h])
  change T n i j Y=T n i j X ∨ T n i j Y=otherT _ _ _ at u
  unfold triDigit
  cases u with
  | inl v => rw [v]; exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | inr v =>
    split
    · rename_i p
      exact ⟨Nat.le_trans p (Nat.le_of_eq v.symm),Eq.symm⟩
    · rename_i p
      have r : T n i j Y<T n i j X := Nat.lt_of_le_of_lt (Nat.le_of_eq v) (Nat.lt_of_not_ge p)
      have z : 6-T n i j X < 6-T n i j Y := by
        apply Nat.lt_of_add_lt_add_left (n:=T n i j Y)
        rw [nadd_sub_of_le (six_bound _ _ _ _)]
        exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_right r _) (nadd_sub_of_le (six_bound _ _ _ _))
      exact ⟨Nat.le_of_lt z,fun e => False.elim (Nat.ne_of_lt z e)⟩

theorem tri_tight (hn : 0<n) (h : firstLoss n X Y=0) :
    secondLoss n X X ≤ secondLoss n X Y ∧
      (secondLoss n X X=secondLoss n X Y → ∀ i, i<n → ∀ j, j<n → T n i j Y=T n i j X) := by
  have s (i) := tight_sum n (fun j => (tri_min hn h i j).1)
  have t := tight_sum n (fun i => (s i).1)
  exact ⟨t.1,fun e i a j b => (tri_min hn h i j).2 ((s i).2 (t.2 e i a) j b)⟩

theorem low_tight (hn : 0<n) (h : firstLoss n X Y=0) (e : secondLoss n X X=secondLoss n X Y) :
    Trunc n 1 X Y := by
  intro L p s len
  apply tag_to_count (n:=n)
  cases L with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t =>
      cases t with
      | nil =>
        rw [tag_two Y p.1 p.2.1 s,tag_two X p.1 p.2.1 s]
        exact sizes_zero hn h _
      | cons c t =>
        cases t with
        | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ
            (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ len))))
        | nil =>
          have v := (Nat.add_assoc a b c).trans s
          have ub : a+b<n := Nat.lt_of_lt_of_eq (Nat.add_lt_add_left p.2.2.1 _) v
          have z : n ∣ a+b+c := by rw [v]; exact ndvd_refl _
          rw [tag_three Y p.1 p.2.1 p.2.2.1 v,tag_three X p.1 p.2.1 p.2.2.1 v,
            row_inv hn Y z,row_inv hn X z]
          exact (tri_tight hn h).2 e a (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ub)
            b (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) ub)

theorem tie_low (hn : 0<n) (h : Trunc n 1 X Y) :
    firstLoss n X Y=0 ∧ secondLoss n X Y=secondLoss n X X := by
  have s : SharedThree n X [Y] := by
    intro Z u
    cases u with
    | head => exact h
    | tail _ r => cases r
  have f := size_three hn (shared_mean s) (Y:=Y) (.head _)
  have t := tri_three hn (shared_mean s) (Y:=Y) (.head _)
  have e (x y : BitPair) (b : size y=size x) : endpoint x y=0 := by
    revert b
    cases x <;> cases y <;> decide
  constructor
  · apply sum_vanish
    intro i _
    rw [e _ _ (f i),Nat.zero_add]
    apply sum_vanish
    intro j _
    unfold localLoss
    split
    · rename_i cond
      have t1 := t i j
      have t2 := t i (bar n j)
      unfold T at t1 t2
      rw [row_bar hn X,row_bar hn Y] at t2
      have adj (v : BitPair) :
          slack4 v (row n i Y) (row n j Y) (row n (i+j) Y) (flip (row n (i+bar n j) Y))=
          slack4 v (row n i X) (row n j X) (row n (i+j) X) (flip (row n (i+bar n j) X)) := by
        have fw : size (flip (row n (i+bar n j) Y))=size (flip (row n (i+bar n j) X)) := by
          rw [size_flip,size_flip,f]
        unfold slack4
        cases v with
        | up => rfl
        | down =>
          rw [high,high,low,low,t1,f i,f j,f (i+j)]
        | empty =>
          rw [high,high,low,low,t1,t2,fw,f i,f j]
        | full =>
          rw [high,high,low,low,t1,t2,fw,f i,f j,f (i+j)]
      rw [adj,slack4,cond.1,cond.2,target,Nat.sub_self]
    · rfl
  · apply range_congr
    intro i _
    apply range_congr
    intro j _
    rw [triDigit,triDigit,t i j]

def lowLoss (n : Nat) (X Y : Cut) := firstLoss n X Y*(n*(n*6)+1)+secondLoss n X Y

theorem low_min (hn : 0<n) (X Y : Cut) :
    (Trunc n 1 X Y ∧ lowLoss n X X=lowLoss n X Y) ∨ lowLoss n X X < lowLoss n X Y := by
  unfold lowLoss
  rw [first_zero,Nat.zero_mul,Nat.zero_add]
  cases Nat.eq_zero_or_pos (firstLoss n X Y) with
  | inl e =>
    rw [e,Nat.zero_mul,Nat.zero_add]
    cases Nat.lt_or_eq_of_le (tri_tight hn e).1 with
    | inl p => exact .inr p
    | inr u => exact .inl ⟨low_tight hn e u,u⟩
  | inr p =>
    right
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (second_bound n X X))
      (Nat.le_trans (Nat.le_mul_of_pos_left _ p) (Nat.le_add_right _ _))

-- Affine integer penalty, to be minimized at the target X.
def cost (n d : Nat) (W : Columns) (X Y : Cut) :=
  let B := (fact (d+2)+1)^W.length
  lowLoss n X Y*B + (B-1-merit (fact (d+2)) Y W)

theorem small_exposure (o : Omega n d) (X : Cut) :
    ∃ W : Columns, W.length<n ∧ ShortList n d W ∧
      (∀ Y, merit (fact (d+2)) Y W < (fact (d+2)+1)^W.length) ∧
      ∀ Y, (cost n d W X X=cost n d W X Y ↔ EqualCounts n X Y) ∧
        (¬EqualCounts n X Y → cost n d W X X < cost n d W X Y) := by
  obtain ⟨W,l,p,b,s⟩ := sparse_exposure o X
  refine ⟨W,l,p,b,?_⟩
  intro Y
  have hn := omega_pos o
  let B := (fact (d+2)+1)^W.length
  let A := merit (fact (d+2)) X W
  let C := merit (fact (d+2)) Y W
  have a : A≤B-1 := Nat.le_sub_one_of_lt (b X)
  have c : C≤B-1 := Nat.le_sub_one_of_lt (b Y)
  have large (bad : ¬EqualCounts n X Y) : cost n d W X X < cost n d W X Y := by
    change lowLoss n X X*B + (B-1-A)<lowLoss n X Y*B+(B-1-C)
    cases low_min hn X Y with
    | inl h =>
      rw [h.2]
      apply Nat.add_lt_add_left
      apply Nat.lt_of_add_lt_add_left (n:=C)
      rw [nadd_sub_of_le c]
      exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_right (s Y h.1 bad) _) (nadd_sub_of_le a)
    | inr h =>
      have t : (lowLoss n X X+1)*B ≤ lowLoss n X Y*B := Nat.mul_le_mul_right B h
      rw [Nat.succ_mul] at t
      have v : B-1-A < B := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (b X)) Nat.one_pos)
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left v _) (Nat.le_trans t (Nat.le_add_right _ _))
  refine ⟨⟨?_,?_⟩,large⟩
  · intro e
    exact (counts_choice o X Y).elim id (fun u => False.elim (Nat.ne_of_lt (large u) e))
  · intro e
    obtain ⟨u,v⟩ := tie_low hn (truncate_counts e)
    unfold cost lowLoss
    rw [first_zero,u,v,merit_same p e]

end RibbonSchur
