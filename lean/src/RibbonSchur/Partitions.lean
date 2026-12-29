import RibbonSchur.Convex
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 5000000
namespace RibbonSchur
open Algebra

-- A partition is the increasing list in a permutation class.
def putPart (a : Nat) : Parts → Parts
  | [] => [a]
  | b::t => if a≤b then a::b::t else b::putPart a t

def sorted : Parts → Parts
  | [] => []
  | a::t => putPart a (sorted t)

theorem put_perm (a : Nat) (L : Parts) : (a::L).Perm (putPart a L) := by
  induction L with
  | nil => exact .refl _
  | cons b t ih =>
    rw [putPart]
    split
    · exact .refl _
    · exact (List.Perm.swap b a t).trans (ih.cons b)

theorem sorted_perm (L : Parts) : L.Perm (sorted L) := by
  induction L with
  | nil => exact .nil
  | cons a t ih => exact (ih.cons a).trans (put_perm a _)

theorem put_comm_le (a b : Nat) (h : a≤b) (L : Parts) :
    putPart a (putPart b L)=putPart b (putPart a L) := by
  cases Nat.lt_or_eq_of_le h with
  | inr e => rw [e]
  | inl l =>
    have n := Nat.not_le_of_lt l
    induction L with
    | nil => change putPart a [b]=putPart b [a]; rw [putPart,putPart.eq_2 b,ite_eq_left h,ite_eq_right n]; rfl
    | cons c t ih =>
      have e (x : Nat) := show putPart x (c::t)=_ from (putPart.eq_2 x c t)
      rw [e b,e a]
      cases Nat.lt_or_ge c b with
      | inr cb =>
        rw [ite_eq_left cb,ite_eq_left (Nat.le_trans h cb),putPart,putPart.eq_2 b,
          ite_eq_left h,ite_eq_right n,e b,ite_eq_left cb]
      | inl cb =>
        rw [ite_eq_right (Nat.not_le_of_lt cb)]
        cases Nat.lt_or_ge c a with
        | inl ca =>
          rw [ite_eq_right (Nat.not_le_of_lt ca),putPart,putPart.eq_2 b,
            ite_eq_right (Nat.not_le_of_lt ca),ite_eq_right (Nat.not_le_of_lt cb),ih]
        | inr ca =>
          rw [ite_eq_left ca,putPart,putPart.eq_2 b a (c::t),ite_eq_left ca,ite_eq_right n,
            e b,ite_eq_right (Nat.not_le_of_lt cb)]

theorem sorted_eq {L M : Parts} (p : L.Perm M) : sorted L=sorted M := by
  induction p with
  | nil => rfl
  | cons x _ ih => exact congrArg (putPart x) ih
  | swap x y t =>
    cases Nat.le_total x y with
    | inl h => exact (put_comm_le x y h (sorted t)).symm
    | inr h => exact put_comm_le y x h (sorted t)
  | trans _ _ a b => exact a.trans b

abbrev Part (n : Nat) := {L : Parts // AllPos L ∧ sumL L=n ∧ sorted L=L}
variable {n k : Nat} {L : Parts}

def partitionOf (n : Nat) (L : Parts) (p : AllPos L) (e : sumL L=n) : Part n :=
  ⟨sorted L,pos_perm (sorted_perm L) p,(sum_perm (sorted_perm L)).symm.trans e,
    (sorted_eq (sorted_perm L)).symm⟩
theorem part_ext {a b : Part n} (h : a.val=b.val) : a=b := by
  cases a; cases b; cases h; rfl
def partEq (a b : Part n) : Decidable (a=b) :=
  match decEq a.val b.val with
  | .isTrue h => .isTrue (part_ext h)
  | .isFalse h => .isFalse (fun e => h (congrArg Subtype.val e))

def posDec : (L : Parts) → Decidable (AllPos L)
  | [] => .isTrue True.intro
  | a::t => if p : 0<a then
      match posDec t with
      | .isTrue u => .isTrue ⟨p,u⟩
      | .isFalse u => .isFalse (fun e => u e.2)
    else .isFalse (fun e => p e.1)
def packPart (n : Nat) (L : Parts) : Option (Part n) :=
  let _ := posDec L
  if p : AllPos L then
    if e : sumL L=n then some (partitionOf n L p e) else none
  else none

theorem packPart_ok (p : AllPos L) (e : sumL L=n) : packPart n L=some (partitionOf n L p e) := by
  unfold packPart
  rw [dite_eq_left p,dite_eq_left e]

-- The enumeration also implements the two branches of the hook sum.
def compositions : Nat → Nat → List Parts
  | 0, i => [[i]]
  | k+1, i => compositions k (i+1) ++ (compositions k 1).map (i::·)
theorem compositions_in {i : Nat} (p : AllPos L) (e : sumL L=i+k)
    (u : ∃ a t, L=a::t ∧ i≤a) : L ∈ compositions k i := by
  induction k generalizing i L with
  | zero =>
    obtain ⟨a,t,rfl,h⟩ := u
    cases t with
    | nil =>
      change a=i at e
      rw [e]; exact .head _
    | cons b t =>
      have v : a<a+(b+sumL t) := Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le p.2.1 (Nat.le_add_right _ _))
      exact False.elim (Nat.not_lt_of_ge h (Nat.lt_of_lt_of_eq v e))
  | succ k ih =>
    obtain ⟨a,t,rfl,h⟩ := u
    rw [compositions]
    apply (join_mem _ _).mpr
    cases Nat.lt_or_eq_of_le h with
    | inl b =>
      left
      apply ih p _ ⟨_,_,rfl,b⟩
      rw [Nat.succ_add]
      exact e
    | inr b =>
      subst a
      have s : sumL t=1+k := by
        change i+sumL t=i+(k+1) at e
        rw [Nat.add_comm 1 k]
        exact cancel e
      right
      apply map_mem _ (i::·)
      apply ih p.2 s
      cases t with
      | nil => exact False.elim (Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _) s.symm)
      | cons a t => exact ⟨_,_,rfl,p.2.1⟩

def allLists : Nat → List Parts
  | 0 => [[]]
  | k+1 => compositions k 1

theorem lists_cover (p : AllPos L) (e : sumL L=n) : L∈allLists n := by
  cases n with
  | zero =>
    cases L with
    | nil => exact .head _
    | cons a t => exact False.elim (Nat.ne_of_gt (Nat.lt_of_lt_of_le p.1 (Nat.le_add_right _ _)) e)
  | succ k =>
    cases L with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.succ_pos _) e.symm)
    | cons a t => exact compositions_in p (e.trans (Nat.add_comm _ _)) ⟨_,_,rfl,p.1⟩

def collectParts (n : Nat) : List Parts → List (Part n)
  | [] => []
  | L::t => match packPart n L with
    | none => collectParts n t
    | some a => a::collectParts n t

theorem collectParts_in (p : AllPos L) (e : sumL L=n) {t : List Parts} (m : L∈t) :
    partitionOf n L p e ∈ collectParts n t := by
  induction m with
  | head => rw [collectParts,packPart_ok p e]; exact .head _
  | tail a _ ih =>
    rw [collectParts]
    cases packPart n a with
    | none => exact ih
    | some b => exact .tail _ ih

def atlas (n : Nat) := collectParts n (allLists n)
theorem atlas_in (a : Part n) : a ∈ atlas n := by
  obtain ⟨L,p,e,h⟩ := a
  have u := collectParts_in p e (lists_cover p e)
  exact (part_ext (a:=partitionOf n L p e) (b:=⟨L,p,e,h⟩) h) ▸ u

end RibbonSchur
