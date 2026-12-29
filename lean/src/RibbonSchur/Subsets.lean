import RibbonSchur.Enum
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}
variable {L s u w z : Nat}

-- Match a partition by deleting exactly one occurrence of each requested gap.
-- The subset visitor never labels, sorts or counts duplicate copies of a gap.
def sameParts : Parts → Parts → Bool
  | [], [] => true
  | [], _::_ => false
  | a::R, W => if 0<occ a W then sameParts R (dropOne a W) else false

theorem same_sound {R W : Parts} (h : sameParts R W=true) : R.Perm W := by
  induction R generalizing W with
  | nil =>
    cases W with
    | nil => exact .nil
    | cons _ _ => cases h
  | cons a R ih =>
    rw [sameParts] at h
    split at h
    · rename_i p
      exact ((ih h).cons a).trans (pick_perm p).symm
    · cases h

theorem same_complete {R W : Parts} (e : ∀ a, occ a R=occ a W) :
    sameParts R W=true := by
  induction R generalizing W with
  | nil =>
    cases W with
    | nil => rfl
    | cons a W =>
      have f := e a
      rw [occ,occ,ite_eq_left rfl] at f
      exact False.elim (Nat.ne_of_lt (Nat.succ_pos _) f)
  | cons a R ih =>
    have p : 0<occ a W := by
      rw [← e,occ,ite_eq_left rfl]
      exact Nat.succ_pos _
    rw [sameParts,ite_eq_left p]
    apply ih
    intro x
    have u := (e x).trans (occ_perm x (pick_perm p))
    rw [occ,occ] at u
    cases Nat.decEq x a with
    | isTrue i =>
      rw [ite_eq_left i,ite_eq_left i] at u
      exact Nat.succ.inj u
    | isFalse i =>
      rw [ite_eq_right i,ite_eq_right i] at u
      exact u

theorem same_iff {R W : Parts} : sameParts R W=true ↔ R.Perm W :=
  ⟨same_sound,fun p => same_complete (fun x => occ_perm x p)⟩

theorem orbit_weight (R W : Parts) :
    orbit R (delta W)=mult R * bit (sameParts R W) := by
  cases e : sameParts R W with
  | true =>
    have p := same_sound e
    rw [orbit_perm p,orbit_diag,mult_perm p,bit,Nat.mul_one]
  | false =>
    have u : ¬ R.Perm W := fun p => Bool.false_ne_true (e.symm.trans (same_iff.mpr p))
    rw [bit,Nat.mul_zero]
    exact (orbit_congr R _ (fun _ => 0)
        (fun A h => delta_ne W A (fun q => u (q.symm ▸ h)))).trans (orbit_zero R)

-- Actual subsets of cuts in positions 1,...,k. The endpoint is k+1.
def vectorAt (k : Nat) (X : Cut) (R : Parts) :=
  subsets X k 0 1 (fun W => bit (sameParts R W))

theorem tag_eq_subsets (X : Cut) (k : Nat) (R : Parts) (p : AllPos R) (e : sumL R=1+k) :
    tag (1+k) X R=mult R*vectorAt k X R := by
  rw [orbit_as_subset X k p e,vectorAt,← subsets_scale]
  exact subsets_congr _ _ _ _ _ _ Nat.one_pos (fun W _ _ _ => orbit_weight R W)

theorem count_eq_subsets (X : Cut) (k : Nat) (R : Parts) (p : AllPos R) (e : sumL R=1+k) :
    count X R=vectorAt k X R := by
  have h := tag_eq_subsets X k R p e
  rw [tag_eq_count] at h
  exact Nat.eq_of_mul_eq_mul_left (mult_pos _) h

theorem count_perm (X : Cut) {R W : Parts} (p : R.Perm W) :
    count X R=count X W := by
  have h := tag_perm 0 X p
  rw [tag_eq_count,tag_eq_count,mult_perm p] at h
  exact Nat.eq_of_mul_eq_mul_left (mult_pos _) h

theorem btvw61_vector (k : Nat) (X : Cut) (Ys : List Cut)
    (h : ∀ R, AllPos R → sumL R=1+k →
      Ys.length * vectorAt k X R=sumMap (fun Y => vectorAt k Y R) Ys) :
    ∀ Y, Y ∈ Ys → ∀ R, AllPos R → sumL R=1+k → vectorAt k Y R=vectorAt k X R := by
  have v : ∀ R, AllPos R → sumL R=1+k →
      Ys.length * count X R=sumMap (fun Y => count Y R) Ys := by
    intro R p e
    rw [count_eq_subsets X k R p e,h R p e]
    exact sum_congr _ (fun Y _ => (count_eq_subsets Y k R p e).symm)
  intro Y hy R p e
  rw [← count_eq_subsets Y k R p e,← count_eq_subsets X k R p e]
  exact btvw61_count _ X Ys v Y hy R p e
end RibbonSchur
