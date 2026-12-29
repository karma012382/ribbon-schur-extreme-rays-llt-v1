import RibbonSchur.Conjecture
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 5000000
namespace RibbonSchur
open Algebra

open Pairs
variable {n k d b : Nat} {X Y Z : Cut}

-- The projection to lengths at most three is itself in exposed position,
-- regardless of whether it separates the full inventories.
theorem tight_three (hn : 0<n) (X : Cut) : Tight n 1 X := by
  intro U h Y m L p e l
  have a : ThreeMean n X U := fun L t s _ u =>
    (count_mean_iff _ _ _ _).mpr (h L t s u)
  apply Nat.eq_of_mul_eq_mul_left (mult_pos L)
  rw [← tag_eq_count n Y,← tag_eq_count n X]
  cases L with
  | nil => rfl
  | cons a₁ t =>
    cases t with
    | nil => rfl
    | cons a₂ t =>
      cases t with
      | nil =>
        rw [tag_two Y p.1 p.2.1 e,tag_two X p.1 p.2.1 e]
        exact size_three hn a m _
      | cons a₃ t =>
        cases t with
        | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ
            (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ l))))
        | nil =>
          have s := (Nat.add_assoc a₁ a₂ a₃).trans e
          have r : n ∣ a₁+a₂+a₃ := by rw [s]; exact ndvd_refl _
          rw [tag_three Y p.1 p.2.1 p.2.2.1 s,tag_three X p.1 p.2.1 p.2.2.1 s,
              row_inv hn Y r,row_inv hn X r]
          exact tri_three hn a m _ _

-- More generally each new coordinate need only be one-sided on the old fiber.
def EndpointFiber (n b d : Nat) (X : Cut) :=
  ∀ L, shortCoord n d L →
    (∀ Y, Trunc n b X Y → count Y L≤count X L) ∨
    (∀ Y, Trunc n b X Y → count X L≤count Y L)
theorem tight_step (h : Tight n b X) (l : b≤d) (e : EndpointFiber n b d X) :
    Tight n d X := by
  intro U m Y y L p s t
  have u := h U (fun A i j k => m A i j (Nat.le_trans k (Nat.add_le_add_right l 2)))
  refine avg_endpoint (m L p s t) ?_ _ y
  exact (e L ⟨p,s,t⟩).elim (fun r => .inl (fun Z mz => r Z (u Z mz)))
    (fun r => .inr (fun Z mz => r Z (u Z mz)))

def BinaryFiber (n : Nat) (X : Cut) :=
  ∃ Z, ∀ Y, Trunc n 1 X Y → EqualCounts n X Y ∨ EqualCounts n Z Y

theorem tight_binary (hn : 0<n) (h : BinaryFiber n X) (l : 1≤d) : Tight n d X := by
  obtain ⟨Z,v⟩ := h
  apply tight_step (tight_three hn X) l
  rintro L ⟨p,s,_⟩
  cases Nat.le_total (count X L) (count Z L) with
  | inl a =>
    right
    intro Y m
    exact (v Y m).elim (fun r => Nat.le_of_eq (r L p s).symm)
      (fun r => Nat.le_trans a (Nat.le_of_eq (r L p s).symm))
  | inr a =>
    left
    intro Y m
    exact (v Y m).elim (fun r => Nat.le_of_eq (r L p s))
      (fun r => Nat.le_trans (Nat.le_of_eq (r L p s)) a)

-- Equality of separation and exposure at every separating cutoff >= 3
-- under a testable condition concerning the full classes in each fiber.
theorem binary_depth (hn : 0<n) (h : BinaryFiber n X) (l : 1≤d)
    (sep : ∀ Y, Trunc n d X Y → EqualCounts n X Y) :
    ∃ V, Certificate n d X V := by
  obtain ⟨V,s,t⟩ := integer_trunc hn X (tight_binary hn h l)
  exact ⟨V,s,fun Y => ⟨fun e => (t Y).1 (truncate_counts e),
    fun u => (t Y).2 (fun v => u (sep Y v))⟩⟩

open OrderedField
theorem exposed_fiber (R : Type) [OrderedField R] (h : Tight (1+k) d X) :
    ∃ f : Space (1+k) R, Cone f ∧ ∀ Y, slack f Y=0 ↔ Trunc (1+k) d X Y := by
  obtain ⟨V,s,c⟩ := integer_trunc (Nat.add_pos_left Nat.one_pos _) X h
  obtain ⟨t,_,b⟩ := dominate (penalty (R:=R) k X) (comparison k X V)
  let f := witness k X V t
  have z (Y) (e : Trunc (1+k) d X Y) : slack f Y=0 := by
    unfold f
    rw [witness_equal_rank s t (rank_trunc e),value_eq ((c Y).1 e),rmul_zero]
  have p (Y) (u : ¬Trunc (1+k) d X Y) : 0<slack f Y := by
    unfold f
    cases Nat.decEq (rank Y k 1) (rank X k 1) with
    | isTrue a =>
      rw [witness_equal_rank s t a]
      exact mulPos (volume_pos k) (value_lt ((c Y).2 u))
    | isFalse a =>
      rw [witness,slack_plus,slack_scale]
      exact b _ (penalty_other a)
  refine ⟨f,fun Y => ?_,fun Y => ⟨?_,z Y⟩⟩
  · exact (trunc_choice _ _ X Y).elim (fun e => leEq (z Y e).symm) (fun u => weak (p Y u))
  · intro v
    exact (trunc_choice _ _ X Y).elim id (fun u => False.elim (nePos (p Y u) v))

end RibbonSchur
