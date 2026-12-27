import Init
set_option genInjectivity false
set_option genCtorIdx false
namespace RibbonSchur.Transport

def bit (x : Bool) : Nat := if x then 1 else 0

-- Six possible placements of the two tagged parts.
def ways (a b c d : Bool) : Nat :=
  bit a * bit (!b) + bit (!a) * bit b +
  (bit a + bit b) * bit c + (bit (!a) + bit (!b)) * bit d

theorem singleton_case (a b c : Bool) :
    ways (!a) b c (!c) = ways a b c (!c) ↔ c = b := by
  cases a <;> cases b <;> cases c <;> decide

theorem even_case (a b c d : Bool) :
    ways (!a) b d c = ways a b c d ↔ (c = a ∧ d = (!a)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- Two intervals overlap at D when 2D<M. At 2D=M the improved
-- preceding-chain bound supplies one additional translated comparison.
theorem overlap (f : Nat → Bool) (D M : Nat) (A : Bool)
    (gap : D + D < M)
    (uniform : ∀ j, j+D < M → f j = A ∧ f (j+D) = (!A)) : False := by
  have small := Nat.lt_of_le_of_lt (Nat.le_add_left D D) gap
  have h := (uniform 0 (by rw [Nat.zero_add]; exact small)).2
  rw [Nat.zero_add, (uniform D gap).1] at h
  cases A <;> cases h

theorem half_step (a b c d : Bool)
    (h : ways (!a) b d c = ways a b c d)
    (h' : ways (!a) b c d = ways a b d c) : False := by
  have x := ((even_case a b c d).mp h).2
  have y := ((even_case a b d c).mp h').1
  rw [y] at x
  cases a <;> cases x

-- If no ordinary short-step pair changes, a constant starting block propagates.
theorem propagate (f : Nat → Bool) (D M : Nat) (A : Bool) (hd : 0 < D)
    (init : ∀ j, j < D → f j = A)
    (step : ∀ j, j+D < M → f (j+D) = f j) :
    ∀ j, j < M → f j = A := by
  have bounded (m : Nat) : ∀ j, j < m → j < M → f j = A := by
    induction m with
    | zero => intro j hj; exact False.elim (Nat.not_lt_zero j hj)
    | succ m ih =>
      intro j hm hj
      cases Nat.lt_or_ge j D with
      | inl h => exact init j h
      | inr h =>
        obtain ⟨k,he⟩ := Nat.le.dest h
        rw [Nat.add_comm] at he
        have lt : k < j := by
          have hlt := Nat.add_lt_add_left hd k
          rw [Nat.add_zero, he] at hlt
          exact hlt
        have hv := step k (by rw [he]; exact hj)
        rw [he] at hv
        exact Eq.trans hv (ih k (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hm)) (Nat.lt_trans lt hj))
  exact fun j hj => bounded M j hj hj
#print axioms singleton_case
#print axioms even_case
#print axioms overlap
#print axioms half_step
#print axioms propagate
end RibbonSchur.Transport
