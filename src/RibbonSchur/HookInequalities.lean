import Init
set_option genInjectivity false
set_option genCtorIdx false
namespace RibbonSchur.HookInequalities

def flag (a b : Nat) := if a < b then 1 else 0

theorem onFlag {a b : Nat} (h : a < b) : flag a b = 1 := by
  unfold flag
  rw [ite_eq_left h]

theorem offFlag {a b : Nat} (h : b ≤ a) : flag a b = 0 := by
  unfold flag
  rw [ite_eq_right (Nat.not_lt_of_ge h)]

theorem doubleEnd (u v w j k : Nat) (hj : j ≤ v+1)
    (hl : u+v < k) (hr : v+w < k) : u+v+w+j < k+k := by
  have hb : v+w+1 ≤ k := hr
  have h1 : w+j ≤ k := by
    apply Nat.le_trans (Nat.add_le_add_left hj w)
    rw [← Nat.add_assoc, Nat.add_comm w v]
    exact hb
  rw [Nat.add_assoc (u+v) w j]
  exact Nat.add_lt_add_of_lt_of_le hl h1

-- v is last-cut minus first-cut. u and w are left and right margins.
-- The two cases below are the untruncated, all-n signed slack in (1)-(2).
def dualBound (u v w j k : Nat) (sameParity : Bool) : Prop :=
  if sameParity then
    flag (u+v) k + flag (v+w) k ≤ flag v k + flag (u+v+w+j) (k+k)
  else
    flag v k ≤ flag (u+v) k + flag (v+w) k + flag j k

theorem all_orders (u v w j k : Nat) (sj : j ≤ v+1)
    (sameParity : Bool) (different : sameParity = false → j ≠ k) :
    dualBound u v w j k sameParity := by
  cases sameParity with
  | false =>
    change flag v k ≤ flag (u+v) k + flag (v+w) k + flag j k
    cases Nat.lt_or_ge v k with
    | inr h => rw [offFlag h]; exact Nat.zero_le _
    | inl h =>
      have ltj : j < k := Nat.lt_of_le_of_ne (Nat.le_trans sj h) (different rfl)
      rw [onFlag h, onFlag ltj]
      exact Nat.le_add_left _ _
  | true =>
    change flag (u+v) k + flag (v+w) k ≤ flag v k + flag (u+v+w+j) (k+k)
    cases Nat.lt_or_ge (u+v) k with
    | inl hl =>
      have hv := Nat.lt_of_le_of_lt (Nat.le_add_left v u) hl
      rw [onFlag hl, onFlag hv]
      cases Nat.lt_or_ge (v+w) k with
      | inl hr =>
        rw [onFlag hr, onFlag (doubleEnd u v w j k sj hl hr)]
        exact Nat.le_refl _
      | inr hr => rw [offFlag hr]; exact Nat.le_add_right _ _
    | inr hl =>
      rw [offFlag hl, Nat.zero_add]
      cases Nat.lt_or_ge (v+w) k with
      | inl hr =>
        have hv := Nat.lt_of_le_of_lt (Nat.le_add_right v w) hr
        rw [onFlag hr, onFlag hv]
        exact Nat.le_add_right _ _
      | inr hr => rw [offFlag hr]; exact Nat.zero_le _

-- In a chain of length r >= 5 the magnitude of six times the deficit
-- from the closed formula is r*(r+1)*(r-4)+6*a, a the number of end ones.
theorem long_expression_pos (i a : Nat) : 0 < (i+5)*(i+6)*(i+1)+6*a := by
  exact Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
    (Nat.le_add_right _ _)

theorem three_expression_pos (p s : Nat) : 0 < 1+p+s :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 p))
    (Nat.le_add_right _ _)


def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | r+1, d+1 => choose r d + choose r (d+1)

-- Positive and negative parts of [u^(j+3)] of the excess-one polynomial.
def pos (r m a e j : Nat) : Nat :=
  m * choose r (j+2) + choose m 2 * (choose r j + choose r (j+2)) +
  m*a*choose (r-1) (j+2) + choose a 2 * choose (r-2) (j+2) +
  e * choose (r-1) j

def neg (r m a t j : Nat) : Nat :=
  m * choose r (j+3) + a * choose (r-1) (j+3) + 2 * choose m 2 * choose r (j+1) +
  m*a*choose (r-1) (j+1) + t * choose r (j+1)

def bit (b : Bool) : Nat := if b then 1 else 0

theorem three_coeff (leftOne rightOne middleThree : Bool) :
    let a := bit leftOne + bit rightOne
    let m := 3-a
    let b := bit middleThree
    let j := bit (!middleThree)
    pos 3 m a (b*a) j + m = neg 3 m a b j ∧ 0 < m := by
  cases leftOne <;> cases rightOne <;> cases middleThree <;> decide

theorem four_coeff (b c : Bool) :
    let t := bit b + bit c
    pos 4 4 0 0 1 + (12+6*t) = neg 4 4 0 t 1 := by
  cases b <;> cases c <;> decide
#print axioms onFlag
#print axioms offFlag
#print axioms doubleEnd
#print axioms all_orders
#print axioms long_expression_pos
#print axioms three_expression_pos
#print axioms three_coeff
#print axioms four_coeff
end RibbonSchur.HookInequalities
