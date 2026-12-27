import Init
set_option autoImplicit false
set_option linter.unusedVariables false
namespace RibbonSchur.BalanceArithmetic

-- Exact words of parts, with one 3 and otherwise 2's.
def twos : List Nat → Nat
  | [] => 1
  | 2 :: xs => twos xs
  | _ :: _ => 0

def oneThree : List Nat → Nat
  | [] => 0
  | 2 :: xs => oneThree xs
  | 3 :: xs => twos xs
  | _ :: _ => 0

-- With k parts, an independent set of k-1 cuts may have unit end parts.
def noUnit : List Nat → Nat
  | [] => 1
  | 0 :: _ => 0
  | 1 :: _ => 0
  | (_+2) :: xs => noUnit xs
def inner : List Nat → Nat
  | [] => 1
  | [_] => 1
  | 0 :: _ :: _ => 0
  | 1 :: _ :: _ => 0
  | (_+2) :: x :: xs => inner (x :: xs)
def isolated : List Nat → Nat
  | [] => 1
  | _ :: xs => inner xs

theorem twos_le : ∀ xs, twos xs ≤ noUnit xs
  | [] => Nat.le_refl _
  | 0 :: _ => Nat.zero_le _
  | 1 :: _ => Nat.zero_le _
  | 2 :: xs => twos_le xs
  | (_+3) :: _ => Nat.zero_le _

theorem target_le : ∀ xs, oneThree xs ≤ noUnit xs
  | [] => Nat.zero_le _
  | 0 :: _ => Nat.zero_le _
  | 1 :: _ => Nat.zero_le _
  | 2 :: xs => target_le xs
  | 3 :: xs => twos_le xs
  | (_+4) :: _ => Nat.zero_le _

theorem freeEnd : ∀ xs, noUnit xs ≤ inner xs
  | [] => Nat.le_refl _
  | [0] => Nat.zero_le _
  | [1] => Nat.zero_le _
  | [_+2] => Nat.le_refl _
  | 0 :: _ :: _ => Nat.zero_le _
  | 1 :: _ :: _ => Nat.zero_le _
  | (_+2) :: x :: xs => freeEnd (x :: xs)

theorem upper : ∀ xs, oneThree xs ≤ isolated xs
  | [] => Nat.zero_le _
  | 0 :: _ => Nat.zero_le _
  | 1 :: _ => Nat.zero_le _
  | 2 :: xs => Nat.le_trans (target_le xs) (freeEnd xs)
  | 3 :: xs => Nat.le_trans (twos_le xs) (freeEnd xs)
  | (_+4) :: _ => Nat.zero_le _

-- The negative part of [h_(3,2,...,2)] for a ribbon with one extra cut.
def slide (pre : List Nat) (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: xs => oneThree (pre ++ ((a+b) :: xs)) + slide (pre ++ [a]) b xs
def joins (pre : List Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => slide pre a xs

-- Record integer multiplicities (after clearing a common positive denominator).
inductive Term (k : Nat) where
  | short (c : Nat) (xs : List Nat) (len : xs.length = k)
  | long (c : Nat) (xs : List Nat) (len : xs.length = k+1)
variable {k : Nat}
def pos : List (Term k) → Nat
  | [] => 0
  | .short c xs _ :: ys => c * oneThree xs + pos ys
  | .long _ _ _ :: ys => pos ys
def neg : List (Term k) → Nat
  | [] => 0
  | .short _ _ _ :: ys => neg ys
  | .long c xs _ :: ys => c * joins [] xs + neg ys
def row : List (Term k) → Nat
  | [] => 0
  | .short c xs _ :: ys => c * isolated xs + row ys
  | .long _ _ _ :: ys => row ys

theorem cone : ∀ ys : List (Term k), pos ys ≤ row ys
  | [] => Nat.le_refl _
  | .short c xs _ :: ys =>
    Nat.add_le_add (Nat.mul_le_mul_left c (upper xs)) (cone ys)
  | .long _ _ _ :: ys => cone ys

-- Count independent sets of r positions on a line of length l.
def ways : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | 1, 1 => 1
  | 1, _+2 => 0
  | l+2, r+1 => ways (l+1) (r+1) + ways l r

theorem tooMany (m : Nat) : ∀ r, m < r → ways (m*2) r = 0 := by
  induction m with
  | zero => intro r h; cases r with
            | zero => exact False.elim (Nat.lt_irrefl _ h)
            | succ r => rfl
  | succ m ih =>
    intro r h
    cases r with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ r =>
      have a := Nat.lt_of_succ_lt_succ h
      rw [Nat.succ_mul, ways, ih r a]
      cases m with
      | zero =>
        cases r with
        | zero => exact False.elim (Nat.lt_irrefl _ a)
        | succ r => rfl
      | succ m =>
        rw [Nat.succ_mul, ways]
        have zz := ih _ (Nat.lt_trans a (Nat.lt_succ_self _))
        rw [show m*2 + 1 + 1 = m*2 + 2 from rfl, ← Nat.succ_mul m 2, zz]
        have b : ways (m*2+1) r = 0 := by
          have z := ih r a
          cases r with
          | zero => exact False.elim (Nat.not_lt_zero _ a)
          | succ r =>
            have z' := Eq.trans (congrArg (fun n => ways n (r+1)) (Nat.succ_mul m 2).symm) z
            exact Nat.eq_zero_of_add_eq_zero_right z'
        rw [b]

theorem unique (m : Nat) : ways (m*2+1) (m+1) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.succ_mul, ways, show m*2 + 1 + 1 = m*2 + 2 from rfl, ← Nat.succ_mul m 2, tooMany _ _ (Nat.lt_succ_self _), ih]

theorem even (m : Nat) : ways (m*2) m = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.succ_mul, ways, unique, ih, Nat.one_add]

-- k = m+2. The leading complete coefficient and the two-row coefficient cannot coexist.
theorem noExpansion (m d : Nat) (hd : 0 < d) (ys : List (Term (m+2)))
    (hc : pos ys = neg ys + d * (m+2))
    (ha : row ys = d * ways (m*2) m) : False := by
  have h := Nat.le_trans (Nat.le_of_eq hc.symm) (Nat.le_trans (cone ys) (Nat.le_of_eq ha))
  have u := Nat.le_trans (Nat.le_add_left (d * (m+2)) (neg ys)) h
  have z := Nat.le_trans u (Nat.le_of_eq (congrArg (fun x => d*x) (even m)))
  have j : d * (m+1) < d * (m+2) := by
    rw [Nat.mul_succ d (m+1)]
    exact Nat.lt_add_of_pos_right hd
  exact Nat.not_le_of_gt j z

-- Indicator of an even-degree contribution from a clique of the specified order.
def hit (t r : Nat) := if r = t+1 then 1 else 0
def amount (t : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => hit t r + amount t rs

theorem sumHit (t : Nat) (xs ys : List Nat) :
    amount t (xs ++ ys) = amount t xs + amount t ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append, amount, amount, ih, Nat.add_assoc]

theorem repeatHit (t r v : Nat) (h : r ≠ t+1) :
    amount t (List.replicate v r) = 0 := by
  induction v with
  | zero => rfl
  | succ v ih => rw [List.replicate_succ, amount, ih, hit, ite_eq_right h]

theorem noCommonCure (r u v : Nat) :
    let xs := List.replicate u 1 ++ List.replicate v r
    amount 2 xs = 0 ∨ amount 4 xs = 0 := by
  intro xs
  by_cases e : r = 3
  · right
    unfold xs
    rw [e, sumHit, repeatHit _ _ _ (by decide), repeatHit _ _ _ (by decide)]
  · left
    unfold xs
    rw [sumHit, repeatHit _ _ _ (by decide), repeatHit _ _ _ e]

#print axioms twos_le
#print axioms target_le
#print axioms freeEnd
#print axioms upper
#print axioms cone
#print axioms tooMany
#print axioms unique
#print axioms even
#print axioms noExpansion
#print axioms sumHit
#print axioms repeatHit
#print axioms noCommonCure
end RibbonSchur.BalanceArithmetic
