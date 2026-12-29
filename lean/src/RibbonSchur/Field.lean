import RibbonSchur.AlgebraOrder
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 5000000
namespace RibbonSchur
open Algebra

class Numerals (R : Type) where
  lit : ∀ n, OfNat R n
attribute [instance_reducible, instance] Numerals.lit

-- Only algebraic and order laws. Inverses need not be supplied as data.
class OrderedField (R : Type) extends Add R, Mul R, Neg R, Sub R, Numerals R, LE R, LT R where
  ringLaws : CRing R
  refl : ∀ x : R, x ≤ x
  trans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  antisymm : ∀ {x y : R}, x ≤ y → y ≤ x → x = y
  compare : ∀ x y : R, x ≤ y ∨ y < x
  splitLe : ∀ {x y : R}, x ≤ y → x = y ∨ x < y
  weak : ∀ {x y : R}, x < y → x ≤ y
  strict : ∀ {x y : R}, x < y → ¬ y ≤ x
  addLe : ∀ {x y a b : R}, x ≤ y → a ≤ b → x+a ≤ y+b
  mulPos : ∀ {x y : R}, 0 < x → 0 < y → 0 < x*y
  positive : (0 : R) < 1
  inverse : ∀ x : R, x ≠ 0 → ∃ y : R, x*y = 1
attribute [instance] OrderedField.ringLaws

-- A concrete model, with all laws proved from the rational representation.
@[instance_reducible] def rationalField : OrderedField Q where
  toAdd := inferInstance
  toMul := inferInstance
  toNeg := inferInstance
  toSub := inferInstance
  toNumerals := ⟨fun _ => inferInstance⟩
  toLE := inferInstance
  toLT := inferInstance
  ringLaws := inferInstance
  refl := qle_refl
  trans := qle_trans
  antisymm := qle_antisymm
  compare := qle_or_lt
  splitLe := qeq_or_lt
  weak := qle_of_lt
  strict := fun h e => qnot_lt e h
  addLe := qadd_le_add
  mulPos := qmul_pos
  positive := qzero_lt_one
  inverse := fun x h => ⟨x⁻¹,qmul_inv h⟩

open OrderedField
variable {R : Type} [OrderedField R] {a b c d : R}

theorem leEq (h : a=b) : a≤b := h ▸ refl _
theorem nePos (h : 0<a) : a≠0 := fun e => strict h (leEq e)
theorem ltLe (h : a<b) (k : b≤c) : a<c :=
  (splitLe (trans (weak h) k)).elim (fun e => False.elim (strict h (trans k (leEq e.symm)))) id
theorem leLt (h : a≤b) (k : b<c) : a<c :=
  (splitLe (trans h (weak k))).elim (fun e => False.elim (strict k (trans (leEq e.symm) h))) id
theorem eqChoice (a b : R) : a=b ∨ a≠b := by
  cases OrderedField.compare a b with
  | inl h => exact (splitLe h).elim Or.inl (fun u => .inr (fun e => strict u (leEq e.symm)))
  | inr h => exact .inr (fun e => strict h (leEq e))
theorem plusNN (p : 0≤a) (q : 0≤b) : 0≤a+b := by
  have h := addLe p q
  rw [CRing.zero_add] at h
  exact h
theorem plusPos (p : 0<a) (q : 0≤b) : 0<a+b := by
  have h := addLe (refl a) q
  rw [radd_zero] at h
  exact ltLe p h
theorem plusPos' (p : 0≤a) (q : 0<b) : 0<a+b := by
  rw [CRing.add_comm]
  exact plusPos q p
theorem mulNN (p : 0≤a) (q : 0≤b) : 0≤a*b := by
  cases splitLe p with
  | inl e => rw [← e,rzero_mul]; exact refl _
  | inr x =>
    cases splitLe q with
    | inl e => rw [← e,rmul_zero]; exact refl _
    | inr y => exact weak (mulPos x y)
theorem subNN (p : a≤b) : 0≤b-a := by
  have h := addLe p (refl (-a))
  rw [radd_neg,← CRing.sub_eq] at h
  exact h
theorem subPos (p : a<b) : 0<b-a := by
  cases splitLe (subNN (weak p)) with
  | inl e => exact False.elim (strict p (leEq (req_of_sub_zero e.symm)))
  | inr h => exact h
theorem ncNN (n : Nat) : (0:R)≤nc n := by
  induction n with
  | zero => exact refl _
  | succ n ih =>
    rw [show (nc (n+1):R)=nc n+1 from CRing.nat_succ n]
    exact plusNN ih (weak positive)
theorem ncStrict {i j : Nat} (h : i<j) : (nc i:R)<nc j := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  rw [← hd,nc_add,show (nc (i+1):R)=nc i+1 from CRing.nat_succ i]
  have u : (nc i:R)<nc i+1 := by
    have v : (nc i:R) ≤ nc i+1 := by
      have w := addLe (refl (nc i:R)) (weak positive)
      rw [radd_zero] at w
      exact w
    exact (splitLe v).elim (fun e => False.elim (nePos positive
      (radd_left_cancel (e.symm.trans (radd_zero _).symm)))) id
  have w := addLe (refl ((nc i:R)+1)) (ncNN d)
  rw [radd_zero] at w
  exact ltLe u w

theorem solveMul (h : a≠0) (b : R) : ∃ t : R, t*a=b := by
  obtain ⟨y,p⟩ := inverse _ h
  exact ⟨b*y,by rw [CRing.mul_assoc,CRing.mul_comm y,p,rmul_one]⟩
theorem cancelMul (p : a≠0) (h : b*a=c*a) : b=c := by
  obtain ⟨y,t⟩ := inverse _ p
  have v := congrArg (· * y) h
  rw [CRing.mul_assoc,CRing.mul_assoc,t,rmul_one,rmul_one] at v
  exact v

end RibbonSchur
