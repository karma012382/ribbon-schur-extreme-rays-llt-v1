import RibbonSchur.AlgebraRat
set_option genInjectivity false
set_option genCtorIdx false

namespace RibbonSchur.Algebra

theorem qle_iff_sub (a b : Q) : a ≤ b ↔ 0 ≤ b - a :=
  (Q.le_iff_nn a b).trans (Q.nn_iff (b - a)).symm

theorem qle_of_diff {a b c d : Q} (h : c ≤ d) (e : b - a = d - c) : a ≤ b :=
  (qle_iff_sub a b).2 (by rw [e]; exact (qle_iff_sub c d).1 h)

macro "lin_le " h:term : tactic => `(tactic| exact qle_of_diff $h (by ring))

theorem qle_refl (a : Q) : a ≤ a :=
  (qle_iff_sub a a).2 (by rw [rsub_self]; exact Q.ofNat_nonneg 0)

theorem qle_of_eq {a b : Q} (h : a = b) : a ≤ b := by rw [h]; exact qle_refl b

theorem qadd_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Q.nonneg_add ha hb

theorem qmul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Q.nonneg_mul ha hb

theorem qadd_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h := qadd_nonneg ((qle_iff_sub a b).1 h1) ((qle_iff_sub c d).1 h2)
  lin_le h

theorem qle_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  lin_le qadd_le_add h1 h2

theorem qle_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  have h3 := (qle_iff_sub a b).1 h1
  have h4 := (qle_iff_sub b a).1 h2
  have e : a - b = -(b - a) := by ring
  rw [e] at h4
  exact (req_of_sub_zero (Q.nonneg_antisymm h3 h4)).symm

theorem qle_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  cases Q.nonneg_total (b - a) with
  | inl h => exact Or.inl ((qle_iff_sub a b).2 h)
  | inr h =>
    refine Or.inr ((qle_iff_sub b a).2 ?_)
    have e : a - b = -(b - a) := by ring
    rw [e]; exact h

theorem qlt_iff (a b : Q) : a < b ↔ ¬ b ≤ a := Q.lt_iff_not_le a b

theorem qle_or_lt (a b : Q) : a ≤ b ∨ b < a := by
  by_cases h : a ≤ b
  · exact Or.inl h
  · exact Or.inr ((qlt_iff b a).2 h)

theorem qle_of_lt {a b : Q} (h : a < b) : a ≤ b := by
  cases qle_total a b with
  | inl h1 => exact h1
  | inr h1 => exact absurd h1 ((qlt_iff a b).1 h)

theorem qlt_irrefl (a : Q) : ¬ a < a := fun h => (qlt_iff a a).1 h (qle_refl a)

theorem qnot_lt {a b : Q} (h : a ≤ b) : ¬ b < a := fun h1 => (qlt_iff b a).1 h1 h

theorem qle_of_not_lt {a b : Q} (h : ¬ b < a) : a ≤ b := by
  cases qle_or_lt a b with
  | inl h1 => exact h1
  | inr h1 => exact absurd h1 h

theorem qlt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  (qlt_iff a c).2 (fun h => (qlt_iff a b).1 h1 (qle_trans h2 h))

theorem qlt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  (qlt_iff a c).2 (fun h => (qlt_iff b c).1 h2 (qle_trans h h1))

theorem qlt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c := qlt_of_lt_of_le h1 (qle_of_lt h2)

theorem qne_of_lt {a b : Q} (h : a < b) : a ≠ b := fun e => qlt_irrefl b (by rw [e] at h; exact h)

theorem qne_of_gt {a b : Q} (h : a < b) : b ≠ a := fun e => qne_of_lt h e.symm

theorem qlt_of_le_of_ne {a b : Q} (h : a ≤ b) (hn : a ≠ b) : a < b :=
  (qlt_iff a b).2 (fun h1 => hn (qle_antisymm h h1))

theorem qeq_or_lt {a b : Q} (h : a ≤ b) : a = b ∨ a < b := by
  by_cases e : a = b
  · exact Or.inl e
  · exact Or.inr (qlt_of_le_of_ne h e)

theorem qlt_iff_sub (a b : Q) : a < b ↔ 0 < b - a := by
  constructor
  · intro h
    refine (qlt_iff _ _).2 (fun h1 => (qlt_iff a b).1 h ?_)
    lin_le h1
  · intro h
    refine (qlt_iff _ _).2 (fun h1 => (qlt_iff _ _).1 h ?_)
    lin_le h1

theorem qlt_of_diff {a b c d : Q} (h : c < d) (e : b - a = d - c) : a < b :=
  (qlt_iff_sub a b).2 (by rw [e]; exact (qlt_iff_sub c d).1 h)

macro "lin_lt " h:term : tactic => `(tactic| exact qlt_of_diff $h (by ring))

theorem qadd_lt_add_left {a b : Q} (c : Q) (h : a < b) : c + a < c + b := by lin_lt h

theorem qadd_lt_add_of_lt_of_le {a b c d : Q} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d := by
  refine qlt_of_lt_of_le (b := b + c) ?_ ?_
  · lin_lt h1
  · lin_le h2

theorem qadd_lt_add_of_le_of_lt {a b c d : Q} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d := by
  lin_lt qadd_lt_add_of_lt_of_le h2 h1

theorem qadd_pos_of_pos_of_nonneg {a b : Q} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  lin_lt qadd_lt_add_of_lt_of_le ha hb

theorem qadd_pos_of_nonneg_of_pos {a b : Q} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  lin_lt qadd_lt_add_of_le_of_lt ha hb

theorem qzero_lt_one : (0 : Q) < 1 := by decide +kernel
theorem qzero_le_one : (0 : Q) ≤ 1 := by decide +kernel
theorem qone_ne_zero : (1 : Q) ≠ 0 := by decide +kernel
theorem qzero_lt_two : (0 : Q) < 2 := by decide +kernel
theorem qtwo_ne_zero : (2 : Q) ≠ 0 := by decide +kernel

theorem qmul_inv {a : Q} (h : a ≠ 0) : a * a⁻¹ = 1 := Q.mul_inv_cancel h

theorem qinv_mul {a : Q} (h : a ≠ 0) : a⁻¹ * a = 1 := by rw [CRing.mul_comm]; exact qmul_inv h

theorem qinv_zero : (0 : Q)⁻¹ = 0 := by decide +kernel
theorem qinv_one : (1 : Q)⁻¹ = 1 := by decide +kernel

theorem qmul_eq_zero {a b : Q} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · refine Or.inr ?_
    calc b = 1 * b := by ring
      _ = a⁻¹ * a * b := by rw [qinv_mul ha]
      _ = a⁻¹ * (a * b) := by ring
      _ = 0 := by rw [h, rmul_zero]

theorem qmul_ne_zero {a b : Q} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  cases qmul_eq_zero h with
  | inl h => exact ha h
  | inr h => exact hb h

theorem qmul_left_cancel {a b c : Q} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h1 : c * (a - b) = 0 := by lin_eq h
  cases qmul_eq_zero h1 with
  | inl h2 => exact absurd h2 hc
  | inr h2 => exact req_of_sub_zero h2

theorem qmul_right_cancel {a b c : Q} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [CRing.mul_comm a, CRing.mul_comm b] at h; exact qmul_left_cancel hc h

theorem qmul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  qlt_of_le_of_ne (qmul_nonneg (qle_of_lt ha) (qle_of_lt hb))
    (fun h => qmul_ne_zero (qne_of_gt ha) (qne_of_gt hb) h.symm)

theorem qmul_le_mul_left {a b c : Q} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  lin_le qmul_nonneg hc ((qle_iff_sub a b).1 h)

theorem qmul_le_mul_right {a b c : Q} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  lin_le qmul_nonneg hc ((qle_iff_sub a b).1 h)

theorem qmul_le_mul {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * d :=
  qle_trans (qmul_le_mul_right hc h1) (qmul_le_mul_left hb h2)

theorem qmul_lt_mul_left {a b c : Q} (hc : 0 < c) (h : a < b) : c * a < c * b := by
  lin_lt qmul_pos hc ((qlt_iff_sub a b).1 h)

theorem qmul_lt_mul_right {a b c : Q} (hc : 0 < c) (h : a < b) : a * c < b * c := by
  lin_lt qmul_pos hc ((qlt_iff_sub a b).1 h)

theorem qle_of_mul_le_mul_left {a b c : Q} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  cases qle_or_lt a b with
  | inl h1 => exact h1
  | inr h1 => exact absurd (qmul_lt_mul_left hc h1) (qnot_lt h)

theorem qlt_of_mul_lt_mul_left {a b c : Q} (hc : 0 ≤ c) (h : c * a < c * b) : a < b := by
  cases qle_or_lt b a with
  | inr h1 => exact h1
  | inl h1 => exact absurd h (qnot_lt (qmul_le_mul_left hc h1))

theorem qpos_of_mul_pos {a b : Q} (ha : 0 ≤ a) (h : 0 < a * b) : 0 < b := by
  apply qlt_of_mul_lt_mul_left ha
  rw [rmul_zero]; exact h

theorem qpos_of_mul_pos' {a b : Q} (hb : 0 ≤ b) (h : 0 < a * b) : 0 < a := by
  rw [CRing.mul_comm] at h; exact qpos_of_mul_pos hb h

theorem qinv_pos {a : Q} (h : 0 < a) : 0 < a⁻¹ := by
  apply qpos_of_mul_pos (qle_of_lt h)
  rw [qmul_inv (qne_of_gt h)]; exact qzero_lt_one

theorem qinv_nonneg {a : Q} (h : 0 ≤ a) : 0 ≤ a⁻¹ := by
  cases qeq_or_lt h with
  | inl e => rw [← e, qinv_zero]; exact qle_refl 0
  | inr l => exact qle_of_lt (qinv_pos l)

theorem qdiv_eq (a b : Q) : a / b = a * b⁻¹ := rfl

instance reifyDiv (ρ ρ1 ρ2 : List Q) (x y : Q) (a b : Ex) [h1 : Reify ρ x a ρ1]
    [h2 : Reify ρ1 y⁻¹ b ρ2] : Reify ρ (x / y) (.mul a b) ρ2 :=
  reifyMul ρ ρ1 ρ2 x y⁻¹ a b

theorem qdiv_mul_cancel {b : Q} (a : Q) (h : b ≠ 0) : a / b * b = a := by
  lin_eq congrArg (a * ·) (qinv_mul h)

theorem qmul_div_cancel {b : Q} (a : Q) (h : b ≠ 0) : b * (a / b) = a := by
  lin_eq congrArg (a * ·) (qinv_mul h)

theorem qdiv_self {a : Q} (h : a ≠ 0) : a / a = 1 := qmul_inv h

theorem qeq_div_iff {a b c : Q} (h : c ≠ 0) (e : a * c = b) : a = b / c := by
  apply qmul_right_cancel h
  rw [e, qdiv_mul_cancel b h]

theorem qdiv_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := qmul_pos ha (qinv_pos hb)

theorem qdiv_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b :=
  qmul_nonneg ha (qinv_nonneg hb)

theorem qdiv_le_of_le_mul {a b c : Q} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  apply qle_of_mul_le_mul_left hc
  rw [qmul_div_cancel a (qne_of_gt hc), CRing.mul_comm]; exact h

theorem qlt_div_of_mul_lt {a b c : Q} (hc : 0 < c) (h : a * c < b) : a < b / c := by
  apply qlt_of_mul_lt_mul_left (qle_of_lt hc)
  rw [qmul_div_cancel b (qne_of_gt hc), CRing.mul_comm]; exact h

theorem qdiv_lt_of_lt_mul {a b c : Q} (hc : 0 < c) (h : a < b * c) : a / c < b := by
  apply qlt_of_mul_lt_mul_left (qle_of_lt hc)
  rw [qmul_div_cancel a (qne_of_gt hc), CRing.mul_comm]; exact h

theorem qtwo_inv : (2 : Q) * 2⁻¹ = 1 := by decide +kernel
theorem qtwo_inv_pos : (0 : Q) < 2⁻¹ := by decide +kernel

theorem qhalf_add (a : Q) : a / 2 + a / 2 = a := by lin_eq congrArg (a * ·) qtwo_inv

theorem qcast_zero : ((0 : Nat) : Q) = 0 := rfl

theorem qcast_one : ((1 : Nat) : Q) = 1 := rfl

theorem qcast_succ (n : Nat) : ((n + 1 : Nat) : Q) = (n : Q) + 1 := CRing.nat_succ (R := Q) n

theorem qcast_add (m n : Nat) : ((m + n : Nat) : Q) = (m : Q) + n := nc_add (R := Q) m n

theorem qcast_mul (m n : Nat) : ((m * n : Nat) : Q) = (m : Q) * n := nc_mul (R := Q) m n

theorem qcast_nonneg (n : Nat) : (0 : Q) ≤ n := Q.ofNat_nonneg n

theorem qcast_pos {n : Nat} (h : 0 < n) : (0 : Q) < n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  show (0 : Q) < ((m + 1 : Nat) : Q)
  rw [qcast_succ]
  exact qadd_pos_of_nonneg_of_pos (qcast_nonneg m) qzero_lt_one

theorem qcast_le {m n : Nat} (h : m ≤ n) : (m : Q) ≤ n := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  rw [qcast_add]
  lin_le qcast_nonneg d

theorem qcast_inj {m n : Nat} (h : (m : Q) = n) : m = n := by
  cases Nat.lt_trichotomy m n with
  | inl h1 =>
    obtain ⟨d, hd⟩ := Nat.le.dest h1
    exfalso
    rw [← hd, qcast_add, qcast_succ] at h
    have h2 : (0 : Q) < 1 + (d : Q) := qadd_pos_of_pos_of_nonneg qzero_lt_one (qcast_nonneg d)
    have h3 : (1 : Q) + (d : Q) = 0 := by lin_eq h.symm
    exact qne_of_gt h2 h3
  | inr h1 =>
    cases h1 with
    | inl h1 => exact h1
    | inr h1 =>
      obtain ⟨d, hd⟩ := Nat.le.dest h1
      exfalso
      rw [← hd, qcast_add, qcast_succ] at h
      have h2 : (0 : Q) < 1 + (d : Q) := qadd_pos_of_pos_of_nonneg qzero_lt_one (qcast_nonneg d)
      have h3 : (1 : Q) + (d : Q) = 0 := by lin_eq h
      exact qne_of_gt h2 h3
end RibbonSchur.Algebra
