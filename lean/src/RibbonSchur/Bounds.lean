import RibbonSchur.Avg
import RibbonSchur.AlgebraOrder
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur

open RibbonSchur.Algebra
abbrev Scalar := RibbonSchur.Algebra.Q
variable {α : Type} {a b c d : Scalar}

-- A maximum over an explicitly restricted finite family, including the empty case.
theorem peak (T : List α) (A F : α → Scalar) :
    (∀ x, x ∈ T → ¬ 0 < A x) ∨
    ∃ x, x ∈ T ∧ 0 < A x ∧ ∀ y, y ∈ T → 0 < A y → F y ≤ F x := by
  induction T with
  | nil => exact .inl (fun _ h => by cases h)
  | cons x T ih =>
    cases qle_or_lt (A x) 0 with
    | inl n =>
      cases ih with
      | inl h =>
        left
        intro y hy
        cases hy with
        | head => exact qnot_lt n
        | tail _ v => exact h _ v
      | inr h =>
        obtain ⟨y,hy,p,r⟩ := h
        refine .inr ⟨y,.tail _ hy,p,?_⟩
        intro z hz o
        cases hz with
        | head => exact False.elim (qnot_lt n o)
        | tail _ v => exact r _ v o
    | inr p =>
      right
      cases ih with
      | inl h =>
        refine ⟨x,.head _,p,?_⟩
        intro y hy o
        cases hy with
        | head => exact qle_refl _
        | tail _ v => exact False.elim (h _ v o)
      | inr h =>
        obtain ⟨y,hy,u,r⟩ := h
        cases qle_total (F x) (F y) with
        | inl e =>
          refine ⟨y,.tail _ hy,u,?_⟩
          intro z hz o
          cases hz with
          | head => exact e
          | tail _ v => exact r _ v o
        | inr e =>
          refine ⟨x,.head _,p,?_⟩
          intro z hz o
          cases hz with
          | head => exact qle_refl _
          | tail _ v => exact qle_trans (r _ v o) e

theorem rational_gap (h : a<b) : ∃ x, a<x ∧ x<b := by
  have hh : a/2 < b/2 := qmul_lt_mul_right qtwo_inv_pos h
  refine ⟨a/2 + b/2,?_,?_⟩
  · exact qlt_of_le_of_lt (qle_of_eq (qhalf_add _).symm) (qadd_lt_add_left _ hh)
  · exact qlt_of_lt_of_le (qadd_lt_add_of_lt_of_le hh (qle_refl _)) (qle_of_eq (qhalf_add _))

theorem bounds (T : List α) (A L H : α → Scalar)
    (ok : ∀ x, x ∈ T → 0<A x → ∀ y, y ∈ T → 0< -A y → L x < H y) :
    ∃ w, (∀ x, x ∈ T → 0<A x → L x < w) ∧ (∀ y, y ∈ T → 0< -A y → w < H y) := by
  cases peak T A L with
  | inl h =>
    cases peak T (fun y => -A y) (fun y => -H y) with
    | inl g => exact ⟨0,fun x p q => False.elim (h x p q),fun y p q => False.elim (g y p q)⟩
    | inr g =>
      obtain ⟨y,_,_,r⟩ := g
      refine ⟨H y-1,fun x p q => False.elim (h x p q),?_⟩
      intro z p q
      exact qlt_of_lt_of_le (b:=H y) (by lin_lt qzero_lt_one) (by lin_le r z p q)
  | inr h =>
    obtain ⟨x,hx,o,f⟩ := h
    cases peak T (fun y => -A y) (fun y => -H y) with
    | inl g =>
      refine ⟨L x+1,?_,fun y p q => False.elim (g y p q)⟩
      exact fun z p q => qlt_of_le_of_lt (f z p q) (by lin_lt qzero_lt_one)
    | inr g =>
      obtain ⟨y,hy,u,r⟩ := g
      obtain ⟨w,i,j⟩ := rational_gap (ok x hx o y hy u)
      exact ⟨w,fun z p q => qlt_of_le_of_lt (f z p q) i,
        fun z p q => qlt_of_lt_of_le j (by lin_le r z p q)⟩

theorem cross_bounds (ha : 0<a) (hb : 0<b) (v : 0<b*c+a*d) : -c / a < d / b := by
  apply qdiv_lt_of_lt_mul ha
  apply qlt_of_mul_lt_mul_left (qle_of_lt hb)
  rw [← CRing.mul_assoc,qmul_div_cancel _ (qne_of_gt hb)]
  lin_lt v

theorem lift_bounds (T : List α) (A F : α → Scalar)
    (zero : ∀ x, x ∈ T → A x = 0 → 0<F x)
    (pair : ∀ x, x ∈ T → 0<A x → ∀ y, y ∈ T → 0< -A y → 0< -A y*F x+A x*F y) :
    ∃ w, ∀ x, x ∈ T → 0<w*A x+F x := by
  obtain ⟨w,lo,hi⟩ := bounds T A (fun x => -F x / A x) (fun y => F y / -A y)
    (fun x hx u y hy v => cross_bounds u v (pair x hx u y hy v))
  refine ⟨w,?_⟩
  intro x hx
  cases qle_or_lt (A x) 0 with
  | inr u =>
    have p := qmul_lt_mul_right u (lo x hx u)
    rw [qdiv_mul_cancel _ (qne_of_gt u)] at p
    lin_lt p
  | inl n =>
    cases qeq_or_lt n with
    | inl e =>
      rw [e,rmul_zero,CRing.zero_add]
      exact zero x hx e
    | inr o =>
      have u : 0< -A x := by lin_lt o
      have p := qmul_lt_mul_right u (hi x hx u)
      rw [qdiv_mul_cancel _ (qne_of_gt u)] at p
      lin_lt p
end RibbonSchur
