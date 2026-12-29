import RibbonSchur.Faces
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 5000000
namespace RibbonSchur
open Algebra

open OrderedField
variable {R : Type} [OrderedField R] {k : Nat} {F : Space (1+k) R → Prop}
variable {X : Cut} {f : Space (1+k) R}

theorem no_interior (h : Facet F) (m : F f) (p : ∀ Y, 0<slack f Y) : False := by
  obtain ⟨a,L,_,⟨u,b⟩,s⟩ := h
  have all (v) (c : Cone v) : F v := face_absorb a m c (fun Y e => False.elim (nePos (p Y) e))
  obtain ⟨v,w,i,j,q⟩ := full_span u
  exact nePos (positive (R:=R)) (b.symm.trans ((s u).mp ⟨v,w,all v i,all w j,q⟩))

theorem contains_exposure (h : Facet F) (m : F f) (e : Exposes X f) :
    SameFace F (wall X) := by
  intro g
  constructor
  · intro u
    have c := h.1.inside u
    refine ⟨c,?_⟩
    cases splitLe (c X) with
    | inl a => exact a.symm
    | inr a =>
      apply False.elim
      apply no_interior h (h.1.add m u)
      intro Y
      rw [slack_plus]
      cases sameOr k X Y with
      | inl q => rw [slack_same q g]; exact plusPos' (e.1 _) a
      | inr q => exact plusPos ((e.2 Y).2 q) (c _)
  · rintro ⟨c,z⟩
    exact face_absorb h.1 m c (fun Y u => (slack_same ((e.2 Y).1.mp u) g).trans z)

-- Either a given wall equals the facet, or a member of the facet
-- witnesses positive slack there. The test is a scalar equality.
theorem wall_or_positive (h : Facet F) (X : Cut) :
    SameFace F (wall X) ∨ ∃ v, F v ∧ 0<slack v X := by
  obtain ⟨f,e⟩ := exposes R k X
  obtain ⟨L,l,_,s⟩ := h.2
  cases eqChoice (L f) 0 with
  | inl z => exact .inl (contains_exposure h (face_span h.1 e.1 ((s f).mpr z)) e)
  | inr u =>
    obtain ⟨t,b⟩ := solveMul u (L (uniform k))
    have r : ConeSpan F (minus (uniform k) (scale t f)) :=
      (s _).mpr (by rw [map_minus l,l.mul,b,rsub_self])
    obtain ⟨v,w,i,j,q⟩ := r
    have a := slack_ext q X
    rw [slack_minus,slack_minus,eval_uniform,slack_scale,(e.2 X).1.mpr (sameRefl _ _),rmul_zero] at a
    have y : slack v X=volume R k+slack w X := by lin_eq a.symm
    exact .inr ⟨v,i,by rw [y]; exact plusPos (volume_pos k) (h.1.inside j X)⟩

theorem cover_or_positive (h : Facet F) (l : List Cut) :
    (∃ X, SameFace F (wall X)) ∨ ∃ v, F v ∧ ∀ X, X∈l → 0<slack v X := by
  induction l with
  | nil => exact .inr ⟨_,h.1.zero,fun _ m => by cases m⟩
  | cons X t ih =>
    cases ih with
    | inl a => exact .inl a
    | inr v =>
      obtain ⟨g,u,q⟩ := v
      cases wall_or_positive h X with
      | inl a => exact .inl ⟨X,a⟩
      | inr w =>
        obtain ⟨f,i,p⟩ := w
        refine .inr ⟨_,h.1.add i u,?_⟩
        intro Y m
        rw [slack_plus]
        cases m with
        | head => exact plusPos p (h.1.inside u _)
        | tail _ b => exact plusPos' (h.1.inside i _) (q _ b)

theorem every_facet (h : Facet F) : ∃ X, SameFace F (wall X) := by
  cases cover_or_positive h (grid (1+k+1)) with
  | inl a => exact a
  | inr u =>
    obtain ⟨v,b,p⟩ := u
    apply False.elim
    apply no_interior h b
    intro X
    obtain ⟨Y,m,e⟩ := grid_counts (Nat.add_pos_left Nat.one_pos k) X
    rw [← slack_same e]
    exact p _ m

-- A bijection on equivalence classes, with both equalities expressed pointwise.
theorem btvw_part1 (R : Type) [OrderedField R] (k : Nat) :
    (∀ X, Facet (wall X : Space (1+k) R → Prop)) ∧
    (∀ X Y, SameFace (wall X : Space (1+k) R → Prop) (wall Y) ↔ EqualCounts (1+k) X Y) ∧
    (∀ F : Space (1+k) R → Prop, Facet F →
        ∃ X, SameFace F (wall X) ∧ ∀ Y, SameFace F (wall Y) → EqualCounts (1+k) X Y) := by
  refine ⟨wall_facet R k,wall_same R k,?_⟩
  intro F h
  obtain ⟨X,u⟩ := every_facet h
  exact ⟨X,u,fun Y v => (wall_same R k X Y).mp (fun g => (u g).symm.trans (v g))⟩

theorem conjecture61 (R : Type) [OrderedField R] (k : Nat) :
    (∀ X, Facet (wall X : Space (1+k) R → Prop)) ∧
    (∀ F : Space (1+k) R → Prop, Facet F →
      ∃ X, ∀ Y, SameFace F (wall Y) ↔ EqualCounts (1+k) X Y) ∧
    (∀ X, ∃ g : Space (1+k) R, slack g X<0 ∧ ∀ Y, ¬EqualCounts (1+k) X Y → 0<slack g Y) ∧
    (∀ X (w : Sample R), Positive w → mix (fun _ => 1) w=1 →
      (∀ a : Part (1+k), mix (fun Y => inventory (1+k) Y a) w=inventory (1+k) X a) →
      ∀ e, e∈w → EqualCounts (1+k) X e.1) ∧
    (∀ X (w : Sample R), Positive w → Represents k X w →
      mix (fun _ => 1) w=1 ∧ ∀ e, e∈w → EqualCounts (1+k) X e.1) := by
  obtain ⟨a,b,c⟩ := btvw_part1 R k
  refine ⟨a,?_,btvw_part2 R k,fun _ _ => btvw_part3 (Nat.add_pos_left Nat.one_pos k),
    fun _ _ => ribbon_extreme_R⟩
  intro F h
  obtain ⟨X,u,d⟩ := c F h
  exact ⟨X,fun Y => ⟨d Y,fun e g => (u g).trans ((b X Y).mpr e g)⟩⟩

end RibbonSchur
