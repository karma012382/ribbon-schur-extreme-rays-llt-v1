import RibbonSchur.Exposure
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 5000000
namespace RibbonSchur
open Algebra

open OrderedField
variable {R : Type} [OrderedField R] {k n : Nat}
variable {f g z : Space (1+k) R} {X Y : Cut}

-- Equality of vectors and of subsets is pointwise throughout.
structure LinearForm (L : Space n R → R) : Prop where
  ext : ∀ {f g}, VEq f g → L f=L g
  add : ∀ f g, L (plus f g)=L f+L g
  mul : ∀ t f, L (scale t f)=t*L f

theorem map_minus {L : Space n R → R} (l : LinearForm L) (u v : Space n R) :
    L (minus u v)=L u-L v := by
  have eq : VEq (minus u v) (plus u (scale (-1) v)) := by
    intro a
    unfold plus minus scale
    ring
  rw [l.ext eq,l.add,l.mul]; ring

def ConeSpan (F : Space n R → Prop) (v : Space n R) :=
  ∃ a b, F a ∧ F b ∧ VEq v (minus a b)

-- The span of a cone is its set of differences. Codimension one means
-- this span is the kernel of a split linear map onto the scalar field.
def CodimOne (F : Space n R → Prop) :=
  ∃ L : Space n R → R, LinearForm L ∧ (∃ u, L u=1) ∧ ∀ v, ConeSpan F v ↔ L v=0

structure Face (F : Space (1+k) R → Prop) : Prop where
  ext : ∀ {u v}, VEq u v → F u → F v
  inside : ∀ {u}, F u → Cone u
  zero : F nullVec
  add : ∀ {u v}, F u → F v → F (plus u v)
  mul : ∀ {u} {t : R}, 0≤t → F u → F (scale t u)
  summand : ∀ {u v}, Cone u → Cone v → F (plus u v) → F u

def Facet (F : Space (1+k) R → Prop) := Face F ∧ CodimOne F
def SameFace (F G : Space n R → Prop) := ∀ v, F v ↔ G v
def wall (X : Cut) (v : Space (1+k) R) := Cone v ∧ slack v X=0

theorem cone_add (a : Cone f) (b : Cone g) : Cone (plus f g) := by
  intro Y
  rw [slack_plus]
  exact plusNN (a Y) (b Y)
theorem cone_mul {t : R} (p : 0≤t) (a : Cone f) : Cone (scale t f) := by
  intro Y
  rw [slack_scale]
  exact mulNN p (a Y)

theorem wall_face (R : Type) [OrderedField R] (k : Nat) (X : Cut) :
    Face (wall X : Space (1+k) R → Prop) where
  ext := by
    rintro u v e ⟨h,z⟩
    exact ⟨fun Y => by rw [← slack_ext e]; exact h Y,(slack_ext e X).symm.trans z⟩
  inside := fun h => h.1
  zero := ⟨fun Y => leEq (slack_zero Y).symm,slack_zero _⟩
  add := by
    rintro u v ⟨a,e⟩ ⟨b,h⟩
    exact ⟨cone_add a b,by rw [slack_plus,e,h,radd_zero]⟩
  mul := by
    rintro u t p ⟨a,e⟩
    exact ⟨cone_mul p a,by rw [slack_scale,e,rmul_zero]⟩
  summand := by
    rintro u v a b ⟨_,e⟩
    rw [slack_plus] at e
    cases splitLe (a X) with
    | inl h => exact ⟨a,h.symm⟩
    | inr h => exact False.elim (nePos (plusPos h (b X)) e)

-- Absorb any perturbation that vanishes on the active rows.
theorem absorb (a : Cone f) (g : Space (1+k) R) (u : ∀ Y, slack f Y=0 → slack g Y=0) :
    ∃ t : R, 0<t ∧ Cone (plus (scale t f) g) := by
  obtain ⟨t,h,p⟩ := dominate f g
  refine ⟨t,h,?_⟩
  intro Y
  rw [slack_plus,slack_scale]
  cases splitLe (a Y) with
  | inl e =>
    rw [u Y e.symm,← e,rmul_zero,radd_zero]
    exact refl _
  | inr b => exact weak (p _ b)

theorem full_span (v : Space (1+k) R) : ConeSpan Cone v := by
  have a : Cone (uniform (R:=R) k) := fun Y => by rw [eval_uniform]; exact weak (volume_pos k)
  obtain ⟨t,p,h⟩ := absorb a v (fun Y e => False.elim
    (nePos (volume_pos (R:=R) k) ((eval_uniform k Y).symm.trans e)))
  refine ⟨_,_,h,cone_mul (weak p) a,?_⟩
  intro b
  unfold minus plus
  ring

variable {F : Space (1+k) R → Prop}
theorem span_self (fF : Face F) (h : F f) : ConeSpan F f := by
  refine ⟨f,nullVec,h,fF.zero,?_⟩
  intro b
  unfold minus nullVec
  ring
theorem face_span (fF : Face F) (c : Cone f) (h : ConeSpan F f) : F f := by
  obtain ⟨a,b,p,q,v⟩ := h
  apply fF.summand c (fF.inside q)
  apply fF.ext _ p
  intro i
  unfold plus
  rw [v i,minus]; ring

theorem face_absorb (fF : Face F) (h : F f) (c : Cone g)
    (u : ∀ Y, slack f Y=0 → slack g Y=0) : F g := by
  obtain ⟨t,p,b⟩ := absorb (fF.inside h) (scale (-1) g) (by
    intro Y y
    rw [slack_scale,u Y y,rmul_zero])
  apply fF.summand c b
  apply fF.ext _ (fF.mul (weak p) h)
  intro i
  unfold plus scale
  ring

theorem wall_span (X : Cut) (v : Space (1+k) R) :
    ConeSpan (wall X) v ↔ slack v X=0 := by
  constructor
  · rintro ⟨a,b,⟨_,p⟩,⟨_,q⟩,h⟩
    rw [slack_ext h,slack_minus,p,q,rsub_self]
  · intro h
    obtain ⟨u,a,b⟩ := exposes R k X
    have z := (b X).1.mpr (sameRefl _ _)
    obtain ⟨t,p,c⟩ := absorb a v (fun Y e => (slack_same ((b Y).1.mp e) v).trans h)
    refine ⟨plus (scale t u) v,scale t u,⟨c,?_⟩,⟨cone_mul (weak p) a,?_⟩,?_⟩
    · rw [slack_plus,slack_scale,z,h,rmul_zero,radd_zero]
    · rw [slack_scale,z,rmul_zero]
    · intro i
      unfold minus plus
      ring

theorem wall_facet (R : Type) [OrderedField R] (k : Nat) (X : Cut) :
    Facet (wall X : Space (1+k) R → Prop) := by
  have l : LinearForm (fun f : Space (1+k) R => slack f X) :=
    ⟨fun e => slack_ext e X,fun f g => slack_plus f g X,fun t f => slack_scale t f X⟩
  obtain ⟨t,u⟩ := solveMul (nePos (volume_pos (R:=R) k)) 1
  exact ⟨wall_face R k X,_,l,⟨scale t (uniform k),by rw [slack_scale,eval_uniform,u]⟩,wall_span X⟩

theorem wall_same (R : Type) [OrderedField R] (k : Nat) (X Y : Cut) :
    SameFace (wall X : Space (1+k) R → Prop) (wall Y) ↔ EqualCounts (1+k) X Y := by
  constructor
  · intro h
    obtain ⟨f,a,b⟩ := exposes R k X
    exact (b Y).1.mp (((h f).mp ⟨a,(b X).1.mpr (sameRefl _ _)⟩).2)
  · intro e f
    unfold wall
    rw [slack_same e f]

end RibbonSchur
