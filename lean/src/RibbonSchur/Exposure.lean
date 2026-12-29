import RibbonSchur.Ray
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 5000000
namespace RibbonSchur
open Algebra

open OrderedField
variable {R : Type} [OrderedField R] {k d : Nat} {X Y : Cut}
variable {f g : Space (1+k) R}

theorem slack_ext (h : VEq f g) (X : Cut) : slack f X=slack g X := pair_ext h _
theorem slack_zero (X : Cut) : slack (nullVec : Space (1+k) R) X=0 := pair_zero _
theorem slack_plus (f g : Space (1+k) R) (X : Cut) :
    slack (plus f g) X=slack f X+slack g X := pair_plus _ _ _
theorem slack_minus (f g : Space (1+k) R) (X : Cut) :
    slack (minus f g) X=slack f X-slack g X := pair_minus _ _ _
theorem slack_scale (t : R) (f : Space (1+k) R) (X : Cut) :
    slack (scale t f) X=t*slack f X := pair_scale _ _ _

-- Choose a single multiplier in the field. No Archimedean bound is needed.
theorem threshold (a b : R) : ∃ s : R, ∀ t, s≤t → 0<a → 0<t*a+b := by
  cases eqChoice a 0 with
  | inl e => exact ⟨0,fun _ _ p => False.elim (nePos p e)⟩
  | inr e =>
    obtain ⟨s,u⟩ := solveMul e (1-b)
    refine ⟨s,?_⟩
    intro t h p
    have m := plusPos' (mulNN (subNN h) (weak p)) (positive (R:=R))
    have v : (t-s)*a+1=t*a+b := by
      rw [show (t-s)*a+1=t*a-(s*a)+1 by ring,u]; ring
    rw [v] at m
    exact m
theorem bound_grid (f g : Space (1+k) R) (l : List Cut) :
    ∃ s : R, 0<s ∧ ∀ t, s≤t → ∀ Y, Y∈l → 0<slack f Y → 0<t*slack f Y+slack g Y := by
  induction l with
  | nil => exact ⟨1,positive,fun _ _ _ m => by cases m⟩
  | cons X l ih =>
    obtain ⟨s,p,u⟩ := ih
    obtain ⟨b,v⟩ := threshold (slack f X) (slack g X)
    have m : ∃ c, s≤c ∧ b≤c := (OrderedField.compare s b).elim
      (fun h => ⟨b,h,refl _⟩) (fun h => ⟨s,refl _,weak h⟩)
    obtain ⟨c,sc,bc⟩ := m
    refine ⟨c,ltLe p sc,?_⟩
    intro t h Y y
    cases y with
    | head => exact v t (trans bc h)
    | tail _ z => exact u t (trans sc h) _ z

theorem dominate (f g : Space (1+k) R) :
    ∃ t : R, 0<t ∧ ∀ Y, 0<slack f Y → 0<t*slack f Y+slack g Y := by
  obtain ⟨t,p,h⟩ := bound_grid f g (grid (1+k+1))
  refine ⟨t,p,?_⟩
  intro Y y
  obtain ⟨Z,m,e⟩ := grid_counts (Nat.add_pos_left Nat.one_pos k) Y
  rw [← slack_same e f,← slack_same e g]
  exact h t (refl _) Z m (by rw [slack_same e]; exact y)

def weightVector (k r : Nat) : ZWeights → Space (1+k) R
  | [] => nullVec
  | (L,a,b)::t => plus (scale (orientation r L (nc a-nc b)) (coordinate (1+k) L))
      (weightVector k r t)

theorem eval_weights (V : ZWeights) (s : ∀ L, L∈V.map Prod.fst → shortCoord (1+k) d L)
    (Y : Cut) :
    (slack (weightVector k (rank Y k 1) V) Y:R)=value Y V := by
  induction V with
  | nil => exact (slack_zero Y).trans (rsub_self _).symm
  | cons e t ih =>
    obtain ⟨L,a,b⟩ := e
    obtain ⟨p,q,_⟩ := s _ (.head _)
    rw [weightVector,slack_plus,slack_scale,read_signed _ p q,
        signed_orientation,ih (fun _ m => s _ (.tail _ m)),value_cons]
    unfold orientation
    split <;> ring

def penalty (k : Nat) (X : Cut) : Space (1+k) R :=
  minus (uniform k) (hookVector k (rank X k 1))
def comparison (k : Nat) (X : Cut) (V : ZWeights) : Space (1+k) R :=
  minus (scale (value X V) (uniform k)) (scale (volume R k) (weightVector k (rank X k 1) V))
def witness (k : Nat) (X : Cut) (V : ZWeights) (t : R) : Space (1+k) R :=
  plus (scale t (penalty k X)) (comparison k X V)

theorem penalty_other (h : rank Y k 1≠rank X k 1) : (0:R)<slack (penalty k X) Y := by
  rw [penalty,slack_minus,eval_uniform,eval_hook,unitAt,ite_eq_right h]
  change (0:R)<volume R k-volume R k*0
  rw [rmul_zero,show (volume R k:R)-0=volume R k by ring]
  exact volume_pos k

theorem witness_equal_rank {V : ZWeights} (s : ∀ L, L ∈ V.map Prod.fst → shortCoord (1+k) d L)
    (t : R) (h : rank Y k 1=rank X k 1) :
    slack (witness k X V t) Y=volume R k*(value X V-value Y V) := by
  rw [witness,slack_plus,slack_scale,penalty,slack_minus,eval_uniform,eval_hook,
      ← h,unit_self,comparison,slack_minus,slack_scale,slack_scale,eval_uniform,
      ← h,eval_weights V s]
  change t*(volume R k-volume R k*1)+(value X V*volume R k-volume R k*value Y V)=_
  ring

def Exposes (X : Cut) (f : Space (1+k) R) :=
  Cone f ∧ ∀ Y, (slack f Y=0 ↔ EqualCounts (1+k) X Y) ∧
    (¬EqualCounts (1+k) X Y → 0<slack f Y)

theorem explicit_exposure (R : Type) [OrderedField R] (k : Nat) (X : Cut) (o : Omega (1+k) d) :
    ∃ V t, Certificate (1+k) d X V ∧ (0:R)<t ∧ Exposes X (witness k X V t) := by
  obtain ⟨V,s⟩ : ∃ V, Certificate (1+k) d X V := integer_exposure o X
  obtain ⟨t,p,b⟩ := dominate (penalty (R:=R) k X) (comparison k X V)
  let f := witness k X V t
  have z (Y) (eq : EqualCounts (1+k) X Y) : slack f Y=0 := by
    rw [show f=witness k X V t from rfl,witness_equal_rank s.1 t (rank_eq eq),value_tie s eq,rmul_zero]
  have pos (Y) (ne : ¬EqualCounts (1+k) X Y) : 0<slack f Y := by
    unfold f
    cases Nat.decEq (rank Y k 1) (rank X k 1) with
    | isTrue h =>
      rw [witness_equal_rank s.1 t h]
      exact mulPos (volume_pos k) (value_gap s ne)
    | isFalse h =>
      rw [witness,slack_plus,slack_scale]
      exact b _ (penalty_other h)
  refine ⟨V,t,s,p,?_,fun Y => ⟨⟨?_,z Y⟩,pos Y⟩⟩
  · intro Y
    exact (sameOr k X Y).elim (fun e => leEq (z Y e).symm) (fun u => weak (pos Y u))
  · intro h
    exact (sameOr k X Y).elim id (fun u => False.elim (nePos (pos Y u) h))

theorem exposes (R : Type) [OrderedField R] (k : Nat) (X : Cut) :
    ∃ f : Space (1+k) R, Exposes X f := by
  obtain ⟨_,o⟩ := omega_exists (Nat.add_pos_left Nat.one_pos k)
  obtain ⟨_,_,_,_,e⟩ := explicit_exposure R k X o
  exact ⟨_,e⟩

theorem btvw_part2 (R : Type) [OrderedField R] (k : Nat) (X : Cut) :
    ∃ g : Space (1+k) R, slack g X<0 ∧ ∀ Y, ¬EqualCounts (1+k) X Y → 0<slack g Y := by
  obtain ⟨f,h,e⟩ := exposes R k X
  obtain ⟨t,_,u⟩ := dominate f (scale (-1) (uniform k))
  refine ⟨plus (scale t f) (scale (-1) (uniform k)),?_,?_⟩
  · rw [slack_plus,slack_scale,(e X).1.mpr (sameRefl _ _),rmul_zero,CRing.zero_add,
      slack_scale,eval_uniform,rneg_mul,CRing.one_mul]
    have p := addLe (weak (volume_pos (R:=R) k)) (refl (-volume R k))
    rw [CRing.zero_add,radd_neg] at p
    cases splitLe p with
    | inr a => exact a
    | inl a =>
      have v := congrArg Neg.neg a
      rw [rneg_neg,rneg_zero] at v
      exact False.elim (nePos (volume_pos k) v)
  · intro Y y
    rw [slack_plus,slack_scale]; exact u _ ((e Y).2 y)

end RibbonSchur
