import RibbonSchur.Field
import RibbonSchur.Bridge
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 5000000
namespace RibbonSchur
open Algebra

open OrderedField
variable {R : Type} [OrderedField R] {k n d : Nat} {X Y : Cut}
abbrev Sample (R : Type) := List (Cut × R)
def Positive (w : Sample R) := ∀ e, e ∈ w → 0 < e.2
def mix (f : Cut → R) : Sample R → R
  | [] => 0
  | (X,a)::t => a*f X + mix f t

variable {w : Sample R} {f g : Cut → R}
theorem mix_congr (h : ∀ Y, f Y=g Y) (w : Sample R) : mix f w=mix g w := by
  induction w with
  | nil => rfl
  | cons e t ih => rw [mix,mix,h,ih]
theorem mix_sub (f g : Cut → R) (w : Sample R) :
    mix (fun Y => f Y-g Y) w=mix f w-mix g w := by
  induction w with
  | nil => exact (rsub_self _).symm
  | cons e t ih => rw [mix,mix,mix,ih]; ring
theorem mix_scale (a : R) (f : Cut → R) (w : Sample R) :
    mix (fun Y => a*f Y) w=a*mix f w := by
  induction w with
  | nil => exact (rmul_zero _).symm
  | cons e t ih => rw [mix,mix,ih]; ring
theorem mix_const (a : R) (w : Sample R) : mix (fun _ => a) w=a*mix (fun _ => 1) w := by
  induction w with
  | nil => exact (rmul_zero _).symm
  | cons e t ih => rw [mix,mix,ih]; ring
theorem mix_nonneg (p : Positive w) (h : ∀ Y, 0≤f Y) : 0≤mix f w := by
  induction w with
  | nil => exact refl _
  | cons e t ih =>
    exact plusNN (mulNN (weak (p e (.head _))) (h e.1)) (ih (fun y m => p _ (.tail _ m)))
theorem mix_strict (p : Positive w) (h : ∀ Y, 0≤f Y) (e : Cut × R) (m : e∈w)
    (u : 0<f e.1) : 0<mix f w := by
  induction w with
  | nil => cases m
  | cons a t ih =>
    have pt : Positive t := fun y v => p _ (.tail _ v)
    cases m with
    | head => exact plusPos (mulPos (p _ (.head _)) u) (mix_nonneg pt h)
    | tail _ v => exact plusPos' (mulNN (weak (p _ (.head _))) (h _)) (ih pt v)

def value (X : Cut) (V : ZWeights) : R := nc (zplus X V)-nc (zminus X V)
theorem value_cons (X : Cut) (L : Parts) (a b : Nat) (V : ZWeights) :
    value X ((L,a,b)::V)=(nc a-nc b:R)*nc (count X L)+value X V := by
  change (nc (a*count X L+zplus X V):R)-nc (b*count X L+zminus X V)=_
  rw [nc_add,nc_add,nc_mul,nc_mul]
  unfold value
  ring

def Certificate (n d : Nat) (X : Cut) (V : ZWeights) :=
  (∀ L, L ∈ V.map Prod.fst → shortCoord n d L) ∧
    ∀ Y : Cut, (EqualCounts n X Y → zplus Y V+zminus X V=zplus X V+zminus Y V) ∧
      (¬EqualCounts n X Y → zplus Y V+zminus X V<zplus X V+zminus Y V)
variable {V : ZWeights}
theorem value_lt (h : zplus Y V+zminus X V<zplus X V+zminus Y V) :
    (0:R)<value X V-value Y V := by
  have a := subPos (ncStrict (R:=R) h)
  rw [nc_add,nc_add] at a
  unfold value
  exact Eq.mp (congrArg ((0:R)<·) (show
    (nc (zplus X V)+nc (zminus Y V):R)-(nc (zplus Y V)+nc (zminus X V)) =
    nc (zplus X V)-nc (zminus X V)-(nc (zplus Y V)-nc (zminus Y V)) by ring)) a

theorem value_eq (h : zplus Y V+zminus X V=zplus X V+zminus Y V) :
    (value X V:R)-value Y V=0 := by
  have a := congrArg (nc (R:=R)) h.symm
  rw [nc_add,nc_add] at a
  unfold value
  lin_eq a

theorem value_gap (h : Certificate n d X V) (u : ¬EqualCounts n X Y) :
    (0:R)<value X V-value Y V := value_lt ((h.2 Y).2 u)
theorem value_tie (h : Certificate n d X V) (u : EqualCounts n X Y) :
    (value X V:R)-value Y V=0 := value_eq ((h.2 Y).1 u)

def AverageOn (n d : Nat) (X : Cut) (w : Sample R) :=
  ∀ L, shortCoord n d L → mix (fun Y => nc (count Y L)) w=nc (count X L)
theorem mix_value (a : AverageOn n d X w)
    (s : ∀ L, L ∈ V.map Prod.fst → shortCoord n d L) :
    mix (fun Y => value Y V) w=value X V := by
  induction V with
  | nil =>
    change mix (fun _ => (0:R)-0) w=0-0
    rw [mix_const,rsub_self,rzero_mul]
  | cons e t ih =>
    obtain ⟨L,i,j⟩ := e
    have m := ih (fun _ h => s _ (.tail _ h))
    let b := (nc i-nc j:R)
    rw [mix_congr (g:=fun Y => b*nc (count Y L)-((0:R)-value Y t))
      (fun Y => by rw [value_cons]; unfold b; ring),mix_sub,mix_scale,
      a L (s _ (.head _)),mix_sub,mix_const,m,value_cons]
    unfold b
    ring

-- Conjecture 6.1(3), with the short coordinate cutoff.
theorem convex_rigidity (o : Omega n d) (p : Positive w)
    (mass : mix (fun _ => 1) w=1) (a : AverageOn n d X w) :
    ∀ e, e∈w → EqualCounts n X e.1 := by
  obtain ⟨V,s⟩ : ∃ V, Certificate n d X V := integer_exposure o X
  let f := fun Y => (value X V:R)-value Y V
  have nn : ∀ Y, 0≤f Y := fun Y => (counts_choice o X Y).elim
    (fun h => leEq (value_tie s h).symm) (fun h => weak (value_gap s h))
  have z : mix f w=0 := by
    unfold f
    rw [mix_sub,mix_const,mass,rmul_one,mix_value a s.1,rsub_self]
  intro e m
  cases counts_choice o X e.1 with
  | inl h => exact h
  | inr h => exact False.elim (nePos (mix_strict p nn e m (value_gap s h)) z)

end RibbonSchur
