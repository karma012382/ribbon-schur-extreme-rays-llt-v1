import RibbonSchur.Partitions
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 5000000
namespace RibbonSchur
open Algebra

variable {R : Type} [OrderedField R] {n k : Nat}
abbrev Space (n : Nat) (R : Type) := Part n → R
def VEq (f g : Space n R) := ∀ a, f a=g a
def nullVec : Space n R := fun _ => 0
def plus (f g : Space n R) : Space n R := fun a => f a+g a
def scale (c : R) (f : Space n R) : Space n R := fun a => c*f a
def minus (f g : Space n R) : Space n R := fun a => f a-g a

def present (a : Part n) : List (Part n) → Bool
  | [] => false
  | b::t => @ite _ (a=b) (partEq a b) true (present a t)
theorem present_in (a : Part n) {t : List (Part n)} (u : a∈t) : present a t=true := by
  induction u with
  | head => rw [present,ite_eq_left rfl]
  | tail b _ ih => rw [present]; split <;> first | exact ih | rfl

-- The atlas can repeat a partition. Only its last occurrence contributes.
def sigma (f : Space n R) : List (Part n) → R
  | [] => 0
  | a::t => if present a t then sigma f t else f a + sigma f t
theorem sigma_ext {f g : Space n R} (h : VEq f g) (t : List (Part n)) :
    sigma f t=sigma g t := by
  induction t with
  | nil => rfl
  | cons a t ih => rw [sigma,sigma,h a,ih]
theorem sigma_plus (f g : Space n R) (t : List (Part n)) :
    sigma (fun a => f a+g a) t=sigma f t+sigma g t := by
  induction t with
  | nil => exact (radd_zero _).symm
  | cons a t ih => rw [sigma,sigma,sigma,ih]; split <;> ring
theorem sigma_scale (b : R) (f : Space n R) (t : List (Part n)) :
    sigma (fun a => b*f a) t=b*sigma f t := by
  induction t with
  | nil => exact (rmul_zero _).symm
  | cons a t ih => rw [sigma,sigma,ih]; split <;> ring

def pair (f g : Space n R) := sigma (fun a => f a*g a) (atlas n)
def mono (a : Part n) : Space n R := fun b => @ite _ (a=b) (partEq a b) 1 0
def complete (a : Part n) : Space n R := mono a

theorem sigma_mono (a : Part n) (g : Space n R) (t : List (Part n)) :
    sigma (fun b => mono a b*g b) t=if present a t then g a else 0 := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    rw [sigma,ih,present]
    cases partEq a b with
    | isTrue e =>
      subst b
      rw [ite_eq_left rfl,mono,ite_eq_left rfl,CRing.one_mul]
      cases present a t <;> first | exact radd_zero _ | rfl
    | isFalse e =>
      rw [ite_eq_right e,mono,ite_eq_right e,rzero_mul,CRing.zero_add]
      split <;> rfl

theorem pair_mono (a : Part n) (g : Space n R) : pair (mono a) g=g a := by
  rw [pair,sigma_mono,present_in a (atlas_in a)]; rfl
theorem dual_basis (a b : Part n) :
    pair (mono a) (complete b : Space n R)=@ite _ (a=b) (partEq a b) 1 0 := by
  rw [pair_mono,complete,mono]
  cases partEq a b with
  | isTrue e => rw [ite_eq_left e,ite_eq_left e.symm]
  | isFalse e => rw [ite_eq_right e,ite_eq_right (Ne.symm e)]

theorem pair_comm (f g : Space n R) : pair f g=pair g f :=
  sigma_ext (fun _ => CRing.mul_comm _ _) _
theorem pair_ext {f g : Space n R} (h : VEq f g) (v : Space n R) : pair f v=pair g v :=
  sigma_ext (fun a => congrArg (· * v a) (h a)) _
theorem pair_plus (f g v : Space n R) : pair (plus f g) v=pair f v+pair g v :=
  (sigma_ext (g:=fun a => f a*v a+g a*v a) (fun _ => CRing.add_mul _ _ _) _).trans
    (sigma_plus _ _ _)
theorem pair_scale (t : R) (f v : Space n R) : pair (scale t f) v=t*pair f v :=
  (sigma_ext (g:=fun a => t*(f a*v a)) (fun _ => CRing.mul_assoc _ _ _) _).trans
    (sigma_scale _ _ _)
theorem pair_minus (f g v : Space n R) : pair (minus f g) v=pair f v-pair g v := by
  have h : VEq (minus f g) (plus f (scale (-1) g)) := by
    intro a
    unfold minus plus scale
    ring
  rw [pair_ext h,pair_plus,pair_scale]; ring
theorem pair_zero (v : Space n R) : pair nullVec v=0 := by
  have h : VEq (nullVec : Space n R) (scale 0 v) := fun a => (rzero_mul _).symm
  rw [pair_ext h,pair_scale,rzero_mul]
theorem pair_perfect (v w : Space n R) (h : ∀ f, pair f v=pair f w) : VEq v w := by
  intro a
  rw [← pair_mono a v,← pair_mono a w,h]

theorem pair_mix (f : Space n R) (v : Cut → Space n R) (w : Sample R) :
    pair f (fun a => mix (fun X => v X a) w)=mix (fun X => pair f (v X)) w := by
  induction w with
  | nil => rw [pair_comm]; exact pair_zero f
  | cons e t ih =>
    obtain ⟨X,b⟩ := e
    change pair f (plus (scale b (v X)) (fun a => mix (fun Y => v Y a) t))=_
    rw [pair_comm,pair_plus,pair_scale,pair_comm (v X),pair_comm _ f,ih]
    rfl

def inventory (n : Nat) (X : Cut) : Space n R := fun a => nc (count X a.val)
def signedCoeff (k : Nat) (X : Cut) (L : Parts) : R :=
  nc (ribbon k X L true)-nc (ribbon k X L false)
def rib (k : Nat) (X : Cut) : Space (1+k) R := fun a => signedCoeff k X a.val
def slack (f : Space (1+k) R) (X : Cut) := pair f (rib k X)
def Cone (f : Space (1+k) R) := ∀ X, 0≤slack f X

theorem slack_same {X Y : Cut} (e : EqualCounts (1+k) X Y) (f : Space (1+k) R) :
    slack f Y=slack f X := by
  rw [slack,slack,pair_comm,pair_comm f]
  apply pair_ext
  intro a
  have u := (signed_iff k X Y).mp e _ a.property.1 a.property.2.1
  unfold rib signedCoeff
  rw [u,u]

theorem part_inventory (n : Nat) (X : Cut) (L : Parts) (p : AllPos L) (e : sumL L=n) :
    (inventory n X (partitionOf n L p e):R)=nc (count X L) :=
  congrArg nc (count_perm X (sorted_perm L).symm)

theorem btvw_part3 {w : Sample R} {X : Cut} (hn : 0<n) (p : Positive w)
    (mass : mix (fun _ => 1) w=1)
    (v : ∀ a : Part n, mix (fun Y => inventory n Y a) w=inventory n X a) :
    ∀ e, e∈w → EqualCounts n X e.1 := by
  obtain ⟨d,o⟩ := omega_exists hn
  apply convex_rigidity o p mass
  rintro L ⟨pos,s,_⟩
  rw [← mix_congr (fun Y => part_inventory n Y L pos s),v,part_inventory]

end RibbonSchur
