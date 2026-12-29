import RibbonSchur.HookDual
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 5000000
namespace RibbonSchur
open Algebra

open OrderedField
variable {R : Type} [OrderedField R] {k : Nat} {X Y : Cut} {w : Sample R}

def Represents (k : Nat) (X : Cut) (w : Sample R) :=
  ∀ a : Part (1+k), mix (fun Y => rib k Y a) w = rib k X a

theorem apply_representation (h : Represents k X w) (f : Space (1+k) R) :
    mix (fun Y => slack f Y) w=slack f X := by
  unfold slack
  rw [← pair_mix f (rib k),pair_comm,pair_comm f]
  exact pair_ext h _

theorem hook_projection_R (h : Represents k X w) (j : Nat) :
    mix (fun Y => nc (unitAt (rank Y k 1) j)) w=nc (unitAt (rank X k 1) j) := by
  have q := apply_representation h (hookVector k j)
  rw [mix_congr (fun Y => eval_hook k j Y),mix_scale,eval_hook] at q
  apply cancelMul (nePos (volume_pos (R:=R) k))
  rw [CRing.mul_comm,CRing.mul_comm _ (volume R k),q]

theorem rank_support_R (p : Positive w) (h : Represents k X w) (e : Cut × R) (m : e∈w) :
    rank e.1 k 1=rank X k 1 := by
  cases Nat.decEq (rank e.1 k 1) (rank X k 1) with
  | isTrue u => exact u
  | isFalse u =>
    have q := hook_projection_R h (rank e.1 k 1)
    rw [show unitAt (rank X k 1) (rank e.1 k 1)=0 from ite_eq_right (Ne.symm u)] at q
    have a := mix_strict (f:=fun Y => nc (unitAt (rank Y k 1) (rank e.1 k 1))) p
      (fun _ => ncNN _) e m (by rw [unit_self]; exact positive)
    exact False.elim (nePos a q)

theorem mass_R (h : Represents k X w) : mix (fun _ => 1) w=1 := by
  have q := apply_representation h (uniform k)
  rw [mix_congr (fun Y => eval_uniform k Y),mix_const,eval_uniform] at q
  apply cancelMul (nePos (volume_pos (R:=R) k))
  rw [CRing.mul_comm,q,CRing.one_mul]

def orientation (r : Nat) (L : Parts) (v : R) : R :=
  if parity (L.length-1)=parity r then v else -v

theorem signed_orientation (k : Nat) (X : Cut) (L : Parts) :
    (signedCoeff k X L:R)=orientation (rank X k 1) L (nc (count X L)) := by
  unfold signedCoeff ribbon phase orientation
  cases parity (L.length-1) <;> cases parity (rank X k 1) <;>
    first | exact (show (nc (count X L):R)-0=nc (count X L) by ring)
          | exact (show (0:R)-nc (count X L)= -nc (count X L) by ring)

theorem orient_cancel (r : Nat) (L : Parts) (a : R) :
    orientation r L (orientation r L a)=a := by
  unfold orientation
  split
  · rfl
  · exact rneg_neg _

theorem mix_orient (r : Nat) (a : Part (1+k)) (w : Sample R)
    (u : ∀ e, e∈w → rank e.1 k 1=r) :
    mix (fun Y => inventory (1+k) Y a) w =
      orientation r a.val (mix (fun Y => rib k Y a) w) := by
  induction w with
  | nil =>
    change (0:R)=orientation r a.val 0
    unfold orientation
    split
    · rfl
    · exact rneg_zero.symm
  | cons e t ih =>
    obtain ⟨Y,b⟩ := e
    have h : rank Y k 1=r := u _ (.head _)
    rw [mix,mix,ih (fun _ m => u _ (.tail _ m))]
    have g : (rib k Y a:R)=orientation r a.val (inventory (1+k) Y a) := by
      rw [← h]; exact signed_orientation _ _ _
    rw [g]
    unfold orientation
    split <;> ring

theorem ribbon_extreme_R (p : Positive w) (h : Represents k X w) :
    mix (fun _ => 1) w=1 ∧ ∀ e, e∈w → EqualCounts (1+k) X e.1 := by
  refine ⟨mass_R h,btvw_part3 (Nat.add_pos_left Nat.one_pos _) p (mass_R h) ?_⟩
  intro a
  rw [mix_orient _ _ _ (rank_support_R p h),h]
  change orientation (rank X k 1) a.val (signedCoeff k X a.val)=(nc (count X a.val):R)
  rw [signed_orientation,orient_cancel]

end RibbonSchur
