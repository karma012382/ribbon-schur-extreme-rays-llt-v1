import RibbonSchur.Expose
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur

open RibbonSchur.Algebra
variable {n k : Nat} {X Y : Cut}
abbrev ZWeights := List (Parts × Nat × Nat)

theorem unpack_scalar (w : Scalar) :
    ∃ d a b : Nat, 0<d ∧ (d : Scalar)*w=(a : Scalar)-b := by
  obtain ⟨z,d,hd,rfl⟩ := RibbonSchur.Algebra.Q.rep w
  obtain ⟨a,b,rfl⟩ := sn_rep z
  refine ⟨d,a,b,hd,?_⟩
  rw [CRing.sub_eq]
  change RibbonSchur.Algebra.Q.ofNat d * _ = RibbonSchur.Algebra.Q.ofNat a + -RibbonSchur.Algebra.Q.ofNat b
  rw [RibbonSchur.Algebra.Q.ofNat_eq,RibbonSchur.Algebra.Q.ofNat_eq,RibbonSchur.Algebra.Q.ofNat_eq,
      RibbonSchur.Algebra.Q.mul_mk,RibbonSchur.Algebra.Q.neg_mk,RibbonSchur.Algebra.Q.add_mk]
  apply RibbonSchur.Algebra.Q.mk_congr
  have e : sn a b=Int.ofNat a + - Int.ofNat b := by
    rw [← sn_zero,← sn_zero,neg_sn,sn_add,Nat.add_zero,Nat.zero_add]
  rw [e,Nat.one_mul,Nat.one_mul]
  change (Int.ofNat d * _)*1 = (Int.ofNat a*1 + - Int.ofNat b*1) * Int.ofNat d
  ring

def zplus (X : Cut) (V : ZWeights) := sumMap (fun e => e.2.1*count X e.1) V
def zminus (X : Cut) (V : ZWeights) := sumMap (fun e => e.2.2*count X e.1) V
def zscore (X : Cut) (V : ZWeights) : Scalar :=
  (zplus X V : Scalar)-(zminus X V : Scalar)
def scaleZ (d : Nat) (V : ZWeights) : ZWeights :=
  V.map (fun e => (e.1,d*e.2.1,d*e.2.2))

theorem zscore_cons (X : Cut) (L : Parts) (a b : Nat) (V : ZWeights) :
    zscore X ((L,a,b)::V)=((a : Scalar)-b)*(count X L : Scalar)+zscore X V := by
  change ((a*count X L+zplus X V : Nat) : Scalar) -
    ((b*count X L+zminus X V : Nat) : Scalar) = _
  rw [qcast_add,qcast_add,qcast_mul,qcast_mul]
  unfold zscore
  ring

theorem zscale_cols (d : Nat) (V : ZWeights) :
    (scaleZ d V).map Prod.fst=V.map Prod.fst := by
  induction V with
  | nil => rfl
  | cons a t ih => exact congrArg (a.1::·) ih

theorem zscale_value (d : Nat) (V : ZWeights) (X : Cut) :
    zscore X (scaleZ d V)=(d : Scalar)*zscore X V := by
  induction V with
  | nil =>
    change (0:Scalar)-0=(d:Scalar)*(0-0)
    ring
  | cons a t ih =>
    obtain ⟨L,b,c⟩ := a
    change zscore X ((L,d*b,d*c)::scaleZ d t)=_
    rw [zscore_cons,ih,zscore_cons,qcast_mul,qcast_mul]
    ring

theorem clear_weights (W : Weights) :
    ∃ (V : ZWeights) (d : Nat), 0<d ∧ V.map Prod.fst=W.map Prod.fst ∧
      ∀ X, zscore X V=(d : Scalar)*score X W := by
  induction W with
  | nil =>
    refine ⟨[],1,Nat.one_pos,rfl,?_⟩
    intro X
    change (0 : Scalar)-0=1*0
    ring
  | cons a t ih =>
    obtain ⟨L,w⟩ := a
    obtain ⟨d,b,c,hd,hw⟩ := unpack_scalar w
    obtain ⟨V,j,hj,m,f⟩ := ih
    refine ⟨(L,j*b,j*c)::scaleZ d V,d*j,Nat.mul_pos hd hj,
      congrArg (L::·) ((zscale_cols d V).trans m),?_⟩
    intro X
    rw [zscore_cons,zscale_value,f,score,qcast_mul,qcast_mul,qcast_mul]
    have u : ((j : Scalar)*b-j*c)=(j : Scalar)*(d*w) := by rw [hw];ring
    rw [u]
    ring

-- All comparisons in the final certificate are between natural numbers.
theorem integer_trunc (hn : 0<n) (X : Cut) (rigid : Tight n k X) :
    ∃ V : ZWeights, (∀ R, R ∈ V.map Prod.fst → shortCoord n k R) ∧
      ∀ Y : Cut, (Trunc n k X Y → zplus Y V+zminus X V=zplus X V+zminus Y V) ∧
        (¬ Trunc n k X Y → zplus Y V+zminus X V<zplus X V+zminus Y V) := by
  obtain ⟨W,s,w⟩ := expose_trunc hn X rigid
  obtain ⟨V,d,p,m,e⟩ := clear_weights W
  refine ⟨V,fun R h => s _ (m ▸ h),?_⟩
  intro Y
  constructor
  · intro q
    have u : zscore Y V=zscore X V := by rw [e,e,score_trunc s q]
    unfold zscore at u
    apply qcast_inj
    rw [qcast_add,qcast_add]
    lin_eq u
  · intro q
    have u : zscore Y V<zscore X V := by
      rw [e,e]
      exact qmul_lt_mul_left (qcast_pos p) (w Y q)
    unfold zscore at u
    cases Nat.lt_or_ge (zplus Y V+zminus X V) (zplus X V+zminus Y V) with
    | inl a => exact a
    | inr a =>
      have v := qcast_le a
      rw [qcast_add,qcast_add] at v
      exact False.elim (qnot_lt v (by lin_lt u))

theorem integer_exposure (o : Omega n k) (X : Cut) :
    ∃ V : ZWeights, (∀ R, R ∈ V.map Prod.fst → shortCoord n k R) ∧
      ∀ Y : Cut, (EqualCounts n X Y → zplus Y V+zminus X V=zplus X V+zminus Y V) ∧
        (¬ EqualCounts n X Y → zplus Y V+zminus X V<zplus X V+zminus Y V) := by
  obtain ⟨V,s,h⟩ := integer_trunc (omega_pos o) X (tight_bound o X)
  exact ⟨V,s,fun Y => ⟨fun e => (h Y).1 (truncate_counts e),
    fun v => (h Y).2 (fun t => v (depth_injective o X Y t))⟩⟩
end RibbonSchur
