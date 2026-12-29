import RibbonSchur.Dual
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 5000000
namespace RibbonSchur
open Algebra

variable {R : Type} [OrderedField R] {k i : Nat} {L : Parts}

theorem compositions_valid (pi : 0<i) (m : L∈compositions k i) :
    AllPos L ∧ sumL L=i+k := by
  induction k generalizing i L with
  | zero =>
    cases m with
    | head => exact ⟨⟨pi,True.intro⟩,rfl⟩
    | tail _ h => cases h
  | succ k ih =>
    rw [compositions] at m
    cases (join_mem _ _).mp m with
    | inl u =>
      obtain ⟨p,e⟩ := ih (Nat.succ_pos _) u
      rw [Nat.succ_add] at e
      exact ⟨p,e⟩
    | inr u =>
      obtain ⟨t,mt,rfl⟩ := mem_map _ _ u
      obtain ⟨p,e⟩ := ih Nat.one_pos mt
      rw [Nat.add_comm] at e
      exact ⟨⟨pi,p⟩,congrArg (i+·) e⟩

theorem compositions_sum (k i s : Nat) (f : Parts → Nat) :
    sumMap f (compositions k i)=subsets (fun _ => true) k s i f := by
  induction k generalizing s i f with
  | zero => exact Nat.add_zero _
  | succ k ih =>
    rw [compositions,mass_append,sum_map,subsets,bit,Nat.one_mul,ih (i+1) s,ih 1 (s+i)]

def coordinate (n : Nat) (L : Parts) : Space n R :=
  match packPart n L with
  | some a => mono a
  | none => nullVec

theorem read_signed (X : Cut) (p : AllPos L) (e : sumL L=1+k) :
    slack (coordinate (1+k) L : Space (1+k) R) X=signedCoeff k X L := by
  unfold slack coordinate
  rw [packPart_ok p e]
  change pair (mono (partitionOf _ L p e)) (rib k X)=_
  rw [pair_mono]
  change (signedCoeff k X (sorted L):R)=_
  unfold signedCoeff ribbon
  rw [← length_perm (sorted_perm L),← count_perm X (sorted_perm L)]

def hookList (k j : Nat) : List Parts → Space (1+k) R
  | [] => nullVec
  | L::t => plus (scale (nc (hookScale k j L)) (coordinate (1+k) L)) (hookList k j t)
def hookVector (k j : Nat) : Space (1+k) R := hookList k j (compositions k 1)
def hookHalf (k j : Nat) (X : Cut) (p : Bool) (L : Parts) :=
  hookScale k j L * ribbon k X L p

theorem eval_hookList (k j : Nat) (X : Cut) (t : List Parts)
    (v : ∀ L, L∈t → AllPos L ∧ sumL L=1+k) :
    (slack (hookList k j t) X:R)=nc (sumMap (hookHalf k j X true) t)-
      nc (sumMap (hookHalf k j X false) t) := by
  induction t with
  | nil => exact (pair_zero _).trans (rsub_self _).symm
  | cons L t ih =>
    obtain ⟨p,e⟩ := v _ (.head _)
    have m := ih (fun _ h => v _ (.tail _ h))
    unfold slack at *
    rw [hookList,pair_plus,pair_scale,m,show (pair (coordinate (1+k) L) (rib k X):R)=_
      from read_signed X p e]
    change _=nc (hookHalf k j X true L + sumMap _ t)-nc (hookHalf k j X false L + sumMap _ t)
    unfold hookHalf signedCoeff
    rw [nc_add,nc_add,nc_mul,nc_mul]; ring

theorem sum_half (k j : Nat) (X : Cut) (p : Bool) :
    sumMap (hookHalf k j X p) (compositions k 1)=
      fact (k+1)*hook (rank X k 1) j (phase p (rank X k 1)) := by
  rw [compositions_sum k 1 0]
  exact (subsets_congr _ _ _ _ _ _ Nat.one_pos (fun L _ _ _ => hook_term k j X L p)).trans
    (hook_sum X k j _)

def volume (R : Type) [OrderedField R] (k : Nat) : R := nc (fact (k+1))
theorem volume_pos (k : Nat) : (0:R)<volume R k := ncStrict (fact_pos _)

theorem eval_hook (k j : Nat) (X : Cut) :
    (slack (hookVector k j) X:R)=volume R k * nc (unitAt (rank X k 1) j) := by
  rw [hookVector,eval_hookList _ _ _ _ (fun _ h => compositions_valid Nat.one_pos h),
      sum_half,sum_half]
  change (nc (fact (k+1)*hook (rank X k 1) j (parity (rank X k 1))):R)-
    nc (fact (k+1)*hook (rank X k 1) j (!parity (rank X k 1)))=_
  rw [hook_identity,Nat.mul_add,nc_add,nc_mul,nc_mul]
  unfold volume
  ring

def hookPrefix (k : Nat) : Nat → Space (1+k) R
  | 0 => nullVec
  | j+1 => plus (hookPrefix k j) (hookVector k j)
def uniform (k : Nat) : Space (1+k) R := hookPrefix k (k+1)
theorem eval_prefix (k j : Nat) (X : Cut) :
    (slack (hookPrefix k j) X:R)=volume R k *
    nc (rangeSum j (fun i => if i=rank X k 1 then 1 else 0)) := by
  induction j with
  | zero => exact (pair_zero _).trans (rmul_zero _).symm
  | succ j ih =>
    rw [hookPrefix,slack,pair_plus]
    change (slack (hookPrefix k j) X:R)+slack (hookVector k j) X=_
    rw [ih,eval_hook,rangeSum,nc_add,rmul_add]
    have u : unitAt (rank X k 1) j=(if j=rank X k 1 then 1 else 0) := by
      cases Nat.decEq j (rank X k 1) with
      | isTrue e => rw [e,unit_self,ite_eq_left rfl]
      | isFalse e => rw [unitAt,ite_eq_right (Ne.symm e),ite_eq_right e]
    rw [u]

theorem eval_uniform (k : Nat) (X : Cut) : (slack (uniform k) X:R)=volume R k := by
  rw [uniform,eval_prefix,range_one,ite_eq_left (Nat.lt_succ_of_le (rank_limit X k 1))]
  exact rmul_one _

end RibbonSchur
