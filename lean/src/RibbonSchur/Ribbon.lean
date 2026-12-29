import RibbonSchur.Hook
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}
variable {L s u w z : Nat}

open RibbonSchur.Binomial (choose)

-- The homogeneous coordinate indexed by L is plus minus minus.
-- Bit p selects one nonnegative half of the signed coefficient.
def phase (p : Bool) (r : Nat) := if p then parity r else !parity r
def ribbon (k : Nat) (X : Cut) (R : Parts) (p : Bool) :=
  if parity (R.length-1)=phase p (rank X k 1) then count X R else 0

def Balance (X : Cut) (Ys : List Cut) (d : Nat) (f g : Cut → Nat) :=
  d*f X + sumMap g Ys = d*g X + sumMap f Ys

-- Degree is k+1. The integer d clears the common denominator.
def Conic (k : Nat) (X : Cut) (Ys : List Cut) (d : Nat) :=
  ∀ L, AllPos L → sumL L=1+k →
    Balance X Ys d (fun Y => ribbon k Y L true) (fun Y => ribbon k Y L false)

variable {f g u₁ v₁ : Cut → Nat}

theorem bal_add (p : Balance X Ys d f g) (q : Balance X Ys d u₁ v₁) :
    Balance X Ys d (fun Y => f Y+u₁ Y) (fun Y => g Y+v₁ Y) := by
  unfold Balance sumMap at *
  rw [total_add,total_add,Nat.mul_add,Nat.mul_add,quad,quad (d*g X) (d*v₁ X),p,q]

theorem bal_scale (c : Nat) (p : Balance X Ys d f g) :
    Balance X Ys d (fun Y => c*f Y) (fun Y => c*g Y) := by
  unfold Balance
  rw [sum_scale,sum_scale,mul_left d c,mul_left d c,← Nat.mul_add,← Nat.mul_add,p]

theorem bal_congr (p : Balance X Ys d f g)
    (ef : ∀ Y, f Y=u₁ Y) (eg : ∀ Y, g Y=v₁ Y) : Balance X Ys d u₁ v₁ := by
  unfold Balance
  rw [← ef X,← eg X,← sum_congr Ys (f:=g) (fun Y _ => eg Y),← sum_congr Ys (f:=f) (fun Y _ => ef Y)]
  exact p

theorem bal_all (k i : Nat) (F J : Parts → Cut → Nat) (pi : 0<i)
    (p : ∀ R, AllPos R → sumL R=i+k → Balance X Ys d (F R) (J R)) (s : Nat) :
    Balance X Ys d (fun Z => subsets (fun _ => true) k s i (fun R => F R Z))
      (fun Z => subsets (fun _ => true) k s i (fun R => J R Z)) := by
  induction k generalizing i s F J with
  | zero => exact p [i] ⟨pi,True.intro⟩ rfl
  | succ k ih =>
    have a := ih (i+1) F J (Nat.succ_pos _) (fun R h e => p R h (by rw [Nat.succ_add] at e;exact e)) s
    have b := ih 1 (fun R => F (i::R)) (fun R => J (i::R)) (Nat.succ_pos _) (by
      intro R h e
      rw [Nat.add_comm] at e
      exact p _ ⟨pi,h⟩ (congrArg (i+·) e)) (s+i)
    exact bal_add a (bal_scale (bit true) b)

def hookScale (k j : Nat) (R : Parts) :=
  (raiseTo (k+1) R.length * choose (R.length-1) j) * mult R

theorem hook_term (k j : Nat) (X : Cut) (R : Parts) (p : Bool) :
    hookScale k j R * ribbon k X R p =
      hTerm k j (phase p (rank X k 1)) R.length * tag (1+k) X R := by
  unfold hookScale ribbon hTerm hookPart
  rw [tag_eq_count]
  split
  · rw [mulAssoc _ (mult R)]
  · rw [Nat.mul_zero,Nat.mul_zero,Nat.zero_mul]

theorem bal_hook (h : Conic k X Ys d) (j : Nat) :
    Balance X Ys d (fun Y => fact (k+1)*hook (rank Y k 1) j (parity (rank Y k 1)))
      (fun Y => fact (k+1)*hook (rank Y k 1) j (!parity (rank Y k 1))) := by
  let F := fun (p : Bool) (R : Parts) (Y : Cut) => hookScale k j R*ribbon k Y R p
  have e (p : Bool) (Y : Cut) : words k (fun R => F p R Y)=
      fact (k+1)*hook (rank Y k 1) j (phase p (rank Y k 1)) := by
    refine Eq.trans ?_ (hook_sum Y k j _)
    exact subsets_congr _ _ _ _ _ _ (Nat.succ_pos _) (fun R _ _ _ => hook_term k j Y R p)
  exact bal_congr (bal_all k 1 (F true) (F false) (Nat.succ_pos _)
    (fun R p s => bal_scale _ (h R p s)) 0) (e true) (e false)

theorem bal_difference (c : Nat) (pc : 0<c) (e : ∀ Z, f Z=g Z+u₁ Z)
    (h : Balance X Ys d (fun Z => c*f Z) (fun Z => c*g Z)) :
    d*u₁ X = sumMap u₁ Ys := by
  unfold Balance at h
  rw [sum_scale,sum_scale,mul_left d c,mul_left d c,← Nat.mul_add,← Nat.mul_add] at h
  have v := Nat.eq_of_mul_eq_mul_left pc h
  rw [e X,sum_congr Ys (f:=f) (g:=fun Z => g Z+u₁ Z) (fun Z _ => e Z)] at v
  unfold sumMap at v
  rw [total_add,Nat.mul_add,Nat.add_right_comm,← Nat.add_assoc] at v
  exact cancel v

theorem hook_projection (h : Conic k X Ys d) (j : Nat) :
    d*unitAt (rank X k 1) j=sumMap (fun Y => unitAt (rank Y k 1) j) Ys :=
  bal_difference _ (fact_pos _) (fun Z => hook_identity (rank Z k 1) j) (bal_hook h j)

theorem unit_self (j : Nat) : unitAt j j=1 := ite_eq_left rfl

theorem hook_support (h : Conic k X Ys d) {Y : Cut} (hy : Y ∈ Ys) :
    rank Y k 1=rank X k 1 := by
  cases Nat.decEq (rank Y k 1) (rank X k 1) with
  | isTrue e => exact e
  | isFalse e =>
    have v := hook_projection h (rank Y k 1)
    obtain ⟨t,p⟩ := split_member hy
    rw [show unitAt (rank X k 1) (rank Y k 1)=0 from ite_eq_right (Ne.symm e),
      Nat.mul_zero,p] at v
    change 0=unitAt (rank Y k 1) (rank Y k 1)+_ at v
    rw [unit_self] at v
    exact False.elim (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right _ _)) v.symm)

theorem hook_mass (h : Conic k X Ys d) : d=Ys.length := by
  have v := hook_projection h (rank X k 1)
  rw [unit_self,Nat.mul_one,sum_congr Ys (g:=fun _ => 1)
    (fun Y hy => by rw [hook_support h hy,unit_self]),sum_const,Nat.mul_one] at v
  exact v

theorem zero_sum (Ys : List Cut) : sumMap (fun _ => 0) Ys=0 := (sum_const _ _).trans (Nat.mul_zero _)

theorem cone_average (h : Conic k X Ys d) (R : Parts) (p : AllPos R) (e : sumL R=1+k) :
    Ys.length * count X R=sumMap (fun Y => count Y R) Ys := by
  have v := h _ p e
  let coeff := fun (u : Bool) (Y : Cut) =>
    if parity (R.length-1)=phase u (rank X k 1) then count Y R else 0
  have s (u : Bool) : sumMap (fun Y => ribbon k Y R u) Ys=sumMap (coeff u) Ys := by
    apply sum_congr
    intro Y hy
    unfold coeff ribbon
    rw [hook_support h hy]
  unfold Balance at v
  rw [s true,s false,hook_mass h] at v
  change Ys.length * coeff true X + sumMap (coeff false) Ys =
    Ys.length * coeff false X + sumMap (coeff true) Ys at v
  have pair (u b : Bool) :
      (u=b ∧ u≠(!b)) ∨ (u≠b ∧ u=(!b)) := by cases u <;> cases b <;> decide
  have on (u : Bool) (hu : parity (R.length-1)=phase u (rank X k 1)) :
      coeff u X=count X R ∧ sumMap (coeff u) Ys=sumMap (fun Y => count Y R) Ys :=
    ⟨ite_eq_left hu,sum_congr _ (fun _ _ => ite_eq_left hu)⟩
  have off (u : Bool) (hu : parity (R.length-1)≠phase u (rank X k 1)) :
      coeff u X=0 ∧ sumMap (coeff u) Ys=0 :=
    ⟨ite_eq_right hu,(sum_congr _ (g:=fun _ => 0) (fun _ _ => ite_eq_right hu)).trans (zero_sum _)⟩
  cases pair (parity (R.length-1)) (parity (rank X k 1)) with
  | inl a =>
    obtain ⟨i,j⟩ := on true a.1
    obtain ⟨l,m⟩ := off false a.2
    rw [i,j,l,m,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at v
    exact v
  | inr a =>
    obtain ⟨i,j⟩ := off true a.1
    obtain ⟨l,m⟩ := on false a.2
    rw [i,j,l,m,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at v
    exact v.symm

theorem ribbon_ray (k : Nat) (X : Cut) (Ys : List Cut) (d : Nat) (h : Conic k X Ys d) :
    d=Ys.length ∧ ∀ Y, Y ∈ Ys → rank Y k 1=rank X k 1 ∧
      ∀ L, AllPos L → sumL L=1+k → ∀ p, ribbon k Y L p=ribbon k X L p := by
  refine ⟨hook_mass h,?_⟩
  intro Y hy
  have u := hook_support h hy
  refine ⟨u,?_⟩
  intro L pos e p
  have v := btvw61_count (1+k) X Ys (cone_average h) Y hy L pos e
  unfold ribbon
  rw [u,v]
end RibbonSchur
