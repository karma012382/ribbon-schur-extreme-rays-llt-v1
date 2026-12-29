import RibbonSchur.Fiber
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 5000000
namespace RibbonSchur
open Algebra

open OrderedField
variable {R : Type} [OrderedField R] {k : Nat} {X Y Z : Cut}
variable {f g v : Space (1+k) R}

def EitherClass (k : Nat) (X Y Z : Cut) :=
  EqualCounts (1+k) X Z ∨ EqualCounts (1+k) Y Z
def Isolates (X Y : Cut) (f : Space (1+k) R) :=
  Cone f ∧ ∀ Z, slack f Z=0 ↔ EitherClass k X Y Z

-- The primal ribbon cone, including zero, with pointwise vector equality.
inductive RibbonCone (k : Nat) (R : Type) [OrderedField R] : Space (1+k) R → Prop where
  | atom (Z : Cut) : RibbonCone k R (rib k Z)
  | zero : RibbonCone k R nullVec
  | step {Z : Cut} {a : R} {v} : 0≤a → RibbonCone k R v →
      RibbonCone k R (plus (scale a (rib k Z)) v)
  | ext {v w} : VEq v w → RibbonCone k R v → RibbonCone k R w

def combination (k : Nat) (X Y : Cut) (a b : R) :=
  plus (scale a (rib k X)) (scale b (rib k Y))
def Sector (X Y : Cut) (v : Space (1+k) R) :=
  ∃ a b : R, 0≤a ∧ 0≤b ∧ VEq v (combination k X Y a b)
def FreePair (R : Type) [OrderedField R] (k : Nat) (X Y : Cut) :=
  ∀ a b : R, VEq (combination k X Y a b) nullVec → a=0 ∧ b=0
def TwoFace (R : Type) [OrderedField R] (k : Nat) (X Y : Cut) :=
  FreePair R k X Y ∧ ∃ f : Space (1+k) R, Cone f ∧ ∀ v,
    (RibbonCone k R v ∧ pair v f=0) ↔ Sector X Y v

theorem rib_same (e : EqualCounts (1+k) X Y) :
    VEq (rib k Y : Space (1+k) R) (rib k X) :=
  pair_perfect _ _ (slack_same e)
theorem eval_combination (f : Space (1+k) R) (X Y : Cut) (a b : R) :
    pair (combination k X Y a b) f=a*slack f X+b*slack f Y := by
  rw [combination,pair_plus,pair_scale,pair_scale,pair_comm _ f,pair_comm _ f]
  rfl

theorem free_pair (R : Type) [OrderedField R] (u : ¬EqualCounts (1+k) X Y) :
    FreePair R k X Y := by
  intro a b h
  have eq (f : Space (1+k) R) : a*slack f X+b*slack f Y=0 := by
    rw [← eval_combination,pair_ext h,pair_zero]
  obtain ⟨f,_,p⟩ := exposes R k X
  obtain ⟨g,_,q⟩ := exposes R k Y
  constructor
  · have v := eq g
    rw [(q _).1.mpr (sameRefl _ _),rmul_zero,radd_zero] at v
    exact cancelMul (nePos ((q X).2 (fun e => u (sameSymm e)))) (v.trans (rzero_mul _).symm)
  · have v := eq f
    rw [(p _).1.mpr (sameRefl _ _),rmul_zero,CRing.zero_add] at v
    exact cancelMul (nePos ((p Y).2 u)) (v.trans (rzero_mul _).symm)

theorem cone_pair_nn (c : Cone f) (h : RibbonCone k R v) : 0≤pair v f := by
  induction h with
  | atom Z => rw [pair_comm]; exact c Z
  | zero => rw [pair_zero]; exact refl _
  | step p _ ih =>
    rw [pair_plus,pair_scale,pair_comm _ f]
    exact plusNN (mulNN p (c _)) ih
  | ext e _ ih => rw [← pair_ext e]; exact ih

theorem sector_zero (X Y : Cut) : Sector X Y (nullVec : Space (1+k) R) := by
  refine ⟨0,0,refl _,refl _,?_⟩
  intro i
  unfold combination nullVec plus scale
  ring

theorem sector_one (e : EitherClass k X Y Z) : Sector X Y (rib k Z : Space (1+k) R) := by
  cases e with
  | inl u =>
    refine ⟨1,0,weak positive,refl _,?_⟩
    intro i
    unfold combination plus scale
    rw [rib_same u i]; ring
  | inr u =>
    refine ⟨0,1,refl _,weak positive,?_⟩
    intro i
    unfold combination plus scale
    rw [rib_same u i]; ring

theorem sector_step {a : R} (p : 0≤a) (e : EitherClass k X Y Z) (s : Sector X Y v) :
    Sector X Y (plus (scale a (rib k Z)) v) := by
  obtain ⟨b,c,h,j,t⟩ := s
  cases e with
  | inl u =>
    refine ⟨a+b,c,plusNN p h,j,?_⟩
    intro i
    change a*rib k Z i+v i=_
    rw [t i,rib_same u i]
    unfold combination plus scale
    ring
  | inr u =>
    refine ⟨b,a+c,h,plusNN p j,?_⟩
    intro i
    change a*rib k Z i+v i=_
    rw [t i,rib_same u i]
    unfold combination plus scale
    ring

theorem sector_of_zero (e : Isolates X Y f) (h : RibbonCone k R v) (z : pair v f=0) :
    Sector X Y v := by
  induction h with
  | atom Z =>
    rw [pair_comm] at z
    exact sector_one ((e.2 Z).mp z)
  | zero => exact sector_zero _ _
  | @step Z a v p m ih =>
    rw [pair_plus,pair_scale,pair_comm _ f] at z
    have b := cone_pair_nn e.1 m
    have q := mulNN p (e.1 Z)
    have w : pair v f=0 := (splitLe b).elim Eq.symm (fun g => False.elim (nePos (plusPos' q g) z))
    obtain ⟨i,j,l,r,t⟩ := ih w
    cases splitLe p with
    | inl u =>
      refine ⟨i,j,l,r,?_⟩
      intro d
      unfold plus scale
      rw [← u,rzero_mul,CRing.zero_add]
      exact t d
    | inr u =>
      have y : slack f Z=0 := (splitLe (e.1 Z)).elim Eq.symm
        (fun g => False.elim (nePos (plusPos (mulPos u g) b) z))
      exact sector_step p ((e.2 _).mp y) ⟨i,j,l,r,t⟩
  | @ext v w u _ ih =>
    obtain ⟨a,b,p,q,t⟩ := ih ((pair_ext u f).trans z)
    exact ⟨a,b,p,q,fun i => (u i).symm.trans (t i)⟩

theorem sector_in (s : Sector X Y v) : RibbonCone k R v := by
  obtain ⟨a,b,p,q,t⟩ := s
  have h := RibbonCone.step (k:=k) (Z:=X) p (RibbonCone.step (Z:=Y) q .zero)
  apply RibbonCone.ext _ h
  intro i
  rw [t i]
  unfold combination plus nullVec
  rw [radd_zero]

theorem two_face (u : ¬EqualCounts (1+k) X Y) (h : Isolates X Y f) : TwoFace R k X Y := by
  refine ⟨free_pair R u,f,h.1,fun v => ⟨fun z => sector_of_zero h z.1 z.2,fun s => ⟨sector_in s,?_⟩⟩⟩
  obtain ⟨a,b,_,_,t⟩ := s
  rw [pair_ext t,eval_combination,(h.2 X).mpr (.inl (sameRefl _ _)),
    (h.2 Y).mpr (.inr (sameRefl _ _)),rmul_zero,rmul_zero,radd_zero]

theorem isolated_fiber_edge (R : Type) [OrderedField R] (u : ¬EqualCounts (1+k) X Y)
    {d : Nat} (h : Tight (1+k) d X) (e : ∀ Z, Trunc (1+k) d X Z ↔ EitherClass k X Y Z) :
    TwoFace R k X Y := by
  obtain ⟨f,c,z⟩ := exposed_fiber R h
  exact two_face u (f:=f) ⟨c,fun Z => (z Z).trans (e Z)⟩

theorem depth_three_edge (R : Type) [OrderedField R] (u : ¬EqualCounts (1+k) X Y)
    (e : ∀ Z, Trunc (1+k) 1 X Z ↔ EitherClass k X Y Z) : TwoFace R k X Y :=
  isolated_fiber_edge R u (tight_three (Nat.add_pos_left Nat.one_pos k) X) e

end RibbonSchur
