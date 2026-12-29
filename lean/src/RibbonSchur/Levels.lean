import RibbonSchur.TwoFace
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 5000000
namespace RibbonSchur
open Algebra

open OrderedField
variable {R : Type} [OrderedField R] {k : Nat} {X Y Z A B : Cut}
variable {f g : Space (1+k) R}

theorem sector_class (h : Sector X Y (rib k Z : Space (1+k) R)) : EitherClass k X Y Z := by
  obtain ⟨a,b,p,q,t⟩ := h
  have eq (f : Space (1+k) R) : slack f Z=a*slack f X+b*slack f Y :=
    (pair_comm _ _).trans ((pair_ext t f).trans (eval_combination f X Y a b))
  cases sameOr k X Z with
  | inl e => exact .inl e
  | inr x =>
    cases sameOr k Y Z with
    | inl e => exact .inr e
    | inr y =>
      obtain ⟨f,_,u⟩ := exposes R k Z
      have h₁ := (u X).2 (fun w => x (sameSymm w))
      have h₂ := (u Y).2 (fun w => y (sameSymm w))
      have z := (eq f).symm.trans ((u Z).1.mpr (sameRefl _ _))
      cases splitLe p with
      | inr r => exact False.elim (nePos (plusPos (mulPos r h₁) (mulNN q (weak h₂))) z)
      | inl r =>
        cases splitLe q with
        | inr s => exact False.elim (nePos (plusPos' (mulNN p (weak h₁)) (mulPos s h₂)) z)
        | inl s =>
          have w := eq (uniform k)
          rw [eval_uniform,← r,← s,rzero_mul,rzero_mul,radd_zero] at w
          exact False.elim (nePos (volume_pos k) w)

theorem isolate_of_face (h : TwoFace R k X Y) : ∃ f : Space (1+k) R, Isolates X Y f := by
  obtain ⟨_,f,p,v⟩ := h
  refine ⟨f,p,fun Z => ?_⟩
  constructor
  · intro z
    exact sector_class ((v (rib k Z)).mp ⟨.atom _,(pair_comm _ _).trans z⟩)
  · intro e
    exact (pair_comm _ _).trans (((v (rib k Z)).mpr (sector_one e)).2)

def OnLevels (k : Nat) (X Y Z : Cut) :=
  rank Z k 1=rank X k 1 ∨ rank Z k 1=rank Y k 1
def SimultaneousMin (X Y : Cut) (f : Space (1+k) R) :=
  (rank X k 1=rank Y k 1 → slack f X=slack f Y) ∧
    ∀ Z, ¬EitherClass k X Y Z →
      (rank Z k 1=rank X k 1 → slack f X<slack f Z) ∧
      (rank Z k 1=rank Y k 1 → slack f Y<slack f Z)

-- Subtract an arbitrary offset on one rank and leave the other ranks alone.
theorem shift_rank (f : Space (1+k) R) (X : Cut) :
    ∃ g : Space (1+k) R, ∀ Z, slack g Z=
      if rank Z k 1=rank X k 1 then slack f Z-slack f X else slack f Z := by
  obtain ⟨t,e⟩ := solveMul (nePos (volume_pos (R:=R) k)) (slack f X)
  refine ⟨minus f (scale t (hookVector k (rank X k 1))),?_⟩
  intro Z
  rw [slack_minus,slack_scale,eval_hook,unitAt]
  split
  · change slack f Z-t*(volume R k*1)=_
    rw [rmul_one,e]
  · change slack f Z-t*(volume R k*0)=_
    ring

theorem shift_both (f : Space (1+k) R) (X Y : Cut) :
    ∃ g : Space (1+k) R, ∀ Z, slack g Z=
      if rank Z k 1=rank X k 1 then slack f Z-slack f X
      else if rank Z k 1=rank Y k 1 then slack f Z-slack f Y else slack f Z := by
  obtain ⟨v,a⟩ := shift_rank f Y
  obtain ⟨g,b⟩ := shift_rank v X
  refine ⟨g,?_⟩
  intro Z
  rw [b,a,a]
  cases Nat.decEq (rank Z k 1) (rank X k 1) with
  | isFalse h => rw [ite_eq_right h,ite_eq_right h]
  | isTrue h =>
    rw [ite_eq_left h,ite_eq_left h,h]
    split <;> ring

theorem off_levels (k : Nat) (X Y Z : Cut) :
    OnLevels k X Y Z ∨ ¬OnLevels k X Y Z := by
  cases Nat.decEq (rank Z k 1) (rank X k 1) with
  | isTrue e => exact .inl (.inl e)
  | isFalse e =>
    cases Nat.decEq (rank Z k 1) (rank Y k 1) with
    | isTrue a => exact .inl (.inr a)
    | isFalse a => exact .inr (fun v => v.elim e a)
theorem level_penalty (R : Type) [OrderedField R] (k : Nat) (X Y : Cut) :
    ∃ v : Space (1+k) R, ∀ Z, (OnLevels k X Y Z → slack v Z=0) ∧
      (¬OnLevels k X Y Z → 0<slack v Z) := by
  obtain ⟨v,e⟩ := shift_both (uniform (R:=R) k) X Y
  refine ⟨v,?_⟩
  intro Z
  rw [e,eval_uniform,eval_uniform,eval_uniform,rsub_self]
  split
  · rename_i h
    exact ⟨fun _ => rfl,fun u => False.elim (u (.inl h))⟩
  · rename_i h
    split
    · rename_i a
      exact ⟨fun _ => rfl,fun u => False.elim (u (.inr a))⟩
    · rename_i a
      exact ⟨fun u => False.elim (u.elim h a),fun _ => volume_pos k⟩

theorem isolate_min (u : SimultaneousMin X Y f) :
    ∃ g : Space (1+k) R, Isolates X Y g := by
  obtain ⟨v,e⟩ := shift_both f X Y
  obtain ⟨p,h⟩ := level_penalty R k X Y
  obtain ⟨t,_,b⟩ := dominate p v
  let g := plus (scale t p) v
  have a Z (q : OnLevels k X Y Z) : slack g Z=slack v Z := by
    rw [show g=plus (scale t p) v from rfl,slack_plus,slack_scale,(h Z).1 q,rmul_zero,CRing.zero_add]
  have x : slack g X=0 := by rw [a X (.inl rfl),e,ite_eq_left rfl,rsub_self]
  have y : slack g Y=0 := by
    rw [a Y (.inr rfl),e]
    split
    · rename_i j; rw [u.1 j.symm,rsub_self]
    · rw [ite_eq_left rfl,rsub_self]
  have z Z (c : EitherClass k X Y Z) : slack g Z=0 :=
    c.elim (fun j => (slack_same j g).trans x) (fun j => (slack_same j g).trans y)
  have pos Z (c : ¬EitherClass k X Y Z) : 0<slack g Z := by
    cases off_levels k X Y Z with
    | inr q =>
      unfold g
      rw [slack_plus,slack_scale]
      exact b Z ((h Z).2 q)
    | inl q =>
      rw [a Z q,e]
      split
      · rename_i r; exact subPos ((u.2 Z c).1 r)
      · rename_i r
        have s := q.resolve_left r
        rw [ite_eq_left s]; exact subPos ((u.2 Z c).2 s)
  have choose Z : EitherClass k X Y Z ∨ ¬EitherClass k X Y Z :=
    (sameOr k X Z).elim (fun j => .inl (.inl j)) (fun j =>
      (sameOr k Y Z).elim (fun i => .inl (.inr i)) (fun i => .inr (fun c => c.elim j i)))
  exact ⟨g,fun Z => (choose Z).elim (fun c => leEq (z Z c).symm) (fun c => weak (pos Z c)),
    fun Z => ⟨fun j => (choose Z).elim id (fun c => False.elim (nePos (pos Z c) j)),z Z⟩⟩

-- No comparison against any other rank is needed.
theorem two_face_iff (R : Type) [OrderedField R] (u : ¬EqualCounts (1+k) X Y) :
    TwoFace R k X Y ↔ ∃ f : Space (1+k) R, SimultaneousMin X Y f := by
  constructor
  · intro h
    obtain ⟨f,c,e⟩ := isolate_of_face h
    have x := (e X).mpr (.inl (sameRefl _ _))
    have y := (e Y).mpr (.inr (sameRefl _ _))
    refine ⟨f,fun _ => x.trans y.symm,?_⟩
    intro Z v
    have q := (splitLe (c Z)).elim (fun z => False.elim (v ((e Z).mp z.symm))) id
    rw [x,y]
    exact ⟨fun _ => q,fun _ => q⟩
  · rintro ⟨f,h⟩
    obtain ⟨g,e⟩ := isolate_min h
    exact two_face u e

-- A positive exchange of the two rays with any outside summand obstructs adjacency.
theorem exchange_obstruction (R : Type) [OrderedField R] (u : ¬EitherClass k X Y A)
    (eq : VEq (plus (rib k X) (rib k Y) : Space (1+k) R) (plus (rib k A) (rib k B))) :
    ¬TwoFace R k X Y := by
  intro h
  obtain ⟨f,c,e⟩ := isolate_of_face h
  have r := pair_ext eq f
  rw [pair_plus,pair_plus,pair_comm (rib k X),pair_comm (rib k Y),
      pair_comm (rib k A),pair_comm (rib k B)] at r
  change slack f X+slack f Y=slack f A+slack f B at r
  rw [(e X).mpr (.inl (sameRefl _ _)),(e Y).mpr (.inr (sameRefl _ _)),radd_zero] at r
  cases splitLe (c A) with
  | inl z => exact u ((e A).mp z.symm)
  | inr p => exact nePos (plusPos p (c B)) r.symm

end RibbonSchur
