import RibbonSchur.Bounds
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur

open RibbonSchur.Algebra

variable {α β γ : Type} {a b : Nat}
theorem join_mem {x : α} (s t : List α) : x ∈ s++t ↔ x ∈ s ∨ x ∈ t := by
  induction s with
  | nil => exact ⟨fun h => .inr h, fun u => u.elim (fun h => by cases h) id⟩
  | cons y s ih =>
    constructor
    · intro h
      cases h with
      | head => exact .inl (.head _)
      | tail _ u => exact (ih.mp u).elim (fun v => .inl (.tail _ v)) Or.inr
    · intro e
      cases e with
      | inl u =>
        cases u with
        | head => exact .head _
        | tail _ v => exact .tail _ (ih.mpr (.inl v))
      | inr u => exact .tail _ (ih.mpr (.inr u))

def boxes (f : α → β → γ) (s : List α) (t : List β) : List γ :=
  match s with
  | [] => []
  | x::u => t.map (f x) ++ boxes f u t

theorem boxes_mem {z : γ} (f : α → β → γ) (s : List α) (t : List β) :
    z ∈ boxes f s t ↔ ∃ x, x ∈ s ∧ ∃ y, y ∈ t ∧ f x y=z := by
  induction s with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩;cases h
  | cons x s ih =>
    rw [boxes]
    constructor
    · intro h
      cases (join_mem _ _).mp h with
      | inl u => exact ⟨x,.head _,mem_map _ _ u⟩
      | inr u =>
        obtain ⟨v,hv,w⟩ := ih.mp u
        exact ⟨v,.tail x hv,w⟩
    · rintro ⟨v,hv,w⟩
      apply (join_mem _ _).mpr
      cases hv with
      | head =>
        obtain ⟨y,hy,rfl⟩ := w
        exact .inl (map_mem _ _ hy)
      | tail _ h => exact .inr (ih.mpr ⟨_,h,w⟩)

theorem select_rows (S : List α) (P : α → Prop) (dec : ∀ x, P x ∨ ¬ P x) :
    ∃ T : List α, ∀ x, x ∈ T ↔ x ∈ S ∧ P x := by
  induction S with
  | nil =>
    exact ⟨[],fun _ => ⟨fun h => (by cases h),fun v => v.1⟩⟩
  | cons x s ih =>
    obtain ⟨t,h⟩ := ih
    cases dec x with
    | inl v =>
      refine ⟨x::t,fun y => ⟨?_,?_⟩⟩
      · intro m
        cases m with
        | head => exact ⟨.head _,v⟩
        | tail _ u => exact ⟨.tail _ ((h _).mp u).1,((h _).mp u).2⟩
      · rintro ⟨m,p⟩
        cases m with
        | head => exact .head _
        | tail _ u => exact .tail _ ((h _).mpr ⟨u,p⟩)
    | inr v =>
      refine ⟨t,fun y => ⟨?_,?_⟩⟩
      · intro m
        exact ⟨.tail _ ((h _).mp m).1,((h _).mp m).2⟩
      · rintro ⟨m,p⟩
        cases m with
        | head => exact False.elim (v p)
        | tail _ u => exact (h _).mpr ⟨u,p⟩

variable {X Y : Cut} {U V : List Cut} {R : Parts}

def targetMass (X : Cut) (R : Parts) (U : List Cut) := sumMap (fun _ : Cut => count X R) U
def sampleMass (R : Parts) (U : List Cut) := sumMap (fun Y => count Y R) U
def gap (X : Cut) (R : Parts) (U : List Cut) : Scalar :=
  (targetMass X R U : Scalar) - (sampleMass R U : Scalar)

theorem zero_gap : gap X R U=0 ↔ U.length * count X R=sampleMass R U := by
  unfold gap targetMass
  rw [sum_const]
  exact ⟨fun e => qcast_inj (req_of_sub_zero e),fun e => by rw [e,rsub_self]⟩

theorem mass_append (f : α → Nat) (S T : List α) :
    sumMap f (S++T)=sumMap f S+sumMap f T := by
  induction S with
  | nil => exact (Nat.zero_add _).symm
  | cons x s ih =>
    change f x+sumMap f (s++T) = f x+sumMap f s+sumMap f T
    rw [ih,Nat.add_assoc]

theorem gap_append (X : Cut) (R : Parts) (U V : List Cut) :
    gap X R (U++V)=gap X R U+gap X R V := by
  unfold gap targetMass sampleMass
  rw [mass_append,mass_append,qcast_add,qcast_add]
  ring

-- One or more copies. No empty row is generated even for an unused pair.
def copies (U : List Cut) : Nat → List Cut
  | 0 => U
  | i+1 => U ++ copies U i

theorem gap_copies (X : Cut) (R : Parts) (U : List Cut) (i : Nat) :
    gap X R (copies U i)=((i+1 : Nat) : Scalar)*gap X R U := by
  induction i with
  | zero => exact (CRing.one_mul _).symm
  | succ i ih =>
    rw [copies,gap_append,ih,qcast_succ (i+1)]
    ring

theorem nat_weight (h : (0 : Scalar)<(a : Scalar)-b) :
    (((a-b-1)+1 : Nat) : Scalar)=(a : Scalar)-b := by
  have v : b<a := by
    cases Nat.lt_or_ge b a with
    | inl u => exact u
    | inr u => exact False.elim (qnot_lt (qcast_le u) ((qlt_iff_sub _ _).mpr h))
  have e : 0<a-b := by
    cases Nat.eq_zero_or_pos (a-b) with
    | inr e => exact e
    | inl e =>
      have f := nadd_sub_of_le (Nat.le_of_lt v)
      rw [e,Nat.add_zero] at f
      exact False.elim (Nat.ne_of_lt v f)
  rw [nsub_add_cancel e]
  have eq := qcast_add (a-b) b
  rw [nsub_add_cancel (Nat.le_of_lt v)] at eq
  rw [eq];ring

def combine (X : Cut) (R : Parts) (U V : List Cut) :=
  copies U (sampleMass R V-targetMass X R V-1) ++
  copies V (targetMass X R U-sampleMass R U-1)

theorem gap_combine (u : 0<gap X R U) (v : 0< -gap X R V) (L : Parts) :
    gap X L (combine X R U V)= -gap X R V*gap X L U+gap X R U*gap X L V := by
  have e : -gap X R V=(sampleMass R V : Scalar)-targetMass X R V := by unfold gap;ring
  rw [e] at v
  rw [combine,gap_append,gap_copies,gap_copies,nat_weight v,nat_weight u,← e]
  rfl

abbrev Weights := List (Parts × Scalar)
def margin (X : Cut) (U : List Cut) : Weights → Scalar
  | [] => 0
  | (R,w)::t => w*gap X R U+margin X U t

theorem margin_combine (u : 0<gap X R U) (v : 0< -gap X R V) (W : Weights) :
    margin X (combine X R U V) W= -gap X R V*margin X U W+gap X R U*margin X V W := by
  induction W with
  | nil => change (0 : Scalar) = _*0+_*0; ring
  | cons a t ih =>
    obtain ⟨L,w⟩ := a
    rw [margin,margin,margin,gap_combine u v,ih]
    ring

def ClosedRows (P : List Cut → Prop) :=
  ∀ U V, P U → P V → P (U++V)

theorem close_copies {P : List Cut → Prop} (cl : ClosedRows P) (h : P U) (i : Nat) :
    P (copies U i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact cl _ _ h ih

-- Strict separation by elimination. Rows are actual integral multisets.
-- Each projected inequality is a row with zero gap in the removed coordinate.
theorem separate (X : Cut) (cols : List Parts) (P : List Cut → Prop)
    (cl : ClosedRows P)
    (avoid : ∀ U, P U → (∀ L, L ∈ cols → gap X L U=0) → False)
    (T : List (List Cut)) (valid : ∀ U, U ∈ T → P U) :
    ∃ W : Weights, W.map Prod.fst=cols ∧ ∀ U, U ∈ T → 0<margin X U W := by
  induction cols generalizing P T with
  | nil =>
    refine ⟨[],rfl,?_⟩
    intro U hu
    exact False.elim (avoid U (valid _ hu) (fun L h => by cases h))
  | cons R cols ih =>
    let D := fun U => P U ∧ gap X R U=0
    have dc : ClosedRows D := by
      intro U V u v
      refine ⟨cl _ _ u.1 v.1,?_⟩
      rw [gap_append,u.2,v.2,radd_zero]
    have step : ∀ U, D U → (∀ L, L ∈ cols → gap X L U=0) → False := by
      intro U h eq
      apply avoid _ h.1
      intro L hl
      cases hl with
      | head => exact h.2
      | tail _ k => exact eq _ k
    let S := T ++ boxes (combine X R) T T
    obtain ⟨B,f⟩ := select_rows S (fun U => gap X R U=0) (by
      intro U
      cases qle_or_lt (gap X R U) 0 with
      | inr v => exact .inr (qne_of_gt v)
      | inl h => exact (qeq_or_lt h).elim Or.inl (fun v => .inr (qne_of_lt v)))
    have good : ∀ U, U ∈ B → D U := by
      intro U hu
      obtain ⟨mem,e⟩ := (f U).mp hu
      refine ⟨?_,e⟩
      cases (join_mem _ _).mp mem with
      | inl x => exact valid _ x
      | inr w =>
        obtain ⟨Z,z,V,v,rfl⟩ := (boxes_mem _ _ _).mp w
        exact cl _ _ (close_copies cl (valid _ z) _) (close_copies cl (valid _ v) _)
    obtain ⟨W,pr,win⟩ := ih D dc step B good
    have p : ∀ U, U ∈ T → 0<gap X R U → ∀ V, V ∈ T → 0< -gap X R V →
        0< -gap X R V*margin X U W+gap X R U*margin X V W := by
      intro U hu u V hv v
      rw [← margin_combine u v]
      apply win
      apply (f _).mpr
      refine ⟨(join_mem _ _).mpr (.inr ((boxes_mem _ _ _).mpr ⟨_,hu,_,hv,rfl⟩)),?_⟩
      rw [gap_combine u v]
      ring
    obtain ⟨w,e⟩ := lift_bounds T (gap X R) (fun U => margin X U W)
      (fun U hu z => win U ((f U).mpr ⟨(join_mem _ _).mpr (.inl hu),z⟩)) p
    exact ⟨(R,w)::W,congrArg (R::·) pr,e⟩
end RibbonSchur
