import RibbonSchur.Depth
import RibbonSchur.Separate
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur

open RibbonSchur.Algebra
variable {n k : Nat} {X Y : Cut} {R : Parts}

def shortCoord (n k : Nat) (R : Parts) := AllPos R ∧ sumL R=n ∧ R.length≤k+2
def EqualCounts (n : Nat) (X Y : Cut) :=
  ∀ R, AllPos R → sumL R=n → count Y R=count X R

def slots : Nat → Parts
  | 0 => [0]
  | a+1 => (a+1)::slots a

theorem slot_in {a b : Nat} (h : a≤b) : a ∈ slots b := by
  induction h with
  | refl => cases a <;> exact .head _
  | step _ ih => exact .tail _ ih

def pool (n : Nat) : Nat → List Parts
  | 0 => [[]]
  | l+1 => [] :: boxes List.cons (slots n) (pool n l)

theorem pool_in (v : sumL R≤n) (b : R.length≤k) : R ∈ pool n k := by
  induction k generalizing R with
  | zero =>
    cases R with
    | nil => exact .head _
    | cons a t => exact False.elim (Nat.not_succ_le_zero _ b)
  | succ k ih =>
    cases R with
    | nil => exact .head _
    | cons a t =>
      change a+sumL t≤n at v
      exact .tail _ ((boxes_mem _ _ _).mpr
        ⟨a,slot_in (Nat.le_trans (Nat.le_add_right a _) v),t,
          ih (Nat.le_trans (Nat.le_add_left _ _) v) (Nat.le_of_succ_le_succ b),rfl⟩)

theorem pos_dec (R : Parts) : AllPos R ∨ ¬ AllPos R := by
  induction R with
  | nil => exact .inl True.intro
  | cons a t ih =>
    cases Nat.eq_zero_or_pos a with
    | inl e => exact .inr (fun h => Nat.ne_of_gt h.1 e)
    | inr p => exact ih.elim (fun h => .inl ⟨p,h⟩) (fun u => .inr (fun v => u v.2))

theorem finite_cols (n k : Nat) :
    ∃ C : List Parts, ∀ R, R ∈ C ↔ shortCoord n k R := by
  obtain ⟨C,h⟩ := select_rows (pool n (k+2)) (shortCoord n k) (by
    intro R
    cases pos_dec R with
    | inr u => exact .inr (fun h => u h.1)
    | inl p =>
      cases Nat.decEq (sumL R) n with
      | isFalse u => exact .inr (fun h => u h.2.1)
      | isTrue e =>
        cases Nat.lt_or_ge (k+2) R.length with
        | inr b => exact .inl ⟨p,e,b⟩
        | inl u => exact .inr (fun h => Nat.not_le_of_lt u h.2.2))
  exact ⟨C,fun R => ⟨fun m => ((h _).mp m).2,fun s => (h _).mpr
    ⟨pool_in (Nat.le_of_eq s.2.1) s.2.2,s⟩⟩⟩

def pushBit (b : Bool) (X : Cut) : Cut
  | 0 => b
  | i+1 => X i

def grid : Nat → List Cut
  | 0 => [fun _ => false]
  | i+1 => boxes pushBit [false,true] (grid i)

theorem grid_in (n : Nat) (Y : Cut) :
    ∃ Z, Z ∈ grid n ∧ ∀ i, i<n → Z i=Y i := by
  induction n generalizing Y with
  | zero => exact ⟨_,.head _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨Z,hz,u⟩ := ih (fun i => Y (i+1))
    have b : Y 0 ∈ [false,true] := by
      cases Y 0 with
      | false => exact .head _
      | true => exact .tail _ (.head _)
    refine ⟨_,(boxes_mem _ _ _).mpr ⟨_,b,_,hz,rfl⟩,?_⟩
    intro i h
    cases i with
    | zero => rfl
    | succ i => exact u i (Nat.lt_of_succ_lt_succ h)

theorem grid_counts (hn : 0<n) (Y : Cut) : ∃ Z, Z ∈ grid (n+1) ∧ EqualCounts n Y Z := by
  obtain ⟨Z,hz,u⟩ := grid_in (n+1) Y
  have g : EquivAt n Y Z := by
    apply tag_fix hn
    intro i
    unfold H row
    have b : bar n i ≤ n := Nat.sub_le _ _
    rw [u _ (Nat.lt_succ_of_le b),u _ (Nat.lt_succ_of_le (Nat.le_of_lt (Nat.mod_lt i hn)))]
  refine ⟨Z,hz,?_⟩
  intro L p e
  have q := g L p e
  rw [tag_eq_count,tag_eq_count] at q
  exact Nat.eq_of_mul_eq_mul_left (mult_pos _) q

-- Offset k corresponds to maximum length k+2.
def Trunc (n k : Nat) (X Y : Cut) :=
  ∀ L, AllPos L → sumL L=n → L.length≤k+2 → count Y L=count X L
def Tight (n k : Nat) (X : Cut) :=
  ∀ U : List Cut, (∀ L, AllPos L → sumL L=n → L.length≤k+2 →
    Mean X U (fun Y => count Y L)) → ∀ Y, Y∈U → Trunc n k X Y
theorem tight_bound (o : Omega n k) (X : Cut) : Tight n k X :=
  fun U a Y m L p e _ => btvw61_depth o X U a Y m L p e
theorem truncate_counts (u : EqualCounts n X Y) : Trunc n k X Y := fun L p e _ => u L p e

theorem trunc_choice (n k : Nat) (X Y : Cut) : Trunc n k X Y ∨ ¬Trunc n k X Y := by
  obtain ⟨C,h⟩ := finite_cols n k
  let P := fun A : List Parts => ∀ L, L ∈ A → count Y L=count X L
  have f (A) : P A ∨ ¬ P A := by
    induction A with
    | nil => exact .inl (fun _ m => by cases m)
    | cons R A ih =>
      cases Nat.decEq (count Y R) (count X R) with
      | isFalse u => exact .inr (fun eq => u (eq R (.head _)))
      | isTrue e =>
        cases ih with
        | inr u => exact .inr (fun eq => u (fun _ m => eq _ (.tail _ m)))
        | inl v =>
          left
          intro L m
          cases m with
          | head => exact e
          | tail _ w => exact v _ w
  cases f C with
  | inl v => exact .inl (fun L p e b => v L ((h _).mpr ⟨p,e,b⟩))
  | inr u =>
    right
    intro eq
    apply u
    intro L m
    obtain ⟨p,e,b⟩ := (h _).mp m
    exact eq _ p e b

theorem counts_choice (o : Omega n k) (X Y : Cut) : EqualCounts n X Y ∨ ¬ EqualCounts n X Y :=
  (trunc_choice n k X Y).elim (fun v => .inl (depth_injective o X Y v))
    (fun v => .inr (fun u => v (truncate_counts u)))

def Supported (n k : Nat) (W : Weights) :=
  ∀ R, R ∈ W.map Prod.fst → shortCoord n k R

def score (X : Cut) : Weights → Scalar
  | [] => 0
  | (L,w)::t => w*(count X L : Scalar)+score X t

theorem score_margin (X Y : Cut) (W : Weights) :
    margin X [Y] W=score X W-score Y W := by
  induction W with
  | nil => exact (rsub_self 0).symm
  | cons a t ih =>
    obtain ⟨L,w⟩ := a
    have v : gap X L [Y]=(count X L : Scalar)-(count Y L : Scalar) := by
      change ((count X L+0 : Nat) : Scalar)-((count Y L+0 : Nat) : Scalar)=_
      rw [Nat.add_zero,Nat.add_zero]
    rw [score,score,margin,v,ih]
    ring

theorem score_trunc {W : Weights} (s : Supported n k W) (e : Trunc n k X Y) :
    score Y W=score X W := by
  induction W with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨R,w⟩ := a
    obtain ⟨p,u,b⟩ := s R (.head _)
    rw [score,score,e _ p u b,ih (fun _ h => s _ (.tail _ h))]

theorem expose_trunc (hn : 0<n) (X : Cut) (rigid : Tight n k X) :
    ∃ W : Weights, Supported n k W ∧ ∀ Y, ¬ Trunc n k X Y → score Y W < score X W := by
  obtain ⟨C,f⟩ := finite_cols n k
  obtain ⟨A,g⟩ := select_rows (grid (n+1)) (fun Y => ¬ Trunc n k X Y) (fun Y =>
    (trunc_choice n k X Y).elim (fun e => .inr (fun v => v e)) Or.inl)
  let Bad := fun U : List Cut => ∃ Y, Y ∈ U ∧ ¬ Trunc n k X Y
  have close : ClosedRows Bad := by
    rintro U V ⟨Y,m,u⟩ _
    exact ⟨Y,(join_mem _ _).mpr (.inl m),u⟩
  have avoid : ∀ U, Bad U → (∀ L, L ∈ C → gap X L U=0) → False := by
    rintro U ⟨Y,m,u⟩ eq
    exact u (rigid U (fun L p e b =>
      zero_gap.mp (eq _ ((f L).mpr ⟨p,e,b⟩))) Y m)
  obtain ⟨W,pr,m⟩ := separate X C Bad close avoid (A.map (fun Y => [Y])) (by
    intro U hu
    obtain ⟨Y,y,rfl⟩ := mem_map _ _ hu
    exact ⟨Y,.head _,((g Y).mp y).2⟩)
  have s : Supported n k W := fun L h => (f L).mp (pr ▸ h)
  refine ⟨W,s,?_⟩
  intro Y u
  obtain ⟨Z,hz,e⟩ := grid_counts hn Y
  have z : Z ∈ A := (g Z).mpr ⟨hz,fun v => u (fun L p i b => (e L p i).symm.trans (v _ p i b))⟩
  have win := m [Z] (map_mem A (fun Y => [Y]) z)
  rw [score_margin,score_trunc s (truncate_counts e)] at win
  exact (qlt_iff_sub _ _).mpr win
theorem expose_short (o : Omega n k) (X : Cut) :
    ∃ W : Weights, Supported n k W ∧ ∀ Y, ¬ EqualCounts n X Y → score Y W < score X W := by
  obtain ⟨W,s,h⟩ := expose_trunc (omega_pos o) X (tight_bound o X)
  exact ⟨W,s,fun Y e => h Y (fun t => e (depth_injective o X Y t))⟩
end RibbonSchur
