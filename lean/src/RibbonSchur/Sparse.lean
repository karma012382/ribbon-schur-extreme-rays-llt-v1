import RibbonSchur.Exchange
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 8000000
namespace RibbonSchur
open Pairs Pairs.BitPair Algebra
variable {n d i j a b : Nat} {X Y Z : Cut} {S T : List Cut} {L : Parts}

def SharedThree (n : Nat) (X : Cut) (S : List Cut) :=
  ∀ Y, Y ∈ S → Trunc n 1 X Y
theorem shared_mean (h : SharedThree n X S) : ThreeMean n X S := by
  intro R p e _ l
  apply (count_mean_iff _ _ _ _).mpr
  exact mean_congr (mean_const X S (count X R)) rfl (fun Y m => (h Y m R p e l).symm)

-- A nonconstant two-valued test exists on every unresolved subfamily.
theorem relative_test (o : Omega n d) (h : SharedThree n X S)
    (bad : ¬∀ Y, Y ∈ S → EqualCounts n X Y) :
    ∃ L i j, shortCoord n d L ∧ ReadsPair n X S L i j ∧ ∃ Y ∈ S, tag n Y L ≠ tag n X L := by
  obtain ⟨C,cols⟩ := finite_cols n d
  have dec : Decidable (∃ L ∈ C, ∃ i ∈ slots n, ∃ j ∈ slots n, ReadsPair n X S L i j ∧
      ∃ Y ∈ S, tag n Y L ≠ tag n X L) := by unfold ReadsPair; infer_instance
  cases dec with
  | isTrue u =>
    obtain ⟨L,c,i,_,j,_,r,v⟩ := u
    exact ⟨L,i,j,(cols L).mp c,r,v⟩
  | isFalse none =>
    apply False.elim
    apply bad
    have t : Tests n X S := by
      intro L p e w r
      cases r with
      | inl l => exact shared_mean h L p e w l
      | inr v =>
        obtain ⟨i,j,f⟩ := v
        refine mean_congr (mean_const X S (tag n X L)) rfl ?_
        intro Y m
        cases Nat.decEq (tag n Y L) (tag n X L) with
        | isTrue eq => exact eq.symm
        | isFalse ne =>
          refine False.elim (none ⟨L,(cols L).mpr ⟨p,e,w d o⟩,i%n,
            slot_in (Nat.le_of_lt (Nat.mod_lt _ (omega_pos o))),j%n,
            slot_in (Nat.le_of_lt (Nat.mod_lt _ (omega_pos o))),?_,Y,m,ne⟩)
          intro U u V v z
          apply f U u V v
          rw [row_mod U (small (Nat.mod_lt i (omega_pos o))).symm,
            row_mod U (small (Nat.mod_lt j (omega_pos o))).symm,
            row_mod V (small (Nat.mod_lt i (omega_pos o))).symm,
            row_mod V (small (Nat.mod_lt j (omega_pos o))).symm]
          exact z
    intro Y m R p e
    have q := relative_rigidity n X S t Y m R p e
    rw [tag_eq_count,tag_eq_count] at q
    exact Nat.eq_of_mul_eq_mul_left (mult_pos _) q

def Linked (n : Nat) (X : Cut) (S : List Cut) (i j : Nat) : Prop :=
  ∀ Y, Y ∈ S → (row n i Y=row n i X ↔ row n j Y=row n j X)
def CoversRows (n : Nat) (X : Cut) (S : List Cut) (D : List Nat) : Prop :=
  ∀ i, ∃ a ∈ D, Linked n X S i a

theorem link_symm (u : Linked n X S i j) : Linked n X S j i :=
  fun Y h => (u Y h).symm
theorem link_trans (u : Linked n X S i j) (v : Linked n X S j a) : Linked n X S i a :=
  fun Y h => (u Y h).trans (v Y h)
theorem link_sub (u : Linked n X S i j) (m : ∀ Y, Y ∈ T → Y ∈ S) : Linked n X T i j :=
  fun Y h => u Y (m Y h)
theorem link_bits (u v x y : BitPair) (a : size u=size x) (b : size v=size y) (c : size x=size y) :
    (u=v ↔ x=y) ↔ (u=x ↔ v=y) := by
  revert a b c
  cases u <;> cases v <;> cases x <;> cases y <;> decide

theorem binary_truth {P Q T : Prop} [Decidable P] [Decidable Q] [Decidable T]
    (u : ¬(P ↔ Q)) : (T ↔ P) ∨ (T ↔ Q) := by
  cases Decidable.em P <;> cases Decidable.em Q <;> cases Decidable.em T <;>
    first | (left; constructor <;> intro <;> first | assumption | contradiction)
          | (right; constructor <;> intro <;> first | assumption | contradiction)
          | (apply False.elim; apply u; constructor <;> intro <;> first | assumption | contradiction)

theorem split_link (hn : 0<n) (h : SharedThree n X S) (r : ReadsPair n X S L i j)
    (z : Z ∈ S) (bad : tag n Z L≠tag n X L) :
    ¬Linked n X S i j ∧
    ∀ Y, Y ∈ S → (tag n Y L=tag n X L ↔ (row n i Y=row n i X ↔ row n j Y=row n j X)) ∧
      (tag n Y L=tag n X L ∨ tag n Y L=tag n Z L) := by
  have sz := fun U (m : U ∈ S) => size_three hn (shared_mean h) m
  have diff : ¬(row n i X=row n j X ↔ row n i Z=row n j Z) :=
    fun e => bad (r Z (.tail X z) X (.head _) e.symm)
  have same : size (row n i X)=size (row n j X) := by
    cases bpDec (row n i X) (row n j X) with
    | isTrue u => exact congrArg size u
    | isFalse u =>
      cases bpDec (row n i Z) (row n j Z) with
      | isTrue e => exact (sz Z z i).symm.trans ((congrArg size e).trans (sz Z z j))
      | isFalse e => exact False.elim (diff ⟨fun t => False.elim (u t),fun t => False.elim (e t)⟩)
  constructor
  · intro g
    exact diff ((link_bits _ _ _ _ (sz Z z i) (sz Z z j) same).mpr (g Z z)).symm
  intro Y m
  have bit := link_bits _ _ _ _ (sz Y m i) (sz Y m j) same
  have t := binary_truth (T:=row n i Y=row n j Y) diff
  cases t with
  | inl u =>
    have e := r Y (.tail X m) X (.head _) u
    exact ⟨⟨fun _ => bit.mp u,fun _ => e⟩,.inl e⟩
  | inr u =>
    have e := r Y (.tail X m) Z (.tail X z) u
    exact ⟨⟨fun q => False.elim (bad (e.symm.trans q)),
      fun q => False.elim (diff ((bit.mpr q).symm.trans u))⟩,.inr e⟩

theorem discard {D : List Nat} (m : a ∈ D) :
    ∃ E : List Nat, E.length<D.length ∧ ∀ b, b ∈ D → b≠a → b ∈ E := by
  induction m with
  | head tail =>
    refine ⟨tail,Nat.lt_succ_self _,?_⟩
    intro b u q
    cases u with
    | head => exact False.elim (q rfl)
    | tail _ h => exact h
  | tail c _ ih =>
    obtain ⟨E,l,u⟩ := ih
    refine ⟨c::E,Nat.succ_lt_succ l,?_⟩
    intro b v q
    cases v with
    | head => exact .head _
    | tail _ h => exact .tail _ (u _ h q)

theorem merge_cover {D : List Nat} (cov : CoversRows n X S D)
    (m : ∀ Y, Y ∈ T → Y ∈ S) (old : ¬Linked n X S i j) (new : Linked n X T i j) :
    ∃ E : List Nat, E.length<D.length ∧ CoversRows n X T E := by
  obtain ⟨a,p,u⟩ := cov i
  obtain ⟨b,q,v⟩ := cov j
  have neq : b ≠ a := by
    intro e
    subst b
    exact old (link_trans u (link_symm v))
  obtain ⟨E,l,f⟩ := discard p
  refine ⟨E,l,?_⟩
  intro k
  obtain ⟨c,t,w⟩ := cov k
  cases Nat.decEq c a with
  | isFalse z => exact ⟨c,f _ t z,link_sub w m⟩
  | isTrue z =>
    subst c
    exact ⟨b,f b q neq,link_trans (link_sub w m)
      (link_trans (link_symm (link_sub u m)) (link_trans new (link_sub v m)))⟩

-- Integer digits. The complement for a negative coefficient adds a constant.
abbrev Columns := List (Parts × Bool)
def digit (F : Nat) (Y : Cut) (L : Parts) (b : Bool) :=
  if b then count Y L else F-count Y L
def merit (F : Nat) (Y : Cut) : Columns → Nat
  | [] => 0
  | (L,b)::W => digit F Y L b * (F+1)^W.length + merit F Y W
def ShortList (n d : Nat) (W : Columns) :=
  ∀ e, e ∈ W → shortCoord n d e.1

theorem valid_bound (Y : Cut) (s : Nat) (L : Parts) : valid Y s L ≤ 1 := by
  induction L generalizing s with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    cases t with
    | nil => exact Nat.le_refl _
    | cons y t =>
      rw [valid]
      cases Y (s+x) with
      | false => rw [bit,Nat.zero_mul]; exact Nat.zero_le _
      | true => rw [bit,Nat.one_mul]; exact ih _

theorem count_bound (Y : Cut) (l : L.length≤d) : count Y L ≤ fact d := by
  have e := orbit_add L (valid Y 0) (fun w => 1-valid Y 0 w)
  have z := orbit_congr L (fun w => valid Y 0 w+(1-valid Y 0 w)) (fun _ => 1)
    (fun w _ => nadd_sub_of_le (valid_bound Y 0 w))
  rw [z,orbit_const,Nat.mul_one] at e
  have v : tag 0 Y L ≤ fact L.length := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e.symm)
  rw [tag_eq_count] at v
  have q := Nat.le_trans (Nat.le_mul_of_pos_left (count Y L) (mult_pos _)) v
  induction l with
  | refl => exact q
  | step h ih => exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem merit_bound {W : Columns} (p : ShortList n d W) (Y : Cut) :
    merit (fact (d+2)) Y W < (fact (d+2)+1)^W.length := by
  induction W with
  | nil => exact Nat.one_pos
  | cons e W ih =>
    obtain ⟨L,b⟩ := e
    let F := fact (d+2)
    have s : digit F Y L b≤F := by
      cases b with
      | false => exact Nat.sub_le _ _
      | true => exact count_bound Y (p _ (.head _)).2.2
    have t := ih (fun _ m => p _ (.tail _ m))
    have h := Nat.add_lt_add_left t (F*(F+1)^W.length)
    change digit F Y L b*(F+1)^W.length + merit F Y W < (F+1)^(W.length+1)
    rw [Nat.pow_succ,Nat.mul_comm _ (F+1),Nat.succ_mul]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ s) _) h

theorem merit_head {W : Columns} (p : ShortList n d W) {b : Bool}
    (h : digit (fact (d+2)) Y L b < digit (fact (d+2)) X L b) :
    merit (fact (d+2)) Y ((L,b)::W) < merit (fact (d+2)) X ((L,b)::W) := by
  let F := fact (d+2)
  let B := (F+1)^W.length
  let u := digit F Y L b
  let v := digit F X L b
  have t : (u+1)*B≤v*B := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at t
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (merit_bound p Y) (u*B))
    (Nat.le_trans t (Nat.le_add_right _ _))

theorem digit_strict {F : Nat} (hx : count X L≤F) (hz : count Z L≤F)
    (u : count Z L≠count X L) : ∃ b, digit F Z L b<digit F X L b := by
  cases Nat.lt_trichotomy (count Z L) (count X L) with
  | inl e => exact ⟨true,e⟩
  | inr v =>
    cases v with
    | inl e => exact False.elim (u e)
    | inr e =>
      refine ⟨false,?_⟩
      change F - count Z L < F - count X L
      apply Nat.lt_of_add_lt_add_left (n:=count X L)
      rw [nadd_sub_of_le hx]
      exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_right e _) (nadd_sub_of_le hz)

theorem tag_to_count (v : tag n Y L=tag n X L) : count Y L=count X L := by
  rw [tag_eq_count,tag_eq_count] at v
  exact Nat.eq_of_mul_eq_mul_left (mult_pos _) v

-- Each step merges two previously independent classes of row predicates.
theorem compress_tests (o : Omega n d) (k : Nat) {D : List Nat} (l : D.length≤k)
    (h : SharedThree n X S) (cov : CoversRows n X S D) :
    ∃ W : Columns, W.length<k ∧ ShortList n d W ∧ ∀ Y, Y ∈ S → ¬EqualCounts n X Y →
      merit (fact (d+2)) Y W < merit (fact (d+2)) X W := by
  induction k using nat_strong generalizing S D with
  | h k ih =>
    have done (A : List Cut) : (∀ Y, Y ∈ A → EqualCounts n X Y) ∨ ¬∀ Y, Y ∈ A → EqualCounts n X Y := by
      induction A with
      | nil => exact .inl (fun _ u => by cases u)
      | cons Z A tail =>
        cases counts_choice o X Z with
        | inr q => exact .inr (fun u => q (u _ (.head _)))
        | inl v =>
          cases tail with
          | inr f => exact .inr (fun u => f (fun _ m => u _ (.tail _ m)))
          | inl r =>
            left
            intro Y m
            cases m with
            | head => exact v
            | tail _ t => exact r _ t
    cases done S with
    | inl yes =>
      obtain ⟨a,u,_⟩ := cov 0
      have p : 0<D.length := by cases D with
        | nil => cases u
        | cons => exact Nat.succ_pos _
      refine ⟨[],Nat.lt_of_lt_of_le p l,(fun _ m => by cases m),?_⟩
      intro Y m ne
      exact False.elim (ne (yes Y m))
    | inr bad =>
      obtain ⟨L,i,j,s,r,Z,z,w⟩ := relative_test o h bad
      obtain ⟨old,g⟩ := split_link (omega_pos o) h r z w
      obtain ⟨T,t⟩ := select_rows S (fun U => tag n U L=tag n X L)
        (fun _ => Decidable.em _)
      have sub := fun U (u : U ∈ T) => ((t U).mp u).1
      have new : Linked n X T i j := fun U u => (g U (sub U u)).1.mp ((t U).mp u).2
      obtain ⟨E,lt,c⟩ := merge_cover cov sub old new
      obtain ⟨W,u,p,q⟩ := ih E.length (Nat.lt_of_lt_of_le lt l) (Nat.le_refl _)
        (fun A a => h _ (sub A a)) c
      have diff : count Z L≠count X L := by
        intro e
        apply w
        rw [tag_eq_count,tag_eq_count,e]
      obtain ⟨b,v⟩ := digit_strict (count_bound X s.2.2) (count_bound Z s.2.2) diff
      refine ⟨(L,b)::W,Nat.lt_of_le_of_lt u (Nat.lt_of_lt_of_le lt l),?_,?_⟩
      · intro e he
        cases he with
        | head => exact s
        | tail _ y => exact p _ y
      intro U y bad
      cases (g U y).2 with
      | inl e =>
        rw [merit,merit,digit,digit,tag_to_count e]
        exact Nat.add_lt_add_left (q _ ((t _).mpr ⟨y,e⟩) bad) _
      | inr e =>
        apply merit_head p
        unfold digit at v ⊢
        rw [tag_to_count e]
        exact v

theorem slots_length (k : Nat) : (slots k).length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem merit_same {W : Columns} {F : Nat} (s : ShortList n d W) (h : EqualCounts n X Y) :
    merit F Y W=merit F X W := by
  induction W with
  | nil => rfl
  | cons e W ih =>
    obtain ⟨L,b⟩ := e
    obtain ⟨p,u,_⟩ := s (L,b) (.head _)
    rw [merit,merit,ih (fun _ m => s _ (.tail _ m)),digit,digit,h L p u]

-- An affine integer score with fewer than n digits on the entire three-fiber.
-- Each digit is an ordinary count or its complement, with base (d+2)! + 1.
theorem sparse_exposure (o : Omega n d) (X : Cut) :
    ∃ W : Columns, W.length<n ∧ ShortList n d W ∧
      (∀ Y, merit (fact (d+2)) Y W < (fact (d+2)+1)^W.length) ∧
      ∀ Y, Trunc n 1 X Y → ¬EqualCounts n X Y →
        merit (fact (d+2)) Y W < merit (fact (d+2)) X W := by
  obtain ⟨S,t⟩ := select_rows (grid (n+1)) (Trunc n 1 X) (trunc_choice n 1 X)
  have hn := omega_pos o
  have h : SharedThree n X S := fun _ m => ((t _).mp m).2
  have cov : CoversRows n X S (slots (n-1)) := by
    intro i
    have v : i%n≤n-1 := Nat.le_sub_one_of_lt (Nat.mod_lt i hn)
    refine ⟨i%n,slot_in v,?_⟩
    intro Y _
    rw [row_mod Y (small (Nat.mod_lt i hn)),row_mod X (small (Nat.mod_lt i hn))]
  have b : (slots (n-1)).length≤n := by rw [slots_length,nsub_add_cancel hn]; exact Nat.le_refl _
  obtain ⟨W,l,p,q⟩ := compress_tests o n b h cov
  refine ⟨W,l,p,merit_bound p,?_⟩
  intro Y m bad
  obtain ⟨Z,z,u⟩ := grid_counts hn Y
  have r : Trunc n 1 X Z := fun L a e w => (u L a e).trans (m L a e w)
  rw [← merit_same p u]
  exact q Z ((t _).mpr ⟨z,r⟩) (fun v => bad (sameTrans v (sameSymm u)))

end RibbonSchur
