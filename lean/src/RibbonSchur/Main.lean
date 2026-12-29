import RibbonSchur.Factor
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}
variable {L s u w z : Nat}

theorem tag_fix (_hn : 0<n) (fixed : ∀ i, H n Y i=H n X i) :
    EquivAt n X Y := by
  intro R p e
  apply orbit_congr
  intro W hp
  have eq := (sum_perm hp).symm.trans e
  have pw := pos_perm hp p
  have visit (A : Parts) (s : Nat) (pa : AllPos A) (r : s+sumL A=n) :
      valid Y s A=valid X s A := by
    induction A generalizing s with
    | nil => rfl
    | cons a t ih =>
      cases t with
      | nil => rfl
      | cons b t =>
        change s+(a+sumL (b::t))=n at r
        rw [← Nat.add_assoc] at r
        have hl := Nat.add_lt_add_left (sum_pos_head pa.2) (s+a)
        rw [Nat.add_zero,r] at hl
        have po := Nat.lt_of_lt_of_le pa.1 (Nat.le_add_left a s)
        rw [valid,valid,ih _ pa.2 r,← Fst_in Y po hl,← Fst_in X po hl]
        exact congrArg (· * valid X (s+a) (b::t)) (congrArg l (fixed _))
  exact visit W 0 pw ((Nat.zero_add _).trans eq)

def norm (n k : Nat) (X : Cut) : Cut :=
  if select (H n X k) then X else rev n X

theorem norm_equiv (n k : Nat) (X : Cut) : EquivAt n X (norm n k X) := by
  intro R _ e
  unfold norm
  split
  · rfl
  · exact tag_rev n X R e

theorem rev_row (hn : 0<n) (X : Cut) (i : Nat) : H n (rev n X) i=flip (H n X i) := by
  unfold H
  cases Nat.eq_zero_or_pos (i%n) with
  | inl e =>
    rw [row0 hn _ ((rem0 hn).mp e),row0 hn _ ((rem0 hn).mp e)]
    rfl
  | inr hp =>
    unfold row
    rw [ite_eq_right (Nat.ne_of_gt hp),ite_eq_right (Nat.ne_of_gt hp)]
    unfold rev
    rw [diff ((Nat.add_comm _ _).trans (bar_sum hn i))]
    exact bp_flip _ _

theorem norm_row_iff (hn : 0<n) (k : Nat) (Y : Cut) (i j : Nat) :
    (row n i (norm n k Y)=row n j (norm n k Y)) ↔ row n i Y=row n j Y := by
  change (H n (norm n k Y) i=H n (norm n k Y) j) ↔ H n Y i=H n Y j
  unfold norm
  split
  · exact Iff.rfl
  · rw [rev_row hn,rev_row hn]
    exact ⟨fun e => (flip_flip _).symm.trans ((congrArg Pairs.flip e).trans (flip_flip _)),
      congrArg Pairs.flip⟩

theorem norm_average (hn : 0<n) (h : Tests n X Ys) (k : Nat) :
    Tests n (norm n k X) (Ys.map (norm n k)) := by
  intro R p e len test
  have v := fun Y => (norm_equiv n k Y _ p e).symm
  exact mean_map (norm n k) (fun Z => tag n Z R)
    (mean_transfer (h _ p e len (tests_map (norm n k) (fun i => i) v
      (norm_row_iff hn k) rfl test)) v)

theorem norm_at (hn : 0<n) (odd : G n X k ≠ empty) : H n (norm n k X) k=up := by
  unfold norm
  change sg (H n X k) ≠ empty at odd
  split
  · rename_i h
    revert h odd; cases H n X k <;> decide
  · rename_i h
    rw [rev_row hn]
    revert h odd; cases H n X k <;> decide

theorem norm_even (hn : 0<n) (X : Cut) (k i : Nat) (e : G n X i=empty) :
    G n (norm n k X) i=empty := by
  unfold norm
  split
  · exact e
  · change sg (H n (rev n X) i)=empty
    rw [rev_row hn,sg_flip]
    exact congrArg RibbonSchur.Pairs.flip e

theorem norm_first (hn : 0<n) (h : Tests n X Ys) (odd : G n X k ≠ empty)
    (low : ∀ i, i<k → ¬ G n X i≠empty) :
    ∀ a, U n (norm n k X) (Ys.map (norm n k)) a → k<a := by
  intro i u
  cases Nat.lt_trichotomy k i with
  | inl e => exact e
  | inr e =>
    apply False.elim
    cases e with
    | inl e =>
      subst i
      obtain ⟨V,hv,no⟩ := u
      obtain ⟨Y,hy,rfl⟩ := mem_map _ _ hv
      have oy : G n Y k ≠ empty := by
        cases size_cases _ _ (size_rigid hn h hy k) with
        | inl p => exact fun r => odd ((congrArg sg p).symm.trans r)
        | inr p =>
          unfold G
          rw [p,sg_flip]
          exact flip_nonzero odd
      exact no ((norm_at hn oy).trans (norm_at hn odd).symm)
    | inr e => exact low i e (fun z => U_odd hn (norm_average hn h k) u (norm_even hn X k i z))

def Rigid (n : Nat) := ∀ X Ys, Tests n X Ys → ∀ Y, Y ∈ Ys → EquivAt n X Y

theorem smaller (hn : 0<n) (e : n=m*t) (hm : 1<m) : t<n := by
  subst n
  have p := npos_of_mul_pos_right hn
  have lt := Nat.mul_lt_mul_of_pos_right hm p
  rw [Nat.one_mul] at lt
  exact lt

theorem normalized_case (ih : ∀ q, q<n → Rigid q) (hn : 0<n) (h : Tests n X Ys)
    (odd : G n X k≠empty) (first : ∀ a, U n X Ys a → k<a)
    (hy : Y ∈ Ys) : EquivAt n X Y := by
  intro R p e
  cases Nat.decEq (tag n Y R) (tag n X R) with
  | isTrue eq => exact eq
  | isFalse bad =>
    apply False.elim
    refine branch (P:=∃ i, U n X Ys i) ?_ ?_
    · rintro ⟨a,u⟩
      apply t0_not_dvd_k hn h odd first u
      intro t tp tn v com gen km
      apply descent (start_level hn h odd tp tn v com gen km)
      rintro m big mn ⟨q,rfl⟩ common per
      have mp : 0<m := Nat.lt_trans (Nat.succ_pos 0) big
      have hq := ih q (smaller hn rfl big) _ _ (outer_average h mp (npos_of_mul_pos_right hn)) _ (map_mem Ys (outer m) hy)
      exact bad (outer_congr mp X X Y (inner_of mp mn per common (.head _))
        (inner_of mp mn per common (.tail X hy)) hq _ p e)
    · intro no
      exact bad (tag_fix hn (fun i => fixed_of (fun u => no ⟨i,u⟩) hy) _ p e)

theorem relative_rigidity (n : Nat) : Rigid n := by
  induction n using nat_strong with
  | h n ih =>
    intro X Ys h Y hy R p e
    cases R with
    | nil => rfl
    | cons a R =>
      have hn := (show 0<n from e ▸ sum_pos_head p)
      cases Nat.decEq (tag n Y (a::R)) (tag n X (a::R)) with
      | isTrue eq => exact eq
      | isFalse bad =>
        apply False.elim
        refine branch (P:=∃ i, G n X i ≠ empty) ?_ ?_
        · rintro ⟨i,oi⟩
          refine least0 (fun j => G n X j≠empty) i oi ?_
          intro k _ odd low
          have v := norm_at hn odd
          have o : G n (norm n k X) k≠empty := by
            change sg (H n (norm n k X) k)≠empty
            rw [v];decide
          have q := normalized_case ih hn (norm_average hn h k) o (norm_first hn h odd low)
            (map_mem Ys (norm n k) hy) _ p e
          exact bad ((norm_equiv n k Y _ p e).symm.trans (q.trans (norm_equiv n k X _ p e)))
        · intro no
          apply bad
          apply tag_fix hn _ _ p e
          intro i
          cases bpDec (G n X i) empty with
          | isTrue ev => exact fixed_even hn h hy ev
          | isFalse u => exact False.elim (no ⟨i,u⟩)

theorem all_degrees (n : Nat) (X : Cut) (Ys : List Cut) (h : Short n X Ys) :
    ∀ Y, Y ∈ Ys → EquivAt n X Y := relative_rigidity n X Ys (tests_short h)

-- Positive rational weights are integral multiplicities after clearing denominators.
theorem btvw61 (n : Nat) (X : Cut) (Ys : List Cut) (_hne : Ys ≠ [])
    (havg : ∀ L, AllPos L → sumL L=n →
      Ys.length * tag n X L = sumMap (fun Y => tag n Y L) Ys) :
    ∀ Y, Y ∈ Ys → ∀ L, AllPos L → sumL L=n → tag n Y L=tag n X L :=
  all_degrees n X Ys (shorten havg)

theorem btvw61_count (n : Nat) (X : Cut) (Ys : List Cut)
    (havg : ∀ L, AllPos L → sumL L=n →
      Ys.length * count X L = sumMap (fun Y => count Y L) Ys) :
    ∀ Y, Y ∈ Ys → ∀ L, AllPos L → sumL L=n → count Y L=count X L := by
  have h : Short n X Ys := fun L p e _ => (count_mean_iff _ _ _ _).mpr (havg _ p e)
  intro Y hy L p e
  have z := all_degrees n X Ys h Y hy L p e
  rw [tag_eq_count,tag_eq_count] at z
  exact Nat.eq_of_mul_eq_mul_left (mult_pos _) z
end RibbonSchur
