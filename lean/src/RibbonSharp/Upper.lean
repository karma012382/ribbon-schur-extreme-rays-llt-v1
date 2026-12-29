import RibbonSharp.Descent
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSharp
open RibbonSchur RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n k D i : Nat} {X Y : Cut} {Ys : List Cut}

-- D parts cover the default three and every admissible divisor chain of n.
-- The least such D is B(n) for n>=5.
def Covers (n D : Nat) := 3≤D ∧ ∀ i, Adm n i → i+4≤D

theorem fit_covered (h : Covers n D) (f : Fit n k) : k≤D :=
  f.elim (fun u => Nat.le_trans u h.1) (fun ⟨i,a,u⟩ => Nat.le_trans u (h.2 i a))

-- Averages of ordinary counts through D parts force the whole class.
theorem sharp_average (h : Covers n D) (X : Cut) (Ys : List Cut)
    (m : ∀ L, AllPos L → sumL L=n → L.length≤D → Mean X Ys (fun Y => count Y L)) :
    ∀ Y, Y ∈ Ys → EqualCounts n X Y := by
  have t : Tests n X Ys := fun L p e f => (count_mean_iff n X Ys L).mpr (m L p e (fit_covered h f))
  intro Y hy L p e
  have q := relative_rigidity n X Ys t Y hy L p e
  rw [tag_eq_count,tag_eq_count] at q
  exact Nat.eq_of_mul_eq_mul_left (mult_pos _) q

theorem sharp_injective (h : Covers n D) (X Y : Cut)
    (m : ∀ L, AllPos L → sumL L=n → L.length≤D → count Y L=count X L) : EqualCounts n X Y := by
  apply sharp_average h X [Y] _ Y (.head _)
  intro L p e l
  change 1*count X L=count Y L+0
  rw [Nat.one_mul,Nat.add_zero,m L p e l]

-- D parts separate all classes of cut sets of [1,n-1].
def Separates (n D : Nat) := ∀ X Y : Cut,
  (∀ L, AllPos L → sumL L=n → L.length≤D → count Y L=count X L) → EqualCounts n X Y

-- For every X some integer linear form in counts of at most D parts has its
-- strict maximum exactly at the class of X, over all cut sets.
def Exposes (n D : Nat) := ∀ X : Cut, ∃ V : ZWeights,
  (∀ L, L ∈ V.map Prod.fst → AllPos L ∧ sumL L=n ∧ L.length≤D) ∧
  ∀ Y : Cut, (EqualCounts n X Y → zplus Y V+zminus X V=zplus X V+zminus Y V) ∧
    (¬EqualCounts n X Y → zplus Y V+zminus X V<zplus X V+zminus Y V)

theorem covers_offset (h : Covers n D) : ∃ k, D=k+2 := by
  obtain ⟨k,e⟩ := Nat.le.dest h.1
  exact ⟨k+1,by rw [← e,Nat.add_comm 3 k]⟩

theorem sharp_certificate (hn : 0<n) (h : Covers n (k+2)) (X : Cut) :
    ∃ V, Certificate n k X V := by
  obtain ⟨V,s,t⟩ := integer_trunc hn X (fun U a Y m _ p e _ => sharp_average h X U a Y m _ p e)
  exact ⟨V,s,fun Y => ⟨fun e => (t Y).1 (truncate_counts e),
    fun u => (t Y).2 (fun v => u (sharp_injective h X Y v))⟩⟩

theorem separates_of_covers (h : Covers n D) : Separates n D := fun X Y m => sharp_injective h X Y m

theorem exposes_of_covers (hn : 0<n) (h : Covers n D) : Exposes n D := by
  obtain ⟨k,rfl⟩ := covers_offset h
  intro X
  exact sharp_certificate hn h X

open RibbonSchur.OrderedField
-- Conjecture 6.1(3) over any ordered field with the cutoff B(n) instead of Omega(n)+2.
theorem sharp_convex {R : Type} [OrderedField R] {w : Sample R} (hn : 0<n) (h : Covers n (k+2))
    (p : Positive w) (mass : mix (fun _ => 1) w=1) (a : AverageOn n k X w) :
    ∀ e, e∈w → EqualCounts n X e.1 := by
  obtain ⟨_,o⟩ := omega_exists hn
  obtain ⟨V,s⟩ := sharp_certificate hn h X
  let f := fun Y => (value X V:R)-value Y V
  have nn : ∀ Y, 0≤f Y := fun Y => (counts_choice o X Y).elim
    (fun h => leEq (value_tie s h).symm) (fun h => weak (value_gap s h))
  have z : mix f w=0 := by
    unfold f
    rw [mix_sub,mix_const,mass,rmul_one,mix_value a s.1,rsub_self]
  intro e m
  cases counts_choice o X e.1 with
  | inl h => exact h
  | inr h => exact False.elim (nePos (mix_strict p nn e m (value_gap s h)) z)
end RibbonSharp
