import RibbonSchur.Ribbon
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}
variable {L s u w z : Nat}

theorem prime_divisor (hn : 1<n) : ∃ p, Prime p ∧ p ∣ n := by
  have np := Nat.lt_trans (Nat.succ_pos 0) hn
  let D := fun a => 1<a ∧ n%a=0
  have init : D n := ⟨hn,(rem0 np).mpr (ndvd_refl _)⟩
  obtain ⟨p,_,⟨hp,div⟩,low⟩ := nat_least D init
  have pp := Nat.lt_trans (Nat.succ_pos 0) hp
  have dp := (rem0 pp).mp div
  refine ⟨p,⟨hp,?_⟩,dp⟩
  intro d dv
  have pd : 0<d := by obtain ⟨i,e⟩ := dv;exact npos_of_mul_pos_left (e ▸ pp)
  cases Nat.lt_or_eq_of_le (ndvd_le dv pp) with
  | inr e => exact .inr e
  | inl e =>
    cases Nat.lt_or_eq_of_le (show 1≤d from pd) with
    | inr u => exact .inl u.symm
    | inl u => exact False.elim (low _ e ⟨u,(rem0 pd).mpr (ndvd_trans dv dp)⟩)

theorem omega_exists (hn : 0<n) : ∃ j, Omega n j := by
  induction n using nat_strong with
  | h n ih =>
    cases Nat.lt_or_eq_of_le (show 1≤n from hn) with
    | inr e => rw [← e]; exact ⟨0,.base⟩
    | inl h =>
      obtain ⟨p,hp,⟨m,rfl⟩⟩ := prime_divisor h
      obtain ⟨j,v⟩ := ih m (smaller hn rfl hp.1) (npos_of_mul_pos_right hn)
      exact ⟨j+1,.step hp v⟩

theorem omega_le (e : Omega n a) (f : Omega n b) : a≤b := by
  induction e generalizing b with
  | base => exact Nat.zero_le _
  | @step p m i hp hm ih =>
    obtain ⟨j,v,lt⟩ := omega_small f (ndvd_mul_left m p) (smaller (omega_pos f) rfl hp.1)
    exact Nat.lt_of_le_of_lt (ih v) lt

theorem omega_unique (e : Omega n a) (f : Omega n b) : a=b :=
  Nat.le_antisymm (omega_le e f) (omega_le f e)

theorem btvw61_depth (o : Omega n k) (X : Cut) (Ys : List Cut)
    (h : ∀ L, AllPos L → sumL L=n → L.length≤k+2 →
      Ys.length * count X L = sumMap (fun Y => count Y L) Ys) :
    ∀ Y, Y ∈ Ys → ∀ L, AllPos L → sumL L=n → count Y L=count X L := by
  have v : Short n X Ys := fun L p e b => (count_mean_iff _ _ _ _).mpr (h L p e (b k o))
  intro Y hy L p e
  have q := all_degrees n X Ys v Y hy L p e
  rw [tag_eq_count,tag_eq_count] at q
  exact Nat.eq_of_mul_eq_mul_left (mult_pos _) q

theorem depth_injective (o : Omega n k) (X Y : Cut)
    (h : ∀ L, AllPos L → sumL L=n → L.length≤k+2 → count Y L=count X L) :
    ∀ L, AllPos L → sumL L=n → count Y L=count X L := by
  refine btvw61_depth o X [Y] ?_ Y (.head _)
  intro L p e v
  change 1*count X L=count Y L+0
  rw [Nat.one_mul,h L p e v,Nat.add_zero]

theorem prime_depth (p : Prime n) (X : Cut) (Ys : List Cut)
    (h : ∀ L, AllPos L → sumL L=n → L.length≤3 →
      Ys.length * count X L = sumMap (fun Y => count Y L) Ys) :
    ∀ Y, Y ∈ Ys → ∀ L, AllPos L → sumL L=n → count Y L=count X L := by
  have o : Omega n 1 := by
    have v := Omega.step p Omega.base
    rw [Nat.mul_one] at v
    exact v
  exact btvw61_depth o X Ys h
end RibbonSchur
