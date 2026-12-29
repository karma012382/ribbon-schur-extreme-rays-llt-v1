import RibbonSchur.Avg
import RibbonSchur.AlgebraBase
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur

open RibbonSchur.Algebra
variable {n m p t j k a b : Nat} {X : Cut} {Ys : List Cut}

def Prime (p : Nat) := 1<p ∧ ∀ d : Nat, d ∣ p → d=1 ∨ d=p

-- Number of prime factors, with multiplicity. The relation is total and
-- single valued for positive n (see omega_exists and omega_unique).
inductive Omega : Nat → Nat → Prop
  | base : Omega 1 0
  | step {p m i : Nat} : Prime p → Omega m i → Omega (p*m) (i+1)

def Within (n len : Nat) := ∀ j, Omega n j → len≤j+2

def Short (n : Nat) (X : Cut) (Ys : List Cut) :=
  ∀ L, AllPos L → sumL L=n → Within n L.length → Mean X Ys (fun Y => tag n Y L)

theorem shorten (h : Average n X Ys) : Short n X Ys := fun L p e _ => h L p e

theorem omega_pos (p : Omega n j) : 0<n := by
  induction p with
  | base => exact Nat.succ_pos _
  | step h _ ih => exact Nat.mul_pos (Nat.lt_trans (Nat.succ_pos 0) h.1) ih

theorem omega_nonzero (o : Omega n j) (h : 1<n) : 0<j := by
  cases o with
  | base => exact False.elim (Nat.lt_irrefl _ h)
  | step => exact Nat.succ_pos _

theorem omega_divisor (o : Omega n j) (d : a ∣ n) :
    ∃ i, Omega a i ∧ i≤j ∧ (a<n → i<j) := by
  induction o generalizing a with
  | base =>
    have v := ndvd_antisymm d (show 1 ∣ a from ⟨a,(Nat.one_mul a).symm⟩)
    subst a
    exact ⟨0,.base,Nat.le_refl _,fun h => False.elim (Nat.lt_irrefl _ h)⟩
  | @step p m i hp o ih =>
    have gp := gcd_dvd a p
    cases hp.2 _ gp.2 with
    | inl e =>
      obtain ⟨b,f,h,_⟩ := ih (coprime_dvd e d)
      exact ⟨b,f,Nat.le_trans h (Nat.le_succ _),fun _ => Nat.lt_succ_of_le h⟩
    | inr e =>
      have v : p ∣ a := e ▸ gp.1
      obtain ⟨z,rfl⟩ := v
      obtain ⟨q,w⟩ := d
      rw [mulAssoc] at w
      have pp := Nat.lt_trans (Nat.succ_pos 0) hp.1
      obtain ⟨b,f,h,g⟩ := ih (show z ∣ m from ⟨q,nmul_left_cancel pp w⟩)
      exact ⟨b+1,.step hp f,Nat.succ_le_succ h,fun lt =>
        Nat.succ_lt_succ (g (Nat.lt_of_not_ge (fun u => Nat.not_lt_of_ge (Nat.mul_le_mul_left p u) lt)))⟩

theorem omega_small (ho : Omega n j) (d : a ∣ n) (lt : a<n) :
    ∃ i, Omega a i ∧ i<j := by
  obtain ⟨i,h,_,v⟩ := omega_divisor ho d
  exact ⟨i,h,v lt⟩

theorem within_lift (h : Within a k) (e : a ∣ n) : Within n k := by
  intro j o
  obtain ⟨i,q,v,_⟩ := omega_divisor o e
  exact Nat.le_trans (h _ q) (Nat.add_le_add_right v _)

theorem within_two (n : Nat) : Within n 2 := fun _ _ => Nat.le_add_left _ _
theorem within_three (h : 1<n) : Within n 3 :=
  fun _ o => Nat.add_le_add_right (omega_nonzero o h) 2
end RibbonSchur
