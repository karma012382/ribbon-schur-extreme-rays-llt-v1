import RibbonSchur.Binomial
import RibbonSchur.Enum
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}
variable {L s u w z : Nat}

open RibbonSchur.Binomial (choose)
variable {r j i : Nat}

def parity : Nat → Bool
  | 0 => true
  | r+1 => !(parity r)

def rank (X : Cut) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, i => if X i then rank X k (i+1)+1 else rank X k (i+1)

-- Bin r F is the binomial sum over the sizes of subsets of r positions.
def binSum : Nat → (Nat → Nat) → Nat
  | 0, F => F 0
  | r+1, F => binSum r F + binSum r (fun x => F (x+1))

theorem bin_congr (r : Nat) (F J : Nat → Nat) (h : ∀ i, F i=J i) :
    binSum r F=binSum r J := by
  induction r generalizing F J with
  | zero => exact h 0
  | succ r ih =>
    rw [binSum,binSum,ih F J h,ih (fun x => F (x+1)) (fun x => J (x+1)) (fun x => h _)]

theorem bin_add (r : Nat) (F J : Nat → Nat) :
    binSum r (fun i => F i+J i)=binSum r F+binSum r J := by
  induction r generalizing F J with
  | zero => rfl
  | succ r ih =>
    rw [binSum,binSum,binSum,ih F J,ih (fun x => F (x+1)) (fun x => J (x+1)),quad]

theorem subset_bin (X : Cut) (k s i : Nat) (f : Nat → Nat) :
    subsets X k s i (fun R => f (R.length-1))=binSum (rank X k (s+i)) f := by
  induction k generalizing s i f with
  | zero => rfl
  | succ k ih =>
    have p : subsets X k (s+i) 1 (fun R => f ((i::R).length-1)) =
        binSum (rank X k (s+i+1)) (fun x => f (x+1)) := by
      refine Eq.trans ?_ (ih _ _ (fun x => f (x+1)))
      apply subsets_congr _ _ _ _ _ _ (Nat.succ_pos _)
      intro R _ e _
      cases R with
      | nil => rw [Nat.add_comm] at e;exact False.elim (Nat.ne_of_gt (Nat.succ_pos _) e.symm)
      | cons _ _ => rfl
    rw [subsets,ih s _ f,p,rank,← Nat.add_assoc]
    cases e : X (s+i) with
    | true => rw [ite_eq_left rfl,show bit true=1 from rfl,Nat.one_mul];rfl
    | false =>
      rw [ite_eq_right (by decide : false≠true),show bit false=0 from rfl,Nat.zero_mul,Nat.add_zero]

def hookPart (j : Nat) (p : Bool) (i : Nat) :=
  if parity i=p then choose i j else 0
def hook (r j : Nat) (p : Bool) := binSum r (hookPart j p)

theorem par_eq (i : Nat) (p : Bool) : parity (i+1)=p ↔ parity i=(!p) := by
  rw [parity];cases parity i <;> cases p <;> decide

theorem hook_zero (r : Nat) (p : Bool) :
    hook (r+1) 0 p=hook r 0 p+hook r 0 (!p) := by
  unfold hook
  rw [binSum]
  apply congrArg (binSum r (hookPart 0 p)+·)
  apply bin_congr
  intro i
  unfold hookPart
  cases Bool.decEq (parity i) (!p) with
  | isTrue e => rw [ite_eq_left ((par_eq i p).mpr e),ite_eq_left e]; cases i <;> rfl
  | isFalse e => rw [ite_eq_right (fun h => e ((par_eq i p).mp h)),ite_eq_right e]

theorem hook_next (r j : Nat) (p : Bool) :
    hook (r+1) (j+1) p=hook r (j+1) p+(hook r j (!p)+hook r (j+1) (!p)) := by
  unfold hook
  rw [binSum,← bin_add r (hookPart j (!p)) (hookPart (j+1) (!p))]
  apply congrArg (binSum r (hookPart (j+1) p)+·)
  apply bin_congr
  intro i
  unfold hookPart
  cases Bool.decEq (parity i) (!p) with
  | isTrue e =>
    rw [ite_eq_left ((par_eq i p).mpr e),ite_eq_left e,ite_eq_left e]
    rfl
  | isFalse e =>
    rw [ite_eq_right (fun h => e ((par_eq i p).mp h)),ite_eq_right e,ite_eq_right e]

def unitAt (r j : Nat) := if r=j then 1 else 0

theorem hook_identity (r j : Nat) :
    hook r j (parity r) = hook r j (!parity r) + unitAt r j := by
  induction r generalizing j with
  | zero => cases j <;> rfl
  | succ r ih =>
    cases j with
    | zero =>
      rw [parity,dn,hook_zero,hook_zero,unitAt,ite_eq_right (Nat.ne_of_gt (Nat.succ_pos _)),
        Nat.add_zero,dn,Nat.add_comm]
    | succ j =>
      have u : unitAt (r+1) (j+1)=unitAt r j := by
        unfold unitAt
        cases Nat.decEq r j with
        | isTrue e => rw [e,ite_eq_left rfl,ite_eq_left rfl]
        | isFalse e => rw [ite_eq_right (fun h => e (Nat.succ.inj h)),ite_eq_right e]
      rw [parity,dn,hook_next,hook_next,dn,ih j,u]
      have alg (a b c d : Nat) : a+(b+d+c)=c+(b+a)+d := by
        rw [Nat.add_right_comm b d c,← Nat.add_assoc a (b+c) d,Nat.add_left_comm a b c,
          Nat.add_comm a c,Nat.add_left_comm b c a]
      exact alg _ _ _ _

def raiseTo : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, i => if i=n+1 then 1 else (n+1)*raiseTo n i

theorem fact_fill (n i : Nat) (h : i≤n) : fact i*raiseTo n i=fact n := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h];rfl
  | succ n ih =>
    rw [raiseTo]
    cases Nat.lt_or_eq_of_le h with
    | inl v =>
      rw [ite_eq_right (Nat.ne_of_lt v),mul_left,ih (Nat.le_of_lt_succ v)]
      rfl
    | inr e => rw [ite_eq_left e,e,Nat.mul_one]

def hTerm (k j : Nat) (p : Bool) (i : Nat) := raiseTo (k+1) i*hookPart j p (i-1)

theorem hook_sum (X : Cut) (k j : Nat) (p : Bool) :
    words k (fun A => hTerm k j p A.length * tag (1+k) X A) =
      fact (k+1)*hook (rank X k 1) j p := by
  rw [sum_tags k X (hTerm k j p)]
  have e := subset_bin X k 0 1 (hookPart j p)
  unfold hook
  rw [← e,← subsets_scale]
  apply subsets_congr _ _ _ _ _ _ (Nat.succ_pos _)
  intro R _ _ h
  unfold hTerm
  rw [← mulAssoc,fact_fill _ _ h]
end RibbonSchur
