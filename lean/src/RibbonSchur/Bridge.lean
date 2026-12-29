import RibbonSchur.Integral
import RibbonSchur.Subsets
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 5000000
namespace RibbonSchur
open Algebra

variable {n k : Nat} {X Y : Cut}
theorem start_sum (k : Nat) (f : Nat → Nat) :
    rangeSum (k+1) f = f 0 + rangeSum k (fun i => f (i+1)) := by
  induction k with
  | zero => exact (Nat.zero_add _).trans (Nat.add_zero _).symm
  | succ k ih => rw [rangeSum,ih,rangeSum,Nat.add_assoc]

theorem rank_bit (X : Cut) (k i : Nat) :
    rank X (k+1) i=bit (X i)+rank X k (i+1) := by
  rw [rank]
  cases X i with
  | true => rw [ite_eq_left rfl,Nat.add_comm]; rfl
  | false => rw [ite_eq_right (by decide : false≠true),bit,Nat.zero_add]

theorem rank_limit (X : Cut) (k i : Nat) : rank X k i ≤ k := by
  induction k generalizing i with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [rank]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.le_trans (ih _) (Nat.le_succ _)

theorem last_index {j k : Nat} (h : j<k) : 1+(k-1-j)=k-j := by
  obtain ⟨d,e⟩ := Nat.le.dest h
  rw [← e,Nat.add_right_comm j 1 d,nadd_sub_cancel,nadd_sub_cancel_left,
      Nat.add_assoc,nadd_sub_cancel_left,Nat.add_comm]

theorem rank_sums (X : Cut) (k i : Nat) :
    rangeSum k (fun j => bit (X (i+j)))=rank X k i ∧
    rangeSum k (fun j => bit (X (i+(k-1-j))))=rank X k i := by
  induction k generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [rank_bit]
    constructor
    · rw [start_sum,← (ih (i+1)).1]
      exact congrArg (_+·) (range_congr k _ _ (fun j _ => by rw [Nat.add_right_comm i 1 j,Nat.add_assoc]))
    · rw [rangeSum,Nat.succ_sub_one,Nat.sub_self,Nat.add_zero,Nat.add_comm,← (ih (i+1)).2]
      apply congrArg (_+·)
      apply range_congr
      intro j h
      have u : k-j = 1+(k-1-j) := (last_index h).symm
      rw [u,Nat.add_assoc]

theorem range_plus (k : Nat) (f g : Nat → Nat) :
    rangeSum k (fun j => f j+g j)=rangeSum k f+rangeSum k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rangeSum,ih,rangeSum,rangeSum,quad]

theorem rank_twice (X : Cut) (k : Nat) :
    2 * rank X k 1=rangeSum k (fun j => tag (1+k) X [j+1,k-j]) := by
  rw [Nat.two_mul,← (rank_sums X k 1).1]
  refine Eq.trans (congrArg (rangeSum k (fun j => bit (X (1+j)))+·)
    ((rank_sums X k 1).1.trans (rank_sums X k 1).2.symm)) ?_
  rw [← range_plus]
  apply range_congr
  intro j h
  have u : 1+(k-1-j)=k-j := last_index h
  change _=bit (X (0+(j+1)))*1+bit (X (0+(k-j)))*1
  rw [u,Nat.zero_add,Nat.zero_add,Nat.mul_one,Nat.mul_one,Nat.add_comm 1 j]

theorem rank_trunc {d : Nat} (e : Trunc (1+k) d X Y) : rank Y k 1=rank X k 1 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0<2 from Nat.succ_pos _)
  rw [rank_twice,rank_twice]
  apply range_congr
  intro j h
  have p : AllPos [j+1,k-j] := ⟨Nat.succ_pos _,sub_pos0 h,True.intro⟩
  have s : sumL [j+1,k-j]=1+k := by
    change j+1+(k-j)=1+k
    rw [Nat.add_comm j 1,Nat.add_assoc,nadd_sub_of_le (Nat.le_of_lt h)]
  rw [tag_eq_count,tag_eq_count,e _ p s (Nat.le_add_left _ _)]

theorem rank_eq (e : EqualCounts (1+k) X Y) : rank Y k 1=rank X k 1 :=
  rank_trunc (d:=0) (truncate_counts e)

theorem ribbon_halves (k : Nat) (Y : Cut) (L : Parts) :
    ribbon k Y L true+ribbon k Y L false=count Y L := by
  unfold ribbon phase
  cases parity (L.length-1) <;> cases parity (rank Y k 1) <;>
    first | exact Nat.zero_add _ | exact Nat.add_zero _

theorem signed_iff (k : Nat) (X Y : Cut) :
    EqualCounts (1+k) X Y ↔
    ∀ L, AllPos L → sumL L=1+k → ∀ p, ribbon k Y L p=ribbon k X L p := by
  constructor
  · intro e L p s b
    unfold ribbon
    rw [rank_eq e,e _ p s]
  · intro h L p s
    rw [← ribbon_halves k Y,← ribbon_halves k X,h _ p s,h _ p s]

theorem sameRefl (n : Nat) (X : Cut) : EqualCounts n X X := fun _ _ _ => rfl
theorem sameSymm (h : EqualCounts n X Y) : EqualCounts n Y X :=
  fun L p s => (h L p s).symm
theorem sameTrans {Z : Cut} (h : EqualCounts n X Y) (v : EqualCounts n Y Z) :
    EqualCounts n X Z := fun L p s => (v L p s).trans (h L p s)
theorem sameOr (k : Nat) (X Y : Cut) : EqualCounts (1+k) X Y ∨ ¬EqualCounts (1+k) X Y := by
  obtain ⟨_,o⟩ := omega_exists (show 0<1+k from Nat.add_pos_left Nat.one_pos _)
  exact counts_choice o X Y

end RibbonSchur
