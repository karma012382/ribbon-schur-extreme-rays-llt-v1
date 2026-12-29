import RibbonSchur.Fiber
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSharp
open RibbonSchur RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k s L i j len : Nat} {X Y : Cut} {Ys : List Cut}

def prod : List Nat → Nat
  | [] => 1
  | r::R => r*prod R

-- Quotients of a strict divisor chain: each is at least two and no two
-- consecutive ones are both two. The first argument is the previous quotient.
def Good : Nat → List Nat → Prop
  | _, [] => True
  | p, r::R => 2≤r ∧ ¬(p=2 ∧ r=2) ∧ Good r R

-- n = e * r1 * ... * ri * s with 4<=e and 3<=s.
-- An innermost period 4 behaves like a previous quotient two.
def Adm (n i : Nat) := ∃ e s R, 4≤e ∧ 3≤s ∧ List.length R=i ∧
  Good (if e=4 then 2 else e) R ∧ n=e*prod R*s

-- Three parts are always read; a chain with i quotients is read by i+4 parts.
def Fit (n len : Nat) := len≤3 ∨ ∃ i, Adm n i ∧ len≤i+4

theorem adm_lift (h : Adm a i) (hm : 0<m) : Adm (m*a) i := by
  obtain ⟨e,s,R,p,q,l,g,r⟩ := h
  refine ⟨e,m*s,R,p,Nat.le_trans q ?_,l,g,?_⟩
  · have v := Nat.mul_le_mul_right s hm
    rw [Nat.one_mul] at v
    exact v
  · rw [r]; exact RibbonSchur.mul_left _ _ _

theorem fit_lift (h : Fit a len) (hm : 0<m) : Fit (m*a) len :=
  h.elim .inl (fun ⟨i,u,v⟩ => .inr ⟨i,adm_lift u hm,v⟩)

-- One line of the descent: L is the previous period, t the present one and
-- len the number of parts collected so far.
inductive Steps (n : Nat) : Nat → Nat → Nat → Prop
  | start {t : Nat} : 0<t → t ∣ n → 3*t≤n → Steps n n t 1
  | more {L t s len : Nat} : Steps n L t len → 0<s → s ∣ t → s<t →
      ¬(L=2*t ∧ t=2*s) → Steps n t s (len+1)

theorem steps_chain (h : Steps n L t len) :
    0<t ∧ ∃ s R, 3≤s ∧ List.length R+1=len ∧ n=t*prod R*s ∧
      ∀ p, ¬(p=2 ∧ L=2*t) → Good p R := by
  induction h with
  | @start t ht tn le =>
    refine ⟨ht,?_⟩
    obtain ⟨s,e⟩ := tn
    refine ⟨s,[],?_,rfl,?_,fun _ _ => True.intro⟩
    · apply nle_of_mul_le ht
      rw [Nat.mul_comm t 3,← e]
      exact le
    · rw [prod,Nat.mul_one]; exact e
  | @more L t s len _ hs st lt no ih =>
    refine ⟨hs,?_⟩
    obtain ⟨_,u,R,hu,l,e,g⟩ := ih
    obtain ⟨q,hq⟩ := st
    have two : 2≤q := by
      apply Nat.lt_of_not_ge
      intro v
      have w := Nat.mul_le_mul_left s v
      rw [Nat.mul_one,← hq] at w
      exact Nat.not_lt_of_ge w lt
    refine ⟨u,q::R,hu,congrArg Nat.succ l,?_,?_⟩
    · rw [prod,← mulAssoc,← hq]; exact e
    · intro p no'
      refine ⟨two,?_,?_⟩
      · rintro ⟨x,y⟩
        exact no' ⟨x,by rw [hq,y,Nat.mul_comm]⟩
      · apply g
        rintro ⟨x,y⟩
        exact no ⟨y,by rw [hq,x,Nat.mul_comm]⟩

theorem steps_fit (h : Steps n L t len) (four : 4≤t) (eight : ¬(t=4 ∧ L=8)) :
    Fit n (len+3) := by
  obtain ⟨_,s,R,hs,l,e,g⟩ := steps_chain h
  refine .inr ⟨R.length,⟨t,s,R,four,hs,rfl,g _ ?_,e⟩,Nat.le_of_eq ?_⟩
  · rintro ⟨p,q⟩
    cases Nat.decEq t 4 with
    | isTrue u => rw [u] at q; exact eight ⟨u,q⟩
    | isFalse u =>
      rw [ite_eq_right u] at p
      rw [p] at four
      exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ four))
  · rw [← l]

-- A directed position on a proper period grid needs three residues.
theorem three_steps (hn : 0<n) (tn : t ∣ n) (lt : t<n) (td : t ∣ d)
    (u : G n X d ≠ empty) : 3*t≤n := by
  obtain ⟨q,e⟩ := tn
  have tp : 0<t := npos_of_mul_pos_left (e ▸ hn)
  rw [Nat.mul_comm 3 t,e]
  apply Nat.mul_le_mul_left
  apply Nat.lt_of_not_ge
  intro small
  cases q with
  | zero => rw [Nat.mul_zero] at e; exact Nat.ne_of_gt hn e
  | succ q =>
    cases q with
    | zero => rw [Nat.mul_one] at e; exact Nat.ne_of_lt lt e.symm
    | succ q =>
      cases q with
      | succ q => exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ small))
      | zero =>
        have dv : n ∣ d+d := by
          obtain ⟨c,f⟩ := td
          exact ⟨c,by rw [f,e,← Nat.mul_add,mulAssoc]; apply congrArg (t*·); rw [Nat.succ_mul,Nat.one_mul]⟩
        exact u (sg_fixed _ (row_inv hn X dv))
end RibbonSharp
