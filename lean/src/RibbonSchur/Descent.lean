import RibbonSchur.Row
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}
variable {L s u w z : Nat}

def Changes (n : Nat) (X : Cut) (Ys : List Cut) (L t a : Nat) :=
  ∃ d, Edge n X Ys L t a d

def Span (S : Nat → Prop) (t s : Nat) :=
  ∀ f : Nat → BitPair, Per f t → (∀ a, S a → Per f a) → Per f s

theorem collect (S : Nat → Prop) (ht : 0<t)
    (finish : ∀ s, 0<s → s ∣ t → (∀ a, S a → s ∣ a) → Span S t s → False) : False := by
  have go (m : Nat) (hm : 0<m) (v : m ∣ t) (r : Span S t m) : False := by
    induction m using nat_strong with
    | h m ih =>
      refine branch (P:=∃ a, S a ∧ ¬ m ∣ a) ?_ ?_
      · rintro ⟨a,u,no⟩
        exact ih _ (gcd_strict hm no) (gcd_pos_right a hm) (ndvd_trans (gcd_dvd a m).2 v)
          (fun f p q => per_gcd (q _ u) (r f p q))
      · intro e
        refine finish _ hm v ?_ r
        intro a u
        cases Nat.decEq (a%m) 0 with
        | isTrue h => exact (rem0 hm).mp h
        | isFalse h => exact False.elim (e ⟨a,u,fun z => h ((rem0 hm).mpr z)⟩)
  exact go _ ht (ndvd_refl _) (fun _ p _ => p)

theorem cyclic_per (f : Nat → BitPair) (ht : 0<t) (p : Per f t)
    (u : ∀ i, f i≠empty → f (i+a)=f i) : Per f a := by
  intro i
  cases bpDec (f i) empty with
  | isFalse h => exact u i h
  | isTrue h =>
    cases bpDec (f (i+a)) empty with
    | isTrue e => exact e.trans h.symm
    | isFalse e =>
      have path (j : Nat) : f (i+a*(j+1))=f (i+a) := by
        induction j with
        | zero => rw [Nat.mul_one]
        | succ j ih =>
          rw [Nat.mul_succ,← Nat.add_assoc,u _ (fun v => e (ih.symm.trans v)),ih]
      have k := path (t-1)
      rw [nsub_add_cancel ht,per_mul p (ndvd_mul_left t a) i] at k
      exact k.symm

theorem edge_period (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d) :
    Per (masked t (G n X)) a := by
  apply cyclic_per _ lv.tp lv.sign
  intro z h
  have oz := fun v => h (mask_out lv.tp _ v)
  rw [mask_in lv.tp _ oz] at h
  rw [Nat.add_comm z a,mask_in lv.tp _ (shift_off lv ed oz h),mask_in lv.tp _ oz]
  exact propagate lv ed oz h

theorem P_step (lv : Level n X Ys k L t) (hs : 0<s) (st : s ∣ t)
    (span : Span (Changes n X Ys L t) t s) : P n X s ∧ ¬ s ∣ k := by
  have v := span _ lv.sign (fun _ ex => by obtain ⟨_,e⟩ := ex;exact edge_period lv e)
  constructor
  · apply mask_per hs _ (ndvd_refl _)
    intro a u
    have m := v a
    rw [mask_in lv.tp _ (fun h => off_add u (ndvd_refl _) (ndvd_trans st h)),
      mask_in lv.tp _ (fun h => u (ndvd_trans st h))] at m
    exact m
  · intro sk
    have e := per_mul v sk 0
    rw [Nat.zero_add,mask_in lv.tp _ lv.km,mask_out lv.tp _ (ndvd_zero _)] at e
    exact lv.ko e

theorem same_edge (lv : Level n X Ys k L t)
    (div : ∀ a, Changes n X Ys L t a → s ∣ a)
    (act : Active n X Ys L t d) (st : s ∣ t) (ha : ¬ s ∣ a) (lb : a+d<L) :
    H n X (a+d) = H n X a := by
  have off := fun v => ha (ndvd_trans st v)
  cases bpDec (H n X a) (H n X (a+d)) with
  | isTrue e => exact e.symm
  | isFalse e => exact False.elim (ha (div _ ⟨d,act,off,lb,T_next_even lv.tp lv.sign off act.2.2.1 e⟩))

theorem same_active (lv : Level n X Ys k L t) (hs : 0<s) (st : s ∣ t)
    (div : ∀ a, Changes n X Ys L t a → s ∣ a) (act : Active n X Ys L t d)
    (ha : ¬ s ∣ a) : H n X (a+d) = H n X a := by
  have off := fun v => ha (ndvd_trans st v)
  have sd := ndvd_trans st act.2.2.1
  have sl := ndvd_trans st lv.tl
  have al := Nat.mod_lt a lv.lp
  have u := off_mod hs ha (rem_finer hs lv.lp sl a).symm
  have eq := Q_eq lv.tp lv.lp lv.tl lv.pair off (small al).symm
  have z := Q_eq lv.tp lv.lp lv.tl lv.pair (off_add off act.2.2.1)
    (rem_congr lv.lp d (small al).symm)
  rw [eq,z]
  cases Nat.lt_or_ge (a%L+d) L with
  | inl h => exact same_edge lv div act st u h
  | inr h =>
    obtain ⟨b,r⟩ := Nat.le.dest h
    have e : b+(L-d)=a%L := by
      apply cancel (a:=d)
      rw [Nat.add_left_comm, nadd_sub_of_le (Nat.le_of_lt act.2.1), Nat.add_comm b L,r,Nat.add_comm]
    have bo : ¬ s ∣ b := fun x => u (e ▸ ndvd_add x (ndvd_trans st (act_compl act lv.tl).2.2.1))
    have v := same_edge lv div (act_compl act lv.tl) st bo (by rw [e];exact al)
    rw [e] at v
    exact (Q_eq lv.tp lv.lp lv.tl lv.pair (off_add (fun h => u (ndvd_trans st h)) act.2.2.1)
      (by rw [← r,rem_add lv.lp b (ndvd_refl _)] : (a%L+d)%L=b%L)).trans v.symm

theorem Q_step (lv : Level n X Ys k L t) (hs : 0<s) (st : s ∣ t)
    (div : ∀ a, Changes n X Ys L t a → s ∣ a) : Q n X t s := by
  apply lv.gen
  · apply mask_per hs _ (ndvd_trans st lv.tl)
    intro a ha
    exact (Q_eq lv.tp lv.lp lv.tl lv.pair (fun h => ha (ndvd_trans st h))
      (rem_plus lv.lp a (ndvd_refl _)).symm).symm
  · exact fun _ act => mask_per hs _ (ndvd_trans st act.2.2.1)
      (fun _ ha => same_active lv hs st div act ha)

theorem t_strict (lv : Level n X Ys k L t) (st : s ∣ t)
    (div : ∀ a, Changes n X Ys L t a → s ∣ a) (c : Changes n X Ys L t a) : s<t := by
  obtain ⟨d,e⟩ := c
  exact Nat.lt_of_le_of_ne (ndvd_le st lv.tp) (fun p => e.off (p ▸ div _ ⟨d,e⟩))

theorem level_step (lv : Level n X Ys k L t) (hs : 0<s) (st : s ∣ t)
    (div : ∀ a, Changes n X Ys L t a → s ∣ a)
    (span : Span (Changes n X Ys L t) t s) : Level n X Ys k t s := by
  obtain ⟨p,km⟩ := P_step lv hs st span
  have q := Q_step lv hs st div
  refine ⟨lv.hn,lv.avg,lv.tp,hs,Nat.lt_of_le_of_lt (ndvd_le st lv.tp) lv.tn,st,
    ndvd_trans lv.tl lv.ln,km,lv.ko,fun _ u => ndvd_trans st (lv.common _ u),p,q,?_⟩
  intro f ft steps
  apply span f ft
  rintro a ⟨d,ed⟩
  have u := steps (a%t) (active_next lv ed hs st (div _ ⟨d,ed⟩) q)
  intro b
  exact (per_congr lv.tp ft (by rw [rem_sum lv.tp b a,rem_sum lv.tp b (a%t),
    small (Nat.mod_lt a lv.tp)] : (b+a)%t=(b+a%t)%t)).trans (u b)

theorem descent (lv : Level n X Ys k L t)
    (finish : ∀ m, 1<m → m<n → m ∣ n → Common n X Ys m → Q n X m m → False) : False := by
  induction t using nat_strong generalizing L with
  | h t ih =>
    apply collect (Changes n X Ys L t) lv.tp
    intro s hs st div span
    cases Nat.lt_or_eq_of_le (ndvd_le st lv.tp) with
    | inl lt => exact ih s lt (level_step lv hs st div span)
    | inr eq =>
      subst s
      have big : 1<t := Nat.lt_of_le_of_ne lv.tp (fun e => lv.km (by rw [← e];exact ⟨k,(Nat.one_mul _).symm⟩))
      exact finish t big lv.tn (ndvd_trans lv.tl lv.ln) lv.common (Q_step lv hs st div)
end RibbonSchur
