import RibbonSchur.Period0
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}
variable {L s u w z : Nat}

def H (n : Nat) (X : Cut) (a : Nat) := row n a X

def masked (t : Nat) (f : Nat → BitPair) (a : Nat) :=
  if a%t=0 then empty else f a

def P (n : Nat) (X : Cut) (t : Nat) := Per (masked t (G n X)) t
def Q (n : Nat) (X : Cut) (L t : Nat) := Per (masked t (H n X)) L
def Common (n : Nat) (X : Cut) (Ys : List Cut) (t : Nat) := ∀ a, U n X Ys a → t ∣ a

def Change (n : Nat) (X : Cut) (a d : Nat) : Prop :=
  G n X a=empty ∧ G n X (a+d)=empty ∧ H n X a ≠ H n X (a+d)

-- Each constructor contains the exact local hypotheses needed to append a part.
inductive Path (n : Nat) (X : Cut) (Ys : List Cut) : Nat → Nat → Parts → Prop
  | start {t d : Nat} : 0<t → t ∣ n → t<n → t ∣ d → Common n X Ys t → U n X Ys d → Path n X Ys t d [d]
  | more {t d s a : Nat} {W : Parts} : Path n X Ys t d W → 0<s → s ∣ t → s ∣ a → ¬ t ∣ a →
      Q n X t s → Change n X a d → Path n X Ys s a (W++[a])
  | reduce {s L a b : Nat} {W : Parts} : Path n X Ys s a W → 0<s → s ∣ L → 0<L →
      Q n X L s → a%L=b%L → Path n X Ys s b W

def Pos (n : Nat) (X : Cut) (Ys : List Cut) (L t d : Nat) :=
  ∃ W, Path n X Ys t d W ∧ AllPos W ∧ sumL W + (L-d) ≤ n ∧
    (d+d=L → sumL W + L + (L-d) ≤ n)

def Active (n : Nat) (X : Cut) (Ys : List Cut) (L t d : Nat) :=
  0<d ∧ d<L ∧ t ∣ d ∧ Pos n X Ys L t d ∧ Pos n X Ys L t (L-d)

structure Level (n : Nat) (X : Cut) (Ys : List Cut) (k L t : Nat) : Prop where
  hn : 0<n
  avg : Tests n X Ys
  lp : 0<L
  tp : 0<t
  tn : t<n
  tl : t ∣ L
  ln : L ∣ n
  km : ¬ t ∣ k
  ko : G n X k ≠ empty
  common : Common n X Ys t
  sign : P n X t
  pair : Q n X L t
  gen : ∀ f : Nat → BitPair, Per f L → (∀ d, Active n X Ys L t d → Per f d) → Per f t

structure Edge (n : Nat) (X : Cut) (Ys : List Cut) (L t a d : Nat) : Prop where
  act : Active n X Ys L t d
  off : ¬ t ∣ a
  bound : a+d<L
  change : Change n X a d

theorem off_rem (ht : 0<t) (h : ¬ t ∣ a) : a%t≠0 := fun e => h ((rem0 ht).mp e)
theorem off_pos (h : ¬ t ∣ a) : 0<a := Nat.pos_of_ne_zero (fun e => h (e.symm ▸ ndvd_zero _))

theorem off_add (h : ¬ t ∣ a) (v : t ∣ b) : ¬ t ∣ a+b := by
  rw [Nat.add_comm]; exact fun e => h (ndvd_add_cancel v e)

theorem off_mod (ht : 0<t) (h : ¬ t ∣ a) (e : a%t=b%t) : ¬ t ∣ b :=
  fun v => off_rem ht h (e.trans ((rem0 ht).mpr v))

theorem lift_mod (ht : 0<t) (hl : 0<L) (tl : t ∣ L) (h : a%L=b%L) : a%t=b%t := by
  rw [← rem_finer ht hl tl a,h,rem_finer ht hl tl]

theorem mask_in (ht : 0<t) (f : Nat → BitPair) (h : ¬ t ∣ a) :
    masked t f a=f a := ite_eq_right (off_rem ht h)

theorem mask_out (ht : 0<t) (f : Nat → BitPair) (h : t ∣ a) :
    masked t f a=empty := ite_eq_left ((rem0 ht).mpr h)

theorem mask_per (ht : 0<t) (f : Nat → BitPair) (v : t ∣ d)
    (h : ∀ a, ¬ t ∣ a → f (a+d)=f a) : Per (masked t f) d := by
  intro a
  cases Nat.decEq (a%t) 0 with
  | isTrue e =>
    have k := (rem0 ht).mp e
    rw [mask_out ht f (ndvd_add k v),mask_out ht f k]
  | isFalse e =>
    have k := fun z => e ((rem0 ht).mpr z)
    rw [mask_in ht f (off_add k v),mask_in ht f k,h _ k]

theorem Q_eq (ht : 0<t) (hl : 0<L) (v : t ∣ L) (q : Q n X L t) (h : ¬ t ∣ a)
    (e : a%L=b%L) : H n X a=H n X b := by
  have u := per_congr hl q e
  rw [mask_in ht _ h,mask_in ht _ (off_mod ht h (lift_mod ht hl v e))] at u
  exact u

theorem P_eq (ht : 0<t) (p : P n X t) (h : ¬ t ∣ a) (e : a%t=b%t) :
    G n X a=G n X b := by
  have u := per_congr ht p e
  rw [mask_in ht _ h,mask_in ht _ (off_mod ht h e)] at u
  exact u

theorem P_odd (ht : 0<t) (p : P n X t) (h : ¬ t ∣ a) (u : G n X a≠empty)
    (e : a%t=b%t) : H n X a=H n X b := by
  have eq := P_eq ht p h e
  exact (sg_odd _ u).symm.trans (eq.trans (sg_odd _ (fun v => u (eq.trans v))))

theorem H_inv (hn : 0<n) (X : Cut) (h : n ∣ a+b) : H n X b=flip (H n X a) :=
  row_inv hn X h

theorem P_neg (hn : 0<n) (ht : 0<t) (tn : t ∣ n) (p : P n X t)
    (h : ¬ t ∣ a) (e : t ∣ a+b) : G n X b=flip (G n X a) := by
  have ob := fun v => h (ndvd_add_cancel v (by rw [Nat.add_comm];exact e))
  exact (P_eq ht p ob ((rem_inv ht e).trans (rem_inv ht (ndvd_trans tn (inv_dvd hn a))).symm)).trans
    (G_neg hn X a)

theorem Q_neg (hn : 0<n) (ht : 0<t) (hl : 0<L) (v : t ∣ L) (ln : L ∣ n) (q : Q n X L t)
    (h : ¬ t ∣ a) (e : L ∣ a+b) : H n X b=flip (H n X a) := by
  have ob := fun w => h (ndvd_add_cancel w (by rw [Nat.add_comm]; exact ndvd_trans v e))
  exact (Q_eq ht hl v q ob ((rem_inv hl e).trans
    (rem_inv hl (ndvd_trans ln (inv_dvd hn a))).symm)).trans (row_bar hn X a)

theorem T_next_even (ht : 0<t) (p : P n X t) (ha : ¬ t ∣ a) (hd : t ∣ d)
    (e : H n X a ≠ H n X (a+d)) : Change n X a d := by
  have u := (rem_plus ht a hd).symm
  have v : G n X a=empty := by
    cases bpDec (G n X a) empty with
    | isTrue k => exact k
    | isFalse k => exact False.elim (e (P_odd ht p ha k u))
  exact ⟨v,(P_eq ht p ha u).symm.trans v,e⟩

theorem act_compl (u : Active n X Ys L t d) (v : t ∣ L) : Active n X Ys L t (L-d) := by
  obtain ⟨dp,dl,td,a,b⟩ := u
  have e := nadd_sub_of_le (Nat.le_of_lt dl)
  refine ⟨sub_pos0 dl,sub_lt0 dp (Nat.le_of_lt dl),
    ndvd_add_cancel td (by rw [e]; exact v),b,?_⟩
  rw [diff ((Nat.add_comm _ _).trans e)]
  exact a

theorem start_pos (hn : 0<n) (h : Tests n X Ys) (ht : 0<t) (tn : t ∣ n) (lt : t<n)
    (allU : Common n X Ys t) (v : U n X Ys d) (dl : d<n) : Pos n X Ys n t d := by
  refine ⟨[d],.start ht tn lt (allU _ v) allU v,⟨U_pos hn v,True.intro⟩,
    Nat.le_of_eq (nadd_sub_of_le (Nat.le_of_lt dl)),?_⟩
  intro e
  have r := row_inv hn X (a:=d) (b:=d) (by rw [e]; exact ndvd_refl _)
  exact False.elim (U_odd hn h v (sg_fixed _ r))

theorem start_level (hn : 0<n) (h : Tests n X Ys) (hk : G n X k ≠ empty)
    (ht : 0<t) (lt : t<n) (tn : t ∣ n) (allU : Common n X Ys t)
    (gen : Generated (U n X Ys) t) (off : ¬ t ∣ k) : Level n X Ys k n t := by
  refine ⟨hn,h,hn,ht,lt,tn,ndvd_refl _,off,hk,allU,?_,?_,?_⟩
  · apply gen
    intro d hd
    apply mask_per ht _ (allU _ hd)
    intro a ha
    exact U_shift hn h hd (fun u => ha (allU _ u))
      (fun u => off_add ha (allU _ hd) (allU _ u))
  · exact mask_per ht _ tn (fun a _ => row_mod X (rem_plus hn a (ndvd_refl _)))
  · intro f p step
    apply gen f
    intro d u
    have dl := Nat.mod_lt d hn
    have v := U_mod u (small dl).symm
    have dp := U_pos hn v
    have w : U n X Ys (n-d%n) := U_neg hn v
      (by rw [nadd_sub_of_le (Nat.le_of_lt dl)];exact ndvd_refl _)
    have a := step (d%n) ⟨dp,dl,allU _ v,start_pos hn h ht tn lt allU v dl,
      start_pos hn h ht tn lt allU w (sub_lt0 dp (Nat.le_of_lt dl))⟩
    intro x
    exact (per_congr hn p (by rw [rem_sum hn x d,rem_sum hn x (d%n),small dl] :
      (x+d)%n=(x+d%n)%n)).trans (a x)
end RibbonSchur
