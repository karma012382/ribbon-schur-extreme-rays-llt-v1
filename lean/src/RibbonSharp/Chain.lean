import RibbonSharp.Period
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
-- Derived by tools/derive.py from the sealed base sources: only the length budget changes
-- (Tests and Pos below); the remaining text of each proof is the base text.
namespace RibbonSharp
open RibbonSchur RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k L s u w z q j i : Nat} {X Y : Cut} {Ys : List Cut} {A B R W : Parts} {f : Nat → BitPair}

def Pos (n : Nat) (X : Cut) (Ys : List Cut) (L t d : Nat) :=
  ∃ W, Path n X Ys t d W ∧ AllPos W ∧ sumL W + (L-d) ≤ n ∧
    (d+d=L → sumL W + L + (L-d) ≤ n) ∧ Steps n L t W.length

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
    Nat.le_of_eq (nadd_sub_of_le (Nat.le_of_lt dl)),?_,
    .start ht tn (three_steps hn tn lt (allU _ v) (U_odd hn h v))⟩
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

theorem edge_reflect (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (e : a+d+b=L) : Edge n X Ys L t b d ∧ H n X b=H n X (a+d) ∧ H n X (b+d)=H n X a := by
  have dt := ed.act.2.2.1
  have ch := ed.change
  have v : L ∣ (a+d)+b := by rw [e];exact ndvd_refl _
  have w : L ∣ a+(b+d) := by rw [Nat.add_comm b,← Nat.add_assoc,e];exact ndvd_refl _
  have u := off_add ed.off dt
  have h₁ := Q_neg lv.hn lv.tp lv.lp lv.tl lv.ln lv.pair u v
  have h₂ := Q_neg lv.hn lv.tp lv.lp lv.tl lv.ln lv.pair ed.off w
  rw [sg_even (H n X (a+d)) ch.2.1] at h₁
  rw [sg_even (H n X a) ch.1] at h₂
  have bo : ¬ t ∣ b := fun r => u (ndvd_add_cancel r (by rw [Nat.add_comm];exact ndvd_trans lv.tl v))
  have lb := Nat.add_lt_add_left (off_pos ed.off) (b+d)
  rw [Nat.add_zero,gap_flip e] at lb
  exact ⟨⟨ed.act,bo,lb,T_next_even lv.tp lv.sign bo dt
    (fun f => ch.2.2 (h₂.symm.trans (f.symm.trans h₁)))⟩,h₁,h₂⟩

theorem edge_diff (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (e : a+d+b=L) : a≠b := fun r => ed.change.2.2
      ((congrArg (H n X) r).trans (edge_reflect lv ed e).2.1)

-- x+y = -x modulo L: the reflected row is the row itself, so it cannot change.
theorem mirror_edge (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (v : L ∣ a+(a+d)) : False := by
  have e := Q_neg lv.hn lv.tp lv.lp lv.tl lv.ln lv.pair ed.off v
  rw [sg_even (H n X a) ed.change.1] at e
  exact ed.change.2.2 e.symm

-- A proper multiple of t below 2t is t.
theorem mid_only (td : t ∣ d) (dp : 0<d) (dl : d<2*t) : d=t := by
  obtain ⟨c,rfl⟩ := td
  cases c with
  | zero => exact False.elim (Nat.lt_irrefl _ dp)
  | succ c =>
    cases c with
    | zero => exact Nat.mul_one _
    | succ c =>
      apply False.elim
      apply Nat.not_lt_of_ge _ dl
      rw [Nat.mul_comm 2 t]
      exact Nat.mul_le_mul_left t (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le c)))

theorem twice_odd (s : Nat) (sa : s ∣ a) (off : ¬ 2*s ∣ a) : 2*(2*s) ∣ a+(a+2*s) := by
  obtain ⟨u,rfl⟩ := sa
  have odd (u : Nat) : (∃ v, u=2*v) ∨ ∃ v, u+1=2*v := by
    induction u with
    | zero => exact .inl ⟨0,rfl⟩
    | succ u ih => exact ih.elim (fun ⟨v,e⟩ => .inr ⟨v+1,by rw [e,Nat.mul_succ]⟩) .inl
  cases odd u with
  | inl h =>
    obtain ⟨v,rfl⟩ := h
    exact False.elim (off ⟨v,by rw [mulAssoc]; exact RibbonSchur.mul_left _ _ _⟩)
  | inr h =>
    obtain ⟨v,e⟩ := h
    refine ⟨v,?_⟩
    have two (x : Nat) : x+x=2*x := by rw [Nat.succ_mul,Nat.one_mul]
    rw [← Nat.add_assoc,two,← Nat.mul_add 2,← Nat.mul_succ,show u.succ=2*v from e,mulAssoc,mulAssoc]
    exact congrArg (2*·) (RibbonSchur.mul_left _ _ _)

-- Quotients two, two cannot follow each other.
theorem no_twins (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d) (sa : s ∣ a) :
    ¬(L=2*t ∧ t=2*s) := by
  rintro ⟨e,f⟩
  have h := ed.act
  have dt := mid_only h.2.2.1 h.1 (e ▸ h.2.1)
  apply mirror_edge lv ed
  rw [dt,e,f]
  exact twice_odd s sa (f ▸ ed.off)

theorem pos_step (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (hs : 0<s) (st : s ∣ t) (sa : s ∣ a) (q : Q n X t s)
    (e : a+d+b=L) (gap : t-a%t ≤ b) (save : a%t+a%t=t → t+(t-a%t)≤b) :
    Pos n X Ys t s (a%t) := by
  obtain ⟨W,path,pw,budget,_,steps⟩ := ed.act.2.2.2.1
  have pa := off_pos ed.off
  have len : sumL (W++[a])+b ≤ n := by
    rw [sum_append,Nat.add_assoc]
    exact (show sumL W + (a+b) ≤ n from by rw [gap_eq e];exact budget)
  have more := Path.more path hs st sa ed.off q ed.change
  exact ⟨W++[a],.reduce more hs st lv.tp q (small (Nat.mod_lt a lv.tp)).symm,
    pos_append _ _ pw ⟨pa,True.intro⟩,Nat.le_trans (Nat.add_le_add_left gap _) len,
    fun h => by rw [Nat.add_assoc];exact Nat.le_trans (Nat.add_le_add_left (save h) _) len,
    by
      rw [append_len]
      exact .more steps hs st (Nat.lt_of_le_of_ne (ndvd_le st lv.tp) (fun p => ed.off (p ▸ sa)))
        (no_twins lv ed sa)⟩

theorem pos_chain_half (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (hs : 0<s) (st : s ∣ t) (sa : s ∣ a) (q : Q n X t s)
    (e : a+d+b=L) (half : a%t+a%t=t) (eq : b=a%t) : Pos n X Ys t s (a%t) := by
  have flipE := (edge_reflect lv ed e).1
  have i := gap_pair lv.tp lv.tl ed.act.2.2.1 ed.off e
  rw [diff half] at i
  have u : a%t<a := Nat.lt_of_le_of_ne (rem_le lv.tp a)
    (fun v => edge_diff lv ed e (v.symm.trans eq.symm))
  have sb := ndvd_add_cancel (ndvd_add sa (ndvd_trans st ed.act.2.2.1))
    (show s ∣ a+d+b by rw [e];exact ndvd_trans st lv.tl)
  rw [← i]
  apply pos_step lv flipE hs st sb q (gap_flip e)
  · rw [i,diff half];exact Nat.le_of_lt u
  · intro _
    rw [i,diff half]
    exact gap_large lv.tp u rfl

theorem pos_chain (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (hs : 0<s) (st : s ∣ t) (sa : s ∣ a) (q : Q n X t s) :
    Pos n X Ys t s (a%t) := by
  let b := L-(a+d)
  have e : a+d+b=L := nadd_sub_of_le (Nat.le_of_lt ed.bound)
  have i := gap_pair lv.tp lv.tl ed.act.2.2.1 ed.off e
  have u := rem_le lv.tp b
  rw [i] at u
  cases Nat.lt_or_eq_of_le u with
  | inl p =>
    apply pos_step lv ed hs st sa q e u
    intro h
    rw [diff h] at p i ⊢
    exact gap_large lv.tp p i.symm
  | inr p =>
    cases Nat.decEq (a%t+a%t) t with
    | isFalse no => exact pos_step lv ed hs st sa q e u (fun h => False.elim (no h))
    | isTrue half =>
      rw [diff half] at p
      exact pos_chain_half lv ed hs st sa q e half p.symm

theorem active_next (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (hs : 0<s) (st : s ∣ t) (sa : s ∣ a) (q : Q n X t s) :
    Active n X Ys t s (a%t) := by
  have e := nadd_sub_of_le (Nat.le_of_lt ed.bound)
  have i := gap_pair lv.tp lv.tl ed.act.2.2.1 ed.off e
  have sb := ndvd_add_cancel (ndvd_add sa (ndvd_trans st ed.act.2.2.1))
    (show s ∣ a+d+(L-(a+d)) by rw [e];exact ndvd_trans st lv.tl)
  refine ⟨Nat.pos_of_ne_zero (off_rem lv.tp ed.off),Nat.mod_lt a lv.tp,
    (rem0 hs).mp ((rem_finer hs lv.tp st a).trans ((rem0 hs).mpr sa)),pos_chain lv ed hs st sa q,?_⟩
  rw [← i]
  exact pos_chain lv (edge_reflect lv ed e).1 hs st sb q
end RibbonSharp
