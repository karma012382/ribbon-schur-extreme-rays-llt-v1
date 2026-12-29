import RibbonSchur.Chain
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}
variable {L s u w z : Nat}

theorem pos_append (A B : Parts) (p : AllPos A) (q : AllPos B) : AllPos (A++B) := by
  induction A with
  | nil => exact q
  | cons a t ih => exact ⟨p.1,ih p.2⟩

theorem add_lt_gap (h : a+d<L) : a<L := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h

theorem gap_eq (e : a+d+b=L) : a+b=L-d := by
  apply Eq.symm
  exact diff ((Nat.add_left_comm d a b).trans
    ((Nat.add_assoc a d b).symm.trans e))

theorem gap_flip (e : a+d+b=L) : b+d+a=L := by
  rw [Nat.add_comm b d, Nat.add_comm _ a, ← Nat.add_assoc, e]

theorem gap_pair (ht : 0<t) (v : t ∣ L) (td : t ∣ d)
    (ha : ¬ t ∣ a) (e : a+d+b=L) : b%t=t-a%t := by
  have u : t ∣ a+b := ndvd_add_cancel td (by
    rw [Nat.add_left_comm,← Nat.add_assoc,e]; exact v)
  rw [rem_inv ht u]
  exact small (sub_lt0 (Nat.pos_of_ne_zero (off_rem ht ha)) (Nat.le_of_lt (Nat.mod_lt _ ht)))

theorem gap_large (ht : 0<t) (hr : a%t<b) (e : a%t=b%t) : t+a%t ≤ b := by
  obtain ⟨q,h⟩ := mod_spec b t ht
  rw [← e] at h
  cases q with
  | zero => rw [Nat.mul_zero,Nat.zero_add] at h; exact False.elim (Nat.ne_of_lt hr h.symm)
  | succ q =>
    rw [Nat.mul_succ] at h
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) _) (Nat.le_of_eq h.symm)

theorem rem_le (ht : 0<t) (a : Nat) : a%t ≤ a := by
  obtain ⟨q,e⟩ := mod_spec a t ht
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e.symm)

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

theorem pos_step (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (hs : 0<s) (st : s ∣ t) (sa : s ∣ a) (q : Q n X t s)
    (e : a+d+b=L) (gap : t-a%t ≤ b) (save : a%t+a%t=t → t+(t-a%t)≤b) :
    Pos n X Ys t s (a%t) := by
  obtain ⟨W,path,pw,budget,_⟩ := ed.act.2.2.2.1
  have pa := off_pos ed.off
  have len : sumL (W++[a])+b ≤ n := by
    rw [sum_append,Nat.add_assoc]
    exact (show sumL W + (a+b) ≤ n from by rw [gap_eq e];exact budget)
  have more := Path.more path hs st sa ed.off q ed.change
  exact ⟨W++[a],.reduce more hs st lv.tp q (small (Nat.mod_lt a lv.tp)).symm,
    pos_append _ _ pw ⟨pa,True.intro⟩,Nat.le_trans (Nat.add_le_add_left gap _) len,
    fun h => by rw [Nat.add_assoc];exact Nat.le_trans (Nat.add_le_add_left (save h) _) len⟩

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
end RibbonSchur
