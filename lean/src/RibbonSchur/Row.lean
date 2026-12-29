import RibbonSchur.TwoList
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}
variable {L s u w z : Nat}

theorem flip_nonzero {x : BitPair} (h : x≠empty) : flip x ≠ empty :=
  fun e => h ((flip_flip _).symm.trans (congrArg RibbonSchur.Pairs.flip e))

theorem shift_off (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (oz : ¬ t ∣ z) (odd : G n X z ≠ empty) : ¬ t ∣ a+z := by
  intro v
  exact flip_nonzero odd ((P_neg lv.hn lv.tp (ndvd_trans lv.tl lv.ln) lv.sign oz
    (b:=a) (by rw [Nat.add_comm];exact v)).symm.trans ed.change.1)

theorem fit_short (h : w+d<L) : w<L-d := by
  apply Nat.lt_of_add_lt_add_right (n:=d)
  rw [nsub_add_cancel (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h))]
  exact h

theorem row_forward (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (oz : ¬ t ∣ z) (odd : G n X z≠empty) (bad : G n X (a+z)≠G n X z)
    (e : w%t=(a+z)%t) (order : a<w)
    (fit : w+d<L ∨ (d+d=L ∧ w<L)) :
    H n X w=H n X a ∧ H n X (w+d)=H n X (a+d) := by
  obtain ⟨b,rfl⟩ := Nat.le.dest (Nat.le_of_lt order)
  have i := rem_cancel lv.tp a (a:=b) (b:=z)
    (by rw [Nat.add_comm b a,Nat.add_comm z a];exact e)
  have j := off_mod lv.tp oz i.symm
  have p := P_eq lv.tp lv.sign j i
  have u := shift_off lv ed oz odd
  have v := off_mod lv.tp u e.symm
  have q := P_eq lv.tp lv.sign v e
  have len : ∀ W, Path n X Ys t d W → AllPos W → sumL W+(L-d)≤n →
      (d+d=L → sumL W+L+(L-d)≤n) → sumL W+(a+b)<n := by
    intro W _ _ cost save
    cases fit with
    | inl h => exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (fit_short h) _) cost
    | inr h => exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h.2 _) (Nat.le_trans (Nat.le_add_right _ _) (save h.1))
  cases six_test lv ed j (fun r => odd (p.symm.trans r)) v len with
  | inl eq => exact False.elim (bad (q.symm.trans ((congrArg sg eq).trans p)))
  | inr eq => exact eq

theorem add_residue (ht : 0<t) (u : a%t=b%t) (v : c%t=d%t) : (a+c)%t=(b+d)%t := by
  rw [rem_sum ht a c,rem_sum ht b d,u,v]

theorem neg_sum (ht : 0<t) (v : t ∣ a+b) (u : t ∣ z+c) (e : w%t=(a+z)%t) (h : t ∣ w+d) :
    d%t=(b+c)%t := by
  have p : t ∣ (a+z)+(b+c) := by rw [quad];exact ndvd_add v u
  apply rem_cancel ht w
  rw [Nat.add_comm d w,Nat.add_comm _ w,(rem0 ht).mpr h,rem_congr ht _ e,(rem0 ht).mpr p]

theorem row_flip (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (oz : ¬ t ∣ z) (odd : G n X z≠empty) (bad : G n X (a+z)≠G n X z)
    (e : w%t=(a+z)%t) (order : w<a) (fit : w+d<L) :
    H n X w=H n X a ∧ H n X (w+d)=H n X (a+d) := by
  let b := L-(a+d)
  let c := L-(w+d)
  have eb : a+d+b=L := nadd_sub_of_le (Nat.le_of_lt ed.bound)
  have ec : w+d+c=L := nadd_sub_of_le (Nat.le_of_lt fit)
  obtain ⟨ed',i,j⟩ := edge_reflect lv ed eb
  have tn := ndvd_trans lv.tl lv.ln
  have v := ndvd_trans tn (inv_dvd lv.hn z)
  have va : t ∣ a+b := ndvd_add_cancel ed.act.2.2.1
    (by rw [Nat.add_left_comm,← Nat.add_assoc,eb];exact lv.tl)
  have vw : t ∣ w+c := ndvd_add_cancel ed.act.2.2.1
    (by rw [Nat.add_left_comm,← Nat.add_assoc,ec];exact lv.tl)
  have inv := neg_sum lv.tp va v e vw
  have woff := off_mod lv.tp (shift_off lv ed oz odd) e.symm
  have oz' : ¬ t ∣ bar n z := fun u => oz (ndvd_add_cancel u (by rw [Nat.add_comm]; exact v))
  have odd' : G n X (bar n z) ≠ empty := by rw [G_neg lv.hn];exact flip_nonzero odd
  have bad' : G n X (b+bar n z) ≠ G n X (bar n z) := by
    intro p
    have r := P_neg lv.hn lv.tp tn lv.sign (shift_off lv ed oz odd)
      (b:=b+bar n z) (by rw [quad];exact ndvd_add va v)
    rw [p,G_neg lv.hn] at r
    exact bad ((flip_flip _).symm.trans ((congrArg RibbonSchur.Pairs.flip r.symm).trans (flip_flip _)))
  have lt : b<c := by
    apply Nat.lt_of_add_lt_add_left (n:=w+d)
    rw [ec,← eb]
    exact Nat.add_lt_add_right (Nat.add_lt_add_right order d) b
  have cl := Nat.add_lt_add_left (off_pos woff) (c+d)
  rw [Nat.add_zero,gap_flip ec] at cl
  obtain ⟨u,y⟩ := row_forward lv ed' oz' odd' bad' inv lt (.inl cl)
  have eq₁ := Q_neg lv.hn lv.tp lv.lp lv.tl lv.ln lv.pair woff
    (b:=c+d) (by rw [Nat.add_comm c d,← Nat.add_assoc,ec];exact ndvd_refl _)
  have eq₂ := Q_neg lv.hn lv.tp lv.lp lv.tl lv.ln lv.pair (off_add woff ed.act.2.2.1)
    (b:=c) (by rw [ec];exact ndvd_refl _)
  rw [y,j] at eq₁
  rw [u,i] at eq₂
  have unflip (x y : BitPair) (r : x=flip y) (s : sg x=empty) : y=x :=
    (flip_flip _).symm.trans ((congrArg RibbonSchur.Pairs.flip r.symm).trans (sg_even _ s))
  exact ⟨unflip _ _ eq₁ ed.change.1,unflip _ _ eq₂ ed.change.2.1⟩

theorem row_alt (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (oz : ¬ t ∣ z) (odd : G n X z≠empty) (bad : G n X (a+z)≠G n X z)
    (e : w%t=(a+z)%t) (fit : w+d<L) :
    H n X w=H n X a ∧ H n X (w+d)=H n X (a+d) := by
  cases Nat.lt_trichotomy w a with
  | inl r => exact row_flip lv ed oz odd bad e r fit
  | inr h =>
    cases h with
    | inl r => rw [r];exact ⟨rfl,rfl⟩
    | inr r => exact row_forward lv ed oz odd bad e r (.inl fit)

theorem fit_seed (ht : 0<t) (tl : t ∣ L) (td : t ∣ d) (dl : d<L) (i : Nat) :
    i%t+d<L := by
  have u := nadd_sub_of_le (Nat.le_of_lt dl)
  have e : t ∣ L-d := ndvd_add_cancel td (by rw [u];exact tl)
  have h := Nat.lt_of_lt_of_le (Nat.mod_lt i ht) (ndvd_le e (sub_pos0 dl))
  have k := Nat.add_lt_add_left h d
  rw [u,Nat.add_comm] at k
  exact k

theorem overlap (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (oz : ¬ t ∣ z) (odd : G n X z≠empty) (bad : G n X (a+z)≠G n X z)
    (h : d+d<L) : False := by
  let i := (a+z)%t
  have dt := ed.act.2.2.1
  have f := fit_seed lv.tp lv.tl (ndvd_add dt dt) h (a+z)
  rw [← Nat.add_assoc] at f
  have e : i%t=(a+z)%t := small (Nat.mod_lt _ lv.tp)
  have v := row_alt lv ed oz odd bad e (add_lt_gap f)
  have u := row_alt lv ed oz odd bad ((rem_plus lv.tp i dt).trans e) f
  exact ed.change.2.2 (u.1.symm.trans v.2)

theorem half_step (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (oz : ¬ t ∣ z) (odd : G n X z≠empty) (bad : G n X (a+z)≠G n X z)
    (h : d+d=L) : False := by
  let i := (a+z)%t
  have v := fit_seed lv.tp lv.tl ed.act.2.2.1 ed.act.2.1 (a+z)
  have e : i%t=(a+z)%t := small (Nat.mod_lt _ lv.tp)
  have g := row_alt lv ed oz odd bad e v
  have u := ed.bound
  rw [← h] at u
  have w := Nat.lt_of_lt_of_le (Nat.lt_of_add_lt_add_right u) (Nat.le_add_left d i)
  have y := row_forward lv ed oz odd bad ((rem_plus lv.tp i ed.act.2.2.1).trans e) w (.inr ⟨h,v⟩)
  exact ed.change.2.2 (y.1.symm.trans g.2)

theorem long_row (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (oz : ¬ t ∣ z) (odd : G n X z≠empty) (bad : G n X (a+z)≠G n X z)
    (h : L<d+d) : False := by
  let i := (a+z)%t
  let e := L-d
  have short := act_compl ed.act lv.tl
  have gap : e+e<L := by
    have u := nadd_sub_of_le (Nat.le_of_lt ed.act.2.1)
    have v : e<d := Nat.lt_of_add_lt_add_left (n:=d) (by rw [u];exact h)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right v _) (Nat.le_of_eq u)
  have step (j : Nat) (hj : j+e<L) (p : j%t=i) : H n X (j+e)=H n X j := by
    have off := off_mod lv.tp (shift_off lv ed oz odd) p.symm
    cases bpDec (H n X j) (H n X (j+e)) with
    | isTrue r => exact r.symm
    | isFalse r =>
      have back : Edge n X Ys L t j e :=
        ⟨short,off,hj,T_next_even lv.tp lv.sign off short.2.2.1 r⟩
      have v := ndvd_trans (ndvd_trans lv.tl lv.ln) (inv_dvd lv.hn z)
      have oz' : ¬ t ∣ bar n z := fun u => oz (ndvd_add_cancel u (by rw [Nat.add_comm];exact v))
      have odd' : G n X (bar n z) ≠ empty := by rw [G_neg lv.hn]; exact flip_nonzero odd
      have u : (j+bar n z)%t=a%t := by
        rw [rem_congr lv.tp _ (show j%t=(a+z)%t from p),Nat.add_assoc,rem_plus lv.tp _ v]
      have ev := (P_eq lv.tp lv.sign ed.off u.symm).symm.trans ed.change.1
      exact False.elim (overlap lv back oz' odd' (fun eq => odd' (eq.symm.trans ev)) gap)
  let f := fun j => if j%t=i then if H n X j=H n X a then true else false else true
  have init (j : Nat) (hj : j<e) : f j=true := by
    unfold f
    split
    · rename_i p
      have f' : j+d<L := by
        have v := Nat.add_lt_add_right hj d
        rw [show e+d=L from nsub_add_cancel (Nat.le_of_lt ed.act.2.1)] at v
        exact v
      rw [ite_eq_left (row_alt lv ed oz odd bad p f').1]
    · rfl
  have rep (j : Nat) (hj : j+e<L) : f (j+e)=f j := by
    unfold f
    rw [rem_plus lv.tp j short.2.2.1]
    split
    · rename_i p
      rw [step _ hj p]
    · rfl
  have bound := fit_seed lv.tp lv.tl ed.act.2.2.1 ed.act.2.1 (a+z)
  have eq : i%t=(a+z)%t := small (Nat.mod_lt _ lv.tp)
  have endp := (row_alt lv ed oz odd bad eq bound).2
  have v := RibbonSchur.Transport.propagate f e L true short.1 init rep (i+d) bound
  unfold f at v
  rw [rem_plus lv.tp _ ed.act.2.2.1,ite_eq_left eq,endp,ite_eq_right (Ne.symm ed.change.2.2)] at v
  cases v

theorem propagate (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (oz : ¬ t ∣ z) (odd : G n X z≠empty) : G n X (a+z)=G n X z := by
  cases bpDec (G n X (a+z)) (G n X z) with
  | isTrue e => exact e
  | isFalse bad =>
    apply False.elim
    cases Nat.lt_trichotomy (d+d) L with
    | inl p => exact overlap lv ed oz odd bad p
    | inr p =>
      cases p with
      | inl h => exact half_step lv ed oz odd bad h
      | inr h => exact long_row lv ed oz odd bad h
end RibbonSchur
