import RibbonSharp.Chain
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
-- Derived by tools/derive.py from the sealed base sources: only the length budget changes
-- (Tests and Pos below); the remaining text of each proof is the base text.
namespace RibbonSharp
open RibbonSchur RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k L s u w z q j i : Nat} {X Y : Cut} {Ys : List Cut} {A B R W : Parts} {f : Nat → BitPair}

theorem peel_start (hn : 0<n) (h : Tests n X Ys) (com : Common n X Ys t) (td : t ∣ d)
    (u : U n X Ys d) (p : Safe t R) : Peel n X Ys d [d] R := by
  have odd := U_odd hn h u
  refine ⟨early n X 0 0 d R,fun Z => select (H n Z d),?_,⟨d,fun _ _ e => congrArg select e⟩,?_⟩
  · obtain ⟨Z,hz,no⟩ := u
    refine ⟨Z,hz,?_⟩
    have e : H n Z d=flip (H n X d) := (size_cases _ _ (size_rigid hn h hz d)).resolve_left no
    change select (H n Z d) ≠ select (H n X d)
    rw [e]
    change sg (H n X d) ≠ empty at odd
    revert odd
    cases H n X d <;> decide
  · intro Y hy
    have oy : sg (H n Y d) ≠ empty := by
      cases hy with
      | head => exact odd
      | tail _ hy =>
        have f : H n Y d=H n X d ∨ H n Y d=flip (H n X d) := size_cases _ _ (size_rigid hn h hy d)
        cases f with
        | inl e => rw [e]; exact odd
        | inr e =>
          rw [e,sg_flip]
          exact fun u => odd ((flip_flip _).symm.trans (congrArg RibbonSchur.Pairs.flip u))
    have i := agree_base com p hy (ndvd_zero _)
    have j := agree_base com p hy td
    have g := early_stop_symm (x:=d) i i (by rw [Nat.zero_add];exact j) (by rw [Nat.zero_add];exact j)
    have sel : l (H n Y d)=bit (select (H n Y d)) ∧ r (H n Y d)=bit (!(select (H n Y d))) := by
      revert oy;cases H n Y d <;> decide
    change ways n Y 0 0 (d::R) = _
    rw [forced_side n Y 0 0 d R (select (H n Y d))
      (by rw [Nat.zero_add]; exact sel.1) (by rw [Nat.zero_add];exact sel.2),Nat.zero_add,g,
      ways_congr j i,ways_congr i j]
    rfl

theorem peel (hn : 0<n) (h : Tests n X Ys) (path : Path n X Ys t d W)
    (p : Safe t R) : Peel n X Ys d W R := by
  induction path generalizing R with
  | start _ _ _ td com u => exact peel_start hn h com td u p
  | @more t d s a W prev hs st sa off q ch ih =>
    obtain ⟨ht,td⟩ := path_data prev
    obtain ⟨c,f,⟨Z,hz,diff⟩,⟨i,read⟩,e⟩ := ih (safe_cons st sa off p)
    refine ⟨c+early n X 0 d a R,fun Y => switch (select (H n X a)) (f Y),⟨Z,hz,?_⟩,⟨i,fun U V h =>
      congrArg (switch _) (read U V h)⟩,?_⟩
    · have inj (v i j : Bool) : i≠j → switch v i≠switch v j := by
        cases v <;> cases i <;> cases j <;> decide
      exact inj _ _ _ diff
    · intro Y hy
      rw [RibbonSchur.app_assoc]
      change ways n Y 0 0 (W++(a::R))=_
      rw [e Y hy,side_more ht td hs st sa q ch p,Nat.add_assoc]
  | @reduce s L a b W prev hs sl hl q eq ih =>
    obtain ⟨c,f,ex,read,e⟩ := ih p
    have v := agree_per hs hl sl q p (path_data prev).2 eq
    have z := agree_same n X 0 R
    refine ⟨c,f,ex,read,fun Y hy => ?_⟩
    rw [e Y hy]
    unfold side
    rw [ways_congr v z,ways_congr z v]

theorem two_equal (hn : 0<n) (h : Tests n X Ys) (path : Path n X Ys t d W)
    (big : Fit n (W.length+3)) (p : Safe t R) (len : R.length=2) (pos : AllPos (W++R)) (e : sumL (W++R)<n) :
    ways n X d 0 R=ways n X 0 d R := by
  obtain ⟨c,f,⟨Z,hz,diff⟩,_,v⟩ := peel hn h path p
  have eq := nadd_sub_of_le (Nat.le_of_lt e)
  let j := n-sumL (W++R)
  have pj : 0<j := sub_pos0 e
  have l : sumL ((W++R)++[j])=n := by rw [sum_append]; exact eq
  have m := mean_transfer (h _ (pos_append _ [j] pos ⟨pj,True.intro⟩) l
    (by rw [append_len,append_len,len]; exact big))
    (fun Y => tag_as_two_lists n Y (W++R) j pj pos eq)
  have e₁ := v X (.head _)
  have r : ways n Z 0 0 (W++R)=ways n X 0 0 (W++R) := by
    refine avg_two m (c+side n X d R (f Z)) ?_ Z hz
    intro Y hy
    change ways n Y 0 0 (W++R) = ways n X 0 0 (W++R) ∨ _
    rw [v Y (.tail X hy),e₁]
    have both (a b d : Bool) : a≠b → d=b ∨ d=a := by cases a <;> cases b <;> cases d <;> decide
    cases both _ _ (f Y) diff with
    | inl u => rw [u];exact .inl rfl
    | inr u => rw [u];exact .inr rfl
  rw [v Z (.tail X hz),e₁] at r
  have e₂ := cancel r
  have same (a b : Bool) : a≠b → side n X d R a=side n X d R b →
      ways n X d 0 R=ways n X 0 d R := by
    cases a <;> cases b <;> intro h h' <;> first | exact False.elim (h rfl) | exact h' | exact h'.symm
  exact same _ _ diff e₂

theorem below {x n : Nat} (h : x<n+1) : x=n ∨ x<n := (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).symm

theorem table {t x y : Nat} (h : t<4) (hx : x<t) (hy : y<t) (x0 : x≠0) (y0 : y≠0) (xy : x≠y)
    (s₁ : x+y≠t) (s₂ : y+y≠t) : False := by
  rcases below h with rfl | h
  · rcases below hx with rfl | hx
    · rcases below hy with rfl | hy
      · exact xy rfl
      · rcases below hy with rfl | hy
        · exact s₁ rfl
        · exact y0 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy))
    · rcases below hx with rfl | hx
      · rcases below hy with rfl | hy
        · exact s₁ rfl
        · rcases below hy with rfl | hy
          · exact xy rfl
          · exact y0 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy))
      · exact x0 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx))
  · rcases below h with rfl | h
    · rcases below hx with rfl | hx
      · rcases below hy with rfl | hy
        · exact xy rfl
        · exact y0 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy))
      · exact x0 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx))
    · exact x0 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hx (Nat.le_of_lt_succ h))))

theorem mid_table {x y : Nat} (hx : x<4) (hy : y<4) (x0 : x≠0) (y0 : y≠0) (xy : x≠y)
    (s₁ : x+y≠4) (s₂ : y+y≠4) : x=2 := by
  have z {u : Nat} (h : u<1) : u=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  have ys : y=3 ∨ y=1 := by
    rcases below hy with e | hy
    · exact .inl e
    · rcases below hy with e | hy
      · rw [e] at s₂; exact False.elim (s₂ rfl)
      · rcases below hy with e | hy
        · exact .inr e
        · exact False.elim (y0 (z hy))
  rcases below hx with e | hx
  · rw [e] at xy s₁
    rcases ys with f | f
    · exact False.elim (xy f.symm)
    · rw [f] at s₁; exact False.elim (s₁ rfl)
  · rcases below hx with e | hx
    · exact e
    · rcases below hx with e | hx
      · rw [e] at xy s₁
        rcases ys with f | f
        · rw [f] at s₁; exact False.elim (s₁ rfl)
        · exact False.elim (xy f.symm)
      · exact False.elim (x0 (z hx))

-- Both a directed and an undirected residue occur off tZ. Hence t is at least
-- four, and after the period eight it cannot be four.
theorem inner_end (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (ob : ¬ t ∣ b) (odd : G n X b≠empty) : 4≤t ∧ ¬(t=4 ∧ L=8) := by
  have tn := ndvd_trans lv.tl lv.ln
  have ra := Nat.mod_lt a lv.tp
  have rb := Nat.mod_lt b lv.tp
  have pa := off_rem lv.tp ed.off
  have pb := off_rem lv.tp ob
  have ne : a%t≠b%t := fun e => odd ((P_eq lv.tp lv.sign ob e.symm).trans ed.change.1)
  have nf : a%t+b%t≠t := by
    intro e
    have dv : t ∣ b+a := by
      apply (rem0 lv.tp).mp
      rw [rem_sum lv.tp b a,Nat.add_comm (b%t),e]
      exact (rem0 lv.tp).mpr (ndvd_refl t)
    have v := P_neg lv.hn lv.tp tn lv.sign ob dv
    rw [ed.change.1] at v
    exact flip_nonzero odd v.symm
  have nb : b%t+b%t≠t := by
    intro e
    have dv : t ∣ b+b := by
      apply (rem0 lv.tp).mp
      rw [rem_sum lv.tp b b,e]
      exact (rem0 lv.tp).mpr (ndvd_refl t)
    exact odd ((sg_idem _).symm.trans (sg_fixed _ (P_neg lv.hn lv.tp tn lv.sign ob dv)))
  refine ⟨Nat.le_of_not_lt (fun h => table h ra rb pa pb ne nf nb),?_⟩
  rintro ⟨e,f⟩
  have dt : d=t := mid_only ed.act.2.2.1 ed.act.1 (by have h := ed.act.2.1; rw [f] at h; rw [e]; exact h)
  rw [e] at ra rb pa pb ne nf nb
  have two := mid_table ra rb pa pb ne nf nb
  apply mirror_edge lv ed
  rw [dt,f,e]
  refine twice_odd 2 ?_ (by have o := ed.off; rw [e] at o; exact o)
  obtain ⟨q,h⟩ := mod_spec a 4 (Nat.succ_pos _)
  rw [two] at h
  exact ⟨2*q+1,by rw [Nat.mul_succ,← mulAssoc]; exact h⟩

theorem six_test (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (ob : ¬ t ∣ b) (odd : G n X b≠empty) (oab : ¬ t ∣ a+b)
    (fits : ∀ W, Path n X Ys t d W → AllPos W → sumL W+(L-d)≤n →
      (d+d=L → sumL W+L+(L-d)≤n) → sumL W+(a+b)<n) :
    H n X (a+b)=H n X b ∨ (H n X (a+b)=H n X a ∧ H n X (a+b+d)=H n X (a+d)) := by
  obtain ⟨W,path,pw,cost,save,steps⟩ := ed.act.2.2.2.1
  have edge := inner_end lv ed ob odd
  have e := two_equal lv.hn lv.avg path (steps_fit steps edge.1 edge.2) (safe_pair ed.off ob oab) rfl
    (pos_append _ _ pw ⟨off_pos ed.off,off_pos ob,True.intro⟩)
    (by rw [sum_append];exact fits W path pw cost save)
  have td := ed.act.2.2.1
  have bb := (P_odd lv.tp lv.sign ob odd (rem_plus lv.tp b td).symm).symm
  have sc := P_eq lv.tp lv.sign oab (rem_plus lv.tp (a+b) td).symm
  obtain ⟨p,q,r⟩ := ed.change
  have ea := as_even (H n X a) p
  have eb := as_single (H n X b) odd
  have ec := change_as (H n X a) (H n X (a+d)) p q r
  rw [six_count,six_count,Nat.add_zero,Nat.add_zero,Nat.add_zero,bb,ea,ec,eb,
    leven,leven,reven,reven,lsing,rsing] at e
  rw [ea,ec,eb]
  exact six_eval _ _ _ _ sc e
end RibbonSharp
