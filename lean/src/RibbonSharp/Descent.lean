import RibbonSharp.Row
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
-- Derived by tools/derive.py from the sealed base sources: only the length budget changes
-- (Tests and Pos below); the remaining text of each proof is the base text.
namespace RibbonSharp
open RibbonSchur RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k L s u w z q j i : Nat} {X Y : Cut} {Ys : List Cut} {A B R W : Parts} {f : Nat → BitPair}

def Changes (n : Nat) (X : Cut) (Ys : List Cut) (L t a : Nat) :=
  ∃ d, Edge n X Ys L t a d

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

theorem outer_average (h : Tests (m*q) X Ys) (hm : 0<m) (hq : 0<q) :
    Tests q (outer m X) (Ys.map (outer m)) := by
  intro R pos eq len
  have scale (R : Parts) (p : AllPos R) : AllPos (R.map (m*·)) ∧ sumL (R.map (m*·))=m*sumL R := by
    induction R with
    | nil => exact ⟨True.intro,rfl⟩
    | cons a t ih =>
      obtain ⟨pt,st⟩ := ih p.2
      exact ⟨⟨Nat.mul_pos hm p.1,pt⟩,(congrArg (m*a+·) st).trans (Nat.mul_add _ _ _).symm⟩
  obtain ⟨p,e⟩ := scale R pos
  exact mean_map (outer m) (fun Z => tag q Z R)
    (mean_transfer (h _ p (e.trans (congrArg (m*·) eq)) (by rw [map_len];exact fit_lift len hm))
      (fun Z => tag_outer Z m q R))

theorem norm_average (hn : 0<n) (h : Tests n X Ys) (k : Nat) :
    Tests n (norm n k X) (Ys.map (norm n k)) := by
  intro R p e len
  have v := fun Y => (norm_equiv n k Y _ p e).symm
  exact mean_map (norm n k) (fun Z => tag n Z R) (mean_transfer (h _ p e len) v)

theorem norm_first (hn : 0<n) (h : Tests n X Ys) (odd : G n X k ≠ empty)
    (low : ∀ i, i<k → ¬ G n X i≠empty) :
    ∀ a, U n (norm n k X) (Ys.map (norm n k)) a → k<a := by
  intro i u
  cases Nat.lt_trichotomy k i with
  | inl e => exact e
  | inr e =>
    apply False.elim
    cases e with
    | inl e =>
      subst i
      obtain ⟨V,hv,no⟩ := u
      obtain ⟨Y,hy,rfl⟩ := mem_map _ _ hv
      have oy : G n Y k ≠ empty := by
        cases size_cases _ _ (size_rigid hn h hy k) with
        | inl p => exact fun r => odd ((congrArg sg p).symm.trans r)
        | inr p =>
          unfold G
          rw [p,sg_flip]
          exact flip_nonzero odd
      exact no ((norm_at hn oy).trans (norm_at hn odd).symm)
    | inr e => exact low i e (fun z => U_odd hn (norm_average hn h k) u (norm_even hn X k i z))

def Rigid (n : Nat) := ∀ X Ys, Tests n X Ys → ∀ Y, Y ∈ Ys → EquivAt n X Y

theorem normalized_case (ih : ∀ q, q<n → Rigid q) (hn : 0<n) (h : Tests n X Ys)
    (odd : G n X k≠empty) (first : ∀ a, U n X Ys a → k<a)
    (hy : Y ∈ Ys) : EquivAt n X Y := by
  intro R p e
  cases Nat.decEq (tag n Y R) (tag n X R) with
  | isTrue eq => exact eq
  | isFalse bad =>
    apply False.elim
    refine branch (P:=∃ i, U n X Ys i) ?_ ?_
    · rintro ⟨a,u⟩
      apply t0_not_dvd_k hn h odd first u
      intro t tp tn v com gen km
      apply descent (start_level hn h odd tp tn v com gen km)
      rintro m big mn ⟨q,rfl⟩ common per
      have mp : 0<m := Nat.lt_trans (Nat.succ_pos 0) big
      have hq := ih q (smaller hn rfl big) _ _ (outer_average h mp (npos_of_mul_pos_right hn)) _ (map_mem Ys (outer m) hy)
      exact bad (outer_congr mp X X Y (inner_of mp mn per common (.head _))
        (inner_of mp mn per common (.tail X hy)) hq _ p e)
    · intro no
      exact bad (tag_fix hn (fun i => fixed_of (fun u => no ⟨i,u⟩) hy) _ p e)

theorem relative_rigidity (n : Nat) : Rigid n := by
  induction n using nat_strong with
  | h n ih =>
    intro X Ys h Y hy R p e
    cases R with
    | nil => rfl
    | cons a R =>
      have hn := (show 0<n from e ▸ sum_pos_head p)
      cases Nat.decEq (tag n Y (a::R)) (tag n X (a::R)) with
      | isTrue eq => exact eq
      | isFalse bad =>
        apply False.elim
        refine branch (P:=∃ i, G n X i ≠ empty) ?_ ?_
        · rintro ⟨i,oi⟩
          refine least0 (fun j => G n X j≠empty) i oi ?_
          intro k _ odd low
          have v := norm_at hn odd
          have o : G n (norm n k X) k≠empty := by
            change sg (H n (norm n k X) k)≠empty
            rw [v];decide
          have q := normalized_case ih hn (norm_average hn h k) o (norm_first hn h odd low)
            (map_mem Ys (norm n k) hy) _ p e
          exact bad ((norm_equiv n k Y _ p e).symm.trans (q.trans (norm_equiv n k X _ p e)))
        · intro no
          apply bad
          apply tag_fix hn _ _ p e
          intro i
          cases bpDec (G n X i) empty with
          | isTrue ev => exact fixed_even hn h hy ev
          | isFalse u => exact False.elim (no ⟨i,u⟩)
end RibbonSharp
