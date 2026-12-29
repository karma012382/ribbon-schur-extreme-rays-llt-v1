import RibbonSharp.Erase
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSharp
open RibbonSchur RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n k m s a b j L md x y z z' i q : Nat} {X Y : Cut} {p : Nat → Nat} {N : Nat → Bool}

-- p 0 | p 1 | ... | p L | p (L+1)=n, with the inequalities that say: no two
-- consecutive doublings, no doubling after p 0=4, and at least three steps at the top.
structure Line (p : Nat → Nat) (L n : Nat) : Prop where
  four : 4≤p 0
  step : ∀ k, k≤L → p k ∣ p (k+1)
  grow : ∀ k, k≤L → 2*p k≤p (k+1)
  last : 3*p L≤p (L+1)
  top : p (L+1)=n
  inner : ∀ k, k<L → 2*p k+p (k+1)<p (k+2)
  first : p 0+4<p 1

theorem dec_iff {P Q : Prop} [d : Decidable P] [e : Decidable Q] (h : P ↔ Q) : decide P=decide Q := by
  cases d with
  | isTrue p => cases e with
    | isTrue _ => rfl
    | isFalse q => exact False.elim (q (h.mp p))
  | isFalse p => cases e with
    | isTrue q => exact False.elim (p (h.mpr q))
    | isFalse _ => rfl

-- x = a or x = -a modulo md
def near (md a x : Nat) : Bool := decide (x%md=a) || decide (x%md+a=md)

def scan {α : Type} (p : Nat → Nat) (on : Nat → Nat → α) (off : Nat → α) : Nat → Nat → α
  | 0, x => off x
  | k+1, x => if x%p k=0 then on k x else scan p on off k x

def outside (p : Nat → Nat) (x : Nat) : Bool := decide (x%p 0=1) || near (p 1) 2 x

-- The two words of the unit difference: they differ only in z=p L or z=n-p L.
def word (p : Nat → Nat) (L z : Nat) : Cut :=
  scan p (fun k x => if k=L then decide (x=z) else near (p (k+2)) (p k) x) (outside p) (L+1)
def colour (p : Nat → Nat) (L : Nat) : Nat → Nat :=
  scan p (fun k _ => k) (fun x => if x%p 0=1 then L+2 else L+1) (L+1)

-- x lies on the grid of p k but not on the next one
def At (p : Nat → Nat) (L k x : Nat) := k≤L ∧ p k ∣ x ∧ (k<L → ¬p (k+1) ∣ x)

section
variable (h : Line p L n)
include h

theorem line_up (l : i≤j) (r : j≤L+1) : p i ∣ p j := by
  induction l with
  | refl => exact ndvd_refl _
  | @step j l ih =>
    exact ndvd_trans (ih (Nat.le_trans (Nat.le_succ _) r)) (h.step j (Nat.le_of_succ_le_succ r))

theorem line_le (l : i≤j) (r : j≤L+1) : p i≤p j := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step j l ih =>
    refine Nat.le_trans (ih (Nat.le_trans (Nat.le_succ _) r)) (Nat.le_trans ?_ (h.grow j (Nat.le_of_succ_le_succ r)))
    rw [Nat.succ_mul,Nat.one_mul]
    exact Nat.le_add_left _ _

theorem line_four (l : k≤L+1) : 4≤p k := Nat.le_trans h.four (line_le h (Nat.zero_le _) l)
theorem line_pos (l : k≤L+1) : 0<p k := Nat.lt_of_lt_of_le (Nat.succ_pos 3) (line_four h l)

theorem scan_up {α : Type} (on : Nat → Nat → α) (off : Nat → α) (u : At p L k x) (j : Nat)
    (l : k<j) (r : j≤L+1) : scan p on off j x=on k x := by
  induction l with
  | refl => exact ite_eq_left ((rem0 (line_pos h (Nat.le_trans u.1 (Nat.le_succ _)))).mpr u.2.1)
  | @step j l ih =>
    have jl : j≤L := Nat.le_of_succ_le_succ r
    have no : ¬p j ∣ x := fun v =>
      u.2.2 (Nat.lt_of_lt_of_le l jl) (ndvd_trans (line_up h l (Nat.le_trans jl (Nat.le_succ _))) v)
    exact (ite_eq_right (fun e => no ((rem0 (line_pos h (Nat.le_trans jl (Nat.le_succ _)))).mp e))).trans
      (ih (Nat.le_trans (Nat.le_succ _) r))

theorem scan_at {α : Type} (on : Nat → Nat → α) (off : Nat → α) (u : At p L k x) :
    scan p on off (L+1) x=on k x := scan_up h on off u _ (Nat.lt_succ_of_le u.1) (Nat.le_refl _)

theorem scan_off {α : Type} (on : Nat → Nat → α) (off : Nat → α) (u : ¬p 0 ∣ x) (j : Nat)
    (r : j≤L+1) : scan p on off j x=off x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have t := Nat.le_trans (Nat.le_succ j) r
    exact (ite_eq_right (fun e => u (ndvd_trans (line_up h (Nat.zero_le _) t)
      ((rem0 (line_pos h t)).mp e)))).trans (ih t)

theorem locate (x : Nat) : ¬p 0 ∣ x ∨ ∃ k, At p L k x := by
  have go (j : Nat) (r : j≤L+1) (no : j≤L → ¬p j ∣ x) : ¬p 0 ∣ x ∨ ∃ k, At p L k x := by
    induction j with
    | zero => exact .inl (no (Nat.zero_le _))
    | succ j ih =>
      have t : j≤L := Nat.le_of_succ_le_succ r
      cases Nat.decEq (x%p j) 0 with
      | isTrue e => exact .inr ⟨j,t,(rem0 (line_pos h (Nat.le_trans t (Nat.le_succ _)))).mp e,fun l => no l⟩
      | isFalse e =>
        exact ih (Nat.le_trans t (Nat.le_succ _))
          (fun _ v => e ((rem0 (line_pos h (Nat.le_trans t (Nat.le_succ _)))).mpr v))
  exact go (L+1) (Nat.le_refl _) (fun l => False.elim (Nat.not_succ_le_self _ l))

theorem at_reflect (e : x+y=n) (u : At p L k x) : At p L k y := by
  have dn {j : Nat} (l : j≤L+1) : p j ∣ n := h.top ▸ line_up h l (Nat.le_refl _)
  refine ⟨u.1,ndvd_add_cancel u.2.1 (e ▸ dn (Nat.le_trans u.1 (Nat.le_succ _))),?_⟩
  intro l v
  exact u.2.2 l (ndvd_add_cancel v (by rw [Nat.add_comm y x,e]; exact dn (Nat.succ_le_succ u.1)))

-- residues modulo p (k+1) decide the layers below k+1
theorem at_mod (l : j≤k) (kl : k<L+1) (e : x%p (k+1)=y%p (k+1)) (u : At p L j x) :
    At p L j y := by
  have go {i : Nat} (r : i≤k+1) (v : p i ∣ x) : p i ∣ y := by
    have ip := line_pos h (Nat.le_trans r kl)
    exact (rem0 ip).mp ((lift_mod ip (line_pos h kl) (line_up h r kl) e).symm.trans ((rem0 ip).mpr v))
  have back {i : Nat} (r : i≤k+1) (v : p i ∣ y) : p i ∣ x := by
    have ip := line_pos h (Nat.le_trans r kl)
    exact (rem0 ip).mp ((lift_mod ip (line_pos h kl) (line_up h r kl) e).trans ((rem0 ip).mpr v))
  exact ⟨u.1,go (Nat.le_trans l (Nat.le_succ _)) u.2.1,fun r v => u.2.2 r (back (Nat.succ_le_succ l) v)⟩
end

theorem mirror (hm : 0<md) (d : md ∣ x+y) (e : x%md=a) (pa : 0<a) : y%md+a=md := by
  have l : a<md := e ▸ Nat.mod_lt x hm
  rw [rem_inv hm d]
  unfold bar
  rw [e,small (sub_lt0 pa (Nat.le_of_lt l)),nsub_add_cancel (Nat.le_of_lt l)]

theorem mirror_back (hm : 0<md) (d : md ∣ x+y) (e : y%md+a=md) (l : a<md) : x%md=a := by
  have q : 0<y%md := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.zero_add] at e
    exact Nat.ne_of_lt l e
  have v := mirror hm (by rw [Nat.add_comm]; exact d) (Eq.refl (y%md)) q
  exact nadd_right_cancel (v.trans ((Nat.add_comm _ _).trans e).symm)

theorem near_reflect (hm : 0<md) (d : md ∣ x+y) (pa : 0<a) (l : a<md) : near md a x=near md a y := by
  unfold near
  rw [dec_iff (P:=x%md=a) (Q:=y%md+a=md) ⟨fun e => mirror hm d e pa,fun e => mirror_back hm d e l⟩,
    dec_iff (P:=x%md+a=md) (Q:=y%md=a) ⟨fun e => mirror_back hm (by rw [Nat.add_comm]; exact d) e l,
      fun e => mirror hm (by rw [Nat.add_comm]; exact d) e pa⟩]
  cases decide (y%md+a=md) <;> cases decide (y%md=a) <;> rfl

theorem near_mod (e : x%md=y%md) : near md a x=near md a y := by unfold near; rw [e]

theorem near_true (e : x%md=a) : near md a x=true := by
  unfold near; rw [decide_eq_true e]; rfl
theorem near_true' (e : x%md+a=md) : near md a x=true := by
  unfold near; rw [decide_eq_true e]; cases decide (x%md=a) <;> rfl
theorem near_false (e : x%md≠a) (f : x%md+a≠md) : near md a x=false := by
  unfold near; rw [decide_eq_false e,decide_eq_false f]; rfl

section
variable (h : Line p L n)
include h

theorem word_low (u : At p L k x) (l : k<L) : word p L z x=near (p (k+2)) (p k) x :=
  (scan_at h _ _ u).trans (ite_eq_right (Nat.ne_of_lt l))
theorem word_top (u : p L ∣ x) : word p L z x=decide (x=z) :=
  (scan_at h _ _ (k:=L) ⟨Nat.le_refl _,u,fun l => False.elim (Nat.lt_irrefl _ l)⟩).trans (ite_eq_left rfl)
theorem word_off (u : ¬p 0 ∣ x) : word p L z x=outside p x := scan_off h _ _ u _ (Nat.le_refl _)
theorem colour_at (u : At p L k x) : colour p L x=k := scan_at h _ _ u
theorem colour_off (u : ¬p 0 ∣ x) : colour p L x=if x%p 0=1 then L+2 else L+1 :=
  scan_off h _ _ u _ (Nat.le_refl _)

theorem line_lt (l : k≤L) : p k<p (k+1) := by
  have v := h.grow k l
  rw [Nat.succ_mul,Nat.one_mul] at v
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (line_pos h (Nat.le_trans l (Nat.le_succ _)))) v

theorem layer_lt (l : k<L) : p k<p (k+2) :=
  Nat.lt_trans (line_lt h (Nat.le_of_lt l)) (line_lt h l)

theorem dvd_top (l : j≤L+1) : p j ∣ n := h.top ▸ line_up h l (Nat.le_refl _)

-- On the grid of p 0 the second word is the reflection of the first.
theorem word_reflect (e : x+y=n) (f : z+z'=n) (d : p 0 ∣ x) : word p L z x=word p L z' y := by
  cases locate h x with
  | inl no => exact False.elim (no d)
  | inr u =>
    obtain ⟨k,u⟩ := u
    have v := at_reflect h e u
    cases Nat.lt_or_eq_of_le u.1 with
    | inl l =>
      rw [word_low h u l,word_low h v l]
      exact near_reflect (line_pos h (Nat.succ_le_succ l)) (e ▸ dvd_top h (Nat.succ_le_succ l))
        (line_pos h (Nat.le_trans u.1 (Nat.le_succ _))) (layer_lt h l)
    | inr l =>
      subst l
      rw [word_top h u.2.1,word_top h v.2.1]
      apply dec_iff
      constructor
      · intro r; rw [r] at e; exact cancel (e.trans f.symm)
      · intro r; rw [r] at e; exact nadd_right_cancel (e.trans f.symm)

theorem colour_reflect (e : x+y=n) (d : p 0 ∣ x) : colour p L x=colour p L y := by
  cases locate h x with
  | inl no => exact False.elim (no d)
  | inr u => obtain ⟨k,u⟩ := u; rw [colour_at h u,colour_at h (at_reflect h e u)]

theorem colour_mod (kl : k<L+1) (e : x%p (k+1)=y%p (k+1)) (no : ¬p (k+1) ∣ x) :
    colour p L x=colour p L y := by
  have q := lift_mod (line_pos h (Nat.zero_le _)) (line_pos h kl) (line_up h (Nat.zero_le _) kl) e
  cases locate h x with
  | inl u =>
    have v := off_mod (line_pos h (Nat.zero_le _)) u q
    rw [colour_off h u,colour_off h v,q]
  | inr u =>
    obtain ⟨j,u⟩ := u
    have l : j≤k := Nat.le_of_not_lt (fun l => no (ndvd_trans (line_up h l (Nat.le_trans u.1 (Nat.le_succ _))) u.2.1))
    rw [colour_at h u,colour_at h (at_mod h l kl e u)]

omit h in
theorem rub_at (N : Nat → Bool) (c : colour p L x=colour p L y) (f : N (colour p L x)=false → X x=Y y) :
    rub (colour p L) N X x=rub (colour p L) N Y y := by
  unfold rub
  rw [← c]
  cases e : N (colour p L x) with
  | true => rfl
  | false => exact f e

-- A colour k<L is removed: everything off the grid of p (k+1) is periodic.
theorem inner_layer (l : k<L) (r : N k=true) (z z' : Nat) :
    Inner n (p (k+1)) (rub (colour p L) N (word p L z)) (rub (colour p L) N (word p L z')) := by
  intro i _ _ no
  have kl : k<L+1 := Nat.lt_succ_of_lt l
  have mp := line_pos h (k:=k+1) kl
  have e : i%p (k+1)=(i%p (k+1))%p (k+1) := (small (Nat.mod_lt i mp)).symm
  apply rub_at N (colour_mod h kl e no)
  intro keep
  have q {j : Nat} (v : j≤k+1) : i%p j=(i%p (k+1))%p j :=
    lift_mod (line_pos h (Nat.le_trans v kl)) mp (line_up h v kl) e
  cases locate h i with
  | inl u =>
    rw [word_off h u,word_off h (off_mod (line_pos h (Nat.zero_le _)) u (q (Nat.zero_le _)))]
    unfold outside
    rw [q (Nat.zero_le _),near_mod (q (Nat.succ_le_succ (Nat.zero_le k)))]
  | inr u =>
    obtain ⟨j,u⟩ := u
    have jk : j≤k := Nat.le_of_not_lt (fun v => no (ndvd_trans (line_up h v (Nat.le_trans u.1 (Nat.le_succ _))) u.2.1))
    rw [colour_at h u] at keep
    cases Nat.lt_or_eq_of_le jk with
    | inr v => rw [v,r] at keep; cases keep
    | inl v =>
      have jl := Nat.lt_trans v l
      rw [word_low h u jl,word_low h (at_mod h jk kl e u) jl]
      exact near_mod (q (Nat.succ_le_succ v))

-- The undirected colour off the grid of p 0 is removed.
theorem inner_plain (r : N (L+1)=true) (z z' : Nat) :
    Inner n (p 0) (rub (colour p L) N (word p L z)) (rub (colour p L) N (word p L z')) := by
  intro i _ _ no
  have mp := line_pos h (k:=0) (Nat.zero_le _)
  have e : i%p 0=(i%p 0)%p 0 := (small (Nat.mod_lt i mp)).symm
  have no' := off_mod mp no e
  apply rub_at N (by rw [colour_off h no,colour_off h no',← e])
  intro keep
  rw [colour_off h no] at keep
  rw [word_off h no,word_off h no']
  cases Nat.decEq (i%p 0) 1 with
  | isTrue u =>
    unfold outside
    rw [← e,decide_eq_true u]
    rfl
  | isFalse u => rw [ite_eq_right u,r] at keep; cases keep
end
end RibbonSharp
