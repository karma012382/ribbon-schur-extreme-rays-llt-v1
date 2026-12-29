import RibbonSharp.Word
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSharp
open RibbonSchur RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n k m s a b j L md x y z z' i q : Nat} {X Y A B : Cut} {R : Parts} {p : Nat → Nat} {N : Nat → Bool}

theorem tag_inside (hn : 0<n) (e : ∀ i, 0<i → i<n → Y i=X i) : EquivAt n X Y := by
  apply tag_fix hn
  intro i
  unfold H row
  cases Nat.eq_zero_or_pos (i%n) with
  | inl u => rw [ite_eq_left u,ite_eq_left u]
  | inr u =>
    have l := Nat.mod_lt i hn
    rw [ite_eq_right (Nat.ne_of_gt u),ite_eq_right (Nat.ne_of_gt u),e _ u l,
      e (bar n i) (sub_pos0 l) (sub_lt0 u (Nat.le_of_lt l))]

-- A reflected copy has the same counts.
theorem tag_reflect (hn : 0<n) (e : ∀ x y, x+y=n → 0<x → 0<y → B x=A y) : EquivAt n A B := by
  intro R pos eq
  have v : EquivAt n (rev n A) B := tag_inside hn (fun i pi l =>
    e i (n-i) (nadd_sub_of_le (Nat.le_of_lt l)) pi (sub_pos0 l))
  exact (v R pos eq).trans (tag_rev n A R eq)

-- Reverse the order of the blocks between visits to mZ, keep each block.
theorem block_reflect (hm : 0<m) (hq : 0<q) (ia : Inner (m*q) m A A) (ib : Inner (m*q) m A B)
    (e : ∀ x y, x+y=m*q → m ∣ x → B x=A y) : EquivAt (m*q) A B := by
  apply outer_congr hm A A B ia ib
  apply tag_reflect hq
  intro x y r _ _
  exact e _ _ (by rw [← Nat.mul_add,r]) (ndvd_mul_right _ _)

section
variable (h : Line p L n)
include h

theorem line_n : 0<n := h.top ▸ line_pos h (Nat.le_refl _)

theorem grid_reflect (N : Nat → Bool) (f : z+z'=n) (e : x+y=n) (d : p 0 ∣ x) :
    rub (colour p L) N (word p L z') x=rub (colour p L) N (word p L z) y := by
  apply rub_at N (colour_reflect h e d)
  intro _
  exact word_reflect h e ((Nat.add_comm _ _).trans f) d

-- One of the L lower colours or the undirected outer colour is removed.
theorem same_block (g : m=p k) (l : k≤L) (N : Nat → Bool) (f : z+z'=n)
    (u : ∀ z z', Inner n m (rub (colour p L) N (word p L z)) (rub (colour p L) N (word p L z'))) :
    EquivAt n (rub (colour p L) N (word p L z)) (rub (colour p L) N (word p L z')) := by
  subst m
  have l' := Nat.le_trans l (Nat.le_succ L)
  obtain ⟨q,e⟩ := dvd_top h l'
  have hq : 0<q := npos_of_mul_pos_right (e ▸ line_n h)
  have key : ∀ x y, x+y=p k*q → p k ∣ x → _ := fun x y r d =>
    grid_reflect h N f (r.trans e.symm) (ndvd_trans (line_up h (Nat.zero_le k) l') d)
  have ia := u z z
  have ib := u z z'
  rw [e] at ia ib ⊢
  exact block_reflect (line_pos h l') hq ia ib key

-- Off the grid the residue p 0 - 1 is never cut.
theorem outside_minus (e : x%p 0+1=p 0) : outside p x=false := by
  have f := h.four
  have hp := line_pos h (k:=0) (Nat.zero_le _)
  have dv := line_up h (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le L))
  have up {c : Nat} (l : c<4) : c<p 0 := Nat.lt_of_lt_of_le l f
  unfold outside
  rw [decide_eq_false (fun u => by
    rw [u] at e; exact Nat.ne_of_lt (up (Nat.lt_succ_of_lt (Nat.lt_succ_self 2))) e),near_false]
  · rfl
  · intro u
    have v : x%p 0=2 := by
      rw [← rem_finer hp (line_pos h (Nat.succ_le_succ (Nat.zero_le L))) dv x,u,small (up (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)))]
    rw [v] at e
    exact Nat.ne_of_lt (up (Nat.lt_succ_self 3)) e
  · intro u
    have d : p 0 ∣ x+2 := by
      apply (rem0 hp).mp
      have w : (x+2)%p 1=0 := by
        rw [rem_sum (line_pos h (Nat.succ_le_succ (Nat.zero_le L))) x 2,
          small (a:=2) (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)) (line_four h (Nat.succ_le_succ (Nat.zero_le L)))),u]
        exact (rem0 (line_pos h (Nat.succ_le_succ (Nat.zero_le L)))).mpr (ndvd_refl _)
      exact (rem0 hp).mpr (ndvd_trans dv ((rem0 (line_pos h (Nat.succ_le_succ (Nat.zero_le L)))).mp w))
    have w := mirror hp d (Eq.refl (x%p 0)) (Nat.pos_of_ne_zero (fun z => by
      rw [z] at e; exact Nat.ne_of_lt (up (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)))) e))
    rw [small (a:=2) (up (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)))] at w
    exact Nat.ne_of_gt (Nat.lt_succ_self 1) (nadd_right_cancel (w.trans (e.symm.trans (Nat.add_comm _ _))))

theorem outside_reflect (e : x+y=n) (u : x%p 0≠1) (v : y%p 0≠1) :
    outside p x=outside p y := by
  have l1 : 1≤L+1 := Nat.succ_le_succ (Nat.zero_le L)
  unfold outside
  rw [decide_eq_false u,decide_eq_false v,near_reflect (line_pos h l1) (e ▸ dvd_top h l1) (Nat.succ_pos _)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)) (line_four h l1))]

-- The directed outer colour is removed: the whole word is reflected.
theorem same_whole (N : Nat → Bool) (f : z+z'=n) (r : N (L+2)=true) :
    EquivAt n (rub (colour p L) N (word p L z)) (rub (colour p L) N (word p L z')) := by
  apply tag_reflect (line_n h)
  intro x y e px py
  have hp := line_pos h (k:=0) (Nat.zero_le _)
  have tn : p 0 ∣ n := dvd_top h (Nat.zero_le _)
  cases Nat.decEq (x%p 0) 0 with
  | isTrue d => exact grid_reflect h N f e ((rem0 hp).mp d)
  | isFalse d =>
    have nx : ¬p 0 ∣ x := fun v => d ((rem0 hp).mpr v)
    have ny : ¬p 0 ∣ y := fun v => nx (ndvd_add_cancel v (by rw [Nat.add_comm y x,e]; exact tn))
    have turn {u v : Nat} (g : u+v=n) (w : u%p 0=1) : v%p 0+1=p 0 := mirror hp (g ▸ tn) w (Nat.succ_pos 0)
    unfold rub
    rw [colour_off h nx,colour_off h ny,word_off h nx,word_off h ny]
    cases Nat.decEq (x%p 0) 1 with
    | isTrue a =>
      rw [ite_eq_left a,r,outside_minus h (turn e a)]
      cases N (if y%p 0=1 then L+2 else L+1) <;> rfl
    | isFalse a =>
      cases Nat.decEq (y%p 0) 1 with
      | isTrue b =>
        rw [ite_eq_left b,r,outside_minus h (turn ((Nat.add_comm _ _).trans e) b)]
        cases N (if x%p 0=1 then L+2 else L+1) <;> rfl
      | isFalse b => rw [ite_eq_right a,ite_eq_right b,outside_reflect h e a b]

-- The top colour is removed: the words coincide.
theorem same_top (N : Nat → Bool) (r : N L=true) (x : Nat) :
    rub (colour p L) N (word p L z') x=rub (colour p L) N (word p L z) x := by
  apply rub_at N rfl
  intro keep
  cases locate h x with
  | inl u => rw [word_off h u,word_off h u]
  | inr u =>
    obtain ⟨k,u⟩ := u
    cases Nat.lt_or_eq_of_le u.1 with
    | inl l => rw [word_low h u l,word_low h u l]
    | inr l => rw [colour_at h u,l,r] at keep; cases keep

theorem same_removed (N : Nat → Bool) (f : z+z'=n) (u : ∃ j, j<L+3 ∧ N j=true) :
    EquivAt n (rub (colour p L) N (word p L z)) (rub (colour p L) N (word p L z')) := by
  obtain ⟨j,l,r⟩ := u
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with
  | inr e => rw [e] at r; exact same_whole h N f r
  | inl l =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with
    | inr e => rw [e] at r; exact same_block h rfl (Nat.zero_le _) N f (inner_plain h r)
    | inl l =>
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with
      | inr e => rw [e] at r; exact fun R _ _ => tag_same n (same_top h N r) R
      | inl l => exact same_block h rfl l N f (inner_layer h l r)

-- The two words agree on every count of at most L+3 parts.
theorem pair_low (f : z+z'=n) (R : Parts) (pos : AllPos R) (e : sumL R=n) (l : R.length≤L+3) :
    count (word p L z) R=count (word p L z') R := by
  have v := short_equal n R (L+3) (c:=colour p L) (word p L z) (word p L z') l (Nat.succ_pos _)
    (fun N u => (same_removed h N f u R pos e).symm)
  rw [tag_eq_count,tag_eq_count] at v
  exact Nat.eq_of_mul_eq_mul_left (mult_pos _) v
end
end RibbonSharp
