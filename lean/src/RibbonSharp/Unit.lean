import RibbonSharp.Pair
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSharp
open RibbonSchur RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n k m s s' a b g g' j L md x y z z' i q u : Nat} {X Y : Cut} {A B M R w v : Parts} {p : Nat → Nat}

-- Proper partial sums of a word, read from the left.
inductive Pre : Parts → Nat → Prop
  | here (x y : Nat) (t : Parts) : Pre (x::y::t) x
  | there {x y : Nat} {t : Parts} {i : Nat} : Pre (y::t) i → Pre (x::y::t) (x+i)

theorem valid_pre (h : ∀ i, Pre v i → X (s+i)=Y (s'+i)) : valid X s v=valid Y s' v := by
  induction v generalizing s s' with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t =>
      rw [valid,valid,h x (.here _ _ _)]
      apply congrArg (bit (Y (s'+x))*·)
      apply ih
      intro i u
      rw [Nat.add_assoc,Nat.add_assoc]
      exact h _ (.there u)

theorem pre_insert (A : Parts) (x : Nat) (y : Nat) (B : Parts) (h : Pre ((x::A)++a::y::B) i) :
    ∃ j, Pre ((x::A)++y::B) j ∧ (i=j ∨ i=a+j) := by
  induction A generalizing x i with
  | nil =>
    cases h with
    | here => exact ⟨_,.here _ _ _,.inl rfl⟩
    | there h =>
      cases h with
      | here => exact ⟨_,.here _ _ _,.inr (Nat.add_comm _ _)⟩
      | there h => exact ⟨_,.there h,.inr (Nat.add_left_comm _ _ _)⟩
  | cons x' A ih =>
    cases h with
    | here => exact ⟨_,.here _ _ _,.inl rfl⟩
    | there h =>
      obtain ⟨j,r,e⟩ := ih x' h
      refine ⟨_,.there r,?_⟩
      cases e with
      | inl e => exact .inl (congrArg (_+·) e)
      | inr e => exact .inr (by rw [e]; exact Nat.add_left_comm _ _ _)

theorem hit_le (h : Hit R i) : i≤sumL R := by
  induction h with
  | first => exact Nat.le_add_right _ _
  | skip _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | take _ _ ih => exact Nat.add_le_add_left ih _

theorem pre_hit (pos : AllPos w) (h : Pre w i) : Hit w i ∧ i<sumL w := by
  induction h with
  | here x y t => exact ⟨.first _ _,Nat.lt_add_of_pos_right (sum_pos_head pos.2)⟩
  | there _ ih =>
    obtain ⟨u,l⟩ := ih pos.2
    exact ⟨.take _ u,Nat.add_lt_add_left l _⟩

-- No proper nonempty subsum lies on gZ.
def Free (g : Nat) (R : Parts) := ∀ i, Hit R i → i<sumL R → ¬g ∣ i

theorem free_perm (e : M.Perm w) (f : Free g M) : Free g w := fun i h l =>
  f i (hit_perm e.symm i h) (sum_perm e ▸ l)

theorem free_pre (pos : AllPos w) (f : Free g w) (h : Pre w i) : ¬g ∣ i :=
  let ⟨u,l⟩ := pre_hit pos h
  f i u l

theorem free_cons (f : Free g M) (d : g ∣ g') (ga : g ∣ a) (na : ¬g' ∣ a) (ns : ¬g' ∣ sumL M) :
    Free g' (a::M) := by
  intro i h l dv
  cases h with
  | first => exact na dv
  | skip _ h =>
    cases Nat.lt_or_eq_of_le (hit_le h) with
    | inl r => exact f _ h r (ndvd_trans d dv)
    | inr r => rw [r] at dv; exact ns dv
  | take _ h => exact f _ h (Nat.lt_of_add_lt_add_left l) (ndvd_add_cancel ga (ndvd_trans d dv))

theorem ins_tail (w : Parts) (f h : Parts → Nat)
    (e : ∀ A y B, w=A++y::B → f (A++a::y::B)=h (A++a::y::B)) :
    ins a w f+h (w++[a])=ins a w h+f (w++[a]) := by
  induction w generalizing f h with
  | nil => exact Nat.add_comm _ _
  | cons x t ih =>
    have v := ih (fun w => f (x::w)) (fun w => h (x::w)) (fun A y B r => e (x::A) y B (congrArg (x::·) r))
    have e0 : f (a::x::t)=h (a::x::t) := e [] x t rfl
    change f (a::x::t)+ins a t (fun w => f (x::w))+h (x::(t++[a]))=
      h (a::x::t)+ins a t (fun w => h (x::w))+f (x::(t++[a]))
    rw [e0,Nat.add_assoc,v,Nat.add_assoc]

theorem ins_ends (x : Nat) (t : Parts) (f h : Parts → Nat)
    (e : ∀ x' A y B, x::t=(x'::A)++y::B → f ((x'::A)++a::y::B)=h ((x'::A)++a::y::B)) :
    ins a (x::t) f+(h (a::x::t)+h (x::t++[a]))=ins a (x::t) h+(f (a::x::t)+f (x::t++[a])) := by
  have v := ins_tail (a:=a) t (fun w => f (x::w)) (fun w => h (x::w))
    (fun A y B r => e x A y B (congrArg (x::·) r))
  change (f (a::x::t)+ins a t (fun w => f (x::w)))+(h (a::x::t)+h (x::(t++[a])))=
    (h (a::x::t)+ins a t (fun w => h (x::w)))+(f (a::x::t)+f (x::(t++[a])))
  rw [quad,v,Nat.add_comm (f (a::x::t)),quad]

theorem walk_valid (X : Cut) (s x : Nat) (t : Parts) :
    walk X s (x::t)=valid X s (x::t)*bit (X (s+sumL (x::t))) := by
  induction t generalizing s x with
  | nil => exact Nat.mul_comm _ _
  | cons y t ih =>
    rw [walk,ih,valid,mulAssoc]
    change _=_*(_*bit (X (s+(x+sumL (y::t)))))
    rw [Nat.add_assoc]

-- Insert the part a, a multiple of g, into words whose proper sums avoid gZ.
-- Off gZ the two sides see the same cuts, so only the two end places matter.
theorem insert_part (f : Free g M) (pos : AllPos M) (ne : 0<M.length) (ga : g ∣ a)
    (e : ∀ x, ¬g ∣ x → X (s+x)=Y (s'+x)) :
    orbit (a::M) (valid X s)+(bit (Y (s'+a))*orbit M (valid Y (s'+a))+orbit M (valid Y s')*bit (Y (s'+sumL M)))=
    orbit (a::M) (valid Y s')+(bit (X (s+a))*orbit M (valid X (s+a))+orbit M (valid X s)*bit (X (s+sumL M))) := by
  rw [← orbit_scale,← orbit_scale_r,← orbit_scale,← orbit_scale_r,← orbit_add,← orbit_add,orbit,orbit,
    ← orbit_add,← orbit_add]
  apply orbit_congr
  intro w r
  have pw := pos_perm r pos
  have fw := free_perm r f
  rw [sum_perm r]
  cases w with
  | nil => rw [length_perm r] at ne; exact False.elim (Nat.lt_irrefl _ ne)
  | cons x t =>
    have v := ins_ends (a:=a) x t (valid X s) (valid Y s') (by
      intro x' A y B h
      apply valid_pre
      intro i hi
      obtain ⟨j,hj,q⟩ := pre_insert A x' y B hi
      rw [← h] at hj
      have o := free_pre pw fw hj
      apply e
      cases q with
      | inl q => rw [q]; exact o
      | inr q => rw [q]; exact fun d => o (ndvd_add_cancel ga d))
    have last (Z : Cut) (c : Nat) : valid Z c ((x::t)++[a])=valid Z c (x::t)*bit (Z (c+sumL (x::t))) :=
      (valid_end _ _ _ _).trans (walk_valid _ _ _ _)
    rw [last,last] at v
    exact v

-- lambda = (p_{k-1},...,p_0,1,1,u)
def low (p : Nat → Nat) (u : Nat) : Nat → Parts
  | 0 => [1,1,u]
  | k+1 => p k::low p u k

theorem low_len (p : Nat → Nat) (u k : Nat) : (low p u k).length=k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

def total (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => p k+total p k

theorem low_sum (p : Nat → Nat) (u k : Nat) : sumL (low p u k)=total p k+(u+2) := by
  induction k with
  | zero =>
    change 1+(1+(u+0))=0+(u+2)
    rw [Nat.zero_add,Nat.add_zero,← Nat.add_assoc,Nat.add_comm]
  | succ k ih =>
    change p k+sumL (low p u k)=_
    rw [ih,total,Nat.add_assoc]

section
variable (h : Line p L n)
include h

theorem total_le (l : k≤L) : total p (k+1)+2≤2*p k := by
  induction k with
  | zero =>
    change p 0+0+2≤2*p 0
    rw [Nat.add_zero,Nat.succ_mul,Nat.one_mul]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ 2)) h.four) _
  | succ k ih =>
    have v := Nat.le_trans (ih (Nat.le_trans (Nat.le_succ _) l)) (h.grow k (Nat.le_trans (Nat.le_succ _) l))
    rw [total,Nat.add_assoc,Nat.succ_mul,Nat.one_mul]
    exact Nat.add_le_add_left v _

-- the remaining part u=t-2
theorem rest : ∃ u, 0<u ∧ total p (L+1)+(u+2)=n := by
  have a := total_le h (Nat.le_refl L)
  have b : 2*p L<n := by
    rw [← h.top]
    refine Nat.lt_of_lt_of_le ?_ h.last
    rw [Nat.succ_mul 2]
    exact Nat.lt_add_of_pos_right (line_pos h (Nat.le_succ _))
  obtain ⟨u,e⟩ := Nat.le.dest (Nat.le_of_lt (Nat.lt_of_le_of_lt a b))
  refine ⟨u,?_,by rw [Nat.add_comm u 2,← Nat.add_assoc]; exact e⟩
  apply Nat.pos_of_ne_zero
  intro z
  rw [z,Nat.add_zero] at e
  rw [e] at a
  exact Nat.not_lt_of_ge a b

variable (hu : total p (L+1)+(u+2)=n)
include hu

theorem low_div (l : k≤L+1) : p k ∣ sumL (low p u k) := by
  have go (d : Nat) : ∀ k, k+d=L+1 → p k ∣ sumL (low p u k) := by
    induction d with
    | zero =>
      intro k e
      rw [Nat.add_zero] at e
      rw [e,low_sum,hu,h.top]
      exact ndvd_refl _
    | succ d ih =>
      intro k e
      have v := ih (k+1) (by rw [Nat.add_assoc,Nat.add_comm 1 d]; exact e)
      have kl : k≤L := by
        apply Nat.le_of_succ_le_succ
        show k+1≤L+1
        rw [← e]
        exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le d)) k
      exact ndvd_add_cancel (ndvd_refl (p k)) (ndvd_trans (h.step k kl) v)
  obtain ⟨d,e⟩ := Nat.le.dest l
  exact go d k e

omit hu in
theorem not_below (l : k≤L) : ¬p (k+1) ∣ p k := fun v =>
  Nat.not_lt_of_ge (ndvd_le v (line_pos h (Nat.le_trans l (Nat.le_succ _)))) (line_lt h l)

theorem u_mod : p 0 ∣ 2+u := by
  have v := low_div h hu (k:=0) (Nat.zero_le _)
  rw [low_sum] at v
  change p 0 ∣ 0+(u+2) at v
  rw [Nat.zero_add,Nat.add_comm] at v
  exact v

omit hu in
theorem small_off (l : 0<a) (r : a<4) : ¬p 0 ∣ a := fun v =>
  Nat.not_lt_of_ge (ndvd_le v l) (Nat.lt_of_lt_of_le r h.four)

theorem low_free (l : k≤L+1) : Free (p k) (low p u k) := by
  induction k with
  | zero =>
    have d := u_mod h hu
    have one := small_off h (Nat.succ_pos 0) (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)))
    have two := small_off h (Nat.succ_pos 1) (Nat.lt_succ_of_lt (Nat.lt_succ_self 2))
    have ou : ¬p 0 ∣ u := fun v => two (ndvd_add_cancel v (by rw [Nat.add_comm]; exact d))
    have ov : ¬p 0 ∣ 1+u := fun v => one (ndvd_add_cancel v (by
      rw [Nat.add_comm (1+u) 1,← Nat.add_assoc]; exact d))
    intro i r lt
    change i<1+(1+(u+0)) at lt
    rw [Nat.add_zero,← Nat.add_assoc] at lt
    cases r with
    | first => exact one
    | skip _ r =>
      cases r with
      | first => exact one
      | skip _ r => cases r with
        | first => exact ou
        | skip _ r | take _ r => cases r
      | take _ r => cases r with
        | first => exact ov
        | skip _ r | take _ r => cases r
    | take _ r =>
      cases r with
      | first => exact two
      | skip _ r => cases r with
        | first => exact ov
        | skip _ r | take _ r => cases r
      | take _ r => cases r with
        | first => rw [← Nat.add_assoc] at lt; exact False.elim (Nat.lt_irrefl _ lt)
        | skip _ r | take _ r => cases r
  | succ k ih =>
    have kl := Nat.le_of_succ_le_succ l
    refine free_cons (ih (Nat.le_trans (Nat.le_succ _) l)) (h.step k kl) (ndvd_refl _) (not_below h kl) ?_
    intro v
    have w := low_div h hu l
    change p (k+1) ∣ p k+sumL (low p u k) at w
    rw [Nat.add_comm (p k)] at w
    exact not_below h kl (ndvd_add_cancel v w)

omit hu in
theorem low_pos (pu : 0<u) (l : k≤L+1) : AllPos (low p u k) := by
  induction k with
  | zero => exact ⟨Nat.succ_pos 0,Nat.succ_pos 0,pu,True.intro⟩
  | succ k ih => exact ⟨line_pos h (Nat.le_trans (Nat.le_succ _) l),ih (Nat.le_trans (Nat.le_succ _) l)⟩

omit hu in
-- Off the grid of p k both words are periodic modulo p (k+1).
theorem word_period (l : k≤L) (e : x%p (k+1)=y%p (k+1)) (no : ¬p k ∣ x) (z z' : Nat) :
    word p L z x=word p L z' y := by
  have kl := Nat.succ_le_succ l
  have q {j : Nat} (v : j≤k+1) : x%p j=y%p j :=
    lift_mod (line_pos h (Nat.le_trans v kl)) (line_pos h kl) (line_up h v kl) e
  cases locate h x with
  | inl r =>
    rw [word_off h r,word_off h (off_mod (line_pos h (Nat.zero_le _)) r (q (Nat.zero_le _)))]
    unfold outside
    rw [q (Nat.zero_le _),near_mod (q (Nat.succ_le_succ (Nat.zero_le k)))]
  | inr r =>
    obtain ⟨j,r⟩ := r
    have jk : j<k := Nat.lt_of_not_ge (fun v => no (ndvd_trans (line_up h v (Nat.le_trans r.1 (Nat.le_succ _))) r.2.1))
    have jl := Nat.lt_of_lt_of_le jk l
    rw [word_low h r jl,word_low h (at_mod h (Nat.le_of_lt jk) kl e r) jl]
    exact near_mod (q (Nat.succ_le_succ jk))

-- One step: append the part p k and pass from the starts 0, p k to 0, p (k+1).
theorem unit_step (l : k<L) (pu : 0<u) (z : Nat) :
    orbit (low p u (k+1)) (valid (word p L z) 0)+orbit (low p u k) (valid (word p L z) 0)=
    orbit (low p u (k+1)) (valid (word p L z) (p (k+1)))+orbit (low p u k) (valid (word p L z) (p k)) := by
  have kl := Nat.le_of_lt l
  have kl' := Nat.le_trans kl (Nat.le_succ L)
  have l2 : k+2≤L+1 := Nat.succ_le_succ l
  have hp := line_pos h (Nat.succ_le_succ kl)
  have hq := line_pos h l2
  have fr := low_free h hu kl'
  have pos := low_pos (p:=p) (u:=u) h pu kl'
  have per : ∀ x, ¬p k ∣ x → word p L z (0+x)=word p L z (p (k+1)+x) := fun x o => by
    rw [Nat.zero_add]
    exact word_period h kl (rem_add hp x (ndvd_refl _)).symm o z z
  have ap : At p L k (p k) := ⟨kl,ndvd_refl _,fun _ => not_below h kl⟩
  have aq : At p L k (p (k+1)+p k) := ⟨kl,ndvd_add (h.step k kl) (ndvd_refl _),
    fun _ v => not_below h kl (ndvd_add_cancel (ndvd_refl _) v)⟩
  have dv := low_div h hu (k:=k+2) l2
  change p (k+2) ∣ p (k+1)+(p k+sumL (low p u k)) at dv
  have d1 := low_div h hu (k:=k+1) (Nat.succ_le_succ kl)
  change p (k+1) ∣ p k+sumL (low p u k) at d1
  have ns : ¬p (k+1) ∣ sumL (low p u k) := fun v =>
    not_below h kl (ndvd_add_cancel v (by rw [Nat.add_comm (sumL _)]; exact d1))
  have aS : At p L k (sumL (low p u k)) := ⟨kl,low_div h hu kl',fun _ => ns⟩
  have aT : At p L k (p (k+1)+sumL (low p u k)) := ⟨kl,ndvd_add (h.step k kl) aS.2.1,
    fun _ v => ns (ndvd_add_cancel (ndvd_refl _) v)⟩
  have lt := h.inner k l
  have pk := line_pos h kl'
  have two : 2*p k=p k+p k := by rw [Nat.succ_mul,Nat.one_mul]
  have lt1 : p (k+1)+p k<p (k+2) := Nat.lt_of_le_of_lt (by
    rw [Nat.add_comm (2*p k),two]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _) lt
  have v1 : word p L z (0+p k)=true := by
    rw [Nat.zero_add,word_low h ap l]
    exact near_true (small (layer_lt h l))
  have v2 : word p L z (p (k+1)+p k)=false := by
    rw [word_low h aq l]
    apply near_false
    · rw [small lt1]
      exact Nat.ne_of_gt (Nat.lt_add_of_pos_left hp)
    · rw [small lt1,Nat.add_assoc,← two,Nat.add_comm]
      exact Nat.ne_of_lt lt
  -- sum + p k + p (k+1) = 0 modulo p (k+2)
  have dS : p (k+2) ∣ (p (k+1)+p k)+sumL (low p u k) := by rw [Nat.add_assoc]; exact dv
  have rS := mirror hq dS (small lt1) (Nat.add_pos_right _ pk)
  have v3 : word p L z (0+sumL (low p u k))=false := by
    rw [Nat.zero_add,word_low h aS l]
    apply near_false
    · intro e
      rw [e] at rS
      apply Nat.ne_of_lt lt
      rw [two,Nat.add_assoc,Nat.add_comm (p k) (p (k+1))]
      exact rS
    · intro e
      have w := cancel (rS.trans e.symm)
      exact Nat.ne_of_gt (Nat.lt_add_of_pos_left hp) w
  have v4 : word p L z (p (k+1)+sumL (low p u k))=true := by
    rw [word_low h aT l]
    apply near_true'
    refine mirror hq (x:=p k) ?_ (small (layer_lt h l)) pk
    rw [Nat.add_left_comm]; exact dv
  have key := insert_part (X:=word p L z) (Y:=word p L z) (s:=0) (s':=p (k+1)) (a:=p k) fr pos
    (by rw [low_len]; exact Nat.succ_pos _) (ndvd_refl _) per
  have same : orbit (low p u k) (valid (word p L z) (p (k+1)))=orbit (low p u k) (valid (word p L z) 0) := by
    apply orbit_congr
    intro w r
    exact (valid_pre (fun i hi => per i (free_pre (pos_perm r pos) (free_perm r fr) hi))).symm
  rw [v1,v2,v3,v4,same,Nat.zero_add] at key
  change _+(0*_+_*1)=_+(1*_+_*0) at key
  rw [Nat.zero_mul,Nat.zero_add,Nat.mul_one,Nat.one_mul,Nat.mul_zero,Nat.add_zero] at key
  exact key

omit h hu in
theorem six_words (f : Parts → Nat) : orbit [1,1,u] f=
    (f [1,1,u]+(f [1,1,u]+f [1,u,1]))+(f [1,u,1]+(f [u,1,1]+f [u,1,1])) := rfl

-- From 0 exactly the two labelled orders 1,1,u survive; from p 0 none does.
theorem unit_base (z : Nat) : orbit (low p u 0) (valid (word p L z) 0)=2 ∧
    orbit (low p u 0) (valid (word p L z) (p 0))=0 := by
  have hp := line_pos h (k:=0) (Nat.zero_le _)
  have l1 : 1≤L+1 := Nat.succ_le_succ (Nat.zero_le L)
  have d := u_mod h hu
  have one := small_off h (Nat.succ_pos 0) (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)))
  have two := small_off h (Nat.succ_pos 1) (Nat.lt_succ_of_lt (Nat.lt_succ_self 2))
  have r1 : (1:Nat)<p 0 := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))) h.four
  have r2 : (2:Nat)<p 0 := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)) h.four
  have ov : ¬p 0 ∣ 1+u := fun v => one (ndvd_add_cancel v (by
    rw [Nat.add_comm (1+u) 1,← Nat.add_assoc]; exact d))
  have a1 : word p L z 1=true := by
    rw [word_off h one]; unfold outside; rw [decide_eq_true (small r1)]; rfl
  have a2 : word p L z 2=true := by
    rw [word_off h two]; unfold outside
    rw [near_true (small (Nat.lt_trans r2 (line_lt h (Nat.zero_le _))))]
    cases decide (2%p 0=1) <;> rfl
  have a3 : word p L z (1+u)=false := by
    rw [word_off h ov]
    exact outside_minus h (mirror hp (x:=1) (by rw [← Nat.add_assoc]; exact d) (small r1) (Nat.succ_pos 0))
  have a4 : word p L z (p 0+(1+u))=false := by
    rw [word_off h (fun v => ov (ndvd_add_cancel (ndvd_refl _) v))]
    refine outside_minus h (mirror hp (x:=1) ?_ (small r1) (Nat.succ_pos 0))
    rw [Nat.add_left_comm,← Nat.add_assoc 1 1]; exact ndvd_add (ndvd_refl _) d
  have a5 : word p L z (p 0+2)=false := by
    have f := h.first
    have lt : p 0+2<p 1 := Nat.lt_trans (Nat.add_lt_add_left (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)) _) f
    rw [word_off h (fun v => two (ndvd_add_cancel (ndvd_refl _) v))]
    unfold outside
    rw [rem_add hp 2 (ndvd_refl _),small r2,decide_eq_false (Nat.ne_of_gt (Nat.lt_succ_self 1)),near_false]
    · rfl
    · rw [small lt]; exact Nat.ne_of_gt (Nat.lt_add_of_pos_left hp)
    · rw [small lt]; exact Nat.ne_of_lt f
  constructor
  · rw [low,six_words]
    have x (a b c : Nat) : valid (word p L z) 0 [a,b,c]=bit (word p L z a)*(bit (word p L z (a+b))*1) := by
      rw [valid,valid,valid,Nat.zero_add]
    rw [x,x,x,a1,a2,a3,Nat.add_comm u 1,a3]
    change (1*(1*1)+(1*(1*1)+1*(0*1)))+(1*(0*1)+(_*(0*1)+_*(0*1)))=2
    rw [Nat.zero_mul,Nat.mul_zero,Nat.mul_zero]
  · rw [low,six_words]
    have x (a b c : Nat) : valid (word p L z) (p 0) [a,b,c]=
        bit (word p L z (p 0+a))*(bit (word p L z (p 0+(a+b)))*1) := by
      rw [valid,valid,valid,Nat.add_assoc]
    rw [x,x,x,a4,a5,Nat.add_comm u 1,a4]
    change (_*(0*1)+(_*(0*1)+_*(0*1)))+(_*(0*1)+(_*(0*1)+_*(0*1)))=0
    rw [Nat.zero_mul,Nat.mul_zero,Nat.mul_zero]
end
end RibbonSharp
