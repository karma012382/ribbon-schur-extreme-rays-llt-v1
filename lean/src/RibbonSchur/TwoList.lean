import RibbonSchur.Transport
import RibbonSchur.PosChain
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}
variable {L s u w z : Nat}

variable {A B R W : Parts}
abbrev Both := Parts → Parts → Nat

theorem app_assoc (A B R : Parts) : (A++B)++R = A++(B++R) := by
  induction A with
  | nil => rfl
  | cons x l ih => exact congrArg (x::·) ih

theorem end_back (A : Parts) (x : Nat) : back (A++[x])=x::back A := by
  induction A with
  | nil => rfl
  | cons y t ih => exact congrArg (· ++ [y]) ih

theorem back_back (A : Parts) : back (back A)=A := by
  induction A with
  | nil => rfl
  | cons x t ih =>
    change back (back t++[x])=_
    rw [end_back,ih]

theorem middle (A B : Parts) (a : Nat) : (a::(A++B)).Perm (A++a::B) := by
  induction A with
  | nil => exact .refl _
  | cons x t ih => exact (List.Perm.swap x a _).trans (ih.cons x)

def put (a : Nat) (F : Both) (A B : Parts) :=
  ins a A (fun W => F W B) + ins a B (F A)

def two : Parts → Both → Nat
  | [], F => F [] []
  | x::t, F => two t (put x F)

theorem two_congr (R : Parts) (F J : Both)
    (h : ∀ A B, R.Perm (A++B) → F A B=J A B) : two R F=two R J := by
  induction R generalizing F J with
  | nil => exact h [] [] .nil
  | cons a t ih =>
    apply ih (put a F) (put a J)
    intro A B p
    unfold put
    rw [ins_congr a A _ (fun W => J W B)
      (fun W q => h W B ((p.cons a).trans (q.append_right B))),
      ins_congr a B (F A) (J A)
      (fun W q => h A W ((p.cons a).trans ((middle A B a).trans (q.append_left A))))]

theorem two_add (R : Parts) (F J : Both) :
    two R (fun A B => F A B+J A B) = two R F+two R J := by
  induction R generalizing F J with
  | nil => rfl
  | cons a t ih =>
    refine Eq.trans ?_ (ih (put a F) (put a J))
    rw [two]
    apply two_congr
    intro A B _
    unfold put
    rw [ins_add a A (fun W => F W B) (fun W => J W B), ins_add a B (F A) (J A), quad]

theorem ins_mul (a : Nat) (L : Parts) (c : Nat) (f : Parts → Nat) :
    ins a L (fun w => c*f w)=c*ins a L f := by
  induction L generalizing f with
  | nil => rfl
  | cons x t ih =>
    change c*f (a::x::t)+ins a t (fun w => c*f (x::w)) =
      c*(f (a::x::t)+ins a t (fun w => f (x::w)))
    rw [ih (fun w => f (x::w)),Nat.mul_add]

theorem two_mul (R : Parts) (c : Nat) (F : Both) :
    two R (fun A B => c*F A B) = c*two R F := by
  induction R generalizing F with
  | nil => rfl
  | cons a t ih =>
    refine Eq.trans ?_ (ih (put a F))
    rw [two]
    apply two_congr
    intro A B _
    unfold put
    rw [ins_mul a A c (fun W => F W B),ins_mul a B c (F A),Nat.mul_add]

def joinAt (p : Nat) (A B : Parts) := A++p::back B

theorem ins_join (a p : Nat) (A B : Parts) (f : Parts → Nat) :
    ins a (joinAt p A B) f = put a (fun l r => f (joinAt p l r)) A B := by
  unfold put joinAt
  induction A generalizing f with
  | nil =>
    change f (a::p::back B)+ins a (back B) (fun w => f (p::w)) =
      f (a::p::back B)+ins a B (fun w => f (p::back w))
    rw [ins_back a B (fun w => f (p::w))]
  | cons x t ih =>
    change f (a::x::(t++p::back B))+ins a (t++p::back B) (fun w => f (x::w)) =
      (f (a::x::(t++p::back B))+ins a t (fun w => f (x::(w++p::back B)))) +
        ins a B (fun w => f (x::(t++p::back w)))
    rw [ih (fun w => f (x::w)),Nat.add_assoc]

theorem orbit_join (R : Parts) (p : Nat) (f : Parts → Nat) :
    orbit (R++[p]) f = two R (fun A B => f (joinAt p A B)) := by
  induction R generalizing f with
  | nil => rfl
  | cons a t ih =>
    exact (ih (fun w => ins a w f)).trans
      (two_congr t _ _ (fun A B _ => ins_join a p A B f))

theorem valid_join (X : Cut) (p s : Nat) (A B : Parts) :
    valid X s (joinAt p A B) = walk X s A * valid X (s+sumL A) (p::back B) := by
  induction A generalizing s with
  | nil => exact (Nat.one_mul _).symm
  | cons x t ih =>
    have e : valid X s (joinAt p (x::t) B) = bit (X (s+x)) * valid X (s+x) (joinAt p t B) :=
      by cases t <;> rfl
    rw [e,ih]
    change _ = (bit (X (s+x))*walk X (s+x) t) * valid X (s+(x+sumL t)) (p::back B)
    rw [mulAssoc,Nat.add_assoc]

def run (f : Nat → Nat) (s : Nat) : Parts → Nat
  | [] => 1
  | x::t => f (s+x)*run f (s+x) t

def Fst (n : Nat) (X : Cut) (a : Nat) := l (H n X a)
def Snd (n : Nat) (X : Cut) (a : Nat) := r (H n X a)
def rect (n : Nat) (X : Cut) (a b : Nat) (A B : Parts) :=
  run (Fst n X) a A * run (Snd n X) b B
def ways (n : Nat) (X : Cut) (a b : Nat) (R : Parts) := two R (rect n X a b)

theorem Fst_in (X : Cut) (ha : 0<a) (al : a<n) : Fst n X a=bit (X a) := by
  unfold Fst H
  rw [row_in X ha al]
  cases X a <;> cases X (n-a) <;> rfl

theorem Snd_in (X : Cut) (ha : 0<a) (al : a<n) : Snd n X a=bit (rev n X a) := by
  unfold Snd H rev
  rw [row_in X ha al]
  cases X a <;> cases X (n-a) <;> rfl

theorem run_walk (f : Nat → Nat) (X : Cut) (p : ∀ i, 0<i → i<n → f i=bit (X i))
    (h : s+sumL A<n) (pos : AllPos A) : walk X s A=run f s A := by
  induction A generalizing s with
  | nil => rfl
  | cons a t ih =>
    change s+(a+sumL t)<n at h
    rw [← Nat.add_assoc] at h
    have hp := Nat.lt_of_lt_of_le pos.1 (Nat.le_add_left a s)
    rw [walk,run,p _ hp (add_lt_gap h),ih h pos.2]

theorem tag_as_two_lists (n : Nat) (X : Cut) (R : Parts) (p : Nat) (hp : 0<p)
    (pos : AllPos R) (e : sumL R+p=n) :
    tag n X (R++[p])=ways n X 0 0 R := by
  unfold tag ways
  rw [orbit_join]
  apply two_congr
  intro A B perm
  have eq := (sum_perm perm).symm.trans (Eq.refl (sumL R))
  rw [sum_append] at eq
  have lt := Nat.add_lt_add_left hp (sumL R)
  rw [Nat.add_zero,e,← eq] at lt
  have ha : sumL A < n := add_lt_gap lt
  have hb : sumL B < n := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) lt
  have pos' : AllPos A ∧ AllPos B := by
    have ab := pos_perm perm pos
    clear perm eq ha hb lt
    induction A with
    | nil => exact ⟨True.intro,ab⟩
    | cons a t ih =>
      have h := ih ab.2
      exact ⟨⟨ab.1,h.1⟩,h.2⟩
  have sum : sumL A + sumL (p::back B) = n := by
    change sumL A + (p+sumL (back B)) = n
    rw [sum_back,Nat.add_comm p,← Nat.add_assoc,eq,e]
  rw [valid_join,Nat.zero_add,valid_back n X _ _ sum]
  change walk X 0 A * valid _ 0 (back (back B) ++ [p]) = _
  rw [back_back,valid_end,run_walk _ X (fun _ => Fst_in X) (by rw [Nat.zero_add]; exact ha) pos'.1,
    run_walk _ (rev n X) (fun _ => Snd_in X) (by rw [Nat.zero_add]; exact hb) pos'.2]
  rfl

-- Nonempty subset sums. A zero value (if present) still counts as a part.
inductive Hit : Parts → Nat → Prop
  | first (a : Nat) (t : Parts) : Hit (a::t) a
  | skip (a : Nat) {x : Nat} {t : Parts} : Hit t x → Hit (a::t) x
  | take (a : Nat) {x : Nat} {t : Parts} : Hit t x → Hit (a::t) (a+x)

def Safe (t : Nat) (R : Parts) := ∀ i, Hit R i → ¬ t ∣ i

theorem hit_perm (p : A.Perm B) : ∀ i, Hit A i → Hit B i := by
  induction p with
  | nil => exact fun _ h => h
  | cons x _ ih =>
    intro i h
    cases h with
    | first => exact .first _ _
    | skip _ h => exact .skip _ (ih _ h)
    | take _ h => exact .take _ (ih _ h)
  | swap x y t =>
    intro i h
    cases h with
    | first => exact .skip _ (.first _ _)
    | skip _ h =>
      cases h with
      | first => exact .first _ _
      | skip _ h => exact .skip _ (.skip _ h)
      | take _ h => exact .take _ (.skip _ h)
    | take _ h =>
      cases h with
      | first => rw [Nat.add_comm];exact .take _ (.first _ _)
      | skip _ h => exact .skip _ (.take _ h)
      | take _ h => rw [Nat.add_left_comm]; exact .take _ (.take _ h)
  | trans _ _ h k => exact fun i v => k i (h i v)

theorem hit_left (B : Parts) (p : Hit A a) : Hit (A++B) a := by
  induction p with
  | first => exact .first _ _
  | skip _ _ ih => exact .skip _ ih
  | take _ _ ih => exact .take _ ih

theorem hit_right (A : Parts) (p : Hit B a) : Hit (A++B) a := by
  induction A with
  | nil => exact p
  | cons a t ih => exact .skip _ ih

theorem safe_cons (st : s ∣ t) (sa : s ∣ a) (off : ¬ t ∣ a) (q : Safe s R) :
    Safe t (a::R) := by
  intro i h
  cases h with
  | first => exact off
  | skip _ h => exact fun v => q _ h (ndvd_trans st v)
  | take _ h => exact fun v => q _ h (ndvd_add_cancel sa (ndvd_trans st v))

theorem run_congr (f g : Nat → Nat) (s t : Nat) (A : Parts)
    (e : ∀ i, Hit A i → f (s+i) = g (t+i)) : run f s A=run g t A := by
  induction A generalizing s t with
  | nil => rfl
  | cons a l ih =>
    rw [run,run,e a (.first _ _)]
    apply congrArg (g (t+a)*·)
    apply ih
    intro i h
    rw [Nat.add_assoc,Nat.add_assoc,e _ (.take a h)]

def Agree (n : Nat) (X Y : Cut) (s t : Nat) (R : Parts) :=
  ∀ i, Hit R i → H n X (s+i) = H n Y (t+i)

theorem rect_congr (p : R.Perm (A++B)) (h : Agree n X Y a b R) (g : Agree n X Y c d R) :
    rect n X a c A B=rect n Y b d A B := by
  unfold rect
  rw [run_congr (Fst n X) (Fst n Y) a b A
    (fun _ z => congrArg l (h _ (hit_perm p.symm _ (hit_left B z)))),
    run_congr (Snd n X) (Snd n Y) c d B
    (fun _ z => congrArg r (g _ (hit_perm p.symm _ (hit_right A z))))]

theorem ways_congr (h : Agree n X Y a b R) (g : Agree n X Y c d R) :
    ways n X a c R=ways n Y b d R := two_congr _ _ _ (fun _ _ p => rect_congr p h g)

def late (a : Nat) (A : Parts) (f : Parts → Nat) : Nat :=
  match A with
  | [] => 0
  | x::t => ins a t (fun w => f (x::w))

def stopAt (x : Nat) (F : Both) (A B : Parts) :=
  late x A (fun W => F W B) + late x B (F A)

def early (n : Nat) (X : Cut) (a b x : Nat) (R : Parts) :=
  two R (stopAt x (rect n X a b))

theorem ins_late (x : Nat) (A : Parts) (f : Parts → Nat) :
    ins x A f=f (x::A)+late x A f := by cases A <;> rfl

def Strict (A : Parts) (i : Nat) := ∀ y t, A=y::t → i=y ∨ ∃ j, Hit t j ∧ i=y+j

theorem run_strict (f g : Nat → Nat) (s t : Nat) (A : Parts)
    (e : ∀ i, Strict A i → f (s+i)=g (t+i)) : run f s A=run g t A := by
  cases A with
  | nil => rfl
  | cons x w =>
    rw [run,run,e x (by intro y t u;cases u;exact .inl rfl)]
    apply congrArg (g (t+x)*·)
    apply run_congr
    intro i hi
    rw [Nat.add_assoc,Nat.add_assoc]
    exact e _ (by intro y t u;cases u;exact .inr ⟨_,hi,rfl⟩)

theorem late_congr (x : Nat) (A : Parts) (f g : Parts → Nat)
    (h : ∀ W, (∀ i, Strict W i → ∃ j, Hit A j ∧ (i=j ∨ i=x+j)) → f W=g W) :
    late x A f=late x A g := by
  cases A with
  | nil => rfl
  | cons y t =>
    apply ins_congr x t (fun w => f (y::w)) (fun w => g (y::w))
    intro w p
    apply h
    intro i u
    rcases u y w rfl with e | ⟨j,v,e⟩
    · exact ⟨_,.first _ _,.inl e⟩
    · subst i
      cases hit_perm p.symm _ v with
      | first => exact ⟨_,.first _ _,.inr (Nat.add_comm _ _)⟩
      | skip _ h => exact ⟨_,.take _ h,.inl rfl⟩
      | take _ h => exact ⟨_,.take _ h,.inr (Nat.add_left_comm _ _ _)⟩

variable {x : Nat}

theorem agree_late (p : ∀ i, Hit A i → Hit R i)
    (h : Agree n X Y a b R) (hx : Agree n X Y (a+x) (b+x) R)
    (u : ∀ i, Strict W i → ∃ j, Hit A j ∧ (i=j ∨ i=x+j))
    (i : Nat) (v : Strict W i) : H n X (a+i)=H n Y (b+i) := by
  obtain ⟨j,hj,e⟩ := u _ v
  cases e with
  | inl e => rw [e]; exact h _ (p j hj)
  | inr e => rw [e,← Nat.add_assoc,← Nat.add_assoc];exact hx _ (p j hj)

theorem early_stop_symm (h : Agree n X Y a b R) (g : Agree n X Y c d R)
    (hx : Agree n X Y (a+x) (b+x) R) (gx : Agree n X Y (c+x) (d+x) R) :
    early n X a c x R = early n Y b d x R := by
  apply two_congr R (stopAt x (rect n X a c)) (stopAt x (rect n Y b d))
  intro A B p
  have u := fun i (hi : Hit A i) => hit_perm p.symm i (hit_left B hi)
  have v := fun i (hi : Hit B i) => hit_perm p.symm i (hit_right A hi)
  have e₁ := run_congr (Fst n X) (Fst n Y) a b A (fun i w => congrArg l (h _ (u i w)))
  have e₂ := run_congr (Snd n X) (Snd n Y) c d B (fun i w => congrArg r (g _ (v i w)))
  unfold stopAt
  apply congr (congrArg Nat.add ?_) ?_
  · apply late_congr
    intro W z
    unfold rect
    rw [e₂,run_strict (Fst n X) (Fst n Y) a b W (fun i w => congrArg l (agree_late u h hx z i w))]
  · apply late_congr
    intro W z
    unfold rect
    rw [e₁,run_strict (Snd n X) (Snd n Y) c d W (fun i w => congrArg r (agree_late v g gx z i w))]

theorem ways_step (n : Nat) (X : Cut) (a b x : Nat) (R : Parts) :
    ways n X a b (x::R) = early n X a b x R +
      (Fst n X (a+x)*ways n X (a+x) b R + Snd n X (b+x)*ways n X a (b+x) R) := by
  unfold early ways
  rw [two,← two_mul,← two_mul,← two_add,← two_add]
  apply two_congr
  intro A B _
  unfold put stopAt
  rw [ins_late,ins_late,Nat.add_comm (rect _ _ _ _ (x::A) B),Nat.add_comm (rect _ _ _ _ A (x::B)),quad]
  unfold rect
  rw [run,run,mulAssoc,← mulAssoc (Snd _ _ _),Nat.mul_comm (Snd n X (b+x)) (run (Fst n X) a A),
    mulAssoc (run (Fst n X) a A)]

def side (n : Nat) (X : Cut) (d : Nat) (R : Parts) (b : Bool) :=
  if b then ways n X d 0 R else ways n X 0 d R

def select (x : BitPair) := match x with
  | up | full => true
  | _ => false

theorem select_one (v : BitPair) (h : sg v≠empty) :
    (l v=1 ∧ r v=0 ∧ select v=true) ∨ (l v=0 ∧ r v=1 ∧ select v=false) := by
  revert h;cases v <;> decide

theorem forced_side (n : Nat) (X : Cut) (a b x : Nat) (R : Parts) (q : Bool)
    (left : Fst n X (a+x)=bit q) (right : Snd n X (b+x)=bit (!q)) :
    ways n X a b (x::R)=early n X a b x R +
      (if q then ways n X (a+x) b R else ways n X a (b+x) R) := by
  rw [ways_step,left,right]
  cases q with
  | false =>
    change _ + (0*_+1*_) = _ + ways n X a (b+x) R
    rw [Nat.zero_mul,Nat.zero_add,Nat.one_mul]
  | true =>
    change _ + (1*_+0*_) = _ + ways n X (a+x) b R
    rw [Nat.zero_mul,Nat.one_mul,Nat.add_zero]

def Peel (n : Nat) (X : Cut) (Ys : List Cut) (d : Nat) (W R : Parts) :=
  ∃ (c : Nat) (f : Cut → Bool), (∃ Y, Y ∈ Ys ∧ f Y ≠ f X) ∧
    (∃ i, ∀ A B, H n A i=H n B i → f A=f B) ∧
    ∀ Y, Y ∈ X::Ys → ways n Y 0 0 (W++R) = c+side n X d R (f Y)

theorem agree_base (com : Common n X Ys t) (p : Safe t R) (hy : Y ∈ X::Ys)
    (v : t ∣ a) : Agree n Y X a a R := by
  intro i hi
  cases hy with
  | head => rfl
  | tail _ hy => exact fixed_of (fun h => p i hi (ndvd_add_cancel v (com _ h))) hy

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

theorem agree_symm (h : Agree n X Y a b R) : Agree n Y X b a R :=
  fun i u => (h i u).symm

theorem agree_per (hs : 0<s) (ht : 0<t) (st : s ∣ t) (q : Q n X t s)
    (p : Safe s R) (sa : s ∣ a) (e : a%t=b%t) : Agree n X X a b R := by
  intro i hi
  exact Q_eq hs ht st q (fun v => p i hi (ndvd_add_cancel sa v)) (rem_congr ht i e)

theorem agree_same (n : Nat) (X : Cut) (a : Nat) (R : Parts) : Agree n X X a a R :=
  fun _ _ => rfl

theorem path_data (p : Path n X Ys t d W) : 0<t ∧ t ∣ d := by
  induction p with
  | start ht _ _ td _ _ => exact ⟨ht,td⟩
  | more _ hs _ sa _ _ _ _ => exact ⟨hs,sa⟩
  | @reduce s L a b W _ hs sl hl _ eq ih =>
    exact ⟨hs,(rem0 hs).mp ((lift_mod hs hl sl eq).symm.trans ((rem0 hs).mpr ih.2))⟩

def switch (A i : Bool) := if i then !A else A

theorem change_bits (u v : BitPair) (h : sg u=empty) (q : sg v=empty) (e : u ≠ v) :
    l u=bit (select u) ∧ r u=bit (select u) ∧
    l v=bit (!select u) ∧ r v=bit (!select u) := by
  revert h q e; cases u <;> cases v <;> decide

theorem side_more (ht : 0<t) (td : t ∣ d) (hs : 0<s) (st : s ∣ t)
    (sa : s ∣ a) (q : Q n X t s) (ch : Change n X a d) (p : Safe s R) (i : Bool) :
    side n X d (a::R) i = early n X 0 d a R +
      side n X a R (switch (select (H n X a)) i) := by
  have g := agree_per hs ht st q p (ndvd_zero s)
    ((small ht).trans ((rem0 ht).mpr td).symm)
  have h := agree_per hs ht st q p sa (rem_add ht a td).symm
  have e := early_stop_symm (x:=a) (agree_symm g) g
    (by rw [Nat.zero_add]; exact agree_symm h) (by rw [Nat.zero_add]; exact h)
  obtain ⟨f,k,j,z⟩ := change_bits (H n X a) (H n X (a+d)) ch.1 ch.2.1 ch.2.2
  have dn (v : Bool) : (!!v)=v := by cases v <;> rfl
  cases i with
  | true =>
    change ways n X d 0 (a::R) = _
    rw [forced_side n X d 0 a R (!select (H n X a)) (by rw [Nat.add_comm];exact j)
      (by rw [Nat.zero_add,dn];exact k),Nat.zero_add,e,
      ways_congr (agree_symm h) (agree_same _ _ 0 R),ways_congr (agree_symm g) (agree_same _ _ a R)]
    rfl
  | false =>
    change ways n X 0 d (a::R) = _
    rw [forced_side n X 0 d a R (select (H n X a)) (by rw [Nat.zero_add];exact f)
      (by rw [Nat.add_comm];exact z),Nat.zero_add,
      ways_congr (agree_same _ _ a R) (agree_symm g),ways_congr (agree_same _ _ 0 R) (agree_symm h)]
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
      rw [app_assoc]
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

theorem append_len (A B : Parts) : (A++B).length=A.length+B.length := by
  induction A with
  | nil => exact (Nat.zero_add _).symm
  | cons a t ih =>
    change (t++B).length+1=(t.length+1)+B.length
    rw [ih,Nat.succ_add]

theorem path_omega (path : Path n X Ys t d W) {j : Nat} (o : Omega n j) :
    ∃ i, Omega t i ∧ W.length+i≤j := by
  induction path with
  | start ht tn lt _ _ _ =>
    obtain ⟨i,v,u⟩ := omega_small o tn lt
    exact ⟨i,v,by change 1+i≤j;rw [Nat.add_comm];exact u⟩
  | @more t d s a W prev hs st sa off _ _ ih =>
    obtain ⟨i,v,u⟩ := ih
    have h := (path_data prev).1
    have lt := Nat.lt_of_le_of_ne (ndvd_le st h) (fun e => off (e ▸ sa))
    obtain ⟨r,g,p⟩ := omega_small v st lt
    refine ⟨r,g,?_⟩
    rw [append_len]
    change W.length+1+r≤j
    rw [Nat.add_right_comm,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left p _) u
  | reduce _ _ _ _ _ _ ih => exact ih

theorem test_length (path : Path n X Ys t d W) (big : 1<t)
    (len : R.length=2) (j : Nat) : Within n ((W++R)++[j]).length := by
  intro k ok
  obtain ⟨i,oi,u⟩ := path_omega path ok
  have m := Nat.le_trans (Nat.add_le_add_left (omega_nonzero oi big) W.length) u
  rw [append_len,append_len,len]
  change W.length+2+1≤k+2
  rw [Nat.add_right_comm]
  exact Nat.add_le_add_right m 2

theorem row_determined (a u v : BitPair) (p : sg a≠empty) (eq : size u=size v)
    (s : u=a ↔ v=a) : u=v := by
  revert p eq s
  cases a <;> cases u <;> cases v <;> decide

theorem two_equal (hn : 0<n) (h : Tests n X Ys) (path : Path n X Ys t d W)
    (odd : G n X k≠empty) (fix : ∀ Y, Y ∈ Ys → H n Y k=H n X k)
    (big : 1<t) (p : Safe t R) (len : R.length=2) (pos : AllPos (W++R)) (e : sumL (W++R)<n) :
    ways n X d 0 R=ways n X 0 d R := by
  obtain ⟨c,f,⟨Z,hz,diff⟩,⟨i,read⟩,v⟩ := peel hn h path p
  have eq := nadd_sub_of_le (Nat.le_of_lt e)
  let j := n-sumL (W++R)
  have pj : 0<j := sub_pos0 e
  have l : sumL ((W++R)++[j])=n := by rw [sum_append]; exact eq
  have fixed (V) (hv : V ∈ X::Ys) : H n V k=H n X k ∧ size (H n V i)=size (H n X i) := by
    cases hv with
    | head => exact ⟨rfl,rfl⟩
    | tail _ hy => exact ⟨fix V hy,size_rigid hn h hy i⟩
  have col : ReadsPair n X Ys ((W++R)++[j]) i k := by
    intro A u B b g
    obtain ⟨fa,sa⟩ := fixed A u
    obtain ⟨fb,sb⟩ := fixed B b
    change (H n A i=H n A k ↔ H n B i=H n B k) at g
    rw [fa,fb] at g
    have eab := read A B (row_determined _ _ _ odd (sa.trans sb.symm) g)
    rw [tag_as_two_lists _ A _ j pj pos eq,tag_as_two_lists _ B _ j pj pos eq,v A u,v B b,eab]
  have m := mean_transfer (h _ (pos_append _ [j] pos ⟨pj,True.intro⟩) l
    (test_length path big len j) (.inr ⟨i,k,col⟩))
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

def six (a b c d e f : Nat) :=
  (a*(c*1)*1+b*(c*1)*1+b*1*(d*1)) + (a*1*(e*1)+(1*(d*(f*1))+1*(e*(f*1))))

theorem six_count (n : Nat) (X : Cut) (i j a b : Nat) :
    ways n X i j [a,b] =
    six (l (H n X (a+i))) (l (H n X (b+i))) (l (H n X (a+b+i)))
      (r (H n X (a+j))) (r (H n X (b+j))) (r (H n X (a+b+j))) := by
  change
    (rect n X i j [a,b] [] + rect n X i j [b,a] [] + rect n X i j [b] [a]) +
    (rect n X i j [a] [b] + (rect n X i j [] [a,b] + rect n X i j [] [b,a])) = _
  have ab (x : Nat) : x+a+b=a+b+x := by rw [Nat.add_assoc,Nat.add_comm]
  have ba (x : Nat) : x+b+a=a+b+x := by rw [Nat.add_assoc,Nat.add_comm b a,Nat.add_comm]
  unfold rect
  repeat rw [run]
  unfold Fst Snd
  rw [ab i,ab j,ba i,ba j,Nat.add_comm i a,Nat.add_comm j a,Nat.add_comm i b,Nat.add_comm j b]
  rfl

theorem six_placement (a b c d : Bool) :
    six (bit a) (bit b) (bit c) (bit (!a)) (bit (!b)) (bit d) =
      RibbonSchur.Transport.ways a b c d := by cases a <;> cases b <;> cases c <;> cases d <;> rfl

def sing (x : Bool) := bp x (!x)
def evenBP (x : Bool) := bp x x

theorem as_single (v : BitPair) (h : sg v ≠ empty) : v=sing (select v) := by
  revert h;cases v <;> decide

theorem as_even (v : BitPair) (h : sg v=empty) : v=evenBP (select v) := by
  revert h;cases v <;> decide

theorem change_as (v u : BitPair) (e : sg v=empty) (h : sg u=empty) (p : v≠u) :
    u=evenBP (!select v) := by revert e h p;cases v <;> cases u <;> decide

theorem lsing (v : Bool) : l (sing v)=bit v := by cases v <;> rfl
theorem rsing (v : Bool) : r (sing v)=bit (!v) := by cases v <;> rfl
theorem leven (v : Bool) : l (evenBP v)=bit v := by cases v <;> rfl
theorem reven (v : Bool) : r (evenBP v)=bit v := by cases v <;> rfl
theorem dn (v : Bool) : (!!v)=v := by cases v <;> rfl

theorem six_eval (A B : Bool) (c d : BitPair)
    (v : sg c=sg d)
    (e : six (bit (!A)) (bit B) (l d) (bit A) (bit (!B)) (r c) =
      six (bit A) (bit B) (l c) (bit (!A)) (bit (!B)) (r d)) :
    c=sing B ∨ (c=evenBP A ∧ d=evenBP (!A)) := by
  have g (x y : Bool) :
      six (bit (!A)) (bit B) (bit x) (bit A) (bit (!B)) (bit y) =
        RibbonSchur.Transport.ways (!A) B x y := by
    rw [← six_placement,dn]
  cases bpDec (sg c) empty with
  | isTrue h =>
    have u := as_even c h
    have w := as_even d (v.symm.trans h)
    rw [u,w,leven,leven,reven,reven,g,six_placement] at e
    obtain ⟨p,q⟩ := (RibbonSchur.Transport.even_case _ _ _ _).mp e
    exact .inr ⟨u.trans (congrArg evenBP p),w.trans (congrArg evenBP q)⟩
  | isFalse h =>
    have q := (sg_odd _ h).symm.trans (v.trans (sg_odd _ (fun u => h (v.trans u))))
    have u := as_single c h
    rw [← q,u,lsing,rsing,g,six_placement] at e
    exact .inl (u.trans (congrArg sing ((RibbonSchur.Transport.singleton_case _ _ _).mp e)))

theorem safe_pair (ha : ¬ t ∣ a) (hb : ¬ t ∣ b) (hc : ¬ t ∣ a+b) : Safe t [a,b] := by
  intro i h
  cases h with
  | first => exact ha
  | skip _ h => cases h with
    | first => exact hb
    | skip _ h | take _ h => cases h
  | take _ h => cases h with
    | first => exact hc
    | skip _ h | take _ h => cases h

theorem six_test (lv : Level n X Ys k L t) (ed : Edge n X Ys L t a d)
    (ob : ¬ t ∣ b) (odd : G n X b≠empty) (oab : ¬ t ∣ a+b)
    (fits : ∀ W, Path n X Ys t d W → AllPos W → sumL W+(L-d)≤n →
      (d+d=L → sumL W+L+(L-d)≤n) → sumL W+(a+b)<n) :
    H n X (a+b)=H n X b ∨ (H n X (a+b)=H n X a ∧ H n X (a+b+d)=H n X (a+d)) := by
  obtain ⟨W,path,pw,cost,save⟩ := ed.act.2.2.2.1
  have big : 1<t := Nat.lt_of_le_of_ne lv.tp (fun e => lv.km (by rw [← e];exact ⟨k,(Nat.one_mul _).symm⟩))
  have e := two_equal lv.hn lv.avg path lv.ko
    (fun _ hy => fixed_of (fun u => lv.km (lv.common _ u)) hy) big (safe_pair ed.off ob oab) rfl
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
end RibbonSchur
