import Init
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur

abbrev Cut := Nat → Bool
abbrev Parts := List Nat

def sumL : Parts → Nat
  | [] => 0
  | a :: t => a + sumL t

def AllPos : Parts → Prop
  | [] => True
  | a :: t => 0 < a ∧ AllPos t

def bit : Bool → Nat
  | true => 1
  | false => 0

theorem cancel {a b c : Nat} (e : a+b = a+c) : b=c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at e; exact e
  | succ a ih => rw [Nat.succ_add, Nat.succ_add] at e; exact ih (Nat.succ.inj e)

theorem addMul (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mulAssoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

theorem diff {a b c : Nat} (e : a+b=c) : c-a=b := by
  subst c
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ]; exact ih

theorem quad (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b, ← Nat.add_assoc]

theorem sum_perm {L R : Parts} (p : L.Perm R) : sumL L = sumL R := by
  induction p with
  | nil => rfl
  | cons x _ ih => exact congrArg (x+·) ih
  | swap x y l => exact Nat.add_left_comm y x _
  | trans _ _ a b => exact a.trans b

theorem pos_perm {L R : Parts} (p : L.Perm R) : AllPos L → AllPos R := by
  induction p with
  | nil => exact id
  | cons x _ ih => exact fun h => ⟨h.1,ih h.2⟩
  | swap x y l => exact fun h => ⟨h.2.1,h.1,h.2.2⟩
  | trans _ _ a b => exact fun h => b (a h)

-- Sum over positions of a *labelled* new part in a fixed word.
def ins (a : Nat) : Parts → (Parts → Nat) → Nat
  | [], f => f [a]
  | x :: t, f => f (a::x::t) + ins a t (fun w => f (x::w))

def orbit : Parts → (Parts → Nat) → Nat
  | [], f => f []
  | a :: t, f => orbit t (fun w => ins a w f)

theorem ins_congr (a : Nat) (L : Parts) (f g : Parts → Nat)
    (h : ∀ w, (a::L).Perm w → f w = g w) : ins a L f = ins a L g := by
  induction L generalizing f g with
  | nil => exact h _ (.refl _)
  | cons x t ih =>
    unfold ins
    rw [h _ (.refl _)]
    exact congrArg (_+·) (ih _ _ (fun w p => h _ ((List.Perm.swap x a t).trans (.cons x p))))

theorem orbit_congr (L : Parts) (f g : Parts → Nat)
    (h : ∀ w, L.Perm w → f w = g w) : orbit L f = orbit L g := by
  induction L generalizing f g with
  | nil => exact h _ (.refl _)
  | cons a t ih =>
    exact ih _ _ (fun w p => ins_congr a w _ _ (fun v q => h _ ((p.cons a).trans q)))

theorem ins_add (a : Nat) (L : Parts) (f g : Parts → Nat) :
    ins a L (fun w => f w + g w) = ins a L f + ins a L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons x t ih =>
    unfold ins
    rw [ih (fun w => f (x::w)) (fun w => g (x::w)), quad]

theorem orbit_add (L : Parts) (f g : Parts → Nat) :
    orbit L (fun w => f w + g w) = orbit L f + orbit L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons x t ih =>
    unfold orbit
    exact (orbit_congr t _ _ (fun w _ => ins_add x w f g)).trans (ih _ _)

theorem ins_swap (a b : Nat) (L : Parts) (f : Parts → Nat) :
    ins a L (fun w => ins b w f) = ins b L (fun w => ins a w f) := by
  induction L generalizing f with
  | nil => exact Nat.add_comm _ _
  | cons x t ih =>
    change (f (b::a::x::t) + ins b (x::t) (fun w => f (a::w))) +
      ins a t (fun w => f (b::x::w) + ins b w (fun v => f (x::v))) =
      (f (a::b::x::t) + ins a (x::t) (fun w => f (b::w))) +
      ins b t (fun w => f (a::x::w) + ins a w (fun v => f (x::v)))
    rw [ins_add, ins_add, ih (fun v => f (x::v))]
    have perm5 (u v i j k : Nat) : u+(v+i)+(j+k)=v+(u+j)+(i+k) := by
      rw [← Nat.add_assoc u v, ← Nat.add_assoc v u, Nat.add_comm u v, Nat.add_assoc (v+u),
          Nat.add_assoc (v+u), Nat.add_left_comm i]
    exact perm5 (f (b::a::x::t)) (f (a::b::x::t)) (ins b t (fun w => f (a::x::w)))
      (ins a t (fun w => f (b::x::w))) (ins b t (fun w => ins a w (fun v => f (x::v))))

theorem orbit_perm {L R : Parts} (p : L.Perm R) (f : Parts → Nat) :
    orbit L f = orbit R f := by
  induction p generalizing f with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap x y l => exact orbit_congr l _ _ (fun w _ => ins_swap x y w f)
  | trans _ _ a b => exact (a f).trans (b f)

-- Read proper prefix sums, including neither endpoint.
def walk (X : Cut) (s : Nat) : Parts → Nat
  | [] => 1
  | x :: t => bit (X (s+x)) * walk X (s+x) t

def valid (X : Cut) (s : Nat) : Parts → Nat
  | [] => 1
  | [_] => 1
  | x :: y :: t => bit (X (s+x)) * valid X (s+x) (y::t)

def tag (_n : Nat) (X : Cut) (L : Parts) := orbit L (valid X 0)
def rev (n : Nat) (X : Cut) : Cut := fun a => X (n-a)

theorem tag_perm (n : Nat) (X : Cut) {L R : Parts} (p : L.Perm R) :
    tag n X L = tag n X R := orbit_perm p _

def back : Parts → Parts
  | [] => []
  | x::t => back t ++ [x]

theorem ins_end (x y : Nat) (L : Parts) (f : Parts → Nat) :
    ins x (L ++ [y]) f = ins x L (fun w => f (w ++ [y])) + f ((L ++ [y]) ++ [x]) := by
  induction L generalizing f with
  | nil => rfl
  | cons a t ih =>
    change f (x::a::(t ++ [y])) + ins x (t ++ [y]) (fun w => f (a::w)) =
      (f (x::a::(t ++ [y])) + ins x t (fun w => f (a::(w ++ [y])))) + _
    rw [ih (fun w => f (a::w)), Nat.add_assoc]; rfl

theorem ins_back (x : Nat) (L : Parts) (f : Parts → Nat) :
    ins x L (fun w => f (back w)) = ins x (back L) f := by
  induction L generalizing f with
  | nil => rfl
  | cons a t ih =>
    change f ((back t ++ [a]) ++ [x]) + ins x t (fun w => f (back w ++ [a])) =
      ins x (back t ++ [a]) f
    rw [ih (fun w => f (w ++ [a])), ins_end, Nat.add_comm]

theorem orbit_back (L : Parts) (f : Parts → Nat) :
    orbit L (fun w => f (back w)) = orbit L f := by
  induction L generalizing f with
  | nil => rfl
  | cons x t ih =>
    exact (orbit_congr t _ _ (fun w _ => ins_back x w f)).trans (ih (fun w => ins x w f))

theorem sum_append (L R : Parts) : sumL (L ++ R) = sumL L + sumL R := by
  induction L with
  | nil => exact (Nat.zero_add _).symm
  | cons x t ih =>
    change x+sumL (t++R) = x+sumL t+sumL R
    rw [ih,Nat.add_assoc]

theorem sum_back (L : Parts) : sumL (back L) = sumL L := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    change sumL (back t ++ [x]) = x + sumL t
    rw [sum_append, ih, Nat.add_comm]; rfl

theorem valid_end (X : Cut) (s a : Nat) (t : Parts) :
    valid X s (t ++ [a]) = walk X s t := by
  induction t generalizing s with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t => exact congrArg (bit (X (s+x)) * ·) (ih (s+x))

theorem walk_last (X : Cut) (s a : Nat) (t : Parts) :
    walk X s (t ++ [a]) = walk X s t * bit (X (s+sumL (t ++ [a]))) := by
  induction t generalizing s with
  | nil => change bit (X (s+a)) * 1 = 1 * bit (X (s+a)); rw [Nat.one_mul, Nat.mul_one]
  | cons x t ih =>
    change bit (X (s+x)) * walk X (s+x) (t++[a]) =
      bit (X (s+x)) * walk X (s+x) t * bit (X (s+(x+sumL (t++[a]))))
    rw [ih, mulAssoc, Nat.add_assoc]

theorem valid_back (n : Nat) (X : Cut) (L : Parts) (s : Nat) (e : s + sumL L = n) :
    valid X s L = valid (rev n X) 0 (back L) := by
  induction L generalizing s with
  | nil => rfl
  | cons x t ih =>
    change s + (x+sumL t) = n at e
    rw [← Nat.add_assoc] at e
    change _ = valid _ _ (back t ++ [x])
    rw [valid_end]
    cases t with
    | nil => rfl
    | cons y t =>
      change bit (X (s+x)) * valid X (s+x) (y::t) = walk _ _ (back t ++ [y])
      rw [ih _ e, walk_last, Nat.zero_add, ← valid_end _ _ y,
        Nat.mul_comm]
      have eq := sum_back (y::t)
      change sumL (back t ++ [y]) = _ at eq
      rw [eq]
      unfold rev
      rw [diff ((Nat.add_comm _ _).trans e)]
      rfl

theorem tag_rev (n : Nat) (X : Cut) (L : Parts) (e : sumL L = n) :
    tag n (rev n X) L = tag n X L := by
  unfold tag
  rw [← orbit_back L (valid (rev n X) 0)]
  exact orbit_congr L _ _ (fun w h =>
    (valid_back n X w 0 ((Nat.zero_add _).trans ((sum_perm h.symm).trans e))).symm)

def occ (a : Nat) : Parts → Nat
  | [] => 0
  | x::t => if a=x then occ a t + 1 else occ a t

def dropOne (a : Nat) : Parts → Parts
  | [] => []
  | x::t => if a=x then t else x::dropOne a t

def mult : Parts → Nat
  | [] => 1
  | a::t => (occ a t + 1) * mult t

theorem mult_pos (L : Parts) : 0 < mult L := by
  induction L with
  | nil => exact Nat.succ_pos _
  | cons _ _ ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem occ_perm (a : Nat) {L R : Parts} (p : L.Perm R) : occ a L = occ a R := by
  induction p with
  | nil => rfl
  | cons x h ih => unfold occ; rw [ih]
  | swap x y t =>
    rw [occ,occ,occ,occ]
    cases Nat.decEq a x with
    | isTrue h => rw [ite_eq_left h]; split <;> rfl
    | isFalse h => rw [ite_eq_right h]; split <;> rfl
  | trans _ _ h k => exact h.trans k

theorem mult_perm {L R : Parts} (p : L.Perm R) : mult L = mult R := by
  induction p with
  | nil => rfl
  | cons x h ih => unfold mult; rw [ih, occ_perm x h]
  | swap x y t =>
    cases Nat.decEq x y with
    | isTrue h => subst x; rfl
    | isFalse h =>
      rw [mult,mult,mult,mult]
      rw [occ,occ]
      rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← mulAssoc, ← mulAssoc, Nat.mul_comm (occ y t + 1)]
  | trans _ _ h k => exact h.trans k

theorem pick_perm {a : Nat} {L : Parts} (p : 0 < occ a L) : L.Perm (a::dropOne a L) := by
  induction L with
  | nil => exact False.elim (Nat.not_lt_zero _ p)
  | cons x t ih =>
    unfold occ at p
    unfold dropOne
    cases Nat.decEq a x with
    | isTrue h => rw [ite_eq_left h,h]
    | isFalse h =>
      rw [ite_eq_right h] at p
      rw [ite_eq_right h]
      exact ((ih p).cons x).trans (.swap a x _)

theorem mult_pick {a : Nat} {L : Parts} (p : 0 < occ a L) :
    mult L = occ a L * mult (dropOne a L) := by
  have h := pick_perm p
  rw [mult_perm h, occ_perm a h]
  change _ = occ a (a :: dropOne a L) * _
  rw [occ, ite_eq_left rfl]; rfl

def front (a : Nat) (f : Parts → Nat) : Parts → Nat
  | [] => 0
  | x::t => if a=x then f t else 0

theorem ins_zero (x : Nat) (L : Parts) : ins x L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih => exact (Nat.zero_add _).trans ih

theorem orbit_zero (L : Parts) : orbit L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih => exact (orbit_congr t _ _ (fun v _ => ins_zero a v)).trans ih

theorem ins_front (a x : Nat) (f : Parts → Nat) (L : Parts) :
    ins x L (front a f) =
      (if a=x then f L else 0) + front a (fun w => ins x w f) L := by
  cases L with
  | nil => rfl
  | cons y t =>
    change (if a=x then f (y::t) else 0) +
      ins x t (fun w => if a=y then f w else 0) = _ + (if a=y then ins x t f else 0)
    cases Nat.decEq a y with
    | isTrue h =>
      rw [ite_eq_left h]
      exact congrArg (_+·) (ins_congr x t _ _ (fun w _ => ite_eq_left h))
    | isFalse h =>
      rw [ite_eq_right h]
      exact congrArg (_+·) ((ins_congr x t _ (fun _ => 0) (fun w _ => ite_eq_right h)).trans (ins_zero x t))

theorem orbit_front (a : Nat) (L : Parts) (f : Parts → Nat) :
    orbit L (front a f) = occ a L * orbit (dropOne a L) f := by
  induction L generalizing f with
  | nil => exact (Nat.zero_mul _).symm
  | cons x t ih =>
    have h := (orbit_congr t _ _ (fun w _ => ins_front a x f w)).trans
      (orbit_add t (fun w => if a=x then f w else 0) (front a (fun w => ins x w f)))
    unfold occ dropOne
    refine h.trans ?_
    rw [ih]
    cases Nat.decEq a x with
    | isTrue e =>
      rw [ite_eq_left e, ite_eq_left e, orbit_congr t (fun w => if a=x then f w else 0) f
        (fun _ _ => ite_eq_left e), Nat.succ_mul, Nat.add_comm (orbit t f)]
      cases Nat.eq_zero_or_pos (occ a t) with
      | inl z => rw [z,Nat.zero_mul,Nat.zero_mul]
      | inr p =>
        subst x
        rw [orbit_perm (pick_perm p) f]
        rfl
    | isFalse e =>
      rw [ite_eq_right e, ite_eq_right e, orbit_congr t (fun w => if a=x then f w else 0) (fun _ => 0)
        (fun _ _ => ite_eq_right e), orbit_zero, Nat.zero_add]
      rfl

def rangeSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => rangeSum n f + f n

theorem range_congr (n : Nat) (f g : Nat → Nat) (h : ∀ a, a<n → f a=g a) :
    rangeSum n f = rangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rangeSum,rangeSum,ih (fun a u => h a (Nat.lt_succ_of_lt u)),h n (Nat.lt_succ_self _)]

theorem range_mul (n c : Nat) (f : Nat → Nat) :
    rangeSum n (fun a => c * f a) = c * rangeSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rangeSum n _ + _ = c * (rangeSum n f + f n)
    rw [Nat.mul_add,ih]

theorem range_one (n x v : Nat) :
    rangeSum n (fun a => if a=x then v else 0) = if x<n then v else 0 := by
  induction n with
  | zero => rw [ite_eq_right (Nat.not_lt_zero _)]; rfl
  | succ n ih =>
    rw [rangeSum,ih]
    cases Nat.lt_trichotomy x n with
    | inl h => rw [ite_eq_left h,ite_eq_right (Nat.ne_of_gt h),ite_eq_left (Nat.lt_succ_of_lt h),Nat.add_zero]
    | inr h =>
      cases h with
      | inl h =>
        subst x
        rw [ite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl,ite_eq_left (Nat.lt_succ_self _),Nat.zero_add]
      | inr h =>
        rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt h)),ite_eq_right (Nat.ne_of_lt h),
          ite_eq_right (Nat.not_lt_of_ge h)]

theorem orbit_range (n : Nat) (L : Parts) (f : Nat → Parts → Nat) :
    orbit L (fun w => rangeSum n (fun a => f a w)) =
      rangeSum n (fun a => orbit L (f a)) := by
  induction n with
  | zero => exact orbit_zero _
  | succ n ih =>
    exact (orbit_add L (fun w => rangeSum n (fun a => f a w)) (f n)).trans
      (congrArg (· + orbit L (f n)) ih)

theorem length_perm {L R : Parts} (p : L.Perm R) : L.length = R.length := by
  induction p with
  | nil => rfl
  | cons x p ih => exact congrArg Nat.succ ih
  | swap _ _ _ => rfl
  | trans _ _ h k => exact h.trans k

theorem orbit_split (L : Parts) (f : Parts → Nat) (hn : 0<L.length) :
    orbit L f = rangeSum (sumL L+1) (fun a =>
      occ a L * orbit (dropOne a L) (fun w => f (a::w))) := by
  have eq := orbit_range (sumL L+1) L (fun a => front a (fun w => f (a::w)))
  refine Eq.trans ?_ (eq.trans (range_congr _ _ _ (fun a _ => orbit_front a L _)))
  apply orbit_congr
  intro w hp
  cases w with
  | nil => rw [length_perm hp] at hn; exact False.elim (Nat.not_lt_zero _ hn)
  | cons y t =>
    have h : y < sumL L+1 := by
      rw [sum_perm hp]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have e : rangeSum (sumL L+1) (fun a => front a (fun w => f (a::w)) (y::t)) =
        rangeSum (sumL L+1) (fun a => if a=y then f (y::t) else 0) := by
      apply range_congr
      intro a _
      change (if a=y then f (a::t) else 0) = _
      split
      · rename_i h; rw [h]
      · rfl
    rw [e,range_one,ite_eq_left h]

-- Enumerate every possible first gap value once, delete one copy and recurse.
-- The selected gaps determine the increasing subset by their proper prefix sums.
def uniqueOrders : Nat → Parts → (Parts → Nat) → Nat
  | 0, _, f => f []
  | j+1, L, f => rangeSum (sumL L+1) (fun a =>
      if 0 < occ a L then uniqueOrders j (dropOne a L) (fun w => f (a::w)) else 0)

def count (X : Cut) (L : Parts) : Nat := uniqueOrders L.length L (valid X 0)

theorem orbit_unique (k : Nat) (L : Parts) (f : Parts → Nat) (h : L.length=k) :
    orbit L f = mult L * uniqueOrders k L f := by
  induction k generalizing L f with
  | zero =>
    cases L with
    | nil => exact (Nat.one_mul _).symm
    | cons _ _ => exact False.elim (Nat.ne_of_gt (Nat.succ_pos _) h)
  | succ k ih =>
    rw [orbit_split L f (by rw [h]; exact Nat.succ_pos _),uniqueOrders,← range_mul]
    apply range_congr
    intro a _
    cases Nat.eq_zero_or_pos (occ a L) with
    | inl z =>
      rw [z,ite_eq_right (Nat.not_lt_zero _),Nat.zero_mul,Nat.mul_zero]
    | inr p =>
      have len : (dropOne a L).length=k := Nat.succ.inj ((length_perm (pick_perm p)).symm.trans h)
      rw [ite_eq_left p, ih _ _ len, mult_pick p, mulAssoc]

theorem tag_eq_count (n : Nat) (X : Cut) (L : Parts) :
    tag n X L = mult L * count X L := orbit_unique _ _ _ rfl
end RibbonSchur
