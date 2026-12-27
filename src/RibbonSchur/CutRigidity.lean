import Init
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
namespace RibbonSchur.CutRigidity

inductive BitPair where
  | empty | up | down | full
open BitPair
def isUp : BitPair → Prop
  | up => True
  | _ => False

def l : BitPair → Nat
  | up | full => 1
  | _ => 0

def r : BitPair → Nat
  | down | full => 1
  | _ => 0

def flip : BitPair → BitPair
  | up => down
  | down => up
  | a => a

def size (x : BitPair) := l x + r x
def pair (a b : BitPair) := l a * r b + l b * r a
def tri (a b c : BitPair) := pair a b + pair b c + pair c a

-- At two positive target positions the sum cannot have the indicated state
-- unless the first position has size one throughout the averaging family.
-- The two triangles are (a,b,-a-b) and (a,-b,b-a).
def low (s x y z w : BitPair) : Nat :=
  match s with
  | up => 0
  | down => size x + size y + size z
  | empty => 5 * (size x + size y) + tri x (flip y) w
  | full => 20 * (size x + size y) + tri x (flip y) w + 30 * size z

def high (s x y z w : BitPair) : Nat :=
  match s with
  | up => 0
  | down => 3 * tri x y (flip z) + 3
  | empty => 15 * tri x y (flip z) + 11 + size w
  | full => 15 * tri x y (flip z) + 71 + size w

theorem local_slack (s x y z w : BitPair) (hs : s ≠ up) :
    low s x y z w ≤ high s x y z w ∧
    (low s x y z w = high s x y z w → size x = 1) := by
  cases s with
  | up => exact False.elim (hs rfl)
  | down => cases x <;> cases y <;> cases z <;> cases w <;> decide
  | empty => cases x <;> cases y <;> cases z <;> cases w <;> decide
  | full => cases x <;> cases y <;> cases z <;> cases w <;> decide

theorem target (s w : BitPair) :
    low s up up s w = high s up up s w := by cases s <;> cases w <;> rfl


variable {ι : Type}
def total (f : ι → Nat) : List ι → Nat
  | [] => 0
  | i :: t => f i + total f t

def balanced (t : List ι) (o : ι) (f : ι → Nat) : Prop :=
  total f t = total (fun _ => f o) t

variable {xs : List ι} {o b : ι} {f g : ι → Nat}

theorem total_add (t : List ι) (f g : ι → Nat) :
    total (fun i => f i + g i) t = total f t + total g t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    unfold total
    rw [ih, Nat.add_assoc, Nat.add_left_comm (g a), ← Nat.add_assoc]

theorem total_mul (t : List ι) (f : ι → Nat) (a : Nat) :
    total (fun i => a * f i) t = a * total f t := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    unfold total
    rw [ih, Nat.mul_add]

theorem balanced_add (hf : balanced xs o f) (hg : balanced xs o g) :
    balanced xs o (fun i => f i + g i) := by
  unfold balanced at *
  rw [total_add xs f g, total_add xs (fun _ => f o) (fun _ => g o), hf, hg]

theorem balanced_mul (a : Nat) (hf : balanced xs o f) :
    balanced xs o (fun i => a * f i) := by
  unfold balanced at *
  rw [total_mul xs f, total_mul xs (fun _ => f o), hf]

theorem balanced_const (n : Nat) : balanced xs o (fun _ => n) := rfl

theorem total_le (h : ∀ i, f i ≤ g i) (t : List ι) : total f t ≤ total g t := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons a _ ih => exact Nat.add_le_add (h a) ih

theorem force_head (hf : balanced (b::xs) o f) (hg : balanced (b::xs) o g)
    (h : ∀ i, f i ≤ g i) (ht : f o = g o) : f b = g b := by
  have he : total f (b::xs) = total g (b::xs) := by
    unfold balanced at hf hg
    rw [hf, hg, ht]
  cases Nat.lt_or_eq_of_le (h b) with
  | inr e => exact e
  | inl e =>
    have hn : total f (b::xs) < total g (b::xs) :=
      Nat.add_lt_add_of_lt_of_le e (total_le h xs)
    exact False.elim ((Nat.ne_of_lt hn) he)

theorem two_cuts (x y z w : ι → BitPair)
    (hx : balanced (b::xs) o (fun i => size (x i)))
    (hy : balanced (b::xs) o (fun i => size (y i)))
    (hz : balanced (b::xs) o (fun i => size (z i)))
    (hw : balanced (b::xs) o (fun i => size (w i)))
    (ht : balanced (b::xs) o (fun i => tri (x i) (y i) (flip (z i))))
    (hu : balanced (b::xs) o (fun i => tri (x i) (flip (y i)) (w i)))
    (xp : x o = up) (yp : y o = up) (zn : z o ≠ up) : size (x b) = 1 := by
  have hf : balanced (b::xs) o (fun i => low (z o) (x i) (y i) (z i) (w i)) := by
    cases z o with
    | up => exact balanced_const 0
    | empty => exact balanced_add (balanced_mul 5 (balanced_add hx hy)) hu
    | down => exact balanced_add (balanced_add hx hy) hz
    | full => exact balanced_add (balanced_add (balanced_mul 20 (balanced_add hx hy)) hu) (balanced_mul 30 hz)
  have hg : balanced (b::xs) o (fun i => high (z o) (x i) (y i) (z i) (w i)) := by
    cases z o with
    | up => exact balanced_const 0
    | empty => exact balanced_add (balanced_add (balanced_mul 15 ht) (balanced_const 11)) hw
    | down => exact balanced_add (balanced_mul 3 ht) (balanced_const 3)
    | full => exact balanced_add (balanced_add (balanced_mul 15 ht) (balanced_const 71)) hw
  apply (local_slack _ _ (y b) (z b) (w b) zn).2
  apply force_head hf hg (fun i => (local_slack _ _ _ _ _ zn).1)
  rw [xp, yp]
  exact target _ _

-- A finite uniform list includes its distinguished sample b with positive weight.
-- row a encodes the bit pair at residues a and -a, delta a c the pair at c-a.
theorem cyclic_singletons (n : Nat) (row : Nat → ι → BitPair) (delta : Nat → Nat → ι → BitPair)
    (hz : ∀ a, row (a*(n+1)) o = empty)
    (hc : ∀ a, balanced (b::xs) o (fun i => size (row a i)))
    (hd : ∀ a c, balanced (b::xs) o (fun i => size (delta a c i)))
    (ht : ∀ a c, balanced (b::xs) o
      (fun i => tri (row a i) (row c i) (flip (row (c+a) i))))
    (hu : ∀ a c, balanced (b::xs) o
      (fun i => tri (row a i) (flip (row c i)) (delta a c i)))
    (a : Nat) (pos : row a o = up) : size (row a b) = 1 := by
  cases Nat.decEq (size (row a b)) 1 with
  | isTrue e => exact e
  | isFalse h =>
    have step (c : Nat) (pc : row c o = up) : row (c+a) o = up := by
      cases hca : row (c+a) o with
      | up => rfl
      | _ =>
        exact False.elim (h (two_cuts (row a) (row c) (row (c+a)) (delta a c)
          (hc a) (hc c) (hc (c+a)) (hd a c) (ht a c) (hu a c) pos pc
          (by rw [hca]; intro e; exact Eq.mpr (congrArg isUp e) True.intro)))
    have repeatUp (j : Nat) : row (a*(j+1)) o = up := by
      induction j with
      | zero => rw [Nat.mul_one]; exact pos
      | succ j ih => rw [Nat.mul_succ]; exact step _ ih
    have e := repeatUp n
    rw [hz] at e
    exact False.elim (Eq.mpr (congrArg isUp e) True.intro)
#print axioms local_slack
#print axioms target
#print axioms total_add
#print axioms total_mul
#print axioms balanced_add
#print axioms balanced_mul
#print axioms balanced_const
#print axioms total_le
#print axioms force_head
#print axioms two_cuts
#print axioms cyclic_singletons
end RibbonSchur.CutRigidity
