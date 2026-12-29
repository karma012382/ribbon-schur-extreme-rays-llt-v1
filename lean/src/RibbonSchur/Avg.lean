import RibbonSchur.Tag
import RibbonSchur.Pairs
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur

open RibbonSchur.Pairs
variable {α β : Type}

abbrev sumMap (f : α → Nat) (l : List α) := total f l

def Mean (X : α) (Ys : List α) (f : α → Nat) : Prop :=
  Ys.length * f X = sumMap f Ys

def Average (n : Nat) (X : Cut) (Ys : List Cut) : Prop :=
  ∀ L, AllPos L → sumL L=n → Mean X Ys (fun Y => tag n Y L)

def EquivAt (n : Nat) (X Y : Cut) : Prop :=
  ∀ L, AllPos L → sumL L=n → tag n Y L = tag n X L

theorem sum_const (l : List α) (c : Nat) : sumMap (fun _ => c) l = l.length*c := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons a t ih =>
    change c+sumMap (fun _ => c) t = (t.length+1)*c
    rw [ih,Nat.succ_mul,Nat.add_comm]

theorem mean_const (x : α) (l : List α) (c : Nat) : Mean x l (fun _ => c) :=
  (sum_const l c).symm

theorem sum_congr (l : List α) {f g : α → Nat} (h : ∀ a, a ∈ l → f a=g a) :
    sumMap f l = sumMap g l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change f a + sumMap f t = g a + sumMap g t
    rw [h a (.head _), ih (fun b hb => h b (.tail a hb))]

theorem sum_scale (l : List α) (c : Nat) (f : α → Nat) :
    sumMap (fun a => c * f a) l = c * sumMap f l := total_mul l f c

theorem sum_order (l : List α) {f g : α → Nat} (h : ∀ a, a ∈ l → f a ≤ g a) :
    sumMap f l ≤ sumMap g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => exact Nat.add_le_add (h a (.head _)) (ih (fun b hb => h b (.tail a hb)))

theorem sum_tight (l : List α) {f g : α → Nat} (h : ∀ a, a ∈ l → f a ≤ g a)
    (e : sumMap f l = sumMap g l) : ∀ a, a ∈ l → f a=g a := by
  induction l with
  | nil => intro a ha; cases ha
  | cons a t ih =>
    have k := fun b (hb : b ∈ t) => h b (.tail a hb)
    have u : f a = g a := by
      cases Nat.lt_or_eq_of_le (h a (.head _)) with
      | inr r => exact r
      | inl r => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le r (sum_order t k)) e)
    change f a + sumMap f t = g a + sumMap g t at e
    rw [u] at e
    intro b hb
    cases hb with
    | head => exact u
    | tail _ hb => exact ih k (cancel e) b hb

variable {X : α} {Ys : List α} {f g : α → Nat}

theorem mean_congr (h : Mean X Ys f) (e : f X = g X)
    (k : ∀ a, a ∈ Ys → f a=g a) : Mean X Ys g := by
  unfold Mean
  rw [← e,← sum_congr Ys k]
  exact h

theorem mean_transfer (h : Mean X Ys f) (e : ∀ a, f a=g a) : Mean X Ys g :=
  mean_congr h (e X) (fun a _ => e a)

theorem avg_extreme (hf : Mean X Ys f) (hg : Mean X Ys g) (eq : f X = g X)
    (h : ∀ a, a ∈ Ys → f a ≤ g a) : ∀ a, a ∈ Ys → f a=g a := by
  apply sum_tight Ys h
  exact hf.symm.trans ((congrArg (Ys.length * ·) eq).trans hg)

theorem avg_endpoint (hf : Mean X Ys f)
    (h : (∀ a, a ∈ Ys → f a ≤ f X) ∨ (∀ a, a ∈ Ys → f X ≤ f a)) :
    ∀ a, a ∈ Ys → f a = f X := by
  cases h with
  | inl k => exact avg_extreme hf (mean_const _ _ _) rfl k
  | inr k => exact fun a ha => (avg_extreme (mean_const _ _ _) hf rfl k a ha).symm

theorem avg_two (hf : Mean X Ys f) (v : Nat)
    (h : ∀ a, a ∈ Ys → f a = f X ∨ f a = v) : ∀ a, a ∈ Ys → f a = f X := by
  apply avg_endpoint hf
  cases Nat.le_total v (f X) with
  | inl p =>
    left
    intro a ha
    cases h a ha with
    | inl e => exact Nat.le_of_eq e
    | inr e => rw [e]; exact p
  | inr p =>
    right
    intro a ha
    cases h a ha with
    | inl e => exact Nat.le_of_eq e.symm
    | inr e => rw [e]; exact p

theorem mean_balanced (h : Mean X Ys f) : balanced Ys X f :=
  h.symm.trans (sum_const Ys _).symm

theorem split_member {Y : α} (h : Y ∈ Ys) :
    ∃ t, ∀ f : α → Nat, sumMap f Ys = sumMap f (Y::t) := by
  induction h with
  | head tail => exact ⟨tail, fun _ => rfl⟩
  | @tail b t h ih =>
    obtain ⟨l,k⟩ := ih
    refine ⟨b::l,fun f => ?_⟩
    change f b + sumMap f t = f Y + (f b + sumMap f l)
    rw [k f]
    exact Nat.add_left_comm _ _ _

theorem balanced_at {Y : α} {t : List α} (h : Mean X Ys f)
    (k : ∀ g : α → Nat, sumMap g Ys = sumMap g (Y::t)) : balanced (Y::t) X f :=
  (k f).symm.trans ((mean_balanced h).trans (k _))

theorem sum_map (l : List α) (p : α → β) (g : β → Nat) :
    sumMap g (l.map p) = sumMap (fun a => g (p a)) l := by
  induction l with
  | nil => rfl
  | cons a t ih => exact congrArg (g (p a)+·) ih

theorem map_len (l : List α) (p : α → β) : (l.map p).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => exact congrArg Nat.succ ih

theorem map_mem (l : List α) (p : α → β) {x : α} (h : x ∈ l) : p x ∈ l.map p := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem mem_map (l : List α) (p : α → β) {y : β} (h : y ∈ l.map p) :
    ∃ x, x ∈ l ∧ p x=y := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    cases h with
    | head => exact ⟨a,.head _,rfl⟩
    | tail _ h =>
      obtain ⟨x,hx,e⟩ := ih h
      exact ⟨x,.tail a hx,e⟩

theorem mean_map (p : α → β) (g : β → Nat)
    (h : Mean X Ys (fun a => g (p a))) : Mean (p X) (Ys.map p) g := by
  unfold Mean
  rw [map_len, sum_map]
  exact h

theorem mean_scale_iff (c : Nat) (hc : 0<c) :
    Mean X Ys (fun a => c*f a) ↔ Mean X Ys f := by
  unfold Mean
  rw [sum_scale, ← mulAssoc, Nat.mul_comm Ys.length, mulAssoc]
  exact ⟨fun e => Nat.eq_of_mul_eq_mul_left hc e,fun e => congrArg (c*·) e⟩

theorem count_mean_iff (n : Nat) (X : Cut) (Ys : List Cut) (L : Parts) :
    Mean X Ys (fun Y => tag n Y L) ↔ Mean X Ys (fun Y => count Y L) := by
  have k := mean_scale_iff (X:=X) (Ys:=Ys) (f:=fun Y => count Y L) _ (mult_pos L)
  exact ⟨fun h => k.mp (mean_transfer h (fun Y => tag_eq_count n Y L)),
    fun h => mean_transfer (k.mpr h) (fun Y => (tag_eq_count n Y L).symm)⟩
end RibbonSchur
