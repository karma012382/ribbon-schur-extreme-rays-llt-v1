import RibbonSchur.Main
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}
variable {L s u w z : Nat}

variable {R A B : Parts} {i j u v : Nat}

-- There are k unprocessed possible cuts. The last cut is s, the
-- next position is s+i, and the final endpoint is s+i+k.
def subsets (X : Cut) : Nat → Nat → Nat → (Parts → Nat) → Nat
  | 0, _, i, F => F [i]
  | k+1, s, i, F => subsets X k s (i+1) F +
      bit (X (s+i))*subsets X k (s+i) 1 (fun R => F (i::R))

def words (k : Nat) := subsets (fun _ => true) k 0 1

theorem subsets_congr (X : Cut) (k s i : Nat) (f g : Parts → Nat) (pi : 0<i)
    (h : ∀ R, AllPos R → sumL R=i+k → R.length≤k+1 → f R=g R) :
    subsets X k s i f=subsets X k s i g := by
  induction k generalizing f g s i with
  | zero => exact h _ ⟨pi,True.intro⟩ rfl (Nat.le_refl _)
  | succ k ih =>
    rw [subsets,subsets]
    have u := ih s (i+1) f g (Nat.succ_pos _) (by
      intro R p e l
      rw [Nat.succ_add] at e
      exact h R p e (Nat.le_trans l (Nat.le_succ _)))
    rw [u]
    apply congrArg (subsets X k s (i+1) g+·)
    apply congrArg (bit (X (s+i))*·)
    apply ih _ _ _ _ (Nat.succ_pos 0)
    intro W p e l
    rw [Nat.add_comm] at e
    exact h _ ⟨pi,p⟩ (congrArg (i+·) e) (Nat.succ_le_succ l)

theorem subsets_zero (X : Cut) (k s i : Nat) : subsets X k s i (fun _ => 0)=0 := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih => rw [subsets,ih,ih,Nat.mul_zero]

theorem subsets_add (X : Cut) (k s i : Nat) (f g : Parts → Nat) :
    subsets X k s i (fun R => f R + g R) = subsets X k s i f+subsets X k s i g := by
  induction k generalizing f g s i with
  | zero => rfl
  | succ k ih =>
    rw [subsets,subsets,subsets,ih s _ f g,
      ih _ _ (fun R => f (i::R)) (fun R => g (i::R)),Nat.mul_add,quad]

theorem subsets_scale (X : Cut) (k s i c : Nat) (f : Parts → Nat) :
    subsets X k s i (fun R => c*f R) = c * subsets X k s i f := by
  induction k generalizing f s i with
  | zero => rfl
  | succ k ih =>
    rw [subsets,subsets,ih,ih _ _ (fun R => f (i::R)),mul_left,Nat.mul_add]

theorem subsets_swap (X Y : Cut) (k s i m t j : Nat) (F : Both) :
    subsets X k s i (fun A => subsets Y m t j (F A)) =
    subsets Y m t j (fun B => subsets X k s i (fun A => F A B)) := by
  induction k generalizing F s i with
  | zero => rfl
  | succ k ih =>
    rw [subsets,ih,ih _ _ (fun A => F (i::A)),← subsets_scale,← subsets_add]
    rfl

def delta : Parts → Parts → Nat
  | [], [] => 1
  | [], _::_ => 0
  | _::_, [] => 0
  | a::R, b::T => if a=b then delta R T else 0

theorem delta_self (R : Parts) : delta R R=1 := by
  induction R with
  | nil => rfl
  | cons a t ih => rw [delta,ite_eq_left rfl,ih]

theorem delta_ne (R W : Parts) (h : R≠W) : delta R W=0 := by
  induction R generalizing W with
  | nil => cases W with
    | nil => exact False.elim (h rfl)
    | cons _ _ => rfl
  | cons a t ih =>
    cases W with
    | nil => rfl
    | cons b W =>
      rw [delta]
      split
      · rename_i e; subst b; exact ih W (fun p => h (congrArg (a::·) p))
      · rfl

theorem delta_cons (a i : Nat) (R W : Parts) (e : a≠i) : delta (a::R) (i::W)=0 :=
  ite_eq_right e

theorem delta_away (X : Cut) (k s : Nat) (h : a<i) (R : Parts) :
    subsets X k s i (delta (a::R))=0 := by
  induction k generalizing i s with
  | zero => exact delta_cons _ _ _ _ (Nat.ne_of_lt h)
  | succ k ih =>
    rw [subsets,ih s (Nat.lt_succ_of_lt h),
      subsets_congr X k (s+i) 1 _ (fun _ => 0) (Nat.succ_pos _) (fun _ _ _ _ => delta_cons _ _ _ _ (Nat.ne_of_lt h)),
      subsets_zero,Nat.mul_zero]

theorem subset_delta (X : Cut) (k s : Nat) (h : i≤a) (pos : AllPos (a::R))
    (e : sumL (a::R)=i+k) :
    subsets X k s i (delta (a::R)) = valid X s (a::R) := by
  induction k generalizing s i a R with
  | zero =>
    change a+sumL R=i at e
    have v := Nat.le_antisymm h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e))
    rw [v] at e ⊢
    cases R with
    | nil => exact delta_self _
    | cons b R =>
      have u := Nat.add_lt_add_left (sum_pos_head pos.2) a
      rw [e] at u
      exact False.elim (Nat.lt_irrefl _ u)
  | succ k ih =>
    rw [subsets]
    cases Nat.lt_or_eq_of_le h with
    | inl u =>
      rw [ih s u pos (by rw [Nat.succ_add];exact e),
        subsets_congr X k (s+i) 1 _ (fun _ => 0) (Nat.succ_pos _)
          (fun _ _ _ _ => delta_cons _ _ _ _ (Nat.ne_of_gt u)),subsets_zero,Nat.mul_zero,Nat.add_zero]
    | inr u =>
      subst i
      rw [delta_away X _ _ (Nat.lt_succ_self _) R,Nat.zero_add]
      have v := cancel (show a+sumL R=a+(k+1) from e)
      cases R with
      | nil => exact False.elim (Nat.ne_of_gt (Nat.succ_pos _) v.symm)
      | cons b R =>
        rw [subsets_congr X k (s+a) 1 (fun W => delta (a::b::R) (a::W)) (delta (b::R)) (Nat.succ_pos _)
          (fun _ _ _ _ => ite_eq_left rfl),ih _ pos.2.1 pos.2 (by rw [Nat.add_comm 1];exact v)]
        rfl

theorem subset_eval (X : Cut) (k : Nat) (p : AllPos R) (e : sumL R=1+k) :
    subsets X k 0 1 (delta R)=valid X 0 R := by
  cases R with
  | nil => rw [Nat.add_comm] at e; exact False.elim (Nat.ne_of_gt (Nat.succ_pos _) e.symm)
  | cons _ _ => exact subset_delta X k _ p.1 p e

theorem orbit_const (R : Parts) (v : Nat) : orbit R (fun _ => v)=fact R.length*v := by
  have u (v a : Nat) (W : Parts) : ins a W (fun _ => v)=(W.length+1)*v := by
    induction W with
    | nil => exact (Nat.one_mul _).symm
    | cons x t ih =>
      change v + ins a t (fun _ => v)=(t.length+1+1)*v
      rw [ih,Nat.succ_mul (t.length+1),Nat.add_comm]
  induction R generalizing v with
  | nil => exact (Nat.one_mul _).symm
  | cons a t ih =>
    have eq : orbit (a::t) (fun _ => v)=orbit t (fun _ => (t.length+1)*v) := by
      rw [orbit]
      apply orbit_congr
      intro W p
      rw [u,← length_perm p]
    rw [eq,ih]
    change _=(t.length+1)*fact t.length*v
    rw [← mulAssoc,Nat.mul_comm (fact _)]

theorem orbit_front_delta (a : Nat) (L R : Parts) :
    orbit L (delta (a::R)) = occ a L * orbit (dropOne a L) (delta R) := by
  refine Eq.trans ?_ (orbit_front a L (delta R))
  exact orbit_congr L _ _ (fun W _ => by cases W <;> rfl)

theorem orbit_diag (L : Parts) : orbit L (delta L)=mult L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [orbit_front_delta,occ,dropOne,ite_eq_left rfl,ite_eq_left rfl,ih];rfl

theorem orbit_delta (A B : Parts) : orbit A (delta B)=orbit B (delta A) := by
  cases Nat.decEq (orbit A (delta B)) (orbit B (delta A)) with
  | isTrue e => exact e
  | isFalse h =>
    apply False.elim
    refine branch (P:=A.Perm B) (fun p => h ?_) (fun p => h ?_)
    · rw [orbit_perm p (delta B),orbit_perm p.symm (delta A),orbit_diag,orbit_diag,mult_perm p]
    · have away (L R : Parts) (no : ¬ L.Perm R) : orbit L (delta R)=0 :=
        (orbit_congr L _ (fun _ => 0)
          (fun W v => delta_ne R W (fun e => no (e.symm ▸ v)))).trans (orbit_zero L)
      exact (away A B p).trans (away B A (fun q => p q.symm)).symm

theorem orbit_subsets (R : Parts) (X : Cut) (k s i : Nat) (F : Both) :
    orbit R (fun A => subsets X k s i (F A)) =
    subsets X k s i (fun B => orbit R (fun A => F A B)) := by
  induction k generalizing F s i with
  | zero => rfl
  | succ k ih =>
    let f := fun A => subsets X k s (i+1) (F A)
    let g := fun A => subsets X k (s+i) 1 (fun B => F A (i::B))
    refine (orbit_add R f (fun A => bit (X (s+i)) * g A)).trans ?_
    rw [orbit_scale]
    unfold f g
    rw [ih,ih _ _ (fun A B => F A (i::B))]
    rfl

theorem delta_symm (W A : Parts) : delta W A=delta A W := by
  cases List.hasDecEq W A with
  | isTrue u => rw [u]
  | isFalse u => rw [delta_ne _ _ u,delta_ne _ _ (Ne.symm u)]

theorem orbit_as_subset (X : Cut) (k : Nat) (p : AllPos R) (e : sumL R=1+k) :
    tag (1+k) X R = subsets X k 0 1 (fun W => orbit R (delta W)) := by
  refine Eq.trans ?_ (orbit_subsets R X k 0 1 (fun A B => delta B A))
  apply orbit_congr
  intro W hp
  exact (subset_eval X k (pos_perm hp p) ((sum_perm hp).symm.trans e)).symm.trans
    (subsets_congr _ _ _ _ _ _ (Nat.succ_pos _) (fun _ _ _ _ => delta_symm _ _))

theorem weighted_delta (F : Parts → Nat) (R W : Parts) :
    delta R W * F W = F R * delta R W := by
  cases List.hasDecEq R W with
  | isTrue e => rw [e,Nat.mul_comm]
  | isFalse h => rw [delta_ne _ _ h,Nat.zero_mul,Nat.mul_zero]

theorem univ_delta (k : Nat) (F : Parts → Nat) (p : AllPos R) (e : sumL R=1+k) :
    words k (fun W => delta R W * F W)=F R := by
  have u (s : Nat) (A : Parts) : valid (fun _ => true) s A=1 := by
    induction A generalizing s with
    | nil => rfl
    | cons a t ih =>
      cases t with
      | nil => rfl
      | cons y t => rw [valid,ih];rfl
  unfold words
  rw [subsets_congr _ k 0 1 _ (fun W => F R * delta R W) (Nat.succ_pos _)
    (fun W _ _ _ => weighted_delta F R W),subsets_scale,subset_eval _ k p e,u,Nat.mul_one]

theorem ordered_kernel (k : Nat) (f : Nat → Nat) (p : AllPos R) (e : sumL R=1+k) :
    words k (fun A => f A.length * orbit A (delta R))=fact R.length * f R.length := by
  let F := fun W A : Parts => delta W A * f A.length
  have h : words k (fun A => f A.length * orbit A (delta R)) =
      orbit R (fun W => words k (F W)) := by
    unfold words
    rw [orbit_subsets]
    apply subsets_congr _ _ _ _ _ _ (Nat.succ_pos _)
    intro A _ _ _
    rw [orbit_delta]
    have z : orbit R (delta A)=orbit R (fun W => delta W A) :=
      orbit_congr _ _ _ (fun W _ => delta_symm _ _)
    rw [z,Nat.mul_comm,← orbit_scale_r]
  rw [h,← orbit_const]
  apply orbit_congr
  intro W hp
  rw [length_perm hp]
  exact univ_delta k (fun A => f A.length) (pos_perm hp p) ((sum_perm hp).symm.trans e)

theorem sum_tags (k : Nat) (X : Cut) (f : Nat → Nat) :
    words k (fun A => f A.length * tag (1+k) X A) =
      subsets X k 0 1 (fun R => fact R.length*f R.length) := by
  let F := fun A W : Parts => f A.length * orbit A (delta W)
  refine Eq.trans ?_ ((subsets_swap (fun _ => true) X k 0 1 k 0 1 F).trans ?_)
  · apply subsets_congr _ _ _ _ _ _ (Nat.succ_pos _)
    intro A p e _
    unfold F
    rw [orbit_as_subset X k p e,subsets_scale]
  · apply subsets_congr _ _ _ _ _ _ (Nat.succ_pos _)
    intro R p e _
    exact ordered_kernel k f p e
end RibbonSchur
