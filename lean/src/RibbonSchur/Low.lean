import RibbonSchur.Length
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}

theorem small (h : a<n) : a%n=a := mod_unique (q:=0) h (Nat.zero_add _).symm

theorem rem0 (hn : 0<n) : a%n=0 ↔ n ∣ a := by
  constructor
  · intro e
    obtain ⟨q,hq⟩ := mod_spec a n hn
    rw [e] at hq
    exact ⟨q,hq⟩
  · rintro ⟨q,e⟩
    exact mod_unique (q:=q) hn e

theorem rem_add (hn : 0<n) (x : Nat) (h : n ∣ a) : (a+x)%n=x%n := by
  obtain ⟨q,e⟩ := mod_spec x n hn
  obtain ⟨j,rfl⟩ := h
  exact mod_unique (q:=j+q) (Nat.mod_lt _ hn) (by rw [Nat.mul_add,Nat.add_assoc,← e])

theorem rem_plus (hn : 0<n) (x : Nat) (h : n ∣ a) : (x+a)%n=x%n := by
  rw [Nat.add_comm,rem_add hn x h]

theorem rem_sum (hn : 0<n) (a b : Nat) : (a+b)%n=(a%n+b%n)%n := by
  obtain ⟨i,hi⟩ := mod_spec a n hn
  obtain ⟨j,hj⟩ := mod_spec b n hn
  have e : a+b = n*(i+j)+(a%n+b%n) := by rw [Nat.mul_add,quad,← hi,← hj]
  rw [e, rem_add hn _ (ndvd_mul_right _ _)]

theorem rem_congr (hn : 0<n) (x : Nat) (h : a%n=b%n) :
    (a+x)%n=(b+x)%n := by rw [rem_sum hn a,rem_sum hn b,h]

theorem rem_finer (ht : 0<t) (hn : 0<n) (h : t ∣ n) (a : Nat) : (a%n)%t=a%t := by
  obtain ⟨q,e⟩ := mod_spec a n hn
  exact (rem_add ht _ (ndvd_trans h (ndvd_mul_right _ q))).symm.trans (congrArg (·%t) e.symm)

def bar (n a : Nat) := n-a%n

theorem bar_sum (hn : 0<n) (a : Nat) : a%n+bar n a=n :=
  nadd_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ hn))

theorem inv_dvd (hn : 0<n) (a : Nat) : n ∣ a+bar n a := by
  obtain ⟨q,hq⟩ := mod_spec a n hn
  refine ⟨q+1,?_⟩
  calc
    a+bar n a = n*q+a%n+bar n a := congrArg (·+bar n a) hq
    _ = n*(q+1) := by rw [Nat.add_assoc,bar_sum hn,Nat.mul_succ]

theorem rem_cancel (hn : 0<n) (x : Nat) (h : (a+x)%n=(b+x)%n) : a%n=b%n := by
  have e := rem_congr hn (bar n x) h
  rw [Nat.add_assoc,Nat.add_assoc,rem_plus hn _ (inv_dvd hn x),rem_plus hn _ (inv_dvd hn x)] at e
  exact e

theorem rem_inv (hn : 0<n) (h : n ∣ a+b) : b%n=(bar n a)%n := by
  apply rem_cancel hn a
  rw [Nat.add_comm b a,Nat.add_comm _ a,(rem0 hn).mpr h,(rem0 hn).mpr (inv_dvd hn a)]

theorem sub_pos0 (h : a<b) : 0 < b-a := by
  apply Nat.lt_of_add_lt_add_left (n:=a)
  rw [nadd_sub_of_le (Nat.le_of_lt h)]
  exact h

theorem sub_lt0 (h : 0<a) (e : a≤b) : b-a<b := by
  have z := Nat.add_lt_add_left h (b-a)
  rw [nsub_add_cancel e] at z
  exact z

def bp : Bool → Bool → BitPair
  | false,false => empty
  | false,true => down
  | true,false => up
  | true,true => full

def row (n a : Nat) (X : Cut) : BitPair :=
  if a%n=0 then empty else bp (X (a%n)) (X (bar n a))

theorem row_mod (X : Cut) (h : a%n=b%n) : row n a X = row n b X := by
  unfold row bar
  rw [h]

theorem row0 (hn : 0<n) (X : Cut) (h : n ∣ a) : row n a X=empty := by
  unfold row
  rw [ite_eq_left ((rem0 hn).mpr h)]

theorem row_in (X : Cut) (ha : 0<a) (hb : a<n) :
    row n a X=bp (X a) (X (n-a)) := by
  unfold row bar
  rw [small hb,ite_eq_right (Nat.ne_of_gt ha)]

theorem bp_flip (x y : Bool) : bp y x=flip (bp x y) := by cases x <;> cases y <;> rfl

theorem flip_flip (x : BitPair) : flip (flip x) = x := by cases x <;> rfl

theorem row_pair (X : Cut) (ha : 0<a) (hb : 0<b) (e : a+b=n) :
    row n a X=bp (X a) (X b) := by
  have u := Nat.add_lt_add_left hb a
  rw [e] at u
  rw [row_in X ha u, diff e]

theorem row_inv (hn : 0<n) (X : Cut) (h : n ∣ a+b) :
    row n b X=flip (row n a X) := by
  rw [row_mod X (rem_inv hn h)]
  cases Nat.eq_zero_or_pos (a%n) with
  | inl e =>
    rw [row0 hn X ((rem0 hn).mp e)]
    unfold bar
    rw [e,Nat.sub_zero,row0 hn X (ndvd_refl _)]
    rfl
  | inr e =>
    have f := sub_pos0 (Nat.mod_lt a hn)
    change 0 < bar n a at f
    rw [row_pair X f e ((Nat.add_comm _ _).trans (bar_sum hn a))]
    unfold row
    rw [ite_eq_right (Nat.ne_of_gt e),bp_flip]

theorem row_bar (hn : 0<n) (X : Cut) (a : Nat) :
    row n (bar n a) X=flip (row n a X) := row_inv hn X (inv_dvd hn a)

theorem size_flip (x : BitPair) : size (flip x)=size x := by cases x <;> rfl

theorem tri_flip (x y z : BitPair) : tri (flip x) (flip y) (flip z)=tri x y z := by
  cases x <;> cases y <;> cases z <;> rfl

theorem tri_swap (x y z : BitPair) : tri y x z=tri x y z := by
  cases x <;> cases y <;> cases z <;> rfl

theorem tag_two (X : Cut) (ha : 0<a) (hb : 0<b) (e : a+b=n) :
    tag n X [a,b] = size (row n a X) := by
  change bit (X (0+a)) * 1 + bit (X (0+b)) * 1 = _
  rw [Nat.zero_add,Nat.zero_add,row_pair X ha hb e]
  cases X a <;> cases X b <;> rfl

theorem tag_three (X : Cut) (ha : 0<a) (hb : 0<b) (hc : 0<c) (e : a+b+c=n) :
    tag n X [a,b,c] = tri (row n a X) (row n b X) (row n c X) := by
  have ab := Nat.lt_of_lt_of_le ha (Nat.le_add_right a b)
  have ac := Nat.lt_of_lt_of_le ha (Nat.le_add_right a c)
  have bc := Nat.lt_of_lt_of_le hb (Nat.le_add_right b c)
  rw [row_pair X ha bc ((Nat.add_assoc _ _ _).symm.trans e),
    row_pair X hb ac ((Nat.add_left_comm b a c).trans ((Nat.add_assoc _ _ _).symm.trans e)),
    row_pair X hc ab ((Nat.add_comm _ _).trans e)]
  let F := fun i j => bit (X (0+i)) * (bit (X (0+i+j)) * 1)
  change (F a b + (F b a + F b c)) + (F a c + (F c a + F c b)) = _
  unfold F
  rw [Nat.zero_add,Nat.zero_add,Nat.zero_add,Nat.add_comm b a,Nat.add_comm c a,Nat.add_comm c b]
  cases X a <;> cases X b <;> cases X c <;> cases X (a+b) <;> cases X (a+c) <;> cases X (b+c) <;> rfl

def C (n a : Nat) (X : Cut) := size (row n a X)
def T (n a b : Nat) (X : Cut) := tri (row n a X) (row n b X) (flip (row n (a+b) X))

def ThreeMean (n : Nat) (X : Cut) (Ys : List Cut) :=
  ∀ L, AllPos L → sumL L=n → Within n L.length → L.length≤3 →
    Mean X Ys (fun Y => tag n Y L)

theorem avg_C (hn : 0<n) (h : ThreeMean n X Ys) (a : Nat) : Mean X Ys (C n a) := by
  cases Nat.eq_zero_or_pos (a%n) with
  | inl e =>
    refine mean_transfer (mean_const _ _ 0) (fun Z => ?_)
    unfold C
    rw [row0 hn Z ((rem0 hn).mp e)]
    rfl
  | inr e =>
    have p : 0<bar n a := sub_pos0 (Nat.mod_lt a hn)
    refine mean_transfer (h [a%n,bar n a] ⟨e,p,True.intro⟩ (bar_sum hn a) (within_two n) (Nat.le_succ 2)) (fun Z => ?_)
    rw [tag_two Z e p (bar_sum hn a)]
    exact congrArg size (row_mod Z (small (Nat.mod_lt a hn)))

theorem T_small (hn : 0<n) (h : ThreeMean n X Ys) (ha : 0<a) (hb : 0<b)
    (e : a+b≤n) : Mean X Ys (T n a b) := by
  cases Nat.lt_or_eq_of_le e with
  | inl p =>
    have q := sub_pos0 p
    have r := nadd_sub_of_le e
    refine mean_transfer (h [a,b,n-(a+b)] ⟨ha,hb,q,True.intro⟩
      ((Nat.add_assoc _ _ _).symm.trans r)
      (within_three (Nat.lt_of_le_of_lt (Nat.le_trans ha (Nat.le_add_right _ _)) p)) (Nat.le_refl 3)) (fun Z => ?_)
    rw [tag_three Z ha hb q r,row_inv hn Z (a:=a+b) (b:=n-(a+b)) (by rw [r];exact ndvd_refl _)]
    rfl
  | inr p =>
    have d : n ∣ a+b := by rw [p]; exact ndvd_refl _
    refine mean_transfer (avg_C hn h a) (fun Z => ?_)
    unfold T C
    rw [row_inv hn Z d,row0 hn Z d]
    cases row n a Z <;> rfl

theorem T_inv (hn : 0<n) (Z : Cut) (a b : Nat) :
    T n (bar n a) (bar n b) Z = T n a b Z := by
  have d : n ∣ (a+b)+(bar n a+bar n b) := by
    rw [quad]
    exact ndvd_add (inv_dvd hn a) (inv_dvd hn b)
  unfold T
  rw [row_inv hn Z d,row_bar hn Z,row_bar hn Z,tri_flip]

theorem T_swap (Z : Cut) (n a b : Nat) : T n b a Z = T n a b Z := by
  unfold T
  rw [Nat.add_comm b a,tri_swap]

theorem T_of_zero (hn : 0<n) (Z : Cut) (e : a%n=0) (b : Nat) :
    C n b Z = T n a b Z := by
  unfold T C
  rw [row0 hn Z ((rem0 hn).mp e),row_mod Z (rem_add hn b ((rem0 hn).mp e))]
  cases row n b Z <;> rfl

theorem avg_T (hn : 0<n) (h : ThreeMean n X Ys) (a b : Nat) : Mean X Ys (T n a b) := by
  cases Nat.eq_zero_or_pos (a%n) with
  | inl e => exact mean_transfer (avg_C hn h b) (fun Z => T_of_zero hn Z e b)
  | inr ha =>
    cases Nat.eq_zero_or_pos (b%n) with
    | inl e =>
      exact mean_transfer (avg_C hn h a) (fun Z => (T_of_zero hn Z e a).trans (T_swap Z n a b))
    | inr hb =>
      cases Nat.le_total (a%n+b%n) n with
      | inl e =>
        refine mean_transfer (T_small hn h ha hb e) (fun Z => ?_)
        unfold T
        rw [row_mod Z (small (Nat.mod_lt a hn)),row_mod Z (small (Nat.mod_lt b hn)),
          row_mod Z (rem_sum hn a b).symm]
      | inr e =>
        have u : bar n a + bar n b ≤ n := by
          have v := Nat.add_le_add_right e (bar n a+bar n b)
          rw [quad (a%n),bar_sum hn,bar_sum hn] at v
          exact Nat.le_of_not_lt (fun bad => Nat.not_lt_of_ge v (Nat.add_lt_add_left bad n))
        exact mean_transfer (T_small hn h (sub_pos0 (Nat.mod_lt a hn))
          (sub_pos0 (Nat.mod_lt b hn)) u) (fun Z => T_inv hn Z a b)

theorem singleton_rigid (hn : 0<n) (h : ThreeMean n X Ys) (hy : Y ∈ Ys)
    (p : row n a X=up) : C n a Y=1 := by
  obtain ⟨l,e⟩ := split_member hy
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ n =>
    let N := n+1
    let delta := fun i j (Z : Cut) => flip (row N (i+bar N j) Z)
    apply cyclic_singletons (b:=Y) (xs:=l) (o:=X) n (row N) delta
      (fun i => row0 hn X (ndvd_mul_left N i))
      (fun i => balanced_at (avg_C hn h i) e) _ _ _ a p
    · intro i j
      apply balanced_at _ e
      exact mean_transfer (avg_C hn h (i+bar N j)) (fun Z => (size_flip _).symm)
    · intro i j
      apply balanced_at _ e
      exact mean_transfer (avg_T hn h i j) (fun Z => by unfold T; rw [Nat.add_comm i j])
    · intro i j
      apply balanced_at _ e
      exact mean_transfer (avg_T hn h i (bar N j)) (fun Z => by unfold T; rw [row_bar hn Z])

theorem C_le (x : BitPair) : size x ≤ 2 := by cases x <;> decide

theorem size_three (hn : 0<n) (h : ThreeMean n X Ys) (hy : Y ∈ Ys) (a : Nat) :
    size (row n a Y) = size (row n a X) := by
  change C n a Y = C n a X
  cases e : row n a X with
  | empty =>
    apply avg_endpoint (avg_C hn h a) _ Y hy
    right
    intro Z _
    unfold C; rw [e]
    exact Nat.zero_le _
  | full =>
    apply avg_endpoint (avg_C hn h a) _ Y hy
    left
    intro Z _
    unfold C; rw [e]
    exact C_le _
  | up =>
    have p := singleton_rigid hn h hy e
    unfold C at *
    rw [p,e];rfl
  | down =>
    have p := singleton_rigid hn h hy (a:=bar n a) (by rw [row_bar hn X,e];rfl)
    unfold C at *
    rw [row_bar hn Y,size_flip] at p
    rw [p,e]; rfl

def otherT (x y z : BitPair) : Nat :=
  if size x + size y + size z = 3 then
    if tri x y z=0 then 2 else 0
  else if size x + size y + size z = 2 then
    if tri x y z=0 then 1 else 0
  else if tri x y z=2 then 3 else 2

theorem size_cases (x y : BitPair) (h : size y = size x) : y=x ∨ y=flip x := by
  revert h; cases x <;> cases y <;> first | exact fun _ => .inl rfl | exact fun _ => .inr rfl | exact fun h => False.elim (show False from (by revert h; decide))

theorem tri_choice (x y z u v w : BitPair)
    (i : size u = size x) (j : size v = size y) (k : size w = size z) :
    tri u v w = tri x y z ∨ tri u v w = otherT x y z := by
  cases size_cases x u i <;> cases size_cases y v j <;> cases size_cases z w k <;>
    subst u <;> subst v <;> subst w <;> clear i j k <;>
    cases x <;> cases y <;> cases z <;> decide

theorem tri_three (hn : 0<n) (h : ThreeMean n X Ys) (hy : Y ∈ Ys) (a b : Nat) :
    T n a b Y = T n a b X := by
  refine avg_two (avg_T hn h a b) (otherT (row n a X) (row n b X) (flip (row n (a+b) X))) ?_ Y hy
  intro Z hz
  exact tri_choice _ _ _ _ _ _ (size_three hn h hz a) (size_three hn h hz b)
    (by rw [size_flip,size_flip,size_three hn h hz])

-- A column can be read from one equality of reflected rows on the given family.
def ReadsPair (n : Nat) (X : Cut) (Ys : List Cut) (L : Parts) (i j : Nat) : Prop :=
  ∀ U, U ∈ X::Ys → ∀ V, V ∈ X::Ys →
    ((row n i U=row n j U) ↔ (row n i V=row n j V)) → tag n U L=tag n V L

-- Only the three-part data and the columns reading one relative orientation
-- are ever used in the descent. This remains true on an arbitrary subfamily.
def Tests (n : Nat) (X : Cut) (Ys : List Cut) :=
  ∀ L, AllPos L → sumL L=n → Within n L.length →
    (L.length≤3 ∨ ∃ i j, ReadsPair n X Ys L i j) → Mean X Ys (fun Y => tag n Y L)

theorem tests_short (h : Short n X Ys) : Tests n X Ys :=
  fun L p e b _ => h L p e b

theorem tests_map {n q : Nat} {A B : Parts} (f : Cut → Cut) (g : Nat → Nat)
    (v : ∀ Y, tag n Y A=tag q (f Y) B)
    (w : ∀ Y i j, (row q i (f Y)=row q j (f Y)) ↔ (row n (g i) Y=row n (g j) Y))
    (len : A.length=B.length)
    (h : B.length≤3 ∨ ∃ i j, ReadsPair q (f X) (Ys.map f) B i j) :
    A.length≤3 ∨ ∃ i j, ReadsPair n X Ys A i j := by
  cases h with
  | inl e => exact .inl (len.symm ▸ e)
  | inr z =>
    obtain ⟨i,j,t⟩ := z
    right
    refine ⟨g i,g j,?_⟩
    intro U u V r same
    rw [v,v]
    exact t (f U) (map_mem _ _ u) (f V) (map_mem _ _ r)
      ((w U i j).trans (same.trans (w V i j).symm))

theorem size_rigid (hn : 0<n) (h : Tests n X Ys) (hy : Y ∈ Ys) (a : Nat) :
    size (row n a Y) = size (row n a X) :=
  size_three hn (fun L p e b l => h L p e b (.inl l)) hy a
theorem T_rigid (hn : 0<n) (h : Tests n X Ys) (hy : Y ∈ Ys) (a b : Nat) :
    T n a b Y = T n a b X :=
  tri_three hn (fun L p e v l => h L p e v (.inl l)) hy a b
end RibbonSchur
