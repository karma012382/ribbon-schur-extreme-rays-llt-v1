import RibbonSchur.Low
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSchur
open RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k : Nat} {X Y : Cut} {Ys : List Cut}

def codeBP (x : BitPair) := l x + 2*r x
def decodeBP : Nat → BitPair
  | 0 => empty
  | 1 => up
  | 2 => down
  | _ => full
theorem bp_decode (x : BitPair) : decodeBP (codeBP x) = x := by cases x <;> rfl
instance bpDec : DecidableEq BitPair := fun x y =>
  match Nat.decEq (codeBP x) (codeBP y) with
  | isTrue e => isTrue ((bp_decode x).symm.trans ((congrArg decodeBP e).trans (bp_decode y)))
  | isFalse e => isFalse (fun h => e (congrArg codeBP h))

def sg : BitPair → BitPair
  | up => up
  | down => down
  | _ => empty

def G (n : Nat) (X : Cut) (a : Nat) := sg (row n a X)
def U (n : Nat) (X : Cut) (Ys : List Cut) (a : Nat) : Prop :=
  ∃ Y, Y ∈ Ys ∧ row n a Y ≠ row n a X

def Per {α : Type} (f : Nat → α) (m : Nat) := ∀ a, f (a+m)=f a
def Odd (f : Nat → BitPair) (m : Nat) :=
  ∀ a b, m ∣ a+b → f b=flip (f a)
def Generated (S : Nat → Prop) (m : Nat) :=
  ∀ f : Nat → BitPair, (∀ u, S u → Per f u) → Per f m

theorem branch {P : Prop} (a : P → False) (b : (¬ P) → False) : False := b a

theorem least0 (P : Nat → Prop) (d : Nat) (hd : P d)
    (k : ∀ a, a≤d → P a → (∀ b, b<a → ¬ P b) → False) : False := by
  induction d using nat_strong with
  | h d ih =>
    apply k d (Nat.le_refl _) hd
    intro a ha u
    exact ih a ha u (fun b hb => k b (Nat.le_trans hb (Nat.le_of_lt ha)))

theorem per_mul {α : Type} {f : Nat → α} (p : Per f m) (h : m ∣ a) : Per f a := by
  obtain ⟨i,rfl⟩ := h
  intro x
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.mul_succ,← Nat.add_assoc,p _,ih]

theorem per_mod {α : Type} {f : Nat → α} (hm : 0<m) (p : Per f m) (a : Nat) :
    f a=f (a%m) := by
  obtain ⟨i,e⟩ := mod_spec a m hm
  exact (congrArg f (e.trans (Nat.add_comm _ _))).trans (per_mul p (ndvd_mul_right _ i) _)

theorem per_congr {α : Type} {f : Nat → α} (hm : 0<m) (p : Per f m) (e : a%m=b%m) :
    f a=f b := (per_mod hm p _).trans ((congrArg f e).trans (per_mod hm p _).symm)

theorem per_gcd {α : Type} {f : Nat → α} (p : Per f m) (q : Per f n) :
    Per f (Nat.gcd m n) := by
  induction m,n using gcd_ind with
  | h0 n => rw [gcd_zero_left]; exact q
  | h1 m n hm ih =>
    rw [gcd_step _ _ hm]
    apply ih _ p
    intro x
    exact (per_congr hm p (a:=x+n%m) (b:=x+n)
      (by rw [rem_sum hm x (n%m),small (Nat.mod_lt n hm),← rem_sum hm])).trans (q x)

theorem sg_flip (x : BitPair) : sg (flip x)=flip (sg x) := by cases x <;> rfl
theorem sg_fixed (x : BitPair) (h : x=flip x) : sg x=empty := by
  revert h; cases x <;> decide
theorem sg_idem (x : BitPair) : sg (sg x)=sg x := by cases x <;> rfl
theorem sg_odd (x : BitPair) (h : sg x ≠ empty) : sg x=x := by
  cases x <;> first | rfl | exact False.elim (h rfl)
theorem sg_even (x : BitPair) (h : sg x = empty) : flip x=x := by
  revert h; cases x <;> decide

theorem G_inv (hn : 0<n) (X : Cut) (h : n ∣ a+b) :
    G n X b=flip (G n X a) := by unfold G; rw [row_inv hn X h,sg_flip]

theorem G_neg (hn : 0<n) (X : Cut) (a : Nat) :
    G n X (bar n a)=flip (G n X a) := G_inv hn X (inv_dvd hn a)

theorem G_mod (X : Cut) (e : a%n=b%n) : G n X a=G n X b := congrArg sg (row_mod X e)

theorem U_mod (h : U n X Ys a) (e : a%n=b%n) : U n X Ys b := by
  obtain ⟨Z,hz,u⟩ := h
  exact ⟨Z,hz,fun p => u ((row_mod Z e).trans (p.trans (row_mod X e).symm))⟩

theorem U_neg (hn : 0<n) (h : U n X Ys a) (e : n ∣ a+b) : U n X Ys b := by
  obtain ⟨Z,hz,u⟩ := h
  refine ⟨Z,hz,fun p => u ?_⟩
  rw [row_inv hn X e,row_inv hn Z e] at p
  exact (flip_flip _).symm.trans ((congrArg RibbonSchur.Pairs.flip p).trans (flip_flip _))

theorem U_off (hn : 0<n) (h : U n X Ys a) : ¬ n ∣ a := by
  obtain ⟨Z,_,u⟩ := h
  exact fun p => u ((row0 hn Z p).trans (row0 hn X p).symm)

theorem U_pos (hn : 0<n) (h : U n X Ys a) : 0<a :=
  Nat.pos_of_ne_zero (fun e => U_off hn h (e.symm ▸ ndvd_zero _))

theorem fixed_of (h : ¬ U n X Ys a) (hy : Y ∈ Ys) : row n a Y=row n a X := by
  cases bpDec (row n a Y) (row n a X) with
  | isTrue e => exact e
  | isFalse e => exact False.elim (h ⟨Y,hy,e⟩)

theorem U_odd (hn : 0<n) (h : Tests n X Ys) (u : U n X Ys a) : G n X a ≠ empty := by
  obtain ⟨Z,hz,k⟩ := u
  intro e
  cases size_cases _ _ (size_rigid hn h hz a) with
  | inl p => exact k p
  | inr p => exact k (p.trans (sg_even _ e))

theorem fixed_even (hn : 0<n) (h : Tests n X Ys) (hy : Y ∈ Ys)
    (e : G n X a=empty) : row n a Y=row n a X :=
  fixed_of (fun u => U_odd hn h u e) hy

theorem move_table (x y z : BitPair) (h : sg x ≠ empty)
    (e : tri (flip x) y (flip z) = tri x y (flip z)) : sg z=sg y := by
  cases x <;> first | exact False.elim (h rfl) |
    (cases y <;> cases z <;> first | rfl | revert e; decide)

theorem U_shift (hn : 0<n) (h : Tests n X Ys) (u : U n X Ys b)
    (i : ¬ U n X Ys a) (j : ¬ U n X Ys (a+b)) : G n X (a+b)=G n X a := by
  apply move_table _ _ _ (U_odd hn h u)
  obtain ⟨Z,hz,k⟩ := u
  have e := T_rigid hn h hz b a
  have f := (size_cases _ _ (size_rigid hn h hz b)).resolve_left k
  unfold T at e
  rw [Nat.add_comm b a,f,fixed_of i hz,fixed_of j hz] at e
  exact e

variable {f : Nat → BitPair}

theorem odd_extend (hm : 0<m) (p : Per f m) (z : f 0=empty)
    (anti : ∀ i j, 0<i → 0<j → i+j=m → f j=flip (f i)) : Odd f m := by
  intro a b e
  rw [per_congr hm p (rem_inv hm e),per_mod hm p a]
  cases Nat.eq_zero_or_pos (a%m) with
  | inl u =>
    unfold bar
    rw [u,Nat.sub_zero,← Nat.zero_add m,p 0,z]; rfl
  | inr u => exact anti _ _ u (sub_pos0 (Nat.mod_lt a hm)) (bar_sum hm a)

theorem step_zero (hm : 0<m) (po : Odd f m) (id : ∀ a, sg (f a)=f a)
    (hd : ¬ m ∣ d)
    (step : ∀ a, ¬ m ∣ a → ¬ m ∣ a+d → f (a+d)=f a) : f d=empty := by
  let P := fun j : Nat => ((j+1)*d)%m=0
  have init : P (m-1) := by
    unfold P
    rw [nsub_add_cancel hm]
    exact (rem0 hm).mpr (ndvd_mul_right _ _)
  obtain ⟨j,_,hj,before⟩ := nat_least P init
  have e := (rem0 hm).mp hj
  cases j with
  | zero =>
    rw [Nat.one_mul] at e
    exact False.elim (hd e)
  | succ j =>
    have path (i : Nat) (hi : i≤j) : f ((i+1)*d)=f d := by
      induction i with
      | zero => rw [Nat.one_mul]
      | succ i ih =>
        have u : ¬ m ∣ (i+1)*d := fun h =>
          before i (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_of_le hi)) ((rem0 hm).mpr h)
        have v : ¬ m ∣ (i+1)*d+d := by
          rw [← Nat.succ_mul]
          exact fun h => before _ (Nat.lt_succ_of_le hi) ((rem0 hm).mpr h)
        rw [Nat.succ_mul,step _ u v,ih (Nat.le_trans (Nat.le_succ _) hi)]
    rw [Nat.succ_mul] at e
    have q := po _ _ e
    rw [path j (Nat.le_refl _)] at q
    exact (id d).symm.trans (sg_fixed _ q)

theorem cj_step (hm : 0<m) (p : Per f m) (po : Odd f m) (z : f 0=empty)
    (id : ∀ a, sg (f a)=f a) (hd : ¬ m ∣ d)
    (step : ∀ a, ¬ m ∣ a → ¬ m ∣ a+d → f (a+d)=f a) : Per f (Nat.gcd d m) := by
  have q := step_zero hm po id hd step
  apply per_gcd _ p
  intro i
  cases Nat.decEq (i%m) 0 with
  | isTrue e =>
    rw [per_congr hm p (rem_add hm d ((rem0 hm).mp e)),per_mod hm p i,e,z,q]
  | isFalse e =>
    cases Nat.decEq ((i+d)%m) 0 with
    | isTrue b =>
      have u := (rem0 hm).mp b
      rw [per_mod hm p (i+d),b,z,po d i (by rw [Nat.add_comm]; exact u),q]
      rfl
    | isFalse b => exact step i (fun h => e ((rem0 hm).mpr h)) (fun h => b ((rem0 hm).mpr h))

theorem reflect_U (hn : 0<n) (h : Tests n X Ys) (u : U n X Ys d)
    (i : ¬ U n X Ys a) (j : ¬ U n X Ys b) (e : a+b=d) : G n X b=flip (G n X a) := by
  have w : ¬ U n X Ys (bar n a) :=
    fun h => i (U_neg hn h (by rw [Nat.add_comm]; exact inv_dvd hn a))
  have v : (bar n a+d)%n=b%n := by
    rw [← e,← Nat.add_assoc,Nat.add_comm _ a,rem_add hn _ (inv_dvd hn a)]
  exact (G_mod X v).symm.trans
    ((U_shift hn h u w (fun h => j (U_mod h v))).trans (G_neg hn X a))

theorem extend_prefix (hn : 0<n) (h : Tests n X Ys)
    (u : U n X Ys b) (v : m ∣ b) (p : Per f m)
    (old : ∀ a, a<b → ¬ m ∣ a → G n X a=f a)
    (bound : ∀ a, a<d → U n X Ys a → m ∣ a) :
    ∀ a, a<d → ¬ m ∣ a → G n X a=f a := by
  intro a
  induction a using nat_strong with
  | h a ih =>
    intro ha off
    cases Nat.lt_or_ge a b with
    | inl r => exact old a r off
    | inr r =>
      obtain ⟨j,e⟩ := Nat.le.dest r
      rw [Nat.add_comm] at e
      have lt := Nat.add_lt_add_left (U_pos hn u) j
      rw [e] at lt
      have lt' := Nat.lt_trans lt ha
      have no : ¬ m ∣ j := fun x => off (e ▸ ndvd_add x v)
      have y := U_shift hn h u (a:=j) (fun x => no (bound j lt' x))
        (by rw [e]; exact fun x => off (bound a ha x))
      rw [← e,y,ih j lt lt' no,per_mul p v j]

theorem new_step (hm : 0<m) (md : m<d) (p : Per f m) (po : Odd f m)
    (anti : ∀ i j, 0<i → 0<j → i+j=d → ¬ m ∣ i → ¬ m ∣ j → f j=flip (f i)) :
    ∀ a, ¬ m ∣ a → ¬ m ∣ a+d → f (a+d)=f a := by
  intro a u v
  let i := bar m a
  have hi : 0<i := sub_pos0 (Nat.mod_lt a hm)
  have id : i<d := Nat.lt_trans (sub_lt0
    (Nat.pos_of_ne_zero (fun e => u ((rem0 hm).mp e))) (Nat.le_of_lt (Nat.mod_lt a hm))) md
  have e : i+(d-i)=d := nadd_sub_of_le (Nat.le_of_lt id)
  have zero : m ∣ a+i := inv_dvd hm a
  have w : ¬ m ∣ i := fun r => u (ndvd_add_cancel r (by rw [Nat.add_comm]; exact zero))
  have q : (a+d)%m=(d-i)%m := by
    have h : a+d = a+i+(d-i) := by rw [Nat.add_assoc,e]
    exact (congrArg (·%m) h).trans (rem_add hm _ zero)
  have l : ¬ m ∣ d-i := fun r => v ((rem0 hm).mp (q.trans ((rem0 hm).mpr r)))
  rw [per_congr hm p q,anti i _ hi (sub_pos0 id) e w l,po a i zero,flip_flip]

theorem odd_divisor (hm : 0<m) (ht : 0<t) (v : t ∣ m) (p : Per f t) (o : Odd f m) : Odd f t := by
  intro a b e
  have b' := ndvd_trans v (inv_dvd hm a)
  exact (per_congr ht p ((rem_inv ht e).trans (rem_inv ht b').symm)).trans (o _ _ (inv_dvd hm a))

theorem gcd_strict (hm : 0<m) (u : ¬ m ∣ d) : Nat.gcd d m < m := by
  have v := gcd_dvd d m
  exact Nat.lt_of_le_of_ne (ndvd_le v.2 hm) (fun e => u (e ▸ v.1))

-- The auxiliary odd function remains fixed as the moduli get smaller.
theorem cj_descent (hn : 0<n) (h : Tests n X Ys)
    (z : f 0=empty) (id : ∀ a, sg (f a)=f a) (hk : f k ≠ empty)
    (finish : ∀ t, 0<t → (∀ a, U n X Ys a → t ∣ a) →
      Generated (U n X Ys) t → ¬ t ∣ k → False)
    (hm : 0<m) (p : Per f m) (o : Odd f m) (gen : Generated (U n X Ys) m)
    (u : U n X Ys b) (old : ∀ a, a≤b → U n X Ys a → m ∣ a)
    (eq : ∀ a, a<b → ¬ m ∣ a → G n X a=f a) : False := by
  induction m using nat_strong generalizing b with
  | h m ih =>
    refine branch (P:=∃ a, U n X Ys a ∧ ¬ m ∣ a) ?_ ?_
    · rintro ⟨d,hd⟩
      refine least0 (fun a => U n X Ys a ∧ ¬ m ∣ a) d hd ?_
      rintro r _ ⟨ur,nr⟩ low
      have br : b<r := Nat.lt_of_not_ge (fun v => nr (old r v ur))
      have mb := old b (Nat.le_refl _) u
      have mr := Nat.lt_of_le_of_lt (ndvd_le mb (U_pos hn u)) br
      have before (a : Nat) (ha : a<r) (v : U n X Ys a) : m ∣ a := by
        cases Nat.decEq (a%m) 0 with
        | isTrue e => exact (rem0 hm).mp e
        | isFalse e => exact False.elim (low _ ha ⟨v,fun u => e ((rem0 hm).mpr u)⟩)
      have grow := extend_prefix hn h u mb p eq before
      have step : Per f (Nat.gcd r m) := by
        apply cj_step hm p o z id nr
        apply new_step hm mr p o
        intro i j hi hj e mi mj
        have ir := Nat.add_lt_add_left hj i
        have jr := Nat.add_lt_add_right hi j
        rw [e] at ir
        rw [Nat.zero_add,e] at jr
        rw [← grow i ir mi,← grow j jr mj]
        exact reflect_U hn h ur (fun v => mi (before i ir v)) (fun v => mj (before j jr v)) e
      have gp := gcd_pos_right r hm
      have dv := gcd_dvd r m
      refine ih _ (gcd_strict hm nr) gp step (odd_divisor hm gp dv.2 step o) ?_ ur ?_ ?_
      · exact fun w hw => per_gcd (hw _ ur) (gen w hw)
      · intro a ha v
        cases Nat.lt_or_eq_of_le ha with
        | inl q => exact ndvd_trans dv.2 (before a q v)
        | inr q => rw [q]; exact dv.1
      · exact fun a ha off => grow _ ha (fun e => off (ndvd_trans dv.2 e))
    · intro no
      apply finish m hm _ gen
      · intro dv
        have v := per_mul p dv 0
        rw [Nat.zero_add,z] at v
        exact hk v
      · intro a ua
        cases Nat.decEq (a%m) 0 with
        | isTrue e => exact (rem0 hm).mp e
        | isFalse e => exact False.elim (no ⟨a,ua,fun v => e ((rem0 hm).mpr v)⟩)

theorem t0_not_dvd_k (hn : 0<n) (h : Tests n X Ys)
    (hk : G n X k ≠ empty) (first : ∀ a, U n X Ys a → k<a) (exist : U n X Ys a)
    (finish : ∀ t, 0<t → t<n → t ∣ n → (∀ a, U n X Ys a → t ∣ a) →
      Generated (U n X Ys) t → ¬ t ∣ k → False) : False := by
  have u := U_mod exist (small (Nat.mod_lt a hn)).symm
  refine least0 _ _ u ?_
  intro m ml um early
  have mp := U_pos hn um
  have mn := Nat.lt_of_le_of_lt ml (Nat.mod_lt a hn)
  let f := fun i => G n X (i%m)
  have z : f 0=empty := by
    unfold f G
    rw [small mp,row0 hn X (ndvd_zero _)]
    rfl
  have p : Per f m := fun i => congrArg (G n X) (rem_plus mp i (ndvd_refl _))
  have o : Odd f m := by
    apply odd_extend mp p z
    intro i j hi hj e
    have im := Nat.add_lt_add_left hj i
    have jm := Nat.add_lt_add_right hi j
    rw [Nat.add_zero,e] at im
    rw [Nat.zero_add,e] at jm
    unfold f
    rw [small im,small jm]
    exact reflect_U hn h um (early i im) (early j jm) e
  have k0 : f k ≠ empty := by unfold f; rw [small (first m um)]; exact hk
  apply cj_descent hn h z (fun _ => sg_idem _) k0 _ mp p o (fun _ hf => hf _ um) um
  · intro x e ux
    cases Nat.lt_or_eq_of_le e with
    | inl r => exact False.elim (early x r ux)
    | inr r => rw [r]; exact ndvd_refl _
  · intro i r _
    exact (congrArg (G n X) (small r)).symm
  · intro t tp allU gen off
    have divm := allU _ um
    have inv := allU _ (U_neg hn um (inv_dvd hn m))
    have e := bar_sum hn m
    rw [small mn] at e
    exact finish _ tp (Nat.lt_of_le_of_lt (ndvd_le divm mp) mn)
      (e ▸ ndvd_add divm inv) allU gen off
end RibbonSchur
