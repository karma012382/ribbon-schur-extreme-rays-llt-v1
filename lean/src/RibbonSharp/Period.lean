import RibbonSharp.Ladder
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
-- Derived by tools/derive.py from the sealed base sources: only the length budget changes
-- (Tests and Pos below); the remaining text of each proof is the base text.
namespace RibbonSharp
open RibbonSchur RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n a b c d m t k L s u w z q j i : Nat} {X Y : Cut} {Ys : List Cut} {A B R W : Parts} {f : Nat → BitPair}

def Tests (n : Nat) (X : Cut) (Ys : List Cut) :=
  ∀ L, AllPos L → sumL L=n → Fit n L.length → Mean X Ys (fun Y => tag n Y L)

theorem size_rigid (hn : 0<n) (h : Tests n X Ys) (hy : Y ∈ Ys) (a : Nat) :
    size (row n a Y) = size (row n a X) :=
  size_three hn (fun L p e _ l => h L p e (.inl l)) hy a
theorem T_rigid (hn : 0<n) (h : Tests n X Ys) (hy : Y ∈ Ys) (a b : Nat) :
    T n a b Y = T n a b X :=
  tri_three hn (fun L p e _ l => h L p e (.inl l)) hy a b

theorem U_odd (hn : 0<n) (h : Tests n X Ys) (u : U n X Ys a) : G n X a ≠ empty := by
  obtain ⟨Z,hz,k⟩ := u
  intro e
  cases size_cases _ _ (size_rigid hn h hz a) with
  | inl p => exact k p
  | inr p => exact k (p.trans (sg_even _ e))

theorem fixed_even (hn : 0<n) (h : Tests n X Ys) (hy : Y ∈ Ys)
    (e : G n X a=empty) : row n a Y=row n a X :=
  fixed_of (fun u => U_odd hn h u e) hy

theorem U_shift (hn : 0<n) (h : Tests n X Ys) (u : U n X Ys b)
    (i : ¬ U n X Ys a) (j : ¬ U n X Ys (a+b)) : G n X (a+b)=G n X a := by
  apply move_table _ _ _ (U_odd hn h u)
  obtain ⟨Z,hz,k⟩ := u
  have e := T_rigid hn h hz b a
  have f := (size_cases _ _ (size_rigid hn h hz b)).resolve_left k
  unfold T at e
  rw [Nat.add_comm b a,f,fixed_of i hz,fixed_of j hz] at e
  exact e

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
end RibbonSharp
