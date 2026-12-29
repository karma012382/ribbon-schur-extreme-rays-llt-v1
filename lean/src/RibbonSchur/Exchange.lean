import RibbonSchur.Levels
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 5000000
namespace RibbonSchur
open Algebra

namespace Exchange
variable {R : Type} [OrderedField R] {c k i s : Nat} {X : Cut} {L : Parts}
-- Four compositions of weight c+3. A and C have one cut each.
def A : Cut := fun i => decide (i=1)
def B : Cut := fun i => decide (i=1 ∨ i=2)
def C : Cut := fun i => decide (i=2)
def D (c : Nat) : Cut := fun i => decide (i=1 ∨ i=c+1)

theorem rest (k : Nat) (F : Parts → Nat) (h : ∀ j, s+i≤j → X j=false) :
    subsets X k s i F=F [i+k] := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [subsets,h _ (Nat.le_refl _),bit,Nat.zero_mul,Nat.add_zero,ih,Nat.succ_add]
    · rfl
    intro j p
    exact h j (Nat.le_trans (Nat.le_succ _) p)

theorem last (F : Parts → Nat) (u : X (s+i+k)=true)
    (h : ∀ j, s+i≤j → j<s+i+k → X j=false) :
    subsets X (k+1) s i F=F [i+k+1]+F [i+k,1] := by
  induction k generalizing i with
  | zero => rw [Nat.add_zero] at u; rw [subsets,u,bit,Nat.one_mul]; rfl
  | succ k ih =>
    rw [subsets,h _ (Nat.le_refl _) (Nat.lt_succ_of_le (Nat.le_add_right _ _)),
      bit,Nat.zero_mul,Nat.add_zero,ih,Nat.succ_add i]
    · rfl
    · rw [← Nat.add_assoc s i 1,Nat.succ_add (s+i)]; exact u
    · intro j p l
      rw [← Nat.add_assoc s i 1,Nat.succ_add (s+i)] at l
      exact h j (Nat.le_trans (Nat.le_succ _) p) l

theorem rank_rest (k : Nat) (h : ∀ j, i≤j → X j=false) : rank X k i=0 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [rank_bit,h i (Nat.le_refl _),bit,Nat.zero_add]
    exact ih (fun j u => h _ (Nat.le_trans (Nat.le_succ _) u))

theorem rank_last (u : X (i+k)=true) (h : ∀ j, i≤j → j<i+k → X j=false) :
    rank X (k+1) i=1 := by
  induction k generalizing i with
  | zero => rw [Nat.add_zero] at u; rw [rank_bit,u]; rfl
  | succ k ih =>
    rw [rank_bit,h _ (Nat.le_refl _) (Nat.lt_succ_of_le (Nat.le_add_right _ _)),bit,Nat.zero_add]
    apply ih
    · rw [Nat.succ_add]; exact u
    · intro j v w
      rw [Nat.succ_add] at w
      exact h j (Nat.le_trans (Nat.le_succ _) v) w

theorem stopA (j : Nat) (h : 3≤j) : A j=false :=
  decide_eq_false (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1<3) h))
theorem stopB (j : Nat) (h : 3≤j) : B j=false :=
  decide_eq_false (fun e : j=1 ∨ j=2 => e.elim
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1<3) h)) (Nat.ne_of_gt h))
theorem stopC (j : Nat) (h : 3≤j) : C j=false := decide_eq_false (Nat.ne_of_gt h)
theorem hitD (c : Nat) : D (c+1) (2+c)=true :=
  decide_eq_true (show 2+c=1 ∨ 2+c=c+1+1 from .inr (Nat.add_comm _ _))
theorem stopD (j : Nat) (h : 2≤j) (w : j<2+c) : D (c+1) j=false :=
  decide_eq_false (fun e : j=1 ∨ j=c+1+1 => e.elim (Nat.ne_of_gt h)
    (Nat.ne_of_lt (by rw [Nat.add_comm 2 c] at w; exact w)))

theorem ranks (c : Nat) :
    rank A (c+2) 1=1 ∧ rank B (c+2) 1=2 ∧ rank C (c+2) 1=1 ∧ rank (D (c+1)) (c+2) 1=2 := by
  have d := rank_last (i:=2) (k:=c) (hitD c) stopD
  refine ⟨?_,?_,?_,?_⟩
  · rw [rank_bit,rank_bit,rank_rest _ stopA]; rfl
  · rw [rank_bit,rank_bit,rank_rest _ stopB]; rfl
  · rw [rank_bit,rank_bit,rank_rest _ stopC]; rfl
  · rw [rank_bit,d]; rfl

theorem single_steps (c : Nat) (F : Parts → Nat) :
    subsets A (c+2) 0 1 F=F [c+3]+F [1,c+2] ∧
    subsets B (c+2) 0 1 F=F [c+3]+F [2,c+1]+(F [1,c+2]+F [1,1,c+1]) ∧
    subsets C (c+2) 0 1 F=F [c+3]+F [2,c+1] ∧
    subsets (D (c+1)) (c+2) 0 1 F=F [c+3]+F [c+2,1]+(F [1,c+2]+F [1,c+1,1]) := by
  have aux (X : Cut) (r : ∀ j, 3≤j → X j=false) (s i : Nat) (e : s+i=2) (g : Parts → Nat) :
      subsets X (c+1) s i g = g [i+1+c]+bit (X 2)*g [i,1+c] := by
    rw [subsets,e,rest _ _ (X:=X) (s:=s) (i:=i+1) (by
          intro j h; rw [← Nat.add_assoc,e] at h; exact r j h),
        rest _ _ (X:=X) (s:=2) (i:=1) r]
  have u := last (s:=0) (i:=2) (k:=c) F (hitD c) stopD
  have v := last (s:=1) (i:=1) (k:=c) (fun t => F (1::t)) (hitD c) stopD
  refine ⟨?_,?_,?_,?_⟩
  · rw [subsets,aux A stopA 0 2 rfl,aux A stopA 1 1 rfl,
        show bit (A 1)=1 from rfl,show bit (A 2)=0 from rfl,
        Nat.zero_mul,Nat.zero_mul,Nat.one_mul,Nat.add_comm 3 c,Nat.add_comm 2 c]; rfl
  · rw [subsets,aux B stopB 0 2 rfl,aux B stopB 1 1 rfl,
        show bit (B 1)=1 from rfl,show bit (B 2)=1 from rfl,
        Nat.one_mul,Nat.one_mul,Nat.one_mul,Nat.add_comm 3 c,Nat.add_comm 2 c,Nat.add_comm 1 c]
  · rw [subsets,aux C stopC 0 2 rfl,show bit (C 1)=0 from rfl,
        show bit (C 2)=1 from rfl,Nat.zero_mul,Nat.one_mul,Nat.add_comm 3 c,Nat.add_comm 1 c]; rfl
  · rw [subsets,u,show bit (D (c+1) 1)=1 from rfl,Nat.one_mul,v,Nat.add_comm 2 c,Nat.add_comm 1 c]

def matchGap (L W : Parts) := bit (sameParts L W)

theorem perm_gap (L : Parts) {U V : Parts} (h : U.Perm V) :
    matchGap L U=matchGap L V := by
  unfold matchGap
  cases a : sameParts L U with
  | true => rw [same_iff.mpr ((same_iff.mp a).trans h)]
  | false =>
    cases b : sameParts L V with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true
        (a.symm.trans (same_iff.mpr ((same_iff.mp b).trans h.symm))))

theorem formulas (p : AllPos L) (s : sumL L=1+(c+2)) :
    count A L=matchGap L [c+3]+matchGap L [1,c+2] ∧
    count B L=matchGap L [c+3]+matchGap L [2,c+1]+(matchGap L [1,c+2]+matchGap L [1,1,c+1]) ∧
    count C L=matchGap L [c+3]+matchGap L [2,c+1] ∧
    count (D (c+1)) L=matchGap L [c+3]+matchGap L [1,c+2]+
      (matchGap L [1,c+2]+matchGap L [1,1,c+1]) := by
  rw [count_eq_subsets A _ L p s,count_eq_subsets B _ L p s,
      count_eq_subsets C _ L p s,count_eq_subsets (D (c+1)) _ L p s]
  have e := single_steps c (matchGap L)
  rw [perm_gap L (List.Perm.swap 1 (c+2) []),
      perm_gap L ((List.Perm.swap 1 (c+1) []).cons 1)] at e
  exact e

theorem unsigned_exchange (p : AllPos L) (s : sumL L=1+(c+2)) :
    count A L+count B L=count C L+count (D (c+1)) L := by
  obtain ⟨a,b,e,d⟩ := formulas p s
  rw [a,b,e,d]
  rw [← Nat.add_assoc,Nat.add_comm (matchGap L [c+3]+matchGap L [1,c+2]),Nat.add_assoc]

theorem single_first (p : AllPos L) (s : sumL L=1+(c+2)) (q : L.length≤2) :
    count B L=count A L+matchGap L [2,c+1] := by
  obtain ⟨a,b,_,_⟩ := formulas p s
  have z : matchGap L [1,1,c+1]=0 := by
    unfold matchGap
    cases h : sameParts L [1,1,c+1] with
    | false => rfl
    | true =>
      have u : L.length=3 := length_perm (same_iff.mp h)
      rw [u] at q
      exact False.elim (Nat.not_succ_le_self _ q)
  rw [b,z,Nat.add_zero (matchGap L [1,c+2]),a,Nat.add_right_comm]

theorem witness_first (c : Nat) : count B [2,c+1]=count A [2,c+1]+1 := by
  have e : sumL [2,c+1]=1+(c+2) := by
    change 2+(c+1)=1+(c+2)
    rw [Nat.add_comm 2,Nat.add_comm 1]
  rw [single_first (L:=[2,c+1]) (c:=c) ⟨Nat.succ_pos _,Nat.succ_pos _,True.intro⟩ e (Nat.le_refl 2),
      matchGap,same_iff.mpr (.refl _)]
  rfl

theorem distinct (c : Nat) (pc : 0<c) : ¬EqualCounts (1+(c+2)) C A := by
  intro h
  have p := h [1,c+2] ⟨Nat.one_pos,Nat.succ_pos _,True.intro⟩ rfl
  have u : tag (1+(c+2)) A [1,c+2]=tag (1+(c+2)) C [1,c+2] := by
    rw [tag_eq_count,tag_eq_count,p]
  change bit (A 1)*1+bit (A (0+(c+2)))*1=bit (C 1)*1+bit (C (0+(c+2)))*1 at u
  rw [Nat.zero_add] at u
  have g : C (c+2)=false := decide_eq_false (show c+2≠2 from
    fun e => by
      have v : c=0 := nadd_right_cancel (show c+2=0+2 from e)
      exact Nat.ne_of_gt pc v)
  rw [g] at u
  exact False.elim (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right 1 _)) u)

theorem signed_exchange (R : Type) [OrderedField R] (c : Nat) :
    VEq (plus (rib (c+2) C) (rib (c+2) B) : Space (1+(c+2)) R)
      (plus (rib (c+2) A) (rib (c+2) (D (c+1)))) := by
  intro a
  have w := congrArg (nc (R:=R)) (unsigned_exchange (c:=c) a.property.1 a.property.2.1)
  rw [nc_add,nc_add] at w
  obtain ⟨r,s,t,u⟩ := ranks c
  unfold plus rib
  rw [signed_orientation,signed_orientation,signed_orientation,signed_orientation,r,s,t,u]
  unfold orientation
  cases parity (a.val.length-1) <;>
    first | exact (show (nc (count C a.val):R)+ -nc (count B a.val)=
               nc (count A a.val)+ -nc (count (D (c+1)) a.val) by lin_eq w.symm)
          | exact (show -(nc (count C a.val):R)+nc (count B a.val)=
               -nc (count A a.val)+nc (count (D (c+1)) a.val) by lin_eq w)

theorem not_adjacent (R : Type) [OrderedField R] (c : Nat) (p : 0<c) :
    ¬TwoFace R (c+2) C B := by
  apply exchange_obstruction R _ (signed_exchange R c)
  intro u
  cases u with
  | inl q => exact distinct c p q
  | inr q =>
    have e := rank_eq q
    rw [(ranks c).1,(ranks c).2.1] at e
    exact Nat.ne_of_lt (Nat.lt_succ_self _) e

theorem no_unsigned_edge (c : Nat) (p : 0<c) (f : Space (1+(c+2)) R)
    (tie : pair f (inventory _ A)=pair f (inventory _ B))
    (strictOff : ∀ Z, ¬EitherClass (c+2) A B Z →
      pair f (inventory _ A)<pair f (inventory _ Z)) : False := by
  have ca := distinct c p
  obtain ⟨a,b,r,d⟩ := ranks c
  have co : ¬EitherClass (c+2) A B C := by
    intro h
    cases h with
    | inl q => exact ca (sameSymm q)
    | inr q =>
      have e := rank_eq q
      rw [r,b] at e
      exact Nat.ne_of_lt (Nat.lt_succ_self _) e
  have other : ¬EitherClass (c+2) A B (D (c+1)) := by
    intro h
    cases h with
    | inl q =>
      have e := rank_eq q
      rw [d,a] at e
      exact Nat.ne_of_gt (Nat.lt_succ_self _) e
    | inr q =>
      apply ca
      intro L h s
      have e := unsigned_exchange h s
      rw [q _ h s] at e
      exact nadd_right_cancel e
  let v := fun Z => (inventory (1+(c+2)) Z : Space (1+(c+2)) R)
  have e : VEq (plus (v A) (v B)) (plus (v C) (v (D (c+1)))) := by
    intro i
    have z := congrArg (nc (R:=R)) (unsigned_exchange (c:=c) i.property.1 i.property.2.1)
    rw [nc_add,nc_add] at z
    exact z
  have u := pair_ext e f
  rw [pair_plus,pair_plus,pair_comm (v A),pair_comm (v B),pair_comm (v C),pair_comm (v (D _))] at u
  have w : pair f (v B)<pair f (v (D (c+1))) := tie ▸ strictOff _ other
  have j := plusPos (subPos (strictOff _ co)) (OrderedField.weak (subPos w))
  have z : pair f (v C)-pair f (v A)+(pair f (v (D (c+1)))-pair f (v B))=0 := by lin_eq u.symm
  exact nePos j z

end Exchange
end RibbonSchur
