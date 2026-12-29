import RibbonSharp.Unit
import RibbonSharp.Ladder
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSharp
open RibbonSchur RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n k m s e r a b i j L u : Nat} {R : List Nat} {p : Nat → Nat}

-- which of two numbers is larger by c, according to a sign
def Gap (c : Nat) (up : Bool) (x y : Nat) := if up then x=y+c else y=x+c

theorem gap_step {x y v w c : Nat} {up : Bool} (g : Gap c up x y) (h : v+x=w+y) : Gap c (!up) v w := by
  cases up with
  | true =>
    change x=y+c at g
    change w=v+c
    rw [g,Nat.add_comm y c,← Nat.add_assoc] at h
    exact (nadd_right_cancel h).symm
  | false =>
    change y=x+c at g
    change v=w+c
    rw [g,Nat.add_comm x c,← Nat.add_assoc] at h
    exact nadd_right_cancel h

section
variable (h : Line p L n)
include h

theorem unit_chain (hu : total p (L+1)+(u+2)=n) (pu : 0<u) (z : Nat) (l : k≤L) :
    Gap 2 (parity k) (orbit (low p u k) (valid (word p L z) 0)) (orbit (low p u k) (valid (word p L z) (p k))) := by
  induction k with
  | zero =>
    obtain ⟨a,b⟩ := unit_base h hu z
    rw [a,b]; rfl
  | succ k ih =>
    exact gap_step (ih (Nat.le_trans (Nat.le_succ _) l)) (unit_step h hu l pu z)

-- The last part p L is read at opposite ends by the two words.
theorem unit_last (hu : total p (L+1)+(u+2)=n) (pu : 0<u) (z' : Nat) (f : p L+z'=n) :
    tag n (word p L (p L)) (low p u (L+1))+orbit (low p u L) (valid (word p L (p L)) 0)=
    tag n (word p L z') (low p u (L+1))+orbit (low p u L) (valid (word p L (p L)) (p L)) := by
  have l : L≤L+1 := Nat.le_succ L
  have fr := low_free h hu l
  have pos := low_pos (p:=p) (u:=u) h pu l
  have sum : p L+sumL (low p u L)=n := by
    have v := low_sum p u (L+1)
    rw [hu] at v; exact v
  have eS : sumL (low p u L)=z' := cancel (sum.trans f.symm)
  have ne : p L≠z' := by
    intro q
    rw [← q] at f
    have v := h.last
    rw [h.top,← f,Nat.succ_mul 2,Nat.succ_mul 1,Nat.one_mul] at v
    exact Nat.not_lt_of_ge v (Nat.lt_add_of_pos_right (line_pos h l))
  have per : ∀ x, ¬p L ∣ x → word p L (p L) (0+x)=word p L z' (0+x) := fun x o => by
    rw [Nat.zero_add]; exact word_period h (Nat.le_refl L) rfl o _ _
  have key := insert_part (X:=word p L (p L)) (Y:=word p L z') (s:=0) (s':=0) (a:=p L) fr pos
    (by rw [low_len]; exact Nat.succ_pos _) (ndvd_refl _) per
  have same : orbit (low p u L) (valid (word p L z') 0)=orbit (low p u L) (valid (word p L (p L)) 0) := by
    apply orbit_congr
    intro w r
    exact (valid_pre (fun i hi => per i (free_pre (pos_perm r pos) (free_perm r fr) hi))).symm
  have d := low_div h hu (k:=L) l
  rw [Nat.zero_add,Nat.zero_add,word_top h (ndvd_refl _),word_top h (ndvd_refl _),word_top h d,word_top h d,eS,
    decide_eq_true (Eq.refl (p L)),decide_eq_true (Eq.refl z'),decide_eq_false ne,decide_eq_false (Ne.symm ne),same] at key
  change _+(0*_+_*1)=_+(1*_+_*0) at key
  rw [Nat.zero_mul,Nat.zero_add,Nat.mul_one,Nat.one_mul,Nat.mul_zero,Nat.add_zero] at key
  exact key

theorem occ_low (d : p 0 ∣ 2+u) (kl : k≤L) (jk : j≤k) : occ (p k) (low p u j)=0 := by
  have l4 := line_four h (Nat.le_trans kl (Nat.le_succ L))
  induction j with
  | zero =>
    have ne1 : p k≠1 := fun q => Nat.not_lt_of_ge (q ▸ l4 : 4≤1) (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)))
    have neu : p k≠u := fun q => small_off h (Nat.succ_pos 1) (Nat.lt_succ_of_lt (Nat.lt_succ_self 2))
      (ndvd_add_cancel (q ▸ line_up h (Nat.zero_le k) (Nat.le_trans kl (Nat.le_succ L))) (by rw [Nat.add_comm]; exact d))
    rw [low,occ,occ,occ,occ,ite_eq_right ne1,ite_eq_right ne1,ite_eq_right neu]
  | succ j ih =>
    have lt : p j<p k := Nat.lt_of_lt_of_le (line_lt h (Nat.le_trans (Nat.le_of_lt jk) kl))
      (line_le h jk (Nat.le_trans kl (Nat.le_succ L)))
    rw [low,occ,ite_eq_right (Nat.ne_of_gt lt)]
    exact ih (Nat.le_trans (Nat.le_succ _) jk)

theorem mult_low (d : p 0 ∣ 2+u) (kl : k≤L+1) : mult (low p u k)=2 := by
  induction k with
  | zero =>
    have ne : (1:Nat)≠u := by
      intro q
      rw [← q] at d
      exact small_off h (Nat.succ_pos 2) (Nat.lt_succ_self 3) d
    rw [low,mult,mult,mult,mult,occ,occ,occ,occ,ite_eq_left rfl,ite_eq_right ne]
  | succ k ih =>
    rw [low,mult,occ_low h d (Nat.le_of_succ_le_succ kl) (Nat.le_refl k),ih (Nat.le_trans (Nat.le_succ _) kl)]

-- G_X[lambda] and G_Y[lambda] differ by exactly one; the sign alternates with L.
theorem unit_count (hu : total p (L+1)+(u+2)=n) (pu : 0<u) (f : p L+z'=n) :
    Gap 1 (!parity L) (count (word p L (p L)) (low p u (L+1))) (count (word p L z') (low p u (L+1))) := by
  have g := gap_step (unit_chain h hu pu (p L) (Nat.le_refl L)) (unit_last h hu pu z' f)
  rw [tag_eq_count,tag_eq_count,mult_low h (u_mod h hu) (Nat.le_refl _)] at g
  revert g
  cases parity L with
  | true => exact fun g => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) (g.trans (Nat.mul_succ 2 _).symm)
  | false => exact fun g => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) (g.trans (Nat.mul_succ 2 _).symm)
end

-- Periods and quotients of n = e r1 ... ri s.
def seq (s : Nat) : Nat → List Nat → Nat → Nat
  | e, _, 0 => e
  | e, [], _+1 => e*s
  | e, r::R, k+1 => seq s (e*r) R k
def quot (s : Nat) : List Nat → Nat → Nat
  | [], _ => s
  | r::_, 0 => r
  | _::R, k+1 => quot s R k

theorem seq_zero (s e : Nat) (R : List Nat) : seq s e R 0=e := by cases R <;> rfl
theorem seq_succ (s e : Nat) (R : List Nat) (k : Nat) (l : k≤R.length) :
    seq s e R (k+1)=seq s e R k*quot s R k := by
  induction R generalizing e k with
  | nil =>
    cases k with
    | zero => rfl
    | succ k => exact False.elim (Nat.not_succ_le_zero _ l)
  | cons r R ih =>
    cases k with
    | zero => exact seq_zero s (e*r) R
    | succ k => exact ih (e*r) k (Nat.le_of_succ_le_succ l)

theorem seq_top (s e : Nat) (R : List Nat) : seq s e R (R.length+1)=e*prod R*s := by
  induction R generalizing e with
  | nil => rw [prod,Nat.mul_one]; rfl
  | cons r R ih => exact (ih (e*r)).trans (by rw [prod,mulAssoc e r])

theorem quot_two (hs : 3≤s) (g : Good a R) (k : Nat) : 2≤quot s R k := by
  induction R generalizing a k with
  | nil => exact Nat.le_trans (Nat.le_succ 2) hs
  | cons r R ih =>
    cases k with
    | zero => exact g.1
    | succ k => exact ih g.2.2 k

theorem quot_first (hs : 3≤s) (g : Good a R) : ¬(a=2 ∧ quot s R 0=2) := by
  cases R with
  | nil => exact fun q => Nat.ne_of_gt hs q.2
  | cons r R => exact g.2.1

theorem quot_twins (hs : 3≤s) (g : Good a R) (k : Nat) (l : k<R.length) : ¬(quot s R k=2 ∧ quot s R (k+1)=2) := by
  induction R generalizing a k with
  | nil => exact False.elim (Nat.not_lt_zero _ l)
  | cons r R ih =>
    cases k with
    | zero => exact quot_first hs g.2.2
    | succ k => exact ih g.2.2 k (Nat.lt_of_succ_lt_succ l)

theorem quot_last (s : Nat) (R : List Nat) : quot s R R.length=s := by
  induction R with
  | nil => rfl
  | cons r R ih => exact ih

theorem twin_gap (ha : 0<a) (hr : 2≤r) (hq : 2≤b) (no : ¬(r=2 ∧ b=2)) : 2*a+a*r<a*r*b := by
  have two (x : Nat) : x*2=x+x := by rw [Nat.mul_succ,Nat.mul_one]
  cases Nat.lt_or_eq_of_le hr with
  | inr e =>
    have b3 : 3≤b := Nat.lt_of_le_of_ne hq (fun q => no ⟨e.symm,q.symm⟩)
    refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (a*r) b3)
    rw [Nat.mul_succ (a*r) 2,two (a*r)]
    apply Nat.add_lt_add_right
    rw [← e,Nat.mul_comm 2 a,two a]
    exact Nat.lt_add_of_pos_right (Nat.add_pos_left ha a)
  | inl r3 =>
    refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (a*r) hq)
    rw [two (a*r)]
    apply Nat.add_lt_add_right
    refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left a r3)
    rw [Nat.mul_succ a 2,Nat.mul_comm 2 a]
    exact Nat.lt_add_of_pos_right ha

theorem line_of (he : 4≤e) (hs : 3≤s) (g : Good (if e=4 then 2 else e) R) (hn : n=e*prod R*s) :
    Line (seq s e R) R.length n := by
  have q := quot_two hs g
  have st := seq_succ s e R
  have pos (k : Nat) (l : k≤R.length+1) : 0<seq s e R k := by
    induction k with
    | zero => rw [seq_zero]; exact Nat.lt_of_lt_of_le (Nat.succ_pos 3) he
    | succ k ih =>
      rw [st k (Nat.le_of_succ_le_succ l)]
      exact Nat.mul_pos (ih (Nat.le_trans (Nat.le_succ _) l)) (Nat.lt_of_lt_of_le (Nat.succ_pos 1) (q k))
  refine ⟨by rw [seq_zero]; exact he,fun k l => ⟨_,st k l⟩,?_,?_,(seq_top s e R).trans hn.symm,?_,?_⟩
  · intro k l
    rw [st k l,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (q k)
  · rw [st _ (Nat.le_refl _),quot_last,Nat.mul_comm 3]
    exact Nat.mul_le_mul_left _ hs
  · intro k l
    rw [st (k+1) l,st k (Nat.le_of_lt l)]
    exact twin_gap (pos k (Nat.le_trans (Nat.le_of_lt l) (Nat.le_succ _))) (q k) (q (k+1)) (quot_twins hs g k l)
  · rw [st 0 (Nat.zero_le _),seq_zero]
    have no := quot_first hs g
    cases Nat.lt_or_eq_of_le he with
    | inr u =>
      rw [ite_eq_left u.symm] at no
      have w : 3≤quot s R 0 := Nat.lt_of_le_of_ne (q 0) (fun v => no ⟨rfl,v.symm⟩)
      refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left e w)
      rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_one,← u]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos 3)
    | inl u =>
      refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left e (q 0))
      rw [Nat.mul_succ,Nat.mul_one]
      exact Nat.add_lt_add_left u e

-- (-1)^k
def sign : Nat → Int
  | 0 => 1
  | k+1 => -sign k
theorem sign_parity (k : Nat) : sign k=if parity k then 1 else -1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sign,ih,parity]; cases parity k <;> rfl
theorem int_up (x : Nat) : ((x+1:Nat):Int)-(x:Int)=1 := by
  cases x with
  | zero => rfl
  | succ x =>
    change Int.subNatNat (x+1+1) (x+1)=1
    unfold Int.subNatNat
    have a : x+1-(x+1+1)=0 := by
      induction x with
      | zero => rfl
      | succ x ih => rw [Nat.succ_sub_succ]; exact ih
    have b : x+1+1-(x+1)=1 := diff rfl
    rw [a,b]; rfl
theorem int_down (x : Nat) : (x:Int)-((x+1:Nat):Int)=-1 := by
  change Int.subNatNat x (x+1)=-1
  unfold Int.subNatNat
  rw [diff (a:=x) (b:=1) rfl]; rfl

theorem gap_int {x y : Nat} (g : Gap 1 (!parity L) x y) : (x:Int)-(y:Int)=sign (L+1) := by
  rw [sign_parity,parity]
  revert g
  cases parity L with
  | true => intro g; change y=x+1 at g; rw [g]; exact int_down x
  | false => intro g; change x=y+1 at g; rw [g]; exact int_up y

-- Note, section 5: for every admissible chain with i quotients two explicit words agree on
-- all counts with at most i+3 parts, and one count with i+4 parts differs by (-1)^(i+1).
theorem unit_difference (h : Adm n i) : ∃ X Y : Cut, ∃ R : Parts,
    (∀ W, AllPos W → sumL W=n → W.length≤i+3 → count X W=count Y W) ∧
    AllPos R ∧ sumL R=n ∧ R.length=i+4 ∧ (count X R:Int)-(count Y R:Int)=sign (i+1) := by
  obtain ⟨e,s,Q,he,hs,l,g,hn⟩ := h
  have ln := line_of he hs g hn
  rw [l] at ln
  obtain ⟨u,pu,hu⟩ := rest ln
  have lt : seq s e Q i<n := ln.top ▸ line_lt ln (Nat.le_refl i)
  have f := nadd_sub_of_le (Nat.le_of_lt lt)
  refine ⟨word (seq s e Q) i (seq s e Q i),word (seq s e Q) i (n-seq s e Q i),low (seq s e Q) u (i+1),
    pair_low ln f,low_pos ln pu (Nat.le_refl _),?_,?_,gap_int (unit_count ln hu pu f)⟩
  · rw [low_sum]; exact hu
  · rw [low_len]
end RibbonSharp
