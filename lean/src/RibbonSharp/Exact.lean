import RibbonSharp.Upper
import RibbonSharp.Difference
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 3000000
namespace RibbonSharp
open RibbonSchur RibbonSchur.Pairs RibbonSchur.Pairs.BitPair RibbonSchur.Algebra
variable {n k D i a b : Nat} {X Y : Cut} {R : Parts}

theorem tag_one (X : Cut) (a : Nat) : tag n X [a]=1 := rfl
theorem tag_pair (X : Cut) (a b : Nat) : tag n X [a,b]=bit (X a)+bit (X b) := by
  change bit (X (0+a))*1+bit (X (0+b))*1=_
  rw [Nat.zero_add,Nat.zero_add,Nat.mul_one,Nat.mul_one]
theorem tag_triple (X : Cut) (a b c : Nat) : tag n X [a,b,c]=
    (bit (X a)*bit (X (a+b))+(bit (X b)*bit (X (b+a))+bit (X b)*bit (X (b+c))))+
    (bit (X a)*bit (X (a+c))+(bit (X c)*bit (X (c+a))+bit (X c)*bit (X (c+b)))) := by
  have x (a b c : Nat) : valid X 0 [a,b,c]=bit (X a)*bit (X (a+b)) := by
    rw [valid,valid,valid,Nat.zero_add,Nat.mul_one]
  change (valid X 0 [a,b,c]+(valid X 0 [b,a,c]+valid X 0 [b,c,a]))+
    (valid X 0 [a,c,b]+(valid X 0 [c,a,b]+valid X 0 [c,b,a]))=_
  rw [x,x,x,x,x,x]

theorem from_tag (e : tag n X R=tag n Y R) : count X R=count Y R := by
  rw [tag_eq_count,tag_eq_count] at e
  exact Nat.eq_of_mul_eq_mul_left (mult_pos _) e

-- the two words 1,2 and 1,n-2 : equal through two parts, different at 1,1,n-2
def left2 : Cut := fun x => decide (x=1) || decide (x=2)
def left2' (n : Nat) : Cut := fun x => decide (x=1) || decide (x+2=n)

theorem bit_or (P Q : Prop) [Decidable P] [Decidable Q] (no : ¬(P ∧ Q)) :
    bit (decide P || decide Q)=bit (decide P)+bit (decide Q) := by
  cases Nat.lt_or_ge 0 1 with
  | inr h => exact False.elim (Nat.not_succ_le_zero _ h)
  | inl _ =>
    by_cases p : P
    · by_cases q : Q
      · exact False.elim (no ⟨p,q⟩)
      · rw [decide_eq_true p,decide_eq_false q]; rfl
    · by_cases q : Q
      · rw [decide_eq_false p,decide_eq_true q]; rfl
      · rw [decide_eq_false p,decide_eq_false q]; rfl

theorem swap_ends (a b c d : Nat) : a+b+(c+d)=a+d+(c+b) := by rw [quad,Nat.add_comm b d,← quad]

theorem three_low (h : 5≤n) (pos : AllPos R) (e : sumL R=n) (l : R.length≤2) :
    count left2 R=count (left2' n) R := by
  apply from_tag (n:=n)
  cases R with
  | nil => rw [← e] at h; exact False.elim (Nat.not_succ_le_zero _ h)
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t =>
      cases t with
      | cons c t => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ l)))
      | nil =>
        change a+(b+0)=n at e
        rw [Nat.add_zero] at e
        have s (x : Nat) : ¬(x=1 ∧ x=2) := fun ⟨p,q⟩ => Nat.ne_of_lt (Nat.lt_succ_self 1) (p.symm.trans q)
        have s' (x : Nat) : ¬(x=1 ∧ x+2=n) := fun ⟨p,q⟩ => by
          rw [p] at q; rw [← q] at h
          exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))
        have r₁ : decide (a=2)=decide (b+2=n) := dec_iff ⟨fun q => by rw [Nat.add_comm,← q]; exact e,
          fun q => nadd_right_cancel (e.trans (q.symm.trans (Nat.add_comm _ _)))⟩
        have r₂ : decide (b=2)=decide (a+2=n) := dec_iff ⟨fun q => by rw [← q]; exact e,
          fun q => cancel (e.trans q.symm)⟩
        rw [tag_pair,tag_pair]
        unfold left2 left2'
        rw [bit_or _ _ (s a),bit_or _ _ (s b),bit_or _ _ (s' a),bit_or _ _ (s' b),r₁,r₂]
        exact swap_ends _ _ _ _

theorem three_high (h : 5≤n) : count left2 [1,1,n-2]≠count (left2' n) [1,1,n-2] := by
  intro e
  have f : tag n left2 [1,1,n-2]=tag n (left2' n) [1,1,n-2] := by rw [tag_eq_count,tag_eq_count,e]
  obtain ⟨m,q⟩ := Nat.le.dest h
  rw [Nat.add_comm] at q
  subst n
  have y1 : left2' (m+5) (1+1)=false := by
    unfold left2'
    rw [decide_eq_false (Nat.ne_of_gt (Nat.lt_succ_self 1)),decide_eq_false]
    · rfl
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_left 5 m))
  have y2 : left2' (m+5) (1+(m+5-2))=false := by
    change left2' (m+5) (1+(m+3))=false
    unfold left2'
    rw [Nat.add_comm 1 (m+3),decide_eq_false,decide_eq_false]
    · rfl
    · exact Nat.ne_of_gt (Nat.lt_succ_self _)
    · intro v; exact Nat.noConfusion (nadd_right_cancel (c:=1) (v.trans (Nat.zero_add 1).symm))
  have y3 : left2' (m+5) (m+5-2+1)=false := by rw [Nat.add_comm (m+5-2) 1]; exact y2
  rw [tag_triple,tag_triple,y1,y2,y3] at f
  change (1*1+(1*1+_))+_=(1*0+(1*0+1*0))+(1*0+(_*0+_*0)) at f
  rw [Nat.mul_zero] at f
  change 1+(1+_)+_=0 at f
  rw [Nat.add_assoc,Nat.add_comm 1] at f
  exact Nat.noConfusion f

theorem separates_three (h : 5≤n) (s : Separates n D) : 3≤D := by
  apply Nat.lt_of_not_ge
  intro l
  apply three_high h
  have hn2 : 2≤n := Nat.le_trans (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)) (Nat.le_trans (Nat.le_succ 4) h)
  have pos : AllPos [1,1,n-2] := ⟨Nat.succ_pos 0,Nat.succ_pos 0,
    sub_pos0 (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 2))) h),True.intro⟩
  have sum : sumL [1,1,n-2]=n := by
    change 1+(1+((n-2)+0))=n
    rw [Nat.add_zero,← Nat.add_assoc]; exact nadd_sub_of_le hn2
  exact s (left2' n) left2 (fun L p e b => three_low h p e (Nat.le_trans b l)) _ pos sum

theorem int_same (x : Nat) : (x:Int)-(x:Int)=0 := by
  cases x with
  | zero => rfl
  | succ x =>
    change Int.subNatNat (x+1) (x+1)=0
    unfold Int.subNatNat
    have a : x+1-(x+1)=0 := diff (a:=x+1) (b:=0) rfl
    rw [a]; rfl

theorem separates_chain (s : Separates n D) (h : Adm n i) : i+4≤D := by
  apply Nat.lt_of_not_ge
  intro l
  obtain ⟨X,Y,R,low,pos,sum,_,diff⟩ := unit_difference h
  have e := s X Y (fun L p q b => (low L p q (Nat.le_trans b l)).symm) R pos sum
  rw [e] at diff
  have z := int_same (count X R)
  rw [z,sign_parity] at diff
  revert diff
  cases parity (i+1) <;> decide

-- d_sep(n) <= D exactly when D covers the divisor chains.
theorem exact_separation (h : 5≤n) : Separates n D ↔ Covers n D :=
  ⟨fun s => ⟨separates_three h s,fun _ a => separates_chain s a⟩,separates_of_covers⟩

-- Exposure at depth D implies separation at depth D.
theorem exposes_separates (hn : 0<n) (e : Exposes n D) : Separates n D := by
  intro X Y m
  obtain ⟨_,o⟩ := omega_exists hn
  cases counts_choice o X Y with
  | inl h => exact h
  | inr u =>
    apply False.elim
    obtain ⟨V,s,t⟩ := e X
    have same (V : ZWeights) (s : ∀ L, L ∈ V.map Prod.fst → AllPos L ∧ sumL L=n ∧ L.length≤D) :
        zplus Y V=zplus X V ∧ zminus Y V=zminus X V := by
      induction V with
      | nil => exact ⟨rfl,rfl⟩
      | cons a V ih =>
        obtain ⟨p,q⟩ := ih (fun L h => s L (.tail _ h))
        obtain ⟨u,v,w⟩ := s a.1 (.head _)
        change a.2.1*count Y a.1+zplus Y V=a.2.1*count X a.1+zplus X V ∧
          a.2.2*count Y a.1+zminus Y V=a.2.2*count X a.1+zminus X V
        rw [p,q,m _ u v w]
        exact ⟨rfl,rfl⟩
    have l := (t Y).2 u
    rw [(same V s).1,(same V s).2] at l
    exact Nat.lt_irrefl _ l

-- {1} is the midpoint of the empty word and {1,n-1} through two parts.
def none' : Cut := fun _ => false
def one' : Cut := fun x => decide (x=1)
def both' (n : Nat) : Cut := fun x => decide (x=1) || decide (x+1=n)

theorem mid_pair (h : 3≤n) (e : a+b=n) : bit (both' n a)+bit (both' n b)=2*(bit (one' a)+bit (one' b)) := by
  have s (x : Nat) : ¬(x=1 ∧ x+1=n) := fun ⟨p,q⟩ => by
    rw [p] at q; rw [← q] at h
    exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))
  have r₁ : decide (a+1=n)=decide (b=1) := dec_iff ⟨fun q => cancel (e.trans q.symm),fun q => by rw [← q]; exact e⟩
  have r₂ : decide (b+1=n)=decide (a=1) := dec_iff
    ⟨fun q => nadd_right_cancel (e.trans (q.symm.trans (Nat.add_comm _ _))),fun q => by rw [← q,Nat.add_comm]; exact e⟩
  unfold both' one'
  rw [bit_or _ _ (s a),bit_or _ _ (s b),r₁,r₂,Nat.succ_mul,Nat.one_mul,Nat.add_comm (bit (decide (b=1)))]

theorem mid_low (h : 3≤n) (pos : AllPos R) (e : sumL R=n) (l : R.length≤2) :
    count none' R+count (both' n) R=2*count one' R := by
  have t : tag n none' R+tag n (both' n) R=2*tag n one' R := by
    cases R with
    | nil => rw [← e] at h; exact False.elim (Nat.not_succ_le_zero _ h)
    | cons a t =>
      cases t with
      | nil => rfl
      | cons b t =>
        cases t with
        | cons c t => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ l)))
        | nil =>
          change a+(b+0)=n at e
          rw [Nat.add_zero] at e
          rw [tag_pair,tag_pair,tag_pair,mid_pair h e]
          exact Nat.zero_add _
  rw [tag_eq_count,tag_eq_count,tag_eq_count,← Nat.mul_add,RibbonSchur.mul_left 2] at t
  exact Nat.eq_of_mul_eq_mul_left (mult_pos _) t

theorem mid_apart (h : 3≤n) : ¬EqualCounts n one' none' ∧ ¬EqualCounts n one' (both' n) := by
  obtain ⟨m,q⟩ := Nat.le.dest h
  rw [Nat.add_comm] at q
  subst n
  have pos : AllPos [1,m+2] := ⟨Nat.succ_pos 0,Nat.succ_pos _,True.intro⟩
  have sum : sumL [1,m+2]=m+3 := (congrArg (1+·) (Nat.add_zero _)).trans (Nat.add_comm _ _)
  have ne : m+2≠1 := fun v => Nat.noConfusion (nadd_right_cancel (c:=1) (v.trans (Nat.zero_add 1).symm))
  have v1 : tag (m+3) one' [1,m+2]=1 := by
    rw [tag_pair]; unfold one'; rw [decide_eq_false ne]; rfl
  have v2 : tag (m+3) (both' (m+3)) [1,m+2]=2 := by
    rw [tag_pair,mid_pair h (show 1+(m+2)=m+3 from Nat.add_comm _ _)]
    unfold one'; rw [decide_eq_false ne]; rfl
  have v0 : tag (m+3) none' [1,m+2]=0 := rfl
  constructor
  · intro e
    have u := e _ pos sum
    have w : tag (m+3) none' [1,m+2]=tag (m+3) one' [1,m+2] := by rw [tag_eq_count,tag_eq_count,u]
    rw [v0,v1] at w; exact Nat.noConfusion w
  · intro e
    have u := e _ pos sum
    have w : tag (m+3) (both' (m+3)) [1,m+2]=tag (m+3) one' [1,m+2] := by rw [tag_eq_count,tag_eq_count,u]
    rw [v2,v1] at w; exact Nat.ne_of_gt (Nat.lt_succ_self 1) w

theorem exposes_three (h : 3≤n) (e : Exposes n D) : 3≤D := by
  apply Nat.lt_of_not_ge
  intro l
  obtain ⟨V,s,t⟩ := e one'
  have a := (t none').2 (mid_apart h).1
  have b := (t (both' n)).2 (mid_apart h).2
  have mid (V : ZWeights) (s : ∀ L, L ∈ V.map Prod.fst → AllPos L ∧ sumL L=n ∧ L.length≤D) :
      zplus none' V+zplus (both' n) V=2*zplus one' V ∧ zminus none' V+zminus (both' n) V=2*zminus one' V := by
    induction V with
    | nil => exact ⟨rfl,rfl⟩
    | cons a V ih =>
      obtain ⟨p,q⟩ := ih (fun L h => s L (.tail _ h))
      obtain ⟨u,v,w⟩ := s a.1 (.head _)
      have m := mid_low h u v (Nat.le_trans w l)
      have go (c x y z x' y' z' : Nat) (m : x+y=2*z) (p : x'+y'=2*z') : c*x+x'+(c*y+y')=2*(c*z+z') := by
        rw [quad,← Nat.mul_add,m,p,Nat.mul_add,RibbonSchur.mul_left c]
      exact ⟨go _ _ _ _ _ _ _ m p,go _ _ _ _ _ _ _ m q⟩
  obtain ⟨p,q⟩ := mid V s
  have w := Nat.add_lt_add a b
  have two (x : Nat) : 2*x=x+x := by rw [Nat.succ_mul,Nat.one_mul]
  rw [quad,p,quad,q,two,two] at w
  exact Nat.lt_irrefl _ w

-- d_exp(n) <= D exactly when D covers the chains; this includes n=3 and n=4,
-- where the value is three although two parts already separate.
theorem exact_exposure (h : 3≤n) : Exposes n D ↔ Covers n D := by
  have hn := Nat.lt_of_lt_of_le (Nat.succ_pos 2) h
  exact ⟨fun e => ⟨exposes_three h e,fun _ a => separates_chain (exposes_separates hn e) a⟩,exposes_of_covers hn⟩
end RibbonSharp
