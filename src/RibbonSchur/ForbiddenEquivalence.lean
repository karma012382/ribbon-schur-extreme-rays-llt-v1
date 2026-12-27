import Init
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
namespace RibbonSchur.ForbiddenEquivalence

-- Endpoints extended by identity outside the finite order.
structure UIG where
  e : Nat → Nat
  self : ∀ i, i ≤ e i
  mono : ∀ {i j}, i ≤ j → e i ≤ e j

private theorem rr {a : Nat} : a ≤ a := Nat.le_refl _
private theorem trn {a b c : Nat} : a ≤ b → b ≤ c → a ≤ c := Nat.le_trans
private theorem tl {a b c : Nat} : a < b → b ≤ c → a < c := Nat.lt_of_lt_of_le
private theorem lt {a b c : Nat} : a ≤ b → b < c → a < c := Nat.lt_of_le_of_lt
private theorem wk {a b : Nat} : a < b → a ≤ b := Nat.le_of_lt
private theorem up {a b : Nat} : a ≤ b → a ≤ b+1 := Nat.le_succ_of_le
private theorem ng {a b : Nat} : (¬ a < b) → b ≤ a := Nat.le_of_not_gt

variable (G : UIG)
def Edge (i j : Nat) := j ≤ G.e i
local notation:50 x:51 " ~> " y:51 => Edge G x y
instance (i j : Nat) : Decidable (Edge G i j) := inferInstanceAs (Decidable (j ≤ G.e i))

theorem sub {a b x y : Nat} (h : a ~> b) (u : a ≤ x) (v : y ≤ b) : x ~> y :=
  Nat.le_trans v (Nat.le_trans h (G.mono u))
theorem miss {a b x y : Nat} (h : ¬ (a ~> b)) (u : x ≤ a) (v : b ≤ y) : ¬ (x ~> y) :=
  fun s => h (sub G s u v)

def Chain (l r : Nat) := ∀ i, l ≤ i → i < r → i ~> (i+1)
def Cut (l r j : Nat) := ∀ x y, l ≤ x → x < j → j < y → y ≤ r → ¬ (x ~> y)

-- Every vertex strictly before a lies in the initial clique.
-- Every vertex strictly after b lies in the terminal clique.
-- At a,b only the contiguous incident edges allowed by the UIG remain.
def Heads (l r : Nat) :=
  ∃ a b, l ≤ a ∧ a ≤ b ∧ b ≤ r ∧
    (∀ j, l ≤ j → j < a → l ~> j) ∧
    (∀ j, b < j → j ≤ r → j ~> r) ∧
    (∀ j, a ≤ j → j ≤ b → Cut G l r j)

-- Maximal edges and minimal nonedges specify the whole ordered induced graph.
inductive Pattern (l r : Nat) : Prop where
  | w12110 {a b c d f : Nat} :
    l ≤ a → a < b → b < c → c < d → d < f → f ≤ r →
    a ~> b → b ~> d → d ~> f → ¬ (a ~> c) → ¬ (c ~> f) → Pattern l r
  | w22210 {a b c d f : Nat} :
    l ≤ a → a < b → b < c → c < d → d < f → f ≤ r →
    a ~> c → b ~> d → c ~> f → ¬ (a ~> d) → ¬ (b ~> f) → Pattern l r
  | w122110 {a b c d e f : Nat} :
    l ≤ a → a < b → b < c → c < d → d < e → e < f → f ≤ r →
    a ~> b → b ~> d → c ~> e → e ~> f →
    ¬ (a ~> c) → ¬ (b ~> e) → ¬ (d ~> f) → Pattern l r
  | w232210 {a b c d e f : Nat} :
    l ≤ a → a < b → b < c → c < d → d < e → e < f → f ≤ r →
    a ~> c → b ~> e → d ~> f →
    ¬ (a ~> d) → ¬ (c ~> f) → Pattern l r
  | w323210 {a b c d e f : Nat} :
    l ≤ a → a < b → b < c → c < d → d < e → e < f → f ≤ r →
    a ~> d → c ~> f → ¬ (b ~> e) → Pattern l r

variable {l r : Nat}
theorem conflict (H : Heads G l r) {u v : Nat}
    (lu : l ≤ u) (uv : u ≤ v) (vr : v ≤ r)
    (left : ¬ (l ~> v)) (right : ¬ (u ~> r))
    (span : ∀ j, u ≤ j → j ≤ v → ¬ Cut G l r j) : False := by
  obtain ⟨a,b,la,ab,br,L,R,C⟩ := H
  have av : a ≤ v := Nat.le_of_not_gt (fun h => left (L v ((trn lu uv)) h))
  have ub : u ≤ b := Nat.le_of_not_gt (fun h => right (R u h ((trn uv vr))))
  by_cases h : u ≤ a
  · exact span a h av (C a (Nat.le_refl _) ab)
  · exact span u (Nat.le_refl _) uv (C u ((wk (Nat.lt_of_not_ge h))) ub)

theorem avoids (H : Heads G l r) : ¬ Pattern G l r := by
  intro P
  cases P with
  | @w12110 a b c d f la ab bc cd df fr A B D X Y =>
    apply conflict G H (u:=c) (v:=c) ((trn (trn la (wk ab)) (wk bc))) rr ((trn (wk cd) (trn (wk df) fr)))
      (miss G X la rr) (miss G Y rr fr)
    intro j i k cut
    exact cut b d ((trn la (wk ab))) ((tl bc i)) ((lt k cd)) ((trn (wk df) fr)) B
  | @w22210 a b c d f la ab bc cd df fr A B C X Y =>
    apply conflict G H (u:=b) (v:=d) ((trn la (wk ab))) ((trn (wk bc) (wk cd))) ((trn (wk df) fr))
      (miss G X la rr) (miss G Y rr fr)
    intro j i k cut
    by_cases h : j < c
    · exact cut a c la ((tl ab i)) h ((trn (wk cd) (trn (wk df) fr))) A
    by_cases t : c < j
    · exact cut c f ((trn (trn la (wk ab)) (wk bc))) t ((lt k df)) fr C
    exact cut b d ((trn la (wk ab))) ((tl bc (ng h))) ((lt (ng t) cd)) ((trn (wk df) fr)) B
  | @w122110 a b c d e f la ab bc cd de ef fr A B C E X Y Z =>
    apply conflict G H (u:=c) (v:=c) ((trn (trn la (wk ab)) (wk bc))) rr ((trn (wk cd) (trn (wk de) (trn (wk ef) fr))))
      (miss G X la rr) (miss G Z (wk cd) fr)
    intro j i k cut
    exact cut b d ((trn la (wk ab))) ((tl bc i)) ((lt k cd)) ((trn (wk de) (trn (wk ef) fr))) B
  | @w232210 a b c d e f la ab bc cd de ef fr A B D X Y =>
    apply conflict G H (u:=c) (v:=d) ((trn (trn la (wk ab)) (wk bc))) (wk cd) ((trn (wk de) (trn (wk ef) fr)))
      (miss G X la rr) (miss G Y rr fr)
    intro j i k cut
    exact cut b e ((trn la (wk ab))) ((tl bc i)) ((lt k de)) ((trn (wk ef) fr)) B
  | @w323210 a b c d e f la ab bc cd de ef fr A C X =>
    apply conflict G H (u:=b) (v:=e) ((trn la (wk ab))) ((trn (wk bc) (trn (wk cd) (wk de)))) ((trn (wk ef) fr))
      (miss G X (trn la (wk ab)) rr) (miss G X rr (trn (wk ef) fr))
    intro j i k cut
    by_cases h : j < d
    · exact cut a d la ((tl ab i)) h ((trn (wk de) (trn (wk ef) fr))) A
    exact cut c f ((trn (trn la (wk ab)) (wk bc))) ((tl cd (ng h))) ((lt k ef)) fr C

-- Find an adjacent change, constructively.
theorem step (P : Nat → Prop) [DecidablePred P] {a b : Nat}
    (ab : a ≤ b) (A : P a) (B : ¬ P b) :
    ∃ i, a ≤ i ∧ i < b ∧ P i ∧ ¬ P (i+1) := by
  induction ab with
  | refl => exact False.elim (B A)
  | @step k ak ih =>
    by_cases h : P k
    · exact ⟨k,ak,Nat.lt_succ_self _,h,B⟩
    exact (ih h).elim fun i t => ⟨i,t.1,Nat.lt_succ_of_lt t.2.1,t.2.2⟩


theorem inner (C : Chain G l r) (F : ¬ Pattern G l r)
    {j : Nat} (lj : l ≤ j) (jr : j ≤ r)
    (L : ¬ (l ~> j)) (R : ¬ (j ~> r)) : Cut G l r j := by
  intro x y lx xj jy yr xy
  have jj : j ~> j := G.self j
  obtain ⟨s,ls,sj,S,T⟩ := step (fun t => ¬ (t ~> j)) lj L (fun h => h jj)
  have I : (s+1) ~> j := Decidable.of_not_not T
  obtain ⟨k,jk,kr,K,U⟩ := step (fun t => j ~> t) jr jj R
  have sx : s < x := Nat.lt_of_not_ge fun h => S (sub G xy h (wk jy))
  have yk : y ≤ k := Nat.le_of_not_gt fun h => U (sub G xy (wk xj) h)
  have B := C s ls ((tl sj jr))
  have D := C k ((trn lj jk)) kr
  by_cases ik : (s+1) ~> k
  · exact F (.w12110 ls (Nat.lt_succ_self _) ((lt sx xj)) ((tl jy yk)) (Nat.lt_succ_self _) kr B ik D S U)
  by_cases xk : x ~> k
  · have ix : s+1 < x := Nat.lt_of_not_ge fun h => ik (sub G xk h rr)
    by_cases tx : s ~> x
    · exact F (.w12110 ls sx xj ((tl jy yk)) (Nat.lt_succ_self _) kr tx xk D S U)
    exact F (.w122110 ls (Nat.lt_succ_self _) ix xj ((tl jy yk)) (Nat.lt_succ_self _) kr B I xk D tx ik U)
  by_cases iy : (s+1) ~> y
  · have ky : y < k := Nat.lt_of_not_ge fun h => ik (sub G iy rr h)
    by_cases yt : y ~> (k+1)
    · exact F (.w12110 ls (Nat.lt_succ_self _) ((lt sx xj)) jy ((Nat.lt_succ_of_le yk)) kr B iy yt S U)
    exact F (.w122110 ls (Nat.lt_succ_self _) ((lt sx xj)) jy ky (Nat.lt_succ_self _) kr B iy K D S ik yt)
  have ix : s+1 < x := Nat.lt_of_not_ge fun h => iy (sub G xy h rr)
  have ky : y < k := Nat.lt_of_not_ge fun h => xk (sub G xy rr h)
  exact F (.w22210 (up ls) ix xj jy ky (wk kr) I xy K iy xk)

theorem joinAt {t : Nat} (lt : l ≤ t) (tr : t ≤ r)
    (L : ∀ j, l ≤ j → j < t → l ~> j)
    (R : ∀ j, t < j → j ≤ r → j ~> r)
    (C : Cut G l r t) : Heads G l r := by
  refine ⟨t,t,lt,Nat.le_refl _,tr,L,R,?_⟩
  intro j a b
  exact (Nat.le_antisymm a b) ▸ C

theorem construct (lr : l ≤ r) (C : Chain G l r) (F : ¬ Pattern G l r) :
    Heads G l r := by
  by_cases lrE : l ~> r
  · apply joinAt G (Nat.le_refl l) lr
    · intro j lj jl; exact sub G lrE rr ((trn (wk jl) lr))
    · intro j lj jr; exact sub G lrE (wk lj) rr
    intro x y lx xl; exact False.elim (Nat.not_lt_of_ge lx xl)
  obtain ⟨u,lu,ur,A,X⟩ := step (fun i => l ~> i) lr (G.self l) lrE
  obtain ⟨q,lq,qr,Y,T⟩ := step (fun i => ¬ (i ~> r)) lr lrE (fun h => h (G.self r))
  have B : (q+1) ~> r := Decidable.of_not_not T
  have L : ∀ j, l ≤ j → j < u+1 → l ~> j := fun _ _ h => sub G A rr ((Nat.le_of_lt_succ h))
  have R : ∀ j, q < j → j ≤ r → j ~> r := fun _ h _ => sub G B h rr
  by_cases pq : u+1 ≤ q
  · refine ⟨u+1,q,(up lu),pq,(wk qr),L,R,?_⟩
    intro j pj jq
    exact inner G (j:=j) C F ((trn (up lu) pj)) ((trn jq (wk qr))) (miss G X rr pj) (miss G Y jq rr)
  by_cases lq' : l < q
  case neg =>
    apply joinAt G lq (wk qr) (fun j lj jq => L j lj ((tl jq (wk (Nat.lt_of_not_ge pq))))) R
    intro x y lx xq; exact False.elim (Nat.not_lt_of_ge ((trn (ng lq') lx)) xq)
  by_cases pr : u+1 < r
  case neg =>
    apply joinAt G (up lu) ur L (fun j pj jr => R j ((lt (wk (Nat.lt_of_not_ge pq)) pj)) jr)
    intro x y lx xp py yr; exact False.elim (Nat.not_lt_of_ge ((trn yr (ng pr))) py)
  by_cases qu : q < u
  · by_cases qp : q ~> (u+1)
    · exact False.elim (F (.w22210 (Nat.le_refl l) lq' qu (Nat.lt_succ_self _) pr (Nat.le_refl r) A qp
        (sub G B qu rr) X Y))
    by_cases gap : q+1 < u
    · exact False.elim (F (.w323210 (Nat.le_refl l) lq' (Nat.lt_succ_self _) gap (Nat.lt_succ_self _) pr
        (Nat.le_refl r) A B qp))
    apply joinAt G (t:=u) ((lu)) (wk ur) (fun j lj ju => L j lj ((Nat.lt_succ_of_lt ju))) (fun j uj jr => R j ((tl qu (wk uj))) jr)
    intro x y lx xu uy yr xy
    exact qp (sub G xy ((Nat.le_of_lt_succ (tl xu (ng gap)))) ((uy)))
  by_cases left : (q-1) ~> (u+1)
  · have lq2 : l < q-1 := Nat.lt_of_not_ge fun h => X (sub G left h rr)
    by_cases right : q ~> (u+2)
    · have r2 : u+2 < r := Nat.lt_of_not_ge fun h => Y (sub G right rr h)
      by_cases long : (q-1) ~> (u+2)
      · exact False.elim (F (.w232210 (Nat.le_refl l) lq2 (Nat.sub_lt (lt (Nat.zero_le l) lq') (Nat.lt_succ_self _)) (Nat.lt_succ_of_le (Nat.le_of_not_gt pq))
          (Nat.lt_succ_self _) r2 (Nat.le_refl r) (sub G A rr ((Nat.le_of_not_gt pq))) long
          (sub G B ((Nat.succ_le_succ (Nat.le_of_not_gt pq))) rr) X Y))
      exact False.elim (F (.w22210 (Nat.le_refl l) lq2 (Nat.sub_lt (lt (Nat.zero_le l) lq') (Nat.lt_succ_self _)) (Nat.lt_succ_of_le (Nat.le_of_not_gt pq))
          ((Nat.lt_succ_self _)) (wk r2) (sub G A rr ((Nat.le_of_not_gt pq))) left right X long))
    apply joinAt G (up lu) ur L (fun j pj jr => R j ((lt (wk (Nat.lt_of_not_ge pq)) pj)) jr)
    intro x y lx xp py yr xy
    exact right (sub G xy ((trn (Nat.le_of_lt_succ xp) (ng qu))) ((py)))
  apply joinAt G lq (wk qr) (fun j lj jq => L j lj ((tl jq (wk (Nat.lt_of_not_ge pq))))) R
  intro x y lx xq qy yr xy
  exact left (sub G xy ((Nat.le_sub_one_of_lt xq)) ((lt (ng qu) qy)))


-- Wang Definitions 3.1 and 4.1 in absolute indices. Deletion counts s-l,r-t.
def Wang (l r : Nat) :=
  ∃ a b s t, l ≤ a ∧ a ≤ b ∧ b ≤ r ∧ l ≤ s ∧ s ≤ a ∧ b ≤ t ∧ t ≤ r ∧
    ∀ x y, l ≤ x → x < y → y ≤ r →
    (x ~> y ↔ (y < a ∨ (y = a ∧ s ≤ x) ∨
      (a ≤ x ∧ y = x+1 ∧ y ≤ b) ∨ b < x ∨ (x = b ∧ y ≤ t)))

theorem threshold {a : Nat} (la : l ≤ a) :
    ∃ s, l ≤ s ∧ s ≤ a ∧ ∀ x, l ≤ x → (x ~> a ↔ s ≤ x) := by
  by_cases h : l ~> a
  · exact ⟨l,Nat.le_refl _,la,fun x lx => ⟨fun _ => lx,fun i => sub G h i rr⟩⟩
  obtain ⟨k,lk,ka,A,B⟩ := step (fun i => ¬ (i ~> a)) la h (fun t => t (G.self a))
  have V : (k+1) ~> a := Decidable.of_not_not B
  exact ⟨k+1,(up lk),ka,fun x _ =>
    ⟨fun e => Nat.lt_of_not_ge fun i => A (sub G e i rr),fun i => sub G V i rr⟩⟩

theorem thresholdRight {b : Nat} (br : b ≤ r) :
    ∃ t, b ≤ t ∧ t ≤ r ∧ ∀ y, y ≤ r → (b ~> y ↔ y ≤ t) := by
  by_cases h : b ~> r
  · exact ⟨r,br,rr,fun _ yr => ⟨fun _ => yr,fun i => sub G h rr i⟩⟩
  obtain ⟨t,bt,tr,A,B⟩ := step (fun i => b ~> i) br (G.self b) h
  exact ⟨t,bt,wk tr,fun _ _ =>
    ⟨fun e => Nat.le_of_not_gt fun i => B (sub G e rr i),fun i => sub G A rr i⟩⟩

theorem explicitForm (C : Chain G l r) (H : Heads G l r) : Wang G l r := by
  obtain ⟨a,b,la,ab,br,L,R,Z⟩ := H
  obtain ⟨s,ls,sa,S⟩ := threshold G la
  obtain ⟨t,bt,tr,T⟩ := thresholdRight G br
  refine ⟨a,b,s,t,la,ab,br,ls,sa,bt,tr,?_⟩
  intro x y lx xy yr
  constructor
  · intro e
    by_cases ya : y < a
    · exact .inl ya
    by_cases ay : a < y
    case neg =>
      have eq : y = a := Nat.le_antisymm (ng ay) (ng ya)
      exact .inr (.inl ⟨eq,(S x lx).mp (sub G e rr (ng ya))⟩)
    have ax : a ≤ x := Nat.le_of_not_gt fun h => Z a rr ab x y lx h ay yr e
    by_cases bx : b < x
    · exact .inr (.inr (.inr (.inl bx)))
    by_cases xb : x < b
    · have yx : y ≤ x+1 := Nat.le_of_not_gt fun h => Z (x+1) (up ax) xb x y lx (Nat.lt_succ_self _) h yr e
      exact .inr (.inr (.inl ⟨ax,Nat.le_antisymm yx xy,(trn yx xb)⟩))
    have eq : x = b := Nat.le_antisymm (ng bx) (ng xb)
    exact .inr (.inr (.inr (.inr ⟨eq,(T y yr).mp (sub G e (ng bx) rr)⟩)))
  · intro h
    rcases h with h | ⟨h,i⟩ | ⟨u,h,v⟩ | h | ⟨h,i⟩
    · exact sub G (L y ((trn lx (wk xy))) h) lx rr
    · exact sub G ((S x lx).mpr i) rr ((Nat.le_of_eq h))
    · exact sub G (C x lx ((tl xy yr))) rr ((Nat.le_of_eq h))
    · exact sub G (R x h ((trn (wk xy) yr))) rr yr
    · exact sub G (a:=b) (b:=y) ((T y yr).mpr i) ((Nat.le_of_eq h.symm)) rr

theorem implicitForm (H : Wang G l r) : Heads G l r := by
  obtain ⟨a,b,s,t,la,ab,br,ls,sa,bt,tr,h⟩ := H
  refine ⟨a,b,la,ab,br,?_,?_,?_⟩
  · intro j lj ja
    by_cases i : l < j
    · exact (h l j rr i ((trn (wk ja) (trn ab br)))).mpr (.inl ja)
    exact Nat.le_trans (ng i) (G.self l)
  · intro j bj jr
    by_cases i : j < r
    · exact (h j r ((trn (trn la ab) (wk bj))) i rr).mpr (.inr (.inr (.inr (.inl bj))))
    exact Nat.le_trans (ng i) (G.self j)
  intro j aj jb x y lx xj jy yr e
  rcases (h x y lx ((tl xj (wk jy))) yr).mp e with v | ⟨v,_⟩ | ⟨_,v,_⟩ | v | ⟨v,_⟩
  · exact Nat.not_lt_of_ge (trn aj (wk jy)) v
  · exact Nat.not_lt_of_ge (trn (Nat.le_of_eq v) aj) jy
  · exact Nat.not_lt_of_ge (trn (Nat.le_of_eq v) xj) jy
  · exact Nat.not_lt_of_ge (trn (wk xj) jb) v
  · exact Nat.not_lt_of_ge (trn jb (Nat.le_of_eq v.symm)) xj

theorem connected (lr : l ≤ r) (C : Chain G l r) :
    Wang G l r ↔ ¬ Pattern G l r :=
  ⟨fun w => avoids G (implicitForm G w),fun f => explicitForm G C (construct G lr C f)⟩

theorem chainEdge {a b : Nat} (E : a ~> b) : Chain G a b :=
  fun i ai ib => sub G E ai ib

theorem combine {a b c d : Nat} (cb : c ≤ b) (X : Chain G a b) (Y : Chain G c d) :
    Chain G a d := by
  intro i ai id
  by_cases h : i < b
  · exact X i ai h
  exact Y i ((trn cb (ng h))) id

theorem localize (P : Pattern G l r) :
    ∃ a f, l ≤ a ∧ a ≤ f ∧ f ≤ r ∧ Chain G a f ∧
      ∀ u v, u ≤ a → f ≤ v → Pattern G u v := by
  cases P with
  | @w12110 a b c d f la ab bc cd df fr A B D X Y =>
    exact ⟨a,f,la,(trn (wk ab) (trn (wk bc) (trn (wk cd) (wk df)))),fr,
      combine G (Nat.le_refl _) (chainEdge G A) (combine G (Nat.le_refl _) (chainEdge G B) (chainEdge G D)),
      fun _ _ i j => .w12110 i ab bc cd df j A B D X Y⟩
  | @w22210 a b c d f la ab bc cd df fr A B C X Y =>
    exact ⟨a,f,la,(trn (wk ab) (trn (wk bc) (trn (wk cd) (wk df)))),fr,combine G (Nat.le_refl _) (chainEdge G A) (chainEdge G C),
      fun _ _ i j => .w22210 i ab bc cd df j A B C X Y⟩
  | @w122110 a b c d e f la ab bc cd de ef fr A B C E X Y Z =>
    exact ⟨a,f,la,(trn (wk ab) (trn (wk bc) (trn (wk cd) (trn (wk de) (wk ef))))),fr,combine G (Nat.le_refl _) (chainEdge G A)
      (combine G (wk cd) (chainEdge G B) (combine G (Nat.le_refl _) (chainEdge G C) (chainEdge G E))),
      fun _ _ i j => .w122110 i ab bc cd de ef j A B C E X Y Z⟩
  | @w232210 a b c d e f la ab bc cd de ef fr A B D X Y =>
    exact ⟨a,f,la,(trn (wk ab) (trn (wk bc) (trn (wk cd) (trn (wk de) (wk ef))))),fr,combine G (wk bc) (chainEdge G A)
      (combine G (wk de) (chainEdge G B) (chainEdge G D)),
      fun _ _ i j => .w232210 i ab bc cd de ef j A B D X Y⟩
  | @w323210 a b c d e f la ab bc cd de ef fr A C X =>
    exact ⟨a,f,la,(trn (wk ab) (trn (wk bc) (trn (wk cd) (trn (wk de) (wk ef))))),fr,combine G (wk cd) (chainEdge G A) (chainEdge G C),
      fun _ _ i j => .w323210 i ab bc cd de ef j A C X⟩

-- A component is a maximal interval linked by consecutive edges.
-- Unions means each connected component is a two-headed melting lollipop.
-- Such unions may also use disconnected presentations. Each presentation
-- avoids the five patterns, and each pattern lies in a single component.
def Component (n l r : Nat) :=
  l ≤ r ∧ r < n ∧ Chain G l r ∧
  (∀ i, i+1 = l → ¬ (i ~> l)) ∧ (r+1 < n → ¬ (r ~> (r+1)))

def Unions (n : Nat) := ∀ l r, Component G n l r → Wang G l r
def Free (n : Nat) := ∀ l r, r < n → ¬ Pattern G l r

theorem extendLeft (l : Nat) :
    ∃ u, u ≤ l ∧ Chain G u l ∧ (∀ i, i+1 = u → ¬ (i ~> u)) := by
  induction l with
  | zero =>
    refine ⟨0,(rr),fun i a b => False.elim (Nat.not_lt_of_ge a b),?_⟩
    intro i eq; exact False.elim (Nat.noConfusion eq)
  | succ l ih =>
    by_cases h : l ~> (l+1)
    · obtain ⟨u,ul,A,B⟩ := ih
      exact ⟨u,(up ul),combine G (Nat.le_refl _) A (chainEdge G h),B⟩
    refine ⟨l+1,(rr),fun i a b => False.elim (Nat.not_lt_of_ge a b),?_⟩
    intro i eq e
    exact h (sub G e ((Nat.le_of_eq (Nat.succ.inj eq))) rr)

theorem extendRight (n r k : Nat) (rn : r < n) (bound : n ≤ r+k+1) :
    ∃ v, r ≤ v ∧ v < n ∧ Chain G r v ∧ (v+1 < n → ¬ (v ~> (v+1))) := by
  induction k generalizing r with
  | zero =>
    refine ⟨r,(rr),rn,fun i a b => False.elim (Nat.not_lt_of_ge a b),?_⟩
    intro h; exact False.elim (Nat.not_lt_of_ge bound h)
  | succ k ih =>
    by_cases h : r+1 < n ∧ r ~> (r+1)
    · obtain ⟨v,rv,vn,A,B⟩ := ih (r+1) h.1 ((trn bound (Nat.le_of_eq (congrArg Nat.succ (Nat.succ_add r k).symm))))
      exact ⟨v,(wk rv),vn,combine G (Nat.le_refl _) (chainEdge G h.2) A,B⟩
    exact ⟨r,(rr),rn,fun i a b => False.elim (Nat.not_lt_of_ge a b),fun t e => h ⟨t,e⟩⟩

theorem classification (n : Nat) : Unions G n ↔ Free G n := by
  constructor
  · intro H l r rn p
    obtain ⟨a,f,la,af,fr,c,M⟩ := localize G p
    obtain ⟨u,ua,A,L⟩ := extendLeft G a
    obtain ⟨v,fv,vn,B,R⟩ := extendRight G n f n ((lt fr rn)) ((up (Nat.le_add_left n f)))
    have uv : u ≤ v := (trn ua (trn af fv))
    have C := combine G (Nat.le_refl _) A (combine G (Nat.le_refl _) c B)
    exact (connected G uv C).mp (H u v ⟨uv,vn,C,L,R⟩) (M u v ua fv)
  intro F l r H
  exact (connected G H.1 H.2.2.1).mpr (F l r H.2.1)


#print axioms sub
#print axioms miss
#print axioms conflict
#print axioms avoids
#print axioms step
#print axioms inner
#print axioms joinAt
#print axioms construct
#print axioms threshold
#print axioms thresholdRight
#print axioms explicitForm
#print axioms implicitForm
#print axioms connected
#print axioms chainEdge
#print axioms combine
#print axioms localize
#print axioms extendLeft
#print axioms extendRight
#print axioms classification
end RibbonSchur.ForbiddenEquivalence
