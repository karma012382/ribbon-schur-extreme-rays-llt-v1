import RibbonSchur.AlgebraRing
set_option genInjectivity false
set_option genCtorIdx false

namespace RibbonSchur.Algebra

instance reifyOfNatMul (ρ ρ1 ρ2 : List Int) (m n : Nat) (a b : Ex)
    [h1 : Reify ρ (Int.ofNat m) a ρ1] [h2 : Reify ρ1 (Int.ofNat n) b ρ2] :
    Reify ρ (Int.ofNat (m * n)) (.mul a b) ρ2 :=
  reifyMul ρ ρ1 ρ2 (Int.ofNat m) (Int.ofNat n) a b

instance reifyOfNatAdd (ρ ρ1 ρ2 : List Int) (m n : Nat) (a b : Ex)
    [h1 : Reify ρ (Int.ofNat m) a ρ1] [h2 : Reify ρ1 (Int.ofNat n) b ρ2] :
    Reify ρ (Int.ofNat (m + n)) (.add a b) ρ2 :=
  reifyAdd ρ ρ1 ρ2 (Int.ofNat m) (Int.ofNat n) a b

theorem natAbs_negOfNat (n : Nat) : (Int.negOfNat n).natAbs = n := by cases n <;> rfl

theorem natAbs_mul_ofNat (a : Int) (n : Nat) : (a * Int.ofNat n).natAbs = a.natAbs * n := by
  cases a with
  | ofNat m => rfl
  | negSucc m => exact natAbs_negOfNat _

theorem ofNat_inj {m n : Nat} (h : Int.ofNat m = Int.ofNat n) : m = n := Int.ofNat.inj h

theorem zmul_eq_zero {a : Int} {n : Nat} (hn : 0 < n) (h : a * Int.ofNat n = 0) : a = 0 := by
  have h1 : a.natAbs * n = 0 := by rw [← natAbs_mul_ofNat, h]; rfl
  have h2 : a.natAbs = 0 := by
    cases Nat.eq_zero_or_pos a.natAbs with
    | inl h => exact h
    | inr h => exact absurd h1 (Nat.ne_of_gt (Nat.mul_pos h hn))
  cases a with
  | ofNat m => exact congrArg Int.ofNat h2
  | negSucc m => exact absurd h2 (nsucc_ne_zero m)

theorem zmul_cancel {a b : Int} {n : Nat} (hn : 0 < n)
    (h : a * Int.ofNat n = b * Int.ofNat n) : a = b := by
  refine req_of_sub_zero (zmul_eq_zero hn ?_)
  lin_eq h

theorem znn_iff (a : Int) : 0 ≤ a ↔ ∃ n : Nat, a = Int.ofNat n := by
  have e : a - 0 = a := by ring
  constructor
  · intro h
    have h1 : Int.NonNeg (a - 0) := h
    rw [e] at h1
    cases h1 with
    | mk n => exact ⟨n, rfl⟩
  · intro h
    obtain ⟨n, hn⟩ := h
    show Int.NonNeg (a - 0)
    rw [e, hn]; exact Int.NonNeg.mk n

theorem zle_iff (a b : Int) : a ≤ b ↔ 0 ≤ b - a := by
  have e : b - a - 0 = b - a := by ring
  constructor
  · intro h
    show Int.NonNeg (b - a - 0)
    rw [e]; exact h
  · intro h
    have h1 : Int.NonNeg (b - a - 0) := h
    rw [e] at h1; exact h1

theorem znn_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  obtain ⟨m, rfl⟩ := (znn_iff a).1 ha
  obtain ⟨n, rfl⟩ := (znn_iff b).1 hb
  exact (znn_iff _).2 ⟨m + n, rfl⟩

theorem znn_mul {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  obtain ⟨m, rfl⟩ := (znn_iff a).1 ha
  obtain ⟨n, rfl⟩ := (znn_iff b).1 hb
  exact (znn_iff _).2 ⟨m * n, rfl⟩

theorem znn_total (a : Int) : 0 ≤ a ∨ 0 ≤ -a := by
  cases a with
  | ofNat n => exact Or.inl ((znn_iff _).2 ⟨n, rfl⟩)
  | negSucc n => exact Or.inr ((znn_iff _).2 ⟨n+1, rfl⟩)

theorem znn_antisymm {a : Int} (h1 : 0 ≤ a) (h2 : 0 ≤ -a) : a = 0 := by
  obtain ⟨m, rfl⟩ := (znn_iff a).1 h1
  obtain ⟨n, hn⟩ := (znn_iff _).1 h2
  cases m with
  | zero => rfl
  | succ m => cases hn

theorem znn_of_mul {a : Int} {n : Nat} (hn : 0 < n) (h : 0 ≤ a * Int.ofNat n) : 0 ≤ a := by
  cases znn_total a with
  | inl h1 => exact h1
  | inr h1 =>
    have h2 : 0 ≤ -(a * Int.ofNat n) := by
      have h3 := znn_mul h1 ((znn_iff (Int.ofNat n)).2 ⟨n, rfl⟩)
      rw [zneg_mul] at h3; exact h3
    rw [zmul_eq_zero hn (znn_antisymm h h2)]
    exact (znn_iff 0).2 ⟨0, rfl⟩

def Q : Type := Rat

namespace Q

def num (p : Q) : Int := Rat.num p

def den (p : Q) : Nat := Rat.den p

theorem den_pos (p : Q) : 0 < p.den := Nat.pos_of_ne_zero (Rat.den_nz p)

theorem coprime (p : Q) : Nat.gcd p.num.natAbs p.den = 1 := Rat.reduced p

instance algebraRatInst1 : DecidableEq Q := inferInstanceAs (DecidableEq Rat)

theorem ext {p q : Q} (h1 : p.num = q.num) (h2 : p.den = q.den) : p = q := by
  cases p with
  | mk' a b hb hr =>
    cases q with
    | mk' c d hd hs =>
      have e1 : a = c := h1
      have e2 : b = d := h2
      subst e1; subst e2; rfl

def withSign (a : Int) (k : Nat) : Int :=
  match a with
  | .ofNat _ => .ofNat k
  | .negSucc _ => Int.negOfNat k

theorem withSign_natAbs (a : Int) (k : Nat) : (withSign a k).natAbs = k := by
  cases a with
  | ofNat _ => rfl
  | negSucc _ => exact natAbs_negOfNat k

theorem withSign_mul (a : Int) (k g : Nat) (h : g * k = a.natAbs) :
    withSign a k * Int.ofNat g = a := by
  cases a with
  | ofNat m =>
    have h1 : g * k = m := h
    show Int.ofNat (k * g) = Int.ofNat m
    rw [Nat.mul_comm, h1]
  | negSucc m =>
    have h1 : g * k = m + 1 := h
    show Int.negOfNat k * Int.ofNat g = Int.negSucc m
    rw [negOfNat_eq, zneg_mul]
    show -(Int.ofNat (k * g)) = _
    rw [Nat.mul_comm, h1]; rfl

theorem div_gcd_pos (m : Nat) {n : Nat} (hn : 0 < n) : 0 < n / Nat.gcd m n := by
  have h := mul_div_cancel_dvd (gcd_pos_right m hn) (gcd_dvd m n).2
  exact npos_of_mul_pos_right (by rw [h]; exact hn)

def mk (a : Int) (b : Nat) (hb : 0 < b) : Q :=
  Rat.mk' (withSign a (a.natAbs / Nat.gcd a.natAbs b)) (b / Nat.gcd a.natAbs b)
    (Nat.ne_of_gt (div_gcd_pos _ hb))
    (by
      show Nat.gcd (withSign a (a.natAbs / Nat.gcd a.natAbs b)).natAbs _ = 1
      rw [withSign_natAbs]; exact gcd_div_coprime _ hb)

theorem mk_spec (a : Int) (b : Nat) (hb : 0 < b) :
    (mk a b hb).num * Int.ofNat b = a * Int.ofNat (mk a b hb).den := by
  have hg := gcd_pos_right a.natAbs hb
  have h1 : (mk a b hb).num * Int.ofNat (Nat.gcd a.natAbs b) = a :=
    withSign_mul _ _ _ (mul_div_cancel_dvd hg (gcd_dvd _ _).1)
  have h2 : Nat.gcd a.natAbs b * (mk a b hb).den = b :=
    mul_div_cancel_dvd hg (gcd_dvd _ _).2
  have h3 : Int.ofNat b = Int.ofNat (Nat.gcd a.natAbs b) * Int.ofNat (mk a b hb).den :=
    (congrArg Int.ofNat h2).symm
  rw [h3, ← zmul_assoc, h1]

theorem eq_of_cross {p q : Q} (h : p.num * Int.ofNat q.den = q.num * Int.ofNat p.den) : p = q := by
  have h1 : p.num.natAbs * q.den = q.num.natAbs * p.den := by
    rw [← natAbs_mul_ofNat, ← natAbs_mul_ofNat, h]
  have d1 : q.den ∣ p.den := by
    refine coprime_dvd ((gcd_comm _ _).trans q.coprime) ?_
    rw [← h1]; exact ndvd_mul_left _ _
  have d2 : p.den ∣ q.den := by
    refine coprime_dvd ((gcd_comm _ _).trans p.coprime) ?_
    rw [h1]; exact ndvd_mul_left _ _
  have hd : p.den = q.den := ndvd_antisymm d2 d1
  refine ext ?_ hd
  rw [hd] at h
  exact zmul_cancel q.den_pos h

theorem mk_congr {a c : Int} {b d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * Int.ofNat d = c * Int.ofNat b) : mk a b hb = mk c d hd := by
  have h1 := mk_spec a b hb
  have h2 := mk_spec c d hd
  apply eq_of_cross
  apply zmul_cancel (Nat.mul_pos hb hd)
  generalize (mk a b hb).num = x at *
  generalize (mk a b hb).den = y at *
  generalize (mk c d hd).num = z at *
  generalize (mk c d hd).den = w at *
  calc x * Int.ofNat w * Int.ofNat (b * d)
      = (x * Int.ofNat b) * (Int.ofNat w * Int.ofNat d) := by ring
    _ = (a * Int.ofNat y) * (Int.ofNat w * Int.ofNat d) := by rw [h1]
    _ = (a * Int.ofNat d) * (Int.ofNat w * Int.ofNat y) := by ring
    _ = (c * Int.ofNat b) * (Int.ofNat w * Int.ofNat y) := by rw [h]
    _ = (c * Int.ofNat w) * (Int.ofNat b * Int.ofNat y) := by ring
    _ = (z * Int.ofNat d) * (Int.ofNat b * Int.ofNat y) := by rw [h2]
    _ = z * Int.ofNat y * Int.ofNat (b * d) := by ring

theorem mk_self (p : Q) : mk p.num p.den p.den_pos = p := by
  apply eq_of_cross
  exact mk_spec p.num p.den p.den_pos

theorem rep (p : Q) : ∃ (a : Int) (b : Nat) (hb : 0 < b), p = mk a b hb :=
  ⟨p.num, p.den, p.den_pos, (mk_self p).symm⟩

def ofNat (n : Nat) : Q := Rat.mk' (Int.ofNat n) 1 (nsucc_ne_zero 0) (gcd_one_right n)

theorem ofNat_eq (n : Nat) : ofNat n = mk (Int.ofNat n) 1 Nat.one_pos :=
  (mk_self (ofNat n)).symm

def add (p q : Q) : Q :=
  mk (p.num * Int.ofNat q.den + q.num * Int.ofNat p.den) (p.den * q.den)
    (Nat.mul_pos p.den_pos q.den_pos)

def mul (p q : Q) : Q :=
  mk (p.num * q.num) (p.den * q.den) (Nat.mul_pos p.den_pos q.den_pos)

def neg (p : Q) : Q := mk (-p.num) p.den p.den_pos

def sub (p q : Q) : Q := add p (neg q)

def inv (p : Q) : Q :=
  match p.num with
  | .ofNat 0 => ofNat 0
  | .ofNat (n+1) => mk (Int.ofNat p.den) (n+1) (Nat.succ_pos n)
  | .negSucc n => mk (-Int.ofNat p.den) (n+1) (Nat.succ_pos n)

def le (p q : Q) : Prop := p.num * Int.ofNat q.den ≤ q.num * Int.ofNat p.den

def lt (p q : Q) : Prop := p.num * Int.ofNat q.den < q.num * Int.ofNat p.den

instance algebraRatInst2 : Add Q := ⟨add⟩
instance algebraRatInst3 : Mul Q := ⟨mul⟩
instance algebraRatInst4 : Neg Q := ⟨neg⟩
instance algebraRatInst5 : Sub Q := ⟨sub⟩
instance algebraRatInst6 : Inv Q := ⟨inv⟩
instance algebraRatInst7 : Div Q := ⟨fun p q => mul p (inv q)⟩
instance algebraRatInst8 (n : Nat) : OfNat Q n := ⟨ofNat n⟩
instance algebraRatInst9 : NatCast Q := ⟨ofNat⟩
instance algebraRatInst10 : LE Q := ⟨le⟩
instance algebraRatInst11 : LT Q := ⟨lt⟩
instance algebraRatInst12 (p q : Q) : Decidable (p ≤ q) :=
  inferInstanceAs (Decidable (p.num * Int.ofNat q.den ≤ q.num * Int.ofNat p.den))
instance algebraRatInst13 (p q : Q) : Decidable (p < q) :=
  inferInstanceAs (Decidable (p.num * Int.ofNat q.den < q.num * Int.ofNat p.den))
instance algebraRatInst14 : Inhabited Q := ⟨ofNat 0⟩

theorem add_mk (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mk a b hb + mk c d hd
      = mk (a * Int.ofNat d + c * Int.ofNat b) (b * d) (Nat.mul_pos hb hd) := by
  have h1 := mk_spec a b hb
  have h2 := mk_spec c d hd
  show add (mk a b hb) (mk c d hd) = _
  unfold add
  apply mk_congr
  generalize (mk a b hb).num = x at *
  generalize (mk a b hb).den = y at *
  generalize (mk c d hd).num = z at *
  generalize (mk c d hd).den = w at *
  calc (x * Int.ofNat w + z * Int.ofNat y) * Int.ofNat (b * d)
      = (x * Int.ofNat b) * (Int.ofNat w * Int.ofNat d)
          + (z * Int.ofNat d) * (Int.ofNat y * Int.ofNat b) := by ring
    _ = (a * Int.ofNat y) * (Int.ofNat w * Int.ofNat d)
          + (c * Int.ofNat w) * (Int.ofNat y * Int.ofNat b) := by rw [h1, h2]
    _ = (a * Int.ofNat d + c * Int.ofNat b) * Int.ofNat (y * w) := by ring

theorem mul_mk (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mk a b hb * mk c d hd = mk (a * c) (b * d) (Nat.mul_pos hb hd) := by
  have h1 := mk_spec a b hb
  have h2 := mk_spec c d hd
  show mul (mk a b hb) (mk c d hd) = _
  unfold mul
  apply mk_congr
  generalize (mk a b hb).num = x at *
  generalize (mk a b hb).den = y at *
  generalize (mk c d hd).num = z at *
  generalize (mk c d hd).den = w at *
  calc x * z * Int.ofNat (b * d)
      = (x * Int.ofNat b) * (z * Int.ofNat d) := by ring
    _ = (a * Int.ofNat y) * (c * Int.ofNat w) := by rw [h1, h2]
    _ = a * c * Int.ofNat (y * w) := by ring

theorem neg_mk (a : Int) (b : Nat) (hb : 0 < b) : -(mk a b hb) = mk (-a) b hb := by
  have h1 := mk_spec a b hb
  show neg (mk a b hb) = _
  unfold neg
  apply mk_congr
  rw [zneg_mul, h1, zneg_mul]

theorem zero_mk (b : Nat) (hb : 0 < b) : mk 0 b hb = 0 := by
  show _ = ofNat 0
  rw [ofNat_eq]
  apply mk_congr
  show (0:Int) * Int.ofNat 1 = 0 * Int.ofNat b
  ring

theorem one_eq : (1 : Q) = mk 1 1 Nat.one_pos := ofNat_eq 1

instance algebraRatInst15 : CRing Q where
  add_comm p q := by
    obtain ⟨a, b, hb, rfl⟩ := rep p
    obtain ⟨c, d, hd, rfl⟩ := rep q
    rw [add_mk, add_mk]; apply mk_congr; ring
  add_assoc p q r := by
    obtain ⟨a, b, hb, rfl⟩ := rep p
    obtain ⟨c, d, hd, rfl⟩ := rep q
    obtain ⟨e, f, hf, rfl⟩ := rep r
    rw [add_mk, add_mk, add_mk, add_mk]; apply mk_congr; ring
  zero_add p := by
    obtain ⟨a, b, hb, rfl⟩ := rep p
    rw [← zero_mk 1 Nat.one_pos, add_mk]; apply mk_congr
    show (0 * Int.ofNat b + a * 1) * Int.ofNat b = a * Int.ofNat (1 * b)
    rw [Nat.one_mul]; ring
  neg_add p := by
    obtain ⟨a, b, hb, rfl⟩ := rep p
    rw [neg_mk, add_mk, ← zero_mk 1 Nat.one_pos]; apply mk_congr
    show (-a * Int.ofNat b + a * Int.ofNat b) * 1 = 0 * Int.ofNat (b * b)
    ring
  sub_eq _ _ := rfl
  mul_comm p q := by
    obtain ⟨a, b, hb, rfl⟩ := rep p
    obtain ⟨c, d, hd, rfl⟩ := rep q
    rw [mul_mk, mul_mk]; apply mk_congr; ring
  mul_assoc p q r := by
    obtain ⟨a, b, hb, rfl⟩ := rep p
    obtain ⟨c, d, hd, rfl⟩ := rep q
    obtain ⟨e, f, hf, rfl⟩ := rep r
    rw [mul_mk, mul_mk, mul_mk, mul_mk]; apply mk_congr; ring
  one_mul p := by
    obtain ⟨a, b, hb, rfl⟩ := rep p
    rw [one_eq, mul_mk]; apply mk_congr
    show 1 * a * Int.ofNat b = a * Int.ofNat (1 * b)
    rw [Nat.one_mul]; ring
  add_mul p q r := by
    obtain ⟨a, b, hb, rfl⟩ := rep p
    obtain ⟨c, d, hd, rfl⟩ := rep q
    obtain ⟨e, f, hf, rfl⟩ := rep r
    rw [add_mk, mul_mk, mul_mk, mul_mk, add_mk]; apply mk_congr; ring
  nat_succ n := by
    show ofNat (n+1) = ofNat n + ofNat 1
    rw [ofNat_eq, ofNat_eq n, ofNat_eq 1, add_mk]; apply mk_congr
    show (Int.ofNat n + 1) * 1 = (Int.ofNat n * 1 + 1 * 1) * 1
    ring

theorem num_zero_of {p : Q} (h : p.num = 0) : p = 0 := by
  have h1 := mk_self p
  rw [← h1]
  have h2 : mk p.num p.den p.den_pos = mk 0 p.den p.den_pos := by
    apply mk_congr; rw [h]
  rw [h2]; exact zero_mk _ _

theorem mul_inv_cancel {p : Q} (hp : p ≠ 0) : p * p⁻¹ = 1 := by
  have hself := mk_self p
  have hd := p.den_pos
  show p * inv p = 1
  unfold inv
  cases h : p.num with
  | ofNat n =>
    cases n with
    | zero => exact absurd (num_zero_of h) hp
    | succ n =>
      show p * mk (Int.ofNat p.den) (n+1) (Nat.succ_pos n) = 1
      have h1 : p * mk (Int.ofNat p.den) (n+1) (Nat.succ_pos n)
          = mk p.num p.den hd * mk (Int.ofNat p.den) (n+1) (Nat.succ_pos n) :=
        congrArg (· * mk (Int.ofNat p.den) (n+1) (Nat.succ_pos n)) hself.symm
      rw [h1, mul_mk, one_eq]; apply mk_congr
      rw [h]
      show Int.ofNat (n+1) * Int.ofNat p.den * 1 = 1 * Int.ofNat (p.den * (n+1))
      ring
  | negSucc n =>
    show p * mk (-Int.ofNat p.den) (n+1) (Nat.succ_pos n) = 1
    have h1 : p * mk (-Int.ofNat p.den) (n+1) (Nat.succ_pos n)
        = mk p.num p.den hd * mk (-Int.ofNat p.den) (n+1) (Nat.succ_pos n) :=
      congrArg (· * mk (-Int.ofNat p.den) (n+1) (Nat.succ_pos n)) hself.symm
    rw [h1, mul_mk, one_eq]; apply mk_congr
    rw [h]
    show -Int.ofNat (n+1) * -Int.ofNat p.den * 1 = 1 * Int.ofNat (p.den * (n+1))
    ring

theorem nn_mk (a : Int) (b : Nat) (hb : 0 < b) : 0 ≤ (mk a b hb).num ↔ 0 ≤ a := by
  have h := mk_spec a b hb
  constructor
  · intro h1
    apply znn_of_mul (mk a b hb).den_pos
    rw [← h]; exact znn_mul h1 ((znn_iff _).2 ⟨b, rfl⟩)
  · intro h1
    apply znn_of_mul hb
    rw [h]; exact znn_mul h1 ((znn_iff _).2 ⟨_, rfl⟩)

theorem le_iff_nn (p q : Q) : p ≤ q ↔ 0 ≤ (q - p).num := by
  have e : q - p = mk (q.num * Int.ofNat p.den + -p.num * Int.ofNat q.den) (q.den * p.den)
      (Nat.mul_pos q.den_pos p.den_pos) := by
    show q + -p = _
    have h1 : q + -p = mk q.num q.den q.den_pos + -(mk p.num p.den p.den_pos) := by
      rw [mk_self, mk_self]
    rw [h1, neg_mk, add_mk]
  have e2 : q.num * Int.ofNat p.den + -p.num * Int.ofNat q.den
      = q.num * Int.ofNat p.den - p.num * Int.ofNat q.den := by ring
  rw [e]
  constructor
  · intro h
    refine (nn_mk _ _ _).2 ?_
    rw [e2]; exact (zle_iff _ _).1 h
  · intro h
    have h1 := (nn_mk _ _ _).1 h
    rw [e2] at h1; exact (zle_iff _ _).2 h1

theorem nn_iff (p : Q) : 0 ≤ p ↔ 0 ≤ p.num := by
  have h := le_iff_nn 0 p
  have e : p - 0 = p := by ring
  rw [e] at h; exact h

theorem lt_iff_not_le (p q : Q) : p < q ↔ ¬ q ≤ p := by
  have key : ∀ a b : Int, a < b ↔ ¬ b ≤ a := by
    intro a b
    have e1 : a < b ↔ 0 ≤ b - (a + 1) := zle_iff (a+1) b
    have e2 := zle_iff b a
    have h3 : b - (a + 1) = (b - a) - 1 := by ring
    have h4 : a - b = -(b - a) := by ring
    rw [h3] at e1
    rw [h4] at e2
    constructor
    · intro h h'
      have h1 := e1.1 h
      have h2 := e2.1 h'
      have h5 := znn_add h1 h2
      have h6 : b - a - 1 + -(b - a) = Int.negSucc 0 := by
        show b - a - 1 + -(b - a) = -1
        ring
      rw [h6] at h5
      obtain ⟨n, hn⟩ := (znn_iff _).1 h5
      cases hn
    · intro h
      refine e1.2 ?_
      generalize hd : b - a = d at *
      cases d with
      | negSucc n => exact absurd (e2.2 ((znn_iff _).2 ⟨n+1, rfl⟩)) h
      | ofNat n =>
        cases n with
        | zero => exact absurd (e2.2 ((znn_iff _).2 ⟨0, rfl⟩)) h
        | succ n =>
          refine (znn_iff _).2 ⟨n, ?_⟩
          show Int.ofNat n + 1 - 1 = Int.ofNat n
          ring
  exact key _ _

theorem nonneg_add {p q : Q} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ p + q := by
  have h1 := (nn_iff p).1 hp
  have h2 := (nn_iff q).1 hq
  refine (nn_iff _).2 ((nn_mk _ _ (Nat.mul_pos p.den_pos q.den_pos)).2 ?_)
  exact znn_add (znn_mul h1 ((znn_iff _).2 ⟨_, rfl⟩)) (znn_mul h2 ((znn_iff _).2 ⟨_, rfl⟩))

theorem nonneg_mul {p q : Q} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ p * q := by
  have h1 := (nn_iff p).1 hp
  have h2 := (nn_iff q).1 hq
  refine (nn_iff _).2 ((nn_mk _ _ (Nat.mul_pos p.den_pos q.den_pos)).2 ?_)
  exact znn_mul h1 h2

theorem nonneg_total (p : Q) : 0 ≤ p ∨ 0 ≤ -p := by
  cases znn_total p.num with
  | inl h => exact Or.inl ((nn_iff p).2 h)
  | inr h => exact Or.inr ((nn_iff _).2 ((nn_mk _ _ p.den_pos).2 h))

theorem nonneg_antisymm {p : Q} (h1 : 0 ≤ p) (h2 : 0 ≤ -p) : p = 0 :=
  num_zero_of (znn_antisymm ((nn_iff p).1 h1) ((nn_mk _ _ p.den_pos).1 ((nn_iff (-p)).1 h2)))

theorem ofNat_nonneg (n : Nat) : (0 : Q) ≤ ofNat n :=
  (nn_iff _).2 ((znn_iff _).2 ⟨n, rfl⟩)

end Q

attribute [irreducible] Q.add Q.mul Q.neg Q.sub Q.inv Q.le Q.lt Q.ofNat Q.mk

end RibbonSchur.Algebra
