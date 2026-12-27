import Init
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
namespace RibbonSchur.MixedChainWitness

-- b=(1,1,1,3,1,2,1). A complete traversal of labelled subsets.
def R : Nat := 16777216
def degrees : List Nat := [0,1,1,1,1,2,3,1,1,2,1]

def earlier : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, bits => bits % 2 + earlier d (bits / 2)

def extra (j : Nat) : Nat :=
  if j == 2 || j == 4 || j == 6 || j == 8 then 1 else 0

-- First component sums A4+A8 with A_k=(-1)^(k-1) H_k.
-- Second sums E2+E4+E6+E8. Only the branch containing vertex 1 has hook weight.
def walk : List Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | [], _, j, a, h => (if j == 4 || j == 8 then a else 0, h * extra (j-1))
  | d :: ds, bits, j, a, h =>
    let ignore := walk ds (2*bits) j a (if d == 0 then 0 else h)
    let factor := if j == 0 then R^d else R^d - R^(d-earlier d bits)
    let take := walk ds (2*bits+1) (j+1) (a*factor) (h*R^d)
    (ignore.1+take.1,ignore.2+take.2)

def guardSum : Nat → Nat
  | 0 => 0
  | n+1 => R/2 + R * guardSum n

def deficitDigit : Nat :=
  let v := walk degrees 0 0 1 1
  ((guardSum 15 + v.2 - (v.1 + 2)) / R^6) % R

theorem obstruction : deficitDigit + 2 = R/2 := by decide

def short (d k : Nat) : Nat := if d < k then 1 else 0
def endpoint (j u v : Nat) : Bool :=
  if j == 0 then true else
  let span := short (v-u) 4 + short (v-u) 8
  let both := short v 4 + short (11-u) 4 + short v 8 + short (11-u) 8
  if j % 2 == 0 then decide (span ≤ both+extra j) else decide (both ≤ span+extra j)

-- Exactly the 2^10 descent sets. u is first, v is last, j is the number of cuts.
def allCuts : Nat → Nat → Nat → Nat → Bool
  | 0, j, u, v => endpoint j u v
  | i+1, j, u, v =>
    allCuts i j u v && allCuts i (j+1) (if j == 0 then 10-i else u) (10-i)

theorem nonnegative : allCuts 10 0 0 0 = true := by decide

#print axioms obstruction
#print axioms nonnegative
end RibbonSchur.MixedChainWitness
