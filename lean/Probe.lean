import RibbonSharp.Value
open RibbonSharp RibbonSchur
-- the abstract words are the words of the example table (cut i is bit i-1), with the same two coefficients
def cutsOf (n : Nat) (X : Cut) : List Nat := (List.range n).filter (fun x => decide (0<x) && X x)
def maskOf (n : Nat) (X : Cut) : Nat := (cutsOf n X).foldl (fun s x => s+2^(x-1)) 0
theorem p12 : maskOf 12 (word (seq 3 4 []) 0 4)=795 ∧ maskOf 12 (word (seq 3 4 []) 0 8)=915 ∧
    low (seq 3 4 []) 6 1=[4,1,1,6] ∧ count (word (seq 3 4 []) 0 4) [4,1,1,6]=0 ∧ count (word (seq 3 4 []) 0 8) [4,1,1,6]=1 := by decide +kernel
theorem p15 : maskOf 15 (word (seq 3 5 []) 0 5)=5171 ∧ maskOf 15 (word (seq 3 5 []) 0 10)=5667 ∧
    count (word (seq 3 5 []) 0 5) [5,1,1,8]=0 ∧ count (word (seq 3 5 []) 0 10) [5,1,1,8]=1 := by decide +kernel
theorem p30 : maskOf 30 (word (seq 3 5 [2]) 1 10)=187862707 ∧ maskOf 30 (word (seq 3 5 [2]) 1 20)=188386483 ∧
    count (word (seq 3 5 [2]) 1 10) [10,5,1,1,13]=3 ∧ count (word (seq 3 5 [2]) 1 20) [10,5,1,1,13]=2 := by decide +kernel
theorem p36 : maskOf 36 (word (seq 3 4 [3]) 1 12)=15354379035 ∧ maskOf 36 (word (seq 3 4 [3]) 1 24)=15362765595 ∧
    count (word (seq 3 4 [3]) 1 12) [12,4,1,1,18]=3 ∧ count (word (seq 3 4 [3]) 1 24) [12,4,1,1,18]=2 := by decide +kernel
theorem p72 : maskOf 72 (word (seq 3 4 [3,2]) 2 24)=1055723472965724617499 ∧
    maskOf 72 (word (seq 3 4 [3,2]) 2 48)=1055723613703204584219 := by decide +kernel
theorem a72 : Adm 72 2 := ⟨4,3,[3,2],by decide,by decide,rfl,⟨by decide,by decide,by decide,by decide,True.intro⟩,rfl⟩
#print axioms p36
