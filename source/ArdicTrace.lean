import SuperpermutationLowerBound.Refinement.ReturnEntries

/-!
A kernel-computable collision certificate. The prefix and suffix are
written out so the inclusion test does not rely on any search program.
The interface to the library normalization is in ArdicFifteen.
-/

namespace Ardic.Trace
open SuperpermutationLowerBound.Refinement

def chain (x : ℕ) : List Bool := List.replicate (x-1) false ++ [true]
def pair (x y : ℕ) : List Bool := chain x ++ chain y
def repeats (c : List Bool) : ℕ → List Bool
 | 0 => []
 | r+1 => c ++ repeats c r

def through : List Bool :=
  pair 32 38 ++ repeats (pair 43 38) 4 ++ List.replicate 31 false

def action (n : ℕ) : List Bool → ℕ → ℕ
 | [], i => i
 | b :: bs, i =>
   let j := action n bs i
   cellGInverseValue n (if b then cellRhoInverseValue n j else j)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem include_six :
    repeats (pair 43 38) 6 = List.replicate 11 false ++ through ++ pair 12 38 := by
  decide +kernel

theorem slot :
    ∀ i : Fin 15, action 14 through (cellYValue 14 i.val) =
      cellYValue 14 (if i.val < 14 then (4+i.val) % 14 else 14) := by
  decide +kernel

end Ardic.Trace
#print axioms Ardic.Trace.slot
