import ArdicTrace

/-! Forward time runs along the list. The inverse normalization applies
the rightmost cell to a label first. All cell and slot indices are zero based. -/

namespace Ardic.Trace
open SuperpermutationLowerBound.Refinement

def critical : List Bool := pair 43 38
def group : List Bool := pair 43 37 ++ repeats critical 4

def leftPart : List Bool := pair 43 37 ++ critical ++ List.replicate 20 false
def leftRest : List Bool := pair 23 38 ++ repeats critical 2
def rightPart : List Bool := pair 43 37 ++ critical ++ List.replicate 2 false
def rightRest : List Bool := pair 40 38 ++ repeats critical 2

def fullSlice : List Bool := leftRest ++ repeats group 6 ++ rightPart
def fragment : List Bool := fullSlice ++ [false]

set_option maxRecDepth 80000
set_option maxHeartbeats 5000000

theorem eight :
    repeats group 8 = leftPart ++ fragment ++ rightRest := by
  have h : repeats group 8 = group ++ repeats group 6 ++ group := by
    simp only [repeats, List.nil_append, List.append_nil, List.append_assoc]
  have l : group = leftPart ++ leftRest := by decide +kernel
  have r : group = rightPart ++ false :: rightRest := by decide +kernel
  rw [h]
  conv_lhs =>
    lhs
    lhs
    rw [l]
  conv_lhs =>
    rhs
    rw [r]
  simp only [fragment, fullSlice, List.append_assoc, List.singleton_append]

/-- Prefix rotation at the level of positions in the initial full entry.
The 15th position is fixed under both maps. -/
def ix (row slot i : ℕ) : ℕ :=
  let j := if i < 14 then (slot+i)%14 else i
  if j < 13 then (row+j)%13 else j

theorem full_shift :
    ∀ i : Fin 15, action 14 fullSlice (cellUValue 14 (ix 5 0 i.val)) =
      cellUValue 14 (ix 3 2 i.val) := by
  decide +kernel

end Ardic.Trace
#print axioms Ardic.Trace.eight
#print axioms Ardic.Trace.full_shift
