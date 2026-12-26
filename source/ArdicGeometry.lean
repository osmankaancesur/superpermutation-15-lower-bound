import ArdicTraceTwo
import SlotGeometry
import pairs.CompletedFactors
import SuperpermutationLowerBound.Refinement.ReturnLocalCollisions
import SuperpermutationLowerBound.Refinement.ChainTrapEncoding

/-! Connect Ardıç's two finite coordinate certificates to the actual-run
geometry in the pinned Bucciotti library. No word theorem is claimed here. -/
namespace Ardic.Trace
open SuperpermutationLowerBound
open SuperpermutationLowerBound.Refinement
open PermutationVertex

set_option maxRecDepth 180000
set_option maxHeartbeats 12000000

abbrev normal (w : List Bool) := cellNormalization 14 (by decide) w

/-- The certificate's explicit finite action really is the inverse chart. -/
theorem action_eq (w : List Bool) (i : Fin 15) :
    ((normal w).symm i).val = action 14 w i.val := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · change cellGInverseValue 14 ((normal bs).symm i).val =
        cellGInverseValue 14 (action 14 bs i.val)
      rw [ih]
    · change cellGInverseValue 14 (cellRhoInverseValue 14 ((normal bs).symm i).val) =
        cellGInverseValue 14 (cellRhoInverseValue 14 (action 14 bs i.val))
      rw [ih]

theorem short_return (e : Fin 15 ≃ Alphabet 15) :
    shortEntry 14 (by decide) ((normal through).symm.trans e) =
      runMapPower (by decide) 4 (shortEntry 14 (by decide) e) := by
  apply vertex_eq_of_coordinates_eq
  intro i
  rw [runMapPower_coordinates (by decide)]
  simp only [shortEntry, vertexCoordinates_coordinateVertex, Equiv.trans_apply]
  apply congrArg e
  apply Fin.ext
  rw [action_eq]
  by_cases hi : i.val < 14
  · simpa [cellY_apply_val, prefixRotateIndex, hi] using slot i
  · have heq : i.val = 14 := by omega
    simpa [cellY_apply_val, prefixRotateIndex, hi, heq] using slot i

theorem actual_short_avoidance {hk : 7 ≤ 15} {p : OverlapPath 15}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor 12 through seg.deficitString := by
  intro hf
  obtain ⟨start, h⟩ := hf.exists_patternAt (n := 14)
  obtain ⟨e, he⟩ := h.cellWord_initial_coordinates (n := 14) (by decide)
  exact h.cellWord_short_collision (n := 14) (by decide) (by decide) (by decide)
    e he 4 (by decide) (short_return e)

theorem actual_full_avoidance {hk : 7 ≤ 15} {p : OverlapPath 15}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor 12 fragment seg.deficitString := by
  apply SlotDetector.exclusion (v := 7) seg fragment [] fullSlice false false
    (fragment.drop 1) [] (by decide +kernel) (by rfl) 4 6 2 0
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  intro i
  apply Fin.ext
  change cellUValue 14 (ix 3 2 i.val) =
    ((normal fullSlice).symm (SlotDetector.index (v := 7) 6 0 i)).val
  rw [action_eq]
  exact (full_shift i).symm

/-- The first collision forbids a chain window even with a terminal final chain. -/
theorem actual_short_chains {hk : 7 ≤ 15} {p : OverlapPath 15}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp)
    {ls pre post : List ℕ} {x y : ℕ}
    (H : RealizesChains 12 ls seg.deficitString)
    (hx : 32 ≤ x) (hy : 32 ≤ y)
    (hls : ls = pre ++ (x :: ([38,43,38,43,38,43,38,43,38] ++ [y])) ++ post) : False := by
  apply actual_short_avoidance seg
  apply H
  rw [show through = chainWindow 31 31 [38,43,38,43,38,43,38,43,38] by decide +kernel]
  exact chainWindow_factor_of_list hls hx hy

/-- The secondary full-row collision forbids eight completed K groups. -/
theorem actual_eight_K {hk : 7 ≤ 15} {p : OverlapPath 15}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp)
    {ls pre post : List ℕ} (H : RealizesChains 12 ls seg.deficitString)
    (hpost : post ≠ [])
    (hls : ls = pre ++ (List.replicate 8 [43,37,43,38,43,38,43,38,43,38]).flatten ++ post) : False := by
  apply actual_full_avoidance seg
  apply H
  have hf : MarkFactor fragment (repeats group 8) := ⟨leftPart, rightRest, eight⟩
  have hg : completedChains (List.replicate 8 [43,37,43,38,43,38,43,38,43,38]).flatten =
      repeats group 8 := by decide +kernel
  rw [hls]
  apply hf.trans
  rw [← hg]
  exact completedChains_factor pre _ post (by decide) hpost

#print axioms actual_full_avoidance
#print axioms action_eq
#print axioms short_return
#print axioms actual_short_chains
#print axioms actual_eight_K
end Ardic.Trace
