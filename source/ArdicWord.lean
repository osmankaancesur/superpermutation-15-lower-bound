import ArdicGeometry
import ArdicRotor
import SuperpermutationLowerBound.Refinement.GeometryPacking
import bridge.GenericTransfer
import AlmanacDefs
import pairs.TwoLocal

/-! Actual-list packing for fifteen symbols. -/
namespace Ardic.Word
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open _root_.ChainReturns
open Ardic Ardic.Trace

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev flat (cs : List Chunk) : List ℕ := (cs.map Chunk.chains).flatten

@[simp] theorem flat_append (u v : List Chunk) : flat (u ++ v) = flat u ++ flat v := by
  simp [flat]

@[simp] theorem flat_cons (c : Chunk) (cs : List Chunk) : flat (c::cs) = c.chains ++ flat cs := by
  simp [flat]

@[simp] theorem flat_nil : flat [] = [] := rfl

@[simp] theorem flat_nonempty {cs : List Chunk} (h : cs ≠ []) : flat cs ≠ [] := by
  cases cs with
  | nil => contradiction
  | cons c rest => cases c <;> simp [flat_cons, Chunk.chains]

/-- The remaining tail contains at least one chain (the reserved last tile). -/
theorem short_prefix_impossible {hk : 7 ≤ 15} {p : OverlapPath 15}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp)
    {ls pre post : List ℕ} {x : ℕ}
    (H : RealizesChains 12 ls seg.deficitString)
    (large : ∀ a ∈ ls, 31 < a) (hpost : post ≠ [])
    (eq : ls = pre ++ x :: [38,43,38,43,38,43,38,43,38] ++ post) : False := by
  cases post with
  | nil => contradiction
  | cons y ys =>
    have hx : 32 ≤ x := large x (by simp [eq])
    have hy : 32 ≤ y := large y (by simp [eq])
    exact actual_short_chains seg H hx hy (pre := pre) (post := ys)
      (by simpa [List.append_assoc] using eq)

/-- A suffix with ≥ five consecutive A chunks supplies the first collision. -/
theorem runA_le {hk : 7 ≤ 15} {p : OverlapPath 15} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains 12 ls seg.deficitString) (large : ∀ a ∈ ls, 31 < a)
    (u v : List Chunk) (last : Chunk) (eq : ls = flat (u ++ v ++ [last])) : countA 4 v ≤ 4 := by
  by_contra! bad
  obtain ⟨w, hw⟩ := countA_split 4 v
  have hn : countA 4 v = 5 + (countA 4 v - 5) := by omega
  have hv : v = List.replicate 5 (A 4) ++ (List.replicate (countA 4 v - 5) (A 4) ++ w) := by
    calc
      v = List.replicate (countA 4 v) (A 4) ++ w := hw
      _ = List.replicate 5 (A 4) ++ (List.replicate (countA 4 v - 5) (A 4) ++ w) := by
        rw [← List.append_assoc, ← List.replicate_add]
        congr 2
  let rest := List.replicate (countA 4 v - 5) (A 4) ++ w ++ [last]
  apply short_prefix_impossible seg H large (x := 43) (pre := flat u) (post := flat rest)
  · exact flat_nonempty (by simp [rest])
  · rw [eq, hv]
    simp [rest, flat_append, List.append_assoc, A, twoMax, twoThreshold, Chunk.chains, flat]

/-- A pair ending in 38 cannot immediately precede four A chunks. -/
theorem after38_le {hk : 7 ≤ 15} {p : OverlapPath 15} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains 12 ls seg.deficitString) (large : ∀ a ∈ ls, 31 < a)
    (u v : List Chunk) (last : Chunk) (x : ℕ)
    (eq : ls = flat (u ++ .pair x 38 :: v ++ [last])) : countA 4 v ≤ 3 := by
  by_contra! bad
  obtain ⟨w, hw⟩ := countA_split 4 v
  have hv : v = List.replicate 4 (A 4) ++ (List.replicate (countA 4 v - 4) (A 4) ++ w) := by
    calc
      v = List.replicate (countA 4 v) (A 4) ++ w := hw
      _ = List.replicate 4 (A 4) ++ (List.replicate (countA 4 v - 4) (A 4) ++ w) := by
        rw [← List.append_assoc, ← List.replicate_add]
        congr 2
        omega
  let rest := List.replicate (countA 4 v - 4) (A 4) ++ w ++ [last]
  apply short_prefix_impossible seg H large (x := x) (pre := flat u) (post := flat rest)
  · exact flat_nonempty (by simp [rest])
  · rw [eq, hv]
    simp [rest, flat_append, List.append_assoc, A, twoMax, twoThreshold, Chunk.chains, flat]

/-- Eight consecutive K groups contradict the second actual collision. -/
theorem runK_le {hk : 7 ≤ 15} {p : OverlapPath 15} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains 12 ls seg.deficitString)
    (u v : List Chunk) (last : Chunk) (eq : ls = flat (u ++ v ++ [last])) : Ardic.Rotor.countK v ≤ 7 := by
  by_contra! bad
  obtain ⟨w, hw⟩ := Ardic.Rotor.shape v
  let pre := List.replicate (countA 4 v) (A 4)
  let rest := (List.replicate (Ardic.Rotor.countK v - 8) Ardic.Rotor.motif).flatten ++ w
  have hv : v = pre ++ (List.replicate 8 Ardic.Rotor.motif).flatten ++ rest := by
    calc
      v = pre ++ (List.replicate (Ardic.Rotor.countK v) Ardic.Rotor.motif).flatten ++ w := by
        simpa [pre, List.append_assoc] using hw
      _ = pre ++ (List.replicate 8 Ardic.Rotor.motif).flatten ++ rest := by
        have hn : Ardic.Rotor.countK v = 8 + (Ardic.Rotor.countK v - 8) := by omega
        have hr : (List.replicate (Ardic.Rotor.countK v) Ardic.Rotor.motif).flatten =
            (List.replicate 8 Ardic.Rotor.motif).flatten ++ (List.replicate (Ardic.Rotor.countK v - 8) Ardic.Rotor.motif).flatten := by
          rw [← List.flatten_append, ← List.replicate_add, ← hn]
        rw [hr]
        simp [rest, List.append_assoc]
  apply actual_eight_K seg H (pre := flat (u ++ pre)) (post := flat (rest ++ [last]))
  · exact flat_nonempty (by simp)
  · rw [eq, hv]
    have hmotif : flat (List.replicate 8 Ardic.Rotor.motif).flatten =
      (List.replicate 8 [43,37,43,38,43,38,43,38,43,38]).flatten := by decide +kernel
    simp only [flat_append, hmotif, List.append_assoc]

theorem positive_countA {v : List Chunk} (h : 0 < countA 4 v) : ∃ w, v = A 4 :: w := by
  cases v with
  | nil => simp [countA] at h
  | cons x xs =>
    by_cases hx : x = A 4
    · exact ⟨xs, by simp [hx]⟩
    · simp [countA, hx] at h

theorem reflected_pair {hk : 7 ≤ 15} {p : OverlapPath 15} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) : ¬ CellFactor 12 (chainWindow 39 40 []) seg.deficitString := by
  have r := actual_cellFactor_reverse_avoidance (k := 15) hk 12 (chainWindow 40 39 [])
    (fun p hp s => ((actual_segment_returnAvoidance (n := 14) (by decide) s).residueTwo (by decide)).pair) p hp seg
  simpa only [chainWindow_reverse_empty] using r

theorem reflected_triple {hk : 7 ≤ 15} {p : OverlapPath 15} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) : ¬ CellFactor 12 (chainWindow 0 41 [39]) seg.deficitString := by
  have r := actual_cellFactor_reverse_avoidance (k := 15) hk 12 (chainWindow 41 0 [39])
    (fun p hp s => ((actual_segment_returnAvoidance (n := 14) (by decide) s).residueTwo (by decide)).triple) p hp seg
  rw [show (chainWindow 41 0 [39]).reverse = chainWindow 0 41 [39] by decide +kernel] at r
  exact r

theorem after40_zero {hk : 7 ≤ 15} {p : OverlapPath 15} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains 12 ls seg.deficitString)
    (u v : List Chunk) (last : Chunk)
    (eq : ls = flat (u ++ .single 40 :: v ++ [last])) : countA 4 v = 0 := by
  by_contra! bad
  obtain ⟨w, rfl⟩ := positive_countA (by omega : 0 < countA 4 v)
  apply reflected_pair seg
  apply H
  apply chainWindow_factor_of_list (x := 40) (y := 43) (middle := []) (before := flat u)
    (after := 38 :: flat (w ++ [last])) _ (by decide) (by decide)
  simp [eq, A, twoMax, twoThreshold, Chunk.chains, List.append_assoc]

theorem after4139_zero {hk : 7 ≤ 15} {p : OverlapPath 15} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains 12 ls seg.deficitString)
    (u v : List Chunk) (last : Chunk)
    (eq : ls = flat (u ++ .pair 41 39 :: v ++ [last])) : countA 4 v = 0 := by
  by_contra! bad
  obtain ⟨w, rfl⟩ := positive_countA (by omega : 0 < countA 4 v)
  apply reflected_triple seg
  apply H
  apply chainWindow_factor_of_list (x := 41) (y := 43) (middle := [39]) (before := flat u)
    (after := 38 :: flat (w ++ [last])) _ (by decide) (by decide)
  simp [eq, A, twoMax, twoThreshold, Chunk.chains, List.append_assoc]

/-- Specialized finite check of the maximal interior chain trap. -/
def topPrefix : List Bool := List.replicate 5 false ++ [true] ++ completedChain 44 ++ List.replicate 4 false

def topCells : List Bool := topPrefix ++ [false]

theorem top_avoidance {hk : 7 ≤ 15} {p : OverlapPath 15} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) : ¬ CellFactor 12 (chainWindow 5 5 [44]) seg.deficitString := by
  rw [show chainWindow 5 5 [44] = topCells by decide +kernel]
  exact SlotDetector.exclusion (v := 7) seg topCells [] topPrefix false false
    (topCells.drop 1) [] (by decide +kernel) (by rfl) 11 1 0 12
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem top_ne {hk : 7 ≤ 15} {p : OverlapPath 15} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains 12 ls seg.deficitString) (large : ∀ a ∈ ls, 31 < a)
    (u v : List Chunk) (z last : Chunk) (y : ℕ)
    (eq : ls = flat (u ++ z :: .pair 44 y :: v ++ [last])) : False := by
  apply top_avoidance seg
  apply H
  cases z with
  | single x =>
    have hx : 6 ≤ x := by have := large x (by simp [eq, Chunk.chains]); omega
    have hy : 6 ≤ y := by have := large y (by simp [eq, Chunk.chains]); omega
    exact chainWindow_factor_of_list (middle := [44]) (before := flat u) (after := flat (v ++ [last]))
      (by simp [eq, Chunk.chains, List.append_assoc]) hx hy
  | pair x a =>
    have ha : 6 ≤ a := by have := large a (by simp [eq, Chunk.chains]); omega
    have hy : 6 ≤ y := by have := large y (by simp [eq, Chunk.chains]); omega
    exact chainWindow_factor_of_list (middle := [44]) (before := flat u ++ [x]) (after := flat (v ++ [last]))
      (by simp [eq, Chunk.chains, List.append_assoc]) ha hy

theorem rules_actual {hk : 7 ≤ 15} {p : OverlapPath 15} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains 12 ls seg.deficitString) (large : ∀ a ∈ ls, 31 < a)
    {cs : List Chunk} {last : Chunk}
    (valid : ∀ c ∈ cs, TwoInterior 4 c) (eq : ls = flat (cs ++ [last])) : Ardic.Rotor.Rules cs := by
  refine ⟨valid, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v he
    have heq : ls = flat (u ++ v ++ [last]) := by simpa only [he] using eq
    exact ⟨runA_le seg H large u v last heq, runK_le seg H u v last heq⟩
  · intro u v he
    exact after40_zero seg H u v last (by simpa only [he,List.append_assoc] using eq)
  · intro u v he
    exact after4139_zero seg H u v last (by simpa only [he,List.append_assoc] using eq)
  · intro u v x he
    exact after38_le seg H large u v last x (by simpa only [he,List.append_assoc] using eq)
  · intro u z v y he
    exact top_ne seg H large u v z last y (by simpa only [he,List.append_assoc] using eq)

theorem large_fit {hk : 7 ≤ 15} {p : OverlapPath 15} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) (ls : List ℕ)
    (H : RealizesChains 12 ls seg.deficitString) (hne : ls ≠ [])
    (large : ∀ a ∈ ls, 31 < a) : Fits 46 (3151/39) ls := by
  have hold := actual_segment_returnAvoidance (n := 14) (by decide) seg
  have hbasic : BasicCellAvoidance 12 45 seg.deficitString := by simpa [period] using hold.basic
  have hlocal : ResidueTwoAvoidance 12 40 seg.deficitString := hold.residueTwo (by decide)
  have hpos : ∀ x ∈ ls, 1 ≤ x := fun a ha => by have := large a ha; omega
  by_cases hl : 2 ≤ ls.length
  · have hb : ∀ x ∈ ls, x ≤ 44 := chain_bound_of_basic (p := 45) (by decide) H hpos hbasic hl
    let cs := greedyChunks 40 ls
    have hcs : cs ≠ [] := greedyChunks_ne_nil _ hne
    let fin := cs.getLast hcs
    have hsplit : cs = cs.dropLast ++ [fin] := (List.dropLast_concat_getLast hcs).symm
    have hvalid : ValidChunks (TwoInterior 4) (TwoFinal 4) cs :=
      greedy_two_valid 4 ls hb (twoSuccessors_of_avoidance (m := 4) (by decide) H hpos hlocal)
    have hflatten : flat cs = ls := greedyChunks_flatten _ _
    have heq : ls = flat (cs.dropLast ++ [fin]) := by rw [← hsplit]; exact hflatten.symm
    have hr := rules_actual seg H large hvalid.interior heq
    have fit := Ardic.Rotor.payment hr (hvalid.last hcs)
    rw [heq]
    exact fit
  · have hlen : ls.length = 1 := by have := List.length_pos_iff.mpr hne; omega
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen
    have hb := chain_bound_of_pure H hbasic.pure x (by simp [hx])
    have hbQ : (x : ℚ) ≤ 45 := by exact_mod_cast hb
    rw [hx]
    simp [Fits]
    linarith

theorem fit_all {hk : 7 ≤ 15} {p : OverlapPath 15} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) (ls : List ℕ)
    (H : RealizesChains 12 ls seg.deficitString) : Fits 46 (3151/39) ls := by
  apply split_small (h := 31) (L := fun l => RealizesChains 12 l seg.deficitString)
    (by norm_num) (by norm_num) _ (large_fit seg) ls H
  intro u a v H ha pat hpat
  exact H pat (hpat.trans (chainCells_factor u a v ha))

theorem actual_packing : SuperpermutationLowerBound.ChainReturns.ActualPacking 15 (by decide) 46 (3151/39) := by
  intro P hP seg
  change ChainPacking 12 46 (3151/39) seg.deficitString
  intro gaps hg before after hd
  have hreal : RealizesChains 12 (chainLengths 12 gaps) seg.deficitString :=
    realizes_chainLengths (by decide) hg hd
  have hs := fit_all seg (chainLengths 12 gaps) hreal
  unfold Fits at hs
  rw [chainLengths_sum, chainLengths_length] at hs
  push_cast at hs
  linarith

theorem exact_bound : SuperpermutationLowerBound.ChainReturns.bound 15 46 (3151/39) = 1401154861315 := by
  have hc : ⌈(1644792820025849/260987 : ℚ)⌉₊ = 6302202103 :=
    (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  norm_num [SuperpermutationLowerBound.ChainReturns.bound, SuperpermutationLowerBound.ChainReturns.lam,
    SuperpermutationLowerBound.ChainReturns.intercept, Nat.factorial, hc]

theorem lower_fifteen : ∀ w : Almanac.Word 15, Almanac.IsSuperpermutation 15 w → 1401154861315 ≤ w.length := by
  intro w hw
  rw [← exact_bound]
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by decide)
  · constructor <;> norm_num
  · exact actual_packing
  · intro p hl hp
    obtain ⟨u,v,he⟩ := hw p hp hl
    exact ⟨u,v,he.symm⟩

#print axioms actual_packing
#print axioms lower_fifteen
#print axioms top_ne
#print axioms after40_zero
#print axioms after4139_zero
#print axioms runK_le
#print axioms runA_le
#print axioms after38_le
end Ardic.Word
