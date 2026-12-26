import ArdicCredit
import ArdicSplit

/-!
Integer ledger for the two returns at fifteen symbols. The three geometric
gates have deliberately short statements. Only the first one uses both
the preceding pair and the upper bound on the string of A's.
-/

namespace Ardic.Rotor

open _root_.ChainReturns
noncomputable section
open Classical

abbrev B : Chunk := .pair 43 37
def motif : List Chunk := B :: List.replicate 4 (A 4)

def countK : List Chunk → ℕ
  | [] => 0
  | z :: zs =>
    if z = A 4 then countK zs
    else if z = B ∧ countA 4 zs = 4 then countK zs + 1 else 0

theorem shape (xs : List Chunk) :
    ∃ ys, xs = List.replicate (countA 4 xs) (A 4) ++
      (List.replicate (countK xs) motif).flatten ++ ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons z zs ih =>
    by_cases ha : z = A 4
    · obtain ⟨ys,e⟩ := ih
      refine ⟨ys, ?_⟩
      rw [countA, countK, ite_eq_left ha, ite_eq_left ha, List.replicate_succ, ha]
      simpa only [List.cons_append] using congrArg (List.cons (A 4)) e
    by_cases hb : z = B ∧ countA 4 zs = 4
    · obtain ⟨ys,e⟩ := ih
      refine ⟨ys, ?_⟩
      rw [countA, countK, ite_eq_right ha, ite_eq_right ha, ite_eq_left hb,
        List.replicate_succ, hb.1]
      rw [hb.2] at e
      simpa only [List.replicate_zero, List.nil_append, List.flatten_cons,
        motif, List.cons_append, List.append_assoc] using congrArg (List.cons B) e
    · exact ⟨z :: zs, by simp [countA, countK, ha, hb]⟩

structure Rules (xs : List Chunk) : Prop where
  valid : ∀ z ∈ xs, TwoInterior 4 z
  runs : ∀ u v, xs = u ++ v → countA 4 v ≤ 4 ∧ countK v ≤ 7
  small : ∀ u v, xs = u ++ .single 40 :: v → countA 4 v = 0
  high : ∀ u v, xs = u ++ .pair 41 39 :: v → countA 4 v = 0
  last38 : ∀ u v x, xs = u ++ .pair x 38 :: v → countA 4 v ≤ 3
  top : ∀ u z v y, xs = u ++ z :: .pair 44 y :: v → False

theorem Rules.tail {z zs} (h : Rules (z :: zs)) : Rules zs := by
  refine ⟨fun a ha => h.valid a (List.mem_cons_of_mem _ ha), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun u v e => h.runs (z::u) v (by simp [e])
  · exact fun u v e => h.small (z::u) v (by simp [e])
  · exact fun u v e => h.high (z::u) v (by simp [e])
  · exact fun u v x e => h.last38 (z::u) v x (by simp [e])
  · exact fun u c v y e => h.top (z::u) c v y (by simp [e])

def top44 : List Chunk → Prop
  | .pair x _ :: _ => x = 44
  | _ => False

def price (xs : List Chunk) : ℕ :=
  if top44 xs then 156 else 16 * countA 4 xs + 2 * countK xs

theorem cap {xs} (h : Rules xs) : price xs ≤ 156 := by
  obtain ⟨ha,hk⟩ := h.runs [] xs rfl
  unfold price
  split <;> omega

theorem step {z zs} (h : Rules (z::zs)) :
    78 * z.chains.sum + price zs ≤ 3151 * z.chains.length + price (z::zs) := by
  have hn : ¬ top44 zs := by
    cases zs with
    | nil => exact id
    | cons d ds =>
      cases d with
      | single => exact id
      | pair x y =>
        intro he
        change x = 44 at he
        subst x
        exact h.top [] z ds y rfl
  obtain ⟨a,k⟩ := h.runs [z] zs rfl
  have valid := h.valid z (by simp)
  have pc : price zs = 16 * countA 4 zs + 2 * countK zs := by
    exact ite_eq_right hn
  rw [pc]
  cases z with
  | single x =>
    change x ≤ 40 at valid
    have hx : x = 40 → countA 4 zs = 0 := by
      intro e
      subst x
      exact h.small [] zs rfl
    simp only [Chunk.chains, List.sum_singleton, List.length_singleton]
    omega
  | pair x y =>
    change x ≤ 44 ∧ 40 < x ∧ y ≤ 39 ∧ (42 ≤ x → y ≤ 38) at valid
    have h39 : x = 41 → y = 39 → countA 4 zs = 0 := by
      rintro rfl rfl
      exact h.high [] zs rfl
    have h38 : y = 38 → countA 4 zs ≤ 3 := by
      rintro rfl
      exact h.last38 [] zs x rfl
    simp only [Chunk.chains, List.sum_cons, List.sum_nil, Nat.add_zero, List.length_cons,
      List.length_nil]
    by_cases ht : x = 44
    · have hp : price (.pair x y :: zs) = 156 := ite_eq_left ht
      rw [hp]
      omega
    by_cases ha : Chunk.pair x y = A 4
    · have eq : x = 43 ∧ y = 38 := by
        change Chunk.pair x y = Chunk.pair 43 38 at ha
        simpa using ha
      simp only [price, top44, ite_eq_right ht, countA, countK, ite_eq_left ha]
      omega
    by_cases hb : Chunk.pair x y = B ∧ countA 4 zs = 4
    · have eq : x = 43 ∧ y = 37 := by simpa [B] using hb.1
      simp only [price, top44, ite_eq_right ht, countA, countK, ite_eq_right ha, ite_eq_left hb]
      omega
    have badA : x = 43 → y ≠ 38 := by rintro rfl rfl; exact ha rfl
    have badB : x = 43 → y = 37 → countA 4 zs ≠ 4 := by
      rintro rfl rfl he
      exact hb ⟨rfl,he⟩
    omega

theorem sum_bound {xs} (h : Rules xs) :
    78 * (xs.map Chunk.chains).flatten.sum ≤
      3151 * (xs.map Chunk.chains).flatten.length + price xs := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    have a := ih h.tail
    have b := step h
    rw [List.map_cons, List.flatten_cons, List.sum_append, List.length_append]
    omega

theorem payment {xs last} (h : Rules xs) (hf : TwoFinal 4 last) :
    Fits 46 (3151/39) ((xs ++ [last]).map Chunk.chains).flatten := by
  have a := sum_bound h
  have b := cap h
  have e : 78 * last.chains.sum + 156 ≤ 3151 * last.chains.length + 437 := by
    cases last with
    | single x =>
      change x ≤ 44 at hf
      simp [Chunk.chains]
      omega
    | pair x y =>
      change x ≤ 44 ∧ y ≤ 39 at hf
      simp [Chunk.chains]
      omega
  let seq := ((xs ++ [last]).map Chunk.chains).flatten
  have ineq : 78 * seq.sum ≤ 3151 * seq.length + 437 := by
    simp only [seq, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.sum_append, List.length_append]
    omega
  have q : 78 * (seq.sum : ℚ) ≤ 3151 * (seq.length : ℚ) + 437 := by exact_mod_cast ineq
  change 2 * (seq.sum : ℚ) ≤ 2 * 46 + 3151/39 * ((seq.length : ℚ) - 1)
  linarith

end
end Ardic.Rotor
#print axioms Ardic.Rotor.payment
