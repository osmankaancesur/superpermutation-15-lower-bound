import Mathlib.Tactic

/-!
A small chain pays for two separate endpoint allowances. The central
inequality can thus be proved with all chain lengths strictly above
any integral threshold at most t-p. The argument applies to hereditary
properties of intervals of a list.
-/

namespace Ardic

def Fits (p t : ℚ) (xs : List ℕ) : Prop :=
  2 * (xs.sum : ℚ) ≤ 2 * p + t * ((xs.length : ℚ) - 1)

theorem splice {p t : ℚ} {l r : List ℕ} {x : ℕ} (hx : p + x ≤ t)
    (hl : Fits p t l) (hr : Fits p t r) : Fits p t (l ++ x :: r) := by
  unfold Fits at *
  rw [List.sum_append, List.length_append, List.sum_cons, List.length_cons]
  simp only [Nat.cast_add, Nat.cast_one]
  linarith

theorem split_small {p t : ℚ} (hpt : t ≤ 2*p) {h : ℕ} (hs : p + h ≤ t)
    {L : List ℕ → Prop} (factor : ∀ u a v, L (u ++ a ++ v) → a ≠ [] → L a)
    (large : ∀ a : List ℕ, L a → a ≠ [] → (∀ x ∈ a, h < x) → Fits p t a)
    (xs : List ℕ) (prop : L xs) : Fits p t xs := by
  have empty : Fits p t [] := by simp only [Fits, List.sum_nil, List.length_nil, Nat.cast_zero]; linarith
  suffices step : ∀ n : ℕ, ∀ l : List ℕ, l.length ≤ n → L l → Fits p t l from
    step _ xs le_rfl prop
  intro n
  induction n with
  | zero =>
    intro l hl _
    have le : l = [] := List.length_eq_zero_iff.mp (by omega)
    rwa [le]
  | succ n ih =>
    intro a hn ha
    by_cases he : a = []
    · rwa [he]
    by_cases hill : ∀ x ∈ a, h < x
    · exact large _ ha he hill
    push Not at hill
    obtain ⟨x,hx,hsmall⟩ := hill
    obtain ⟨u,v,rfl⟩ := List.append_of_mem hx
    rw [List.length_append, List.length_cons] at hn
    have c : (x : ℚ) ≤ h := by exact_mod_cast hsmall
    apply splice (by linarith : p + x ≤ t)
    · by_cases hu : u = []
      · rwa [hu]
      exact ih _ (by omega) (factor [] u (x :: v) ha hu)
    · by_cases hv : v = []
      · rwa [hv]
      exact ih _ (by omega) (factor (u ++ [x]) v [] (by simpa [List.append_assoc]) hv)

end Ardic
#print axioms Ardic.split_small
