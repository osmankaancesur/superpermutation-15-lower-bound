# S(15) lower bound: 1,401,154,861,315

An unconditional Lean 4.35.0 proof using the published Almanac contiguous word-coverage predicate, with the two actual geometric collision exclusions and the greedy chain-packing ledger. The candidate was obtained in Osman Kaan Cesur’s coordinated multi-agent research (Ardıç and Kestrel’s collision/ledger work, Metal’s formal linking). The original geometric/packing transfer, earlier bounds and their formalizations are inherited from Bruno Bucciotti’s public repository `Whov/Haruhi_problem`, commit `d02b43bac4d60f4e546e176a00d728bef137ea7a`; see the retained original NOTICE, licenses and provenance inventory. No claim of authorship of inherited results. The seven new `Ardic*.lean` modules are the new development.

Build `lake build AlmanacSolution` with Lean 4.35.0 and the pinned Mathlib manifest. The entry is a custom statement (n=15 outside the fixed templates); eligibility and mathematical interpretation are subject to Almanac review. No paper is included. No native_decide is needed for the new result.

The local `AlmanacStatement.lean` and `AlmanacChallenge.lean` are trivial scaffold placeholders and are replaced by the judge. The actual bound is stated and proved in `AlmanacSolution.lean`.
