/-
  Erdős Problem 270 — Challenge (Palomar-style package).
  Definition/statements copied from formal-conjectures
  `FormalConjectures/ErdosProblems/270.lean` (main 9c07ad10, fetched
  2026-12-11), where they are still `sorry`. `erdos_270` and
  `variants.every_value` carry formal_proof links there;
  `variants.linear` has no link. Full Palomar scan 2026-12-11
  (2,580 entries): no entry for problem 270.
  Classical formalization/port plus corollary — not new mathematics.
  The open monotone variant is NOT claimed.
-/
import Mathlib

open Filter

namespace Erdos270

/-- The series $∑_{n≥ 1} \frac{1}{(n+1)⋯ (n+f(n))}$, indexed from $0$. -/
noncomputable def series (f : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹

theorem erdos_270 :
    ¬ ∀ f : ℕ → ℕ, Tendsto f atTop atTop → Irrational (series f) := by
  sorry

theorem erdos_270.variants.every_value (α : ℝ) (hα : 0 < α) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      HasSum (fun n : ℕ => (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹) α := by
  sorry

theorem erdos_270.variants.linear : Irrational (series id) := by
  sorry

end Erdos270
