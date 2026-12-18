import RamanujanPi.Proof.Regular29
import Mathlib.Analysis.Analytic.Order

noncomputable section
namespace RamanujanPi.Weber29
open Filter Set Topology

theorem regular_order (h : ∀ n : ℕ, 0 < n → iteratedDeriv n regular29 0 = 0) :
    analyticOrderAt regular29 0 = ⊤ := by
  by_contra hn
  let k := analyticOrderNatAt regular29 0
  have he : (k : ℕ∞) = analyticOrderAt regular29 0 := Nat.cast_analyticOrderNatAt hn
  have hl : ((k+1 : ℕ) : ℕ∞) ≤ analyticOrderAt regular29 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero regular_analytic]
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · simpa using regular_zero
    · exact h i hi
  rw [← he] at hl
  have : k+1 ≤ k := by exact_mod_cast hl
  omega

theorem of_positive_derivatives (h : ∀ n : ℕ, 0 < n → iteratedDeriv n regular29 0 = 0) :
    Formula :=
  of_regular29 ((analyticOrderAt_eq_top.mp (regular_order h)).filter_mono nhdsWithin_le_nhds)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_positive_derivatives
