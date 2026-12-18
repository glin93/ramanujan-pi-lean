import RamanujanPi.Parameters
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace RamanujanPi

/-- Statement of Ramanujan's 1103 formula, with convergence included. -/
def Formula : Prop :=
  HasSum term (9801 / (2 * Real.sqrt 2) * Real.pi⁻¹)

/-- The remaining special-value problem in hypergeometric coefficients. -/
def SpecialValue : Prop :=
  (∑' n : ℕ, (1103 + 26390 * (n : ℝ)) * coeff n * z^n) =
    9801 / (2 * Real.sqrt 2) * Real.pi⁻¹

theorem reduction : Formula ↔ SpecialValue := by
  unfold Formula SpecialValue
  simp_rw [← term_eq]
  exact ⟨fun h => h.tsum_eq, fun h => h ▸ summable_term.hasSum⟩

theorem textbook_form : Formula ↔
    Real.pi⁻¹ = (2 * Real.sqrt 2 / 9801) * ∑' n, term n := by
  have hs : 0 < Real.sqrt 2 := by positivity
  constructor
  · intro h
    rw [HasSum.tsum_eq (show HasSum term _ from h)]
    field_simp
  · intro h
    unfold Formula
    rw [h, ← mul_assoc, show 9801 / (2 * Real.sqrt 2) *
      (2 * Real.sqrt 2 / 9801) = 1 by field_simp, one_mul]
    exact summable_term.hasSum

end RamanujanPi

namespace RamanujanPi

def base (n : ℕ) : ℝ := coeff n * z^n

theorem base_nonneg (n : ℕ) : 0 ≤ base n := by
  exact mul_nonneg (coeff_pos n).le (by unfold z; positivity)

theorem split_term (n : ℕ) :
    term n = 1103 * base n + 26390 * (n * base n) := by
  rw [term_eq]
  unfold base
  ring

theorem summable_base : Summable base := by
  refine Summable.of_nonneg_of_le base_nonneg (fun n => ?_) summable_term
  rw [split_term]
  have h := base_nonneg n
  linarith [show 0 ≤ (n : ℝ) * base n by positivity]

theorem summable_moment : Summable (fun n : ℕ => (n : ℝ) * base n) := by
  have hp (n : ℕ) : 0 ≤ (n : ℝ) * base n :=
    mul_nonneg (Nat.cast_nonneg n) (base_nonneg n)
  refine Summable.of_nonneg_of_le hp (fun n => ?_) summable_term
  rw [split_term]
  linarith [hp n, base_nonneg n]

/-- Separate the value and its first Euler moment without assuming differentiability. -/
theorem moments : Formula ↔ Real.pi⁻¹ = 2 * Real.sqrt 2 / 9801 *
    (1103 * (∑' n, base n) + 26390 * (∑' n : ℕ, (n : ℝ) * base n)) := by
  rw [textbook_form, tsum_congr split_term,
    (summable_base.mul_left 1103).tsum_add (summable_moment.mul_left 26390),
    tsum_mul_left, tsum_mul_left]

end RamanujanPi
