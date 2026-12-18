import RamanujanPi.Proof.HalfRange
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

noncomputable section
namespace RamanujanPi.Weber29
open Set ModularForm EisensteinSeries Complex ArithmeticFunction
open scoped ArithmeticFunction.sigma

def eis4 (q : ℝ) : ℝ := 1 + 240 * ∑' n : ℕ+, (σ 3 n : ℝ) * q^(n:ℕ)

end RamanujanPi.Weber29
