import RamanujanPi.Proof.Polynomial29

noncomputable section
namespace RamanujanPi.Weber29
open Set EisensteinSeries Complex
open UpperHalfPlane hiding I
open scoped Real

theorem eis2_eq {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    E2 (axis q hq) = (eis2 q : ℂ) := by
  rw [E2_eq_tsum_cexp, ← tsum_pow_div_one_sub_eq_tsum_sigma
    (norm_exp_two_pi_I_lt_one (axis q hq)), axis_exp hq]
  simp only [pow_one, eis2, ofReal_sub, ofReal_one, ofReal_mul, ofReal_ofNat,
    ofReal_tsum, tsum_pnat_eq_tsum_succ (f := fun n : ℕ =>
      (n:ℂ) * (q:ℂ)^n / (1-(q:ℂ)^n))]
  simp [eterm]

theorem lambert_eq_E2 {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    (lambert q : ℂ) = 2 * E2 (axis (q^2) (sq_mem hq)) - E2 (axis q hq) := by
  rw [eis2_eq, eis2_eq, doubling hq]
  push_cast
  rfl

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.lambert_eq_E2
