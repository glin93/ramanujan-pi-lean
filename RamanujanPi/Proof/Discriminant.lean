import RamanujanPi.Proof.Nome
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.SpecialFunctions.Log.Summable

noncomputable section
namespace RamanujanPi.Weber29
open ModularForm UpperHalfPlane SlashInvariantForm MatrixGroups Set
open scoped Real

theorem Uq_pos (q : ℝ) : 0 < Uq q := by unfold Uq; positivity

theorem Uq_power {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    Uq q ^ 12 = 64 * q * Real.exp (∑' n, logFactor q n) ^ 24 := by
  rw [Uq, mul_pow, show Real.sqrt 2 ^ 12 = 64 by
    rw [show 12 = 2*6 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    show (12:ℕ) * (Real.log q / 12 + 2 * ∑' n, logFactor q n) =
      Real.log q + (24:ℕ) * ∑' n, logFactor q n by ring,
    Real.exp_add, Real.exp_log hq.1, mul_assoc]

theorem disc_product {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1)
    (z w : ℍ) (hz : Complex.exp (2 * π * Complex.I * z) = (q : ℂ))
    (hw : Complex.exp (2 * π * Complex.I * w) = (q : ℂ)^2) :
    (Uq q : ℂ)^12 * discriminant z = 64 * discriminant w := by
  have hp := hq.1
  have hplus := (Real.hasProd_of_hasSum_log
    (f := fun n : ℕ => 1 + q^(n+1)) (fun _ => by positivity)
    (logFactor_summable hq).hasSum).map Complex.ofRealHom Complex.continuous_ofReal
  have hm := (multipliable_one_sub_pow (q := (q : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]; exact hq.2)).hasProd
  have he := (hplus.mul hm).pow 24
  have hid : HasProd (fun n : ℕ => (1 - ((q:ℂ)^2)^(n+1))^24)
      (((Real.exp (∑' n, logFactor q n) : ℂ) * ∏' n : ℕ, (1 - (q:ℂ)^(n+1)))^24) := by
    apply he.congr
    intro s
    apply Finset.prod_congr rfl
    intro n _
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_pow]
    rw [← pow_mul, mul_comm 2, pow_mul]
    ring
  rw [discriminant_eq_q_prod, discriminant_eq_q_prod]
  simp only [eta_q_eq_pow, Function.Periodic.qParam, Complex.ofReal_one, div_one, hz, hw]
  rw [hid.tprod_eq, hm.multipliable.tprod_pow 24, ← Complex.ofReal_pow, Uq_power hq]
  push_cast
  ring

theorem disc_inverse (z : ℍ) :
    discriminant (ModularGroup.S • z) = (z:ℂ)^12 * discriminant z := by
  have h := congrFun discriminant_S_invariant z
  rw [SL_slash_apply] at h
  have he : discriminant (ModularGroup.S • z) * ((z:ℂ)^12)⁻¹ = discriminant z := by
    simpa [denom, ModularGroup.S] using! h
  have hz := z.ne_zero
  rw [← he]
  field_simp

def center : ℍ := ⟨(Real.sqrt 2 : ℂ) / 2 * Complex.I, by
  simp [Complex.mul_im]⟩

theorem center_sq : (center:ℂ)^2 = -1/2 := by
  change ((Real.sqrt 2 : ℂ) / 2 * Complex.I)^2 = _
  rw [mul_pow, Complex.I_sq, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem center_S : ((ModularGroup.S • center : ℍ) : ℂ) = 2 * (center:ℂ) := by
  rw [modular_S_smul]
  change (-(center:ℂ))⁻¹ = _
  rw [inv_neg]
  apply mul_right_cancel₀ center.ne_zero
  rw [neg_mul, inv_mul_cancel₀ center.ne_zero, mul_assoc, ← sq, center_sq]
  norm_num


def q0 := Real.exp (-Real.sqrt 2 * Real.pi)

theorem q0_inside : q0 ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by have := Real.pi_pos; rw [neg_mul]; exact neg_neg_of_pos (by positivity))⟩

theorem q0_center : Complex.exp (2 * π * Complex.I * center) = (q0 : ℂ) := by
  unfold q0
  rw [Complex.ofReal_exp]
  congr 1
  change 2 * (π:ℂ) * Complex.I * ((Real.sqrt 2:ℂ)/2 * Complex.I) = _
  push_cast
  linear_combination (π:ℂ) * (Real.sqrt 2:ℂ) * Complex.I_sq

theorem q0_double : Complex.exp (2 * π * Complex.I * (↑(ModularGroup.S • center : ℍ):ℂ)) =
    (q0 : ℂ)^2 := by
  rw [center_S, ← q0_center, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem Uq_q0 : Uq q0 = 1 := by
  have h := disc_product q0_inside center _ q0_center q0_double
  rw [disc_inverse, show (center:ℂ)^12 = 1/64 by
    rw [show 12 = 2*6 by rfl, pow_mul, center_sq]; norm_num, ← mul_assoc] at h
  have he := mul_right_cancel₀ (discriminant_ne_zero center) h
  norm_num at he
  have ha : Uq q0 ^ 12 = 1 := by exact_mod_cast he
  exact (pow_left_inj₀ (Uq_pos q0).le zero_le_one (by decide : (12:ℕ) ≠ 0)).mp
    (ha.trans (one_pow 12).symm)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.Uq_q0
