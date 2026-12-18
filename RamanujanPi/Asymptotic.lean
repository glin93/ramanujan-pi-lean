import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace RamanujanPi
open Real.Wallis Filter Topology

def a (n : ℕ) := ordinaryHypergeometricCoefficient (1/4 : ℝ) (3/4) 1 n

theorem a_step (n : ℕ) :
    a (n+1) = a n * ((4*n+1)*(4*n+3) / (16*(n+1:ℝ)^2)) := by
  simp only [a, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one,
    ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem a_pos (n : ℕ) : 0 < a n := by
  induction n with
  | zero => norm_num [a, ordinaryHypergeometricCoefficient]
  | succ n ih => rw [a_step]; positivity

theorem wallis_coeff (n : ℕ) :
    a n ^ 2 * (2*n+1) * (4*n+1) * Real.Wallis.W n * Real.Wallis.W (2*n) = 1 := by
  induction n with
  | zero => norm_num [a, ordinaryHypergeometricCoefficient, Real.Wallis.W]
  | succ n ih =>
    rw [a_step, show 2*(n+1) = 2*n+1+1 by omega, W_succ (2*n+1), W_succ (2*n), W_succ n]
    push_cast
    calc
      _ = a n ^ 2 * (2*n+1) * (4*n+1) * Real.Wallis.W n * Real.Wallis.W (2*n) := by
        field_simp
        ring
      _ = 1 := ih

theorem coeff_limit :
    Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 (1 / (Real.sqrt 2 * Real.pi))) := by
  have hpi := Real.pi_pos
  have hw := tendsto_W_nhds_pi_div_two
  have hw2 : Tendsto (fun n : ℕ => Real.Wallis.W (2*n)) atTop (𝓝 (Real.pi/2)) :=
    hw.comp (tendsto_atTop_mono (f := fun n : ℕ => n) (by intro n; omega) tendsto_id)
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (((((tendsto_const_nhds (x := (2:ℝ))).add hi).mul
    ((tendsto_const_nhds (x := (4:ℝ))).add hi)).mul hw).mul hw2)
  have ht := (h.inv₀ (by positivity)).sqrt
  have he : Real.sqrt (((2+0)*(4+0)*(Real.pi/2)*(Real.pi/2))⁻¹) =
      1 / (Real.sqrt 2 * Real.pi) := by
    rw [show (2+0)*(4+0)*(Real.pi/2)*(Real.pi/2) = 2*Real.pi^2 by ring,
      Real.sqrt_inv, Real.sqrt_mul (by norm_num), Real.sqrt_sq hpi.le, one_div]
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha := a_pos n
  change Real.sqrt (((2+(n:ℝ)⁻¹)*(4+(n:ℝ)⁻¹)*Real.Wallis.W n*Real.Wallis.W (2*n))⁻¹) = _
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2
  symm
  apply inv_eq_of_mul_eq_one_right
  convert wallis_coeff n using 1
  field_simp

end RamanujanPi
