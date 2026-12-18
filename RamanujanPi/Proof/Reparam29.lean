import RamanujanPi.Proof.Scale29
import QSeries.FirstIntegral

noncomputable section
namespace RamanujanPi.Weber29
open Real Set

def param (y : ℝ → ℝ) (q : ℝ) := nome (y q^2)
def relative (y k : ℝ → ℝ) (q : ℝ) := k q / speed (param y q)
def deviation (y k m : ℝ → ℝ) (q : ℝ) := m q - relative y k q * accel (param y q)

variable {y k m : ℝ → ℝ} {q : ℝ}

theorem param_mem (hy : 0 < y q) : param y q ∈ Ioo (0:ℝ) 1 :=
  nome_inside (pow_pos hy 2)

theorem param_root (hy : 0 < y q) : rootU (param y q) = y q := by
  rw [rootU,param,inversion _ (by positivity),sqrt_sq hy.le]

theorem param_deriv (hq : 0 < q) (hy : 0 < y q) (hs : systemAt y k m q) :
    HasDerivAt (param y) (param y q * relative y k q / q) q := by
  have hh := (lambert_of_flux (flux_of_euler euler_identity)) _ (param_mem hy)
  rw [param,inversion _ (by positivity)] at hh
  have hd := dLogNome (show 0 < y q ^ 2 by positivity)
  rw [hh] at hd
  have hl := lambert_pos (param_mem hy).1
  convert! (hd.comp (h := fun t => y t^2) q (hs.1.pow 2)).exp using 1
  simp only [relative,speed,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub]
  change param y q * (k q / (lambert (param y q) / 24)) / q =
    param y q * (12/(y q^2 * lambert (param y q)) * (2*y q^1*(y q*k q/q)))
  field_simp
  ring

theorem relative_deriv (hq : 0 < q) (hy : 0 < y q) (hs : systemAt y k m q) :
    HasDerivAt (relative y k) (relative y k q * deviation y k m q / q) q := by
  have hp := param_mem hy
  have h0 := hp.1
  have hl : 0 < speed (param y q) := div_pos (lambert_pos h0) (by norm_num)
  have hd := (speed_deriv hp).comp (h := param y) q (param_deriv hq hy hs)
  convert! hs.2.1.div hd hl.ne' using 1
  simp only [deviation,relative,Function.comp_apply]
  field_simp

theorem deviation_deriv (hq : 0 < q) (hy : 0 < y q) (hs : systemAt y k m q) :
    HasDerivAt (deviation y k m) (deviation y k m q ^ 2/(2*q)) q := by
  have hp := param_mem hy
  have h0 := hp.1
  have hl : 0 < speed (param y q) := div_pos (lambert_pos h0) (by norm_num)
  have hd := (accel_deriv hp).comp (h := param y) q (param_deriv hq hy hs)
  convert! hs.2.2.sub ((relative_deriv hq hy hs).mul hd) using 1
  simp only [deviation,relative,Function.comp_apply,param_root hy]
  field_simp
  ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.param_deriv
#print axioms RamanujanPi.Weber29.relative_deriv
#print axioms RamanujanPi.Weber29.deviation_deriv
