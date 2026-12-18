import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace RamanujanPi.Weber29

-- Coefficients independently checked by Checks/weber29.py.
def curve (d e : ℝ) : ℝ :=
    1 * d^15
    + 15 * d^13
    - 58 * d^12 * e
    + 90 * d^11
    - 696 * d^10 * e
    + 1044 * d^9 * e^2
    - 7178 * d^9
    - 3132 * d^8 * e
    + 9396 * d^7 * e^2
    - 66627 * d^7
    - 6264 * d^6 * e^3
    + 12296 * d^6 * e
    + 28188 * d^5 * e^2
    - 200853 * d^5
    - 37584 * d^4 * e^3
    + 106662 * d^4 * e
    + 10672 * d^3 * e^4
    + 11484 * d^3 * e^2
    - 210168 * d^3
    - 56376 * d^2 * e^3
    + 167040 * d^2 * e
    + 32016 * d * e^4
    - 50112 * d * e^2
    - 27216 * d
    - 128 * e^7
    - 5600 * e^5
    + 7488 * e^3
    + 12960 * e

def leftFactor (d e : ℝ) : ℝ :=
    1 * d^14
    + 5 * d^13
    + 40 * d^12
    - 58 * d^11 * e
    + 200 * d^11
    - 290 * d^10 * e
    + 1090 * d^10
    - 2146 * d^9 * e
    + 5450 * d^9
    + 1044 * d^8 * e^2
    - 10730 * d^8 * e
    + 20072 * d^8
    + 5220 * d^7 * e^2
    - 56782 * d^7 * e
    + 100360 * d^7
    + 35496 * d^6 * e^2
    - 283910 * d^6 * e
    + 435173 * d^6
    - 6264 * d^5 * e^3
    + 177480 * d^5 * e^2
    - 1407254 * d^5 * e
    + 2175865 * d^5
    - 31320 * d^4 * e^3
    + 915588 * d^4 * e^2
    - 7036270 * d^4 * e
    + 10678472 * d^4
    - 194184 * d^3 * e^3
    + 4577940 * d^3 * e^2
    - 35074688 * d^3 * e
    + 53392360 * d^3
    + 10672 * d^2 * e^4
    - 970920 * d^2 * e^3
    + 22901184 * d^2 * e^2
    - 175373440 * d^2 * e
    + 266751632 * d^2
    + 53360 * d * e^4
    - 4910976 * d * e^3
    + 114505920 * d * e^2
    - 876700160 * d * e
    + 1333758160 * d
    + 298816 * e^4
    - 24554880 * e^3
    + 572479488 * e^2
    - 4383500800 * e
    + 6668763584

def rightFactor (e : ℝ) : ℝ :=
    - 128 * e^6
    - 256 * e^5
    - 6112 * e^4
    + 1481856 * e^3
    - 119803200 * e^2
    + 2622791040 * e
    - 16671908960

set_option maxHeartbeats 1200000 in
theorem factor (d e : ℝ) :
    curve d e = (d-5)*leftFactor d e + (e-2)*rightFactor e := by
  unfold curve leftFactor rightFactor
  ring

theorem root : curve 5 2 = 0 := by rw [factor]; norm_num

theorem left_value : leftFactor 5 2 = 35228505312 := by norm_num [leftFactor]
theorem right_value : rightFactor 2 = -11893799008 := by norm_num [rightFactor]

theorem tangent {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 2) (h0 : f 2 = 5)
    (h : ∀ᶠ t in nhds (2 : ℝ), curve (f t) t = 0) : deriv f 2 = 1103 / 3267 := by
  have ha : DifferentiableAt ℝ (fun t => leftFactor (f t) t) 2 := by
    unfold leftFactor
    fun_prop
  have hb : DifferentiableAt ℝ rightFactor 2 := by
    unfold rightFactor
    fun_prop
  have hd := ((hf.hasDerivAt.sub_const 5).mul ha.hasDerivAt).add
    (((hasDerivAt_id' (2:ℝ)).sub_const 2).mul hb.hasDerivAt)
  have he := hd.congr_of_eventuallyEq (f₁ := fun _ => (0:ℝ)) (by
    filter_upwards [h] with t ht
    exact ht.symm.trans (factor _ _))
  have hu := he.unique (hasDerivAt_const (2:ℝ) (0:ℝ))
  simp only [h0, sub_self, zero_mul, add_zero, one_mul,
    left_value, right_value] at hu
  linear_combination hu / 35228505312

theorem scaled_tangent {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 2) (h0 : f 2 = 5)
    (h : ∀ᶠ t in nhds (2 : ℝ), curve (f t) t = 0) :
    8 * deriv f 2 / 12 = 2206 / 9801 := by
  rw [tangent hf h0 h]
  norm_num

end RamanujanPi.Weber29
