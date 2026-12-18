import RamanujanPi.Curve
import Mathlib.Tactic.Linarith

namespace RamanujanPi.Weber29

theorem fiber (d : ℝ) :
    curve d 2 = (d-5)*(d+2)^2*(d^2-2*d+7)^2*(d^2+5*d+28)*(d^3+3*d-2)^2 := by
  unfold curve
  ring

theorem root_ge_one {d : ℝ} (hd : 1 ≤ d) (h : curve d 2 = 0) : d = 5 := by
  have hp : 0 < d := by linarith
  have hq : 0 < d^2-2*d+7 := by nlinarith [sq_nonneg (d-1)]
  have hc : 0 < d^3+3*d-2 := by linarith [show 0 < d^3 by positivity]
  rw [fiber] at h
  repeat rw [mul_eq_zero] at h
  rcases h with (((h|h)|h)|h)|h
  · exact sub_eq_zero.mp h
  all_goals exact absurd h (by positivity)

end RamanujanPi.Weber29
