import RamanujanPi.Proof.Inversion

noncomputable section
namespace RamanujanPi.Weber29
open Set Real

def curveXY (x y : ℝ) :=
    (1)*x^30*y^0 +
    (-128)*x^29*y^29 +
    (-58)*x^29*y^5 +
    (1044)*x^28*y^10 +
    (-6264)*x^27*y^15 +
    (10672)*x^26*y^20 +
    (-6496)*x^25*y^25 +
    (-58)*x^25*y^1 +
    (-5365)*x^24*y^6 +
    (22852)*x^22*y^16 +
    (-10672)*x^21*y^21 +
    (-10672)*x^20*y^26 +
    (1044)*x^20*y^2 +
    (37642)*x^18*y^12 +
    (-24940)*x^17*y^17 +
    (-22852)*x^16*y^22 +
    (-6264)*x^15*y^27 +
    (-6264)*x^15*y^3 +
    (22852)*x^14*y^8 +
    (-24940)*x^13*y^13 +
    (-37642)*x^12*y^18 +
    (-1044)*x^10*y^28 +
    (10672)*x^10*y^4 +
    (-10672)*x^9*y^9 +
    (-22852)*x^8*y^14 +
    (5365)*x^6*y^24 +
    (-58)*x^5*y^29 +
    (-6496)*x^5*y^5 +
    (-10672)*x^4*y^10 +
    (-6264)*x^3*y^15 +
    (-1044)*x^2*y^20 +
    (-58)*x^1*y^25 +
    (-128)*x^1*y^1 +
    (-1)*x^0*y^30

def branchXY (t z : ℝ) :=
    (1)*t^0*z^0 +
    (-128)*t^35*z^29 +
    (-58)*t^6*z^5 +
    (1044)*t^12*z^10 +
    (-6264)*t^18*z^15 +
    (10672)*t^24*z^20 +
    (-6496)*t^30*z^25 +
    (-58)*t^1*z^1 +
    (-5365)*t^7*z^6 +
    (22852)*t^19*z^16 +
    (-10672)*t^25*z^21 +
    (-10672)*t^31*z^26 +
    (1044)*t^2*z^2 +
    (37642)*t^14*z^12 +
    (-24940)*t^20*z^17 +
    (-22852)*t^26*z^22 +
    (-6264)*t^32*z^27 +
    (-6264)*t^3*z^3 +
    (22852)*t^9*z^8 +
    (-24940)*t^15*z^13 +
    (-37642)*t^21*z^18 +
    (-1044)*t^33*z^28 +
    (10672)*t^4*z^4 +
    (-10672)*t^10*z^9 +
    (-22852)*t^16*z^14 +
    (5365)*t^28*z^24 +
    (-58)*t^34*z^29 +
    (-6496)*t^5*z^5 +
    (-10672)*t^11*z^10 +
    (-6264)*t^17*z^15 +
    (-1044)*t^23*z^20 +
    (-58)*t^29*z^25 +
    (-128)*t^0*z^1 +
    (-1)*t^35*z^30

set_option maxHeartbeats 4000000 in
theorem branchXY_eq (x z : ℝ) : curveXY x (x^29*z) = x^30*branchXY (x^24) z := by
  unfold curveXY branchXY
  ring

theorem branchXY_zero (z : ℝ) : branchXY 0 z = 1-128*z := by
  norm_num [branchXY]
  ring

set_option maxHeartbeats 8000000 in
theorem curveXY_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    curveXY x y = (x*y)^15 * curve ((x^2-y^2)/(x*y)) (((x*y)^4+1)/(x*y)^2) := by
  unfold curveXY curve
  field_simp
  ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.branchXY_eq
#print axioms RamanujanPi.Weber29.curveXY_eq
