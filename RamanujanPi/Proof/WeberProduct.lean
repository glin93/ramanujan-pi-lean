import RamanujanPi.Proof.CurveXY

noncomputable section
namespace RamanujanPi.Weber29
open Set Real

def rootU (q : ℝ) := √(Uq q)

theorem rootU_pos (q : ℝ) : 0 < rootU q := sqrt_pos.mpr (Uq_pos q)

theorem rootU_sq (q : ℝ) : rootU q ^ 2 = Uq q := sq_sqrt (Uq_pos q).le

def WeberProduct : Prop := ∀ q ∈ Ioc (0:ℝ) cutoff,
  curveXY (rootU q) (rootU (q^29)) = 0

theorem curveXY_to_curve {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : curveXY x y = 0) :
    curve (sep (√(y^2 * (x^2)⁻¹))) (y^2/(x^2)⁻¹ + (x^2)⁻¹/y^2) = 0 := by
  have hr : √(y^2 * (x^2)⁻¹) = y/x := by
    rw [← div_eq_mul_inv, ← div_pow, sqrt_sq (by positivity)]
  have hd : sep (y/x) = (x^2-y^2)/(x*y) := by
    unfold sep
    field_simp
  have he : y^2/(x^2)⁻¹ + (x^2)⁻¹/y^2 = ((x*y)^4+1)/(x*y)^2 := by
    field_simp
  rw [hr,hd,he]
  rw [curveXY_eq hx hy] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem half_of_weber (hw : WeberProduct) : HalfProduct := by
  intro q hq
  have h := curveXY_to_curve (rootU_pos q) (rootU_pos (q^29)) (hw q hq)
  rwa [rootU_sq, rootU_sq] at h

theorem of_weber_product (hw : WeberProduct) : Formula :=
  of_half_product (half_of_weber hw)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_weber_product

namespace RamanujanPi.Weber29

theorem branchXY_center : branchXY 0 (1/128) = 0 := by
  rw [branchXY_zero]
  norm_num

theorem branchXY_regular (z : ℝ) : HasDerivAt (branchXY 0) (-128) z := by
  rw [show branchXY 0 = fun w => 1-128*w from funext branchXY_zero]
  simpa using (((hasDerivAt_id' z).const_mul 128).const_sub 1)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.branchXY_regular
