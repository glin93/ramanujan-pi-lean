import RamanujanPi.Proof.Matching
import RamanujanPi.Selection

noncomputable section
namespace RamanujanPi.Weber29
open Filter Set Real Topology

/-- Degree 29 in symmetric positive-real coordinates. This is an open obligation. -/
def ModularEquation : Prop :=
  ∀ u v : ℝ, 0 < u → 0 < v → T u * T v = 29 →
    curve (sep (√(u*v))) (u/v + v/u) = 0

theorem curve_of_match (hm : ModularEquation) {h s : ℝ} (hp : 0 < s)
    (ht : matchValue h s = 29) : curve (sep s) (E h) = 0 := by
  have he := hm (exp h * s) (exp (-h) * s) (by positivity) (by positivity) ht
  have ha : √(exp h*s*(exp (-h)*s)) = s := by
    rw [exp_neg]
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos hp).2
    field_simp
  have hb : exp h*s/(exp (-h)*s) + exp (-h)*s/(exp h*s) = E h := by
    unfold E
    rw [show (2:ℝ)*h = h+h by ring, show (-2:ℝ)*h = -h + -h by ring,
      exp_add, exp_add, exp_neg]
    field_simp
  rwa [ha,hb] at he

theorem ratio_of_modular (hm : ModularEquation) : RatioTransform := by
  filter_upwards [matching, branch_uniform] with h hh hu
  obtain ⟨s,hs,he⟩ := hh
  have hp := (exp_pos _).trans_le hs.1
  have hd := hu s hs (curve_of_match hm hp he)
  have hy := select_scale hp hd
  have hx : X h = odds (exp h*s) := by unfold X S odds; rw [hy]
  have hb : B h = 1-odds (exp (-h)*s) := by unfold B X S odds; rw [D_even,C_even,hy]
  rw [hx, hb]
  change R (odds (exp h*s)) * R (odds (exp (-h)*s)) = 29 at he
  rw [← he, mul_assoc]
  have hy' := odds_inside (mul_pos (exp_pos (-h)) hp)
  have hp1 := period_pos hy'
  have hp2 := period_pos (x := 1-odds (exp (-h)*s))
    ⟨sub_pos.mpr hy'.2, sub_lt_self _ hy'.1⟩
  have hinv : R (odds (exp (-h)*s)) * R (1-odds (exp (-h)*s)) = 1 := by
    unfold R
    rw [sub_sub_cancel]
    field_simp
  rw [hinv, mul_one]

theorem of_modular_equation (hm : ModularEquation) : Formula :=
  of_ratio (ratio_of_modular hm)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_modular_equation
