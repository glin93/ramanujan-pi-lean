import RamanujanPi.Proof.Ratio
import RamanujanPi.Bounds
import RamanujanPi.Root

noncomputable section
namespace RamanujanPi.Weber29
open Real Set Filter Topology

def odds (s : ℝ) := s^12 / (1+s^12)
def T (s : ℝ) := R (odds s)
def matchValue (h s : ℝ) := T (exp h * s) * T (exp (-h) * s)

theorem odds_inside {s : ℝ} (hp : 0 < s) : odds s ∈ Ioo (0:ℝ) 1 := by
  unfold odds
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem T_pos {s : ℝ} (hp : 0 < s) : 0 < T s := by
  have hx := odds_inside hp
  exact div_pos (period_pos ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩) (period_pos hx)

theorem T_cont {s : ℝ} (hp : 0 < s) : ContinuousAt T s := by
  have hs : ContinuousAt odds s := by
    unfold odds
    fun_prop (disch := positivity)
  exact (dR (odds_inside hp)).continuousAt.comp hs

theorem match_cont (h : ℝ) {s : ℝ} (hp : 0 < s) : ContinuousAt (matchValue h) s := by
  exact ((T_cont (mul_pos (exp_pos h) hp)).comp (continuousAt_const.mul continuousAt_id)).mul
    ((T_cont (mul_pos (exp_pos (-h)) hp)).comp (continuousAt_const.mul continuousAt_id))

theorem match_cont_h {s : ℝ} (hp : 0 < s) :
    ContinuousAt (fun h => matchValue h s) 0 := by
  unfold matchValue
  apply ContinuousAt.mul
  · exact (T_cont (mul_pos (exp_pos 0) hp)).comp (f := fun h : ℝ => exp h * s)
      (show ContinuousAt (fun h : ℝ => exp h * s) 0 by fun_prop)
  · exact (T_cont (mul_pos (exp_pos (-0)) hp)).comp (f := fun h : ℝ => exp (-h) * s)
      (show ContinuousAt (fun h : ℝ => exp (-h) * s) 0 by fun_prop)

theorem T_half : T (1/2) < √29 := by
  have hi := odds_inside (by norm_num : (0:ℝ)<1/2)
  apply (div_lt_iff₀ (period_pos hi)).mpr
  exact Y_small hi (by norm_num [odds])

theorem exp_bound : exp (-4) < 1/2 := by
  rw [exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [add_one_le_exp (4:ℝ)])

theorem T_large : √29 < T (exp (-4)) := by
  let x := odds (exp (-4))
  have hx : x ∈ Ioo (0:ℝ) 1 := odds_inside (exp_pos _)
  have h1 : x ≤ exp (-48) := by
    have he : exp (-4) ^ 12 = exp (-48) := by rw [← exp_nat_mul]; norm_num
    unfold x odds
    rw [he]
    exact div_le_self (exp_pos _).le (by linarith [exp_pos (-48)])
  have hs : 1/2 ≤ 1-x := by
    linarith [exp_bound, exp_lt_exp.mpr (by norm_num : (-48:ℝ)< -4)]
  have hl := Y_lower (x := 1-x) ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
  rw [sub_sub_cancel] at hl
  have hu := (Y_bounds hx).2
  have hlog := log_le_log hx.1 h1
  rw [log_exp] at hlog
  have hlog' := log_le_log (by norm_num : (0:ℝ)<1/2) hs
  rw [one_div, log_inv] at hlog'
  have hq : √29 < 6 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤29), sqrt_nonneg 29]
  apply (lt_div_iff₀ (period_pos hx)).mpr
  have hm := mul_lt_mul_of_pos_right hq (period_pos hx)
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem matching : ∀ᶠ h in 𝓝 (0:ℝ), ∃ s ∈ Icc (exp (-4)) (1/2), matchValue h s = 29 := by
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 29)
  have ha : 29 < matchValue 0 (exp (-4)) := by
    simp only [matchValue, neg_zero, exp_zero, one_mul]
    nlinarith [T_large, sqrt_nonneg 29]
  have hb : matchValue 0 (1/2) < 29 := by
    simp only [matchValue, neg_zero, exp_zero, one_mul]
    nlinarith [T_half, T_pos (by norm_num : (0:ℝ)<1/2)]
  filter_upwards [(match_cont_h (exp_pos (-4))).eventually (lt_mem_nhds ha),
    (match_cont_h (by norm_num : (0:ℝ)<1/2)).eventually (gt_mem_nhds hb)] with h h1 h2
  exact intermediate_value_Icc' exp_bound.le (f := matchValue h)
    (fun s h => (match_cont _ ((exp_pos _).trans_le h.1)).continuousWithinAt)
    ⟨le_of_lt h2, le_of_lt h1⟩

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.matching
