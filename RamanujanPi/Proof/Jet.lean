import RamanujanPi.Proof.Lambert

noncomputable section
namespace RamanujanPi.Weber29
open Filter Set Topology Real

def lterm (n : ℕ) (x : ℝ) := ((n:ℝ)+1)*x^(n+1)/(1+x^(n+1))
def jet (n : ℕ) (x : ℝ) := ((n:ℝ)+1)^2*x^n/(1+x^(n+1))^2

theorem lambert_sum (x : ℝ) : lambert x = 1 + 24 * ∑' n, lterm n x := by
  rw [lambert, mul_assoc, ← tsum_mul_left]
  congr 2
  apply tsum_congr
  intro n
  unfold lterm termL
  rw [pow_succ]
  ring

theorem lambert_pos {x : ℝ} (hx : 0 < x) : 0 < lambert x := by
  rw [lambert_sum]
  have : 0 ≤ ∑' n, lterm n x := tsum_nonneg fun n => by unfold lterm; positivity
  positivity

theorem jet_bound {x r : ℝ} (hx : |x| < r) (hr : r < 1) (n : ℕ) :
    1-r ≤ 1+x^(n+1) := by
  have h : |x|^(n+1) ≤ |x| :=
    pow_le_of_le_one (abs_nonneg _) (hx.trans hr).le (Nat.succ_ne_zero _)
  rw [← abs_pow] at h
  linarith [neg_le_abs (x^(n+1))]

def major (r : ℝ) (n : ℕ) := ((n:ℝ)+1)^2*r^n/(1-r)^2

theorem major_sum {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : Summable (major r) := by
  have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one 2
    (r := r) (by rw [Real.norm_eq_abs, abs_of_pos hr]; exact hr1))
  refine ((h.div_const r).div_const ((1-r)^2)).congr ?_
  intro n
  simp only [major, Nat.cast_add, Nat.cast_one, pow_succ r]
  field_simp

theorem jet_norm {x r : ℝ} (hx : |x| < r) (hr : r < 1) (n : ℕ) :
    ‖jet n x‖ ≤ major r n := by
  have hr0 := (abs_nonneg x).trans_lt hx
  have hb := jet_bound hx hr n
  have h0 : 0 < 1-r := sub_pos.mpr hr
  have hp := h0.trans_le hb
  rw [jet, major, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_pow,
    abs_of_pos hp, abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  gcongr

theorem lambert_deriv {x : ℝ} (hx : |x| < 1) :
    HasDerivAt lambert (24 * ∑' n, jet n x) x := by
  obtain ⟨r,hxr,hr⟩ := exists_between hx
  have hr0 := (abs_nonneg x).trans_lt hxr
  have h : HasDerivAt (fun y => ∑' n, lterm n y) (∑' n, jet n x) x := by
    refine hasDerivAt_tsum_of_isPreconnected (g := lterm) (g' := jet)
      (major_sum hr0 hr) (isOpen_Ioo (a := -r) (b := r)) isPreconnected_Ioo ?_
      (fun n y hy => jet_norm (abs_lt.mpr hy) hr n)
      (show (0:ℝ) ∈ Ioo (-r) r by exact ⟨neg_neg_of_pos hr0,hr0⟩)
      (by simp [lterm]) (abs_lt.mp hxr)
    intro n y hy
    have hp := (sub_pos.mpr hr).trans_le (jet_bound (abs_lt.mpr hy) hr n)
    have hi := hasDerivAt_pow (n+1) y
    convert! (hi.const_mul ((n:ℝ)+1)).div (hi.const_add 1) hp.ne' using 1
    simp only [jet, Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
    ring
  rw [show lambert = fun y => 1 + 24 * ∑' n, lterm n y from funext lambert_sum]
  exact (h.const_mul 24).const_add 1


theorem lambert_zero : lambert 0 = 1 := by simp [lambert]

theorem deriv_cont : ContinuousAt (deriv lambert) 0 := by
  have hr : (0:ℝ)<1/2 := by norm_num
  have hu : (1:ℝ)/2 < 1 := by norm_num
  have hc : ContinuousOn (fun x : ℝ => ∑' n, jet n x) (Ioo (-(1/2)) (1/2)) := by
    refine continuousOn_tsum ?_ (major_sum hr hu) (fun n x hx => jet_norm (abs_lt.mpr hx) hu n)
    intro n x hx
    have hp := (sub_pos.mpr hu).trans_le (jet_bound (abs_lt.mpr hx) hu n)
    exact (show ContinuousAt (jet n) x by unfold jet; fun_prop (disch := positivity)).continuousWithinAt
  have h := hc.continuousAt (Ioo_mem_nhds (neg_neg_of_pos hr) hr)
  apply (continuousAt_const (y := (24:ℝ)) |>.mul h).congr
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hr) hr] with x hx
  exact (lambert_deriv ((abs_lt.mpr hx).trans hu)).deriv.symm

def xq (q : ℝ) := odds (Uq q)
def dl (q : ℝ) := q * deriv lambert q

theorem dl_zero : Tendsto dl (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt dl 0 := continuousAt_id.mul deriv_cont
  simpa [dl] using h.continuousWithinAt (s := Ioi 0) |>.tendsto

theorem xq_zero : Tendsto xq (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (hi.const_mul 64).mul
    (((hi.div (hi.const_sub 1) (by norm_num)).rexp).pow 24)
  simp only [mul_zero, zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun q => (odds_inside (Uq_pos q)).1.le
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (by norm_num : (0:ℝ)<1))] with q hp hq
  have h : q ∈ Ioo (0:ℝ) 1 := ⟨hp,hq⟩
  have hsum := (hasSum_geometric_of_lt_one h.1.le h.2).mul_left q
  have hle : (∑' n, logFactor q n) ≤ q/(1-q) := by
    rw [div_eq_mul_inv, ← hsum.tsum_eq]
    apply (logFactor_summable h).tsum_le_tsum _ hsum.summable
    intro n
    simpa [logFactor, pow_succ', mul_comm] using
      log_le_sub_one_of_pos (show 0 < 1+q^(n+1) by have := h.1; positivity)
  have := h.1
  have hpos := Uq_pos q
  refine (div_le_self (pow_nonneg hpos.le 12) (le_add_of_nonneg_right (by positivity : 0 ≤ Uq q^12))).trans ?_
  rw [Uq_power h]
  gcongr
  exact hle

theorem dxq {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt xq (xq q * (1-xq q)*lambert q/q) q := by
  have hp := Uq_pos q
  have h := hq.1
  convert! (dOdds hp).comp q (Uq_deriv hq) using 1
  unfold xq
  field_simp

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.xq_zero
#print axioms RamanujanPi.Weber29.dl_zero
