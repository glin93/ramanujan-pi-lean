import RamanujanPi.Proof.ProductAnalytic

noncomputable section
namespace RamanujanPi.Weber29
open Set Real Filter Topology

def rExp (s : ℝ) := √(√2) * exp (s/24) * plusProd (exp s)

theorem rExp_eq {s : ℝ} (hs : s < 0) : rExp s = rootU (exp s) := by
  rw [rExp, plus_eq ⟨exp_pos _, exp_lt_one_iff.mpr hs⟩]
  apply (pow_left_inj₀ (by positivity) (rootU_pos _).le (by decide : (2:ℕ) ≠ 0)).mp
  rw [rootU_sq, Uq, log_exp, mul_pow,mul_pow, sq_sqrt (by positivity),
    ← exp_nat_mul, ← exp_nat_mul,mul_assoc,← exp_add]
  congr 2
  push_cast
  ring

theorem rExp_analytic {s : ℝ} (hs : s < 0) : AnalyticAt ℝ rExp s := by
  have hp := (plus_analytic (q := exp s) ⟨exp_pos _,exp_lt_one_iff.mpr hs⟩).comp
    (f := exp) (analyticAt_rexp)
  have ha : AnalyticAt ℝ (fun x : ℝ => √(√2) * exp (x/24)) s := by fun_prop
  exact ha.mul hp

def residual29 (s : ℝ) := curveXY (rExp s) (rExp (29*s))

set_option maxHeartbeats 2000000 in
theorem residual_analytic : AnalyticOnNhd ℝ residual29 (Iio 0) := by
  intro s hs
  have hs' : s < 0 := hs
  have hx := rExp_analytic hs'
  have hy : AnalyticAt ℝ (fun t => rExp (29*t)) s :=
    (rExp_analytic (s := 29*s) (by linarith)).comp (f := fun t => 29*t) (by fun_prop)
  unfold residual29 curveXY
  fun_prop

theorem residual_eq {s : ℝ} (hs : s < 0) :
    residual29 s = curveXY (rootU (exp s)) (rootU ((exp s)^29)) := by
  rw [residual29, rExp_eq hs, rExp_eq (by linarith : 29*s < 0), ← exp_nat_mul]
  norm_num

def LocalWeber : Prop :=
  ∀ᶠ q in 𝓝[>] (0:ℝ), curveXY (rootU q) (rootU (q^29)) = 0

theorem weber_of_local (hl : LocalWeber) : WeberProduct := by
  have he : ∀ᶠ s in atBot, residual29 s = 0 := by
    have ht : Tendsto exp atBot (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_atBot, Eventually.of_forall exp_pos⟩
    filter_upwards [ht.eventually hl, eventually_lt_atBot (0:ℝ)] with s h hs
    rwa [residual_eq hs]
  obtain ⟨s,hs⟩ := eventually_atBot.1 he
  obtain ⟨t,ht⟩ := exists_lt (min s 0)
  have hzero : residual29 =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds (lt_min_iff.mp ht).1] with r hr using hs r (le_of_lt hr)
  have hall := residual_analytic.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_Iio (show t ∈ Iio (0:ℝ) from (lt_min_iff.mp ht).2) hzero
  intro q hq
  have hc : cutoff < 1 := by
    rw [cutoff,exp_lt_one_iff,neg_mul,neg_div]
    exact neg_neg_of_pos (by positivity)
  have hlog := log_neg hq.1 (hq.2.trans_lt hc)
  have h := hall (show log q ∈ Iio (0:ℝ) from hlog)
  rwa [residual_eq hlog,exp_log hq.1] at h

theorem of_local_weber (hl : LocalWeber) : Formula :=
  of_weber_product (weber_of_local hl)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_local_weber
