import RamanujanPi.Proof.BranchLimit

noncomputable section
namespace RamanujanPi.Weber29
open ModularForm Set Filter Topology

def minusProd (z : ℂ) := ∏' n : ℕ, (1-z^(n+1))
def plusProd (q : ℝ) := (minusProd ((q:ℂ)^2) / minusProd q).re

theorem minus_ne {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : minusProd q ≠ 0 := by
  have h := eta_tprod_ne_zero (axis q hq).2
  simpa only [eta_q_eq_pow, Function.Periodic.qParam, Complex.ofReal_one, div_one,
    axis_exp hq, minusProd] using h

theorem plus_eq {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    plusProd q = Real.exp (∑' n, logFactor q n) := by
  have hp := hq.1
  have hplus := (Real.hasProd_of_hasSum_log
    (f := fun n : ℕ => 1 + q^(n+1)) (fun _ => by positivity)
    (logFactor_summable hq).hasSum).map Complex.ofRealHom Complex.continuous_ofReal
  have hm := (multipliable_one_sub_pow (q := (q : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]; exact hq.2)).hasProd
  have he : minusProd ((q:ℂ)^2) =
      (Real.exp (∑' n, logFactor q n) : ℂ) * minusProd q := by
    apply HasProd.tprod_eq
    apply (hplus.mul hm).congr
    intro s
    apply Finset.prod_congr rfl
    intro n _
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_pow]
    rw [← pow_mul, mul_comm 2, pow_mul]
    ring
  rw [plusProd,he,mul_div_cancel_right₀ _ (minus_ne hq),Complex.ofReal_re]

theorem plus_analytic {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : AnalyticAt ℝ plusProd q := by
  have ha (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : AnalyticAt ℂ minusProd (x:ℂ) :=
    differentiableOn_tprod_one_sub_pow.analyticOnNhd Metric.isOpen_ball _
      (by simpa [Complex.norm_real,abs_of_pos hx.1] using hx.2)
  have hb := ha _ (sq_mem hq)
  rw [Complex.ofReal_pow] at hb
  have hc : AnalyticAt ℂ (fun z => minusProd (z^2)/minusProd z) (q:ℂ) :=
    (hb.comp (f := fun z : ℂ => z^2) (analyticAt_id.pow 2)).div (ha q hq) (minus_ne hq)
  exact (Complex.reCLM.analyticAt _).comp (hc.restrictScalars.comp (Complex.ofRealCLM.analyticAt _))

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.plus_analytic
