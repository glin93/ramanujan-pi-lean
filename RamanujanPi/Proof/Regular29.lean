import RamanujanPi.Proof.Continuation29

noncomputable section
namespace RamanujanPi.Weber29
open ModularForm Set Real Filter Topology

theorem minus_zero : minusProd 0 = 1 := by simp [minusProd]
theorem plus_zero : plusProd 0 = 1 := by simp [plusProd,minus_zero]

theorem plus_zero_analytic : AnalyticAt ℝ plusProd 0 := by
  have ha : AnalyticAt ℂ minusProd 0 :=
    differentiableOn_tprod_one_sub_pow.analyticOnNhd Metric.isOpen_ball _ (by simp)
  have hb : AnalyticAt ℂ minusProd ((0:ℂ)^2) := by simpa using ha
  have hc : AnalyticAt ℂ (fun z => minusProd (z^2)/minusProd z) 0 :=
    (hb.comp (f := fun z : ℂ => z^2) (analyticAt_id.pow 2)).div ha (by rw [minus_zero]; simp)
  have hd : AnalyticAt ℂ (fun z => minusProd (z^2)/minusProd z) ((0:ℝ):ℂ) := by simpa using hc
  exact (Complex.reCLM.analyticAt _).comp (hd.restrictScalars.comp (Complex.ofRealCLM.analyticAt _))

def t29 (q : ℝ) := 64*q*plusProd q^24
def z29 (q : ℝ) := plusProd (q^29)/(128*plusProd q^29)
def regular29 (q : ℝ) := branchXY (t29 q) (z29 q)

theorem regular_zero : regular29 0 = 0 := by
  simpa [regular29,t29,z29,plus_zero] using branchXY_center

set_option maxHeartbeats 2000000 in
theorem regular_analytic : AnalyticAt ℝ regular29 0 := by
  have ha := plus_zero_analytic
  have hb : AnalyticAt ℝ (fun q => plusProd (q^29)) 0 :=
    (show AnalyticAt ℝ plusProd ((0:ℝ)^29) by simpa using ha).comp
      (f := fun q : ℝ => q^29) (analyticAt_id.pow 29)
  have ht : AnalyticAt ℝ t29 0 := by unfold t29; fun_prop
  have hz : AnalyticAt ℝ z29 0 := by
    unfold z29
    apply hb.div
    · fun_prop
    · simp [plus_zero]
  unfold regular29 branchXY
  fun_prop

theorem regular_eq {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    curveXY (rootU q) (rootU (q^29)) = rootU q^30*regular29 q := by
  have ht : rootU q^24 = t29 q := by
    rw [show 24=2*12 by rfl, pow_mul, rootU_sq,Uq_power hq,t29,plus_eq hq]
  have hz : rootU (q^29) = rootU q^29*z29 q := by
    have hh : q^29 ∈ Ioo (0:ℝ) 1 := ⟨pow_pos hq.1 _,pow_lt_one₀ hq.1.le hq.2 (by decide)⟩
    have hp := rootU_pos q
    have he : rootU (q^29) / rootU q^29 = z29 q := by
      rw [root_ratio,z29,plus_eq hh,plus_eq hq,exp_sub,← exp_nat_mul]
      push_cast
      ring
    exact (div_eq_iff (by positivity)).mp he |>.trans (mul_comm _ _)
  rw [hz,branchXY_eq,ht,regular29]

theorem of_regular29 (h : ∀ᶠ q in 𝓝[>] (0:ℝ), regular29 q = 0) : Formula := by
  apply of_local_weber
  filter_upwards [h,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with q he hp ht
  rw [regular_eq (show q ∈ Ioo (0:ℝ) 1 from ⟨hp,ht⟩),he,mul_zero]

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.regular_analytic
#print axioms RamanujanPi.Weber29.of_regular29
