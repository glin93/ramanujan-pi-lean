import RamanujanPi.Proof.Implicit29

noncomputable section
namespace RamanujanPi.Weber29
open Filter Topology Set

def H29 (t : ℝ) := 29 + 24*t*deriv implicitZ t / implicitZ t
def J29 (t : ℝ) := 24*t*deriv H29 t / H29 t
def tau29 (q : ℝ) := rootU q^24
def candidateK (q : ℝ) := speed q * H29 (tau29 q)
def candidateM (q : ℝ) := accel q + speed q * J29 (tau29 q)

theorem H29_zero : H29 0 = 29 := by simp [H29]
theorem J29_zero : J29 0 = 0 := by simp [J29]

theorem H29_analytic : AnalyticAt ℝ H29 0 := by
  have hz := implicitZ_analytic
  have hd := hz.deriv
  unfold H29
  apply AnalyticAt.add analyticAt_const
  apply AnalyticAt.div _ hz (by rw [implicitZ_zero]; norm_num)
  fun_prop

theorem J29_analytic : AnalyticAt ℝ J29 0 := by
  have ha := H29_analytic
  have hd := ha.deriv
  unfold J29
  apply AnalyticAt.div _ ha (by rw [H29_zero]; norm_num)
  fun_prop

theorem tau_limit : Tendsto tau29 (𝓝[>] 0) (𝓝 0) := by
  simpa using! root_zero.pow 24

theorem speed_limit : Tendsto speed (𝓝[>] 0) (𝓝 (1/24)) := by
  have h := L_dzero.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [lambert_zero] at h
  exact h.div_const 24

theorem accel_limit : Tendsto accel (𝓝[>] 0) (𝓝 0) := by
  have h := L_dzero.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [lambert_zero] at h
  simpa using! dl_zero.div h one_ne_zero

theorem candidateK_limit : Tendsto candidateK (𝓝[>] 0) (𝓝 (29/24)) := by
  have h := speed_limit.mul (H29_analytic.continuousAt.tendsto.comp tau_limit)
  rw [H29_zero,show (1:ℝ)/24*29=29/24 by norm_num] at h
  exact h

theorem candidateM_limit : Tendsto candidateM (𝓝[>] 0) (𝓝 0) := by
  simpa [J29_zero] using! accel_limit.add
    (speed_limit.mul (J29_analytic.continuousAt.tendsto.comp tau_limit))

theorem tau_deriv {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt tau29 (24 * tau29 q * speed q / q) q := by
  convert! (root_deriv hq).pow 24 using 1
  norm_num [tau29]
  ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.candidateK_limit
#print axioms RamanujanPi.Weber29.candidateM_limit
