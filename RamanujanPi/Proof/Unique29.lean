import RamanujanPi.Proof.ParamLimit

noncomputable section
namespace RamanujanPi.Weber29
open Set Filter Topology

def Initial29 (y k m : ℝ → ℝ) : Prop :=
  (∀ᶠ q in 𝓝[>] (0:ℝ), 0 < y q ∧ systemAt y k m q) ∧
  Tendsto (fun q => y q/rootU q^29) (𝓝[>] 0) (𝓝 (1/128)) ∧
  Tendsto k (𝓝[>] 0) (𝓝 (29/24)) ∧ Tendsto m (𝓝[>] 0) (𝓝 0)

theorem actual_initial : Initial29 Y29 K29 M29 := by
  refine ⟨?_,branch_limit,K29_limit,M29_limit⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with q hq
  exact ⟨rootU_pos _,scale_system hq⟩

theorem unique29 {y k m : ℝ → ℝ} (hs : Initial29 y k m) :
    y =ᶠ[𝓝[>] 0] Y29 := by
  obtain ⟨hd,hy,hk,hm⟩ := hs
  have hp := hd.mono (fun _ h => h.1)
  have ht := param_zero hp hy
  have hl := L_dzero.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [lambert_zero] at hl
  have hr : Tendsto (relative y k) (𝓝[>] 0) (𝓝 29) := by
    simpa using! hk.div ((hl.div_const 24).comp ht) (by norm_num)
  have hw : Tendsto (deviation y k m) (𝓝[>] 0) (𝓝 0) := by
    simpa using! hm.sub (hr.mul ((dl_zero.div hl one_ne_zero).comp ht))
  have hr' : ∀ᶠ q in 𝓝[>] (0:ℝ), relative y k q = 29 := by
    apply QSeries.speed_ratio_constant (by norm_num) hr hw
    filter_upwards [self_mem_nhdsWithin,hd] with q hq hh
    exact ⟨relative_deriv hq hh.1 hh.2, deviation_deriv hq hh.1 hh.2⟩
  have he : ∀ᶠ q in 𝓝[>] (0:ℝ), param y q / q^29 = 1 := by
    refine QSeries.local_constant ?_ (param_limit hp hy)
    filter_upwards [self_mem_nhdsWithin,hd,hr'] with q hq hh hrq
    have h0 : 0 < q := hq
    have ha := param_deriv h0 hh.1 hh.2
    rw [hrq] at ha
    convert! ha.div (hasDerivAt_pow 29 q) (by positivity) using 1
    norm_num
    field_simp
    ring
  filter_upwards [self_mem_nhdsWithin, hp, he] with q hq hh h
  have h0 : 0 < q := hq
  have heq := (div_eq_one_iff_eq (by positivity : q^29 ≠ 0)).mp h
  exact (param_root hh).symm.trans (congrArg rootU heq)

theorem of_curve_solution {y k m : ℝ → ℝ} (hs : Initial29 y k m)
    (hc : ∀ᶠ q in 𝓝[>] (0:ℝ), curveXY (rootU q) (y q) = 0) : Formula := by
  apply of_local_weber
  filter_upwards [hc,unique29 hs] with q hq he
  rwa [he] at hq

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.actual_initial
#print axioms RamanujanPi.Weber29.unique29
#print axioms RamanujanPi.Weber29.of_curve_solution
