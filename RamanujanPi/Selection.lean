import RamanujanPi.Velocity
import RamanujanPi.Root

noncomputable section
namespace RamanujanPi.Weber29
open Set Real Filter Topology

def sep (s : ℝ) := s⁻¹ - s

theorem branch_uniform : ∀ᶠ h in 𝓝 (0:ℝ), ∀ s ∈ Icc (exp (-4)) (1/2),
    curve (sep s) (E h) = 0 → D h = sep s := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s hs
  have hp := (exp_pos _).trans_le hs.1
  have hu : 1 ≤ sep s := by
    have h : 2 ≤ s⁻¹ := (le_inv_comm₀ (by norm_num) hp).mpr (by linarith [hs.2])
    unfold sep
    linarith [hs.2]
  have hs' : ContinuousAt (fun z : ℝ × ℝ => sep z.2) (0,s) := by
    unfold sep
    exact (continuousAt_snd.inv₀ hp.ne').sub continuousAt_snd
  have he : ContinuousAt (fun z : ℝ × ℝ => E z.1) (0,s) :=
    dE0.continuousAt.comp (f := @Prod.fst ℝ ℝ) (x := (0,s)) continuousAt_fst
  by_cases hc : curve (sep s) 2 = 0
  · have ht : Tendsto (fun z : ℝ × ℝ => (E z.1, sep z.2)) (𝓝 (0,s)) (𝓝 (2,5)) := by
      simpa only [E0, root_ge_one hu hc] using (he.prodMk hs').tendsto
    filter_upwards [ht.eventually branch_unique] with z hz
    exact hz.mp
  · have hd : ContinuousAt (fun z : ℝ × ℝ => curve (sep z.2) (E z.1)) (0,s) := by
      have hf : Continuous (fun p : ℝ × ℝ => curve p.1 p.2) := by
        unfold curve
        fun_prop
      exact hf.continuousAt.comp (f := fun z : ℝ × ℝ => (sep z.2, E z.1)) (x := (0,s)) (hs'.prodMk he)
    have hne : curve (sep s) (E 0) ≠ 0 := by rwa [E0]
    filter_upwards [hd.eventually_ne hne] with z hz
    exact fun hh => (hz hh).elim

theorem select_scale {s h : ℝ} (hp : 0 < s) (hd : D h = sep s) :
    (C h - D h)/2 = s := by
  have he : C h = s⁻¹ + s := by
    unfold C
    rw [hd, sep]
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    field_simp
    ring
  rw [he, hd, sep]
  ring

end RamanujanPi.Weber29
