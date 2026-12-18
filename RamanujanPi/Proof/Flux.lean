import RamanujanPi.Proof.Jet

noncomputable section
namespace RamanujanPi.Weber29
open Filter Set Real Topology

def Hq (q : ℝ) := √(lambert q)
def Fq (q : ℝ) := Y (xq q)
def Jq (q : ℝ) := P (xq q)
def Kq (q : ℝ) := dl q / (2 * Hq q ^ 3)
def cross (q : ℝ) := Hq q * Jq q - Fq q * Kq q

theorem Hpos {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : 0 < Hq q :=
  sqrt_pos.mpr (lambert_pos hq.1)

theorem Hsq {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : Hq q ^ 2 = lambert q :=
  Real.sq_sqrt (lambert_pos hq.1).le

theorem Hder {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt Hq (lambert q / q * Kq q) q := by
  have hd := (lambert_deriv (x := q) (by rw [abs_of_pos hq.1]; exact hq.2)).differentiableAt
  have hh := Hpos hq
  have hp := hq.1
  convert! hd.hasDerivAt.sqrt (lambert_pos hp).ne' using 1
  change lambert q / q * Kq q = deriv lambert q / (2 * Hq q)
  rw [Kq, dl, ← Hsq hq]
  field_simp

theorem Fder {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt Fq (lambert q / q * Jq q) q := by
  have hi : xq q ∈ Ioo (0:ℝ) 1 := odds_inside (Uq_pos q)
  convert! (Yd hi).comp q (dxq hq) using 1
  unfold Jq P
  ring

def weight (q : ℝ) := 3/16 * (xq q * (1-xq q)*lambert q/q)

theorem Jder {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt Jq (weight q * Fq q) q := by
  have hi : xq q ∈ Ioo (0:ℝ) 1 := odds_inside (Uq_pos q)
  convert! (Pd hi).comp q (dxq hq) using 1
  unfold weight Fq
  ring

theorem Hlim : Tendsto Hq (𝓝[>] 0) (𝓝 1) := by
  have h := (lambert_deriv (by norm_num : |(0:ℝ)| < 1)).continuousAt.continuousWithinAt
    (s := Ioi 0) |>.tendsto
  simpa [lambert_zero, Hq] using! h.sqrt

theorem Flim : Tendsto Fq (𝓝[>] 0) (𝓝 1) := by
  have h := (Y_deriv (by norm_num : |(0:ℝ)| < 1)).continuousAt.tendsto.comp xq_zero
  rw [show Y 0 = 1 by simp [Y]] at h
  exact h

theorem cross_lim : Tendsto cross (𝓝[>] 0) (𝓝 0) := by
  have hj : Tendsto Jq (𝓝[>] 0) (𝓝 0) := by
    have h := (xq_zero.mul (xq_zero.const_sub 1)).mul (Yprime_cont_zero.tendsto.comp xq_zero)
    simpa [Jq,P,Function.comp_def] using! h
  have hk : Tendsto Kq (𝓝[>] 0) (𝓝 0) := by
    simpa [Kq] using! dl_zero.div ((Hlim.pow 3).const_mul 2) (by norm_num)
  simpa [cross] using! (Hlim.mul hj).sub (Flim.mul hk)

theorem by_boundary {f : ℝ → ℝ} {L : ℝ} (hd : ∀ q ∈ Ioo (0:ℝ) 1, HasDerivAt f 0 q)
    (hl : Tendsto f (𝓝[>] 0) (𝓝 L)) {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : f q = L := by
  have h : Tendsto f (𝓝[>] 0) (𝓝 (f q)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht ht'
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun _ hx => (hd _ hx).differentiableAt.differentiableWithinAt)
      (fun _ hx => (hd _ hx).deriv) hq ⟨ht,ht'⟩
  exact tendsto_nhds_unique h hl

def FluxIdentity : Prop := ∀ q ∈ Ioo (0:ℝ) 1, HasDerivAt Kq (weight q * Hq q) q

theorem lambert_of_flux (h : FluxIdentity) : LambertIdentity := by
  have dz (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) : HasDerivAt cross 0 q := by
    convert! ((Hder hq).mul (Jder hq)).sub ((Fder hq).mul (h q hq)) using 1
    ring
  have dr (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => Fq t / Hq t) 0 q := by
    have hc := by_boundary dz cross_lim hq
    unfold cross at hc
    convert! (Fder hq).div (Hder hq) (Hpos hq).ne' using 1
    rw [eq_div_iff (pow_ne_zero _ (Hpos hq).ne'), zero_mul]
    linear_combination -(lambert q / q) * hc
  intro q hq
  have he := by_boundary dr (show Tendsto (fun t => Fq t / Hq t) (𝓝[>] 0) (𝓝 1)
    by simpa using! Flim.div Hlim one_ne_zero) hq
  change Fq q ^ 2 = _
  rw [(div_eq_one_iff_eq (Hpos hq).ne').mp he, Hsq hq]

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.lambert_of_flux
