/-
Copyright (c) 2026 Zehao Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zehao Lin
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# A first integral for a singular differential system
-/

@[expose] public section

namespace QSeries
open Filter Set Real Topology

/-- A function with zero derivative to the right of zero equals its right limit locally. -/
theorem local_constant {f : ℝ → ℝ} {c : ℝ}
    (hd : ∀ᶠ q in 𝓝[>] (0 : ℝ), HasDerivAt f 0 q)
    (hc : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), f q = c := by
  obtain ⟨r, hr, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  have hu : ∀ q ∈ Ioo (0 : ℝ) r, HasDerivAt f 0 q := fun _ hx => he hx
  have hm : Ioo (0 : ℝ) r ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hr
  filter_upwards [hm] with q hq
  apply tendsto_nhds_unique _ hc
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hm] with t ht
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ hx => (hu _ hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (hu _ hx).deriv) hq ht

/-- The quotient of the deviation by the square root of the speed is stationary. -/
theorem first_integral {r w : ℝ → ℝ} {q : ℝ} (hq : 0 < q) (hr : 0 < r q)
    (dr : HasDerivAt r (r q * w q / q) q)
    (dw : HasDerivAt w (w q ^ 2 / (2 * q)) q) :
    HasDerivAt (fun t => w t / √(r t)) 0 q := by
  have hs := sqrt_pos.mpr hr
  convert! dw.div (dr.sqrt hr.ne') hs.ne' using 1
  symm
  apply div_eq_zero_iff.mpr
  left
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

/-- A positive limiting speed and zero limiting deviation force local rigidity. -/
theorem speed_ratio_constant {N : ℝ} (hN : 0 < N) {r w : ℝ → ℝ}
    (hr : Tendsto r (𝓝[>] 0) (𝓝 N)) (hw : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ q in 𝓝[>] (0 : ℝ), HasDerivAt r (r q * w q / q) q ∧
      HasDerivAt w (w q ^ 2 / (2 * q)) q) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), r q = N := by
  have hp := hr.eventually (lt_mem_nhds hN)
  have hh : ∀ᶠ q in 𝓝[>] (0 : ℝ), w q / √(r q) = 0 := by
    apply local_constant (f := fun t => w t / √(r t))
    · filter_upwards [self_mem_nhdsWithin, hp, hd] with q hq hpos hh
      exact first_integral hq hpos hh.1 hh.2
    · simpa using! hw.div hr.sqrt (by positivity)
  refine local_constant ?_ hr
  filter_upwards [hh, hp, hd] with q he hpos hq
  have hz := (div_eq_zero_iff.mp he).resolve_right (sqrt_pos.mpr hpos).ne'
  simpa only [hz, mul_zero, zero_div] using hq.1

end QSeries
