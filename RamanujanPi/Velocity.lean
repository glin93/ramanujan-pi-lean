import RamanujanPi.Coordinates

noncomputable section
namespace RamanujanPi.Weber29
open Real Filter Topology

theorem D_even (h : ℝ) : D (-h) = D h := by
  unfold D E
  simp [add_comm]

theorem C_even (h : ℝ) : C (-h) = C h := by rw [C, D_even]; rfl

theorem D_smooth : AnalyticAt ℝ D 0 := by
  have hb : AnalyticAt ℝ branch (E 0) := by rw [E0]; exact branch_analytic
  exact hb.comp (by unfold E; fun_prop : AnalyticAt ℝ E 0)

theorem V_odd (h : ℝ) : V (-h) = -V h := by
  have he : (fun t => D (-t)) = D := funext D_even
  have hu := deriv_comp_neg D h
  rw [he] at hu
  exact (neg_eq_iff_eq_neg.mp hu.symm)

theorem C_pos (h : ℝ) : 0 < C h := by unfold C; positivity

theorem S_pos (h : ℝ) : 0 < S h := by
  have hc : D h < C h := by
    have hs : (C h)^2 = D h ^ 2 + 4 := Real.sq_sqrt (by positivity)
    nlinarith [C_pos h]
  unfold S
  have : 0 < C h - D h := sub_pos.mpr hc
  positivity

theorem dS {h : ℝ} (hh : DifferentiableAt ℝ D h) :
    HasDerivAt S (S h * ((C h - V h) / C h)) h := by
  have hd : HasDerivAt D (V h) h := hh.hasDerivAt
  have hc : HasDerivAt C (D h * V h / C h) h := by
    convert! ((hd.pow 2).add_const 4).sqrt (by simp only [Pi.pow_apply]; positivity) using 1
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, C]
    ring
  convert! (Real.hasDerivAt_exp h).mul ((hc.fun_sub hd).div_const 2) using 1
  have hp := C_pos h
  rw [S]
  field_simp
  ring

theorem dX {h : ℝ} (hh : DifferentiableAt ℝ D h) :
    HasDerivAt X (12*X h*(1-X h)*((C h-V h)/C h)) h := by
  have hu := (dS hh).pow 12
  have hp := S_pos h
  convert! hu.div (hu.const_add 1) (by simp; positivity) using 1
  simp only [X, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp

theorem dB {h : ℝ} (hh : DifferentiableAt ℝ D (-h)) :
    HasDerivAt B (12*B h*(1-B h)*((C h+V h)/C h)) h := by
  convert! ((dX hh).comp h (hasDerivAt_id' h).neg).const_sub 1 using 1
  simp only [B, C_even, V_odd]
  ring

end RamanujanPi.Weber29
