import Mathlib.Analysis.Calculus.Deriv.Inv
import RamanujanPi.Branch
import RamanujanPi.Weber
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace RamanujanPi.Weber29
open Real Filter Topology

def E (h : ℝ) := exp (2*h) + exp (-2*h)
def D (h : ℝ) := branch (E h)
def C (h : ℝ) := √(D h ^ 2 + 4)
def V := deriv D
def S (h : ℝ) := exp h * ((C h - D h) / 2)
def X (h : ℝ) := S h ^ 12 / (1 + S h ^ 12)
def B (h : ℝ) := 1 - X (-h)
def M (h : ℝ) := √(29 * (C h + V h) / (C h - V h))

theorem E0 : E 0 = 2 := by norm_num [E]
theorem D0 : D 0 = 5 := by rw [D, E0, branch_center]
theorem C0 : C 0 = √29 := by norm_num [C, D0]

theorem dE (x : ℝ) : HasDerivAt E (exp (2*x)*2 + exp (-2*x)*(-2)) x := by
  unfold E; simpa using! (((hasDerivAt_id' x).const_mul 2).exp.fun_add
    ((hasDerivAt_id' x).const_mul (-2)).exp)

theorem dE0 : HasDerivAt E 0 0 := by simpa using dE 0

theorem dD0 : HasDerivAt D 0 0 := by
  have h : AnalyticAt ℝ branch (E 0) := E0.symm ▸ branch_analytic
  unfold D; simpa [Function.comp_def] using! h.differentiableAt.hasDerivAt.comp 0 dE0

theorem V0 : V 0 = 0 := dD0.deriv

theorem dV0 : HasDerivAt V (8 * deriv branch 2) 0 := by
  have h : AnalyticAt ℝ branch (E 0) := by rw [E0]; exact branch_analytic
  have he : V =ᶠ[𝓝 0] fun x => deriv branch (E x) *
      (exp (2*x)*2 + exp (-2*x)*(-2)) := by
    filter_upwards [dE0.continuousAt.eventually h.eventually_analyticAt] with x hx
    exact (hx.differentiableAt.hasDerivAt.comp x (dE x)).deriv
  have hi := hasDerivAt_id' (0:ℝ)
  have hh := (((hi.const_mul 2).exp.mul_const 2).fun_add
    ((hi.const_mul (-2)).exp.mul_const (-2)))
  have hd := (h.deriv.differentiableAt.hasDerivAt.comp 0 dE0).mul hh
  convert! hd.congr_of_eventuallyEq he using 1
  simp [E0]
  ring

theorem dC0 : HasDerivAt C 0 0 := by
  unfold C; simpa using! ((dD0.pow 2).add_const 4).sqrt (by simp [D0]; norm_num)

theorem S0 : S 0 = unit29 := by simp [S, C0, D0, unit29]

theorem dS0 : HasDerivAt S unit29 0 := by
  convert! (Real.hasDerivAt_exp 0).mul ((dC0.fun_sub dD0).div_const 2) using 1
  simp [C0, D0, unit29]

theorem X0 : X 0 = alpha := by rw [X, S0, alpha_unit]
theorem B0 : B 0 = 1-alpha := by simp [B, X0]

theorem dX0 : HasDerivAt X (12*alpha*(1-alpha)) 0 := by
  have h := dS0.pow 12
  have hp := unit29_pos
  convert! h.div (h.const_add 1) (by simp [S0]; positivity) using 1
  simp only [Pi.pow_apply, S0, alpha_unit, Nat.cast_ofNat, Nat.reduceSub]
  field_simp

theorem dB0 : HasDerivAt B (12*alpha*(1-alpha)) 0 := by
  have h : HasDerivAt X (12*alpha*(1-alpha)) (-(0:ℝ)) := by simpa using dX0
  unfold B; simpa [Function.comp_def] using! (h.comp 0 (hasDerivAt_id' (0:ℝ)).neg).const_sub 1

theorem signs : ∀ᶠ h in 𝓝 (0:ℝ), 0 < C h + V h ∧ 0 < C h - V h := by
  exact ((dC0.continuousAt.add dV0.continuousAt).eventually
    (lt_mem_nhds (by simp [C0,V0] : 0 < (C + V) 0))).and
    ((dC0.continuousAt.sub dV0.continuousAt).eventually
    (lt_mem_nhds (by simp [C0,V0] : 0 < (C - V) 0)))

theorem Mpos : 0 < M 0 := by
  obtain ⟨h1,h2⟩ := signs.self_of_nhds
  unfold M
  positivity

theorem Mdiff : DifferentiableAt ℝ M 0 := by
  obtain ⟨h1,h2⟩ := signs.self_of_nhds
  have h := ((dC0.fun_add dV0).const_mul 29).div (dC0.fun_sub dV0) h2.ne'
  exact (h.sqrt (by change (29 * (C 0 + V 0) / (C 0 - V 0)) ≠ 0; positivity)).differentiableAt

theorem M_relation : ∀ᶠ h in 𝓝 (0:ℝ), (C h-V h)*M h^2 = 29*(C h+V h) := by
  filter_upwards [signs] with h hh
  obtain ⟨ha,hb⟩ := hh
  rw [M, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hb.ne']

end RamanujanPi.Weber29
