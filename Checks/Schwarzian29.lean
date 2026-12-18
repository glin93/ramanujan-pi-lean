import Order29

noncomputable section
namespace RamanujanPi.Weber29
open Set Real

def speed (q : ℝ) := lambert q / 24
def accel (q : ℝ) := dl q / lambert q
def potential (x : ℝ) := 216*x^24/(1+x^24)^2

theorem euler_identity : EulerIdentity :=
  euler_of_system (system_of_weight_four ramanujanD_eis4
    (level_of_poly (fun q hq => ⟨weight_four hq,disc_identity q hq⟩)))

theorem root_deriv {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt rootU (rootU q * speed q / q) q := by
  have hp := hq.1
  have hx := rootU_pos q
  convert! (Uq_deriv hq).sqrt (Uq_pos q).ne' using 1
  change rootU q * speed q / q = Uq q * lambert q / (12*q) / (2 * rootU q)
  rw [← rootU_sq q,speed]
  field_simp
  ring

theorem speed_deriv {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt speed (speed q * accel q / q) q := by
  have hp := hq.1
  have hl := lambert_pos hp
  convert! (L_equation hq).differentiableAt.hasDerivAt.div_const 24 using 1
  rw [speed,accel,dl]
  field_simp

theorem potential_eq (q : ℝ) :
    potential (rootU q) = 216*xq q*(1-xq q) := by
  have hp := Uq_pos q
  rw [potential,show 24=2*12 by rfl,pow_mul,rootU_sq,xq,odds]
  field_simp
  ring

theorem accel_deriv {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt accel ((accel q^2/2 + potential (rootU q)*speed q^2)/q) q := by
  obtain ⟨hd,he⟩ := euler_identity q hq
  have hp := hq.1
  have hl := lambert_pos hp
  have hh : HasDerivAt lambert (dl q/q) q := by
    rw [dl,mul_div_cancel_left₀ _ hp.ne']
    exact (L_equation hq).differentiableAt.hasDerivAt
  convert! hd.hasDerivAt.div hh hl.ne' using 1
  rw [potential_eq,accel,speed]
  field_simp
  nlinarith only [he]

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.euler_identity
#print axioms RamanujanPi.Weber29.root_deriv
#print axioms RamanujanPi.Weber29.speed_deriv
#print axioms RamanujanPi.Weber29.accel_deriv
