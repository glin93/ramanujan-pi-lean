import RamanujanPi.Proof.Polynomial29

noncomputable section
namespace RamanujanPi.Weber29
open Set Real

def cutoff := exp (-√2 * π / √29)

def HalfProduct : Prop := ∀ q ∈ Ioc (0:ℝ) cutoff,
  curve (sep (√(Uq (q^29) * (Uq q)⁻¹)))
    (Uq (q^29)/(Uq q)⁻¹ + (Uq q)⁻¹/Uq (q^29)) = 0

theorem ordered_modular (hi : Inversion) (hp : HalfProduct) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (h : T u * T v = 29) (ht : T v ≤ T u) :
    curve (sep (√(u*v))) (u/v + v/u) = 0 := by
  have hvp := T_pos hv
  have hb : T v ≤ √29 := by
    apply le_sqrt_of_sq_le
    rw [sq, ← h]
    exact mul_le_mul_of_nonneg_right ht hvp.le
  have hh : nome v⁻¹ ≤ cutoff := by
    rw [nome, cutoff, T_inv hv, ← div_eq_mul_inv]
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff₀ hvp (by positivity : 0 < √29)).2
    exact mul_le_mul_of_nonpos_left hb (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
  have he := hp _ ⟨(nome_inside (inv_pos.mpr hv)).1, hh⟩
  rwa [← nome_power hv h, hi u hu, hi _ (inv_pos.mpr hv), inv_inv] at he

theorem modular_of_half (hi : Inversion) (hp : HalfProduct) : ModularEquation := by
  intro u v hu hv h
  rcases le_total (T v) (T u) with ht | ht
  · exact ordered_modular hi hp hu hv h ht
  · rw [mul_comm u v, add_comm]
    exact ordered_modular hi hp hv hu ((mul_comm _ _).trans h) ht

theorem of_poly_half {C : ℝ → ℝ} (hr : RamanujanD C) (ht : PolyLevel C)
    (hp : HalfProduct) : Formula := by
  have hs := system_of_weight_four hr (level_of_poly ht)
  have hi := inversion_of_lambert (lambert_of_flux (flux_of_euler (euler_of_system hs)))
  exact of_modular_equation (modular_of_half hi hp)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_poly_half
