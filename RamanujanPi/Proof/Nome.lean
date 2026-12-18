import RamanujanPi.Proof.Modular

noncomputable section
namespace RamanujanPi.Weber29
open Real Set

def nome (s : ℝ) := exp (-√2 * Real.pi * T s)

theorem nome_inside {s : ℝ} (hs : 0 < s) : nome s ∈ Ioo (0:ℝ) 1 := by
  have hp := T_pos hs
  have hp' : 0 < √2 * Real.pi * T s := by positivity
  exact ⟨exp_pos _, exp_lt_one_iff.mpr (by linarith)⟩

theorem T_inv {s : ℝ} (hs : 0 < s) : T s⁻¹ = (T s)⁻¹ := by
  have he : odds s⁻¹ = 1 - odds s := by
    unfold odds
    rw [inv_pow]
    field_simp
    ring
  unfold T R
  rw [he, sub_sub_cancel, inv_div]

theorem nome_power {u v : ℝ} (hv : 0 < v) (h : T u * T v = 29) :
    nome u = nome v⁻¹ ^ 29 := by
  have hp := T_pos hv
  have he : T u = 29 * (T v)⁻¹ := by rw [← h]; field_simp
  unfold nome
  rw [← exp_nat_mul, T_inv hv, he]
  push_cast
  ring_nf

def logFactor (q : ℝ) (n : ℕ) := log (1+q^(n+1))

theorem logFactor_summable {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    Summable (logFactor q) := by
  have hp := hq.1
  apply Summable.of_nonneg_of_le _ _ ((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one hp.le hq.2))
  · intro n
    exact log_nonneg (le_add_of_nonneg_right (by positivity))
  · intro n
    simpa [logFactor] using log_le_sub_one_of_pos (show 0 < 1+q^(n+1) by positivity)

/-- Positive real product expressed using the convergent logarithmic series. -/
def Uq (q : ℝ) := √2 * exp (log q / 12 + 2 * ∑' n, logFactor q n)

def Inversion : Prop := ∀ s : ℝ, 0 < s → Uq (nome s) = s

def ProductIdentity : Prop := ∀ q ∈ Ioo (0:ℝ) 1,
  curve (sep (√(Uq (q^29) * (Uq q)⁻¹)))
    (Uq (q^29)/(Uq q)⁻¹ + (Uq q)⁻¹/Uq (q^29)) = 0

theorem modular_of_products (hi : Inversion) (hp : ProductIdentity) : ModularEquation := by
  intro u v hu hv h
  have he := hp (nome v⁻¹) (nome_inside (inv_pos.mpr hv))
  rwa [← nome_power hv h, hi u hu, hi _ (inv_pos.mpr hv), inv_inv] at he

theorem of_products (hi : Inversion) (hp : ProductIdentity) : Formula :=
  of_modular_equation (modular_of_products hi hp)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.logFactor_summable
#print axioms RamanujanPi.Weber29.of_products
