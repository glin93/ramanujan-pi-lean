import RamanujanPi.Proof.Doubling

noncomputable section
namespace RamanujanPi.Weber29
open Set Filter Topology

def RamanujanD (C : ℝ → ℝ) : Prop := ∀ q ∈ Ioo (0:ℝ) 1,
  HasDerivAt eis2 ((eis2 q ^ 2 - C q)/(12*q)) q

def LevelTwo (C : ℝ → ℝ) : Prop := ∀ q ∈ Ioo (0:ℝ) 1,
  C q = (1 + 3*xq q)*lambert q ^ 2 ∧
  C (q^2) = (1 - 3*xq q/4)*lambert q ^ 2

theorem system_of_weight_four {C : ℝ → ℝ} (hr : RamanujanD C) (ht : LevelTwo C) :
    FirstOrder eis2 := by
  intro q hq
  obtain ⟨hc,hd⟩ := ht q hq
  constructor
  · rw [← hc]
    exact hr q hq
  have he : lambert =ᶠ[𝓝 q] fun t => 2 * eis2 (t^2) - eis2 t := by
    filter_upwards [isOpen_Ioo.mem_nhds hq] with t ht using doubling ht
  have hs := (hr (q^2) (sq_mem hq)).comp (h := fun t : ℝ => t^2) q (hasDerivAt_pow 2 q)
  have hl := ((hs.const_mul 2).sub (hr q hq)).congr_of_eventuallyEq he
  have hp := hq.1
  rw [dl, hl.deriv, hc, hd, doubling hq]
  norm_num
  field_simp
  ring

theorem of_weight_four_product {C : ℝ → ℝ} (hr : RamanujanD C) (ht : LevelTwo C)
    (hp : ProductIdentity) : Formula :=
  of_system_product (system_of_weight_four hr ht) hp

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_weight_four_product
