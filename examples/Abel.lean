import QSeries.AbelMean

open Filter Topology

/-- A constant sequence need not be summable. Its Abel mean still has the expected limit. -/
example (a : ℝ) :
    Tendsto (fun x : ℝ ↦ (1 - x) * ∑' n : ℕ, a * x ^ n) (𝓝[<] 1) (𝓝 a) :=
  Real.tendsto_abelMean_of_tendsto (b := fun _ ↦ a) tendsto_const_nhds

/-- A negative limit also works. -/
example {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 (-2))) :
    Tendsto (fun x : ℝ ↦ (1 - x) * ∑' n, b n * x ^ n) (𝓝[<] 1) (𝓝 (-2)) :=
  Real.tendsto_abelMean_of_tendsto hb
