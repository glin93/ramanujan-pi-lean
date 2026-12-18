import PolyCert.Radix

open PolyCert

/-- Transport a zero at a sufficiently large integer base to every ring
evaluation point. Repeated exponents and negative coefficients are allowed. -/
theorem eval_zero_of_small_digits {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (b : ℤ)
    (hb : 0 < b) (n : ℕ) (e : ι → ℕ) (c : ι → ℤ)
    (he : ∀ i ∈ s, e i ≤ n) (hc : ∑ i ∈ s, |c i| < b)
    (hz : ∑ i ∈ s, c i * b^(e i) = 0) (x : R) :
    ∑ i ∈ s, (c i : R) * x^(e i) = 0 :=
  radix_zero s b hb n e c (fun j => x^j) he hc hz

#print axioms eval_zero_of_small_digits
