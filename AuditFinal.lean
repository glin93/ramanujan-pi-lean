import RamanujanPi

/-- Check the exact factorial statement without referring to the project definitions. -/
theorem audited_ramanujan_1103 :
    HasSum (fun n : ℕ =>
      (Nat.factorial (4*n) : ℝ) * (1103 + 26390 * (n : ℝ)) /
      ((Nat.factorial n : ℝ)^4 * 396^(4*n)))
      (9801 / (2 * Real.sqrt 2) * Real.pi⁻¹) :=
  ramanujan_1103

#print axioms audited_ramanujan_1103
#print axioms ramanujan_1103
#print axioms ramanujan_1103_textbook
