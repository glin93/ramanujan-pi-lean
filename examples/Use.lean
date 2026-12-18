import Ramanujan1103

open RamanujanPi

example : Summable term := ramanujan_1103.summable
example : (∑' n, term n) = 9801 / (2 * Real.sqrt 2) * Real.pi⁻¹ :=
  ramanujan_1103.tsum_eq

#print axioms ramanujan_1103
#print axioms ramanujan_1103_textbook
#check RamanujanPi.zero_of_flux
#check RamanujanPi.Weber29.triangles
#check RamanujanPi.Weber29.radix_zero
#check RamanujanPi.Weber29.speed_ratio_constant
