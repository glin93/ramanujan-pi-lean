import PolyCert.CertExpr

open PolyCert CertExpr

/-- Certify a difference of squares without assuming characteristic zero. -/
example {R : Type*} [CommRing R] (x y : R) :
    (x + y) * (x - y) = x ^ 2 - y ^ 2 := by
  let X := atom 1 1 0
  let Y := atom 1 0 1
  let p := (X + Y) * (X - Y) - (atom 1 2 0 - atom 1 0 2)
  have h := check_sound (p := p) (b := 16) (s := 3) (by decide +kernel) x y
  apply sub_eq_zero.mp
  simpa [p, X, Y, ev] using h
