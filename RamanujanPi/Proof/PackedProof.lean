import RamanujanPi.Proof.PackedData

open PolyCert
namespace RamanujanPi.Weber29.Certificate

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem checked : CertExpr.check (2^256) 352 goal = true := by decide +kernel

theorem identity {R : Type*} [CommRing R] (t z : R) :
    CertExpr.ev t z residual = CertExpr.ev t z B * CertExpr.ev t z Q := by
  have h := CertExpr.check_sound checked t z
  rw [goal,CertExpr.ev_sub,CertExpr.ev_mul] at h
  exact sub_eq_zero.mp h

end RamanujanPi.Weber29.Certificate
#print axioms RamanujanPi.Weber29.Certificate.identity
