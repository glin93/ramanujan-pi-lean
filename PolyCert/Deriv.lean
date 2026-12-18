/-
Copyright (c) 2026 Zehao Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zehao Lin
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PolyCert.CertExpr

/-!
# Differentiating a bivariate certificate along a real path
-/

@[expose] public section

namespace PolyCert.CertExpr

/-- Chain rule for evaluation along two differentiable real functions. -/
theorem ev_deriv {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (p : CertExpr) :
    HasDerivAt (fun u => ev (x u) (y u) p)
      (ev (x t) (y t) (dx p) * x' + ev (x t) (y t) (dy p) * y') t := by
  induction p with
  | atom c i j =>
    convert! ((hx.pow i).const_mul (c : ℝ)).mul (hy.pow j) using 1
    simp only [dx, dy, ev, Int.cast_mul, Int.cast_natCast, Pi.pow_apply]
    ring
  | add p q hp hq =>
    convert! hp.add hq using 1
    simp only [dx, dy, ev_add]
    ring
  | mul p q hp hq =>
    convert! hp.mul hq using 1
    simp only [dx, dy, ev, ev_add]
    ring

end PolyCert.CertExpr
