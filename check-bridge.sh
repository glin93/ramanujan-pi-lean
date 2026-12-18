#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 Checks/weber29.py
PYTHONDONTWRITEBYTECODE=1 python3 Checks/nome_series.py
PYTHONDONTWRITEBYTECODE=1 python3 Checks/flux_series.py
PYTHONDONTWRITEBYTECODE=1 python3 Checks/branch_certificate.py
mkdir -p .local
rev=4a7505195632d378c8b5cb888864b344621e1d4d
src=.local/ref/Submission/Pi/Clausen.lean
mkdir -p "$(dirname "$src")"
if [ ! -f "$src" ]; then
  curl -fsSL --retry 3 "https://raw.githubusercontent.com/ldct/lean-eval-chudnovsky/$rev/Submission/Pi/Clausen.lean" -o "$src.tmp"
  mv "$src.tmp" "$src"
fi
echo "539c9a08dfcad850cef562053b2e589ee3a205befefc38d7b315321783b1469c  $src" | shasum -a 256 -c -
{
  echo 'import Mathlib.Analysis.Calculus.SmoothSeries'
  echo 'import Mathlib.Analysis.Calculus.Deriv.Mul'
  echo 'import Mathlib.Analysis.Complex.Basic'
  echo 'import Mathlib.Analysis.Calculus.Deriv.Pow'
  sed -n '2,938p' "$src"
} > .local/Clausen.lean
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' .local/Clausen.lean Checks/*.lean RamanujanPi/*.lean | sort -u)
lake build
lake env lean Audit.lean > .local/audit.log
lake env lean -R .local -o .local/Clausen.olean .local/Clausen.lean
: > .local/bridge.log
for mod in Bridge Quadratic Wronskian Multiplier Reduction Ratio Matching Modular Nome Discriminant Lambert Jet Flux Euler System29 Doubling WeightFour Polynomial29 AxisE2 HalfRange AxisE4 Convolution Absolute Triangles CancelGrid Stripes EisensteinJet RamanujanD ParityKernel ParityGrid ParityLines LevelFour DeltaKernel DeltaLines DeltaBound DeltaGrid DeltaSum DeltaDeriv DeltaEquation DeltaRatio Inversion CurveXY WeberProduct BranchLimit ProductAnalytic Continuation29 Regular29 Order29 Schwarzian29 Scale29 FirstIntegral Reparam29 ParamLimit Unique29 Implicit29 BranchJets BranchEquation Clear29 PolynomialGoal Radix Packed CertExpr PackedData PackedProof CertDeriv CertBridge Ramanujan1103; do
  lake env sh -c 'LEAN_PATH="$PWD/.local:$LEAN_PATH" lean -R Checks -o ".local/$1.olean" "Checks/$1.lean"' sh "$mod" >> .local/bridge.log || { cat .local/bridge.log; exit 1; }
done
lake env sh -c 'LEAN_PATH="$PWD/.local:$LEAN_PATH" lean AuditFinal.lean' >> .local/bridge.log
cat .local/audit.log .local/bridge.log
if grep 'depends on axioms:' .local/audit.log .local/bridge.log | grep -vF '[propext, Classical.choice, Quot.sound]'; then exit 1; fi
for theorem in quartic_target quadratic of_three_identities W_mid wronskian of_modular_values Weber29.of_local_transformation Weber29.of_period_transform Weber29.of_ratio Weber29.matching Weber29.of_modular_equation Weber29.logFactor_summable Weber29.of_products Weber29.Uq_q0 Weber29.inversion_of_lambert Weber29.of_lambert_product Weber29.xq_zero Weber29.dl_zero Weber29.lambert_of_flux Weber29.of_euler_product Weber29.of_system_product Weber29.doubling Weber29.of_weight_four_product Weber29.of_poly_product Weber29.lambert_eq_E2 Weber29.of_poly_half Weber29.eis4_eq Weber29.poly_of_axis Weber29.of_axis_half Weber29.frac_split Weber29.kernel_sum Weber29.pair_split Weber29.kernel_pos_sum Weber29.momentQ_sum Weber29.gridB_sum Weber29.triangles Weber29.cancel_grid Weber29.convolution Weber29.eis2_deriv Weber29.eis4_moment Weber29.ramanujanD_eis4 Weber29.of_axis_product Weber29.odd_shift Weber29.odd_line Weber29.even_line Weber29.cancel_odd Weber29.line_sum Weber29.pair_line Weber29.weight_four Weber29.of_disc_half Weber29.weightG_shift Weber29.baseG_diag Weber29.delta_line Weber29.gridG_sum Weber29.cancelG Weber29.sum_derivG Weber29.Gq_deriv Weber29.Gq_dzero Weber29.Gq_equation Weber29.L_equation Weber29.quotient_deriv Weber29.gap_slope Weber29.disc_identity Weber29.inversion Weber29.of_half_product Weber29.branchXY_eq Weber29.curveXY_eq Weber29.of_weber_product Weber29.branchXY_regular Weber29.branch_limit Weber29.plus_analytic Weber29.of_local_weber Weber29.regular_analytic Weber29.of_regular29 Weber29.of_positive_derivatives Weber29.euler_identity Weber29.root_deriv Weber29.speed_deriv Weber29.accel_deriv Weber29.scale_system Weber29.K29_limit Weber29.M29_limit Weber29.speed_ratio_constant Weber29.param_deriv Weber29.relative_deriv Weber29.deviation_deriv Weber29.param_limit Weber29.actual_initial Weber29.unique29 Weber29.of_curve_solution Weber29.implicitZ_analytic Weber29.candidate_curve Weber29.candidate_limit Weber29.candidateK_limit Weber29.candidateM_limit Weber29.of_branch_equation Weber29.clear_ratio29 Weber29.branch_of_residue Weber29.of_polynomial_goal; do
  grep -q "RamanujanPi.$theorem'.*depends on axioms:" .local/bridge.log
done
for theorem in ramanujan_1103 ramanujan_1103_textbook audited_ramanujan_1103; do
  grep -Fqx "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" .local/bridge.log
done
