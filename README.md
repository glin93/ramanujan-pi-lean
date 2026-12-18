[![Ramanujan’s 1103 series for the reciprocal of π, formalized in Lean 4](docs/ramanujan.png)](AuditFinal.lean)

<p align="center">
  <a href="lean-toolchain"><img alt="Lean 4.32.0-rc1" src="https://img.shields.io/badge/Lean-4.32.0--rc1-123557?style=flat-square"></a>
  <a href="https://github.com/leanprover-community/mathlib4/tree/360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56"><img alt="mathlib revision 360da6f" src="https://img.shields.io/badge/mathlib-360da6f-087671?style=flat-square"></a>
  <a href="https://github.com/glin93/ramanujan-pi-lean/actions/workflows/artifacts.yml"><img alt="Artifact consistency" src="https://github.com/glin93/ramanujan-pi-lean/actions/workflows/artifacts.yml/badge.svg?branch=main"></a>
  <a href="LICENSE"><img alt="Original code under Apache 2.0" src="https://img.shields.io/badge/code-Apache%202.0-123557?style=flat-square"></a>
</p>

<p align="center">
  <a href="AuditFinal.lean"><b>Exact statement</b></a> ·
  <a href="#quick-start"><b>Quick start</b></a> ·
  <a href="#reusable-lemmas"><b>Lean libraries</b></a> ·
  <a href="paper/what-survives.pdf"><b>Paper ↗</b></a> ·
  <a href="README.zh.md"><b>中文</b></a>
</p>

Lean proves **convergence and the exact sum** of Ramanujan’s 1103 series. The [final theorem](RamanujanPi/Proof/Ramanujan1103.lean) has no hypotheses. Its proof uses mathlib and two libraries you can import independently.

## Proof architecture

[![QSeries and PolyCert support the series and period arguments in RamanujanPi. AuditFinal checks the complete factorial statement.](docs/architecture.png)](#proof-guide)

The arrows show how the proof is assembled. The two teal bars mark reusable libraries. The center column belongs to the application.

| Start with | What you can do | Try it |
|---|---|---|
| [`QSeries`](QSeries.lean) | Take Abel means, split double sums or use a first integral | [Abel limit](examples/Abel.lean) |
| [`PolyCert`](PolyCert.lean) | Check bivariate integer certificates over a commutative ring | [Difference of squares](examples/Check.lean) |
| [`RamanujanPi`](RamanujanPi.lean) | Recover convergence and the value of the series from one theorem | [Use the proof](examples/Use.lean) |

## Quick start

Install [elan](https://github.com/leanprover/elan) and Git. The first build fetches the pinned dependencies.

~~~sh
git clone https://github.com/glin93/ramanujan-pi-lean.git
cd ramanujan-pi-lean
lake build
lake env lean AuditFinal.lean
~~~

The default build includes the theorem and its independent statement check. Lean reports only `propext`, `Classical.choice` and `Quot.sound`. The workflow badge tracks research artifacts. Run the commands above to check the proof.

<details>
<summary><b>Read the exact Lean statement and audit commands</b></summary>

[AuditFinal.lean](AuditFinal.lean) states the result without project-specific abbreviations. Its proof is the main theorem itself.

~~~lean
import RamanujanPi

theorem audited_ramanujan_1103 :
    HasSum (fun n : ℕ =>
      (Nat.factorial (4*n) : ℝ) * (1103 + 26390 * (n : ℝ)) /
      ((Nat.factorial n : ℝ)^4 * 396^(4*n)))
      (9801 / (2 * Real.sqrt 2) * Real.pi⁻¹) :=
  ramanujan_1103
~~~

The proof builds without Python, a separate Clausen download or a custom `LEAN_PATH`.

| Command | Purpose |
|---|---|
| <code>sh fetch-cache.sh</code> | Fetch mathlib cache for the imported modules |
| <code>sh check-bridge.sh</code> | Build main and auxiliary routes, check three axiom lists |
| <code>sh replay-final.sh</code> | Replay all project library modules using leanchecker |
| <code>sh diagnostics.sh</code> | Run auxiliary Python calculations separately |
| <code>sh research/community/lint.sh</code> | Check seven reusable modules with pinned linters |

The axiom lists contain propext, Classical.choice and Quot.sound. Each module replay loads its
imports. This uses the same Lean kernel. See [the example](examples/Use.lean).
For the historical paper build see [v1.0.0](https://github.com/glin93/ramanujan-pi-lean/tree/v1.0.0).

</details>

## Reusable lemmas

Use <code>import PolyCert</code> for polynomial certificates, <code>import QSeries</code>
for analysis lemmas, or <code>import RamanujanPi</code> for the full application.
The two smaller libraries build independently of the application.

~~~sh
lake build PolyCert QSeries
lake env lean examples/Check.lean
lake env lean examples/Abel.lean
sh examples/radix.sh
~~~

The [difference-of-squares example](examples/Check.lean) works over any commutative ring.
The checker uses signed integer coefficients in two variables. The derivative API is real.

| Problem | Lean declaration | Entry point |
|---|---|---|
| Take Abel means of any convergent real sequence | Real.tendsto_abelMean_of_tendsto | [AbelMean](QSeries/AbelMean.lean) |
| Recover a polynomial identity from bounded integer data | radix_zero | [Radix](PolyCert/Radix.lean) · [Example](examples/Radix.lean) |
| Split a summable double series into a diagonal and two triangles | tsum_eq_diagonal_add_triangles | [Triangles](QSeries/Triangles.lean) |
| Prove uniqueness at a singular endpoint by two mean-value bounds | zero_of_flux | [Uniqueness](RamanujanPi/Uniqueness.lean) |
| Turn a first integral and limits into local constancy | speed_ratio_constant | [FirstIntegral](QSeries/FirstIntegral.lean) |
| Obtain summability via a ratio bound | term_step, summable_term | [Series](RamanujanPi/Series.lean) |
| Verify a bivariate certificate by integer packing | check_sound | [CertExpr](PolyCert/CertExpr.lean) |

## Proof guide

The 29-fold pattern in the banner refers to the degree of the Weber equation. Here is how that equation enters the proof.

1. [Normalize the factorial series](RamanujanPi/Series.lean) and split its value into [two moments](RamanujanPi/Target.lean). [Clausen's identity](RamanujanPi/Proof/Bridge.lean) and a [quadratic transformation](RamanujanPi/Proof/Quadratic.lean) relate the moments to hypergeometric periods.
2. Use a [Wronskian](RamanujanPi/Proof/Wronskian.lean) and a [period transformation](RamanujanPi/Proof/Reduction.lean) to reduce the problem to a [modular equation](RamanujanPi/Proof/Modular.lean). The [local curve derivative](RamanujanPi/Curve.lean) supplies the factor 1103/3267.
3. Establish [inversion](RamanujanPi/Proof/Inversion.lean) using double sums and differential identities. Prove the degree-29 relation by [local uniqueness](RamanujanPi/Proof/Unique29.lean), an [implicit branch](RamanujanPi/Proof/Implicit29.lean), and [analytic continuation](RamanujanPi/Proof/Continuation29.lean).
4. [Clear denominators](RamanujanPi/Proof/Clear29.lean) and verify a polynomial factorization. Python finds a quotient. Lean [checks its packed encoding](RamanujanPi/Proof/PackedProof.lean) with the kernel and [transfers it to the analytic problem](RamanujanPi/Proof/Ramanujan1103.lean).

[Detailed mathematical notes in Chinese](PROOF.md) · [Decision log](DECISIONS.md)

The [Weber coefficient data](https://math.mit.edu/~drew/webermodpoly/phi1_29.new) guided the choice of polynomial. The formal proof verifies the needed properties of the explicit polynomial. Reconstructing it from the table is a separate Python diagnostic. The [Clausen specialization](RamanujanPi/Clausen.lean) uses a finite telescoping convolution.
The [Gauss equation](RamanujanPi/Gauss.lean) follows by differentiating weighted series.
See [NOTICE](NOTICE) for historical dependencies.

## Paper and data

[**What Survives the Proof? Credit Assignment in a Lean Formalization of Ramanujan’s 1103 Series**](paper/what-survives.pdf) · Zehao Lin

The paper’s measurements refer to v1.0.0. The original proof reaches 13 of 25 sufficient-condition theorems. Eight additional checked proofs, including a syntax control, recover all 12 omitted stages between them. The study distinguishes proof references from historical search value. Run the saved-data analysis with Python alone.

~~~sh
python3 research/trajectory/analyze.py
~~~

The [replication guide](research/trajectory/README.md) covers Lean extraction and all 36 proof pairs. The artifact-consistency workflow checks hashes and tables. A full proof check uses the commands above.

## Contributing

Read the [community checklist](research/community/README.md) before considering upstream contributions. Small examples, simplifications, generalizations of individual lemmas and reports of build failures are welcome. Include your Lean version, the command, and the first failing diagnostic. For mathematical changes, state any additional assumptions and include the axiom output. The historical snapshots serve as fixed research inputs. Keep experiments in separate files.

Original project code is available under [Apache-2.0](LICENSE). The paper, data, logs and third-party materials are outside that grant. See [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff). OpenAI Codex assisted with the formalization, experiments and writing.
