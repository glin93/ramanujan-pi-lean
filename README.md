# Ramanujan’s 1103 series in Lean 4

A machine-checked proof of the factorial series for $1/\pi$, including convergence. The repository also contains a study of how the final proof reflects the work of a theorem-proving agent.

$$
\frac1\pi=\frac{2\sqrt2}{9801}\sum_{n=0}^\infty
\frac{(4n)!\,(1103+26390n)}{(n!)^4\,396^{4n}}.
$$

**Lean** · [Exact statement](AuditFinal.lean) · [Final proof](RamanujanPi/Proof/Ramanujan1103.lean) · [Reusable lemmas](#reusable-lemmas) · [中文说明](README.zh.md)

**Research** · [Read the paper](paper/what-survives.pdf) · [Reproduce the tables](research/trajectory/README.md) · [Compare the proofs](research/trajectory/Routes.lean)

## Check the theorem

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

This development branch uses only Lean 4.32.0-rc1 and
[mathlib 360da6f](https://github.com/leanprover-community/mathlib4/tree/360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56)
with its usual dependencies. Install elan and Git. The initial dependency fetch needs network
access. From the project root, run the following.

~~~sh
lake build
lake env lean AuditFinal.lean
lake env lean examples/Use.lean
~~~

The default build includes the unconditional theorem. No Python generation, external Clausen
file or custom LEAN_PATH is required. Optional commands are listed below.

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

The published measurements refer to v1.0.0. The original proof reaches 13 of 25 sufficient-condition theorems. Eight additional checked proofs, including a syntax control, recover all 12 omitted stages between them. The study distinguishes proof references from historical search value. Run the saved-data analysis with Python alone.

~~~sh
python3 research/trajectory/analyze.py
~~~

The [replication guide](research/trajectory/README.md) covers Lean extraction and all 36 proof pairs. The artifact-consistency workflow checks hashes and tables. A full proof check uses the commands above.

## Contributing

Read the [community checklist](research/community/README.md) before considering upstream contributions. Small examples, simplifications, generalizations of individual lemmas and reports of build failures are welcome. Include your Lean version, the command, and the first failing diagnostic. For mathematical changes, state any additional assumptions and include the axiom output. The historical snapshots serve as fixed research inputs. Keep experiments in separate files.

Original project code is available under [Apache-2.0](LICENSE). The paper, data, logs and third-party materials are outside that grant. See [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff). OpenAI Codex assisted with the formalization, experiments and writing.
