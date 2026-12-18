# Ramanujan’s 1103 series in Lean 4

A machine-checked proof of the factorial series for $1/\pi$, including convergence. The repository also contains a study of how the final proof reflects the work of a theorem-proving agent.

$$
\frac1\pi=\frac{2\sqrt2}{9801}\sum_{n=0}^\infty
\frac{(4n)!\,(1103+26390n)}{(n!)^4\,396^{4n}}.
$$

**Lean** · [Exact statement](AuditFinal.lean) · [Final proof](Checks/Ramanujan1103.lean) · [Reusable lemmas](#reusable-lemmas) · [中文说明](README.zh.md)

**Research** · [Read the paper](paper/what-survives.pdf) · [Reproduce the tables](research/trajectory/README.md) · [Compare the proofs](research/trajectory/Routes.lean)

## Check the theorem

[AuditFinal.lean](AuditFinal.lean) states the result without project-specific abbreviations. Its proof is the main theorem itself.

~~~lean
import Ramanujan1103

theorem audited_ramanujan_1103 :
    HasSum (fun n : ℕ =>
      (Nat.factorial (4*n) : ℝ) * (1103 + 26390 * (n : ℝ)) /
      ((Nat.factorial n : ℝ)^4 * 396^(4*n)))
      (9801 / (2 * Real.sqrt 2) * Real.pi⁻¹) :=
  ramanujan_1103
~~~

Install elan, Git, Python 3.10+, curl, shasum, and a POSIX shell. The pinned versions are Lean 4.32.0-rc1 and [mathlib 360da6f](https://github.com/leanprover-community/mathlib4/tree/360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56). The first run needs network access.

~~~sh
git clone https://github.com/glin93/ramanujan-pi-lean.git
cd ramanujan-pi-lean
shasum -a 256 -c Checks/verified.sha256
sh check-bridge.sh
~~~

The script checks the numeric inputs, fetches a pinned external Clausen source, checks its SHA-256, builds the core library and the additional modules, and checks the three final axiom lists. Expected axioms are exactly **propext, Classical.choice, Quot.sound**. See the [recorded audit](Checks/audit.txt). For optional kernel replay of the last three modules run <code>sh replay-final.sh</code>.

### Use it in a Lean file

After the full build, try [examples/Use.lean](examples/Use.lean) to recover summability and the value of the sum.

~~~sh
lake env sh -c 'LEAN_PATH="$PWD/.local:$LEAN_PATH" lean examples/Use.lean'
~~~

The core library is available with <code>import RamanujanPi</code> after <code>lake build</code>. It contains the series and preliminary results. The unconditional theorem needs the extra modules in <code>.local</code> built by the full script. Keep that directory on LEAN_PATH for the examples. The external source is excluded from Git.

## Reusable lemmas

**Try a small standalone example first.** The signed radix argument transports a single integer equality to every real evaluation point, given an exponent bound and a bound on total absolute coefficient mass. The example needs only mathlib and one project file. It avoids the Clausen download and the full proof build.

~~~sh
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' Checks/Radix.lean)
sh examples/radix.sh
~~~

| Problem | Lean declaration | Entry point |
|---|---|---|
| Recover a polynomial identity from bounded integer data | radix_zero | [Radix](Checks/Radix.lean) · [Example](examples/Radix.lean) |
| Split a summable double series into a diagonal and two triangles | triangles | [Triangles](Checks/Triangles.lean) |
| Prove uniqueness at a singular endpoint by two mean-value bounds | zero_of_flux | [Uniqueness](RamanujanPi/Uniqueness.lean) |
| Turn a first integral and limits into local constancy | speed_ratio_constant | [FirstIntegral](Checks/FirstIntegral.lean) |
| Obtain summability via a ratio bound | term_step, summable_term | [Series](RamanujanPi/Series.lean) |
| Verify a bivariate certificate by integer packing | check_sound | [CertExpr](Checks/CertExpr.lean) |

## Proof guide

1. [Normalize the factorial series](RamanujanPi/Series.lean) and split its value into [two moments](RamanujanPi/Target.lean). [Clausen's identity](Checks/Bridge.lean) and a [quadratic transformation](Checks/Quadratic.lean) relate the moments to hypergeometric periods.
2. Use a [Wronskian](Checks/Wronskian.lean) and a [period transformation](Checks/Reduction.lean) to reduce the problem to a [modular equation](Checks/Modular.lean). The [local curve derivative](RamanujanPi/Curve.lean) supplies the factor 1103/3267.
3. Establish [inversion](Checks/Inversion.lean) using double sums and differential identities. Prove the degree-29 relation by [local uniqueness](Checks/Unique29.lean), an [implicit branch](Checks/Implicit29.lean), and [analytic continuation](Checks/Continuation29.lean).
4. [Clear denominators](Checks/Clear29.lean) and verify a polynomial factorization. Python finds a quotient. Lean [checks its packed encoding](Checks/PackedProof.lean) with the kernel and [transfers it to the analytic problem](Checks/Ramanujan1103.lean).

[Detailed mathematical notes in Chinese](PROOF.md) · [Decision log](DECISIONS.md)

The [Weber coefficient data](https://math.mit.edu/~drew/webermodpoly/phi1_29.new) guided the choice of polynomial. The formal proof verifies the needed properties of the explicit polynomial. Reconstructing it from the table is a separate Python diagnostic. The [Clausen dependency](https://github.com/ldct/lean-eval-chudnovsky/blob/4a7505195632d378c8b5cb888864b344621e1d4d/Submission/Pi/Clausen.lean) is downloaded at build time. See [NOTICE](NOTICE) for attribution and licensing boundaries.

## Paper and data

[**What Survives the Proof? Credit Assignment in a Lean Formalization of Ramanujan’s 1103 Series**](paper/what-survives.pdf) · Zehao Lin

The original proof reaches 13 of 25 sufficient-condition theorems. Eight additional checked proofs, including a syntax control, recover all 12 omitted stages between them. The study distinguishes proof references from historical search value. Run the saved-data analysis with Python alone.

~~~sh
python3 research/trajectory/analyze.py
~~~

The [replication guide](research/trajectory/README.md) covers Lean extraction and all 36 proof pairs. The artifact-consistency workflow checks hashes and tables. A full proof check uses the commands above.

## Contributing

Small examples, simplifications, generalizations of individual lemmas and reports of build failures are welcome. Include your Lean version, the command, and the first failing diagnostic. For mathematical changes, state any additional assumptions and include the axiom output. The historical snapshots serve as fixed research inputs. Keep experiments in separate files.

Original project code is available under [Apache-2.0](LICENSE). The paper, data, logs and third-party materials are outside that grant. See [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff). OpenAI Codex assisted with the formalization, experiments and writing.
