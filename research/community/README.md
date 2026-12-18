# Community contribution checklist

Internal working notes for the project maintainer. This document was generated with Codex.
It is not an issue, a PR description, or a message for Zulip.

## Scope

The first candidate is the theorem in [AbelMean](../../QSeries/AbelMean.lean). For a real sequence
converging to l, its Abel means tend to l. The proof derives summability from boundedness and
applies the existing power-series theorem to consecutive differences. Both endpoint estimates
in [Endpoint](../../RamanujanPi/Endpoint.lean) use it. A single theorem in the existing
Real namespace of Mathlib/Analysis/Complex/AbelLimit.lean suffices. No project definitions
or additional imports are needed there.

The other standalone modules are project libraries. Their current API and the specialized
1103 proof are outside the scope of this candidate. No novelty or upstream acceptance is assumed.

## Validation

Run the following from the project root.

~~~sh
sh research/community/lint.sh
python3 research/community/preview_abel.py
lake env lean -DwarningAsError=true -DautoImplicit=false -DmaxSynthPendingDepth=3 \
  -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=true \
  .local/preview/AbelLimit.lean
~~~

The preview edits a copy only. The generated diff lives under .local/preview.
The project pins mathlib 360da6fa (Lean 4.32.0-rc1). The upstream source checked on
2026-12-18 was [59eeb892](https://github.com/leanprover-community/mathlib4/blob/59eeb892afd065d2c2235b764388c2ea2f47e00b/Mathlib/Analysis/Complex/AbelLimit.lean)
(Lean 4.38.0-rc1). The target file on that revision contains the power-series limit
theorem and uses Verso. Reading that file does not constitute an upstream build.

Before considering a contribution, check current master for equivalent statements and open PRs,
confirm naming and placement, and build the actual edited upstream module with its own toolchain.
Run upstream checks, including the text-based style linter and CI. The local script checks the
pinned Lean linter set and basic text properties. It cannot replace those checks.

## Human review

Consult the current [contribution rules](https://mathlib.org/contribute/index.html),
[style guide](https://mathlib.org/contribute/style.html) and
[naming conventions](https://mathlib.org/contribute/naming.html).

- A contributor needs to understand and defend the mathematical and Lean implementation
  independently. Check the index shift, the bound on the series, and the one-sided limit.
- Write community messages, issues, responses and the main PR description personally.
  Do not paste these notes. The guide describes narrow mechanical exceptions and how
  supplementary AI-generated material must be separated and folded.
- Disclose the tools used and their role. Codex wrote the candidate proof and refactor,
  ran local tests and generated these notes. For substantial generated code, follow the
  documented LLM-generated labeling procedure. This candidate is substantially generated.
- Keep the change narrow. Consult the community personally if scope is uncertain.
  Recheck policy before any submission.

## Review the proof

For the Abel candidate, write d(n) = b(n+1) − b(n). Partial sums telescope to b(n) − b(0).
The existing Abel theorem gives the left limit of the power series for d. Multiply by x and
add b(0). For 0 < x < 1 the sequence b is bounded, so the geometric majorant justifies
subtracting the two sums. Shifting the first by one leaves exactly
(1 − x) times the power series for b. Positivity of b was never used.

Review questions for the human contributor

1. Why is it legitimate to use a bound on the full sequence when the input is a limit?
2. Why does the shift have a factor of x and a boundary term b(0)?
3. Where is summability needed to rewrite a difference of two infinite sums?
4. Would an existing general summability method or a theorem under another name subsume this?
5. Does the proposed name follow the conventions of the target file on current master?

A separate Lean core change would follow the [Lean 4 contribution rules](https://github.com/leanprover/lean4/blob/master/CONTRIBUTING.md).
The current proposal concerns mathlib only.

For a combined local check run <code>sh research/community/verify.sh</code>.
It uses Python for lint checks and generating the integration preview, outside the theorem build.
The original 1103 proof graph belongs to the tagged paper version. The new code has a different
graph and independent proof of the Clausen specialization.
