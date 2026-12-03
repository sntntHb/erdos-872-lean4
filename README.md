# Erdős Problem #872 Part (i) Disproof in Lean 4 (`v1.0.0`)

[![Verify Lean 4](https://github.com/sntntHb/erdos-872-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/erdos-872-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24775985.svg)](https://doi.org/10.5281/zenodo.24775985)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24775984.svg)](https://doi.org/10.5281/zenodo.24775984)

Complete, independent, self-contained, Mathlib-only Lean 4 (`v4.33.1`) disproof of **Erdős Problem #872 Part (i)** (`¬ erdos_872.parts.i`), verified with **zero `sorry`**, **zero compiler warnings**, **zero `native_decide`**, and **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

> **Main Result:** Proves `L_o_n : ∀ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, (L n : ℝ) < ε * n`, and deduces both:
> - `erdos_872_part_i_disproof : ¬ ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, (L n : ℝ) ≥ ε * n` (`¬ erdos_872.parts.i`), and
> - `erdos_872_part_ii_disproof : ¬ ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (L n : ℝ) ≥ (1 - ε) * n / 2` (`¬ erdos_872.parts.ii`).

## Honest Prior-Claim Attribution

We explicitly acknowledge that **Om Buddhdev** announced a separate claim regarding Erdős Problem #872 in **July 2026**. The mathematical construction, strategy upper-bound reduction, and Lean 4 formalization in this repository were developed **completely independently**, without reading or relying on any external proof files or implementations.

## Exact Specification Match

The definitions in [Erdos872Solution.lean](Erdos872Solution.lean) match `FormalConjectures/ErdosProblems/872.lean` (`Erdos872`) verbatim:

```lean
def IsPrimitive (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 2 n ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b

structure GamePos (n : ℕ) where
  claimed : Finset ℕ
  pool : Finset ℕ

def legalMoves {n : ℕ} (p : GamePos n) : Finset ℕ :=
  open scoped Classical in
  p.pool.filter fun x => IsPrimitive n (insert x p.claimed)

def applyMove {n : ℕ} (p : GamePos n) (x : ℕ) : GamePos n where
  claimed := insert x p.claimed
  pool := p.pool.erase x

def startPos (n : ℕ) : GamePos n where
  claimed := ∅
  pool := Finset.Icc 2 n

def gameValueAux {n : ℕ} : ℕ → Bool → GamePos n → ℕ
  | 0, _turn, p => p.claimed.card
  | fuel + 1, turn, p =>
      let moves := legalMoves p
      let f := fun x => gameValueAux fuel (!turn) (applyMove p x)
      let vals := moves.image f
      if h : moves.Nonempty then
        let hvals : vals.Nonempty := h.image f
        if turn then vals.max' hvals else vals.min' hvals
      else
        p.claimed.card

def gameLength {n : ℕ} : GamePos n → ℕ := fun p =>
  gameValueAux p.pool.card true p

def L (n : ℕ) : ℕ := gameLength (startPos n)
```

In addition to token-for-token verification against `FormalConjectures/ErdosProblems/872.lean`, an inductive `rfl`/extensionality bridge audit ([erdos_872_bridge_audit.txt](erdos_872_bridge_audit.txt)) confirmed equality of all 8 symbols and the resulting disproof theorems (`486` audited declarations, `AUDIT_EXIT_CODE=0`).

## Proof Architecture (`Erdos872Solution`)

Because the saturation game is non-monotone (removing a number can shorten Shortener's blocking options and increase game length) and disjoint-cone decompositions suffer from cross-cone divisor blocking ($p_i m$ killing $d \mid m$ in another cone), the formalization controls Shortener's moves directly on the full minimax tree:

1. **Concrete Shortener Strategy Reduction (`Section 2`: `gameValueAux_le_of_strategy`, `L_le_of_strategy`):**
   Given any concrete Shortener move selector `σ : GamePos n → ℕ` that picks a legal move whenever `legalMoves p` is nonempty, if every terminal `σ`-consistent history `hist` satisfies `hist.toFinset.card ≤ B`, then `L n ≤ B`.
2. **Multi-Level Nested Disjoint Multiple-Cone Tree (`Section 3`: `BlockTree`, `blockStrategy`, `gameLength_le_of_blockTree`):**
   A `BlockTree n r` gives `r` nested levels `C : Fin r → Finset ℕ` of cone centers `cone n c = {m * c | 1 ≤ m ≤ n / c}` with pairwise disjoint cones at each level (`disj`) and strict divisibility nesting (`nested`: every `c ∈ C (ℓ + 1)` has a proper divisor `p ∈ C ℓ`). Shortener plays `blockStrategy T`, picking the highest-priority (smallest `ℓ`) available center maximizing `n / c`. Charging every center to the `firstMult` in `cone n c` (which must be an even-indexed Prolonger move if Shortener can move after it) shows remaining cone volume halves across levels up to explicit error terms.
3. **Elementary Smooth–Rough Arithmetic & 13th-Moment Tail Bound (`Section 4`):**
   Builds `smoothPart`, `roughPart`, `primesUpTo`, `primorial`, coprime CRT interval bounds (`card_Icc_coprime_le`, `card_Icc_forall_not_coprime_le`), factorial prime-product bounds (`sum_log_div_prime_le`, `prod_one_sub_inv_prime_Ioc_ge`), and a uniform elementary 13th-moment bound (`momentConst`, `card_Icc_smoothPart_ge_pow_le`, using $e^8 < 2^{13}$) with no analytic number theory or real-exponent `Rankin` fragility.
4. **Inductive Tree Construction & Asymptotic Conclusion (`Sections 5–6`: `exists_level1_blocks`, `exists_blockTree`, `L_o_n`, `erdos_872_part_i_disproof`, `erdos_872_part_ii_disproof`):**
   Constructs `BlockTree n r` covering all but `≤ r * δ * n` elements of `{2, …, n}` with controlled `Mmax / Kmin` telescoping ratios, establishing `L(n) = o(n)`.

## Audit Summary (`-j 1`)

From [erdos_872_audit_output.txt](erdos_872_audit_output.txt):

```text
=== 1. STATIC FORBIDDEN-TOKEN SCAN ===
STATIC_SCAN_OK (0 forbidden tokens)

=== 2. LAKE ENV LEAN -j 1 COMPILE (Erdos872Solution.lean) ===
COMPILE_EXIT_CODE=0

=== 3. AXIOM AUDIT (Lean.collectAxioms) ===
AXIOMS_OK decls=437 allowed=[propext, Classical.choice, Quot.sound]
AUDIT_EXIT_CODE=0
```

From [erdos_872_bridge_audit.txt](erdos_872_bridge_audit.txt) (bridging `Erdos872Solution` to the verbatim `FormalConjectures` specification):

```text
=== 1. STATIC FORBIDDEN-TOKEN SCAN ===
STATIC_SCAN_OK (0 forbidden tokens)

=== 2. LAKE ENV LEAN -j 1 COMPILE (Erdos872FcBridgeCheck.lean) ===
COMPILE_EXIT_CODE=0

=== 3. AXIOM AUDIT (Lean.collectAxioms) ===
AXIOMS_OK decls=486 allowed=[propext, Classical.choice, Quot.sound]
AUDIT_EXIT_CODE=0
```

## Small-`n` Exhaustive Game & Inequality Verification

Prior to formalization, [erdos_872_verify.py](erdos_872_verify.py) verified the analytic inequalities, level-1 disjointness/coverage constructions, and the `BlockTree` minimax charging inequality exhaustively over adversarial plays across test instances (`exit code 0`, `ALL PYTHON VERIFICATIONS PASSED`).

## Repository Contents

- `Erdos872Solution.lean` — Standalone Mathlib-only Lean 4 (`v4.33.1`) formalization (`3,710` lines, `437` audited declarations).
- `run_lean_audit_j1.py` — Single-threaded (`-j 1`) forbidden-token scanner, Lean compiler check, and `Lean.collectAxioms` auditor.
- `erdos_872_audit_output.txt` — Recorded `-j 1` verification output for `Erdos872Solution.lean`.
- `erdos_872_bridge_audit.txt` — Recorded `-j 1` verification output for the verbatim `FormalConjectures` specification bridge check.
- `erdos_872_verify.py` — Small-`n` exhaustive adversarial game-tree & inequality verification script.
- `lean-toolchain` — Pinned to `leanprover/lean4:v4.33.1`.

## Reproduce Locally

Inside a Mathlib workspace pinned to `leanprover/lean4:v4.33.1` (such as `google-deepmind/formal-conjectures`):

```bash
lake env lean Erdos872Solution.lean
```

Or run the Python verification script and single-threaded audit script (adjusting paths in `run_lean_audit_j1.py` to your Mathlib workspace):

```bash
python erdos_872_verify.py
python run_lean_audit_j1.py Erdos872Solution.lean erdos_872_audit_output.txt
```
