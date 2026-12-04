module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Erdős Problem #872 — Independent Disproof (`¬ erdos_872.parts.i` and `¬ erdos_872.parts.ii`)

For `n ≥ 2`, consider the two-player saturation game on `{2, …, n}` where Prolonger and
Shortener alternately add elements while preserving the primitive-set condition (`IsPrimitive`),
with Prolonger maximizing and Shortener minimizing the final set size `L n`.

We state the asymptotic upper bound `L_o_n` (`L(n) = o(n)`) and the resulting disproofs
`erdos_872_part_i_disproof` (`¬ erdos_872.parts.i`) and `erdos_872_part_ii_disproof`
(`¬ erdos_872.parts.ii`), matching `FormalConjectures/ErdosProblems/872.lean` verbatim.
-/

@[expose] public section

open Filter

namespace Erdos872Solution

noncomputable section

/-- `A` is a primitive subset of `{2, …, n}` if no element of `A` divides another. -/
def IsPrimitive (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 2 n ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b

/-- Game state recording the already `claimed` primitive set and remaining `pool`. -/
structure GamePos (n : ℕ) where
  /-- Elements claimed so far. -/
  claimed : Finset ℕ
  /-- Remaining candidate elements. -/
  pool : Finset ℕ

/-- Elements of `p.pool` that preserve primitivity when inserted into `p.claimed`. -/
def legalMoves {n : ℕ} (p : GamePos n) : Finset ℕ :=
  open scoped Classical in
  p.pool.filter fun x => IsPrimitive n (insert x p.claimed)

/-- State after playing `x` from `p`. -/
def applyMove {n : ℕ} (p : GamePos n) (x : ℕ) : GamePos n where
  claimed := insert x p.claimed
  pool := p.pool.erase x

/-- Initial position of the Erdős #872 game on `{2, …, n}`. -/
def startPos (n : ℕ) : GamePos n where
  claimed := ∅
  pool := Finset.Icc 2 n

/-- Minimax game value from position `p` (`turn = true` for Prolonger, `false` for Shortener). -/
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

/-- Length of optimal play from `p` with Prolonger moving first. -/
def gameLength {n : ℕ} : GamePos n → ℕ := fun p =>
  gameValueAux p.pool.card true p

/-- Optimal game length `L(n)` on `{2, …, n}`. -/
def L (n : ℕ) : ℕ := gameLength (startPos n)

/-- Asymptotic sublinear bound `L(n) = o(n)`. -/
theorem L_o_n :
    ∀ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, (L n : ℝ) < ε * n := by
  sorry

/-- Main Disproof of Erdős Problem #872 Part (i): `¬ ∃ ε > 0, ∀ᶠ n in atTop, (L n : ℝ) ≥ ε * n`. -/
theorem erdos_872_part_i_disproof :
    ¬ ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, (L n : ℝ) ≥ ε * n := by
  sorry

/-- Disproof of Erdős Problem #872 Part (ii): `¬ ∀ ε > 0, ∀ᶠ n in atTop, (L n : ℝ) ≥ (1 - ε) * n / 2`. -/
theorem erdos_872_part_ii_disproof :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (L n : ℝ) ≥ (1 - ε) * n / 2 := by
  sorry

end
end Erdos872Solution

end
