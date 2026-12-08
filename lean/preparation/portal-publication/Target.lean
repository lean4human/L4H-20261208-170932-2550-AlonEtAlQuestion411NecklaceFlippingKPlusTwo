import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-- The side of a bead after `t` exchanges in the ordered matching. -/
def necklaceFlippingSide {m : ℕ} (schedule : Fin m × Bool ≃ Fin (2 * m))
    (t : Fin (m + 1)) (bead : Fin (2 * m)) : Bool :=
  let (step, initialSide) := schedule.symm bead
  if step.val < t.val then !initialSide else initialSide

/-- Count changes of side between consecutive beads of the open necklace. -/
def necklaceFlippingCutCount {n : ℕ} (side : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun gap : Fin (n - 1) =>
    side ⟨gap.val, by omega⟩ ≠ side ⟨gap.val + 1, by omega⟩).card

/-- Alon–Grabarz–Grytczuk–Więcławska, Question 4.11, first question. -/
def wishpool_target_prop : Prop :=
  ∀ (k m : ℕ) (colour : Fin (2 * m) → Fin k),
    Function.Surjective colour →
    (∀ c : Fin k, Even ((Finset.univ.filter fun bead => colour bead = c).card)) →
    ∃ schedule : Fin m × Bool ≃ Fin (2 * m),
      (∀ step : Fin m, colour (schedule (step, false)) = colour (schedule (step, true))) ∧
      ∀ t : Fin (m + 1), necklaceFlippingCutCount (necklaceFlippingSide schedule t) ≤ k + 2
