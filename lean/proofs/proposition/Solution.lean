-- trureturing-ref: 59b15e96458ae1447a920d26fff4f7e1a93dbf6b
import Target
import D5.S3.Combinatorics.FairDivision.Necklace.NecklaceExactlyOnceCutBound
import Mathlib.Algebra.BigOperators.Fin

open D5.S3.Combinatorics.FairDivision.Necklace
open FairCompletions NecklaceFlipWalk
open scoped BigOperators

private def assignment {n : ℕ} (side : Fin n → Bool) : Assignment n :=
  Finset.univ.filter fun i => side i = true

private theorem mem_assignment {n : ℕ} (side : Fin n → Bool) (i : Fin n) :
    i ∈ assignment side ↔ side i = true := by
  simp [assignment]

private theorem sign_assignment {n : ℕ} (side : Fin n → Bool) (i : Fin n) :
    sign (assignment side) i = side i := by
  cases h : side i <;> simp [sign, mem_assignment, h]

private theorem cutCount_cons_cons (a b : Bool) (rest : List Bool) :
    CutCompletion.cutCount (a :: b :: rest) =
      CutCompletion.cutCount (b :: rest) + (if a ≠ b then 1 else 0) := by
  cases a <;> cases b <;> rfl

private theorem gap_sum {n : ℕ} (side : Fin n → Bool) :
    necklaceFlippingCutCount side =
      ∑ gap : Fin (n - 1),
        if side ⟨gap.val, by omega⟩ ≠ side ⟨gap.val + 1, by omega⟩ then 1 else 0 := by
  symm
  exact Finset.sum_boole _ _

private theorem list_cuts_eq {n : ℕ} (side : Fin n → Bool) :
    CutCompletion.cutCount (List.ofFn side) = necklaceFlippingCutCount side := by
  induction n with
  | zero => simp [necklaceFlippingCutCount, CutCompletion.cutCount]
  | succ n ih =>
    cases n with
    | zero => simp [necklaceFlippingCutCount, List.ofFn_succ, CutCompletion.cutCount]
    | succ n =>
      let tail : Fin (n + 1) → Bool := fun i => side i.succ
      have hlist : List.ofFn side = side 0 :: List.ofFn tail := List.ofFn_succ
      rw [hlist]
      have hhead : List.ofFn tail = tail 0 :: List.ofFn (fun i => tail i.succ) :=
        List.ofFn_succ
      rw [hhead, cutCount_cons_cons, ← hhead, ih tail]
      rw [gap_sum, gap_sum]
      change (∑ gap : Fin n, _) + _ = ∑ gap : Fin (n + 1), _
      rw [Fin.sum_univ_succ, Nat.add_comm]
      rfl

private theorem cuts_assignment {n : ℕ} (side : Fin n → Bool) :
    cuts (assignment side) = necklaceFlippingCutCount side := by
  unfold cuts
  rw [show sign (assignment side) = side from funext (sign_assignment side)]
  exact list_cuts_eq side

private theorem side_at_pair {m : ℕ} (schedule : Fin m × Bool ≃ Fin (2 * m))
    (t : Fin (m + 1)) (s : Fin m) (initial : Bool) :
    necklaceFlippingSide schedule t (schedule (s, initial)) =
      if s.val < t.val then !initial else initial := by
  simp [necklaceFlippingSide]

private theorem schedule_fair {m k : ℕ} (colour : Fin (2 * m) → Fin k)
    (schedule : Fin m × Bool ≃ Fin (2 * m))
    (hcolour : ∀ s, colour (schedule (s, false)) = colour (schedule (s, true)))
    (t : Fin (m + 1)) : Fair colour (assignment (necklaceFlippingSide schedule t)) := by
  intro c
  let partner (i : Fin (2 * m)) := schedule ((schedule.symm i).1, !(schedule.symm i).2)
  have partner_twice (i : Fin (2 * m)) : partner (partner i) = i := by
    simp [partner]
  have partner_colour (i : Fin (2 * m)) : colour (partner i) = colour i := by
    obtain ⟨⟨s, b⟩, rfl⟩ := schedule.surjective i
    cases b
    · simpa [partner] using (hcolour s).symm
    · simpa [partner] using hcolour s
  have partner_side (i : Fin (2 * m)) :
      necklaceFlippingSide schedule t (partner i) = !(necklaceFlippingSide schedule t i) := by
    obtain ⟨⟨s, b⟩, rfl⟩ := schedule.surjective i
    simp only [partner, Equiv.symm_apply_apply, side_at_pair]
    split <;> simp
  have mem_plus (i : Fin (2 * m)) :
      i ∈ plusIn colour c (assignment (necklaceFlippingSide schedule t)) ↔
        colour i = c ∧ necklaceFlippingSide schedule t i = true := by
    simp [plusIn, mem_assignment, and_comm]
  refine Finset.card_bij' (fun i _ => partner i) (fun i _ => partner i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_plus] at hi
    simp [Finset.mem_sdiff, mem_fibre, mem_plus, partner_colour, partner_side, hi.1, hi.2]
  · intro i hi
    simp only [Finset.mem_sdiff, mem_fibre, mem_plus] at hi
    rw [mem_plus, partner_colour, partner_side]
    exact ⟨hi.1, by
      cases h : necklaceFlippingSide schedule t i
      · rfl
      · exact (hi.2 ⟨hi.1, h⟩).elim⟩
  · intro i _
    exact partner_twice i
  · intro i _
    exact partner_twice i

private theorem side_changes_iff {m : ℕ} (schedule : Fin m × Bool ≃ Fin (2 * m))
    (s r : Fin m) (b : Bool) :
    necklaceFlippingSide schedule s.castSucc (schedule (r, b)) ≠
      necklaceFlippingSide schedule s.succ (schedule (r, b)) ↔ r = s := by
  simp only [side_at_pair, Fin.val_castSucc, Fin.val_succ]
  obtain h | h | h := lt_trichotomy r s
  · have h₁ : r.val < s.val := h
    have h₂ : r.val < s.val + 1 := by omega
    simp [h₁, h₂, ne_of_lt h]
  · subst r
    cases b <;> simp
  · have h₁ : ¬ r.val < s.val := by
      have : s.val < r.val := h
      omega
    have h₂ : ¬ r.val < s.val + 1 := by
      have : s.val < r.val := h
      omega
    simp [h₁, h₂, ne_of_gt h]

private theorem schedule_to_claim : wishpool_target_prop → NecklaceExactlyOnceCutBound.claim := by
  intro target m k colour hsurj heven
  obtain ⟨schedule, hcolour, hcuts⟩ := target k m colour hsurj heven
  let row (t : Fin (m + 1)) : Bisection colour (k + 2) :=
    ⟨assignment (necklaceFlippingSide schedule t), schedule_fair colour schedule hcolour t,
      (cuts_assignment _).trans_le (hcuts t)⟩
  have mem_row (t : Fin (m + 1)) (i : Fin (2 * m)) :
      i ∈ (row t).val ↔ necklaceFlippingSide schedule t i = true :=
    mem_assignment _ _
  refine ⟨row, ?_, ?_, ?_⟩
  · apply Subtype.ext
    ext i
    obtain ⟨⟨r, b⟩, rfl⟩ := schedule.surjective i
    change schedule (r, b) ∈ (row (Fin.last m)).val ↔ schedule (r, b) ∈ (row 0).valᶜ
    have hr : r.val < m := r.isLt
    cases b <;> simp [Finset.mem_compl, mem_row, side_at_pair, hr]
  · intro s
    apply (flip_graph_adj_iff _ _).mpr
    refine ⟨schedule (s, true), schedule (s, false), (hcolour s).symm,
      by simp [mem_row, side_at_pair], by simp [mem_row, side_at_pair], ?_⟩
    ext i
    obtain ⟨⟨r, b⟩, rfl⟩ := schedule.surjective i
    by_cases h : r = s
    · subst r
      cases b <;>
        simp [Finset.mem_insert, Finset.mem_erase, mem_row, side_at_pair]
    · have stable := not_ne_iff.mp (mt (side_changes_iff schedule s r b).mp h)
      have hfalse : schedule (r, b) ≠ schedule (s, false) := by simp [h]
      have htrue : schedule (r, b) ≠ schedule (s, true) := by simp [h]
      simp [Finset.mem_insert, Finset.mem_erase, hfalse, htrue, mem_row, stable]
  · intro i
    obtain ⟨⟨r, b⟩, rfl⟩ := schedule.surjective i
    refine ⟨r, ?_, ?_⟩
    · simpa only [row, sign_assignment] using (side_changes_iff schedule r r b).mpr rfl
    · intro s hs
      exact ((side_changes_iff schedule s r b).mp (by simpa only [row, sign_assignment] using hs)).symm

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  fun target => NecklaceExactlyOnceCutBound.result (schedule_to_claim target)
