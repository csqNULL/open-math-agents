import OMAStatements.S_oeis_a290650
import Mathlib.Order.WellFounded

open OMA.S_oeis_a290650

-- At a least term of the tail starting at b, halving is impossible.
-- The next term is therefore multiplied by an index greater than b.
theorem OMA.solution : type_of% @OMA.S_oeis_a290650.main := by
  have pos (n) : 0 < term n := by
    induction n with
    | zero => decide
    | succ i ih =>
      rw [term]
      split <;> grind
  intro b
  let f (i : ℕ) := term (b + i)
  let k := Function.argmin f
  have h : term (b + k) ≤ term (b + k + 1) := Function.argmin_le f (k + 1)
  have hp := pos (b + k)
  have := Nat.le_mul_of_pos_left (b + k + 2) hp
  refine ⟨b + k + 1, ?_⟩
  rw [term] at h ⊢
  split <;> grind
