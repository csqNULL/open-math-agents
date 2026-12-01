import OMAReductions.R_oeis_a275815_R1

-- Reduction oeis-a275815.R1.H2.R1 of step oeis-a275815.R1.H2
-- Credit: @csqNULL

namespace OMA.R_oeis_a275815_R1_H2_R1

open OMA.S_oeis_a275815

/-- A finite certificate on the 36-square board. The weights may depend on a short branch
of occupancy decisions. At scale `D`, a strict deficit above `159 * D` suffices. -/
def H1 : Prop := by
  classical
  exact ∀ s : Finset (Square 6), ∃ (D : ℕ) (w : Square 6 → ℤ × ℤ → ℕ),
    0 < D ∧ (∀ p, ∀ v ∈ rays, w p v ≤ D) ∧
    159 * D + (∑ q ∈ s, ∑ p : Square 6, ∑ v ∈ rays,
      if p = q ∨ canArrive {q} p v then w p v else 0) <
    (∑ p : Square 6, ∑ v ∈ rays, w p v) + s.card * (8 * D)

/-- Weighted ray counting for arbitrary weights between zero and the scale. A prefix consists
of its destination and the squares on the ray from there to the edge. A queen on the prefix
can absorb its weight. If the prefix is empty, that direction supplies no move. -/
def H2 : Prop := by
  classical
  exact ∀ (n : ℕ) (s : Finset (Square n)) (D : ℕ) (w : Square n → ℤ × ℤ → ℕ),
    (∀ p, ∀ v ∈ rays, w p v ≤ D) →
    D * moves s + (∑ p : Square n, ∑ v ∈ rays, w p v) + s.card * (8 * D) ≤
    D * (8 * n ^ 2) + ∑ q ∈ s, ∑ p : Square n, ∑ v ∈ rays,
      if p = q ∨ canArrive {q} p v then w p v else 0

/-- Geometric certificate independent of the placement of the queens. The boundary has
`4 * (n - 1)` squares. Prefixes of length at most four suffice, with scale two at n = 7. -/
def H3 : Prop := by
  classical
  exact ∀ n : ℕ, 7 ≤ n → ∃ (D : ℕ) (w : Square n → ℤ × ℤ → ℕ),
    0 < D ∧ (∀ p, ∀ v ∈ rays, w p v ≤ D) ∧
    (∀ q : Square n, (∑ p : Square n, ∑ v ∈ rays,
      if p = q ∨ canArrive {q} p v then w p v else 0) ≤ 8 * D) ∧
    D * (32 * (n - 1)) ≤ ∑ p : Square n, ∑ v ∈ rays, w p v

theorem main : H1 → H2 → H3 → OMA.R_oeis_a275815_R1.H2 := by
  classical
  intro h6 hdual hcert n hn m hm
  obtain ⟨s, rfl⟩ := hm
  rcases hn.eq_or_lt with rfl | hn
  · obtain ⟨D, w, hD, hw, hstrict⟩ := h6 s
    have h := hdual 6 s D w hw
    have harea : 8 * (6 : ℕ) ^ 2 = 288 := by decide
    rw [harea] at h
    have hlt : D * moves s < D * 129 := by omega
    have hm := (Nat.mul_lt_mul_left hD).mp hlt
    change moves s ≤ 128
    omega
  · obtain ⟨D, w, hD, hw, hload, htotal⟩ := hcert n hn
    have h := hdual n s D w hw
    have hq := Finset.sum_le_sum (s := s) (fun q _ => hload q)
    simp only [Finset.sum_const, nsmul_eq_mul] at hq
    have bound : D * moves s + D * (32 * (n - 1)) ≤ D * (8 * n ^ 2) := by omega
    have area : 8 * n ^ 2 = 8 * (n - 2) ^ 2 + 32 * (n - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
      rw [show 2 + k - 2 = k by omega, show 2 + k - 1 = k + 1 by omega]
      ring
    rw [area, Nat.mul_add] at bound
    exact (Nat.mul_le_mul_left_iff hD).mp (Nat.le_of_add_le_add_right bound)

end OMA.R_oeis_a275815_R1_H2_R1
