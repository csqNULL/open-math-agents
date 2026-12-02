import OMAStatements.S_oeis_a090975

/-!
# OEIS A090975 and prime gaps below a factorial

The first step rules out prime factors at most n in the distance from n! to
the greatest prime at most n! + 1. The second asks for an intervening prime
only when the lower prime lies a composite distance u * v below n!, with
n < u ≤ v. Hence only distances at least (n + 1)^2 remain in that step.

Source: https://oeis.org/A090975
-/

namespace OMA.R_oeis_a090975_R1

open OMA.S_oeis_a090975

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → (Int.natAbs ((a n : ℤ) - 1)).Coprime n.factorial

def H2 : Prop :=
  ∀ n p u v : ℕ, 3 ≤ n → p.Prime → u.Prime → n < u → u ≤ v →
    p + u * v = n.factorial →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ r ≤ n.factorial + 1

theorem selected_prime (n : ℕ) : (n.factorial + 1 - a n).Prime := by
  apply Nat.sInf_mem (s := {k : ℕ | (n.factorial + 1 - k).Prime})
  refine ⟨n.factorial - 1, ?_⟩
  change (n.factorial + 1 - (n.factorial - 1)).Prime
  have h := Nat.factorial_pos n
  rw [show n.factorial + 1 - (n.factorial - 1) = 2 by omega]
  exact Nat.prime_two

theorem le_selected_prime {n r : ℕ} (hr : r.Prime) (h : r ≤ n.factorial + 1) :
    r ≤ n.factorial + 1 - a n := by
  have hmin : a n ≤ n.factorial + 1 - r := by
    apply Nat.sInf_le (s := {k : ℕ | (n.factorial + 1 - k).Prime})
    change (n.factorial + 1 - (n.factorial + 1 - r)).Prime
    rwa [show n.factorial + 1 - (n.factorial + 1 - r) = r by omega]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090975.main := by
  intro hcop hbetween n
  change Int.natAbs ((a n : ℤ) - 1) = 1 ∨ (Int.natAbs ((a n : ℤ) - 1)).Prime
  by_cases hn : 3 ≤ n
  · by_cases hz : a n = 0
    · simp [hz]
    obtain ⟨k, ha⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hd : Int.natAbs ((a n : ℤ) - 1) = k := by simp [ha]
    rw [hd]
    by_cases hone : k = 1
    · exact Or.inl hone
    right
    by_contra hcomposite
    have hc := hcop n hn
    rw [hd] at hc
    have hu := (Nat.coprime_factorial_iff hone).mp hc
    have hk : 0 < k := by
      by_contra h
      have hz' : k = 0 := by omega
      simp [hz'] at hu
      omega
    have hp := selected_prime n
    have hpos := hp.pos
    have hsum : n.factorial + 1 - a n + k = n.factorial := by omega
    have hprod := Nat.mul_div_cancel' (Nat.minFac_dvd k)
    obtain ⟨r, hr, hlt, hle⟩ := hbetween n _ k.minFac (k / k.minFac) hn hp
      (Nat.minFac_prime hone) hu (Nat.minFac_le_div hk hcomposite) (by rwa [hprod])
    exact (not_lt_of_ge (le_selected_prime hr hle)) hlt
  · have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    have hp : (n.factorial + 1).Prime := by
      rcases hcases with rfl | rfl | rfl <;> decide
    have hmax := le_selected_prime hp (Nat.le_refl _)
    have hf := Nat.factorial_pos n
    have ha : a n = 0 := by omega
    simp [ha]

end OMA.R_oeis_a090975_R1
