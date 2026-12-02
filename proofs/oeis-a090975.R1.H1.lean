import OMAReductions.R_oeis_a090975_R1

/-!
The prime divisors of n! - 1 all exceed n. One such prime bounds the
selected prime from below, so that the latter is coprime to n!.
-/

open OMA.S_oeis_a090975
open OMA.R_oeis_a090975_R1

theorem OMA.solution : OMA.R_oeis_a090975_R1.H1 := by
  intro n hn
  have hfactorial := Nat.lt_factorial_self hn
  obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd (show n.factorial - 1 ≠ 1 by omega)
  have hlarge : n < q := by
    by_contra h
    have hf : q ∣ n.factorial := hq.dvd_factorial.mpr (by omega)
    have hd := Nat.dvd_sub hf hdiv
    rw [show n.factorial - (n.factorial - 1) = 1 by omega] at hd
    exact hq.not_dvd_one hd
  have hqle := Nat.le_of_dvd (show 0 < n.factorial - 1 by omega) hdiv
  have hp := selected_prime n
  have hpgt : n < n.factorial + 1 - a n :=
    lt_of_lt_of_le hlarge (le_selected_prime hq (by omega))
  have hc := hp.coprime_factorial_of_lt hpgt
  cases ha : a n with
  | zero => simp
  | succ k =>
    have hk : k ≤ n.factorial := by omega
    have heq : n.factorial + 1 - a n = n.factorial - k := by omega
    rw [heq] at hc
    simpa using (Nat.coprime_self_sub_left hk).mp hc
