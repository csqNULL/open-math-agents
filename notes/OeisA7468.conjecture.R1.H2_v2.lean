import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Finite certificate for rows 101 through 200 of OEIS A007468.
The row formula at the end is the defining expression of OeisA7468.a at the
pinned formal-conjectures revision 9097e2f90e66. Nat.nth uses index zero for 2.
The integer cutoffs below are certificate inputs. The kernel checks their
counts and recomputes the sums directly from the primality test.

The factorial gcd test follows the accepted proof of the preceding finite
range in proofs/OeisA7468.conjecture.R1.H1.lean. For this range the cutoff is
501 squared, so every composite has a prime divisor at most 500. Integer-window
counts and prefix sums then certify each row. See https://oeis.org/A007468.
-/

namespace A007468Windows

private def wheel : ℕ := 1220136825991110068701238785423046926253574342803192842192413588385845373153881997605496447502203281863013616477148203584163378722078177200480785205159329285477907571939330603772960859086270429174547882424912726344305670173270769461062802310452644218878789465754777149863494367781037644274033827365397471386477878495438489595537537990423241061271326984327745715546309977202781014561081188373709531016356324432987029563896628911658974769572087926928871281780070265174507768410719624390394322536422605234945850129918571501248706961568141625359056693423813008856249246891564126775654481886506593847951775360894005745238940335798476363944905313062323749066445048824665075946735862074637925184200459369692981022263971952597190945217823331756934581508552332820762820023402626907898342451712006207714640979456116127629145951237229913340169552363850942885592018727433795173014586357570828355780158735432768888680120399882384702151467605445407663535984174430480128938313896881639487469658817504506926365338175055478128640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem wheel_eq : wheel = Nat.factorial 500 := by decide +kernel

private def testPrime (x : ℕ) : Bool :=
  if x ≤ 500 then decide x.Prime else x.gcd wheel == 1

private theorem testPrime_iff {x : ℕ} (hx : x < 251001) :
    testPrime x = true ↔ x.Prime := by
  by_cases hs : x ≤ 500
  · simp [testPrime, hs]
  · rw [testPrime, if_neg hs, beq_iff_eq, wheel_eq]
    change x.Coprime (Nat.factorial 500) ↔ x.Prime
    rw [Nat.coprime_factorial_iff (by omega : x ≠ 1)]
    constructor
    · intro h
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (n := x) (by omega) hnp
      have hb : 501 ≤ x.minFac := by omega
      have hmul := Nat.mul_le_mul hb hb
      rw [pow_two] at hsq
      omega
    · intro hp
      rw [hp.minFac_eq]
      omega

private def addCandidate (x : ℕ) : ℕ × ℕ → ℕ × ℕ
  | (count, total) =>
    if testPrime x then (count + 1, total + x) else (count, total)

/-- Number and sum of the primes in the half-open interval [a, a + len). -/
private def scan (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 => addCandidate (a + k) (scan a k)

private noncomputable def primePrefix (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, Nat.nth Nat.Prime i

private theorem primePrefix_succ (k : ℕ) :
    primePrefix (k + 1) = primePrefix k + Nat.nth Nat.Prime k :=
  Finset.sum_range_succ _ _

private theorem scan_spec (a len : ℕ) (hlim : a + len ≤ 251001) :
    Nat.count Nat.Prime (a + len) = Nat.count Nat.Prime a + (scan a len).1 ∧
    primePrefix (Nat.count Nat.Prime (a + len)) =
      primePrefix (Nat.count Nat.Prime a) + (scan a len).2 := by
  induction len with
  | zero => simp [scan]
  | succ k ih =>
    obtain ⟨hc, hs⟩ := ih (by omega)
    cases hpairs : scan a k with
    | mk c s =>
      rw [hpairs] at hc hs
      change Nat.count Nat.Prime (a + k) = Nat.count Nat.Prime a + c at hc
      change primePrefix (Nat.count Nat.Prime (a + k)) =
        primePrefix (Nat.count Nat.Prime a) + s at hs
      have hlim' : a + k < 251001 := by omega
      by_cases hp : (a + k).Prime
      · have ht := (testPrime_iff hlim').mpr hp
        have hcount : Nat.count Nat.Prime (a + (k + 1)) = Nat.count Nat.Prime (a + k) + 1 := by
          rw [← Nat.add_assoc, Nat.count_succ]
          simp [hp]
        simp only [scan, hpairs, addCandidate, ht, if_true, hcount, primePrefix_succ]
        constructor
        · omega
        · rw [Nat.nth_count hp, hs, Nat.add_assoc]
      · have ht : testPrime (a + k) = false := by
          cases h : testPrime (a + k) with
          | false => rfl
          | true => exact (hp ((testPrime_iff hlim').mp h)).elim
        have hcount : Nat.count Nat.Prime (a + (k + 1)) = Nat.count Nat.Prime (a + k) := by
          rw [← Nat.add_assoc, Nat.count_succ]
          simp [hp]
        simpa [scan, hpairs, addCandidate, ht, hcount] using And.intro hc hs

/-- Sum the counts in short windows to keep closed kernel evaluations small. -/
private def countChunks : ℕ → ℕ
  | 0 => 0
  | j + 1 => countChunks j + (scan (j * 512) 512).1

private theorem countChunks_spec (j : ℕ) (hlim : j * 512 ≤ 251001) :
    Nat.count Nat.Prime (j * 512) = countChunks j := by
  induction j with
  | zero => simp [countChunks]
  | succ j ih =>
    rw [Nat.succ_mul] at hlim ⊢
    have hprev : j * 512 ≤ 251001 := Nat.le_trans (Nat.le_add_right _ _) hlim
    change Nat.count Nat.Prime (j * 512 + 512) = countChunks j + (scan (j * 512) 512).1
    exact (scan_spec (j * 512) 512 hlim).1.trans
      (congrArg (fun c => c + (scan (j * 512) 512).1) (ih hprev))

private def cutoffs : List ℕ := [
    49139, 50159, 51349, 52453, 53597, 54709, 55889, 56983, 58147, 59333, 60601, 61819,
    63113, 64333, 65633, 66947, 68171, 69557, 70919, 72139, 73547, 74861, 76249, 77611,
    79087, 80471, 81839, 83257, 84731, 86257, 87691, 89273, 90703, 92269, 93719, 95233,
    96779, 98453, 99991, 101603, 103231, 104851, 106537, 108223, 109849, 111623, 113227, 115079,
    116803, 118543, 120293, 122021, 123733, 125591, 127447, 129187, 131023, 132887, 134837, 136547,
    138451, 140407, 142211, 144311, 146273, 148279, 150151, 152041, 154081, 156109, 158209, 160253,
    162419, 164419, 166667, 168869, 170881, 172999, 175277, 177337, 179479, 181759, 183907, 186007,
    188299, 190543, 192757, 195053, 197347, 199673, 201973, 204431, 206783, 209039, 211271, 213821,
    216263, 218723, 221077, 223469, 225961]

private def cutoff (i : ℕ) := cutoffs.getD i 0
private def firstIndex (n : ℕ) := n * (n - 1) / 2
private def stats (i : ℕ) := scan (cutoff i) (cutoff (i + 1) - cutoff i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem start_count : Nat.count Nat.Prime (cutoff 0) = firstIndex 101 := by
  change Nat.count Nat.Prime (95 * 512 + 499) = 5050
  rw [(scan_spec (95 * 512) 499 (by decide)).1, countChunks_spec 95 (by decide)]
  decide +kernel

private def check (i : ℕ) : Bool :=
  match stats i with
  | (c, s) => decide (cutoff i ≤ cutoff (i+1) ∧ cutoff (i+1) ≤ 251001 ∧
      c = 101+i ∧ s.sqrt * s.sqrt ≠ s)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem checked : (List.range 100).all check = true := by decide +kernel

private theorem bounds (i : ℕ) (hi : i < 100) :
    cutoff i ≤ cutoff (i+1) ∧ cutoff (i+1) ≤ 251001 ∧
    (stats i).1 = 101+i ∧ (stats i).2.sqrt * (stats i).2.sqrt ≠ (stats i).2 := by
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  cases he : stats i with
  | mk c s =>
    simpa [check, he] using h

private theorem firstIndex_succ (n : ℕ) :
    firstIndex (n+1) = firstIndex n + n := by
  cases n with
  | zero => decide
  | succ k =>
    simp only [firstIndex, Nat.add_sub_cancel, Nat.add_mul,
      Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

private theorem window_spec (i : ℕ) (hi : i < 100) :
    Nat.count Nat.Prime (cutoff (i+1)) = Nat.count Nat.Prime (cutoff i) + (101+i) ∧
    primePrefix (Nat.count Nat.Prime (cutoff (i+1))) =
      primePrefix (Nat.count Nat.Prime (cutoff i)) + (stats i).2 := by
  obtain ⟨hle, hbound, hc, _⟩ := bounds i hi
  have hend : cutoff i + (cutoff (i+1) - cutoff i) = cutoff (i+1) := by omega
  have spec := scan_spec (cutoff i) (cutoff (i+1) - cutoff i) (by omega)
  rw [hend] at spec
  exact ⟨spec.1.trans (congrArg (Nat.count Nat.Prime (cutoff i) + ·) hc), spec.2⟩

private theorem count_at (i : ℕ) (hi : i ≤ 100) :
    Nat.count Nat.Prime (cutoff i) = firstIndex (101+i) := by
  induction i with
  | zero => exact start_count
  | succ i ih =>
    rw [(window_spec i (by omega)).1, ih (by omega)]
    exact (firstIndex_succ (101+i)).symm

/-- Every canonical prime row with index from 101 through 200 is nonsquare. -/
theorem verified_rows (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 200) :
    ¬ IsSquare (∑ i ∈ Finset.range n, Nat.nth Nat.Prime (n * (n-1)/2 + i)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hlo
  have hi : i < 100 := by omega
  obtain ⟨hc, hs⟩ := window_spec i hi
  rw [hc, count_at i (by omega)] at hs
  unfold primePrefix at hs
  rw [Finset.sum_range_add] at hs
  have hrow := Nat.add_left_cancel hs
  unfold firstIndex at hrow
  have hne := (bounds i hi).2.2.2
  intro hsq
  rw [hrow] at hsq
  obtain ⟨x, hx⟩ := hsq
  rw [hx, Nat.sqrt_eq] at hne
  exact hne rfl

end A007468Windows

#print axioms A007468Windows.verified_rows
