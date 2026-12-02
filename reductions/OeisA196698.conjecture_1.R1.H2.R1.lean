import OMAReductions.R_OeisA196698_conjecture_1_R1

-- Reduction OeisA196698.conjecture_1.R1.H2.R1 of step OeisA196698.conjecture_1.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA196698_conjecture_1_R1_H2_R1

private def candidates (n : ℕ) : Finset ℕ :=
  (Finset.range n).biUnion fun k =>
    {3 ^ n + 3 ^ k + 1, 3 ^ n + 3 ^ k - 1,
      3 ^ n - 3 ^ k + 1, 3 ^ n - 3 ^ k - 1}

private def cubeSieve (n : ℕ) : Finset ℕ :=
  (candidates n).filter fun m => 2 ≤ m ∧ m < m.minFac ^ 3

private def semiprimeSurvivors (n : ℕ) : Finset ℕ :=
  (cubeSieve n).filter fun m => (m / m.minFac).Prime

/-- Some candidate survives trial division up to its cube root. -/
def H1 : Prop :=
  ∀ n : ℕ, 14 < n → (cubeSieve n).Nonempty

/-- If the sieve has survivors, semiprimes account for fewer than all of them. -/
def H2 : Prop :=
  ∀ n : ℕ, 14 < n → (cubeSieve n).Nonempty →
    (semiprimeSurvivors n).card < (cubeSieve n).card

private theorem prime_of_cube_sieve {m : ℕ} (hm : 2 ≤ m)
    (hs : m < m.minFac ^ 3) (hnq : ¬(m / m.minFac).Prime) : m.Prime := by
  let p := m.minFac
  let q := m / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hmul : q * p = m := Nat.div_mul_cancel (Nat.minFac_dvd m)
  have hq : ¬q.Prime := hnq
  by_contra hprime
  have hq2 : 2 ≤ q := hp.two_le.trans (Nat.minFac_le_div (by omega) hprime)
  have hqdvd : q ∣ m := ⟨p, hmul.symm⟩
  have hmin : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      ((Nat.minFac_dvd q).trans hqdvd)
  apply (not_le_of_gt hs)
  change p ^ 3 ≤ m
  calc
    p ^ 3 = p ^ 2 * p := by rw [pow_succ]
    _ ≤ q * p :=
      Nat.mul_le_mul_right p
        ((Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hq))
    _ = m := hmul

theorem main : H1 → H2 → OMA.R_OeisA196698_conjecture_1_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨m, hm, hm'⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (h2 n hn (h1 n hn))
  have hSieve : m ∈ candidates n ∧ 2 ≤ m ∧ m < m.minFac ^ 3 :=
    Finset.mem_filter.mp hm
  have hNotSemiprime : ¬(m / m.minFac).Prime := fun hp =>
    hm' (Finset.mem_filter.mpr ⟨hm, hp⟩)
  change 0 < ((candidates n).filter Nat.Prime).card
  exact Finset.card_pos.mpr
    ⟨m, Finset.mem_filter.mpr
      ⟨hSieve.1, prime_of_cube_sieve hSieve.2.1 hSieve.2.2 hNotSemiprime⟩⟩

end OMA.R_OeisA196698_conjecture_1_R1_H2_R1
