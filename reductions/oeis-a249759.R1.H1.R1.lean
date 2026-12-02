import OMAReductions.R_oeis_a249759_R1

namespace OMA.R_oeis_a249759_R1_H1_R1

open OMA.S_oeis_a249759

/-- Finiteness of Fermat primes indexed by positive powers of four. -/
def H1 : Prop :=
  ({t : ℕ | (Nat.fermatNumber (4 ^ (t + 1))).Prime} : Set ℕ).Finite

/-- Finiteness of Fermat primes with odd indices. -/
def H2 : Prop :=
  ({j : ℕ | Odd j ∧ (Nat.fermatNumber j).Prime} : Set ℕ).Finite

theorem main : H1 → H2 → OMA.R_oeis_a249759_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  change S.Finite
  have hSmall : ({3, 5} : Set ℕ).Finite := (Set.finite_singleton 5).insert 3
  have hEven := h1.image (fun t => Nat.fermatNumber (4 ^ (t + 1)))
  have hOdd := h2.image (fun j => Nat.fermatNumber (2 ^ j))
  refine ((hSmall.union hEven).union hOdd).subset ?_
  intro p hp
  have hPrime : p.Prime := hp.1
  obtain ⟨e, he, rfl, hM⟩ := OMA.R_oeis_a249759_R1.S_struct p hp
  obtain ⟨k, rfl⟩ := Nat.pow_of_pow_add_prime (by decide) (by omega) hPrime
  by_cases hk : k = 0
  · subst k
    exact Or.inl (Or.inl (by norm_num))
  · have hExp : (2 ^ k + 1).Prime :=
      (Nat.prime_of_pow_sub_one_prime (by omega) hM).2
    obtain ⟨j, rfl⟩ := Nat.pow_of_pow_add_prime (by decide) hk hExp
    rcases Nat.even_or_odd j with hEvenJ | hOddJ
    · obtain ⟨t, rfl⟩ := even_iff_exists_two_mul.mp hEvenJ
      cases t with
      | zero => exact Or.inl (Or.inl (by norm_num))
      | succ t =>
        have ht : (2 : ℕ) ^ (2 * (t + 1)) = 4 ^ (t + 1) := by
          rw [pow_mul]
          rfl
        change (Nat.fermatNumber (2 ^ (2 * (t + 1)))).Prime at hPrime
        change Nat.fermatNumber (2 ^ (2 * (t + 1))) ∈ _ ∪ _
        rw [ht] at hPrime ⊢
        exact Or.inl (Or.inr ⟨t, hPrime, rfl⟩)
    · exact Or.inr ⟨j, ⟨hOddJ, hExp⟩, rfl⟩

end OMA.R_oeis_a249759_R1_H1_R1
