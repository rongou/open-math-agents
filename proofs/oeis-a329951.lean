import OMAStatements.S_oeis_a329951

open OMA.S_oeis_a329951

private theorem admissible (n p ℓ : ℕ) (hp : p.Prime)
    (hpnd : ¬ (p : ℤ) ∣ oddInput n) (hℓ : ℓ.Prime) :
    ∃ t : ℤ, ¬ (ℓ : ℤ) ∣ t * (2 * (p : ℤ) * t - oddInput n) := by
  by_cases hℓ2 : ℓ = 2
  · subst ℓ
    refine ⟨1, ?_⟩
    simp only [mul_one, one_mul, Nat.cast_ofNat, oddInput]
    omega
  have hP := Nat.prime_iff_prime_int.mp hℓ
  have h2 : ¬ (ℓ : ℤ) ∣ 2 := fun h => hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (by exact_mod_cast h))
  by_cases h₁ : (ℓ : ℤ) ∣ 2 * (p : ℤ) - oddInput n
  · refine ⟨2, fun h => ?_⟩
    have h3 : (ℓ : ℤ) ∣ 2 * (p : ℤ) := by
      have := dvd_sub ((hP.dvd_mul.mp h).resolve_left h2) h₁
      ring_nf at this ⊢
      exact this
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp (by exact_mod_cast (hP.dvd_mul.mp h3).resolve_left h2)
    exact hpnd (by simpa using dvd_sub h3 h₁)
  · exact ⟨1, by simpa using h₁⟩

private theorem infinitePrimePairs (hDickson : DicksonConjecture)
    (n p : ℕ) (hp : p.Prime) (hpnd : ¬ (p : ℤ) ∣ oddInput n) :
    Set.Infinite {q : ℕ | q.Prime ∧
      (2 * (p : ℤ) * (q : ℤ) - oddInput n).toNat.Prime} :=
  (hDickson 2 ![1, 2 * (p : ℤ)] ![0, -oddInput n] (by decide)
    (fun i => by fin_cases i <;> simp [hp.pos])
    (fun ℓ hℓ => by simpa [Fin.prod_univ_two, sub_eq_add_neg] using admissible n p ℓ hp hpnd hℓ)).mono
    fun q hq => ⟨by simpa using hq.2 0, by simpa [sub_eq_add_neg] using hq.2 1⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a329951.main := by
  intro hDickson n hn
  refine ⟨infinitePrimePairs hDickson n, ?_⟩
  obtain ⟨p, hpLarge, hp⟩ := Nat.exists_infinite_primes (2 * n + 1)
  have hpnd : ¬ (p : ℤ) ∣ oddInput n := fun hd => by
    have := Int.le_of_dvd (by unfold oddInput; omega) hd
    unfold oddInput at this
    omega
  obtain ⟨q, ⟨hqPrime, hk⟩, hqLarge⟩ := (infinitePrimePairs hDickson n p hp hpnd).exists_gt 2
  have hex : ∃ k, IsCandidate n k := by
    refine ⟨_, hk, p, q, hp, hp.odd_of_ne_two (by omega), hqPrime, hqPrime.odd_of_ne_two (by omega), ?_⟩
    rw [Int.toNat_of_nonneg (Int.lt_toNat.mp hk.pos).le]
    ring
  exact ⟨_, by rw [a, if_pos hn, dif_pos hex]⟩
