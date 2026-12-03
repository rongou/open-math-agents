import OMAStatements.S_oeis_a362466

-- Reduction oeis-a362466.R1 of OEIS A362466
-- Credit: @Matrikzin

namespace OMA.R_oeis_a362466_R1

open OMA.S_oeis_a362466

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∃ k : ℕ, k ≤ 4 ∧ HasSignedPrimeSum (2 * m) k

def H2 : Prop :=
  ∀ (len : ℕ), 4 < len → Even len →
    ∀ (signs : Fin len → ℤ), (∀ j, signs j = 1 ∨ signs j = -1) →
    ∀ (target : ℕ), target % 2 = 1 →
      (∑ j : Fin len, signs j * (Nat.nth Nat.Prime j.val : ℤ)) = (target : ℤ) →
      ∃ k : ℕ, k < len ∧ HasSignedPrimeSum target k

lemma hasSignedPrimeSum_zero : HasSignedPrimeSum 0 3 := by
  refine ⟨by omega, 0, fun j => if j.val < 2 then 1 else -1, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs with hj
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [Fin.sum_univ_three]
    simp

lemma nth_prime_odd_of_pos {m : ℕ} (hm : 1 ≤ m) :
    (Nat.nth Nat.Prime m) % 2 = 1 := by
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime m :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at hlt
  have hp : (Nat.nth Nat.Prime m).Prime := Nat.prime_nth_prime m
  rcases hp.eq_two_or_odd with h2 | hodd
  · omega
  · exact hodd

lemma even_sum_of_pos_start {len i : ℕ} (heven : Even len) (hi : 1 ≤ i)
    (signs : Fin len → ℤ) (hsigns : ∀ j, signs j = 1 ∨ signs j = -1) :
    (2 : ℤ) ∣ ∑ j : Fin len, signs j * (Nat.nth Nat.Prime (i + j.val) : ℤ) := by
  have hdvd_diff :
      (2 : ℤ) ∣ ∑ j : Fin len, (signs j * (Nat.nth Nat.Prime (i + j.val) : ℤ) - 1) := by
    apply Finset.dvd_sum
    intro j _
    have hodd : (Nat.nth Nat.Prime (i + j.val)) % 2 = 1 :=
      nth_prime_odd_of_pos (by omega)
    have hoddZ : ((Nat.nth Nat.Prime (i + j.val) : ℤ) - 1) % 2 = 0 := by omega
    rcases hsigns j with hj | hj
    · rw [hj, one_mul]
      exact Int.dvd_of_emod_eq_zero hoddZ
    · rw [hj]
      have hneg : (-1 * (Nat.nth Nat.Prime (i + j.val) : ℤ) - 1) % 2 = 0 := by omega
      exact Int.dvd_of_emod_eq_zero hneg
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hdvd_diff
  rcases heven with ⟨r, rfl⟩
  have hdvd_len : (2 : ℤ) ∣ ((r + r : ℕ) : ℤ) := ⟨(r : ℤ), by push_cast; ring⟩
  have hsum := dvd_add hdvd_diff hdvd_len
  simpa using hsum

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362466.main := by
  intro h1 h2 len hlen heven target hleast
  rcases hleast with ⟨hmem, hlow⟩
  by_cases ht0 : target = 0
  · subst ht0
    have hle : len ≤ 3 := hlow hasSignedPrimeSum_zero
    omega
  · by_cases hpar : target % 2 = 0
    · obtain ⟨m, hm⟩ : 2 ∣ target := Nat.dvd_of_mod_eq_zero hpar
      have hm_pos : 1 ≤ m := by omega
      obtain ⟨k, hk4, hsum_k⟩ := h1 m hm_pos
      rw [← hm] at hsum_k
      have hle : len ≤ k := hlow hsum_k
      omega
    · have hodd : target % 2 = 1 := by omega
      rcases hmem with ⟨_, i, signs, hsigns, hsum⟩
      by_cases hi0 : i = 0
      · subst hi0
        simp only [zero_add] at hsum
        obtain ⟨k, hk_lt, hsum_k⟩ := h2 len hlen heven signs hsigns target hodd hsum
        have hle : len ≤ k := hlow hsum_k
        omega
      · have hdvd : (2 : ℤ) ∣ (target : ℤ) := by
          rw [← hsum]
          exact even_sum_of_pos_start heven (by omega) signs hsigns
        have hdvdN : 2 ∣ target := Int.ofNat_dvd.mp hdvd
        have : target % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvdN
        omega

end OMA.R_oeis_a362466_R1
