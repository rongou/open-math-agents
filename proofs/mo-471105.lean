import OMAStatements.S_mo_471105
import Mathlib.Tactic.Linarith

namespace OMA_Helpers

section PadicUncountable

variable (p : ℕ) [hp : Fact p.Prime]

private def partialSum (b : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (if b k then (1 : ℤ) else 0) * (p : ℤ) ^ k

omit hp in
private lemma partialSum_sub (b : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    ∃ z : ℤ, partialSum p b n - partialSum p b m = (p : ℤ) ^ m * z := by
  refine ⟨∑ k ∈ Finset.Ico m n, (if b k then (1 : ℤ) else 0) * (p : ℤ) ^ (k - m), ?_⟩
  rw [partialSum, partialSum, ← Finset.sum_Ico_eq_sub _ hmn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
  calc
    (if b k then (1 : ℤ) else 0) * (p : ℤ) ^ k
        = (if b k then (1 : ℤ) else 0) * ((p : ℤ) ^ m * (p : ℤ) ^ (k - m)) := by
          rw [← pow_add, Nat.add_sub_of_le hmk]
    _ = (p : ℤ) ^ m * ((if b k then (1 : ℤ) else 0) * (p : ℤ) ^ (k - m)) := by ring

private lemma padicNorm_pow (x : ℚ) : ∀ n : ℕ, padicNorm p (x ^ n) = (padicNorm p x) ^ n
  | 0 => by simp [padicNorm.one]
  | n + 1 => by rw [pow_succ, pow_succ, padicNorm.mul, padicNorm_pow x n]

private lemma isCauSeq_partialSum (b : ℕ → Bool) :
    IsCauSeq (padicNorm p) (fun n => (partialSum p b n : ℚ)) := by
  intro ε hε
  have hp2 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp2)
  refine ⟨N, fun n hn => ?_⟩
  rcases partialSum_sub p b hn with ⟨z, hz⟩
  have hcast : (partialSum p b n : ℚ) - (partialSum p b N : ℚ) = (p : ℚ) ^ N * (z : ℚ) := by
    exact_mod_cast hz
  rw [hcast, padicNorm.mul, padicNorm_pow, padicNorm.padicNorm_p_of_prime]
  calc
    (p : ℚ)⁻¹ ^ N * padicNorm p (z : ℚ)
        ≤ (p : ℚ)⁻¹ ^ N * 1 := by
          gcongr
          exact padicNorm.of_int z
    _ = (p : ℚ)⁻¹ ^ N := mul_one _
    _ < ε := hN

private def padicSeqOfBool (b : ℕ → Bool) : PadicSeq p :=
  ⟨fun n => (partialSum p b n : ℚ), isCauSeq_partialSum p b⟩

private def padicOfBool (b : ℕ → Bool) : ℚ_[p] :=
  ⟦padicSeqOfBool p b⟧

private lemma padicOfBool_injective : Function.Injective (padicOfBool p) := by
  intro b₁ b₂ heq
  by_contra hne
  have hex : ∃ k, b₁ k ≠ b₂ k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  classical
  let k := Nat.find hex
  have hk_ne : b₁ k ≠ b₂ k := Nat.find_spec hex
  have hk_lt : ∀ j < k, b₁ j = b₂ j := fun j hj =>
    by_contra fun h => Nat.find_min hex hj h
  have hlim : CauSeq.LimZero (padicSeqOfBool p b₁ - padicSeqOfBool p b₂) :=
    Quotient.exact heq
  have hppos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hε : (0 : ℚ) < (p : ℚ)⁻¹ ^ k := pow_pos (inv_pos.mpr hppos) k
  rcases hlim ((p : ℚ)⁻¹ ^ k) hε with ⟨N, hN⟩
  let n := max N (k + 1)
  have hnN : N ≤ n := le_max_left _ _
  have hnk : k + 1 ≤ n := le_max_right _ _
  have hsmall : padicNorm p ((partialSum p b₁ n : ℚ) - (partialSum p b₂ n : ℚ)) < (p : ℚ)⁻¹ ^ k :=
    hN n hnN
  have hprefix : partialSum p b₁ k = partialSum p b₂ k := by
    simp only [partialSum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hk_lt j (Finset.mem_range.mp hj)]
  rcases partialSum_sub p b₁ hnk with ⟨z₁, hz₁⟩
  rcases partialSum_sub p b₂ hnk with ⟨z₂, hz₂⟩
  have hstep1 : partialSum p b₁ (k + 1) = partialSum p b₁ k + (if b₁ k then (1 : ℤ) else 0) * (p : ℤ) ^ k := by
    simp [partialSum, Finset.sum_range_succ]
  have hstep2 : partialSum p b₂ (k + 1) = partialSum p b₂ k + (if b₂ k then (1 : ℤ) else 0) * (p : ℤ) ^ k := by
    simp [partialSum, Finset.sum_range_succ]
  let d : ℤ := (if b₁ k then 1 else 0) - (if b₂ k then 1 else 0)
  have hdiff_int : partialSum p b₁ n - partialSum p b₂ n = (p : ℤ) ^ k * (d + (p : ℤ) * (z₁ - z₂)) := by
    have h1 : partialSum p b₁ n = partialSum p b₁ (k + 1) + (p : ℤ) ^ (k + 1) * z₁ := by linarith
    have h2 : partialSum p b₂ n = partialSum p b₂ (k + 1) + (p : ℤ) ^ (k + 1) * z₂ := by linarith
    rw [h1, h2, hstep1, hstep2, hprefix]
    simp only [d, pow_succ]
    ring
  have hd_abs : d = 1 ∨ d = -1 := by
    cases h1 : b₁ k <;> cases h2 : b₂ k
    · exact (hk_ne (h1.trans h2.symm)).elim
    · right; simp [d, h1, h2]
    · left; simp [d, h1, h2]
    · exact (hk_ne (h1.trans h2.symm)).elim
  have hndvd : ¬ ((p : ℤ) ∣ d + (p : ℤ) * (z₁ - z₂)) := by
    intro hdvd
    have hdvd_d : (p : ℤ) ∣ d := by
      have := dvd_sub hdvd (dvd_mul_right (p : ℤ) (z₁ - z₂))
      simpa using this
    rcases hd_abs with h1 | h1
    · rw [h1] at hdvd_d
      exact hp.out.not_dvd_one (Int.ofNat_dvd.mp hdvd_d)
    · rw [h1] at hdvd_d
      have : (p : ℤ) ∣ (1 : ℤ) := by simpa using dvd_neg.mp hdvd_d
      exact hp.out.not_dvd_one (Int.ofNat_dvd.mp this)
  have hnorm_unit : padicNorm p ((d + (p : ℤ) * (z₁ - z₂) : ℤ) : ℚ) = 1 :=
    (padicNorm.int_eq_one_iff (p := p) (d + (p : ℤ) * (z₁ - z₂))).mpr hndvd
  have hcast : (partialSum p b₁ n : ℚ) - (partialSum p b₂ n : ℚ) =
      (p : ℚ) ^ k * ((d + (p : ℤ) * (z₁ - z₂) : ℤ) : ℚ) := by
    exact_mod_cast hdiff_int
  rw [hcast, padicNorm.mul, padicNorm_pow, padicNorm.padicNorm_p_of_prime, hnorm_unit, mul_one] at hsmall
  exact lt_irrefl _ hsmall

end PadicUncountable

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471105.main) := by
  rintro ⟨p, hp, g, hg⟩
  classical
  let b : ℕ → Bool := fun n =>
    if h : ∃ b' : ℕ → Bool, OMA_Helpers.padicOfBool p b' = g n then
      !(Classical.choose h n)
    else
      false
  rcases hg (OMA_Helpers.padicOfBool p b) with ⟨n, hn⟩
  have hex : ∃ b' : ℕ → Bool, OMA_Helpers.padicOfBool p b' = g n := ⟨b, hn.symm⟩
  have hchoose : Classical.choose hex = b :=
    OMA_Helpers.padicOfBool_injective p ((Classical.choose_spec hex).trans hn)
  have hbn : b n = !(b n) := by
    conv_lhs => dsimp only [b]
    rw [dif_pos hex, hchoose]
  cases h : b n <;> simp [h] at hbn
