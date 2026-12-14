/-
Proof of step H1 of reduction R1 for MathOverflow 60684:
Wolstenholme-threshold prime numerator divisor for periodic weights with a coprime reflection axis.
Credit: @bigdegenenergy
-/
import OMAReductions.R_mo_60684_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

private def DenomNotDvd (p : ℕ) (x : ℚ) : Prop :=
  ∃ (A : ℤ) (B : ℕ), ¬ p ∣ B ∧ (B : ℚ) * x = (A : ℚ)

private lemma denomNotDvd_zero {p : ℕ} (hp : p.Prime) : DenomNotDvd p 0 :=
  ⟨0, 1, hp.not_dvd_one, by simp⟩

private lemma denomNotDvd_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : DenomNotDvd p x) (hy : DenomNotDvd p y) : DenomNotDvd p (x + y) := by
  rcases hx with ⟨A₁, B₁, hB₁, hx⟩
  rcases hy with ⟨A₂, B₂, hB₂, hy⟩
  refine ⟨(B₂ : ℤ) * A₁ + (B₁ : ℤ) * A₂, B₁ * B₂, ?_, ?_⟩
  · intro hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact hB₁ h
    · exact hB₂ h
  · push_cast
    calc
      (B₁ : ℚ) * (B₂ : ℚ) * (x + y)
          = (B₂ : ℚ) * ((B₁ : ℚ) * x) + (B₁ : ℚ) * ((B₂ : ℚ) * y) := by ring
      _ = (B₂ : ℚ) * (A₁ : ℚ) + (B₁ : ℚ) * (A₂ : ℚ) := by rw [hx, hy]

private lemma denomNotDvd_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, DenomNotDvd p (f i)) : DenomNotDvd p (∑ i ∈ s, f i) :=
  Finset.sum_induction f (DenomNotDvd p) (fun _ _ hx hy => denomNotDvd_add hp hx hy)
    (denomNotDvd_zero hp) hf

private lemma denomNotDvd_term {p : ℕ} (hp : p.Prime) (w : ℤ) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 (p - 1)) :
    DenomNotDvd p ((w : ℚ) / ((i : ℚ) * ((p - i : ℕ) : ℚ))) := by
  rw [Finset.mem_Icc] at hi
  have hi_pos : 0 < i := by omega
  have hi_lt : i < p := by omega
  have hpi_pos : 0 < p - i := by omega
  have hpi_lt : p - i < p := by omega
  have hnd₁ : ¬ p ∣ i := Nat.not_dvd_of_pos_of_lt hi_pos hi_lt
  have hnd₂ : ¬ p ∣ (p - i) := Nat.not_dvd_of_pos_of_lt hpi_pos hpi_lt
  refine ⟨w, i * (p - i), ?_, ?_⟩
  · intro hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact hnd₁ h
    · exact hnd₂ h
  · have hi_ne : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : ((p - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    exact mul_div_cancel₀ (w : ℚ) (mul_ne_zero hi_ne hpi_ne)

private lemma reflected_sum_eq (weights : ℕ → ℤ) {period a p : ℕ}
    (hmod : p ≡ a [MOD period])
    (hsym : ∀ i j : ℕ, (i + j) % period = a % period → weights i = weights j) :
    (∑ i ∈ Finset.Icc 1 (p - 1), (weights i : ℚ) / (i : ℚ)) =
      ∑ i ∈ Finset.Icc 1 (p - 1), (weights i : ℚ) / ((p - i : ℕ) : ℚ) := by
  refine Finset.sum_bij' (fun i _ => p - i) (fun i _ => p - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    have hsub : p - (p - i) = i := by omega
    have hadd : i + (p - i) = p := by omega
    have hw : weights i = weights (p - i) := by
      apply hsym
      rw [hadd]
      exact hmod
    rw [hsub, hw]

private lemma two_mul_sum_eq (weights : ℕ → ℤ) {period a p : ℕ}
    (hmod : p ≡ a [MOD period])
    (hsym : ∀ i j : ℕ, (i + j) % period = a % period → weights i = weights j) :
    2 * (∑ i ∈ Finset.Icc 1 (p - 1), (weights i : ℚ) / (i : ℚ)) =
      (p : ℚ) * ∑ i ∈ Finset.Icc 1 (p - 1),
        (weights i : ℚ) / ((i : ℚ) * ((p - i : ℕ) : ℚ)) := by
  have hrefl := reflected_sum_eq weights hmod hsym
  calc
    2 * (∑ i ∈ Finset.Icc 1 (p - 1), (weights i : ℚ) / (i : ℚ))
        = (∑ i ∈ Finset.Icc 1 (p - 1), (weights i : ℚ) / (i : ℚ)) +
          (∑ i ∈ Finset.Icc 1 (p - 1), (weights i : ℚ) / ((p - i : ℕ) : ℚ)) := by
          rw [two_mul, ← hrefl]
    _ = ∑ i ∈ Finset.Icc 1 (p - 1),
          ((weights i : ℚ) / (i : ℚ) + (weights i : ℚ) / ((p - i : ℕ) : ℚ)) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ i ∈ Finset.Icc 1 (p - 1),
          (p : ℚ) * ((weights i : ℚ) / ((i : ℚ) * ((p - i : ℕ) : ℚ))) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          have hi_ne : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpi_ne : ((p - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hp_eq : (i : ℚ) + ((p - i : ℕ) : ℚ) = (p : ℚ) := by
            exact_mod_cast (by omega : i + (p - i) = p)
          rw [div_add_div _ _ hi_ne hpi_ne]
          have hnum : (weights i : ℚ) * ((p - i : ℕ) : ℚ) + (i : ℚ) * (weights i : ℚ) =
              (p : ℚ) * (weights i : ℚ) := by
            calc
              (weights i : ℚ) * ((p - i : ℕ) : ℚ) + (i : ℚ) * (weights i : ℚ)
                  = ((i : ℚ) + ((p - i : ℕ) : ℚ)) * (weights i : ℚ) := by ring
              _ = (p : ℚ) * (weights i : ℚ) := by rw [hp_eq]
          rw [hnum, mul_div_assoc]
    _ = (p : ℚ) * ∑ i ∈ Finset.Icc 1 (p - 1),
          (weights i : ℚ) / ((i : ℚ) * ((p - i : ℕ) : ℚ)) := by
          rw [← Finset.mul_sum]

private lemma prime_dvd_num_of_two_mul_eq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {S T : ℚ} (h2S : 2 * S = (p : ℚ) * T) (hT : DenomNotDvd p T) :
    (p : ℤ) ∣ S.num := by
  rcases hT with ⟨A, B, hB, hBT⟩
  have hBS : 2 * (B : ℚ) * S = (p : ℚ) * (A : ℚ) := by
    calc
      2 * (B : ℚ) * S = (B : ℚ) * (2 * S) := by ring
      _ = (B : ℚ) * ((p : ℚ) * T) := by rw [h2S]
      _ = (p : ℚ) * ((B : ℚ) * T) := by ring
      _ = (p : ℚ) * (A : ℚ) := by rw [hBT]
  have hden_ne : (S.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr S.den_nz
  have hQ : ((2 * (B : ℤ) * S.num : ℤ) : ℚ) = (((p : ℤ) * (A * (S.den : ℤ)) : ℤ) : ℚ) := by
    push_cast
    calc
      2 * (B : ℚ) * (S.num : ℚ)
          = 2 * (B : ℚ) * ((S.num : ℚ) / (S.den : ℚ)) * (S.den : ℚ) := by
            rw [mul_assoc (2 * (B : ℚ)), div_mul_cancel₀ _ hden_ne]
      _ = 2 * (B : ℚ) * S * (S.den : ℚ) := by rw [Rat.num_div_den]
      _ = (p : ℚ) * (A : ℚ) * (S.den : ℚ) := by rw [hBS]
      _ = (p : ℚ) * ((A : ℚ) * (S.den : ℚ)) := by ring
  have hZ : 2 * (B : ℤ) * S.num = (p : ℤ) * (A * (S.den : ℤ)) := Int.cast_injective hQ
  have hdvd : (p : ℤ) ∣ 2 * (B : ℤ) * S.num := ⟨A * (S.den : ℤ), hZ⟩
  rw [Int.natCast_dvd] at hdvd ⊢
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hdvd
  change p ∣ 2 * B * S.num.natAbs at hdvd
  rcases hp.dvd_mul.mp hdvd with hp2B | hpnum
  · rcases hp.dvd_mul.mp hp2B with hdvd2 | hdvdB
    · exfalso
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
      omega
    · exact absurd hdvdB hB
  · exact hpnum

theorem OMA.solution : OMA.R_mo_60684_R1.H1 := by
  intro weights period hpos _hper hsym_ex
  rcases hsym_ex with ⟨a, ha, hsym⟩
  rcases Nat.forall_exists_prime_gt_and_modEq 2 (Nat.ne_of_gt hpos) ha with
    ⟨p, hp2, hp_prime, hmod⟩
  refine ⟨p - 1, p, by omega, hp_prime, by omega, ?_⟩
  refine prime_dvd_num_of_two_mul_eq hp_prime hp2 (two_mul_sum_eq weights hmod hsym) ?_
  exact denomNotDvd_sum hp_prime (Finset.Icc 1 (p - 1)) _ fun i hi =>
    denomNotDvd_term hp_prime (weights i) hi
