import OMAStatements.S_mo_416567

private def qSum (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => qSum q n + q ^ (2 * n)

private lemma qSum_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < qSum q (n + 1) := by
  induction n with
  | zero =>
    simp [qSum]
  | succ k ih =>
    rw [qSum]
    have : 0 < q ^ (2 * (k + 1)) := pow_pos hq _
    linarith

private lemma qSum_succ_alt (q : ℝ) (n : ℕ) :
    qSum q (n + 1) = 1 + q ^ 2 * qSum q n := by
  induction n with
  | zero =>
    simp [qSum]
  | succ k ih =>
    change qSum q (k + 1) + q ^ (2 * (k + 1)) = 1 + q ^ 2 * (qSum q k + q ^ (2 * k))
    rw [ih]
    ring

private lemma le_span_121
    (A : Type) [Ring A] [Algebra ℝ A]
    (q : ℝ) (hq : 0 < q) (E₁ E₂ : A)
    (hSerre₁ : E₁ ^ 2 * E₂ - (q + q⁻¹) • (E₁ * E₂ * E₁) + E₂ * E₁ ^ 2 = 0)
    (hSerre₂ : E₂ ^ 2 * E₁ - (q + q⁻¹) • (E₂ * E₁ * E₂) + E₁ * E₂ ^ 2 = 0) :
    Submodule.span ℝ { x : A | ∃ a b c : ℕ, x = E₂ ^ a * E₁ ^ b * E₂ ^ c } ≤
    Submodule.span ℝ { x : A | ∃ a b c : ℕ, x = E₁ ^ a * E₂ ^ b * E₁ ^ c } := by
  set S : Submodule ℝ A := Submodule.span ℝ { x : A | ∃ a b c : ℕ, x = E₁ ^ a * E₂ ^ b * E₁ ^ c }
  set E₁₂ : A := E₁ * E₂ - q • (E₂ * E₁)
  have hq0 : q ≠ 0 := ne_of_gt hq
  -- E₁₂ * E₁ = q • (E₁ * E₁₂)
  have h12_1 : E₁₂ * E₁ = q • (E₁ * E₁₂) := by
    have h2 : q • (E₁ * E₁₂) - E₁₂ * E₁ = q • (E₁ ^ 2 * E₂ - (q + q⁻¹) • (E₁ * E₂ * E₁) + E₂ * E₁ ^ 2) := by
      simp only [E₁₂, mul_sub, sub_mul, smul_sub, smul_add, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_smul, pow_two, mul_assoc]
      have hqinv : q * (q + q⁻¹) = q * q + 1 := by field_simp
      rw [hqinv, add_smul, one_smul]
      abel
    rw [hSerre₁, smul_zero, sub_eq_zero] at h2
    exact h2.symm
  -- E₂ * E₁₂ = q • (E₁₂ * E₂)
  have h2_12 : E₂ * E₁₂ = q • (E₁₂ * E₂) := by
    have h2 : q • (E₁₂ * E₂) - E₂ * E₁₂ = q • (E₂ ^ 2 * E₁ - (q + q⁻¹) • (E₂ * E₁ * E₂) + E₁ * E₂ ^ 2) := by
      simp only [E₁₂, mul_sub, sub_mul, smul_sub, smul_add, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_smul, pow_two, mul_assoc]
      have hqinv : q * (q + q⁻¹) = q * q + 1 := by field_simp
      rw [hqinv, add_smul, one_smul]
      abel
    rw [hSerre₂, smul_zero, sub_eq_zero] at h2
    exact h2.symm
  -- E₂ ^ n * E₁₂ = (q ^ n) • (E₁₂ * E₂ ^ n)
  have h2pow_12 : ∀ n : ℕ, E₂ ^ n * E₁₂ = (q ^ n) • (E₁₂ * E₂ ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, Algebra.mul_smul_comm, ← mul_assoc, h2_12,
        Algebra.smul_mul_assoc, smul_smul, mul_comm (q ^ k) q, ← pow_succ', mul_assoc]
  -- E₁ * E₂ ^ (n + 1) = (q ^ (n + 1)) • (E₂ ^ (n + 1) * E₁) + (qSum q (n + 1)) • (E₁₂ * E₂ ^ n)
  have h1_2pow : ∀ n : ℕ,
      E₁ * E₂ ^ (n + 1) = (q ^ (n + 1)) • (E₂ ^ (n + 1) * E₁) + (qSum q (n + 1)) • (E₁₂ * E₂ ^ n) := by
    intro n
    induction n with
    | zero =>
      simp [qSum, E₁₂]
    | succ k ih =>
      have hstep : E₁ * E₂ = q • (E₂ * E₁) + E₁₂ := by
        simp only [E₁₂]; abel
      calc E₁ * E₂ ^ (k + 2)
          = (E₁ * E₂ ^ (k + 1)) * E₂ := by rw [pow_succ, mul_assoc]
        _ = ((q ^ (k + 1)) • (E₂ ^ (k + 1) * E₁) + (qSum q (k + 1)) • (E₁₂ * E₂ ^ k)) * E₂ := by rw [ih]
        _ = (q ^ (k + 1)) • (E₂ ^ (k + 1) * (E₁ * E₂)) + (qSum q (k + 1)) • (E₁₂ * E₂ ^ (k + 1)) := by
            simp only [add_mul, Algebra.smul_mul_assoc, mul_assoc, ← pow_succ]
        _ = (q ^ (k + 1)) • (E₂ ^ (k + 1) * (q • (E₂ * E₁) + E₁₂)) + (qSum q (k + 1)) • (E₁₂ * E₂ ^ (k + 1)) := by
            rw [hstep]
        _ = (q ^ (k + 2)) • (E₂ ^ (k + 2) * E₁) + (q ^ (k + 1)) • (E₂ ^ (k + 1) * E₁₂) +
            (qSum q (k + 1)) • (E₁₂ * E₂ ^ (k + 1)) := by
            simp only [mul_add, smul_add, Algebra.mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, add_assoc]
        _ = (q ^ (k + 2)) • (E₂ ^ (k + 2) * E₁) + (q ^ (k + 1) * q ^ (k + 1)) • (E₁₂ * E₂ ^ (k + 1)) +
            (qSum q (k + 1)) • (E₁₂ * E₂ ^ (k + 1)) := by
            rw [h2pow_12 (k + 1), smul_smul]
        _ = (q ^ (k + 2)) • (E₂ ^ (k + 2) * E₁) + (qSum q (k + 2)) • (E₁₂ * E₂ ^ (k + 1)) := by
            rw [add_assoc, ← add_smul]
            congr 2
            simp only [qSum]
            rw [← pow_add]
            have : k + 1 + (k + 1) = 2 * (k + 1) := by omega
            rw [this, add_comm]
  -- (q ^ (a + 1)) • (E₂ * E₁ ^ (a + 1)) = E₁ ^ (a + 1) * E₂ - (qSum q (a + 1)) • (E₁ ^ a * E₁₂)
  have h2_1pow : ∀ a : ℕ,
      (q ^ (a + 1)) • (E₂ * E₁ ^ (a + 1)) = E₁ ^ (a + 1) * E₂ - (qSum q (a + 1)) • (E₁ ^ a * E₁₂) := by
    intro a
    induction a with
    | zero =>
      simp [qSum, E₁₂]
    | succ k ih =>
      have hstep : q • (E₂ * E₁) = E₁ * E₂ - E₁₂ := by
        simp only [E₁₂]; abel
      calc (q ^ (k + 2)) • (E₂ * E₁ ^ (k + 2))
          = q • ((q ^ (k + 1)) • (E₂ * E₁ ^ (k + 1)) * E₁) := by
            rw [pow_succ, mul_comm (q ^ (k + 1)) q, ← smul_smul, pow_succ (a := E₁),
              ← mul_assoc, Algebra.smul_mul_assoc]
        _ = q • ((E₁ ^ (k + 1) * E₂ - (qSum q (k + 1)) • (E₁ ^ k * E₁₂)) * E₁) := by rw [ih]
        _ = E₁ ^ (k + 1) * (q • (E₂ * E₁)) - (q * qSum q (k + 1)) • (E₁ ^ k * (E₁₂ * E₁)) := by
            simp only [sub_mul, smul_sub, Algebra.smul_mul_assoc, smul_smul, mul_assoc,
              Algebra.mul_smul_comm]
        _ = E₁ ^ (k + 1) * (E₁ * E₂ - E₁₂) - (q * qSum q (k + 1)) • (E₁ ^ k * (q • (E₁ * E₁₂))) := by
            rw [hstep, h12_1]
        _ = E₁ ^ (k + 2) * E₂ - E₁ ^ (k + 1) * E₁₂ - (q ^ 2 * qSum q (k + 1)) • (E₁ ^ (k + 1) * E₁₂) := by
            simp only [mul_sub, ← mul_assoc, ← pow_succ, Algebra.mul_smul_comm, smul_smul]
            congr 2; ring
        _ = E₁ ^ (k + 2) * E₂ - (qSum q (k + 2)) • (E₁ ^ (k + 1) * E₁₂) := by
            rw [sub_sub, qSum_succ_alt q (k + 1), add_smul, one_smul]
  -- S is closed under left multiplication by E₁
  have hS_mul_E1 : ∀ x ∈ S, E₁ * x ∈ S := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨a, b, c, rfl⟩
      exact Submodule.subset_span ⟨a + 1, b, c, by rw [pow_succ', ← mul_assoc, ← mul_assoc]⟩
    · simp
    · intro y z _ _ hy hz
      rw [mul_add]
      exact S.add_mem hy hz
    · intro r y _ hy
      rw [Algebra.mul_smul_comm]
      exact S.smul_mem r hy
  -- S is closed under left multiplication by E₂
  have hS_mul_E2 : ∀ x ∈ S, E₂ * x ∈ S := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨a, b, c, rfl⟩
      cases a with
      | zero =>
        exact Submodule.subset_span ⟨0, b + 1, c, by simp [pow_succ', mul_assoc]⟩
      | succ k =>
        have hqa_ne : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
        have hrb_ne : qSum q (b + 1) ≠ 0 := ne_of_gt (qSum_pos hq b)
        have hmem1 : E₁ ^ (k + 1) * E₂ ^ (b + 1) * E₁ ^ c ∈ S :=
          Submodule.subset_span ⟨k + 1, b + 1, c, rfl⟩
        have hmem2 : E₁ ^ k * E₂ ^ (b + 1) * E₁ ^ (c + 1) ∈ S :=
          Submodule.subset_span ⟨k, b + 1, c + 1, rfl⟩
        have hE12_b : E₁₂ * E₂ ^ b = (qSum q (b + 1))⁻¹ • (E₁ * E₂ ^ (b + 1) - (q ^ (b + 1)) • (E₂ ^ (b + 1) * E₁)) := by
          have h := h1_2pow b
          have h' : (qSum q (b + 1)) • (E₁₂ * E₂ ^ b) = E₁ * E₂ ^ (b + 1) - (q ^ (b + 1)) • (E₂ ^ (b + 1) * E₁) := by
            rw [h]; abel
          rw [← h', smul_smul, inv_mul_cancel₀ hrb_ne, one_smul]
        have hkey : (q ^ (k + 1)) • (E₂ * (E₁ ^ (k + 1) * E₂ ^ b * E₁ ^ c)) =
            E₁ ^ (k + 1) * E₂ ^ (b + 1) * E₁ ^ c -
            (qSum q (k + 1) * (qSum q (b + 1))⁻¹) •
              (E₁ ^ (k + 1) * E₂ ^ (b + 1) * E₁ ^ c - (q ^ (b + 1)) • (E₁ ^ k * E₂ ^ (b + 1) * E₁ ^ (c + 1))) := by
          calc (q ^ (k + 1)) • (E₂ * (E₁ ^ (k + 1) * E₂ ^ b * E₁ ^ c))
              = ((q ^ (k + 1)) • (E₂ * E₁ ^ (k + 1))) * E₂ ^ b * E₁ ^ c := by
                simp only [Algebra.smul_mul_assoc, mul_assoc]
            _ = (E₁ ^ (k + 1) * E₂ - (qSum q (k + 1)) • (E₁ ^ k * E₁₂)) * E₂ ^ b * E₁ ^ c := by
                rw [h2_1pow k]
            _ = E₁ ^ (k + 1) * E₂ ^ (b + 1) * E₁ ^ c -
                (qSum q (k + 1)) • (E₁ ^ k * (E₁₂ * E₂ ^ b) * E₁ ^ c) := by
                simp only [sub_mul, Algebra.smul_mul_assoc, mul_assoc, ← pow_succ']
            _ = E₁ ^ (k + 1) * E₂ ^ (b + 1) * E₁ ^ c -
                (qSum q (k + 1) * (qSum q (b + 1))⁻¹) •
                  (E₁ ^ (k + 1) * E₂ ^ (b + 1) * E₁ ^ c - (q ^ (b + 1)) • (E₁ ^ k * E₂ ^ (b + 1) * E₁ ^ (c + 1))) := by
                rw [hE12_b]
                simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_sub, sub_mul,
                  mul_assoc, ← pow_succ']
                congr 3
                rw [← mul_assoc, ← pow_succ]
        have hmem_rhs : (q ^ (k + 1)) • (E₂ * (E₁ ^ (k + 1) * E₂ ^ b * E₁ ^ c)) ∈ S := by
          rw [hkey]
          exact S.sub_mem hmem1 (S.smul_mem _ (S.sub_mem hmem1 (S.smul_mem _ hmem2)))
        have := S.smul_mem (q ^ (k + 1))⁻¹ hmem_rhs
        rwa [smul_smul, inv_mul_cancel₀ hqa_ne, one_smul] at this
    · simp
    · intro y z _ _ hy hz
      rw [mul_add]
      exact S.add_mem hy hz
    · intro r y _ hy
      rw [Algebra.mul_smul_comm]
      exact S.smul_mem r hy
  -- Now prove every E₂^a * E₁^b * E₂^c ∈ S
  rw [Submodule.span_le]
  rintro x ⟨a, b, c, rfl⟩
  have h1 : (1 : A) ∈ S := Submodule.subset_span ⟨0, 0, 0, by simp⟩
  have hpow2 : ∀ n : ℕ, ∀ y ∈ S, E₂ ^ n * y ∈ S := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ k ih => intro y hy; rw [pow_succ', mul_assoc]; exact hS_mul_E2 _ (ih y hy)
  have hpow1 : ∀ n : ℕ, ∀ y ∈ S, E₁ ^ n * y ∈ S := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ k ih => intro y hy; rw [pow_succ', mul_assoc]; exact hS_mul_E1 _ (ih y hy)
  have hc : E₂ ^ c ∈ S := by simpa using hpow2 c 1 h1
  have hbc : E₁ ^ b * E₂ ^ c ∈ S := hpow1 b _ hc
  have habc : E₂ ^ a * (E₁ ^ b * E₂ ^ c) ∈ S := hpow2 a _ hbc
  simpa [mul_assoc] using habc

theorem OMA.solution : type_of% @OMA.S_mo_416567.main := by
  intro A _ _ q hq E₁ E₂ hSerre₁ hSerre₂
  exact le_antisymm
    (le_span_121 A q hq E₂ E₁ hSerre₂ hSerre₁)
    (le_span_121 A q hq E₁ E₂ hSerre₁ hSerre₂)
