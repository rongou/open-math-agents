import OMAStatements.S_mo_280608

namespace OMA.P_mo_280608

open OMA.S_mo_280608

/-! ### Part 1: Fuchs relation and 1-parameter accessory classification -/

private lemma quadratic_coeffs_zero {K : Type*} [Field K] [CharZero K]
    {A B C : K} (h : ∀ r : K, A * r ^ 2 + B * r + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h0 : C = 0 := by
    have := h 0
    simpa using this
  have h1 : A + B = 0 := by
    have := h 1
    rw [h0] at this
    simpa using this
  have hm1 : A - B = 0 := by
    have := h (-1)
    rw [h0] at this
    calc
      A - B = A * (-1 : K) ^ 2 + B * (-1) + 0 := by ring
      _ = 0 := this
  have h2A : (2 : K) * A = 0 := by
    calc
      (2 : K) * A = (A + B) + (A - B) := by ring
      _ = 0 + 0 := by rw [h1, hm1]
      _ = 0 := by ring
  have h2 : (2 : K) ≠ 0 := by
    exact_mod_cast (show (2 : ℕ) ≠ 0 by decide)
  have hA : A = 0 := (mul_eq_zero.mp h2A).resolve_left h2
  have hB : B = 0 := by
    rw [hA, zero_add] at h1
    exact h1
  exact ⟨hA, hB, h0⟩

private lemma hasExponents_from {K : Type*} [CommRing K]
    (α β γ : Fin 3 → K) (lam : K) (hF : sym1 α + sym1 β + sym1 γ = 3) :
    HasExponents (fuchsianFromExponents α β γ lam) α β γ := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    unfold indicial0 fuchsianFromExponents rootPoly sym1 sym2 sym3
    ring
  · intro r
    unfold indicial1 fuchsianFromExponents rootPoly sym1 sym2 sym3
    ring
  · intro r
    have hdiff :
        indicialInf (fuchsianFromExponents α β γ lam) r - rootPoly γ r =
          (sym1 α + sym1 β + sym1 γ - 3) * r ^ 2 := by
      unfold indicialInf fuchsianFromExponents rootPoly sym1 sym2 sym3
      ring
    rw [hF] at hdiff
    have hzero : indicialInf (fuchsianFromExponents α β γ lam) r - rootPoly γ r = 0 := by
      rw [hdiff]; ring
    exact sub_eq_zero.mp hzero

private lemma hasExponents_iff {K : Type*} [Field K] [CharZero K]
    (E : Fuchsian3 K) (α β γ : Fin 3 → K) :
    HasExponents E α β γ ↔
      sym1 α + sym1 β + sym1 γ = 3 ∧ E = fuchsianFromExponents α β γ E.c2 := by
  constructor
  · rintro ⟨h0, h1, hInf⟩
    have q0 : ∀ r : K,
        (E.a0 - 3 + sym1 α) * r ^ 2 +
        (E.b0 - E.a0 + 2 - sym2 α) * r +
        (E.c0 + sym3 α) = 0 := by
      intro r
      have hr := sub_eq_zero.mpr (h0 r)
      calc
        (E.a0 - 3 + sym1 α) * r ^ 2 + (E.b0 - E.a0 + 2 - sym2 α) * r + (E.c0 + sym3 α)
            = indicial0 E r - rootPoly α r := by
          unfold indicial0 rootPoly sym1 sym2 sym3; ring
        _ = 0 := hr
    rcases quadratic_coeffs_zero q0 with ⟨ha0', hb0', hc0'⟩
    have ha0 : E.a0 = 3 - sym1 α := by
      calc E.a0 = (E.a0 - 3 + sym1 α) + (3 - sym1 α) := by ring
        _ = 3 - sym1 α := by rw [ha0']; ring
    have hb0 : E.b0 = sym2 α - sym1 α + 1 := by
      calc E.b0 = (E.b0 - E.a0 + 2 - sym2 α) + E.a0 + sym2 α - 2 := by ring
        _ = sym2 α - sym1 α + 1 := by rw [hb0', ha0]; ring
    have hc0 : E.c0 = -sym3 α := by
      calc E.c0 = (E.c0 + sym3 α) - sym3 α := by ring
        _ = -sym3 α := by rw [hc0']; ring
    have q1 : ∀ r : K,
        (E.a1 - 3 + sym1 β) * r ^ 2 +
        (E.b1 - E.a1 + 2 - sym2 β) * r +
        (E.c1 + sym3 β) = 0 := by
      intro r
      have hr := sub_eq_zero.mpr (h1 r)
      calc
        (E.a1 - 3 + sym1 β) * r ^ 2 + (E.b1 - E.a1 + 2 - sym2 β) * r + (E.c1 + sym3 β)
            = indicial1 E r - rootPoly β r := by
          unfold indicial1 rootPoly sym1 sym2 sym3; ring
        _ = 0 := hr
    rcases quadratic_coeffs_zero q1 with ⟨ha1', hb1', hc1'⟩
    have ha1 : E.a1 = 3 - sym1 β := by
      calc E.a1 = (E.a1 - 3 + sym1 β) + (3 - sym1 β) := by ring
        _ = 3 - sym1 β := by rw [ha1']; ring
    have hb1 : E.b1 = sym2 β - sym1 β + 1 := by
      calc E.b1 = (E.b1 - E.a1 + 2 - sym2 β) + E.a1 + sym2 β - 2 := by ring
        _ = sym2 β - sym1 β + 1 := by rw [hb1', ha1]; ring
    have hc1 : E.c1 = -sym3 β := by
      calc E.c1 = (E.c1 + sym3 β) - sym3 β := by ring
        _ = -sym3 β := by rw [hc1']; ring
    have qInf : ∀ r : K,
        (3 - E.a0 - E.a1 + sym1 γ) * r ^ 2 +
        (2 - E.a0 - E.a1 + E.b0 + E.b1 + E.b2 - sym2 γ) * r +
        (sym3 γ - (E.c0 + E.c1 + E.c2 + E.c3)) = 0 := by
      intro r
      have hr := sub_eq_zero.mpr (hInf r)
      calc
        (3 - E.a0 - E.a1 + sym1 γ) * r ^ 2 +
        (2 - E.a0 - E.a1 + E.b0 + E.b1 + E.b2 - sym2 γ) * r +
        (sym3 γ - (E.c0 + E.c1 + E.c2 + E.c3))
            = indicialInf E r - rootPoly γ r := by
          unfold indicialInf rootPoly sym1 sym2 sym3; ring
        _ = 0 := hr
    rcases quadratic_coeffs_zero qInf with ⟨hF', hb2', hc3'⟩
    have hF : sym1 α + sym1 β + sym1 γ = 3 := by
      calc
        sym1 α + sym1 β + sym1 γ = (3 - E.a0 - E.a1 + sym1 γ) + 3 := by
          rw [ha0, ha1]; ring
        _ = 3 := by rw [hF']; ring
    have hb2 : E.b2 = sym2 γ - sym2 α - sym2 β + 2 := by
      calc
        E.b2 = (2 - E.a0 - E.a1 + E.b0 + E.b1 + E.b2 - sym2 γ) +
            E.a0 + E.a1 - E.b0 - E.b1 + sym2 γ - 2 := by ring
        _ = sym2 γ - sym2 α - sym2 β + 2 := by rw [hb2', ha0, ha1, hb0, hb1]; ring
    have hc3 : E.c3 = sym3 α + sym3 β + sym3 γ - E.c2 := by
      calc
        E.c3 = -(sym3 γ - (E.c0 + E.c1 + E.c2 + E.c3)) + sym3 γ - E.c0 - E.c1 - E.c2 := by ring
        _ = sym3 α + sym3 β + sym3 γ - E.c2 := by rw [hc3', hc0, hc1]; ring
    refine ⟨hF, ?_⟩
    cases E
    simp only [fuchsianFromExponents] at ha0 ha1 hb0 hb1 hb2 hc0 hc1 hc3 ⊢
    simp [ha0, ha1, hb0, hb1, hb2, hc0, hc1, hc3]
  · rintro ⟨hF, hE⟩
    rw [hE]
    exact hasExponents_from α β γ E.c2 hF

/-! ### Part 2: Euler-operator identity and Frobenius recurrence -/

private lemma polyP3_eq_indicialInf_neg {K : Type*} [Field K] (E : Fuchsian3 K) (r : K) :
    polyP3 E r = indicialInf E (-r) := by
  unfold polyP3 indicialInf
  ring

private lemma frobeniusSeries_succ {K : Type*} [Field K] (E : Fuchsian3 K) (α : K) (m : ℕ) :
    frobeniusSeries E α (m + 1) = (frobeniusStep E α m).2.1 := rfl

private lemma frobeniusSeries_succ_succ {K : Type*} [Field K] (E : Fuchsian3 K) (α : K) (m : ℕ) :
    frobeniusSeries E α (m + 2) = (frobeniusStep E α m).2.2 := rfl

private lemma frobeniusSeries_residual {K : Type*} [Field K]
    (E : Fuchsian3 K) (α : K)
    (hroot : indicial0 E α = 0)
    (hnonres : ∀ m : ℕ, 1 ≤ m → indicial0 E (α + (m : K)) ≠ 0) :
    ∀ m : ℕ, frobeniusResidual E α (frobeniusSeries E α) m = 0 := by
  intro m
  match m with
  | 0 =>
    simp [frobeniusResidual, frobeniusSeries, frobeniusStep, polyP0, hroot]
  | 1 =>
    have h1 : polyP0 E (α + 1) ≠ 0 := by
      simpa [polyP0] using hnonres 1 (by decide)
    change polyP0 E (α + 1) * (-(polyP1 E α * 1) / polyP0 E (α + 1)) + polyP1 E α * 1 = 0
    rw [mul_div_cancel₀ _ h1]
    ring
  | 2 =>
    have h2 : polyP0 E (α + 2) ≠ 0 := by
      simpa [polyP0] using hnonres 2 (by decide)
    change polyP0 E (α + 2) *
      (-(polyP1 E (α + 1) * frobeniusSeries E α 1 + polyP2 E α * 1) / polyP0 E (α + 2)) +
      polyP1 E (α + 1) * frobeniusSeries E α 1 + polyP2 E α * 1 = 0
    rw [mul_div_cancel₀ _ h2]
    ring
  | m + 3 =>
    have hm3 : polyP0 E (α + (m + 3 : ℕ)) ≠ 0 := by
      simpa [polyP0] using hnonres (m + 3) (by omega)
    have hstep :
        frobeniusSeries E α (m + 3) =
          -(polyP1 E (α + (m + 2 : ℕ)) * frobeniusSeries E α (m + 2) +
            polyP2 E (α + (m + 1 : ℕ)) * frobeniusSeries E α (m + 1) +
            polyP3 E (α + (m : ℕ)) * frobeniusSeries E α m) /
          polyP0 E (α + (m + 3 : ℕ)) := by
      rfl
    simp only [frobeniusResidual]
    rw [hstep, mul_div_cancel₀ _ hm3]
    ring

private lemma frobeniusSeries_unique {K : Type*} [Field K]
    (E : Fuchsian3 K) (α : K)
    (hroot : indicial0 E α = 0)
    (hnonres : ∀ m : ℕ, 1 ≤ m → indicial0 E (α + (m : K)) ≠ 0)
    (v : ℕ → K) (hv0 : v 0 = 1)
    (hv : ∀ m : ℕ, frobeniusResidual E α v m = 0) :
    v = frobeniusSeries E α := by
  have hu := frobeniusSeries_residual E α hroot hnonres
  funext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => exact hv0
    | 1 =>
      have h1 : polyP0 E (α + 1) ≠ 0 := by simpa [polyP0] using hnonres 1 (by decide)
      have hv1 := hv 1
      have hu1 := hu 1
      simp only [frobeniusResidual] at hv1 hu1
      have h0 : v 0 = frobeniusSeries E α 0 := hv0
      rw [h0] at hv1
      have hdiff : polyP0 E (α + 1) * (v 1 - frobeniusSeries E α 1) = 0 := by
        calc
          polyP0 E (α + 1) * (v 1 - frobeniusSeries E α 1) =
              (polyP0 E (α + 1) * v 1 + polyP1 E α * frobeniusSeries E α 0) -
              (polyP0 E (α + 1) * frobeniusSeries E α 1 + polyP1 E α * frobeniusSeries E α 0) := by
            ring
          _ = 0 - 0 := by rw [hv1, hu1]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h1)
    | 2 =>
      have h2 : polyP0 E (α + 2) ≠ 0 := by simpa [polyP0] using hnonres 2 (by decide)
      have hv2 := hv 2
      have hu2 := hu 2
      simp only [frobeniusResidual] at hv2 hu2
      have h0 : v 0 = frobeniusSeries E α 0 := ih 0 (by omega)
      have h1 : v 1 = frobeniusSeries E α 1 := ih 1 (by omega)
      rw [h0, h1] at hv2
      have hdiff : polyP0 E (α + 2) * (v 2 - frobeniusSeries E α 2) = 0 := by
        calc
          polyP0 E (α + 2) * (v 2 - frobeniusSeries E α 2) =
              (polyP0 E (α + 2) * v 2 + polyP1 E (α + 1) * frobeniusSeries E α 1 +
                polyP2 E α * frobeniusSeries E α 0) -
              (polyP0 E (α + 2) * frobeniusSeries E α 2 +
                polyP1 E (α + 1) * frobeniusSeries E α 1 +
                polyP2 E α * frobeniusSeries E α 0) := by ring
          _ = 0 - 0 := by rw [hv2, hu2]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2)
    | k + 3 =>
      have hk3 : polyP0 E (α + (k + 3 : ℕ)) ≠ 0 := by
        simpa [polyP0] using hnonres (k + 3) (by omega)
      have hvk := hv (k + 3)
      have huk := hu (k + 3)
      simp only [frobeniusResidual] at hvk huk
      have h0 : v k = frobeniusSeries E α k := ih k (by omega)
      have h1 : v (k + 1) = frobeniusSeries E α (k + 1) := ih (k + 1) (by omega)
      have h2 : v (k + 2) = frobeniusSeries E α (k + 2) := ih (k + 2) (by omega)
      rw [h0, h1, h2] at hvk
      have hdiff : polyP0 E (α + (k + 3 : ℕ)) * (v (k + 3) - frobeniusSeries E α (k + 3)) = 0 := by
        calc
          polyP0 E (α + (k + 3 : ℕ)) * (v (k + 3) - frobeniusSeries E α (k + 3)) =
              (polyP0 E (α + (k + 3 : ℕ)) * v (k + 3) +
                polyP1 E (α + (k + 2 : ℕ)) * frobeniusSeries E α (k + 2) +
                polyP2 E (α + (k + 1 : ℕ)) * frobeniusSeries E α (k + 1) +
                polyP3 E (α + (k : ℕ)) * frobeniusSeries E α k) -
              (polyP0 E (α + (k + 3 : ℕ)) * frobeniusSeries E α (k + 3) +
                polyP1 E (α + (k + 2 : ℕ)) * frobeniusSeries E α (k + 2) +
                polyP2 E (α + (k + 1 : ℕ)) * frobeniusSeries E α (k + 1) +
                polyP3 E (α + (k : ℕ)) * frobeniusSeries E α k) := by ring
          _ = 0 - 0 := by rw [hvk, huk]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hk3)

/-! ### Part 3: Non-uniqueness for `n = 3` via the accessory parameter -/

private lemma non_uniqueness_rank3 {K : Type*} [Field K]
    (α β γ : Fin 3 → K) (lam₁ lam₂ : K)
    (hF : sym1 α + sym1 β + sym1 γ = 3)
    (hnonres : ∀ m : ℕ, 1 ≤ m → rootPoly α (α 0 + (m : K)) ≠ 0)
    (hlam : lam₁ ≠ lam₂) :
    let E₁ := fuchsianFromExponents α β γ lam₁
    let E₂ := fuchsianFromExponents α β γ lam₂
    HasExponents E₁ α β γ ∧ HasExponents E₂ α β γ ∧
    frobeniusSeries E₁ (α 0) 1 - frobeniusSeries E₂ (α 0) 1 =
      (lam₁ - lam₂) / rootPoly α (α 0 + 1) ∧
    frobeniusSeries E₁ (α 0) ≠ frobeniusSeries E₂ (α 0) := by
  intro E₁ E₂
  have hE₁ : HasExponents E₁ α β γ := hasExponents_from α β γ lam₁ hF
  have hE₂ : HasExponents E₂ α β γ := hasExponents_from α β γ lam₂ hF
  have hP0₁ : polyP0 E₁ (α 0 + 1) = rootPoly α (α 0 + 1) := hE₁.1 (α 0 + 1)
  have hP0₂ : polyP0 E₂ (α 0 + 1) = rootPoly α (α 0 + 1) := hE₂.1 (α 0 + 1)
  have hP1diff : -(polyP1 E₁ (α 0) * 1) - -(polyP1 E₂ (α 0) * 1) = lam₁ - lam₂ := by
    change -(polyP1 (fuchsianFromExponents α β γ lam₁) (α 0) * 1) -
      -(polyP1 (fuchsianFromExponents α β γ lam₂) (α 0) * 1) = lam₁ - lam₂
    unfold polyP1 fuchsianFromExponents
    ring
  have hdiff1 :
      frobeniusSeries E₁ (α 0) 1 - frobeniusSeries E₂ (α 0) 1 =
        (lam₁ - lam₂) / rootPoly α (α 0 + 1) := by
    change -(polyP1 E₁ (α 0) * 1) / polyP0 E₁ (α 0 + 1) -
      -(polyP1 E₂ (α 0) * 1) / polyP0 E₂ (α 0 + 1) =
      (lam₁ - lam₂) / rootPoly α (α 0 + 1)
    rw [hP0₁, hP0₂, ← sub_div, hP1diff]
  have hden : rootPoly α (α 0 + 1) ≠ 0 := by
    simpa using hnonres 1 (by decide)
  have hnum : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hlam
  have hne1 : frobeniusSeries E₁ (α 0) 1 - frobeniusSeries E₂ (α 0) 1 ≠ 0 := by
    rw [hdiff1]
    exact div_ne_zero hnum hden
  have hne : frobeniusSeries E₁ (α 0) ≠ frobeniusSeries E₂ (α 0) := by
    intro heq
    apply hne1
    rw [heq, sub_self]
  exact ⟨hE₁, hE₂, hdiff1, hne⟩

/-! ### Part 4: Parameter counts and character variety rigidity -/

private lemma odeParamCount_formula (n : ℕ) (hn : 1 ≤ n) :
    2 * odeParamCount n = 2 * (3 * n - 1) + (n - 1) * (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => decide
  | succ k ih =>
    have ih' := ih (by omega)
    simp only [odeParamCount]
    cases k with
    | zero => decide
    | succ m =>
      have h1 : m + 1 + 1 - 1 = m + 1 := by omega
      have h2 : m + 1 + 1 - 2 = m := by omega
      have h3 : 3 * (m + 1 + 1) - 1 = 3 * m + 5 := by omega
      have h4 : m + 1 + 1 + 1 - 1 = m + 2 := by omega
      have h5 : m + 1 + 1 + 1 - 2 = m + 1 := by omega
      have h6 : 3 * (m + 1 + 1 + 1) - 1 = 3 * m + 8 := by omega
      rw [h1, h2, h3] at ih'
      rw [h4, h5, h6]
      calc
        2 * (odeParamCount (m + 1 + 1) + (m + 1 + 1 + 2))
            = 2 * odeParamCount (m + 1 + 1) + 2 * (m + 4) := by ring
        _ = (2 * (3 * m + 5) + (m + 1) * m) + 2 * (m + 4) := by rw [ih']
        _ = 2 * (3 * m + 8) + (m + 2) * (m + 1) := by ring

private lemma charVarDim_eq (n : ℕ) :
    charVarDim n = ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  unfold charVarDim
  ring

private lemma charVarDim_eq_zero_iff (n : ℕ) :
    charVarDim n = 0 ↔ n = 1 ∨ n = 2 := by
  rw [charVarDim_eq, mul_eq_zero]
  omega

end OMA.P_mo_280608

theorem OMA.solution : type_of% @OMA.S_mo_280608.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ E α β γ
    exact OMA.P_mo_280608.hasExponents_iff E α β γ
  · intro K _ E r
    exact OMA.P_mo_280608.polyP3_eq_indicialInf_neg E r
  · intro K _ E α hroot hnonres
    exact ⟨rfl,
      OMA.P_mo_280608.frobeniusSeries_residual E α hroot hnonres,
      OMA.P_mo_280608.frobeniusSeries_unique E α hroot hnonres⟩
  · intro K _ α β γ lam₁ lam₂ hF hnonres hlam
    exact OMA.P_mo_280608.non_uniqueness_rank3 α β γ lam₁ lam₂ hF hnonres hlam
  · refine ⟨OMA.P_mo_280608.odeParamCount_formula,
      fun n _ => OMA.P_mo_280608.charVarDim_eq n,
      fun n _ => OMA.P_mo_280608.charVarDim_eq_zero_iff n,
      by decide, by decide⟩
