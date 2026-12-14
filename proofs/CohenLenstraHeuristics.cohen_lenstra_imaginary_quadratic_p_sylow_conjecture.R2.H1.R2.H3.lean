import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2

namespace OMA.CLH3

open scoped Classical BigOperators

/-- Homomorphisms `A →* B` are detected by complex characters of `B`, and each composite
character factors through `A ⧸ A ^ |B|`. -/
theorem card_hom_le (A B : Type) [CommGroup A] [Finite A] [CommGroup B] [Finite B] :
    Nat.card (A →* B) ≤
      Nat.card (A ⧸ (powMonoidHom (Nat.card B) : A →* A).range) ^ Nat.card B := by
  set R := (powMonoidHom (Nat.card B) : A →* A).range with hR
  have : NeZero ((Monoid.exponent B : ℕ) : ℂ) :=
    ⟨by exact_mod_cast (Monoid.exponent_ne_zero_of_finite (G := B))⟩
  have : NeZero ((Monoid.exponent (A ⧸ R) : ℕ) : ℂ) :=
    ⟨by exact_mod_cast (Monoid.exponent_ne_zero_of_finite (G := A ⧸ R))⟩
  have cB : Nat.card (B →* ℂˣ) = Nat.card B :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity B ℂ
  have cQ : Nat.card (A ⧸ R →* ℂˣ) = Nat.card (A ⧸ R) :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (A ⧸ R) ℂ
  have : Finite (B →* ℂˣ) :=
    Nat.finite_of_card_ne_zero (by rw [cB]; exact Nat.card_pos.ne')
  have : Finite (A ⧸ R →* ℂˣ) :=
    Nat.finite_of_card_ne_zero (by rw [cQ]; exact Nat.card_pos.ne')
  have hker : ∀ (f : A →* B) (χ : B →* ℂˣ), R ≤ (χ.comp f).ker := by
    rintro f χ x ⟨a, rfl⟩
    rw [MonoidHom.mem_ker]
    show χ (f (a ^ Nat.card B)) = 1
    rw [map_pow, pow_card_eq_one', map_one]
  let F : (A →* B) → ((B →* ℂˣ) → (A ⧸ R →* ℂˣ)) :=
    fun f χ => QuotientGroup.lift R (χ.comp f) (hker f χ)
  have hF : Function.Injective F := by
    intro f g hfg
    ext a
    rw [← CommGroup.forall_apply_eq_apply_iff B (M := ℂ)]
    intro χ
    have h := congrArg (fun h : A ⧸ R →* ℂˣ => h (QuotientGroup.mk a)) (congrFun hfg χ)
    simpa [F] using h
  calc Nat.card (A →* B) ≤ Nat.card ((B →* ℂˣ) → (A ⧸ R →* ℂˣ)) :=
        Nat.card_le_card_of_injective F hF
    _ = Nat.card (A ⧸ R) ^ Nat.card B := by rw [Nat.card_fun, cQ, cB]

/-- The quotient by the range of an endomorphism has the size of its kernel. -/
theorem card_quot_range (A : Type) [CommGroup A] [Finite A] (φ : A →* A) :
    Nat.card (A ⧸ φ.range) = Nat.card φ.ker := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.range
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have h3 : Nat.card (A ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hpos : 0 < Nat.card φ.range := Nat.card_pos
  rw [h3] at h2
  have : Nat.card (A ⧸ φ.range) * Nat.card φ.range = Nat.card φ.ker * Nat.card φ.range := by
    rw [← h1, h2, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hpos this

/-- `|A[p^j]| ≤ |A[p]|^j`. -/
theorem card_ker_pow_le (A : Type) [CommGroup A] [Finite A] (p : ℕ) :
    ∀ j : ℕ, Nat.card (powMonoidHom (p ^ j) : A →* A).ker ≤
      Nat.card (powMonoidHom p : A →* A).ker ^ j := by
  intro j
  induction j with
  | zero =>
    have : (powMonoidHom (p ^ 0) : A →* A).ker = ⊥ := by
      ext a; simp [MonoidHom.mem_ker, powMonoidHom_apply]
    rw [this, Subgroup.card_bot]; simp
  | succ j ih =>
    set K := (powMonoidHom (p ^ (j + 1)) : A →* A).ker with hK
    let ψ : K →* A := (powMonoidHom (p ^ j) : A →* A).comp K.subtype
    have hrange : ψ.range ≤ (powMonoidHom p : A →* A).ker := by
      rintro x ⟨y, rfl⟩
      have hy : (y : A) ^ (p ^ (j + 1)) = 1 := by
        have h := MonoidHom.mem_ker.mp y.2
        simpa [powMonoidHom_apply] using h
      rw [MonoidHom.mem_ker, powMonoidHom_apply]
      simp only [ψ, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
        powMonoidHom_apply]
      rw [← pow_mul, ← pow_succ, hy]
    have hkerle : Nat.card ψ.ker ≤ Nat.card (powMonoidHom (p ^ j) : A →* A).ker := by
      refine Nat.card_le_card_of_injective
        (fun x : ψ.ker => (⟨(x : K), ?_⟩ : (powMonoidHom (p ^ j) : A →* A).ker)) ?_
      · have := x.2
        rw [MonoidHom.mem_ker] at this ⊢
        simpa [ψ] using this
      · intro x y hxy
        apply Subtype.ext; apply Subtype.ext
        have := congrArg Subtype.val hxy
        simpa using this
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
    have h3 : Nat.card (K ⧸ ψ.ker) = Nat.card ψ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    rw [h3] at h2
    have hr : Nat.card ψ.range ≤ Nat.card (powMonoidHom p : A →* A).ker :=
      Subgroup.card_le_of_le hrange
    calc Nat.card K = Nat.card ψ.range * Nat.card ψ.ker := h2
      _ ≤ Nat.card (powMonoidHom p : A →* A).ker *
            Nat.card (powMonoidHom p : A →* A).ker ^ j :=
          Nat.mul_le_mul hr (hkerle.trans ih)
      _ = Nat.card (powMonoidHom p : A →* A).ker ^ (j + 1) := by ring

end OMA.CLH3

open OMA.CLH3 in
theorem OMA.solution :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2.H3 := by
  intro p _ hp B hBfin hBp
  intro b
  obtain ⟨β, hβ⟩ := (IsPGroup.iff_card (p := p) (G := B)).mp hBp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    rcases (Fact.out : p.Prime).eq_two_or_odd' with h | h
    · exact absurd h hp
    · obtain ⟨m, hm⟩ := h; omega
  have hNpos : 1 ≤ Nat.card B := Nat.card_pos
  set D := Nat.card B * Nat.card B with hD
  refine ⟨D + 1, 4 * ((p : ℝ) ^ ((D + 1) * (D + 1)) + (3 / 2 : ℝ) ^ (D + 1)), by positivity, ?_⟩
  intro A _ _ t E
  have ht1 : 1 ≤ t := Nat.card_pos
  -- bound on surjections
  have : Finite (A →* B) := Finite.of_injective _ DFunLike.coe_injective
  have hS : Nat.card {f : A →* B // Function.Surjective f} ≤ t ^ D := by
    have hβN : β ≤ Nat.card B := by
      have := Nat.lt_pow_self (n := β) (Fact.out : p.Prime).one_lt
      omega
    calc Nat.card {f : A →* B // Function.Surjective f} ≤ Nat.card (A →* B) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ ≤ Nat.card (A ⧸ (powMonoidHom (Nat.card B) : A →* A).range) ^ Nat.card B :=
          card_hom_le A B
      _ = Nat.card (powMonoidHom (Nat.card B) : A →* A).ker ^ Nat.card B := by
          rw [card_quot_range]
      _ ≤ (t ^ β) ^ Nat.card B := by
          apply Nat.pow_le_pow_left
          rw [hβ]; exact card_ker_pow_le A p β
      _ = t ^ (β * Nat.card B) := by rw [← pow_mul]
      _ ≤ t ^ D := Nat.pow_le_pow_right ht1 (by rw [hD]; exact Nat.mul_le_mul_right _ hβN)
  have hEb : E b ≤ (t : ℝ) ^ D := by
    have hb : b ≤ D := by
      have h1 : b ≤ Nat.card (powMonoidHom p : B →* B).ker := Nat.log_le_self _ _
      have h2 : Nat.card (powMonoidHom p : B →* B).ker ≤ Nat.card B :=
        Subgroup.card_le_card_group _
      have h3 : Nat.card B ≤ D := by rw [hD]; nlinarith
      omega
    have hnat : (∏ i ∈ Finset.range b, (t - p ^ i) : ℕ) ≤ t ^ D := by
      calc (∏ i ∈ Finset.range b, (t - p ^ i) : ℕ) ≤ ∏ _i ∈ Finset.range b, t :=
            Finset.prod_le_prod' (fun i _ => Nat.sub_le _ _)
        _ = t ^ b := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ t ^ D := Nat.pow_le_pow_right ht1 hb
    show ((∏ i ∈ Finset.range b, (t - p ^ i) : ℕ) : ℝ) ≤ (t : ℝ) ^ D
    exact_mod_cast hnat
  have hEb0 : 0 ≤ E b := by positivity
  have hEk0 : 0 ≤ E (D + 1) := by positivity
  set T : ℝ := (t : ℝ) with hT
  have hT1 : (1 : ℝ) ≤ T := by rw [hT]; exact_mod_cast ht1
  have hSr : (Nat.card {f : A →* B // Function.Surjective f} : ℝ) ≤ T ^ D := by
    rw [hT]; exact_mod_cast hS
  have hS0 : (0 : ℝ) ≤ (Nat.card {f : A →* B // Function.Surjective f} : ℝ) := by positivity
  -- left side ≤ 4 T^(D+1)
  have hL : (T + 1) * |(Nat.card {f : A →* B // Function.Surjective f} : ℝ) - E b| ≤
      4 * T ^ (D + 1) := by
    have habs : |(Nat.card {f : A →* B // Function.Surjective f} : ℝ) - E b| ≤ 2 * T ^ D := by
      rw [abs_le]; constructor <;> linarith
    have hTD : 0 ≤ T ^ D := by positivity
    calc (T + 1) * |(Nat.card {f : A →* B // Function.Surjective f} : ℝ) - E b|
        ≤ (T + 1) * (2 * T ^ D) := by
          apply mul_le_mul_of_nonneg_left habs; linarith
      _ ≤ (2 * T) * (2 * T ^ D) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = 4 * T ^ (D + 1) := by ring
  refine hL.trans ?_
  have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ ((D + 1) * (D + 1)) := by positivity
  have h32 : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (D + 1) := by positivity
  by_cases hbig : p ^ (D + 1) ≤ t
  · -- every factor is at least 2t/3
    have hfac : ∀ i ∈ Finset.range (D + 1), 2 * t ≤ 3 * (t - p ^ i) := by
      intro i hi
      have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : p ^ i ≤ p ^ D := Nat.pow_le_pow_right (by omega) hi'
      have h2 : 3 * p ^ D ≤ p ^ (D + 1) := by rw [pow_succ]; nlinarith [Nat.one_le_pow D p (by omega)]
      omega
    have hprod : (2 * t) ^ (D + 1) ≤ 3 ^ (D + 1) * (∏ i ∈ Finset.range (D + 1), (t - p ^ i) : ℕ) := by
      calc (2 * t) ^ (D + 1) = ∏ _i ∈ Finset.range (D + 1), 2 * t := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range (D + 1), 3 * (t - p ^ i) := Finset.prod_le_prod' hfac
        _ = 3 ^ (D + 1) * (∏ i ∈ Finset.range (D + 1), (t - p ^ i) : ℕ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hprodR : (2 * T) ^ (D + 1) ≤ 3 ^ (D + 1) * E (D + 1) := by
      rw [hT]; show ((2 * (t : ℝ)) ^ (D + 1) ≤ 3 ^ (D + 1) *
        ((∏ i ∈ Finset.range (D + 1), (t - p ^ i) : ℕ) : ℝ))
      exact_mod_cast hprod
    have hTk : T ^ (D + 1) ≤ (3 / 2 : ℝ) ^ (D + 1) * E (D + 1) := by
      have e1 : (2 * T) ^ (D + 1) = 2 ^ (D + 1) * T ^ (D + 1) := by ring
      have e2 : (3 / 2 : ℝ) ^ (D + 1) * 2 ^ (D + 1) = 3 ^ (D + 1) := by
        rw [← mul_pow]; norm_num
      have h2pos : (0 : ℝ) < 2 ^ (D + 1) := by positivity
      rw [e1] at hprodR
      have : 2 ^ (D + 1) * T ^ (D + 1) ≤ 2 ^ (D + 1) * ((3 / 2 : ℝ) ^ (D + 1) * E (D + 1)) := by
        calc 2 ^ (D + 1) * T ^ (D + 1) ≤ 3 ^ (D + 1) * E (D + 1) := hprodR
          _ = 2 ^ (D + 1) * ((3 / 2 : ℝ) ^ (D + 1) * E (D + 1)) := by rw [← e2]; ring
      exact le_of_mul_le_mul_left this h2pos
    calc 4 * T ^ (D + 1) ≤ 4 * ((3 / 2 : ℝ) ^ (D + 1) * E (D + 1)) := by linarith
      _ ≤ 4 * ((p : ℝ) ^ ((D + 1) * (D + 1)) + (3 / 2 : ℝ) ^ (D + 1)) * (1 + E (D + 1)) := by
          nlinarith [mul_nonneg hp0 hEk0, mul_nonneg h32 hEk0]
  · push Not at hbig
    have hTsmall : T ^ (D + 1) ≤ (p : ℝ) ^ ((D + 1) * (D + 1)) := by
      have hnat : t ^ (D + 1) ≤ p ^ ((D + 1) * (D + 1)) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left hbig.le _
      rw [hT]; exact_mod_cast hnat
    calc 4 * T ^ (D + 1) ≤ 4 * ((p : ℝ) ^ ((D + 1) * (D + 1))) := by linarith
      _ ≤ 4 * ((p : ℝ) ^ ((D + 1) * (D + 1)) + (3 / 2 : ℝ) ^ (D + 1)) * (1 + E (D + 1)) := by
          nlinarith [mul_nonneg hp0 hEk0, mul_nonneg h32 hEk0]
