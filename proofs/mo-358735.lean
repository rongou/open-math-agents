import OMAStatements.S_mo_358735
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.CommRing

namespace OMA.P_mo_358735

open OMA.S_mo_358735

/-! ## Part 1: Rank-1 Koszul Complex Exactness iff Non-Zero-Divisor -/

private theorem part1_proof : part1_koszul_rank1_iff_regular := by
  intro R _ f
  constructor
  · intro ⟨hinj, _⟩
    exact hinj
  · intro hreg
    refine ⟨hreg, fun y => ?_⟩
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩

/-! ## Part 2: Rank-2 Koszul Complex Exactness for Regular Sequences -/

private theorem part2_proof : part2_koszul_rank2_regular_seq_exact := by
  intro R _ f₁ f₂
  refine ⟨?_, ?_, ?_⟩
  · intro c
    unfold koszulD1 koszulD2
    ring
  · intro y
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨(a, b), ?_⟩
      unfold koszulD1
      ring
    · rintro ⟨⟨a, b⟩, rfl⟩
      refine ⟨a, b, ?_⟩
      unfold koszulD1
      ring
  · intro ⟨hreg1, hreg2⟩
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ heq
      have h2 : f₁ * c₁ = f₁ * c₂ := congrArg Prod.snd heq
      exact hreg1 h2
    · intro ⟨a, b⟩ hd1
      unfold koszulD1 at hd1
      dsimp only at hd1
      let I₁ := Ideal.span ({f₁} : Set R)
      have hsmul0 : f₂ • Ideal.Quotient.mk I₁ b = f₂ • (0 : R ⧸ I₁) := by
        rw [smul_zero]
        change Ideal.Quotient.mk I₁ (f₂ * b) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        refine ⟨-a, ?_⟩
        linear_combination hd1
      have hb0 : Ideal.Quotient.mk I₁ b = 0 := hreg2 hsmul0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hb0
      rcases hb0 with ⟨c, hc⟩
      have ha : f₁ * a = f₁ * (-f₂ * c) := by
        linear_combination hd1 - f₂ * hc
      have ha_eq : a = -f₂ * c := hreg1 ha
      refine ⟨c, ?_⟩
      unfold koszulD2
      exact Prod.ext ha_eq.symm hc.symm

/-! ## Part 3: Localization Preserves Length-2 Regular Sequences -/

private theorem part3_proof : part3_localization_preserves_regular_seq := by
  intro R _ S f₁ f₂ ⟨hreg1, hreg2⟩
  let LS := Localization S
  let ι : R →+* LS := algebraMap R LS
  have h1 : IsSMulRegular LS (ι f₁) := by
    intro x y hxy
    have hdiff0 : ι f₁ * (x - y) = 0 := by
      have : ι f₁ * x = ι f₁ * y := hxy
      rw [mul_sub, sub_eq_zero]
      exact this
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective S (x - y)
    dsimp only at hrs
    rw [← Localization.mk_eq_mk'] at hrs
    rw [← hrs] at hdiff0
    have hmk : Localization.mk (f₁ * r) s = (0 : LS) := by
      have hι : ι f₁ = Localization.mk f₁ 1 := (Localization.mk_one_eq_algebraMap f₁).symm
      rw [hι, Localization.mk_mul, one_mul] at hdiff0
      exact hdiff0
    rw [← Localization.mk_zero (1 : S), Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hmk
    rcases hmk with ⟨t, ht⟩
    simp only [Submonoid.coe_one, one_mul, mul_zero] at ht
    have htr0 : (t : R) * r = 0 := by
      apply hreg1
      have : f₁ * ((t : R) * r) = 0 := by
        calc f₁ * ((t : R) * r) = (t : R) * (f₁ * r) := by ring
          _ = 0 := ht
      simpa using this
    have hxy0 : x - y = 0 := by
      rw [← hrs, ← Localization.mk_zero (1 : S), Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨t, by simp [htr0]⟩
    exact sub_eq_zero.mp hxy0
  have h2 : IsSMulRegular (LS ⧸ Ideal.span ({ι f₁} : Set LS)) (ι f₂) := by
    let IL := Ideal.span ({ι f₁} : Set LS)
    let I₁ := Ideal.span ({f₁} : Set R)
    intro q₁ q₂ hq
    have hq_diff : ι f₂ • (q₁ - q₂) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact hq
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q₁ - q₂)
    rw [← hx] at hq_diff
    change Ideal.Quotient.mk IL (ι f₂ * x) = 0 at hq_diff
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq_diff
    rcases hq_diff with ⟨y, hy⟩
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective S x
    obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.mk'_surjective S y
    dsimp only at hrs huv
    rw [← Localization.mk_eq_mk'] at hrs huv
    rw [← hrs, ← huv] at hy
    have hι1 : ι f₁ = Localization.mk f₁ 1 := (Localization.mk_one_eq_algebraMap f₁).symm
    have hι2 : ι f₂ = Localization.mk f₂ 1 := (Localization.mk_one_eq_algebraMap f₂).symm
    rw [hι1, hι2, Localization.mk_mul, Localization.mk_mul, one_mul, one_mul] at hy
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hy
    rcases hy with ⟨t, ht⟩
    have hmod1 : f₂ • Ideal.Quotient.mk I₁ ((t : R) * (v : R) * r) = f₂ • (0 : R ⧸ I₁) := by
      rw [smul_zero]
      change Ideal.Quotient.mk I₁ (f₂ * ((t : R) * (v : R) * r)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨(t : R) * (s : R) * u, ?_⟩
      have ht' : (t : R) * ((v : R) * (f₂ * r)) = (t : R) * ((s : R) * (f₁ * u)) := ht
      linear_combination ht'
    have hmem1 : Ideal.Quotient.mk I₁ ((t : R) * (v : R) * r) = 0 := hreg2 hmod1
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmem1
    rcases hmem1 with ⟨w, hw⟩
    have hx_mem : x ∈ IL := by
      rw [Ideal.mem_span_singleton]
      refine ⟨Localization.mk w (t * v * s), ?_⟩
      rw [← hrs, hι1, Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [Submonoid.coe_one, one_mul, Submonoid.coe_mul]
      linear_combination (s : R) * hw
    have hdiff0 : q₁ - q₂ = 0 := by
      rw [← hx, Ideal.Quotient.eq_zero_iff_mem]
      exact hx_mem
    exact sub_eq_zero.mp hdiff0
  exact ⟨h1, h2⟩

/-! ## Part 4: Concrete Polynomial-Ring Witnesses -/

private theorem mem_span_X0_iff (p : MvPolynomial (Fin 3) ℚ) :
    p ∈ Ideal.span ({MvPolynomial.X (0 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ)) ↔
      MvPolynomial.eval₂ MvPolynomial.C
        (![0, MvPolynomial.X (1 : Fin 3), MvPolynomial.X (2 : Fin 3)] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) p = 0 := by
  let ψ : MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (![0, MvPolynomial.X (1 : Fin 3), MvPolynomial.X (2 : Fin 3)] :
        Fin 3 → MvPolynomial (Fin 3) ℚ)
  change p ∈ Ideal.span _ ↔ ψ p = 0
  constructor
  · intro hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    have hX0 : ψ (MvPolynomial.X (0 : Fin 3)) = 0 := by simp [ψ]
    rw [hX0, zero_mul]
  · intro hψ
    have hdiff : p - ψ p ∈ Ideal.span ({MvPolynomial.X (0 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ)) := by
      rw [MvPolynomial.as_sum p, map_sum, ← Finset.sum_sub_distrib]
      apply Submodule.sum_mem
      intro e _
      by_cases he0 : e 0 = 0
      · have hfix : ψ (MvPolynomial.monomial e (MvPolynomial.coeff e p)) =
            MvPolynomial.monomial e (MvPolynomial.coeff e p) := by
          simp only [ψ, MvPolynomial.eval₂Hom_monomial]
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three]
          simp [he0]
        rw [hfix, sub_self]
        exact Ideal.zero_mem _
      · have hzero : ψ (MvPolynomial.monomial e (MvPolynomial.coeff e p)) = 0 := by
          simp only [ψ, MvPolynomial.eval₂Hom_monomial]
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
          simp [zero_pow he0]
        rw [hzero, sub_zero, Ideal.mem_span_singleton]
        have hge : 1 ≤ e 0 := Nat.pos_of_ne_zero he0
        have he_eq : e = Finsupp.single (0 : Fin 3) 1 + (e - Finsupp.single (0 : Fin 3) 1) := by
          ext i
          fin_cases i
          · change e 0 = (Finsupp.single (0 : Fin 3) 1) 0 + (e 0 - (Finsupp.single (0 : Fin 3) 1) 0)
            rw [Finsupp.single_eq_same]; omega
          · simp
          · simp
        refine ⟨MvPolynomial.monomial (e - Finsupp.single (0 : Fin 3) 1) (MvPolynomial.coeff e p), ?_⟩
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← he_eq]
    rwa [hψ, sub_zero] at hdiff

private theorem mem_span_X0_X1_iff (p : MvPolynomial (Fin 3) ℚ) :
    p ∈ Ideal.span ({MvPolynomial.X (0 : Fin 3), MvPolynomial.X (1 : Fin 3)} :
      Set (MvPolynomial (Fin 3) ℚ)) ↔
      MvPolynomial.eval₂ MvPolynomial.C
        (![0, 0, MvPolynomial.X (2 : Fin 3)] : Fin 3 → MvPolynomial (Fin 3) ℚ) p = 0 := by
  let ψ : MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (![0, 0, MvPolynomial.X (2 : Fin 3)] : Fin 3 → MvPolynomial (Fin 3) ℚ)
  change p ∈ Ideal.span _ ↔ ψ p = 0
  constructor
  · intro hp
    rw [Ideal.mem_span_pair] at hp
    rcases hp with ⟨a, b, rfl⟩
    have hX0 : ψ (MvPolynomial.X (0 : Fin 3)) = 0 := by simp [ψ]
    have hX1 : ψ (MvPolynomial.X (1 : Fin 3)) = 0 := by simp [ψ]
    simp [map_add, map_mul, hX0, hX1]
  · intro hψ
    have hdiff : p - ψ p ∈ Ideal.span ({MvPolynomial.X (0 : Fin 3), MvPolynomial.X (1 : Fin 3)} :
        Set (MvPolynomial (Fin 3) ℚ)) := by
      rw [MvPolynomial.as_sum p, map_sum, ← Finset.sum_sub_distrib]
      apply Submodule.sum_mem
      intro e _
      by_cases he0 : e 0 = 0
      · by_cases he1 : e 1 = 0
        · have hfix : ψ (MvPolynomial.monomial e (MvPolynomial.coeff e p)) =
              MvPolynomial.monomial e (MvPolynomial.coeff e p) := by
            simp only [ψ, MvPolynomial.eval₂Hom_monomial]
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
              Fin.prod_univ_three]
            simp [he0, he1]
          rw [hfix, sub_self]
          exact Ideal.zero_mem _
        · have hzero : ψ (MvPolynomial.monomial e (MvPolynomial.coeff e p)) = 0 := by
            simp only [ψ, MvPolynomial.eval₂Hom_monomial]
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
            simp [zero_pow he1]
          rw [hzero, sub_zero, Ideal.mem_span_pair]
          have hge : 1 ≤ e 1 := Nat.pos_of_ne_zero he1
          have he_eq : e = Finsupp.single (1 : Fin 3) 1 + (e - Finsupp.single (1 : Fin 3) 1) := by
            ext i
            fin_cases i
            · simp
            · change e 1 = (Finsupp.single (1 : Fin 3) 1) 1 + (e 1 - (Finsupp.single (1 : Fin 3) 1) 1)
              rw [Finsupp.single_eq_same]; omega
            · simp
          refine ⟨0, MvPolynomial.monomial (e - Finsupp.single (1 : Fin 3) 1) (MvPolynomial.coeff e p), ?_⟩
          rw [zero_mul, zero_add, mul_comm, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
            ← he_eq]
      · have hzero : ψ (MvPolynomial.monomial e (MvPolynomial.coeff e p)) = 0 := by
          simp only [ψ, MvPolynomial.eval₂Hom_monomial]
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
          simp [zero_pow he0]
        rw [hzero, sub_zero, Ideal.mem_span_pair]
        have hge : 1 ≤ e 0 := Nat.pos_of_ne_zero he0
        have he_eq : e = Finsupp.single (0 : Fin 3) 1 + (e - Finsupp.single (0 : Fin 3) 1) := by
          ext i
          fin_cases i
          · change e 0 = (Finsupp.single (0 : Fin 3) 1) 0 + (e 0 - (Finsupp.single (0 : Fin 3) 1) 0)
            rw [Finsupp.single_eq_same]; omega
          · simp
          · simp
        refine ⟨MvPolynomial.monomial (e - Finsupp.single (0 : Fin 3) 1) (MvPolynomial.coeff e p), 0, ?_⟩
        rw [zero_mul, add_zero, mul_comm, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
          ← he_eq]
    rwa [hψ, sub_zero] at hdiff

private theorem part4_proof : part4_nonregular_koszul_and_permutation_phenomena := by
  refine ⟨?_, ?_⟩
  · let f₁ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2
    let f₂ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 * MvPolynomial.X 1
    have hf₁_ne : f₁ ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
      simp [f₁] at hev
    refine ⟨?_, ⟨(MvPolynomial.X 1, -MvPolynomial.X 0), ?_, ?_⟩⟩
    · intro c₁ c₂ heq
      have h2 : f₁ * c₁ = f₁ * c₂ := congrArg Prod.snd heq
      exact mul_left_cancel₀ hf₁_ne h2
    · unfold koszulD1
      dsimp only [f₁, f₂]
      ring
    · intro c hc
      have h1 : -f₂ * c = MvPolynomial.X (1 : Fin 2) := congrArg Prod.fst hc
      have hev := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℚ)) h1
      simp [f₂] at hev
  · let g₁ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
    let g₂ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1 * (1 - MvPolynomial.X 0)
    let g₃ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2 * (1 - MvPolynomial.X 0)
    have hX0_ne : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ℚ)) h0
      simp at hev
    have hX1_ne : (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ) ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℚ)) h0
      simp at hev
    have hX2_ne : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℚ) ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (![0, 0, 1] : Fin 3 → ℚ)) h0
      simp at hev
    have hspan_eq : Ideal.span ({g₁, g₂} : Set (MvPolynomial (Fin 3) ℚ)) =
        Ideal.span ({MvPolynomial.X (0 : Fin 3), MvPolynomial.X (1 : Fin 3)} :
          Set (MvPolynomial (Fin 3) ℚ)) := by
      apply le_antisymm
      · rw [Ideal.span_le]
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · rw [SetLike.mem_coe, Ideal.mem_span_pair]
          exact ⟨-MvPolynomial.X 1, 1, by dsimp only [g₂]; ring⟩
      · rw [Ideal.span_le]
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · rw [SetLike.mem_coe, Ideal.mem_span_pair]
          exact ⟨MvPolynomial.X 1, 1, by dsimp only [g₁, g₂]; ring⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro a b hab
      exact mul_left_cancel₀ hX0_ne hab
    · intro q₁ q₂ hq
      have hdiff : g₂ • (q₁ - q₂) = 0 := by rw [smul_sub, sub_eq_zero]; exact hq
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (q₁ - q₂)
      rw [← hp] at hdiff
      change Ideal.Quotient.mk (Ideal.span ({g₁} : Set (MvPolynomial (Fin 3) ℚ))) (g₂ * p) = 0 at hdiff
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_X0_iff] at hdiff
      have hmul : MvPolynomial.X (1 : Fin 3) *
          MvPolynomial.eval₂ MvPolynomial.C
            (![0, MvPolynomial.X (1 : Fin 3), MvPolynomial.X (2 : Fin 3)] :
              Fin 3 → MvPolynomial (Fin 3) ℚ) p = 0 := by
        simpa [g₂, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one,
          MvPolynomial.eval₂_X] using hdiff
      have hp0 := (mul_eq_zero.mp hmul).resolve_left hX1_ne
      have hp_mem : p ∈ Ideal.span ({g₁} : Set (MvPolynomial (Fin 3) ℚ)) :=
        (mem_span_X0_iff p).mpr hp0
      have hq0 : q₁ - q₂ = 0 := by rw [← hp, Ideal.Quotient.eq_zero_iff_mem]; exact hp_mem
      exact sub_eq_zero.mp hq0
    · intro q₁ q₂ hq
      have hdiff : g₃ • (q₁ - q₂) = 0 := by rw [smul_sub, sub_eq_zero]; exact hq
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (q₁ - q₂)
      rw [← hp] at hdiff
      change Ideal.Quotient.mk (Ideal.span ({g₁, g₂} : Set (MvPolynomial (Fin 3) ℚ))) (g₃ * p) = 0 at hdiff
      rw [Ideal.Quotient.eq_zero_iff_mem, hspan_eq, mem_span_X0_X1_iff] at hdiff
      have hmul : MvPolynomial.X (2 : Fin 3) *
          MvPolynomial.eval₂ MvPolynomial.C
            (![0, 0, MvPolynomial.X (2 : Fin 3)] : Fin 3 → MvPolynomial (Fin 3) ℚ) p = 0 := by
        simpa [g₃, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one,
          MvPolynomial.eval₂_X] using hdiff
      have hp0 := (mul_eq_zero.mp hmul).resolve_left hX2_ne
      have hp_mem : p ∈ Ideal.span ({g₁, g₂} : Set (MvPolynomial (Fin 3) ℚ)) := by
        rw [hspan_eq]
        exact (mem_span_X0_X1_iff p).mpr hp0
      have hq0 : q₁ - q₂ = 0 := by rw [← hp, Ideal.Quotient.eq_zero_iff_mem]; exact hp_mem
      exact sub_eq_zero.mp hq0
    · intro ⟨_, hreg_g3, _⟩
      let I₂ := Ideal.span ({g₂} : Set (MvPolynomial (Fin 3) ℚ))
      have hsmul0 : g₃ • Ideal.Quotient.mk I₂ (MvPolynomial.X (1 : Fin 3)) = g₃ • (0 : _ ⧸ I₂) := by
        rw [smul_zero]
        change Ideal.Quotient.mk I₂ (g₃ * MvPolynomial.X (1 : Fin 3)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        refine ⟨MvPolynomial.X (2 : Fin 3), ?_⟩
        dsimp only [g₂, g₃]
        ring
      have hX1_mem : Ideal.Quotient.mk I₂ (MvPolynomial.X (1 : Fin 3)) = 0 := hreg_g3 hsmul0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hX1_mem
      rcases hX1_mem with ⟨h, hh⟩
      have hev := congrArg (MvPolynomial.eval (![1, 1, 0] : Fin 3 → ℚ)) hh
      simp [g₂] at hev

end OMA.P_mo_358735

theorem OMA.solution : type_of% @OMA.S_mo_358735.main :=
  ⟨OMA.P_mo_358735.part1_proof,
   OMA.P_mo_358735.part2_proof,
   OMA.P_mo_358735.part3_proof,
   OMA.P_mo_358735.part4_proof⟩
