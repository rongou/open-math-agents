import OMAStatements.S_mo_420181
import Mathlib

-- Credit: @pankajarm
-- Uses the Mathlib Hermite-theorem machinery (Minkowski convex bodies, discriminant towers).

open Polynomial NumberField NumberField.InfinitePlace NumberField.mixedEmbedding ComplexConjugate
open scoped IntermediateField NNReal ENNReal

namespace X169A

theorem exists_prim (K : Type*) [Field K] [NumberField K] (B : ℝ≥0)
    (hB : minkowskiBound K ↑1 < (B : ℝ≥0∞)) (w₀ : InfinitePlace K) :
    ∃ a : 𝓞 K, ℚ⟮(a : K)⟯ = ⊤ ∧ (∀ w, w ≠ w₀ → w a < 1) ∧ w₀ a < (B : ℝ) + 1 := by
  classical
  by_cases hw₀ : IsReal w₀
  · have : minkowskiBound K ↑1 < MeasureTheory.volume
        (convexBodyLT K (fun w ↦ if w = w₀ then B else 1)) := by
      rw [convexBodyLT_volume, ← Finset.prod_erase_mul _ _ (Finset.mem_univ w₀)]
      simp_rw [ite_pow, one_pow]
      rw [Finset.prod_ite_eq']
      simp_rw [Finset.notMem_erase, ite_false, mult, hw₀, ite_true, one_mul, pow_one]
      calc minkowskiBound K ↑1 < (B : ℝ≥0∞) := hB
        _ = 1 * B := by rw [one_mul]
        _ ≤ convexBodyLTFactor K * B := by gcongr; exact mod_cast one_le_convexBodyLTFactor K
    obtain ⟨a, h_nz, h_le⟩ := exists_ne_zero_mem_ringOfIntegers_lt K this
    refine ⟨a, ?_, fun w hw => ?_, ?_⟩
    · exact is_primitive_element_of_infinitePlace_lt h_nz
        (fun w h_ne ↦ by convert! (if_neg h_ne) ▸ h_le w) (Or.inl hw₀)
    · have := h_le w
      rw [if_neg hw] at this
      simpa using this
    · have := h_le w₀
      rw [if_pos rfl] at this
      linarith
  · have hw₀' : IsComplex w₀ := not_isReal_iff_isComplex.mp hw₀
    have : minkowskiBound K ↑1 < MeasureTheory.volume
        (convexBodyLT' K (fun w ↦ if w = w₀ then NNReal.sqrt B else 1) ⟨w₀, hw₀'⟩) := by
      rw [convexBodyLT'_volume, ← Finset.prod_erase_mul _ _ (Finset.mem_univ w₀)]
      simp_rw [ite_pow, one_pow]
      rw [Finset.prod_ite_eq']
      simp_rw [Finset.notMem_erase, ite_false, mult, hw₀,
        ite_true, ite_false, one_mul, NNReal.sq_sqrt]
      calc minkowskiBound K ↑1 < (B : ℝ≥0∞) := hB
        _ = 1 * B := by rw [one_mul]
        _ ≤ convexBodyLT'Factor K * B := by gcongr; exact mod_cast one_le_convexBodyLT'Factor K
    obtain ⟨a, h_nz, h_le, h_le₀⟩ := exists_ne_zero_mem_ringOfIntegers_lt' K ⟨w₀, hw₀'⟩ this
    refine ⟨a, ?_, fun w hw => ?_, ?_⟩
    · exact is_primitive_element_of_infinitePlace_lt h_nz
        (fun w h_ne ↦ by convert! if_neg h_ne ▸ h_le w h_ne) (Or.inr h_le₀.1)
    · have := h_le w hw
      rw [if_neg hw] at this
      simpa using this
    · rw [if_pos rfl] at h_le₀
      dsimp only at h_le₀
      rw [← norm_embedding_eq, ← Complex.re_add_im (embedding w₀ _)]
      calc ‖((embedding w₀ (a : K)).re : ℂ) + ((embedding w₀ (a : K)).im) * Complex.I‖
          ≤ ‖((embedding w₀ (a : K)).re : ℂ)‖ + ‖((embedding w₀ (a : K)).im * Complex.I : ℂ)‖ :=
            norm_add_le _ _
        _ < 1 + B := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
          have h2 := h_le₀.2
          rw [← NNReal.coe_pow, NNReal.sq_sqrt] at h2
          exact add_lt_add h_le₀.1 h2
        _ = (B : ℝ) + 1 := by ring

theorem mink_lt (K : Type*) [Field K] [NumberField K] (h : ℕ)
    (hd : (discr K).natAbs < h ^ 2) :
    minkowskiBound K ↑1 < (((2 : ℝ≥0) ^ Module.finrank ℚ K * h : ℝ≥0) : ℝ≥0∞) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one,
    ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis]
  have hh : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0; simp at hd
    · exact h0
  have hs : NNReal.sqrt ‖discr K‖₊ < (h : ℝ≥0) := by
    rw [← NNReal.sqrt_sq (h : ℝ≥0), NNReal.sqrt_lt_sqrt, ← NNReal.coe_lt_coe, coe_nnnorm,
      Int.norm_eq_abs]
    push_cast
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hd
  calc (2 : ℝ≥0∞)⁻¹ ^ nrComplexPlaces K * ↑(NNReal.sqrt ‖discr K‖₊) * 2 ^ Module.finrank ℚ K
      ≤ 1 * ↑(NNReal.sqrt ‖discr K‖₊) * 2 ^ Module.finrank ℚ K := by
        gcongr
        exact pow_le_one₀ (by positivity) (by norm_num)
    _ < (h : ℝ≥0∞) * 2 ^ Module.finrank ℚ K := by
        rw [one_mul]
        exact ENNReal.mul_lt_mul_left (pow_ne_zero _ two_ne_zero)
          (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) (by exact_mod_cast hs)
    _ = _ := by push_cast; ring

theorem coeff_bound (K : Type*) [Field K] [NumberField K] (a : K) (w₀ : InfinitePlace K)
    (R : ℝ) (hR : 1 ≤ R) (hlt : ∀ w, w ≠ w₀ → w a < 1) (h0 : w₀ a < R) (i : ℕ) :
    ‖(minpoly ℚ a).coeff i‖ ≤ ((minpoly ℚ a).natDegree.choose i) * R ^ (mult w₀) := by
  classical
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  set p : ℂ[X] := (minpoly ℚ a).map (algebraMap ℚ ℂ) with hp
  have hcoeff : ‖(minpoly ℚ a).coeff i‖ = ‖p.coeff i‖ := by
    rw [hp, coeff_map, norm_algebraMap']
  have hdeg : p.natDegree = (minpoly ℚ a).natDegree := natDegree_map _
  rw [hcoeff, ← hdeg]
  refine (norm_coeff_le_choose_mul_mahlerMeasure i p).trans ?_
  gcongr
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  have hmonic : p.Monic := (minpoly.monic hint).map _
  rw [hmonic.leadingCoeff, norm_one, one_mul]
  have hnd : p.roots.Nodup := nodup_roots ((minpoly.irreducible hint).separable.map)
  set z₀ : ℂ := w₀.embedding a with hz₀
  let T : Finset ℂ := if IsReal w₀ then {z₀} else {z₀, conj z₀}
  have hT : T.card ≤ mult w₀ := by
    by_cases hw : IsReal w₀
    · simp [T, hw, mult]
    · simp only [T, hw, if_false, mult]
      exact Finset.card_insert_le _ _
  have hroot : ∀ z ∈ p.roots, max 1 ‖z‖ ≤ if z ∈ T then R else 1 := by
    intro z hz
    have hz' : z ∈ (minpoly ℚ a).rootSet ℂ := by
      rw [rootSet_def, aroots_def, Finset.mem_coe, Multiset.mem_toFinset]
      exact hz
    rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ a] at hz'
    obtain ⟨φ, rfl⟩ := hz'
    by_cases hφ : InfinitePlace.mk φ = w₀
    · have hn : ‖φ a‖ < R := by
        rw [← InfinitePlace.apply, hφ]; exact h0
      have hmem : φ a ∈ T := by
        have := (InfinitePlace.mk_eq_iff (φ := w₀.embedding) (ψ := φ)).mp
          (by rw [InfinitePlace.mk_embedding, hφ])
        by_cases hw : IsReal w₀
        · have hr : ComplexEmbedding.conjugate w₀.embedding = w₀.embedding :=
            ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw)
          rw [hr, or_self] at this
          simp [T, hw, ← this, z₀]
        · simp only [T, hw, if_false, Finset.mem_insert, Finset.mem_singleton]
          rcases this with h | h
          · left; rw [← h]
          · right; rw [← h]; rfl
      rw [if_pos hmem]
      exact max_le hR hn.le
    · have hn : ‖φ a‖ < 1 := by
        rw [← InfinitePlace.apply]; exact hlt _ hφ
      have : max 1 ‖φ a‖ = 1 := max_eq_left hn.le
      rw [this]
      split_ifs <;> linarith
  calc (p.roots.map (fun a ↦ max 1 ‖a‖)).prod = ∏ z ∈ p.roots.toFinset, max 1 ‖z‖ := by
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
    _ ≤ ∏ z ∈ p.roots.toFinset, (if z ∈ T then R else 1) :=
        Finset.prod_le_prod (fun _ _ => by positivity)
          (fun z hz => hroot z (Multiset.mem_toFinset.mp hz))
    _ = R ^ (p.roots.toFinset.filter (· ∈ T)).card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    _ ≤ R ^ T.card := by
        apply pow_le_pow_right₀ hR
        apply Finset.card_le_card
        intro z hz
        exact (Finset.mem_filter.mp hz).2
    _ ≤ R ^ mult w₀ := pow_le_pow_right₀ hR hT


theorem tower_le (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    (discr K).natAbs ^ Module.finrank K L ≤ (discr L).natAbs := by
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero L)) (Dvd.intro_left _ h.symm)

theorem root_mem (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [Normal ℚ M]
    (x : AlgebraicClosure ℚ) (hx : x ∈ M) (z : AlgebraicClosure ℚ)
    (hz : aeval z (minpoly ℚ x) = 0) : z ∈ M := by
  set y : M := ⟨x, hx⟩
  have hy : minpoly ℚ y = minpoly ℚ x := by
    exact IntermediateField.minpoly_eq y
  have hs := Normal.splits (F := ℚ) (K := M) inferInstance y
  have hint : IsIntegral ℚ y := Normal.isIntegral inferInstance y
  have hq0 : minpoly ℚ x ≠ 0 := hy ▸ minpoly.ne_zero hint
  have hz' : z ∈ (((minpoly ℚ y).map (algebraMap ℚ M)).map
      (algebraMap M (AlgebraicClosure ℚ))).roots := by
    rw [map_map, ← IsScalarTower.algebraMap_eq, hy, mem_roots (map_ne_zero hq0), IsRoot,
      eval_map, ← aeval_def, hz]
  rw [hs.roots_map_of_injective (algebraMap M (AlgebraicClosure ℚ)).injective,
    Multiset.mem_map] at hz'
  obtain ⟨m, -, rfl⟩ := hz'
  exact m.2

theorem key (n : ℕ) (hn : n = 5 ∨ n = 6) (L : Type*) [Field L] [NumberField L]
    (f : ℚ[X]) (hf : Irreducible f) (hfd : f.natDegree = n) [IsSplittingField ℚ L f]
    (hL : Module.finrank ℚ L = n.factorial) :
    ∃ β : L, ∃ g : ℤ[X], g.Monic ∧ g.map (algebraMap ℤ ℚ) = minpoly ℚ β ∧ g.natDegree = n ∧
      (∀ i, |g.coeff i| ≤ (OMA.S_mo_420181.coeffBound n (discr L) : ℤ)) ∧
      ∃ α : L, aeval α f = 0 ∧ α ∈ ℚ⟮β⟯ := by
  classical
  have hn0 : 0 < n := by omega
  obtain ⟨α, hα⟩ : ∃ α : L, aeval α f = 0 := by
    have hs := IsSplittingField.splits L f
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by
      rw [degree_map, degree_eq_natDegree hf.ne_zero, hfd]; exact_mod_cast hn0.ne')
    exact ⟨x, by rwa [aeval_def, eval₂_eq_eval_map]⟩
  have hαint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hmin : (minpoly ℚ α).natDegree = n := by
    rw [← minpoly.eq_of_irreducible hf hα,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)), hfd]
  set K : IntermediateField ℚ L := ℚ⟮α⟯ with hKdef
  have hK : Module.finrank ℚ K = n := by rw [IntermediateField.adjoin.finrank hαint, hmin]
  have hKL : Module.finrank K L = n.factorial / n := by
    have := Module.finrank_mul_finrank ℚ K L
    rw [hK, hL] at this
    rw [← this, Nat.mul_div_cancel_left _ hn0]
  set m := n.factorial / n with hm
  have hm0 : 0 < m := by rcases hn with rfl | rfl <;> decide
  set h := Nat.nthRoot (2 * m) (discr L).natAbs + 1 with hh
  have hht : OMA.S_mo_420181.height n (discr L) = h := rfl
  have hlt := Nat.lt_pow_nthRoot_add_one (n := 2 * m) (by omega) (discr L).natAbs
  rw [← hh] at hlt
  have htw := tower_le K L
  rw [hKL] at htw
  have hdK : (discr K).natAbs < h ^ 2 := by
    have h1 : (discr K).natAbs ^ m < (h ^ 2) ^ m := by
      exact lt_of_le_of_lt htw (by rw [← pow_mul]; exact hlt)
    exact lt_of_pow_lt_pow_left₀ m (Nat.zero_le _) h1
  have hB := mink_lt K h hdK
  rw [hK] at hB
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : InfinitePlace K, n = 5 → IsReal w₀ := by
    rcases hn with rfl | rfl
    · have hc := card_add_two_mul_card_eq_rank K
      rw [hK] at hc
      have hpos : 0 < nrRealPlaces K := by omega
      obtain ⟨⟨w, hw⟩⟩ := Fintype.card_pos_iff.mp hpos
      exact ⟨w, fun _ => hw⟩
    · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
      exact ⟨w, fun h => by omega⟩
  obtain ⟨a, hprim, hlt1, hlt0⟩ := exists_prim K _ hB w₀
  set β : L := ((a : K) : L) with hβ
  have haint : IsIntegral ℤ (a : K) := a.isIntegral_coe
  have hβint : IsIntegral ℤ β := haint.map (IsScalarTower.toAlgHom ℤ K L)
  have hminβ : minpoly ℚ β = minpoly ℚ (a : K) := (IntermediateField.minpoly_eq (a : K)).symm
  have hdega : (minpoly ℚ (a : K)).natDegree = n := by
    rw [← hK]; exact (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (a : K)).mp hprim
  have hgmap : (minpoly ℤ β).map (algebraMap ℤ ℚ) = minpoly ℚ β :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβint).symm
  have hgmon : (minpoly ℤ β).Monic := minpoly.monic hβint
  refine ⟨β, minpoly ℤ β, hgmon, hgmap, ?_, ?_, α, hα, ?_⟩
  · rw [← hgmon.natDegree_map (algebraMap ℤ ℚ), hgmap, hminβ, hdega]
  · intro i
    set R : ℝ := (2 : ℝ) ^ n * h + 1 with hR
    have hR1 : 1 ≤ R := by rw [hR]; have : (0:ℝ) ≤ 2 ^ n * h := by positivity
                           linarith
    have hlt0' : w₀ (a : K) < R := by
      rw [hR]; convert hlt0 using 2; push_cast; ring
    have hb := coeff_bound K (a : K) w₀ R hR1 hlt1 hlt0' i
    have hc : (((minpoly ℤ β).coeff i : ℤ) : ℚ) = (minpoly ℚ (a : K)).coeff i := by
      rw [← hminβ, ← hgmap, coeff_map]; simp
    rw [← hc, hdega, Int.norm_cast_rat, Int.norm_eq_abs] at hb
    set e : ℕ := if n = 5 then 1 else 2 with he
    have hmult : mult w₀ ≤ e := by
      rcases hn with rfl | rfl
      · simp [mult, hw₀ rfl, he]
      · simp only [mult, he]; split_ifs <;> omega
    have hfin : (|(minpoly ℤ β).coeff i| : ℝ) ≤
        ((OMA.S_mo_420181.coeffBound n (discr L) : ℕ) : ℝ) := by
      unfold OMA.S_mo_420181.coeffBound
      rw [hht, ← he]
      push_cast
      calc (|(minpoly ℤ β).coeff i| : ℝ) ≤ (n.choose i : ℝ) * R ^ mult w₀ := by
            exact_mod_cast hb
        _ ≤ (n.choose (n / 2) : ℝ) * ((2 : ℝ) ^ n * h + 2) ^ e := by
            gcongr
            · exact_mod_cast Nat.choose_le_middle i n
            · calc R ^ mult w₀ ≤ R ^ e := pow_le_pow_right₀ hR1 hmult
                _ ≤ ((2 : ℝ) ^ n * h + 2) ^ e := by
                  gcongr
                  rw [hR]; linarith
        _ = ((2 : ℝ) ^ n * h + 2) ^ e * (n.choose (n / 2) : ℝ) := by ring
    exact_mod_cast hfin
  · have hle : ℚ⟮β⟯ ≤ K := IntermediateField.adjoin_simple_le_iff.mpr (a : K).2
    have hfr : Module.finrank ℚ ℚ⟮β⟯ = Module.finrank ℚ K := by
      rw [IntermediateField.adjoin.finrank (hβint.tower_top), hK, hminβ, hdega]
    have hx := IntermediateField.eq_of_le_of_finrank_eq hle hfr
    rw [hx]
    exact IntermediateField.mem_adjoin_simple_self ℚ α

noncomputable def polyOf (n : ℕ) (v : Fin n → ℤ) : ℚ[X] :=
  X ^ n + ∑ i : Fin n, C ((v i : ℤ) : ℚ) * X ^ (i : ℕ)

theorem fields_facts (n : ℕ) (D : ℤ) (E : IntermediateField ℚ (AlgebraicClosure ℚ))
    (hE : E ∈ OMA.S_mo_420181.fields n D) :
    ∃ _ : NumberField E, discr E = D ∧ Normal ℚ E ∧ Module.finrank ℚ E = n.factorial ∧
      ∃ f : ℚ[X], Irreducible f ∧ f.natDegree = n ∧ f.IsSplittingField ℚ E := by
  obtain ⟨hnf, hd, ⟨f, hirr, hdeg, hsp⟩, ⟨e⟩⟩ := hE
  have hgal : IsGalois ℚ E := IsGalois.of_separable_splitting_field hirr.separable
  refine ⟨hnf, hd, inferInstance, ?_, f, hirr, hdeg, hsp⟩
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

theorem enc (n : ℕ) (hn : n = 5 ∨ n = 6) (D : ℤ) (E : IntermediateField ℚ (AlgebraicClosure ℚ))
    (hE : E ∈ OMA.S_mo_420181.fields n D) :
    ∃ v : Fin n → ℤ, (∀ i, |v i| ≤ (OMA.S_mo_420181.coeffBound n D : ℤ)) ∧
      E = IntermediateField.adjoin ℚ ((polyOf n v).rootSet (AlgebraicClosure ℚ)) := by
  obtain ⟨hnf, hd, hnorm, hfin, f, hirr, hdeg, hsp⟩ := fields_facts n D E hE
  obtain ⟨β, g, hgmon, hgmap, hgdeg, hgc, α, hα, hαβ⟩ := key n hn E f hirr hdeg hfin
  rw [hd] at hgc
  refine ⟨fun i => g.coeff i, fun i => hgc i, ?_⟩
  have hq : polyOf n (fun i => g.coeff i) = minpoly ℚ (β : AlgebraicClosure ℚ) := by
    have hgm : g.map (algebraMap ℤ ℚ) = minpoly ℚ (β : AlgebraicClosure ℚ) :=
      hgmap.trans (IntermediateField.minpoly_eq β)
    rw [← hgm, polyOf]
    conv_rhs => rw [hgmon.as_sum, hgdeg]
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
      Polynomial.map_mul, eq_intCast]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => C ((g.coeff i : ℤ) : ℚ) * X ^ i) n]
    simp
  rw [hq]
  set M := IntermediateField.adjoin ℚ
    ((minpoly ℚ (β : AlgebraicClosure ℚ)).rootSet (AlgebraicClosure ℚ)) with hM
  have hβint : IsIntegral ℚ (β : AlgebraicClosure ℚ) :=
    (Algebra.IsIntegral.isIntegral (R := ℚ) β).map E.val
  apply le_antisymm
  · -- E ≤ M
    have hsplit : ((minpoly ℚ (β : AlgebraicClosure ℚ)).map
        (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
    have : IsSplittingField ℚ M (minpoly ℚ (β : AlgebraicClosure ℚ)) :=
      IntermediateField.adjoin_rootSet_isSplittingField hsplit
    have hMn : Normal ℚ M := Normal.of_isSplittingField (minpoly ℚ (β : AlgebraicClosure ℚ))
    have hβM : (β : AlgebraicClosure ℚ) ∈ M := by
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet]
      exact ⟨minpoly.ne_zero hβint, minpoly.aeval ℚ _⟩
    have hαM : (α : AlgebraicClosure ℚ) ∈ M := by
      have hβM' : β ∈ M.comap E.val := hβM
      have hle : ℚ⟮β⟯ ≤ M.comap E.val := IntermediateField.adjoin_simple_le_iff.mpr hβM'
      exact hle hαβ
    have hroots : f.rootSet (AlgebraicClosure ℚ) ⊆ M := by
      intro z hz
      rw [mem_rootSet] at hz
      apply root_mem M (α : AlgebraicClosure ℚ) hαM z
      have hαA : aeval (α : AlgebraicClosure ℚ) f = 0 := by
        rw [show (α : AlgebraicClosure ℚ) = E.val α from rfl, Polynomial.aeval_algHom_apply,
          show aeval α f = 0 from hα, map_zero]
      rw [← minpoly.eq_of_irreducible hirr hαA, map_mul, hz.2, zero_mul]
    have hsp' : @IsSplittingField ℚ E _ _ (IntermediateField.algebra' E) f := hsp
    have hrange := IsSplittingField.adjoin_rootSet_eq_range E f E.val
    intro x hx
    have hx' : x ∈ E.val.range := ⟨⟨x, hx⟩, rfl⟩
    rw [← hrange] at hx'
    exact (Algebra.adjoin_le hroots) hx'
  · -- M ≤ E
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [mem_rootSet] at hz
    exact root_mem E (β : AlgebraicClosure ℚ) β.2 z hz.2

theorem final' : type_of% @OMA.S_mo_420181.main := by
  intro n D hn
  classical
  set C := OMA.S_mo_420181.coeffBound n D with hC
  let S : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(C : ℤ)) C)
  have hS : S.card = (2 * C + 1) ^ n := by
    simp only [S, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  let F : IntermediateField ℚ (AlgebraicClosure ℚ) → (Fin n → ℤ) := fun E =>
    if h : E ∈ OMA.S_mo_420181.fields n D then Classical.choose (enc n hn D E h) else 0
  have hFspec : ∀ E (h : E ∈ OMA.S_mo_420181.fields n D), F E ∈ S ∧
      E = IntermediateField.adjoin ℚ ((polyOf n (F E)).rootSet (AlgebraicClosure ℚ)) := by
    intro E h
    have hc := Classical.choose_spec (enc n hn D E h)
    have hFE : F E = Classical.choose (enc n hn D E h) := dif_pos h
    rw [hFE]
    refine ⟨?_, hc.2⟩
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    exact abs_le.mp (hc.1 i)
  have hmaps : Set.MapsTo F (OMA.S_mo_420181.fields n D) S := fun E h => (hFspec E h).1
  have hinj : Set.InjOn F (OMA.S_mo_420181.fields n D) := by
    intro E₁ h₁ E₂ h₂ heq
    rw [(hFspec E₁ h₁).2, (hFspec E₂ h₂).2, heq]
  refine ⟨Set.Finite.of_injOn hmaps hinj S.finite_toSet, ?_, ?_, ?_⟩
  · calc (OMA.S_mo_420181.fields n D).ncard ≤ (↑S : Set (Fin n → ℤ)).ncard :=
          Set.ncard_le_ncard_of_injOn F hmaps hinj S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
      _ = _ := hS
  · intro E₁ h₁ E₂ h₂
    constructor
    · rintro ⟨σ⟩
      obtain ⟨_, _, hnorm, _⟩ := fields_facts n D E₁ h₁
      let φ : E₁ →ₐ[ℚ] AlgebraicClosure ℚ := E₂.val.comp σ.toAlgHom
      have hnorm' : @Normal ℚ E₁ _ _ (IntermediateField.algebra' E₁) := hnorm
      have h1 : φ.fieldRange = E₁ := AlgHom.fieldRange_of_normal φ
      have h2 : φ.fieldRange = E₂ := by
        ext x
        rw [AlgHom.mem_fieldRange]
        constructor
        · rintro ⟨y, rfl⟩
          exact (σ y).2
        · intro hx
          refine ⟨σ.symm ⟨x, hx⟩, ?_⟩
          show ((σ (σ.symm ⟨x, hx⟩) : E₂) : AlgebraicClosure ℚ) = x
          rw [AlgEquiv.apply_symm_apply]
      rw [← h1, h2]
    · rintro rfl
      exact ⟨AlgEquiv.refl⟩
  · intro L _ _ hd hf hgal
    obtain ⟨f, hirr, hdeg, hsp⟩ := hf
    obtain ⟨g⟩ := hgal
    let φ : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    let e : L ≃ₐ[ℚ] φ.fieldRange := AlgEquiv.ofInjectiveField φ
    have hfd : FiniteDimensional ℚ φ.fieldRange := LinearEquiv.finiteDimensional e.toLinearEquiv
    have hnf : NumberField φ.fieldRange := @NumberField.mk _ _ inferInstance hfd
    refine ⟨φ.fieldRange, ⟨hnf, ?_, ⟨f, hirr, hdeg, IsSplittingField.of_algEquiv (p := f) (f := e)⟩,
      ⟨e.autCongr.symm.trans g⟩⟩, ⟨e⟩⟩
    rw [← discr_eq_discr_of_algEquiv L e, hd]

end X169A

theorem OMA.solution : type_of% @OMA.S_mo_420181.main := X169A.final'
