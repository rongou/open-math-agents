import OMAStatements.S_mo_198533

open OMA.S_mo_198533
open Matrix

namespace OMA.P_mo_198533

variable {k K L : Type*} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]

lemma descend (π : DoubleCover k K L) (z : L) (hz : π.involution z = z) :
    ∃ y : K, algebraMap K L y = z := by
  letI := Subalgebra.isSimpleOrder_of_finrank_prime K L (π.degree ▸ Nat.prime_two : (Module.finrank K L).Prime)
  let A := AlgHom.equalizer π.involution.toAlgHom (AlgEquiv.refl : L ≃ₐ[K] L).toAlgHom
  have hmem : z ∈ A := hz
  rcases IsSimpleOrder.eq_bot_or_eq_top A with h | h
  · rw [h, Algebra.mem_bot] at hmem
    exact hmem
  · exfalso
    apply π.nontrivial_involution
    apply AlgEquiv.ext
    intro x
    have hx : x ∈ A := h.symm ▸ Algebra.mem_top
    exact hx

lemma ord_coe (p : Place k K) (a : K) (ha : a ≠ 0) :
    (p.order a : WithTop ℤ) = p.valuation a :=
  WithTop.coe_untop₀_of_ne_top (p.valuation.ne_top_iff.mpr ha)

lemma line_finite (Z : CurveField k K) (F : RankTwoBundle k K) (v : Fin 2 → K) :
    (Function.support (fun q : Place k K =>
      (min (q.valuation (((F.coordinates q : Matrix (Fin 2) (Fin 2) K) *ᵥ v) 0))
        (q.valuation (((F.coordinates q : Matrix (Fin 2) (Fin 2) K) *ᵥ v) 1))).untopD 0)).Finite := by
  refine ((F.finite_changes.union (Z.finite_divisor (v 0))).union (Z.finite_divisor (v 1))).subset ?_
  intro q hq
  by_contra hn
  simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_support, not_or, not_not] at hn
  obtain ⟨⟨hF,h0⟩,h1⟩ := hn
  apply hq
  simp only [hF, Units.val_one, one_mulVec]
  by_cases hz0 : v 0 = 0 <;> by_cases hz1 : v 1 = 0
  · simp [hz0,hz1]
  · simp [hz0, ← ord_coe q _ hz1, h1]
  · simp [hz1, ← ord_coe q _ hz0, h0]
  · simp [← ord_coe q _ hz0, ← ord_coe q _ hz1, h0,h1]

lemma pull (π : DoubleCover k K L) (F : RankTwoBundle k K) (p : Place k L)
    (s : Fin 2 → L) (j : Fin 2) :
    π.involution ((π.pullbackCoordinates F p *ᵥ s) j) =
      (π.pullbackCoordinates F p *ᵥ (π.involution ∘ s)) j := by
  change π.involution.toRingHom ((π.pullbackCoordinates F p *ᵥ s) j) = _
  rw [RingHom.map_mulVec π.involution.toRingHom]
  congr 1
  ext i l
  simp [DoubleCover.pullbackCoordinates, AlgEquiv.commutes]

lemma regular (π : DoubleCover k K L) (F : RankTwoBundle k K)
    (s : π.bundleSections F 0) (p : Place k L) (j : Fin 2) :
    0 ≤ p.valuation ((π.pullbackCoordinates F p *ᵥ (s : Fin 2 → L)) j) := by
  have h := Submodule.mem_pi.mp (Submodule.mem_comap.mp (((Submodule.mem_iInf _).mp s.property) p)) j (Set.mem_univ j)
  simpa [Place.orderIdeal] using h

lemma anti_impossible (Z : CurveField k K) (π : DoubleCover k K L)
    (F : RankTwoBundle k K) (hd : F.degree = -1) (hs : F.Stable)
    (t : Fin 2 → L) (i : Fin 2) (hi : t i ≠ 0)
    (ht : ∀ j, π.involution (t j) = -t j)
    (hr : ∀ (p : Place k L) (j : Fin 2), 0 ≤ p.valuation ((π.pullbackCoordinates F p *ᵥ t) j)) : False := by
  classical
  have hh (j : Fin 2) : π.involution (t i * t j) = t i * t j := by rw [map_mul, ht, ht, neg_mul_neg]
  choose v hv using fun j => descend π (t i * t j) (hh j)
  have hvne : v ≠ 0 := by
    intro h
    have := hv i
    rw [h] at this
    simp [hi] at this
  have hc : v i ≠ 0 := by
    intro h
    simpa [h, hi] using hv i
  let f := fun q : Place k K =>
    (min (q.valuation (((F.coordinates q : Matrix (Fin 2) (Fin 2) K) *ᵥ v) 0))
      (q.valuation (((F.coordinates q : Matrix (Fin 2) (Fin 2) K) *ᵥ v) 1))).untopD 0
  have hf : f.support.Finite := line_finite Z F v
  have hle (q : Place k K) : q.order (v i) ≤ f q * 2 := by
    obtain ⟨p, rfl⟩ := π.surjective_below q
    let M := (F.coordinates (π.below p) : Matrix (Fin 2) (Fin 2) K)
    let b := M *ᵥ v
    have hb : b ≠ 0 := fun h => hvne (mulVec_injective_of_isUnit (Units.isUnit _)
      (h.trans (mulVec_zero M).symm))
    have hm : ∃ j : Fin 2, min ((π.below p).valuation (b 0)) ((π.below p).valuation (b 1)) =
        (π.below p).valuation (b j) := by
      rcases min_choice ((π.below p).valuation (b 0)) ((π.below p).valuation (b 1)) with h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    obtain ⟨j,hj⟩ := hm
    have hjne : b j ≠ 0 := by
      intro h
      rw [h, AddValuation.map_zero] at hj
      have h0 := top_unique (hj ▸ min_le_left ((π.below p).valuation (b 0)) ((π.below p).valuation (b 1)))
      have h1 := top_unique (hj ▸ min_le_right ((π.below p).valuation (b 0)) ((π.below p).valuation (b 1)))
      apply hb
      exact funext (Fin.forall_fin_two.mpr ⟨(π.below p).valuation.top_iff.mp h0,
        (π.below p).valuation.top_iff.mp h1⟩)
    have hbj : algebraMap K L (b j) = t i * (π.pullbackCoordinates F p *ᵥ t) j := by
      rw [RingHom.map_mulVec]
      have he : (algebraMap K L) ∘ v = t i • t := funext hv
      rw [he, mulVec_smul]
      rfl
    have hval : p.valuation (algebraMap K L (v i)) ≤
        p.valuation (algebraMap K L (b j)) + p.valuation (algebraMap K L (b j)) := by
      rw [hv i, hbj]
      simp only [AddValuation.map_mul]
      have h := add_le_add_right (hr p j) (p.valuation (t i))
      simpa using add_le_add h h
    rw [π.valuation_pullback, π.valuation_pullback, ← ord_coe _ _ hc, ← ord_coe _ _ hjne] at hval
    simp only [← WithTop.coe_nsmul, ← WithTop.coe_add] at hval
    have hh := WithTop.coe_le_coe.mp hval
    change (π.below p).order (v i) ≤
      (min ((π.below p).valuation (b 0)) ((π.below p).valuation (b 1))).untopD 0 * 2
    rw [hj]
    change (π.below p).order (v i) ≤ (π.below p).order (b j) * 2
    rcases π.ramification_index p with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] at hh <;> simp [two_nsmul] at hh <;> omega
  have hsum := finsum_le_finsum' (Z.finite_divisor (v i))
    (hf.subset (show (Function.support (fun q => f q * 2)) ⊆ f.support from by
      intro q hq; simpa [Function.mem_support] using hq)) hle
  rw [Z.principal_degree, ← finsum_mul] at hsum
  have hstab := hs v hvne
  change 2 * (∑ᶠ q, f q) < F.degree at hstab
  omega

end OMA.P_mo_198533

open OMA.P_mo_198533

theorem OMA.solution : type_of% @OMA.S_mo_198533.main := by
  classical
  intro k K L _ _ _ _ _ _ _ _ Z X _ _ π F hd hs x y hy
  change ∀ j, π.involution ((y : Fin 2 → L) j) = (y : Fin 2 → L) j
  intro i
  by_contra hi
  let s := (y : Fin 2 → L)
  let t := s - π.involution ∘ s
  apply anti_impossible Z π F hd hs t i (sub_ne_zero.mpr (Ne.symm hi))
  · intro j
    change π.involution (s j - π.involution (s j)) = -(s j - π.involution (s j))
    rw [map_sub, π.involutive]
    ring
  · intro p j
    have hbelow : π.below p = π.below (p.conjugate π.involution) := (π.fiber _ _).mpr (Or.inr rfl)
    have h := regular π F y (p.conjugate π.involution) j
    change 0 ≤ p.valuation (π.involution ((π.pullbackCoordinates F (p.conjugate π.involution) *ᵥ s) j)) at h
    rw [pull] at h
    have hM : π.pullbackCoordinates F (p.conjugate π.involution) = π.pullbackCoordinates F p := by
      simp [DoubleCover.pullbackCoordinates, hbelow]
    rw [hM] at h
    change 0 ≤ p.valuation ((π.pullbackCoordinates F p *ᵥ (s - π.involution ∘ s)) j)
    rw [mulVec_sub, Pi.sub_apply]
    exact p.valuation.map_le_sub (regular π F y p j) h
