import OMAStatements.S_mo_275935

open OMA.S_mo_275935
open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal

private theorem clique_probability {n : ℕ} (p : I) (s : Finset (Fin n)) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G | G.IsClique (s : Set (Fin n))} = (p : ℝ) ^ s.card.choose 2 := by
  classical
  let E := s.offDiag.image Sym2.mk.uncurry
  have hE (e : Sym2 (Fin n)) (he : e ∈ E) : ¬ e.IsDiag := by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    simpa using (Finset.mem_offDiag.mp hab).2.2
  have hC : (fun q : Sym2 (Fin n) → Prop => {i | q i}) ⁻¹'
      (SimpleGraph.fromEdgeSet ⁻¹' {G : SimpleGraph (Fin n) | G.IsClique (s : Set (Fin n))}) =
        Set.pi (E : Set (Sym2 (Fin n))) (fun _ => ({True} : Set Prop)) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe,
      Set.mem_singleton_iff, eq_true]
    constructor
    · intro h e he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨ha, hb, hn⟩ := Finset.mem_offDiag.mp hab
      exact eq_true (h ha hb hn).1
    · intro h a ha b hb hn
      exact ⟨of_eq_true (h _ (Finset.mem_image.mpr ⟨(a,b), Finset.mem_offDiag.mpr ⟨ha,hb,hn⟩, rfl⟩)), hn⟩
  haveI : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨fun G => by
    have hh : SimpleGraph.edgeSet ⁻¹' {G.edgeSet} = {G} := by
      ext H
      simp [SimpleGraph.edgeSet_injective.eq_iff]
    rw [← hh]
    exact SimpleGraph.measurable_edgeSet (measurableSet_singleton _)⟩
  rw [measureReal_def, SimpleGraph.binomialRandom_eq_map, Measure.map_apply
    SimpleGraph.measurable_fromEdgeSet MeasurableSet.of_discrete,
    setBernoulli_apply', hC, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  have hprod : (∏ e ∈ E, (unitInterval.toNNReal p •
      Measure.dirac (e ∈ (Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ) +
      unitInterval.toNNReal (σ p) • Measure.dirac False) {True}) =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ E.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro e he
    have hh : e ∈ (Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ := hE e he
    simp [hh]
  rw [hprod, ENNReal.toReal_pow, Sym2.card_image_offDiag]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_275935.main := by
  classical
  intro n r hr
  haveI : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨fun G => by
    have hh : SimpleGraph.edgeSet ⁻¹' {G.edgeSet} = {G} := by
      ext H
      simp [SimpleGraph.edgeSet_injective.eq_iff]
    rw [← hh]
    exact SimpleGraph.measurable_edgeSet (measurableSet_singleton _)⟩
  let A := (Finset.univ : Finset (Fin n)).powersetCard r
  have hA : A.card = n.choose r := by simp [A, Finset.card_powersetCard]
  have hp (p : I) : expectedDensity n r p = (p : ℝ) ^ r.choose 2 := by
    have hcard (G : SimpleGraph (Fin n)) :
        G.cliqueFinset r = A.filter (fun s : Finset (Fin n) => G.IsClique (s : Set (Fin n))) := by
      ext s
      simp [A, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, and_comm]
    have hfun : (fun G : SimpleGraph (Fin n) => cliqueDensity r G) =
        fun G => (∑ s ∈ A, Set.indicator {H : SimpleGraph (Fin n) | H.IsClique (s : Set (Fin n))}
          (fun _ => (1 : ℝ)) G) / (n.choose r : ℝ) := by
      ext G
      unfold cliqueDensity
      rw [hcard]
      congr 1
      simp [Set.indicator, Finset.sum_boole]
    unfold expectedDensity
    rw [hfun, integral_div, integral_finsetSum A (fun _ _ => Integrable.of_finite)]
    have hi (s : Finset (Fin n)) : (∫ G, Set.indicator {H : SimpleGraph (Fin n) | H.IsClique (s : Set (Fin n))}
        (fun _ => (1 : ℝ)) G ∂SimpleGraph.binomialRandom (Fin n) p) = (p : ℝ) ^ s.card.choose 2 := by
      change (∫ G, Set.indicator {H : SimpleGraph (Fin n) | H.IsClique (s : Set (Fin n))}
        (1 : SimpleGraph (Fin n) → ℝ) G ∂SimpleGraph.binomialRandom (Fin n) p) = _
      rw [integral_indicator_one MeasurableSet.of_discrete, clique_probability]
    simp_rw [hi]
    have hs (s : Finset (Fin n)) (h : s ∈ A) : s.card = r :=
      (Finset.mem_powersetCard.mp h).2
    rw [Finset.sum_congr rfl (fun s h => by rw [hs s h]), Finset.sum_const, nsmul_eq_mul, hA]
    have hn : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hr))
    field_simp
  refine ⟨hp, ?_⟩
  apply ((convexOn_pow (𝕜 := ℝ) (r.choose 2)).subset
    (fun _ h => h.1) (convex_Icc _ _)).congr
  intro p h
  simp [h, hp]
