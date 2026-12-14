import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R2

/-! Triangle removal for the graph formed by choosing three points per block. -/

open SimpleGraph
open scoped Classical

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R2.H1 := by
  classical
  intro ε hε
  let d := triangleRemovalBound ε
  have hd : 0 < d := triangleRemovalBound_pos hε
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / d)
  refine ⟨d / 2, by positivity, N, ?_⟩
  intro P B V A I hn four linear dense
  have pick (L : A) : ∃ t : Finset V, t ⊆ V.attach.filter (fun p => I L p) ∧ t.card = 3 := by
    apply Finset.exists_subset_card_eq
    rw [Finset.filter_attach (I L) V, Finset.card_map, Finset.card_attach, four L L.property]
    decide
  choose t ht size using pick
  have inc {L : A} {p : V} (h : p ∈ t L) : I L p := (Finset.mem_filter.mp (ht L h)).2
  have uniq {p q : V} {L M : A} (hne : p ≠ q) (a : p ∈ t L) (b : q ∈ t L)
      (c : p ∈ t M) (e : q ∈ t M) : L = M :=
    Subtype.ext (linear p p.property q q.property (Subtype.val_injective.ne hne)
      L L.property M M.property (inc a) (inc b) (inc c) (inc e))
  have pairs (L : A) := Finset.one_lt_card.mp (show 1 < (t L).card by rw [size]; decide)
  choose x hx y hy ne using pairs
  have ti : Function.Injective t := by
    intro L M h
    exact uniq (ne L) (hx L) (hy L) (h ▸ hx L) (h ▸ hy L)
  have pairinj : Function.Injective (fun L : A => (x L, y L)) := by
    intro L M h
    obtain ⟨ex, ey⟩ := Prod.mk.inj h
    exact uniq (ne L) (hx L) (hy L) (ex ▸ hx M) (ey ▸ hy M)
  have quadratic : A.card ≤ V.card ^ 2 := by
    simpa [pow_two] using Fintype.card_le_of_injective _ pairinj
  let G : SimpleGraph V := {
    Adj := fun p q => p ≠ q ∧ ∃ L : A, p ∈ t L ∧ q ∈ t L
    symm := by constructor; rintro p q ⟨h,L,a,b⟩; exact ⟨h.symm,L,b,a⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let T := Finset.univ.image t
  have memT (L : A) : t L ∈ T := Finset.mem_image.mpr ⟨L, Finset.mem_univ _, rfl⟩
  have countT : T.card = A.card := by simp [T, Finset.card_image_of_injective _ ti]
  have sub : T ⊆ G.cliqueFinset 3 := by
    intro s hs
    obtain ⟨L, -, rfl⟩ := Finset.mem_image.mp hs
    exact mem_cliqueFinset_iff.mpr ⟨fun p hp q hq h => ⟨h,L,hp,hq⟩, size L⟩
  have far : G.FarFromTriangleFree ε := by
    apply farFromTriangleFree_of_disjoint_triangles T sub
    · rintro s hs u hu hsu p hp q hq
      obtain ⟨L, -, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨M, -, rfl⟩ := Finset.mem_image.mp hu
      by_contra h
      exact hsu (congrArg t (uniq h hp.1 hq.1 hp.2 hq.2))
    · simpa [countT] using dense
  have lower : d * (V.card : ℝ)^3 ≤ (G.cliqueFinset 3).card := by
    simpa [d] using far.le_card_cliqueFinset
  let U := G.cliqueFinset 3 \ T
  let S := ({z : P × P × P | z.1 ∈ V ∧ z.2.1 ∈ V ∧ z.2.2 ∈ V ∧
        ∃ L ∈ A, ∃ M ∈ A, ∃ K ∈ A, L ≠ M ∧ M ≠ K ∧ K ≠ L ∧
        z.1 ≠ z.2.1 ∧ z.2.1 ≠ z.2.2 ∧ z.2.2 ≠ z.1 ∧
        I L z.1 ∧ I L z.2.1 ∧ I M z.2.1 ∧ I M z.2.2 ∧ I K z.2.2 ∧ I K z.1} : Set (P × P × P))
  change d / 2 * (V.card : ℝ)^3 ≤ (S.ncard : ℝ)
  have good (s : U) : ∃ z : P × P × P, z ∈ S ∧
      s.val.image Subtype.val = {z.1,z.2.1,z.2.2} := by
    obtain ⟨hs, outside⟩ := Finset.mem_sdiff.mp s.property
    have hc := mem_cliqueFinset_iff.mp hs
    obtain ⟨a,b,c,hab,hac,hbc,he⟩ := is3Clique_iff.mp hc
    obtain ⟨nab,L,al,bl⟩ := hab
    obtain ⟨nac,K,ak,ck⟩ := hac
    obtain ⟨nbc,M,bm,cm⟩ := hbc
    have impossible (J : A) (aa : a ∈ t J) (bb : b ∈ t J) (cc : c ∈ t J) : False := by
      have hsub : s.val ⊆ t J := by
        rw [he]; intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      exact outside ((Finset.eq_of_subset_of_card_le hsub (by rw [size, hc.card_eq])) ▸ memT J)
    refine ⟨(a.val,b.val,c.val), ⟨a.property,b.property,c.property,L,L.property,M,M.property,
      K,K.property,?_,?_,?_,Subtype.val_injective.ne nab,Subtype.val_injective.ne nbc,
      Subtype.val_injective.ne nac.symm,inc al,inc bl,inc bm,inc cm,inc ck,inc ak⟩, ?_⟩
    · intro h; have e : L = M := Subtype.ext h; subst M; exact impossible L al bl cm
    · intro h; have e : M = K := Subtype.ext h; subst K; exact impossible M ak bm cm
    · intro h; have e : K = L := Subtype.ext h; subst L; exact impossible K ak bl ck
    · simp [he]
  choose f hf rep using good
  have fi : Function.Injective f := by
    intro s u h
    apply Subtype.ext
    apply Finset.image_injective Subtype.val_injective
    rw [rep s, rep u, h]
  have finiteS : S.Finite := by
    apply ((V.finite_toSet).prod (V.finite_toSet.prod V.finite_toSet)).subset
    intro z hz
    exact ⟨hz.1,hz.2.1,hz.2.2.1⟩
  have bound : U.card ≤ S.ncard := by
    rw [Set.ncard_eq_toFinset_card S finiteS]
    have h := Fintype.card_le_of_injective
      (fun s : U => (⟨f s, finiteS.mem_toFinset.mpr (hf s)⟩ : finiteS.toFinset))
      (fun _ _ e => fi (congrArg Subtype.val e))
    simpa using h
  have sum : U.card + A.card = (G.cliqueFinset 3).card := by
    rw [← countT]; exact Finset.card_sdiff_add_card_eq_card sub
  have hn' : 2 / d ≤ (V.card : ℝ) := hN.trans (by exact_mod_cast hn)
  have large := (div_le_iff₀ hd).mp hn'
  have absorb := mul_le_mul_of_nonneg_right large (sq_nonneg (V.card : ℝ))
  have qr : (A.card : ℝ) ≤ (V.card : ℝ)^2 := by exact_mod_cast quadratic
  have sr : (U.card : ℝ) + A.card = (G.cliqueFinset 3).card := by exact_mod_cast sum
  have br : (U.card : ℝ) ≤ S.ncard := by exact_mod_cast bound
  nlinarith
