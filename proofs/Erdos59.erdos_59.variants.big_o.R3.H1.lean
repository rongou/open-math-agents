import OMAReductions.R_Erdos59_erdos_59_variants_big_o_R3

/-!
Step H1 of the reduction Erdos59.erdos_59.variants.big_o.R3: the non-bipartite case.
Credit: @bigdegenenergy

The complete bipartite graph `K_{⌊n/2⌋, n-⌊n/2⌋}` is bipartite, so a non-bipartite `H`
is not contained in it. This gives `ex(n;H) ≥ ⌊n/2⌋ (n - ⌊n/2⌋)`. Every graph on `Fin n`
is determined by its adjacency relation, a subset of `Fin n × Fin n`, so
`numFree H n ≤ 2^(n*n) ≤ 2^(8 ex(n;H))` for `n ≥ 2`.
-/

open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos59_erdos_59_variants_big_o_R3.H1 := by
  classical
  intro k H hH
  refine ⟨8, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  -- lower bound on the extremal number
  have hex : (n / 2) * (n - n / 2) ≤ extremalNumber n H := by
    have hfree : H.Free (completeBipartiteGraph (Fin (n / 2)) (Fin (n - n / 2))) := by
      rintro ⟨f⟩
      apply hH
      have hcol : (completeBipartiteGraph (Fin (n / 2)) (Fin (n - n / 2))).Colorable 2 := by
        simpa using (CompleteBipartiteGraph.bicoloring (Fin (n / 2)) (Fin (n - n / 2))).colorable
      exact hcol.of_hom f.toHom
    have h1 := card_edgeFinset_le_extremalNumber hfree
    have hcardV : Fintype.card (Fin (n / 2) ⊕ Fin (n - n / 2)) = n := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    rw [hcardV] at h1
    have h2 : ((completeBipartiteGraph (Fin (n / 2)) (Fin (n - n / 2))).edgeFinset.card : ℕ∞)
        = ((n / 2) * (n - n / 2) : ℕ) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, coe_edgeFinset,
        encard_edgeSet_completeBipartiteGraph]
      simp
    have h3 : (completeBipartiteGraph (Fin (n / 2)) (Fin (n - n / 2))).edgeFinset.card
        = (n / 2) * (n - n / 2) := by exact_mod_cast h2
    omega
  -- upper bound on numFree
  have hnum : Erdos59.numFree H n ≤ 2 ^ (n * n) := by
    unfold Erdos59.numFree
    refine (Set.ncard_le_card _).trans ?_
    rw [Nat.card_eq_fintype_card]
    have hinj : Function.Injective
        (fun G : SimpleGraph (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2))) := by
      intro G G' h
      ext a b
      have := congrArg (fun s => (a, b) ∈ s) h
      simpa using this
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin] at this
    exact this
  have hkey : n * n ≤ 8 * ((n / 2) * (n - n / 2)) := by
    have ha : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
    have hb : n ≤ n / 2 * 2 + 1 := by omega
    set a := n / 2 with ha_def
    obtain ⟨c, hc⟩ : ∃ c, n = a + c := ⟨n - a, by omega⟩
    rw [hc, Nat.add_sub_cancel_left]
    have hca : a ≤ c := by omega
    have hc1 : c ≤ a + 1 := by omega
    have ha1 : 1 ≤ a := by omega
    nlinarith
  have hreal : ((n * n : ℕ) : ℝ) ≤ 8 * (extremalNumber n H : ℝ) := by
    have : n * n ≤ 8 * extremalNumber n H := hkey.trans (by omega)
    exact_mod_cast this
  calc (Erdos59.numFree H n : ℝ) ≤ ((2 ^ (n * n) : ℕ) : ℝ) := by exact_mod_cast hnum
    _ = (2 : ℝ) ^ ((n * n : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ (2 : ℝ) ^ (8 * (extremalNumber n H : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hreal
