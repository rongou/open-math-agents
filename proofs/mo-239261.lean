import OMAStatements.S_mo_239261
open OMA.S_mo_239261
open Function Manifold Set
open scoped ContDiff Manifold

theorem OMA.solution : type_of% @OMA.S_mo_239261.main := by
  intro E F HM HW M W _ _ _ _ _ _ _ _ _ _ G _ _ _ _ _ _ _ _ _ I J _ _ _ _ Φ H _ _ hSub hOpen hDense
  have hEq : regularPrincipalValues I J Φ H = principalLocus H := by
    ext y
    simp only [regularPrincipalValues, mem_ofPred_eq]
    exact ⟨And.right, fun hy => ⟨fun x _ => hSub.isSubmersionAt x, hy⟩⟩
  have hMap (x : M) : Filter.map Φ (nhds x) = nhds (Φ x) := by
    rcases hSub.isSubmersionAt x with
      ⟨K, hK, hK', ⟨⟨a, b, ha, hb, _, _, hab, L, hL⟩⟩⟩
    let A := a.extend I
    let B := b.extend J
    have hA : Filter.map A (nhds x) = nhds (A x) := by
      simpa only [ModelWithCorners.Boundaryless.range_eq_univ, nhdsWithin_univ]
        using a.map_extend_nhds (I := I) ha
    have hB : Filter.map B.symm (nhds (B (Φ x))) = nhds (Φ x) := by
      simpa only [ModelWithCorners.Boundaryless.range_eq_univ, nhdsWithin_univ]
        using b.map_extend_symm_nhdsWithin_range (I := J) hb
    have hCoord : EqOn (B ∘ Φ) (Prod.fst ∘ L ∘ A) a.source := by
      intro z hz
      have hzA : z ∈ A.source := by simpa [A] using hz
      have he := hL (A.map_source hzA)
      change B (Φ (A.symm (A z))) = (L (A z)).1 at he
      simpa only [comp_apply, A.left_inv hzA] using he
    have hs : a.source ∈ nhds x := a.open_source.mem_nhds ha
    have hInv : (B.symm ∘ B ∘ Φ) =ᶠ[nhds x] Φ := by
      filter_upwards [hs] with z hz
      apply B.left_inv
      simpa [B] using hab hz
    have hEvent : (B ∘ Φ) =ᶠ[nhds x] (Prod.fst ∘ L ∘ A) := by
      filter_upwards [hs] with z hz
      exact hCoord hz
    calc
      Filter.map Φ (nhds x) = Filter.map (B.symm ∘ B ∘ Φ) (nhds x) :=
        Filter.map_congr hInv.symm
      _ = Filter.map B.symm (Filter.map (B ∘ Φ) (nhds x)) :=
        Filter.map_map.symm
      _ = Filter.map B.symm (Filter.map Prod.fst (Filter.map L (Filter.map A (nhds x)))) := by
        congr 1
        rw [Filter.map_map, Filter.map_map]
        exact Filter.map_congr hEvent
      _ = nhds (Φ x) := by
        rw [hA, L.map_nhds_eq, map_fst_nhds]
        change Filter.map B.symm (nhds ((Prod.fst ∘ L ∘ A) x)) = _
        rw [← hCoord ha]
        exact hB
  have hOpenMap : IsOpenMap Φ := isOpenMap_iff_nhds_le.mpr fun x => (hMap x).ge
  rw [hEq]
  exact ⟨hOpen.preimage hSub.contMDiff.continuous, hDense.preimage hOpenMap⟩
