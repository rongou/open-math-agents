import OMAStatements.S_arxiv_1804_10183
open MeasureTheory ProbabilityTheory OMA.S_arxiv_1804_10183 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_10183.main := by
  intro Ω _ μ _ x hm hind hid j n hjn
  have L : ∀ (m : ℕ) (g : Fin m → ℕ), Function.Injective g → ∀ S : Set (Fin m → ℤ),
      μ {ω | (fun i => x (g i) ω) ∈ S} = Measure.pi (fun _ : Fin m => μ.map (x 0)) S := by
    intro m g hg S
    have h1 : iIndepFun (fun i => x (g i)) μ := hind.precomp hg
    have h2 := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm (g i)).aemeasurable)).mp h1
    have h3 : (fun i : Fin m => μ.map (x (g i))) = fun _ => μ.map (x 0) := by
      funext i; exact (hid (g i)).map_eq
    rw [h3] at h2
    rw [← h2, Measure.map_apply (measurable_pi_lambda _ (fun i => hm (g i)))
      (MeasurableSet.of_discrete)]
    rfl
  have hrev : μ {ω | ∀ k : Fin j, 0 ≤ prefixSum (fun i : Fin j => x i.rev.val ω) k} =
      μ {ω | ∀ k : Fin j, 0 ≤ prefixSum (fun i : Fin j => x i.val ω) k} := by
    have a := L j (fun i => i.rev.val)
      (fun a b h => Fin.rev_injective (Fin.val_injective h))
      {u | ∀ k : Fin j, 0 ≤ prefixSum u k}
    have b := L j (fun i => i.val) Fin.val_injective {u | ∀ k : Fin j, 0 ≤ prefixSum u k}
    exact a.trans b.symm
  have hshift : μ {ω | ∀ k : Fin (n - j),
        prefixSum (fun i : Fin (n - j) => x (j + i.val) ω) k < 0} =
      μ {ω | ∀ k : Fin (n - j), prefixSum (fun i : Fin (n - j) => x i.val ω) k < 0} := by
    have a := L (n - j) (fun i => j + i.val)
      (fun a b h => Fin.val_injective (Nat.add_left_cancel h))
      {u | ∀ k : Fin (n - j), prefixSum u k < 0}
    have b := L (n - j) (fun i => i.val) Fin.val_injective
      {u | ∀ k : Fin (n - j), prefixSum u k < 0}
    exact a.trans b.symm
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j n) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have := Finset.mem_range.mp ha
    have := (Finset.mem_Ico.mp hb).1
    omega
  have hindep := hind.indepFun_finset (Finset.range j) (Finset.Ico j n) hdisj hm
  have key := hindep.measure_inter_preimage_eq_mul
    {u : (Finset.range j) → ℤ | ∀ k : Fin j,
      0 ≤ prefixSum (fun i : Fin j => u ⟨i.rev.val, Finset.mem_range.mpr i.rev.isLt⟩) k}
    {u : (Finset.Ico j n) → ℤ | ∀ k : Fin (n - j),
      prefixSum (fun i : Fin (n - j) =>
        u ⟨j + i.val, Finset.mem_Ico.mpr ⟨by omega, by have := i.isLt; omega⟩⟩) k < 0}
    MeasurableSet.of_discrete MeasurableSet.of_discrete
  refine ⟨?_, ?_⟩
  · exact key.trans (congrArg (fun z => μ {ω | ∀ k : Fin j,
      0 ≤ prefixSum (fun i : Fin j => x i.rev.val ω) k} * z) hshift)
  · exact congrArg (fun z => z * μ {ω | ∀ k : Fin (n - j),
      prefixSum (fun i : Fin (n - j) => x i.val ω) k < 0}) hrev
