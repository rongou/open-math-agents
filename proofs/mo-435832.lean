import OMAStatements.S_mo_435832
import Mathlib.Topology.Constructions
import Mathlib.Topology.DiscreteQuotient
import Mathlib.Data.Finset.Lattice.Fold

open OMA.S_mo_435832

private def cyl (s : List ℕ) : Set (ℕ → ℕ) :=
  {x | ∀ i < s.length, x i = s.getD i 0}

private lemma cyl_nonempty (s : List ℕ) : (cyl s).Nonempty :=
  ⟨fun i => s.getD i 0, fun _ _ => rfl⟩

private lemma isOpen_cyl (s : List ℕ) : IsOpen (cyl s) := by
  have heq : cyl s = ⋂ i : Fin s.length, (fun x : ℕ → ℕ => x i.1) ⁻¹' {s.getD i.1 0} := by
    ext x
    simp only [cyl, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Fin.forall_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => ?_
  have hdis : IsOpen ({s.getD i.1 0} : Set ℕ) := isOpen_discrete _
  exact hdis.preimage (continuous_apply i.1)

private lemma exists_cyl_subset_of_isOpen {U : Set (ℕ → ℕ)} (hU : IsOpen U) {y : ℕ → ℕ}
    (hy : y ∈ U) (k : ℕ) :
    ∃ m : ℕ, k < m ∧ cyl (List.ofFn fun i : Fin m => y i.1) ⊆ U := by
  have hmem : U ∈ nhds y := hU.mem_nhds hy
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, hIfin, t, ht, hsub⟩ := hmem
  let m : ℕ := max (k + 1) (hIfin.toFinset.sup id + 1)
  refine ⟨m, by omega, fun x hx => hsub fun i hi => ?_⟩
  have him : i < m := by
    have hiF : i ∈ hIfin.toFinset := hIfin.mem_toFinset.2 hi
    have hle : i ≤ hIfin.toFinset.sup id := Finset.le_sup (f := id) hiF
    omega
  have hxi : x i = y i := by
    have h1 := hx i (by simpa using him)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, him] using h1
  rw [hxi]
  exact mem_of_mem_nhds (ht i)

private lemma playPrefix_prefix_succ (p : ℕ → {l : List ℕ // l ≠ []})
    (σ : ℕ → List ℕ → {l : List ℕ // l ≠ []}) (n : ℕ) :
    playPrefix p σ n <+: playPrefix p σ (n + 1) := by
  simp only [playPrefix, List.append_assoc]
  exact List.prefix_append _ _

private lemma playPrefix_prefix_of_le (p : ℕ → {l : List ℕ // l ≠ []})
    (σ : ℕ → List ℕ → {l : List ℕ // l ≠ []}) {m n : ℕ} (h : m ≤ n) :
    playPrefix p σ m <+: playPrefix p σ n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (playPrefix_prefix_succ p σ _)

private lemma length_le_playPrefix (p : ℕ → {l : List ℕ // l ≠ []})
    (σ : ℕ → List ℕ → {l : List ℕ // l ≠ []}) (n : ℕ) :
    n ≤ (playPrefix p σ n).length := by
  induction n with
  | zero => simp [playPrefix]
  | succ k ih =>
    have hp : 0 < (p k).1.length := List.length_pos_iff.2 (p k).2
    simp only [playPrefix, List.length_append]
    omega

private lemma getD_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma playOutcome_mem_cyl (p : ℕ → {l : List ℕ // l ≠ []})
    (σ : ℕ → List ℕ → {l : List ℕ // l ≠ []}) (n : ℕ) :
    playOutcome p σ ∈ cyl (playPrefix p σ n) := by
  intro i hi
  unfold playOutcome
  rcases le_total (i + 1) n with hle | hle
  · exact getD_of_prefix (playPrefix_prefix_of_le p σ hle)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (length_le_playPrefix p σ (i + 1)))
  · exact (getD_of_prefix (playPrefix_prefix_of_le p σ hle) hi).symm

theorem OMA.solution : type_of% @OMA.S_mo_435832.main := by
  intro A ⟨N, hN, hsub⟩
  have hstep : ∀ (n : ℕ) (s : List ℕ),
      ∃ t : {l : List ℕ // l ≠ []}, cyl (s ++ t.1) ⊆ (N n)ᶜ := by
    intro n s
    have hnot : ¬ cyl s ⊆ closure (N n) := by
      intro hcs
      have hsub_int : cyl s ⊆ interior (closure (N n)) :=
        interior_maximal hcs (isOpen_cyl s)
      rw [hN n, Set.subset_empty_iff] at hsub_int
      exact (cyl_nonempty s).ne_empty hsub_int
    obtain ⟨y, hyc, hyN⟩ := Set.not_subset.1 hnot
    obtain ⟨m, hsm, hcylm⟩ :=
      exists_cyl_subset_of_isOpen isClosed_closure.isOpen_compl hyN s.length
    let t : List ℕ := List.ofFn fun j : Fin (m - s.length) => y (s.length + j.1)
    have htne : t ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp [t] at hlen
      omega
    have hst : s ++ t = List.ofFn fun i : Fin m => y i.1 := by
      apply List.ext_getElem
      · simp [t]; omega
      · intro i hi1 hi2
        simp only [List.getElem_ofFn]
        by_cases his : i < s.length
        · rw [List.getElem_append_left his]
          have h1 := hyc i his
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem his] using h1.symm
        · rw [List.getElem_append_right (Nat.le_of_not_lt his)]
          simp only [t, List.getElem_ofFn]
          congr 1
          omega
    refine ⟨⟨t, htne⟩, ?_⟩
    rw [hst]
    exact hcylm.trans (Set.compl_subset_compl.2 subset_closure)
  let σ : ℕ → List ℕ → {l : List ℕ // l ≠ []} := fun n s => Classical.choose (hstep n s)
  refine ⟨σ, fun p hp => ?_⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hsub hp)
  have hmem : playOutcome p σ ∈ cyl (playPrefix p σ (n + 1)) :=
    playOutcome_mem_cyl p σ (n + 1)
  have hspec : cyl (playPrefix p σ n ++ (p n).1 ++ (σ n (playPrefix p σ n ++ (p n).1)).1) ⊆
      (N n)ᶜ := Classical.choose_spec (hstep n (playPrefix p σ n ++ (p n).1))
  exact hspec hmem hn
