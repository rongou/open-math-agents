import OMAStatements.S_mo_501512

open OMA.S_mo_501512

namespace OMA.P_mo_501512

open Filter Topology OnePoint

lemma toFin {S M : Type*} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace M]
    [DiscreteTopology M] [Zero M] (f : ℕ → S → M) (hf : NullSection f) :
    (∀ n, Continuous (f n)) ∧ ∃ N, ∀ n, N ≤ n → ∀ s, f n s = 0 := by
  refine ⟨fun n => ?_, ?_⟩
  · exact hf.comp (continuous_id.prodMk continuous_const :
      Continuous fun s : S => (s, ((n : ℕ) : OnePoint ℕ)))
  · have hU : IsOpen ((fun p : S × OnePoint ℕ => p.2.elim 0 (fun n => f n p.1)) ⁻¹' {0}) :=
      (isOpen_discrete _).preimage hf
    obtain ⟨U, V, -, hV, hU', hinf, hUV⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := (∞ : OnePoint ℕ))) hU (by
        rintro ⟨s, p⟩ ⟨-, hp⟩
        simp only [Set.mem_singleton_iff] at hp
        subst hp
        rfl)
    have hV' : V ∈ 𝓝 (∞ : OnePoint ℕ) := hV.mem_nhds (hinf rfl)
    have h2 := (tendsto_coe_infty (X := ℕ)) hV'
    rw [coclosedCompact_eq_cocompact, cocompact_eq_atTop] at h2
    obtain ⟨N, hN⟩ := eventually_atTop.1 h2
    refine ⟨N, fun n hn s => ?_⟩
    exact hUV (show (s, ((n : ℕ) : OnePoint ℕ)) ∈ U ×ˢ V from ⟨hU' (Set.mem_univ s), hN n hn⟩)

lemma ofFin {S M : Type*} [TopologicalSpace S] [TopologicalSpace M] [Zero M]
    (f : ℕ → S → M) (hc : ∀ n, Continuous (f n)) (N : ℕ)
    (hN : ∀ n, N ≤ n → ∀ s, f n s = 0) : NullSection f := by
  unfold NullSection
  rw [continuous_iff_continuousAt]
  rintro ⟨s, p⟩
  induction p using OnePoint.rec with
  | infty =>
    have hW : {p : OnePoint ℕ | ∀ n : ℕ, p = (n : OnePoint ℕ) → N ≤ n} ∈
        𝓝 (∞ : OnePoint ℕ) := by
      rw [nhds_infty_eq, Filter.mem_sup, Filter.mem_pure]
      refine ⟨?_, ?_⟩
      · rw [coclosedCompact_eq_cocompact, cocompact_eq_atTop]
        refine mem_map.2 (mem_atTop_sets.2 ⟨N, fun n hn m hm => ?_⟩)
        have := OnePoint.coe_injective hm
        omega
      · intro n hn
        exact absurd hn (OnePoint.infty_ne_coe n)
    refine (continuousAt_const (y := (0 : M))).congr ?_
    filter_upwards [prod_mem_nhds Filter.univ_mem hW] with q hq
    obtain ⟨q1, q2⟩ := q
    induction q2 using OnePoint.rec with
    | infty => rfl
    | coe m => exact (hN m (hq.2 m rfl) q1).symm
  | coe n =>
    have hW : ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) ∈ 𝓝 ((n : ℕ) : OnePoint ℕ) := by
      refine IsOpen.mem_nhds ?_ (Set.mem_singleton _)
      have := (isOpen_image_coe (X := ℕ) (s := {n})).2 (isOpen_discrete _)
      simpa using this
    refine (((hc n).comp continuous_fst).continuousAt (x := (s, (n : OnePoint ℕ)))).congr ?_
    filter_upwards [prod_mem_nhds Filter.univ_mem hW] with q hq
    obtain ⟨q1, q2⟩ := q
    simp only [Set.mem_prod, Set.mem_singleton_iff] at hq
    rw [hq.2]
    rfl

end OMA.P_mo_501512

theorem OMA.solution : type_of% @OMA.S_mo_501512.main := by
  intro R M S _ _ _ _ _ _ _ a x hx
  obtain ⟨hxc, N, hN⟩ := OMA.P_mo_501512.toFin x hx
  obtain ⟨y, hyd⟩ : ∃ y : ℕ → S → M,
      y = fun n s => ∑ k ∈ Finset.range N, a ^ k • x (n + k) s := ⟨_, rfl⟩
  have hyv : ∀ n s, y n s = ∑ k ∈ Finset.range N, a ^ k • x (n + k) s := by
    intro n s; rw [hyd]
  have hyc : ∀ n, Continuous (y n) := by
    intro n
    rw [hyd]
    exact continuous_finsetSum _ (fun k _ =>
      (continuous_of_discreteTopology (f := fun m : M => a ^ k • m)).comp (hxc (n + k)))
  have hyz : ∀ n, N ≤ n → ∀ s, y n s = 0 := by
    intro n hn s
    rw [hyv]
    exact Finset.sum_eq_zero fun k _ => by rw [hN _ (by omega), smul_zero]
  have hyr : ∀ n s, y n s - a • y (n + 1) s = x n s := by
    intro n s
    have h1 : ∑ k ∈ Finset.range (N + 1), a ^ k • x (n + k) s = y n s := by
      rw [Finset.sum_range_succ, hN (n + N) (by omega) s, smul_zero, add_zero, hyv]
    have h2 : ∑ k ∈ Finset.range (N + 1), a ^ k • x (n + k) s = a • y (n + 1) s + x n s := by
      rw [Finset.sum_range_succ', hyv, Finset.smul_sum]
      simp only [pow_succ', mul_smul, pow_zero, one_smul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show n + (k + 1) = n + 1 + k by omega]
    rw [← h1, h2]
    abel
  refine ⟨y, ⟨OMA.P_mo_501512.ofFin y hyc N hyz, hyr⟩, ?_⟩
  rintro y' ⟨hy'n, hy'r⟩
  obtain ⟨-, N', hN'⟩ := OMA.P_mo_501512.toFin y' hy'n
  funext n s
  have key : ∀ d n, N + N' ≤ n + d → y' n s = y n s := by
    intro d
    induction d with
    | zero =>
      intro n hn
      rw [hN' n (by omega) s, hyz n (by omega) s]
    | succ d ih =>
      intro n hn
      have e1 := hy'r n s
      have e2 := hyr n s
      have e3 := ih (n + 1) (by omega)
      rw [sub_eq_iff_eq_add] at e1 e2
      rw [e1, e2, e3]
  exact key (N + N') n (by omega)
