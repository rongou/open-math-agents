import OMAStatements.S_mo_390844
import Mathlib

-- Problem mo-390844: a complex d x p matrix E admits a rank-p matrix D with D ⊙ E of rank p
-- exactly when E has a nonzero transversal (an injective row choice f with E (f j) j nonzero).
-- Upstream: statements/mo-390844.lean (declaration OMA.S_mo_390844.main)
--
-- Proof.
--  * Rank p of a d x p matrix is linear independence of its p columns.
--  * If the columns of M are independent, Hall's theorem gives an injective f with M (f j) j
--    nonzero: for a set s of columns let N be the rows where some column of s is nonzero; the
--    restriction to N is injective on the span of these columns, so card s <= card N.
--    Nonzero entries of D ⊙ E are nonzero entries of E.
--  * Conversely let D be the 0/1 indicator of the transversal; the columns of D and of D ⊙ E
--    are nonzero multiples of distinct standard basis vectors, hence independent.


open Matrix

lemma rank_eq_iff {d p : ℕ} (M : Matrix (Fin d) (Fin p) ℂ) :
    M.rank = p ↔ LinearIndependent ℂ M.col := by
  rw [linearIndependent_iff_card_eq_finrank_span, Matrix.rank_eq_finrank_span_cols,
    Fintype.card_fin]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma hall_of_li {d p : ℕ} (M : Matrix (Fin d) (Fin p) ℂ) (h : LinearIndependent ℂ M.col) :
    ∃ f : Fin p → Fin d, Function.Injective f ∧ ∀ j, M (f j) j ≠ 0 := by
  classical
  let t : Fin p → Finset (Fin d) := fun j => Finset.univ.filter (fun i => M i j ≠ 0)
  have key : ∀ s : Finset (Fin p), s.card ≤ (s.biUnion t).card := by
    intro s
    set N := s.biUnion t with hN
    let π : (Fin d → ℂ) →ₗ[ℂ] (N → ℂ) :=
      { toFun := fun v i => v i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let v : s → Fin d → ℂ := fun j => M.col j
    have hv : LinearIndependent ℂ v := h.comp (fun j : s => (j : Fin p)) Subtype.val_injective
    let W : Submodule ℂ (Fin d → ℂ) :=
      { carrier := {w | ∀ i, i ∉ N → w i = 0}
        add_mem' := by
          intro a b ha hb i hi
          simp [ha i hi, hb i hi]
        zero_mem' := by intro i _; rfl
        smul_mem' := by
          intro c a ha i hi
          simp [ha i hi] }
    have hspan : Submodule.span ℂ (Set.range v) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩ i hi
      by_contra hne
      apply hi
      rw [hN, Finset.mem_biUnion]
      exact ⟨j, j.2, by simpa [t, v, Matrix.col] using hne⟩
    have hdisj : Disjoint (Submodule.span ℂ (Set.range v)) (LinearMap.ker π) := by
      rw [Submodule.disjoint_def]
      intro w hw hk
      have hwW := hspan hw
      funext i
      by_cases hi : i ∈ N
      · have := congrFun (LinearMap.mem_ker.mp hk) ⟨i, hi⟩
        simpa [π] using this
      · exact hwW i hi
    have hmap : LinearIndependent ℂ (π ∘ v) := hv.map hdisj
    have := hmap.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at this
    simpa using this
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp key
  exact ⟨f, hf, fun j => by simpa [t] using hft j⟩

lemma li_of_transversal {d p : ℕ} (f : Fin p → Fin d) (hf : Function.Injective f)
    (c : Fin p → ℂ) (hc : ∀ j, c j ≠ 0) :
    LinearIndependent ℂ (Matrix.of (fun i j => if i = f j then c j else 0)).col := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have := congrFun hg (f k)
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col, Matrix.of_apply, smul_eq_mul,
    Pi.zero_apply, Matrix.transpose_apply] at this
  rw [Finset.sum_eq_single k] at this
  · simpa [hc k] using this
  · intro b _ hb
    have : f k ≠ f b := fun h => hb (hf h).symm
    simp [this]
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_390844.main := by
  classical
  intro d p E
  constructor
  · rintro ⟨D, _, hDE⟩
    obtain ⟨f, hf, hne⟩ := hall_of_li (D ⊙ E) ((rank_eq_iff _).mp hDE)
    refine ⟨f, hf, fun j h => hne j ?_⟩
    simp [Matrix.hadamard, h]
  · rintro ⟨f, hf, hE⟩
    refine ⟨Matrix.of (fun i j => if i = f j then (1 : ℂ) else 0), ?_, ?_⟩
    · exact (rank_eq_iff _).mpr (li_of_transversal f hf (fun _ => 1) (fun _ => one_ne_zero))
    · have heq : (Matrix.of (fun i j => if i = f j then (1 : ℂ) else 0)) ⊙ E =
          Matrix.of (fun i j => if i = f j then E (f j) j else 0) := by
        ext i j
        by_cases h : i = f j
        · subst h; simp [Matrix.hadamard]
        · simp [Matrix.hadamard, h]
      rw [heq]
      exact (rank_eq_iff _).mpr (li_of_transversal f hf (fun j => E (f j) j) hE)

