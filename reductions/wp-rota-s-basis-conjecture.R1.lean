import OMAStatements.S_wp_rota_s_basis_conjecture

-- Credit: @bigdegenenergy
-- Reduction of Rota's basis conjecture (matroid form) by a case split on the rank `n`.
--
-- H1 (provable now): the conjecture for matroids of rank `n ≤ 2`. For `n = 0, 1` it is
--   immediate; for `n = 2`, with `B 0 = {a, b}` and `B 1 = {c, d}`, symmetric basis exchange
--   applied to `a ∈ B 0 \ B 1` gives `c' ∈ B 1` with `B 0 - a + c'` and `B 1 - c' + a` both bases,
--   so the rows `(a, b)` and `(d, c')` (where `B 1 = {c', d}`) have columns `{a, d}` and `{b, c'}`,
--   which are bases.
-- H2 (open remainder): the conjecture for matroids of rank `n ≥ 3`.
--
-- Both hypotheses are stated for matroids on `ℕ` (so they carry no universe parameter). This
-- loses nothing: only the finite set `X = ⋃ i, B i` matters. The lemma `transfer` below restricts
-- `M` to `X` (`X` is spanning, because it contains a basis), maps it into `ℕ` along a map that is
-- injective on `X`, applies the hypothesis there, and pulls the arrangement back.
-- Combination: every natural number `n` satisfies `n ≤ 2` or `3 ≤ n`.

namespace OMA.R_wp_rota_s_basis_conjecture_R1

/-- Rota's basis conjecture for matroids of rank at most 2. -/
def H1 : Prop :=
  ∀ (M : Matroid ℕ) (n : ℕ), n ≤ 2 → M.eRank = n →
    ∀ B : Fin n → Set ℕ, (∀ i, M.IsBase (B i)) → Pairwise (Function.onFun Disjoint B) →
      ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
        ∀ j, M.IsBase (Set.range fun i => A i j)

/-- Rota's basis conjecture for matroids of rank at least 3 (open). -/
def H2 : Prop :=
  ∀ (M : Matroid ℕ) (n : ℕ), 3 ≤ n → M.eRank = n →
    ∀ B : Fin n → Set ℕ, (∀ i, M.IsBase (B i)) → Pairwise (Function.onFun Disjoint B) →
      ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
        ∀ j, M.IsBase (Set.range fun i => A i j)

/-- Moving the statement from matroids on `ℕ` to matroids on any type. -/
lemma transfer {β : Type*} (P : ℕ → Prop)
    (H : ∀ (N : Matroid ℕ) (n : ℕ), P n → N.eRank = n →
      ∀ C : Fin n → Set ℕ, (∀ i, N.IsBase (C i)) → Pairwise (Function.onFun Disjoint C) →
        ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = C i) ∧
          ∀ j, N.IsBase (Set.range fun i => A i j))
    (M : Matroid β) (n : ℕ) (hp : P n) (hn : M.eRank = n) (B : Fin n → Set β)
    (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B)) :
    ∃ A : Fin n → Fin n → β, (∀ i, Set.range (A i) = B i) ∧
      ∀ j, M.IsBase (Set.range fun i => A i j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun j => j.elim0⟩
  set X : Set β := ⋃ i, B i with hXdef
  have hXE : X ⊆ M.E := Set.iUnion_subset fun i => (hB i).subset_ground
  have hfin : X.Finite :=
    Set.finite_iUnion fun i => Set.finite_of_encard_eq_coe ((hB i).encard_eq_eRank.trans hn)
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1 hfin.countable
  have hBX : ∀ i, B i ⊆ X := fun i => Set.subset_iUnion B i
  have hsp : M.Spanning X := (hB ⟨0, hpos⟩).spanning_of_superset (hBX _) hXE
  have hf' : Set.InjOn f (M.restrict X).E := hf
  have hNr : ((M.restrict X).map f hf').eRank = n := by
    rw [Matroid.eRank_map, hsp.eRank_restrict, hn]
  have hNB : ∀ i, ((M.restrict X).map f hf').IsBase (f '' B i) := fun i =>
    Matroid.IsBase.map ((hsp.isBase_restrict_iff).2 ⟨hB i, hBX i⟩) hf'
  have hND : Pairwise (Function.onFun Disjoint fun i => f '' B i) := by
    intro i k hik
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have := hf (hBX k hy) (hBX i hx) hxy
    subst this
    exact Set.disjoint_left.1 (hD hik) hx hy
  obtain ⟨A', hrow, hcol⟩ := H _ n hp hNr _ hNB hND
  have hex : ∀ i j, ∃ x ∈ B i, f x = A' i j := by
    intro i j
    have : A' i j ∈ f '' B i := hrow i ▸ Set.mem_range_self j
    exact this
  choose g hg hgf using hex
  refine ⟨g, fun i => ?_, fun j => ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨j, rfl⟩
      exact hg i j
    · intro x hx
      have : f x ∈ Set.range (A' i) := by
        rw [hrow i]
        exact Set.mem_image_of_mem f hx
      obtain ⟨j, hj⟩ := this
      exact ⟨j, hf (hBX i (hg i j)) (hBX i hx) ((hgf i j).trans hj)⟩
  · have hD' := hcol j
    rw [Matroid.map_isBase_iff] at hD'
    obtain ⟨D0, hD0, hD0eq⟩ := hD'
    have hD0X : D0 ⊆ X := hD0.subset_ground
    have hD0M : M.IsBase D0 := (hsp.isBase_restrict_iff.1 hD0).1
    convert hD0M using 1
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      have : A' i j ∈ f '' D0 := by
        rw [← hD0eq]
        exact ⟨i, rfl⟩
      obtain ⟨y, hy, hyf⟩ := this
      have := hf (hD0X hy) (hBX i (hg i j)) (hyf.trans (hgf i j).symm)
      show g i j ∈ D0
      rw [← this]
      exact hy
    · intro y hy
      have : f y ∈ Set.range fun i => A' i j := by
        rw [hD0eq]
        exact Set.mem_image_of_mem f hy
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hf (hBX i (hg i j)) (hD0X hy) ((hgf i j).trans hi)⟩

theorem main : H1 → H2 → type_of% @OMA.S_wp_rota_s_basis_conjecture.main := by
  intro h1 h2 α M n hn B hB hD
  rcases le_or_gt n 2 with h | h
  · exact transfer (fun m => m ≤ 2) h1 M n h hn B hB hD
  · exact transfer (fun m => 3 ≤ m) h2 M n h hn B hB hD

end OMA.R_wp_rota_s_basis_conjecture_R1
