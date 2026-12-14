import OMAStatements.S_arxiv_2504_12293

/-
Reduction of Conjecture 4 of arXiv:2504.12293 (Hausdorff dimension zero of exceptional times
for bigeodesics in dynamical exponential last passage percolation) into two complementary regimes:
- `H1`: the strip-confined special case, where a nontrivial bigeodesic has finite vertical or
  horizontal coordinate range (equivalently, is confined to a finite horizontal or vertical strip
  in `ℤ²`, reducing the asymptotic competition to two disjoint 1D random walk tails);
- `H2`: the genuinely planar open remainder, where a nontrivial bigeodesic takes infinitely many
  steps in both the vertical `(0, 1)` and horizontal `(1, 0)` directions.

Credit: @bigdegenenergy
-/

open MeasureTheory

namespace OMA.R_arxiv_2504_12293_R1

/-- Special case of Conjecture 4 for strip-confined bigeodesics: almost surely under the
dynamical exponential LPP law, the set of times admitting a nontrivial bigeodesic whose vertical
or horizontal coordinate range is finite has Hausdorff dimension zero. -/
def H1 : Prop :=
  ∀ᵐ input ∂OMA.S_arxiv_2504_12293.law,
    dimH {t : ℝ | ∃ path : ℤ → OMA.S_arxiv_2504_12293.Site,
      OMA.S_arxiv_2504_12293.NontrivialBigeodesic
        (OMA.S_arxiv_2504_12293.weights input t) path ∧
      ((Set.range (fun j : ℤ => (path j).2)).Finite ∨
        (Set.range (fun j : ℤ => (path j).1)).Finite)} = 0

/-- Open remainder of Conjecture 4 for genuinely planar bigeodesics: almost surely under the
dynamical exponential LPP law, the set of times admitting a nontrivial bigeodesic that takes
infinitely many steps in both coordinate directions `(0, 1)` and `(1, 0)` has Hausdorff
dimension zero. -/
def H2 : Prop :=
  ∀ᵐ input ∂OMA.S_arxiv_2504_12293.law,
    dimH {t : ℝ | ∃ path : ℤ → OMA.S_arxiv_2504_12293.Site,
      OMA.S_arxiv_2504_12293.NontrivialBigeodesic
        (OMA.S_arxiv_2504_12293.weights input t) path ∧
      {j : ℤ | path (j + 1) = path j + (0, 1)}.Infinite ∧
      {j : ℤ | path (j + 1) = path j + (1, 0)}.Infinite} = 0

lemma monotone_snd_of_step {path : ℤ → OMA.S_arxiv_2504_12293.Site}
    (hstep : ∀ j : ℤ, OMA.S_arxiv_2504_12293.Step (path j) (path (j + 1))) :
    Monotone (fun j : ℤ => (path j).2) := by
  apply monotone_int_of_le_succ
  intro j
  rcases hstep j with h | h <;> simp [h]

lemma monotone_fst_of_step {path : ℤ → OMA.S_arxiv_2504_12293.Site}
    (hstep : ∀ j : ℤ, OMA.S_arxiv_2504_12293.Step (path j) (path (j + 1))) :
    Monotone (fun j : ℤ => (path j).1) := by
  apply monotone_int_of_le_succ
  intro j
  rcases hstep j with h | h <;> simp [h]

lemma step_swap {x y : OMA.S_arxiv_2504_12293.Site}
    (h : OMA.S_arxiv_2504_12293.Step x y) :
    OMA.S_arxiv_2504_12293.Step (Prod.swap x) (Prod.swap y) := by
  rcases h with rfl | rfl
  · right
    ext <;> simp
  · left
    ext <;> simp

/-- Along any bi-infinite up-right path in `ℤ²`, having a finite vertical coordinate range
(confinement to a horizontal strip) is equivalent to taking finitely many `(0, 1)` steps. -/
lemma range_snd_finite_iff_vertical_steps_finite
    {path : ℤ → OMA.S_arxiv_2504_12293.Site}
    (hstep : ∀ j : ℤ, OMA.S_arxiv_2504_12293.Step (path j) (path (j + 1))) :
    (Set.range (fun j : ℤ => (path j).2)).Finite ↔
      {j : ℤ | path (j + 1) = path j + (0, 1)}.Finite := by
  have hmono : Monotone (fun j : ℤ => (path j).2) := monotone_snd_of_step hstep
  constructor
  · intro hrange
    have hlt : ∀ {j₁ j₂ : ℤ},
        j₁ ∈ {j : ℤ | path (j + 1) = path j + (0, 1)} → j₁ < j₂ →
        (path j₁).2 < (path j₂).2 := by
      intro j₁ j₂ hj₁ hlt12
      have hsucc : (path (j₁ + 1)).2 = (path j₁).2 + 1 := by
        rw [Set.mem_setOf_eq] at hj₁
        simp [hj₁]
      have hle : (path (j₁ + 1)).2 ≤ (path j₂).2 := hmono (by omega)
      omega
    have hinj : Set.InjOn (fun j : ℤ => (path j).2)
        {j : ℤ | path (j + 1) = path j + (0, 1)} := by
      intro j₁ hj₁ j₂ hj₂ heq
      rcases lt_trichotomy j₁ j₂ with h12 | rfl | h21
      · exact absurd heq (ne_of_lt (hlt hj₁ h12))
      · rfl
      · exact absurd heq.symm (ne_of_lt (hlt hj₂ h21))
    exact (hrange.subset (Set.image_subset_range _ _)).of_finite_image hinj
  · intro hfin
    let M : ℕ := hfin.toFinset.sup Int.natAbs
    let B : ℤ := (M : ℤ) + 1
    have hnot_vert : ∀ j : ℤ, (j < -B ∨ B ≤ j) →
        (path (j + 1)).2 = (path j).2 := by
      intro j hj
      have hj_not_mem : j ∉ {k : ℤ | path (k + 1) = path k + (0, 1)} := by
        intro hmem
        have hmemF : j ∈ hfin.toFinset := hfin.mem_toFinset.mpr hmem
        have habs : j.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hmemF
        omega
      rcases hstep j with h | h
      · simp [h]
      · exact absurd h hj_not_mem
    have hright : ∀ n : ℕ, (path (B + (n : ℤ))).2 = (path B).2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep_eq : (path (B + (n : ℤ) + 1)).2 = (path (B + (n : ℤ))).2 :=
          hnot_vert (B + (n : ℤ)) (Or.inr (by omega))
        have hidx : B + ((n + 1 : ℕ) : ℤ) = B + (n : ℤ) + 1 := by omega
        rw [hidx, hstep_eq, ih]
    have hleft : ∀ n : ℕ, (path (-B - (n : ℤ))).2 = (path (-B)).2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep_eq : (path (-B - (n : ℤ) - 1 + 1)).2 = (path (-B - (n : ℤ) - 1)).2 :=
          hnot_vert (-B - (n : ℤ) - 1) (Or.inl (by omega))
        have hidx1 : -B - (n : ℤ) - 1 + 1 = -B - (n : ℤ) := by omega
        have hidx2 : -B - ((n + 1 : ℕ) : ℤ) = -B - (n : ℤ) - 1 := by omega
        rw [hidx2, ← hstep_eq, hidx1, ih]
    refine (Set.finite_Icc ((path (-B)).2) ((path B).2)).subset ?_
    rintro _ ⟨j, rfl⟩
    dsimp only
    by_cases hj1 : j ≤ -B
    · have hj_eq : j = -B - ((-B - j).toNat : ℤ) := by omega
      rw [hj_eq, hleft]
      exact ⟨le_rfl, hmono (by omega)⟩
    · by_cases hj2 : B ≤ j
      · have hj_eq : j = B + ((j - B).toNat : ℤ) := by omega
        rw [hj_eq, hright]
        exact ⟨hmono (by omega), le_rfl⟩
      · exact ⟨hmono (by omega), hmono (by omega)⟩

/-- Along any bi-infinite up-right path in `ℤ²`, having a finite horizontal coordinate range
(confinement to a vertical strip) is equivalent to taking finitely many `(1, 0)` steps. -/
lemma range_fst_finite_iff_horizontal_steps_finite
    {path : ℤ → OMA.S_arxiv_2504_12293.Site}
    (hstep : ∀ j : ℤ, OMA.S_arxiv_2504_12293.Step (path j) (path (j + 1))) :
    (Set.range (fun j : ℤ => (path j).1)).Finite ↔
      {j : ℤ | path (j + 1) = path j + (1, 0)}.Finite := by
  have hswap : ∀ j : ℤ,
      OMA.S_arxiv_2504_12293.Step (Prod.swap (path j)) (Prod.swap (path (j + 1))) :=
    fun j => step_swap (hstep j)
  have heq_set : {j : ℤ | Prod.swap (path (j + 1)) = Prod.swap (path j) + (0, 1)} =
      {j : ℤ | path (j + 1) = path j + (1, 0)} := by
    ext j
    simp [Prod.ext_iff, and_comm]
  simpa [heq_set] using
    (range_snd_finite_iff_vertical_steps_finite (path := fun j : ℤ => Prod.swap (path j)) hswap)

/-- Exact partition of the exceptional times at a given sample into times admitting a
strip-confined nontrivial bigeodesic and times admitting an unbounded-turn nontrivial
bigeodesic. -/
lemma exceptionalTimes_eq_union (input : OMA.S_arxiv_2504_12293.Sample) :
    OMA.S_arxiv_2504_12293.exceptionalTimes input =
      {t : ℝ | ∃ path : ℤ → OMA.S_arxiv_2504_12293.Site,
        OMA.S_arxiv_2504_12293.NontrivialBigeodesic
          (OMA.S_arxiv_2504_12293.weights input t) path ∧
        ((Set.range (fun j : ℤ => (path j).2)).Finite ∨
          (Set.range (fun j : ℤ => (path j).1)).Finite)} ∪
      {t : ℝ | ∃ path : ℤ → OMA.S_arxiv_2504_12293.Site,
        OMA.S_arxiv_2504_12293.NontrivialBigeodesic
          (OMA.S_arxiv_2504_12293.weights input t) path ∧
        {j : ℤ | path (j + 1) = path j + (0, 1)}.Infinite ∧
        {j : ℤ | path (j + 1) = path j + (1, 0)}.Infinite} := by
  ext t
  constructor
  · rintro ⟨path, hbg⟩
    by_cases hv : {j : ℤ | path (j + 1) = path j + (0, 1)}.Finite
    · left
      exact ⟨path, hbg, Or.inl ((range_snd_finite_iff_vertical_steps_finite hbg.1).mpr hv)⟩
    · by_cases hh : {j : ℤ | path (j + 1) = path j + (1, 0)}.Finite
      · left
        exact ⟨path, hbg, Or.inr ((range_fst_finite_iff_horizontal_steps_finite hbg.1).mpr hh)⟩
      · right
        exact ⟨path, hbg, hv, hh⟩
  · rintro (⟨path, hbg, _⟩ | ⟨path, hbg, _⟩) <;> exact ⟨path, hbg⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_12293.main := by
  intro h1 h2
  filter_upwards [h1, h2] with input h1_in h2_in
  rw [exceptionalTimes_eq_union input, dimH_union, h1_in, h2_in, max_self]

end OMA.R_arxiv_2504_12293_R1
