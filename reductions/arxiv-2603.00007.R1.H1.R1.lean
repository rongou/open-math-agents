import OMAReductions.R_arxiv_2603_00007_R1
import Mathlib

/-!
# Reduction R1 of step H1 for Betke-Henk-Wills (arXiv 2603.00007)

Proves the classical two-dimensional Betke-Henk-Wills theorem (`d = 2`) completely inside the
reduction via an elementary lattice-geometry argument requiring no measure theory or Pick's
theorem, and splits the remaining `d ≥ 3` anisotropic regime into the classical low dimensions
`d ∈ {3, 4}` (`H1`) and the open frontier `d ≥ 5` (`H2`):

1. **Minkowski's 2D unimodular successive-minima basis (`exists_unimodular_minima_basis_two`)**:
   when `λ₁ < λ₂`, any linearly independent pair `(v₁, v₂) ∈ ℤ² × ℤ²` attaining the first two
   successive minima forms a `ℤ`-basis of `ℤ²` (any non-integer point in the fundamental
   parallelogram reflects into the closed simplex `β₁ + β₂ ≤ 1`, violating minimality of `λ₁` or
   `λ₂`).
2. **Pullback normalization**: pulling `K` back by the unimodular equivalence `e₀ ↦ v₁, e₁ ↦ v₂`
   preserves `|K ∩ ℤ²|` and `(λ₁, λ₂)` while placing `e₀ ∈ λ₁ K'` and `e₁ ∈ λ₂ K'`.
3. **Height bound (`abs_snd_lt_m2`)**: every `(x, y) ∈ K'` satisfies `|y| < m₂ := ⌊2/λ₂ + 1⌋`,
   since otherwise nearest-integer rounding of `x / y` yields an integer vector `(q, 1)` in
   `(1 / |y| + λ₁ / 2) K' ⊂ λ₂ K'`.
4. **Row and modulo-`m₂` paired-row bounds (`row_card_le` and `paired_rows_card_le`)**: each
   horizontal line `y = j` contains at most `m₁ := ⌊2/λ₁ + 1⌋` points of `K' ∩ ℤ²`, and any two
   nonempty rows separated by `m₂` together contain at most `m₂ + 1 ≤ m₁` points (otherwise their
   difference interval of width `≥ m₂` contains a multiple `q m₂`, putting `(q, 1) ∈ (2/m₂) K'`).
5. **Residue summation**: partitioning `(-m₂, m₂) ∩ ℤ` into `{0}` and the `m₂ - 1` pairs
   `{r - m₂, r}` (`1 ≤ r < m₂`) yields `|K' ∩ ℤ²| ≤ m₁ * m₂`.
-/

namespace OMA.R_arxiv_2603_00007_R1_H1_R1

open scoped BigOperators
open Set OMA.S_arxiv_2603_00007 OMA.R_arxiv_2603_00007_R1

/-- H1: General anisotropic Betke-Henk-Wills bound on `ℤ^d` for `d = 3` or `d = 4`. -/
def H1 : Prop :=
  ∀ d : ℕ, (hd : d = 3 ∨ d = 4) → ∀ K : Set (Space d),
    IsCompact K → Convex ℝ K → (interior K).Nonempty → (∀ x ∈ K, -x ∈ K) →
    (∀ i : Fin d, successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i ≤ 1) →
    Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d)))
        ⟨d - 1, by omega⟩ + 1) <
      Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d)))
        ⟨0, by omega⟩ + 1) →
    ((K ∩ lattice (LinearEquiv.refl ℝ (Space d))).ncard : ℤ) ≤
      ∏ i : Fin d,
        Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i + 1)

/-- H2: General anisotropic Betke-Henk-Wills bound on `ℤ^d` for `d ≥ 5`. -/
def H2 : Prop :=
  ∀ d : ℕ, (hd : 5 ≤ d) → ∀ K : Set (Space d),
    IsCompact K → Convex ℝ K → (interior K).Nonempty → (∀ x ∈ K, -x ∈ K) →
    (∀ i : Fin d, successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i ≤ 1) →
    Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d)))
        ⟨d - 1, by omega⟩ + 1) <
      Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d)))
        ⟨0, by omega⟩ + 1) →
    ((K ∩ lattice (LinearEquiv.refl ℝ (Space d))).ncard : ℤ) ≤
      ∏ i : Fin d,
        Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i + 1)

lemma scale_mono_mem {d : ℕ} {K : Set (Space d)} (hconv : Convex ℝ K)
    (h0K : (0 : Space d) ∈ K) {x : Space d} {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hx : ∃ y ∈ K, x = r • y) :
    ∃ z ∈ K, x = s • z := by
  obtain ⟨y, hyK, rfl⟩ := hx
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  refine ⟨(r / s) • y, ?_, ?_⟩
  · have hmem := hconv h0K hyK (sub_nonneg.mpr ((div_le_one hs).mpr hrs))
      (div_nonneg hr.le hs.le) (by ring)
    simpa [smul_zero, zero_add] using hmem
  · rw [smul_smul, mul_div_cancel₀ _ hs.ne']

lemma neg_mem_scale {d : ℕ} {K : Set (Space d)} (hsym : ∀ x ∈ K, -x ∈ K)
    {x : Space d} {r : ℝ} (hx : ∃ y ∈ K, x = r • y) :
    ∃ z ∈ K, -x = r • z := by
  obtain ⟨y, hyK, rfl⟩ := hx
  exact ⟨-y, hsym y hyK, by simp [smul_neg]⟩

lemma add_scale_mem {d : ℕ} {K : Set (Space d)} (hconv : Convex ℝ K)
    {x₁ x₂ : Space d} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hx₁ : ∃ y ∈ K, x₁ = r₁ • y) (hx₂ : ∃ y ∈ K, x₂ = r₂ • y) :
    ∃ z ∈ K, x₁ + x₂ = (r₁ + r₂) • z := by
  obtain ⟨y₁, hy₁, rfl⟩ := hx₁
  obtain ⟨y₂, hy₂, rfl⟩ := hx₂
  have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  refine ⟨(r₁ / (r₁ + r₂)) • y₁ + (r₂ / (r₁ + r₂)) • y₂, ?_, ?_⟩
  · apply hconv hy₁ hy₂ (div_nonneg hr₁.le hsum.le) (div_nonneg hr₂.le hsum.le)
    rw [← add_div, div_self hsum.ne']
  · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum.ne', mul_div_cancel₀ _ hsum.ne']

lemma mins_one_le_of_pair {K : Set (Space 2)} (hconv : Convex ℝ K)
    (h0K : (0 : Space 2) ∈ K)
    {v₁ v₂ : Space 2} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hli : LinearIndependent ℝ ![v₁, v₂])
    (hv₁L : v₁ ∈ lattice (LinearEquiv.refl ℝ (Space 2)))
    (hv₂L : v₂ ∈ lattice (LinearEquiv.refl ℝ (Space 2)))
    (hv₁K : ∃ x ∈ K, v₁ = r₁ • x) (hv₂K : ∃ x ∈ K, v₂ = r₂ • x) :
    successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨1, by omega⟩ ≤ max r₁ r₂ := by
  apply csInf_le ⟨0, fun s hs => hs.1.le⟩
  refine ⟨lt_of_lt_of_le hr₁ (le_max_left r₁ r₂), ![v₁, v₂], hli, fun j => ?_⟩
  fin_cases j
  · exact ⟨hv₁L, scale_mono_mem hconv h0K hr₁ (le_max_left r₁ r₂) hv₁K⟩
  · exact ⟨hv₂L, scale_mono_mem hconv h0K hr₂ (le_max_right r₁ r₂) hv₂K⟩

lemma linearIndependent_pair_iff {u v : Space 2} :
    LinearIndependent ℝ ![u, v] ↔ u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  constructor
  · intro hli hdet
    by_cases hu0 : u 0 = 0
    · by_cases hu1 : u 1 = 0
      · have hu : u = 0 := by
          ext i; fin_cases i <;> assumption
        have hne : u ≠ 0 := by
          have := hli.ne_zero (0 : Fin 2)
          simpa using this
        exact hne hu
      · have hv0 : v 0 = 0 := by rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hdet; exact (mul_eq_zero.mp hdet).resolve_left hu1
        have hrel : (v 1) • u + (-u 1) • v = 0 := by
          ext i; fin_cases i
          · simp [hu0, hv0]
          · simp; ring
        have := Fintype.linearIndependent_iff.mp hli ![v 1, -u 1] (by simpa [Fin.sum_univ_two] using hrel) 1
        simp at this
        exact hu1 this
    · have hrel : (v 0) • u + (-u 0) • v = 0 := by
        ext i; fin_cases i
        · simp; ring
        · simp; linarith
      have := Fintype.linearIndependent_iff.mp hli ![v 0, -u 0] (by simpa [Fin.sum_univ_two] using hrel) 1
      simp at this
      exact hu0 this
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g 0 * u 0 + g 1 * v 0 = 0 := by
      have := congr_fun hg 0
      simpa [Fin.sum_univ_two] using this
    have h1 : g 0 * u 1 + g 1 * v 1 = 0 := by
      have := congr_fun hg 1
      simpa [Fin.sum_univ_two] using this
    fin_cases i
    · have : g 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
      exact (mul_eq_zero.mp this).resolve_right hdet
    · have : g 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
      exact (mul_eq_zero.mp this).resolve_right hdet

lemma exists_pair_attaining_minima_two {K : Set (Space 2)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) :
    let l₁ := successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨0, by omega⟩
    let l₂ := successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨1, by omega⟩
    ∃ v₁ v₂ : Space 2,
      LinearIndependent ℝ ![v₁, v₂] ∧
      v₁ ∈ lattice (LinearEquiv.refl ℝ (Space 2)) ∧
      v₂ ∈ lattice (LinearEquiv.refl ℝ (Space 2)) ∧
      (∃ x ∈ K, v₁ = l₁ • x) ∧ (∃ x ∈ K, v₂ = l₂ • x) := by
  intro l₁ l₂
  obtain ⟨u, hu_li, hu_mem⟩ := successiveMin_attained hK hconv hne hsym ⟨0, by omega⟩
  obtain ⟨w, hw_li, hw_mem⟩ := successiveMin_attained hK hconv hne hsym ⟨1, by omega⟩
  set v₁ : Space 2 := u 0
  have hv₁_ne : v₁ ≠ 0 := hu_li.ne_zero 0
  have hdet_w : w 0 0 * w 1 1 - w 0 1 * w 1 0 ≠ 0 := by
    have hli' : LinearIndependent ℝ ![w 0, w 1] := by
      convert hw_li using 1
      ext i; fin_cases i <;> rfl
    exact linearIndependent_pair_iff.mp hli'
  by_cases h0 : v₁ 0 * w 0 1 - v₁ 1 * w 0 0 ≠ 0
  · exact ⟨v₁, w 0, linearIndependent_pair_iff.mpr h0, (hu_mem 0).1, (hw_mem 0).1,
      (hu_mem 0).2, (hw_mem 0).2⟩
  · push Not at h0
    have h1 : v₁ 0 * w 1 1 - v₁ 1 * w 1 0 ≠ 0 := by
      intro h1eq
      apply hv₁_ne
      ext i; fin_cases i
      · have : v₁ 0 * (w 0 0 * w 1 1 - w 0 1 * w 1 0) = 0 := by
          linear_combination w 0 0 * h1eq - w 1 0 * h0
        exact (mul_eq_zero.mp this).resolve_right hdet_w
      · have : v₁ 1 * (w 0 0 * w 1 1 - w 0 1 * w 1 0) = 0 := by
          linear_combination w 0 1 * h1eq - w 1 1 * h0
        exact (mul_eq_zero.mp this).resolve_right hdet_w
    exact ⟨v₁, w 1, linearIndependent_pair_iff.mpr h1, (hu_mem 0).1, (hw_mem 1).1,
      (hu_mem 0).2, (hw_mem 1).2⟩

lemma exists_unimodular_minima_basis_two {K : Set (Space 2)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (hstrict : successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨0, by omega⟩ <
      successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨1, by omega⟩) :
    let l₁ := successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨0, by omega⟩
    let l₂ := successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨1, by omega⟩
    ∃ B : Space 2 ≃ₗ[ℝ] Space 2,
      lattice B = lattice (LinearEquiv.refl ℝ (Space 2)) ∧
      (∃ x ∈ B ⁻¹' K, (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) = l₁ • x) ∧
      (∃ x ∈ B ⁻¹' K, (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0) = l₂ • x) := by
  intro l₁ l₂
  have hl₁_pos : 0 < l₁ := successiveMin_pos hK hconv hne hsym ⟨0, by omega⟩
  have hl₂_pos : 0 < l₂ := successiveMin_pos hK hconv hne hsym ⟨1, by omega⟩
  have h0K : (0 : Space 2) ∈ K := zero_mem_of_symm hconv hne hsym
  obtain ⟨v₁, v₂, hli, hv₁L, hv₂L, hv₁K, hv₂K⟩ := exists_pair_attaining_minima_two hK hconv hne hsym
  have hdet_ne : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := linearIndependent_pair_iff.mp hli
  set D : ℝ := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 with hD
  let fwd : Space 2 →ₗ[ℝ] Space 2 :=
    { toFun := fun c => c 0 • v₁ + c 1 • v₂
      map_add' := fun a b => by ext i; simp [add_mul]; ring
      map_smul' := fun r a => by ext i; simp; ring }
  let inv : Space 2 →ₗ[ℝ] Space 2 :=
    { toFun := fun y => ![ (y 0 * v₂ 1 - y 1 * v₂ 0) / D, (v₁ 0 * y 1 - v₁ 1 * y 0) / D ]
      map_add' := fun a b => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r a => by
        ext i; fin_cases i <;> simp <;> ring }
  let B : Space 2 ≃ₗ[ℝ] Space 2 :=
    LinearEquiv.ofLinearMap fwd inv
      (by
        ext y i
        fin_cases i
        · dsimp [fwd, inv]
          have hD_ne : D ≠ 0 := hdet_ne
          field_simp [hD_ne]
          rw [hD]; ring
        · dsimp [fwd, inv]
          have hD_ne : D ≠ 0 := hdet_ne
          field_simp [hD_ne]
          rw [hD]; ring)
      (by
        ext c i
        fin_cases i
        · dsimp [fwd, inv]
          have hD_ne : D ≠ 0 := hdet_ne
          field_simp [hD_ne]
          rw [hD]; ring
        · dsimp [fwd, inv]
          have hD_ne : D ≠ 0 := hdet_ne
          field_simp [hD_ne]
          rw [hD]; ring)
  have hBe0 : B (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) = v₁ := by
    ext i; fin_cases i <;> simp [B, fwd]
  have hBe1 : B (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0) = v₂ := by
    ext i; fin_cases i <;> simp [B, fwd]
  have hlat_eq : lattice B = lattice (LinearEquiv.refl ℝ (Space 2)) := by
    apply Set.Subset.antisymm
    · rintro y ⟨z, rfl⟩
      rcases (mem_stdLattice_iff v₁).mp hv₁L with ⟨a₁, ha₁⟩
      rcases (mem_stdLattice_iff v₂).mp hv₂L with ⟨a₂, ha₂⟩
      rw [mem_stdLattice_iff]
      refine ⟨fun k => z 0 * a₁ k + z 1 * a₂ k, ?_⟩
      ext k
      simp [B, fwd, ha₁, ha₂]
    · intro y hyL
      -- Show B.symm y has integer coordinates; otherwise construct a violating lattice vector w.
      set c : Space 2 := B.symm y with hc
      have hy_eq : c 0 • v₁ + c 1 • v₂ = y := by
        have := B.apply_symm_apply y
        simpa [B, fwd, hc] using this
      let k₀ : ℤ := Int.floor (c 0)
      let k₁ : ℤ := Int.floor (c 1)
      let α₀ : ℝ := c 0 - (k₀ : ℝ)
      let α₁ : ℝ := c 1 - (k₁ : ℝ)
      have hα₀_lo : 0 ≤ α₀ := sub_nonneg.mpr (Int.floor_le (c 0))
      have hα₀_hi : α₀ < 1 := by
        have h := Int.lt_floor_add_one (c 0)
        change c 0 - (Int.floor (c 0) : ℝ) < 1
        linarith
      have hα₁_lo : 0 ≤ α₁ := sub_nonneg.mpr (Int.floor_le (c 1))
      have hα₁_hi : α₁ < 1 := by
        have h := Int.lt_floor_add_one (c 1)
        change c 1 - (Int.floor (c 1) : ℝ) < 1
        linarith
      have hα_zero : α₀ = 0 ∧ α₁ = 0 := by
        by_contra hnot
        have hnot_both : ¬ (α₀ = 0 ∧ α₁ = 0) := hnot
        have hexists_beta : ∃ (β₀ β₁ : ℝ), 0 ≤ β₀ ∧ β₀ < 1 ∧ 0 ≤ β₁ ∧ β₁ < 1 ∧
            β₀ + β₁ ≤ 1 ∧ (β₀ ≠ 0 ∨ β₁ ≠ 0) ∧
            β₀ • v₁ + β₁ • v₂ ∈ lattice (LinearEquiv.refl ℝ (Space 2)) := by
          have hwL : α₀ • v₁ + α₁ • v₂ ∈ lattice (LinearEquiv.refl ℝ (Space 2)) := by
            rcases (mem_stdLattice_iff y).mp hyL with ⟨zy, rfl⟩
            rcases (mem_stdLattice_iff v₁).mp hv₁L with ⟨a₁, ha₁⟩
            rcases (mem_stdLattice_iff v₂).mp hv₂L with ⟨a₂, ha₂⟩
            rw [mem_stdLattice_iff]
            refine ⟨fun i => zy i - k₀ * a₁ i - k₁ * a₂ i, ?_⟩
            ext i
            have hi := congr_fun hy_eq i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha₁, ha₂] at hi ⊢
            dsimp [α₀, α₁]
            push_cast
            linarith
          by_cases hsum : α₀ + α₁ ≤ 1
          · refine ⟨α₀, α₁, hα₀_lo, hα₀_hi, hα₁_lo, hα₁_hi, hsum, ?_, hwL⟩
            tauto
          · push Not at hsum
            have hw2L : (1 - α₀) • v₁ + (1 - α₁) • v₂ ∈ lattice (LinearEquiv.refl ℝ (Space 2)) := by
              rcases (mem_stdLattice_iff (α₀ • v₁ + α₁ • v₂)).mp hwL with ⟨zw, hzw⟩
              rcases (mem_stdLattice_iff v₁).mp hv₁L with ⟨a₁, ha₁⟩
              rcases (mem_stdLattice_iff v₂).mp hv₂L with ⟨a₂, ha₂⟩
              rw [mem_stdLattice_iff]
              refine ⟨fun i => a₁ i + a₂ i - zw i, ?_⟩
              ext i
              have hi := congr_fun hzw i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha₁, ha₂] at hi ⊢
              push_cast
              linarith
            exact ⟨1 - α₀, 1 - α₁, by linarith, by linarith, by linarith, by linarith,
              by linarith, Or.inl (by linarith), hw2L⟩
        obtain ⟨β₀, β₁, hβ₀_lo, hβ₀_hi, hβ₁_lo, hβ₁_hi, hβ_sum, hβ_ne, hwL⟩ := hexists_beta
        set w : Space 2 := β₀ • v₁ + β₁ • v₂
        have hw_ne : w ≠ 0 := by
          intro hw0
          have h00 := Fintype.linearIndependent_iff.mp hli ![β₀, β₁]
            (by simpa [Fin.sum_univ_two, w] using hw0)
          rcases hβ_ne with h | h
          · exact h (by simpa using h00 0)
          · exact h (by simpa using h00 1)
        by_cases hβ₁0 : β₁ = 0
        · have hβ₀_pos : 0 < β₀ := lt_of_le_of_ne hβ₀_lo (Ne.symm (hβ_ne.resolve_right (by simp [hβ₁0])))
          have hw_eq : w = β₀ • v₁ := by simp [w, hβ₁0]
          obtain ⟨x₁, hx₁K, hv₁x⟩ := hv₁K
          have hle := mins_zero_le_of_mem_scale (by omega : 0 < 2)
            (mul_pos hβ₀_pos hl₁_pos) hwL hw_ne hx₁K (by rw [hw_eq, hv₁x, smul_smul])
          have hlt : β₀ * l₁ < l₁ := by nlinarith
          linarith
        · have hβ₁_pos : 0 < β₁ := lt_of_le_of_ne hβ₁_lo (Ne.symm hβ₁0)
          have hw_li : LinearIndependent ℝ ![v₁, w] := by
            rw [linearIndependent_pair_iff]
            have hdetw : v₁ 0 * w 1 - v₁ 1 * w 0 = β₁ * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) := by
              simp [w]; ring
            rw [hdetw]
            exact mul_ne_zero hβ₁_pos.ne' hdet_ne
          set r : ℝ := β₀ * l₁ + β₁ * l₂
          have hr_pos : 0 < r := by nlinarith
          have hr_lt : r < l₂ := by
            by_cases hβ₀0 : β₀ = 0
            · dsimp [r]; rw [hβ₀0, zero_mul, zero_add]; nlinarith
            · have hβ₀_pos : 0 < β₀ := lt_of_le_of_ne hβ₀_lo (Ne.symm hβ₀0)
              dsimp [r]; nlinarith
          have hw_scale : ∃ x ∈ K, w = r • x := by
            obtain ⟨x₁, hx₁K, hv₁x⟩ := hv₁K
            obtain ⟨x₂, hx₂K, hv₂x⟩ := hv₂K
            by_cases hβ₀0 : β₀ = 0
            · refine ⟨x₂, hx₂K, ?_⟩
              simp [w, r, hβ₀0, hv₂x, smul_smul, l₂]
            · have hβ₀_pos : 0 < β₀ := lt_of_le_of_ne hβ₀_lo (Ne.symm hβ₀0)
              have h1 : ∃ x ∈ K, β₀ • v₁ = (β₀ * l₁) • x := ⟨x₁, hx₁K, by rw [hv₁x, smul_smul]⟩
              have h2 : ∃ x ∈ K, β₁ • v₂ = (β₁ * l₂) • x := ⟨x₂, hx₂K, by rw [hv₂x, smul_smul]⟩
              exact add_scale_mem hconv (mul_pos hβ₀_pos hl₁_pos) (mul_pos hβ₁_pos hl₂_pos) h1 h2
          have hl₂_le := mins_one_le_of_pair hconv h0K hl₁_pos hr_pos hw_li hv₁L hwL hv₁K hw_scale
          have hmax_lt : max l₁ r < l₂ := max_lt hstrict hr_lt
          linarith
      refine ⟨![k₀, k₁], ?_⟩
      have hc0 : c 0 = (k₀ : ℝ) := by dsimp [α₀] at hα_zero; linarith [hα_zero.1]
      have hc1 : c 1 = (k₁ : ℝ) := by dsimp [α₁] at hα_zero; linarith [hα_zero.2]
      calc B (fun i => ((![k₀, k₁] i : ℤ) : ℝ))
          = c 0 • v₁ + c 1 • v₂ := by
              ext i; fin_cases i <;> simp [B, fwd, hc0, hc1]
        _ = y := hy_eq
  refine ⟨B, hlat_eq, ?_, ?_⟩
  · obtain ⟨x₁, hx₁K, hv₁x⟩ := hv₁K
    refine ⟨B.symm x₁, by simpa using hx₁K, ?_⟩
    apply B.injective
    rw [hBe0, map_smul, B.apply_symm_apply, hv₁x]
  · obtain ⟨x₂, hx₂K, hv₂x⟩ := hv₂K
    refine ⟨B.symm x₂, by simpa using hx₂K, ?_⟩
    apply B.injective
    rw [hBe1, map_smul, B.apply_symm_apply, hv₂x]

lemma bhw_dim_two_normalized {K : Set (Space 2)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (hle1 : ∀ i : Fin 2, successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) i ≤ 1)
    (hdrop : Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨1, by omega⟩ + 1) <
      Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨0, by omega⟩ + 1))
    (he0 : ∃ x ∈ K, (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) =
      successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨0, by omega⟩ • x) :
    ((K ∩ lattice (LinearEquiv.refl ℝ (Space 2))).ncard : ℤ) ≤
      Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨0, by omega⟩ + 1) *
      Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨1, by omega⟩ + 1) := by
  classical
  set l₁ := successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨0, by omega⟩
  set l₂ := successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨1, by omega⟩
  set m₁ : ℤ := Int.floor (2 / l₁ + 1)
  set m₂ : ℤ := Int.floor (2 / l₂ + 1)
  have hl₁_pos : 0 < l₁ := successiveMin_pos hK hconv hne hsym ⟨0, by omega⟩
  have hl₂_pos : 0 < l₂ := successiveMin_pos hK hconv hne hsym ⟨1, by omega⟩
  have hl₂_le1 : l₂ ≤ 1 := hle1 ⟨1, by omega⟩
  have hl₁_lt_l₂ : l₁ < l₂ := by
    by_contra hge
    push Not at hge
    have hdiv : 2 / l₁ ≤ 2 / l₂ := div_le_div_of_nonneg_left (by norm_num) hl₂_pos hge
    have hfl : Int.floor (2 / l₁ + 1) ≤ Int.floor (2 / l₂ + 1) := Int.floor_mono (by linarith)
    linarith [hdrop]
  have h0K : (0 : Space 2) ∈ K := zero_mem_of_symm hconv hne hsym
  have hm₂_ge3 : (3 : ℤ) ≤ m₂ := by
    rw [Int.le_floor]
    have h2 : (2 : ℝ) ≤ 2 / l₂ := by
      rw [le_div_iff₀ hl₂_pos]; linarith
    norm_num; linarith
  have hm₁_ge_m₂_add1 : m₂ + 1 ≤ m₁ := by omega
  have hm₁_gt : (2 / l₁ : ℝ) < (m₁ : ℝ) := by
    have := Int.lt_floor_add_one (2 / l₁)
    have hfl : m₁ = Int.floor (2 / l₁) + 1 := by
      dsimp [m₁]; exact Int.floor_add_one (2 / l₁)
    rw [hfl]; push_cast; linarith
  have hm₂_gt : (2 / l₂ : ℝ) < (m₂ : ℝ) := by
    have := Int.lt_floor_add_one (2 / l₂)
    have hfl : m₂ = Int.floor (2 / l₂) + 1 := by
      dsimp [m₂]; exact Int.floor_add_one (2 / l₂)
    rw [hfl]; push_cast; linarith
  have hm₁_pos_r : (0 : ℝ) < (m₁ : ℝ) := by
    have : (3 : ℤ) < m₁ := by omega
    exact_mod_cast (by omega : (0 : ℤ) < m₁)
  have hm₂_pos_r : (0 : ℝ) < (m₂ : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) < m₂)
  let e₀ : Space 2 := fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0
  have he₀L : e₀ ∈ lattice (LinearEquiv.refl ℝ (Space 2)) := by
    rw [mem_stdLattice_iff]
    exact ⟨fun i => if i = 0 then 1 else 0, by ext i; fin_cases i <;> simp [e₀]⟩
  -- Key property: no integer vector `(q, 1)` lies in `r • K` with `0 < r < l₂`.
  have hq1_ge : ∀ (q : ℤ) (r : ℝ), 0 < r →
      (∃ x ∈ K, ![(q : ℝ), (1 : ℝ)] = r • x) → l₂ ≤ r := by
    intro q r hr hx
    have hli : LinearIndependent ℝ ![e₀, ![(q : ℝ), (1 : ℝ)]] := by
      rw [linearIndependent_pair_iff]
      simp [e₀]
    have hqL : ![(q : ℝ), (1 : ℝ)] ∈ lattice (LinearEquiv.refl ℝ (Space 2)) := by
      rw [mem_stdLattice_iff]
      exact ⟨![q, 1], by ext i; fin_cases i <;> simp⟩
    have hle := mins_one_le_of_pair hconv h0K hl₁_pos hr hli he₀L hqL he0 hx
    by_contra hlt
    push Not at hlt
    have : max l₁ r < l₂ := max_lt hl₁_lt_l₂ hlt
    linarith
  -- Step 1: Height bound `|p 1| < m₂` for every `p ∈ K`.
  have hheight : ∀ p ∈ K, |p 1| < (m₂ : ℝ) := by
    intro p hpK
    by_contra hge
    push Not at hge
    -- Replace `p` by `-p` if `p 1 < 0` so `y := p' 1 ≥ m₂ > 2 / l₂`.
    have hpos_pt : ∃ p' ∈ K, (m₂ : ℝ) ≤ p' 1 := by
      rcases le_or_gt 0 (p 1) with hnonneg | hneg
      · exact ⟨p, hpK, by rwa [abs_of_nonneg hnonneg] at hge⟩
      · refine ⟨-p, hsym p hpK, ?_⟩
        rw [abs_of_neg hneg] at hge
        simpa using hge
    obtain ⟨p', hp'K, hy_ge⟩ := hpos_pt
    set y : ℝ := p' 1
    have hy_pos : 0 < y := lt_of_lt_of_le hm₂_pos_r hy_ge
    have hy_gt : 2 / l₂ < y := lt_of_lt_of_le hm₂_gt hy_ge
    have hinv_lt : 1 / y < l₂ / 2 := by
      rw [div_lt_div_iff₀ hy_pos (by norm_num : (0 : ℝ) < 2)]
      rw [div_lt_iff₀ hl₂_pos] at hy_gt
      linarith
    let q : ℤ := Int.floor (p' 0 / y + 1 / 2)
    set δ : ℝ := (q : ℝ) - p' 0 / y
    have hδ_abs : |δ| ≤ 1 / 2 := by
      have h1 : (q : ℝ) ≤ p' 0 / y + 1 / 2 := Int.floor_le _
      have h2 : p' 0 / y + 1 / 2 < (q : ℝ) + 1 := Int.lt_floor_add_one _
      rw [abs_le]; constructor <;> dsimp [δ] <;> linarith
    have hvec : ![(q : ℝ), (1 : ℝ)] = (1 / y) • p' + δ • e₀ := by
      ext i; fin_cases i
      · simp [e₀, δ]; field_simp [hy_pos.ne']; ring
      · simp [e₀]; exact (inv_mul_cancel₀ hy_pos.ne').symm
    have hmem_p' : ∃ x ∈ K, (1 / y) • p' = (1 / y) • x := ⟨p', hp'K, rfl⟩
    by_cases hδ0 : δ = 0
    · have hq1 : ∃ x ∈ K, ![(q : ℝ), (1 : ℝ)] = (1 / y) • x := by
        refine ⟨p', hp'K, ?_⟩
        rw [hvec, hδ0, zero_smul, add_zero]
      have := hq1_ge q (1 / y) (by positivity) hq1
      linarith
    · have hδ_pos : 0 < |δ| := abs_pos.mpr hδ0
      have hmem_e₀ : ∃ x ∈ K, δ • e₀ = (|δ| * l₁) • x := by
        obtain ⟨x₀, hx₀K, he₀x⟩ := he0
        rcases lt_or_gt_of_ne hδ0 with hneg | hpos
        · refine ⟨-x₀, hsym x₀ hx₀K, ?_⟩
          dsimp only [e₀]
          rw [abs_of_neg hneg, he₀x, smul_neg, smul_smul, ← neg_smul, neg_mul, neg_neg]
        · refine ⟨x₀, hx₀K, ?_⟩
          dsimp only [e₀]
          rw [abs_of_pos hpos, he₀x, smul_smul]
      have hq1 := add_scale_mem hconv (by positivity : 0 < 1 / y) (mul_pos hδ_pos hl₁_pos) hmem_p' hmem_e₀
      rw [← hvec] at hq1
      have hle := hq1_ge q (1 / y + |δ| * l₁) (by positivity) hq1
      have hbound : |δ| * l₁ ≤ (1 / 2) * l₁ := mul_le_mul_of_nonneg_right hδ_abs hl₁_pos.le
      linarith
  -- Map `K ∩ ℤ²` bijectively to a finite set `Z ⊆ ℤ × ℤ`.
  have hfin_K : (K ∩ lattice (LinearEquiv.refl ℝ (Space 2))).Finite :=
    bounded_inter_stdLattice_finite hK.isBounded
  let toPt : ℤ × ℤ → Space 2 := fun p => ![(p.1 : ℝ), (p.2 : ℝ)]
  have htoPt_inj : Function.Injective toPt := by
    intro a b h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp [toPt] at h0 h1
    exact Prod.ext h0 h1
  let Zset : Set (ℤ × ℤ) := toPt ⁻¹' (K ∩ lattice (LinearEquiv.refl ℝ (Space 2)))
  have hZfin : Zset.Finite := hfin_K.preimage (htoPt_inj.injOn)
  let Z : Finset (ℤ × ℤ) := hZfin.toFinset
  have hZ_mem : ∀ p : ℤ × ℤ, p ∈ Z ↔ toPt p ∈ K := by
    intro p
    simp only [Z, Set.Finite.mem_toFinset, Zset, Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · exact fun h => h.1
    · intro hp
      refine ⟨hp, ?_⟩
      rw [mem_stdLattice_iff]
      exact ⟨![p.1, p.2], by ext i; fin_cases i <;> simp [toPt]⟩
  have hcard_eq : (K ∩ lattice (LinearEquiv.refl ℝ (Space 2))).ncard = Z.card := by
    have himg : toPt '' (Z : Set (ℤ × ℤ)) = K ∩ lattice (LinearEquiv.refl ℝ (Space 2)) := by
      ext y
      constructor
      · rintro ⟨p, hpZ, rfl⟩
        exact ⟨(hZ_mem p).mp hpZ, (mem_stdLattice_iff _).mpr ⟨![p.1, p.2], by ext i; fin_cases i <;> simp [toPt]⟩⟩
      · rintro ⟨hyK, hyL⟩
        rcases (mem_stdLattice_iff y).mp hyL with ⟨z, rfl⟩
        refine ⟨(z 0, z 1), (hZ_mem _).mpr ?_, ?_⟩
        · convert hyK using 1; ext i; fin_cases i <;> simp [toPt]
        · ext i; fin_cases i <;> simp [toPt]
    rw [← himg, Set.ncard_image_of_injective _ htoPt_inj, Set.ncard_coe_finset]
  -- Define horizontal row slices `row j := {x : ℤ | (x, j) ∈ Z}`.
  let row : ℤ → Finset ℤ := fun j => (Z.filter (fun p => p.2 = j)).image Prod.fst
  have hmem_row : ∀ j x : ℤ, x ∈ row j ↔ toPt (x, j) ∈ K := by
    intro j x
    simp only [row, Finset.mem_image, Finset.mem_filter, hZ_mem]
    constructor
    · rintro ⟨⟨x', j'⟩, ⟨hK', rfl⟩, rfl⟩; exact hK'
    · intro hK'; exact ⟨(x, j), ⟨hK', rfl⟩, rfl⟩
  -- Step 2: Single-row bound `(row j).card ≤ m₁`.
  have hrow_le : ∀ j : ℤ, ((row j).card : ℤ) ≤ m₁ := by
    intro j
    by_cases hne_row : (row j).Nonempty
    · let a : ℤ := (row j).min' hne_row
      let b : ℤ := (row j).max' hne_row
      have ha_mem : toPt (a, j) ∈ K := (hmem_row j a).mp (Finset.min'_mem _ hne_row)
      have hb_mem : toPt (b, j) ∈ K := (hmem_row j b).mp (Finset.max'_mem _ hne_row)
      have hdiff_lt : b - a < m₁ := by
        by_contra hge
        push Not at hge
        have hba_pos : (0 : ℝ) < ((b - a : ℤ) : ℝ) := by
          have : (0 : ℤ) < b - a := by omega
          exact_mod_cast this
        have hmid : (1 / 2 : ℝ) • toPt (b, j) + (1 / 2 : ℝ) • (-toPt (a, j)) ∈ K :=
          hconv hb_mem (hsym _ ha_mem) (by norm_num) (by norm_num) (by norm_num)
        have he₀_eq : e₀ = (2 / ((b - a : ℤ) : ℝ)) •
            ((1 / 2 : ℝ) • toPt (b, j) + (1 / 2 : ℝ) • (-toPt (a, j))) := by
          ext i; fin_cases i
          · simp only [e₀, toPt, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
            have hba_ne : (b : ℝ) - (a : ℝ) ≠ 0 := by
              have : ((b - a : ℤ) : ℝ) ≠ 0 := hba_pos.ne'
              simpa using this
            change (1 : ℝ) = (2 / ((b - a : ℤ) : ℝ)) * ((1 / 2 : ℝ) * (b : ℝ) + (1 / 2 : ℝ) * -(a : ℝ))
            push_cast
            field_simp [hba_ne]
            ring
          · simp [e₀, toPt]
        have hle := mins_zero_le_of_mem_scale (by omega : 0 < 2) (by positivity) he₀L
          (by intro h; have := congr_fun h 0; simp [e₀] at this) hmid he₀_eq
        have hm₁_le : (m₁ : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast hge
        have hlt_r : 2 / ((b - a : ℤ) : ℝ) < l₁ := by
          rw [div_lt_iff₀ hba_pos]
          rw [div_lt_iff₀ hl₁_pos] at hm₁_gt
          nlinarith
        linarith
      have hsub : row j ⊆ Finset.Icc a b := fun x hx =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩
      have hcard_Icc : ((Finset.Icc a b).card : ℤ) = b - a + 1 := by
        rw [Int.card_Icc]
        have hab : a ≤ b := Finset.min'_le _ b (Finset.max'_mem _ hne_row)
        omega
      have hle_c : ((row j).card : ℤ) ≤ ((Finset.Icc a b).card : ℤ) :=
        Int.ofNat_le.mpr (Finset.card_le_card hsub)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_row]
      simp; omega
  -- Step 3: Paired-row bound `(row j).card + (row (j + m₂)).card ≤ m₁`.
  have hpair_le : ∀ j : ℤ, ((row j).card : ℤ) + ((row (j + m₂)).card : ℤ) ≤ m₁ := by
    intro j
    by_cases h1 : (row j).Nonempty
    · by_cases h2 : (row (j + m₂)).Nonempty
      · let a₁ : ℤ := (row j).min' h1
        let b₁ : ℤ := (row j).max' h1
        let a₂ : ℤ := (row (j + m₂)).min' h2
        let b₂ : ℤ := (row (j + m₂)).max' h2
        have ha₁K : toPt (a₁, j) ∈ K := (hmem_row j a₁).mp (Finset.min'_mem _ h1)
        have hb₁K : toPt (b₁, j) ∈ K := (hmem_row j b₁).mp (Finset.max'_mem _ h1)
        have ha₂K : toPt (a₂, j + m₂) ∈ K := (hmem_row (j + m₂) a₂).mp (Finset.min'_mem _ h2)
        have hb₂K : toPt (b₂, j + m₂) ∈ K := (hmem_row (j + m₂) b₂).mp (Finset.max'_mem _ h2)
        have hc1 : ((row j).card : ℤ) ≤ b₁ - a₁ + 1 := by
          have hsub : row j ⊆ Finset.Icc a₁ b₁ := fun x hx =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩
          have hle := Int.ofNat_le.mpr (Finset.card_le_card hsub)
          rw [Int.card_Icc] at hle
          have hab : a₁ ≤ b₁ := Finset.min'_le _ b₁ (Finset.max'_mem _ h1)
          omega
        have hc2 : ((row (j + m₂)).card : ℤ) ≤ b₂ - a₂ + 1 := by
          have hsub : row (j + m₂) ⊆ Finset.Icc a₂ b₂ := fun x hx =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩
          have hle := Int.ofNat_le.mpr (Finset.card_le_card hsub)
          rw [Int.card_Icc] at hle
          have hab : a₂ ≤ b₂ := Finset.min'_le _ b₂ (Finset.max'_mem _ h2)
          omega
        suffices hsum_le : ((row j).card : ℤ) + ((row (j + m₂)).card : ℤ) ≤ m₂ + 1 by omega
        by_contra hbig
        push Not at hbig
        let L : ℤ := a₂ - b₁
        let U : ℤ := b₂ - a₁
        have hLU : L + m₂ ≤ U := by omega
        let q : ℤ := (L + m₂ - 1) / m₂
        have hq_lo : L ≤ q * m₂ := by
          have hmod := Int.emod_lt_of_pos (L + m₂ - 1) (by omega : 0 < m₂)
          have hdiv : m₂ * q + (L + m₂ - 1) % m₂ = L + m₂ - 1 := Int.mul_ediv_add_emod (L + m₂ - 1) m₂
          nlinarith
        have hq_hi : q * m₂ ≤ U := by
          have hmod := Int.emod_nonneg (L + m₂ - 1) (by omega : m₂ ≠ 0)
          have hdiv : m₂ * q + (L + m₂ - 1) % m₂ = L + m₂ - 1 := Int.mul_ediv_add_emod (L + m₂ - 1) m₂
          nlinarith
        have hUL_pos : (0 : ℝ) < ((U - L : ℤ) : ℝ) := by
          have : (0 : ℤ) < U - L := by omega
          exact_mod_cast this
        set t : ℝ := (((q * m₂ - L : ℤ) : ℝ)) / (((U - L : ℤ) : ℝ))
        have ht0 : 0 ≤ t := div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ q * m₂ - L)) hUL_pos.le
        have ht1 : t ≤ 1 := by
          rw [div_le_one hUL_pos]
          exact_mod_cast (by omega : q * m₂ - L ≤ U - L)
        let pMinus : Space 2 := (1 / 2 : ℝ) • toPt (a₂, j + m₂) + (1 / 2 : ℝ) • (-toPt (b₁, j))
        let pPlus : Space 2 := (1 / 2 : ℝ) • toPt (b₂, j + m₂) + (1 / 2 : ℝ) • (-toPt (a₁, j))
        have hpMinusK : pMinus ∈ K :=
          hconv ha₂K (hsym _ hb₁K) (by norm_num) (by norm_num) (by norm_num)
        have hpPlusK : pPlus ∈ K :=
          hconv hb₂K (hsym _ ha₁K) (by norm_num) (by norm_num) (by norm_num)
        let pMid : Space 2 := (1 - t) • pMinus + t • pPlus
        have hpMidK : pMid ∈ K := hconv hpMinusK hpPlusK (sub_nonneg.mpr ht1) ht0 (by ring)
        have hq1_eq : ![(q : ℝ), (1 : ℝ)] = (2 / (m₂ : ℝ)) • pMid := by
          ext i; fin_cases i
          · simp only [pMid, pMinus, pPlus, toPt, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
              smul_eq_mul]
            have hUL_ne : (U : ℝ) - (L : ℝ) ≠ 0 := by
              have : ((U - L : ℤ) : ℝ) ≠ 0 := hUL_pos.ne'
              simpa using this
            have hcombo : (1 - t) * (L : ℝ) + t * (U : ℝ) = (q : ℝ) * (m₂ : ℝ) := by
              dsimp [t]
              push_cast
              field_simp [hUL_ne]
              ring
            have hL : (L : ℝ) = (a₂ : ℝ) - (b₁ : ℝ) := by dsimp [L]; push_cast; ring
            have hU : (U : ℝ) = (b₂ : ℝ) - (a₁ : ℝ) := by dsimp [U]; push_cast; ring
            change (q : ℝ) = (2 / (m₂ : ℝ)) *
              ((1 - t) * ((1 / 2 : ℝ) * (a₂ : ℝ) + (1 / 2 : ℝ) * -(b₁ : ℝ)) +
               t * ((1 / 2 : ℝ) * (b₂ : ℝ) + (1 / 2 : ℝ) * -(a₁ : ℝ)))
            field_simp [hm₂_pos_r.ne']
            linear_combination -hcombo + (1 - t) * hL + t * hU
          · simp only [pMid, pMinus, pPlus, toPt, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
              smul_eq_mul]
            change (1 : ℝ) = (2 / (m₂ : ℝ)) *
              ((1 - t) * ((1 / 2 : ℝ) * ((j + m₂ : ℤ) : ℝ) + (1 / 2 : ℝ) * -(j : ℝ)) +
               t * ((1 / 2 : ℝ) * ((j + m₂ : ℤ) : ℝ) + (1 / 2 : ℝ) * -(j : ℝ)))
            push_cast
            field_simp [hm₂_pos_r.ne']
            ring
        have hle := hq1_ge q (2 / (m₂ : ℝ)) (by positivity) ⟨pMid, hpMidK, hq1_eq⟩
        have hlt : 2 / (m₂ : ℝ) < l₂ := by
          rw [div_lt_iff₀ hm₂_pos_r]
          rw [div_lt_iff₀ hl₂_pos] at hm₂_gt
          linarith
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp h2]; simp [hrow_le j]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h1]; simp [hrow_le (j + m₂)]
  -- Step 4: Partition `Z` by `y ∈ (-m₂, m₂)` into `row 0` and pairs `(row (r - m₂), row r)`.
  have hZ_y : ∀ p ∈ Z, p.2 ∈ Finset.Ioo (-m₂) m₂ := by
    intro p hpZ
    have hlt := hheight (toPt p) ((hZ_mem p).mp hpZ)
    have hlt' : |(p.2 : ℝ)| < (m₂ : ℝ) := by simpa [toPt] using hlt
    have habs : |p.2| < m₂ := by exact_mod_cast hlt'
    rw [Finset.mem_Ioo]
    exact abs_lt.mp habs
  have hZ_sum : (Z.card : ℤ) = ∑ j ∈ Finset.Ioo (-m₂) m₂, ((row j).card : ℤ) := by
    have hcard_row : ∀ j : ℤ, (row j).card = (Z.filter (fun p => p.2 = j)).card := by
      intro j
      dsimp [row]
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      have ha2 : a.2 = j := (Finset.mem_filter.mp ha).2
      have hb2 : b.2 = j := (Finset.mem_filter.mp hb).2
      exact Prod.ext hab (ha2.trans hb2.symm)
    have hnat : Z.card = ∑ j ∈ Finset.Ioo (-m₂) m₂, (row j).card := by
      simp_rw [hcard_row]
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hp => ⟨p.2, hZ_y p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      · intro i _ j _ hij
        show Disjoint {p ∈ Z | p.2 = i} {p ∈ Z | p.2 = j}
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hij ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    exact_mod_cast hnat
  have hIoo_split : Finset.Ioo (-m₂) m₂ =
      insert (0 : ℤ) (Finset.Ioo (0 : ℤ) m₂ ∪ Finset.Ioo (-m₂) (0 : ℤ)) := by
    ext j
    simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union]
    omega
  have hsum_split : ∑ j ∈ Finset.Ioo (-m₂) m₂, ((row j).card : ℤ) =
      ((row 0).card : ℤ) +
      ∑ r ∈ Finset.Ioo (0 : ℤ) m₂, (((row (r - m₂)).card : ℤ) + ((row r).card : ℤ)) := by
    rw [hIoo_split, Finset.sum_insert (by simp)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ioo] at h1 h2; omega)]
    have hbij : ∑ j ∈ Finset.Ioo (-m₂) (0 : ℤ), ((row j).card : ℤ) =
        ∑ r ∈ Finset.Ioo (0 : ℤ) m₂, ((row (r - m₂)).card : ℤ) := by
      refine Finset.sum_bij (fun j _ => j + m₂) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ioo] at hj ⊢; omega
      · intro a _ b _ hab; omega
      · intro r hr
        refine ⟨r - m₂, ?_, by omega⟩
        simp only [Finset.mem_Ioo] at hr ⊢; omega
      · intro j _; rw [add_sub_cancel_right]
    rw [hbij, Finset.sum_add_distrib]
    ring
  rw [hcard_eq, hZ_sum, hsum_split]
  have hpairs_bound : ∑ r ∈ Finset.Ioo (0 : ℤ) m₂, (((row (r - m₂)).card : ℤ) + ((row r).card : ℤ)) ≤
      ∑ _r ∈ Finset.Ioo (0 : ℤ) m₂, m₁ := by
    apply Finset.sum_le_sum
    intro r _
    have hp := hpair_le (r - m₂)
    simpa [sub_add_cancel] using hp
  have hcard_Ioo : ((Finset.Ioo (0 : ℤ) m₂).card : ℤ) = m₂ - 1 := by
    rw [Int.card_Ioo]; omega
  calc ((row 0).card : ℤ) +
        ∑ r ∈ Finset.Ioo (0 : ℤ) m₂, (((row (r - m₂)).card : ℤ) + ((row r).card : ℤ))
      ≤ m₁ + ∑ _r ∈ Finset.Ioo (0 : ℤ) m₂, m₁ := add_le_add (hrow_le 0) hpairs_bound
    _ = m₁ + ((Finset.Ioo (0 : ℤ) m₂).card : ℤ) * m₁ := by simp
    _ = m₁ + (m₂ - 1) * m₁ := by rw [hcard_Ioo]
    _ = m₁ * m₂ := by ring

lemma bhw_dim_two (K : Set (Space 2))
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (hle1 : ∀ i : Fin 2, successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) i ≤ 1)
    (hdrop : Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨1, by omega⟩ + 1) <
      Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨0, by omega⟩ + 1)) :
    ((K ∩ lattice (LinearEquiv.refl ℝ (Space 2))).ncard : ℤ) ≤
      ∏ i : Fin 2,
        Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) i + 1) := by
  have hl₁_pos := successiveMin_pos hK hconv hne hsym ⟨0, by omega⟩
  have hl₂_pos := successiveMin_pos hK hconv hne hsym ⟨1, by omega⟩
  have hstrict : successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨0, by omega⟩ <
      successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨1, by omega⟩ := by
    by_contra hge
    push Not at hge
    have hdiv : 2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨0, Nat.zero_lt_two⟩ ≤
        2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨1, Nat.one_lt_two⟩ :=
      div_le_div_of_nonneg_left (by norm_num) hl₂_pos hge
    have hfl := Int.floor_mono (by linarith :
      2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨0, Nat.zero_lt_two⟩ + 1 ≤
      2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) ⟨1, Nat.one_lt_two⟩ + 1)
    linarith [hdrop]
  obtain ⟨B, hlat_eq, he0, _he1⟩ := exists_unimodular_minima_basis_two hK hconv hne hsym hstrict
  let K' : Set (Space 2) := B ⁻¹' K
  have hK'comp : IsCompact K' := isCompact_preimage_equiv B hK
  have hK'conv : Convex ℝ K' := hconv.linear_preimage B.toLinearMap
  have hK'int : (interior K').Nonempty := interior_preimage_equiv_nonempty B hne
  have hK'sym : ∀ x ∈ K', -x ∈ K' := fun x hx => by
    show B (-x) ∈ K
    rw [map_neg]
    exact hsym (B x) hx
  have hmins_eq : ∀ i : Fin 2,
      successiveMin K' (lattice (LinearEquiv.refl ℝ (Space 2))) i =
      successiveMin K (lattice (LinearEquiv.refl ℝ (Space 2))) i := fun i => by
    rw [successiveMin_preimage_equiv B K i, hlat_eq]
  have hcard_eq : (K' ∩ lattice (LinearEquiv.refl ℝ (Space 2))).ncard =
      (K ∩ lattice (LinearEquiv.refl ℝ (Space 2))).ncard := by
    rw [ncard_inter_lattice_preimage B K, hlat_eq]
  have hbound := bhw_dim_two_normalized hK'comp hK'conv hK'int hK'sym
    (fun i => by rw [hmins_eq i]; exact hle1 i)
    (by simpa only [hmins_eq] using hdrop)
    (by simpa only [hmins_eq] using he0)
  rw [Fin.prod_univ_two, ← hcard_eq]
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  rw [← hmins_eq 0, ← hmins_eq 1, ← h0, ← h1]
  exact hbound

theorem main : H1 → H2 → OMA.R_arxiv_2603_00007_R1.H1 := by
  intro h1 h2 d hd K hK hconv hne hsym hle1 hdrop
  by_cases hd2 : d = 2
  · subst hd2
    exact bhw_dim_two K hK hconv hne hsym hle1 hdrop
  · by_cases hd34 : d = 3 ∨ d = 4
    · exact h1 d hd34 K hK hconv hne hsym hle1 hdrop
    · exact h2 d (by omega) K hK hconv hne hsym hle1 hdrop

end OMA.R_arxiv_2603_00007_R1_H1_R1
