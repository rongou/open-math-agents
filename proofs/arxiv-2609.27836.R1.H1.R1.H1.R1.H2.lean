import OMAReductions.R_arxiv_2609_27836_R1_H1_R1_H1_R1

-- Step arxiv-2609.27836.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction arxiv-2609.27836.R1.H1.R1.H1.R1
-- Credit: @zepedroc
-- H2 := ∀ (m n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ m → 2 ≤ n →     ReversibleKernel P π → ∀ (f : Counts m → ℝ) (v : Fin m),     1 ≤ 2 * (m : ℝ) * π v →     let K (w : S_arxiv_2609_27836.Path m n) := occupation (fun i : Fin n => w i.castSucc)     let p (w : S_arxiv_2609_27836.Path m n) := pathWeight P (fun x => if x = v then 1 else 0) w     let c := ∑ w, p w * f (K w)     let B := 3 * (m : ℝ) / baseGap P π     (∑ w : S_arxiv_2609_27836.Path m n, if K w v = 0 then pathWeight P π w * (f (K w) - c) ^ 2 else 0) ≤       (60 * B ^ 2 + 4 * (n : ℝ) * B) * windowEnergy n P π f

/-! Finite-path proof of the centered anchor-free estimate. -/

open scoped BigOperators Matrix Classical Topology
open OMA.S_arxiv_2609_27836

namespace AnchorFreeProof

-- Base-gap positivity and path marginals follow the reduction by @zepedroc.
-- The path extensions also follow @claudevsmith-coder and the sibling proof by @sashaMSU.

private def baseEnergy₂ {m : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (f : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2

private lemma stationary {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (j : Fin m) : ∑ i, π i * P i j = π j := by
  simp_rw [hP.2.2.2.2.1 _ j, ← Finset.mul_sum, hP.2.2.2.1 j, mul_one]

private lemma baseEnergy₂_nonneg {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (f : Fin m → ℝ) : 0 ≤ baseEnergy₂ P π f :=
  Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hP.1 i).le (hP.2.2.1 i j)) (sq_nonneg _)

private lemma variance_le_center {α : Type*} [Fintype α] {p f : α → ℝ}
    (hp : ∑ i, p i = 1) (c : ℝ) : variance p f ≤ ∑ i, p i * (f i - c) ^ 2 := by
  let μ := ∑ i, p i * f i
  have hzero : ∑ i, p i * (f i - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    exact sub_self _
  have hshift :
      ∑ i, p i * (f i - c) ^ 2 = variance p f + (μ - c) ^ 2 := by
    calc
      _ = ∑ i, (p i * (f i - μ) ^ 2 +
          p i * (f i - μ) * (2 * (μ - c)) + p i * (μ - c) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hzero, hp, zero_mul,
          add_zero, one_mul, variance, μ]
  rw [hshift]
  linarith [sq_nonneg (μ - c)]


private lemma edge_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {i j : Fin m} (hij : 0 < P i j)
    (f : Fin m → ℝ) : (f i - f j) ^ 2 ≤ (π i * P i j)⁻¹ * baseEnergy₂ P π f := by
  have hnonneg (x y : Fin m) : 0 ≤ π x * P x y * (f x - f y) ^ 2 :=
    mul_nonneg (mul_nonneg (hP.1 x).le (hP.2.2.1 x y)) (sq_nonneg _)
  have hb : π i * P i j * (f i - f j) ^ 2 ≤ baseEnergy₂ P π f :=
    (Finset.single_le_sum (fun y _ => hnonneg i y) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hnonneg x y)
        (Finset.mem_univ i))
  rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos (hP.1 i) hij), mul_comm]
  exact hb

private lemma pow_bound {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (k : ℕ) (i j : Fin m) (hij : 0 < (P ^ k) i j) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Fin m → ℝ, (f i - f j) ^ 2 ≤ C * baseEnergy₂ P π f := by
  induction k generalizing i j with
  | zero =>
    have heq : i = j := by
      by_contra hne
      simp [hne] at hij
    subst j
    exact ⟨1, one_pos, fun f => by simpa using baseEnergy₂_nonneg hP f⟩
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at hij
    have hpos : ∃ x, 0 < (P ^ k) i x * P x j := by
      by_contra! h
      exact (not_lt_of_ge (Finset.sum_nonpos fun x _ => h x)) hij
    obtain ⟨x, hx⟩ := hpos
    have hik : 0 < (P ^ k) i x :=
      pos_of_mul_pos_left hx (hP.2.2.1 x j)
    have hxj : 0 < P x j := pos_of_mul_pos_right hx hik.le
    obtain ⟨C, hC, hbound⟩ := ih i x hik
    let c := (π x * P x j)⁻¹
    have hc : 0 < c := inv_pos.mpr (mul_pos (hP.1 x) hxj)
    refine ⟨2 * (C + c), by positivity, fun f => ?_⟩
    calc
      (f i - f j) ^ 2 ≤ 2 * ((f i - f x) ^ 2 + (f x - f j) ^ 2) := by
        nlinarith [sq_nonneg (f i - 2 * f x + f j)]
      _ ≤ 2 * (C * baseEnergy₂ P π f + c * baseEnergy₂ P π f) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (hbound f) (edge_bound hP hxj f)) (by norm_num)
      _ = 2 * (C + c) * baseEnergy₂ P π f := by ring

private lemma baseGap_pos {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π) :
    0 < baseGap P π := by
  let z : Fin m := ⟨0, by omega⟩
  let o : Fin m := ⟨1, by omega⟩
  let f₀ : Fin m → ℝ := fun i => if i = z then 1 else 0
  have ho : o ≠ z := by intro h; exact Nat.one_ne_zero (congrArg Fin.val h)
  have hex : 0 < variance π f₀ := by
    let μ := ∑ i, π i * f₀ i
    change 0 < ∑ i, π i * (f₀ i - μ) ^ 2
    have hterm (i : Fin m) (hi : f₀ i ≠ μ) :
        0 < ∑ j, π j * (f₀ j - μ) ^ 2 :=
      (mul_pos (hP.1 i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))).trans_le
        (Finset.single_le_sum (fun j _ => mul_nonneg (hP.1 j).le (sq_nonneg (f₀ j - μ)))
          (Finset.mem_univ i))
    by_cases hz : f₀ z = μ
    · apply hterm o
      rw [← hz]
      simp [f₀, ho]
    · exact hterm z hz
  have hpaths (i : Fin m) : ∃ C : ℝ, 0 < C ∧
      ∀ f : Fin m → ℝ, (f i - f z) ^ 2 ≤ C * baseEnergy₂ P π f := by
    obtain ⟨k, hk⟩ := hP.2.2.2.2.2 i z
    exact pow_bound hP k i z hk
  choose C hC hbound using hpaths
  let K := ∑ i, π i * C i
  have hK : 0 < K :=
    (mul_pos (hP.1 z) (hC z)).trans_le
      (Finset.single_le_sum (fun i _ => mul_nonneg (hP.1 i).le (hC i).le) (Finset.mem_univ z))
  have hvar (f : Fin m → ℝ) : variance π f ≤ K * baseEnergy₂ P π f := by
    refine (variance_le_center hP.2.1 (f z)).trans ?_
    rw [show K * baseEnergy₂ P π f = ∑ i, π i * C i * baseEnergy₂ P π f
      from Finset.sum_mul _ _ _]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound i f) (hP.1 i).le
  have hlow : 1 / (2 * K) ≤ baseGap P π := by
    unfold baseGap
    refine le_csInf ?_ ?_
    · exact ⟨_, f₀, hex, rfl⟩
    · rintro a ⟨f, hf, rfl⟩
      change 1 / (2 * K) ≤ baseEnergy₂ P π f / (2 * variance π f)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hvar f]
  exact (by positivity : 0 < 1 / (2 * K)).trans_le hlow


-- Adapted from the energy identity in the sibling H1 proof by @sashaMSU.
private def pair {m : ℕ} (π x y : Fin m → ℝ) : ℝ := ∑ i, π i * x i * y i

private lemma energy_pair {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (x : Fin m → ℝ) :
    (∑ i, ∑ j, π i * P i j * (x i - x j) ^ 2) =
      2 * (pair π x x - pair π x (P *ᵥ x)) := by
  have partL (i : Fin m) : ∑ j, π i * P i j * (x i * x i) = π i * x i * x i := by
    calc
      _ = ∑ j, P i j * (π i * x i * x i) :=
        Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [← Finset.sum_mul, hP.2.2.2.1 i, one_mul]
  have partR : (∑ i, ∑ j, π i * P i j * (x j * x j)) = pair π x x := by
    rw [Finset.sum_comm]
    unfold pair
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, stationary hP j, mul_assoc]
  have partCross (i : Fin m) : (∑ j, π i * P i j * (x i * x j)) = π i * x i * (P *ᵥ x) i := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc
    _ = (∑ i, ∑ j, (π i * P i j * (x i * x i) + π i * P i j * (x j * x j) -
        2 * (π i * P i j * (x i * x j)))) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, partL, partCross]
      rw [partR]
      change pair π x x + pair π x x - 2 * pair π x (P *ᵥ x) = _
      ring

private lemma base_poincare {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (g : Fin m → ℝ) :
    baseGap P π * variance π g ≤ pair π g g - pair π g (P *ᵥ g) := by
  have henergy := energy_pair hP g
  change baseEnergy₂ P π g = _ at henergy
  have hnon := baseEnergy₂_nonneg hP g
  have hvar : 0 ≤ variance π g :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hP.1 i).le (sq_nonneg _)
  rcases hvar.eq_or_lt with he | hp
  · rw [← he, mul_zero]
    linarith
  have hgap : baseGap P π ≤ baseEnergy₂ P π g / (2 * variance π g) := by
    unfold baseGap
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro a ⟨x, hx, rfl⟩
      exact div_nonneg (baseEnergy₂_nonneg hP x) (by positivity)
    · exact ⟨g, hp, rfl⟩
  have hb := (le_div_iff₀ (by positivity : 0 < 2 * variance π g)).mp hgap
  linarith

private lemma variance_eval {m : ℕ} {π g : Fin m → ℝ} (hπ : ∀ i, 0 < π i)
    {v y : Fin m} (hv : g v = 0) (hy : y ≠ v) :
    π y * (g y * g y) ≤ (1 + π y / π v) * variance π g := by
  classical
  let c := ∑ i, π i * g i
  let term (i : Fin m) := π i * (g i - c) ^ 2
  have ht (i : Fin m) : 0 ≤ term i := mul_nonneg (hπ i).le (sq_nonneg _)
  have hsum : term y + term v ≤ variance π g := by
    have hsub : ({y,v} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := term) hsub (fun i _ _ => ht i)
    simpa [hy, variance, term, c] using hs
  have htwo :
      (π y + π v) * (term y + term v) - π v * (π y * (g y * g y)) =
        (π y * (g y - c) - π v * c) ^ 2 := by
    simp only [term, hv, zero_sub]
    ring
  have hh := mul_le_mul_of_nonneg_left hsum (add_nonneg (hπ y).le (hπ v).le)
  have h' : π v * (π y * (g y * g y)) ≤ (π y + π v) * variance π g := by
    linarith [sq_nonneg (π y * (g y - c) - π v * c)]
  apply le_of_mul_le_mul_left _ (hπ v)
  calc
    _ ≤ (π y + π v) * variance π g := h'
    _ = _ := by field_simp [ne_of_gt (hπ v)]; ring

-- Truncated Green columns for the chain killed on its first visit to v.
-- The diagonal bound follows the Green-kernel argument of Xiang and Zhang, Lemma 3.3.
private noncomputable def visits {m : ℕ} (P : StateKernel m) (v y : Fin m) :
    ℕ → Fin m → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun x => if x = v then 0 else
      (if x = y then 1 else 0) + ∑ z, P x z * visits P v y k z

private lemma visits_anchor {m : ℕ} (P : StateKernel m) (v y : Fin m) (k : ℕ) :
    visits P v y k v = 0 := by
  cases k <;> simp [visits]

private lemma visits_succ {m : ℕ} (P : StateKernel m) (v y : Fin m) (k : ℕ) (x : Fin m) :
    visits P v y (k + 1) x = if x = v then 0 else
      (if x = y then 1 else 0) + ∑ z, P x z * visits P v y k z := rfl

private lemma visits_nonneg {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (k : ℕ) (x : Fin m) :
    0 ≤ visits P v y k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [visits_succ]
    split_ifs
    · rfl
    all_goals
      exact add_nonneg (by norm_num) (Finset.sum_nonneg fun z _ =>
        mul_nonneg (hP.2.2.1 x z) (ih z))

private lemma visits_mono {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (x : Fin m) :
    Monotone fun k => visits P v y k x := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing x with
  | zero => exact visits_nonneg hP v y 1 x
  | succ k ih =>
    change visits P v y (k + 1) x ≤ visits P v y (k + 1 + 1) x
    rw [visits_succ P v y (k + 1) x, visits_succ P v y k x]
    split_ifs
    · rfl
    all_goals
      exact add_le_add_right (Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (ih z) (hP.2.2.1 x z)) _

private lemma visits_le_diag {m : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v y : Fin m) (k : ℕ) (x : Fin m) :
    visits P v y k x ≤ visits P v y k y := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    by_cases hxy : x = y
    · subst x
      rfl
    by_cases hxv : x = v
    · subst x
      rw [visits_anchor]
      exact visits_nonneg hP v y _ _
    rw [visits_succ P v y k x, if_neg hxv, if_neg hxy, zero_add]
    calc
      _ ≤ ∑ z, P x z * visits P v y k y := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (ih z) (hP.2.2.1 x z)
      _ = visits P v y k y := by rw [← Finset.sum_mul, hP.2.2.2.1, one_mul]
      _ ≤ _ := visits_mono hP v y y (Nat.le_succ k)

private lemma visits_diag_bound {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v y : Fin m) (k : ℕ) :
    visits P v y k y ≤ (1 + π y / π v) / baseGap P π := by
  have hγ := baseGap_pos hm hP
  have hπ := hP.1
  by_cases hy : y = v
  · subst y
    rw [visits_anchor]
    exact div_nonneg (add_nonneg zero_le_one (div_nonneg (hπ v).le (hπ v).le)) hγ.le
  let g := visits P v y k
  have hg (x : Fin m) : 0 ≤ g x := visits_nonneg hP v y k x
  have hv : g v = 0 := visits_anchor P v y k
  have hstep (x : Fin m) (hx : x ≠ v) :
      g x - (P *ᵥ g) x ≤ if x = y then 1 else 0 := by
    have h := visits_mono hP v y x (Nat.le_succ k)
    change visits P v y k x ≤ visits P v y (k + 1) x at h
    rw [visits_succ, if_neg hx] at h
    exact sub_le_iff_le_add.mpr (by simpa [g, Matrix.mulVec, dotProduct] using h)
  have henergy : pair π g g - pair π g (P *ᵥ g) ≤ π y * g y := by
    unfold pair
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ x, if x = y then π y * g y else 0 := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : x = v
        · subst x
          simp [hv, Ne.symm hy]
        have h := mul_le_mul_of_nonneg_left (hstep x hx) (mul_nonneg (hπ x).le (hg x))
        rw [mul_sub] at h
        split_ifs with he
        · subst x
          simpa using h
        · simpa [he] using h
      _ = _ := by simp
  change g y ≤ _
  have hA : 0 ≤ 1 + π y / π v :=
    add_nonneg zero_le_one (div_nonneg (hπ y).le (hπ v).le)
  by_cases hzero : g y = 0
  · rw [hzero]
    exact div_nonneg hA hγ.le
  have hgy := lt_of_le_of_ne (hg y) (Ne.symm hzero)
  have h₁ := mul_le_mul_of_nonneg_left (variance_eval hπ hv hy) hγ.le
  have h₂ := mul_le_mul_of_nonneg_left ((base_poincare hP g).trans henergy) hA
  apply (le_div_iff₀ hγ).mpr
  apply le_of_mul_le_mul_left _ (mul_pos (hπ y) hgy)
  calc
    (π y * g y) * (g y * baseGap P π) = baseGap P π * (π y * (g y * g y)) := by ring
    _ ≤ baseGap P π * ((1 + π y / π v) * variance π g) := h₁
    _ = (1 + π y / π v) * (baseGap P π * variance π g) := by ring
    _ ≤ (1 + π y / π v) * (π y * g y) := h₂
    _ = _ := mul_comm _ _

private lemma hitting_function {m : ℕ} (hm : 2 ≤ m)
    {P : StateKernel m} {π : Fin m → ℝ} (hP : ReversibleKernel P π)
    (v : Fin m) (hheavy : 1 ≤ 2 * (m : ℝ) * π v) :
    ∃ h : Fin m → ℝ, h v = 0 ∧ (∀ x, 0 ≤ h x) ∧
      (∀ x, h x ≤ 3 * (m : ℝ) / baseGap P π) ∧
      ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y := by
  let H (k : ℕ) (x : Fin m) := ∑ y, visits P v y k x
  let B := 3 * (m : ℝ) / baseGap P π
  have hγ := baseGap_pos hm hP
  have hmono (x : Fin m) : Monotone fun k => H k x := fun _ _ hab =>
    Finset.sum_le_sum fun y _ => visits_mono hP v y x hab
  have hbound (k : ℕ) (x : Fin m) : H k x ≤ B := by
    have hp : 1 / π v ≤ 2 * (m : ℝ) := (div_le_iff₀ (hP.1 v)).mpr hheavy
    calc
      _ ≤ ∑ y, (1 + π y / π v) / baseGap P π := Finset.sum_le_sum fun y _ =>
        (visits_le_diag hP v y k x).trans (visits_diag_bound hm hP v y k)
      _ = ((m : ℝ) + 1 / π v) / baseGap P π := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, hP.2.1]
        simp
      _ ≤ B := div_le_div_of_nonneg_right (by linarith) hγ.le
  let h (x : Fin m) := ⨆ k, H k x
  have ht (x : Fin m) : Filter.Tendsto (fun k => H k x) Filter.atTop (𝓝 (h x)) :=
    tendsto_atTop_ciSup (hmono x) ⟨B, by rintro _ ⟨k, rfl⟩; exact hbound k x⟩
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · apply tendsto_nhds_unique (ht v)
    have hv (k : ℕ) : H k v = 0 := by simp [H, visits_anchor]
    have hlim : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 0) := tendsto_const_nhds
    simpa only [hv] using hlim
  · intro x
    exact ge_of_tendsto' (ht x) fun k =>
      Finset.sum_nonneg fun y _ => visits_nonneg hP v y k x
  · exact fun x => le_of_tendsto' (ht x) fun k => hbound k x
  · intro x hx
    have hrec (k : ℕ) : H (k + 1) x = 1 + ∑ z, P x z * H k z := by
      simp only [H, visits_succ, hx, if_false, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    have hlim : Filter.Tendsto (fun k => 1 + ∑ z, P x z * H k z) Filter.atTop
        (𝓝 (1 + ∑ z, P x z * h z)) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun z _ =>
        tendsto_const_nhds.mul (ht z))
    have hshift := (ht x).comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hshift (by simpa only [Function.comp_def, hrec] using hlim)

private lemma pathWeight_nonneg {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (w : OMA.S_arxiv_2609_27836.Path m n) : 0 ≤ pathWeight P π w :=
  mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)

private def pathExpect {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) : ℝ :=
  ∑ w, pathWeight P π w * F w

-- Adapted to all finite state spaces from the path-extension identities in
-- proofs/arxiv-2609.27836.R1.H2.lean, credited there to claudevsmith-coder.
private lemma pathWeight_snoc {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m n) (a : Fin m) :
    pathWeight P π (Fin.snoc w a) = pathWeight P π w * P (w (Fin.last n)) a := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  have hzero : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [hzero, hlast]
  simp_rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma pathWeight_cons {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (a : Fin m) (w : OMA.S_arxiv_2609_27836.Path m n) :
    pathWeight P π (Fin.cons a w) =
      π a * P a (w 0) * ∏ i : Fin n, P (w i.castSucc) (w i.succ) := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

private lemma pathExpect_init {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hrow : ∀ i, ∑ j, P i j = 1) (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (n + 1) => F (Fin.init w)) = pathExpect P π F := by
  unfold pathExpect
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × OMA.S_arxiv_2609_27836.Path m n,
    pathWeight P π (Fin.snoc p.2 p.1) *
      F (Fin.init (Fin.snoc (α := fun _ : Fin (n + 2) => Fin m) p.2 p.1))) = _
  simp only [pathWeight_snoc, Fin.init_snoc]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = ∑ a : Fin m, (pathWeight P π w * F w) * P (w (Fin.last n)) a :=
      Finset.sum_congr rfl fun a _ => mul_right_comm _ _ _
    _ = _ := by rw [← Finset.mul_sum, hrow, mul_one]

private lemma pathExpect_tail {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (F : OMA.S_arxiv_2609_27836.Path m n → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (n + 1) => F (Fin.tail w)) = pathExpect P π F := by
  unfold pathExpect
  rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => Fin m)).sum_comp]
  change (∑ p : Fin m × OMA.S_arxiv_2609_27836.Path m n,
    pathWeight P π (Fin.cons p.1 p.2) *
      F (Fin.tail (Fin.cons (α := fun _ : Fin (n + 2) => Fin m) p.1 p.2))) = _
  simp only [pathWeight_cons, Fin.tail_cons]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = (∑ a : Fin m, π a * P a (w 0)) * ((∏ i : Fin n, P (w i.castSucc) (w i.succ)) * F w) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
    _ = _ := by rw [stationary hP]; simp only [pathWeight, mul_assoc]

private def segment {m L k : ℕ} (w : OMA.S_arxiv_2609_27836.Path m L) (t : ℕ) (h : t + k ≤ L) : OMA.S_arxiv_2609_27836.Path m k :=
  fun i => w ⟨t + i.val, by omega⟩

private lemma segment_zero {m L : ℕ} (w : OMA.S_arxiv_2609_27836.Path m L) (h : 0 + L ≤ L) :
    segment w 0 h = w := by
  funext i
  apply congrArg w
  apply Fin.ext
  exact Nat.zero_add _

private lemma pathExpect_segment {m L k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (t : ℕ) (h : t + k ≤ L) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m L => F (segment w t h)) = pathExpect P π F := by
  induction L generalizing k t with
  | zero =>
    obtain rfl : k = 0 := by omega
    obtain rfl : t = 0 := by omega
    simp only [segment_zero]
  | succ L ih =>
    cases t with
    | zero =>
      by_cases hk : k = L + 1
      · subst k
        simp only [segment_zero]
      · let h' : 0 + k ≤ L := by omega
        calc
          _ = pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (L + 1) =>
              F (segment (Fin.init w) 0 h')) := rfl
          _ = _ := (pathExpect_init hP.2.2.2.1 _).trans (ih 0 h' F)
    | succ t =>
      let h' : t + k ≤ L := by omega
      calc
        _ = pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (L + 1) =>
            F (segment (Fin.tail w) t h')) := by
          congr 1
          funext w
          congr 1
          funext i
          apply congrArg w
          apply Fin.ext
          dsimp [segment, Fin.tail]
          omega
        _ = _ := (pathExpect_tail hP _).trans (ih t h' F)


-- The following factorization follows the sibling H1 proof by @sashaMSU.
private def factors {m k : ℕ} (P : StateKernel m) (w : OMA.S_arxiv_2609_27836.Path m k) : ℝ :=
  ∏ i : Fin k, P (w i.castSucc) (w i.succ)

private lemma weight_append {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (u v : OMA.S_arxiv_2609_27836.Path m k) :
    pathWeight (n := (k + 1) + k) P π (Fin.append (m := k + 1) (n := k + 1) u v) =
      pathWeight P π u * P (u (Fin.last k)) (v 0) * factors P v := by
  unfold pathWeight factors
  rw [Fin.prod_univ_add, Fin.prod_univ_castSucc]
  have hu₀ : Fin.append (m := k + 1) (n := k + 1) u v 0 = u 0 :=
    Fin.append_left u v 0
  have hu (i : Fin k) :
      P (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k i.castSucc).castSucc)
        (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k i.castSucc).succ) = P (u i.castSucc) (u i.succ) := by
    rw [Fin.castSucc_castAdd, Fin.append_left]
    rw [show (Fin.castAdd k i.castSucc).succ = Fin.castAdd (k + 1) i.succ by ext; rfl,
      Fin.append_left]
  have hb :
      P (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k (Fin.last k)).castSucc)
        (Fin.append (m := k + 1) (n := k + 1) u v (Fin.castAdd k (Fin.last k)).succ) = P (u (Fin.last k)) (v 0) := by
    rw [Fin.castSucc_castAdd, Fin.append_left]
    rw [show (Fin.castAdd k (Fin.last k)).succ = Fin.natAdd (k + 1) (0 : Fin (k + 1))
      by ext; simp [Fin.val_last], Fin.append_right]
  have hv (i : Fin k) :
      P (Fin.append (m := k + 1) (n := k + 1) u v (Fin.natAdd (k + 1) i).castSucc)
        (Fin.append (m := k + 1) (n := k + 1) u v (Fin.natAdd (k + 1) i).succ) = P (v i.castSucc) (v i.succ) := by
    rw [Fin.castSucc_natAdd, Fin.succ_natAdd, Fin.append_right, Fin.append_right]
  simp_rw [hu₀, hu, hb, hv]
  ring


-- The expectation algebra follows the sibling H1 proof by @sashaMSU.
private lemma expect_mono {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {F G : OMA.S_arxiv_2609_27836.Path m k → ℝ}
    (h : ∀ w, F w ≤ G w) : pathExpect P π F ≤ pathExpect P π G :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (pathWeight_nonneg hP w)

private lemma expect_sub {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F G : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => F w - G w) = pathExpect P π F - pathExpect P π G := by
  simp only [pathExpect, mul_sub, Finset.sum_sub_distrib]

private lemma expect_add {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (F G : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => F w + G w) = pathExpect P π F + pathExpect P π G := by
  simp only [pathExpect, mul_add, Finset.sum_add_distrib]

private lemma expect_scale {m k : ℕ} (P : StateKernel m) (π : Fin m → ℝ)
    (c : ℝ) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => c * F w) = c * pathExpect P π F := by
  simp only [pathExpect, mul_left_comm _ c, ← Finset.mul_sum]

private def avoids {m k : ℕ} (v : Fin m) (w : OMA.S_arxiv_2609_27836.Path m k) : Prop :=
  ∀ i, w i ≠ v

private lemma avoids_tail {m k : ℕ} (v : Fin m) (w : OMA.S_arxiv_2609_27836.Path m (k + 1))
    (hw : avoids v (Fin.init w)) : avoids v (Fin.tail w) ↔ w (Fin.last (k + 1)) ≠ v := by
  constructor
  · intro ht
    exact ht (Fin.last k)
  · intro h i
    refine Fin.lastCases h (fun j => ?_) i
    exact hw j.succ

private def exits {m k : ℕ} (v : Fin m) (w : OMA.S_arxiv_2609_27836.Path m (k + 1)) : Prop :=
  avoids v (Fin.init w) ∧ w (Fin.last (k + 1)) = v

private lemma init_cons_avoids {m k : ℕ} {v a : Fin m} {z : OMA.S_arxiv_2609_27836.Path m k}
    (ha : a ≠ v) (hz : avoids v z) :
    avoids v (Fin.init (Fin.cons (α := fun _ => Fin m) a z)) := by
  intro i
  refine Fin.cases ha (fun j => ?_) i
  exact hz j.castSucc

private noncomputable def backWeight {m k : ℕ} (v : Fin m) (h : Fin m → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m (k + 1)) : ℝ :=
  if avoids v (Fin.init w) then h (w 0) else 0

private lemma backward_marginal {m k : ℕ} {P : StateKernel m} {π h : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (hv : h v = 0)
    (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => backWeight v h w *
      (if avoids v (Fin.tail w) then F (Fin.tail w) else 0)) =
    pathExpect P π (fun z => if avoids v z then (∑ a, P (z 0) a * h a) * F z else 0) := by
  unfold pathExpect
  rw [← (Fin.consEquiv (fun _ : Fin (k + 2) => Fin m)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  change (∑ a : Fin m, pathWeight P π (Fin.cons a z) * (backWeight v h (Fin.cons a z) *
    (if avoids v z then F z else 0))) =
      pathWeight P π z * (if avoids v z then (∑ a, P (z 0) a * h a) * F z else 0)
  by_cases hz : avoids v z
  · simp only [if_pos hz, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hb : backWeight v h (Fin.cons a z) = h a := by
      by_cases ha : a = v
      · subst a
        simp [backWeight, hv]
      · simp [backWeight, init_cons_avoids ha hz]
    rw [hb, pathWeight_cons, hP.2.2.2.2.1 a (z 0)]
    unfold pathWeight
    ring
  · simp [hz]

private lemma killed_balance {m k : ℕ} {P : StateKernel m} {π h : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (hv : h v = 0)
    (hrec : ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y)
    (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun z => if avoids v z then F z else 0) =
    pathExpect P π (fun w => backWeight v h w *
      (F (Fin.init w) - (if avoids v (Fin.tail w) then F (Fin.tail w) else 0))) := by
  have hinit : pathExpect P π (fun w : OMA.S_arxiv_2609_27836.Path m (k + 1) =>
      backWeight v h w * F (Fin.init w)) =
      pathExpect P π (fun z => if avoids v z then h (z 0) * F z else 0) := by
    rw [← pathExpect_init hP.2.2.2.1 (fun z => if avoids v z then h (z 0) * F z else 0)]
    apply congrArg (pathExpect P π)
    funext w
    simp only [backWeight, ite_mul, zero_mul]
    rfl
  simp_rw [mul_sub]
  rw [expect_sub, hinit, backward_marginal hP v hv, ← expect_sub]
  congr 1
  funext z
  by_cases hz : avoids v z
  · simp only [if_pos hz, hrec (z 0) (hz 0)]
    ring
  · simp [hz]

private lemma weighted_diff {B h x y : ℝ} (hh : 0 ≤ h) (hle : h ≤ B) :
    h * (x ^ 2 - y ^ 2) ≤ (1 / 2) * x ^ 2 + 2 * B ^ 2 * (x - y) ^ 2 := by
  have hsq := mul_le_mul hle hle hh (hh.trans hle)
  have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (x - y))
  have h₁ := mul_nonneg hh (sq_nonneg (x - y))
  have h₂ := sq_nonneg (x - 2 * (h * (x - y)))
  nlinarith only [hm, h₁, h₂]

-- A backward entrance-time weight gives a one-sided killed-window inequality.
private lemma killed_window {m k : ℕ} {P : StateKernel m} {π h : Fin m → ℝ} {B : ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (hv : h v = 0) (h₀ : ∀ x, 0 ≤ h x)
    (hB : ∀ x, h x ≤ B) (hrec : ∀ x, x ≠ v → h x = 1 + ∑ y, P x y * h y)
    (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun z => if avoids v z then F z ^ 2 else 0) ≤
      4 * B ^ 2 * pathExpect P π (fun w => (F (Fin.init w) - F (Fin.tail w)) ^ 2) +
      2 * B * pathExpect P π (fun w => if exits v w then F (Fin.tail w) ^ 2 else 0) := by
  have hpoint (w : OMA.S_arxiv_2609_27836.Path m (k + 1)) :
      backWeight v h w * (F (Fin.init w) ^ 2 -
        (if avoids v (Fin.tail w) then F (Fin.tail w) ^ 2 else 0)) ≤
      (1 / 2) * (if avoids v (Fin.init w) then F (Fin.init w) ^ 2 else 0) +
        2 * B ^ 2 * (F (Fin.init w) - F (Fin.tail w)) ^ 2 +
        B * (if exits v w then F (Fin.tail w) ^ 2 else 0) := by
    by_cases hw : avoids v (Fin.init w)
    · have hdiff := weighted_diff (x := F (Fin.init w)) (y := F (Fin.tail w))
        (h₀ (w 0)) (hB (w 0))
      by_cases hl : w (Fin.last (k + 1)) = v
      · have ht : ¬ avoids v (Fin.tail w) := fun ht => (avoids_tail v w hw).mp ht hl
        simp only [backWeight, exits, hw, hl, ht, if_true, if_false, and_self, sub_zero]
        have he := mul_le_mul_of_nonneg_right (hB (w 0)) (sq_nonneg (F (Fin.tail w)))
        linarith
      · have ht := (avoids_tail v w hw).mpr hl
        simpa [backWeight, exits, hw, ht, hl] using hdiff
    · simp [backWeight, exits, hw]
      positivity
  have he := expect_mono hP hpoint
  rw [← killed_balance hP v hv hrec (fun z => F z ^ 2)] at he
  simp only [expect_add, expect_scale] at he
  rw [pathExpect_init hP.2.2.2.1 (fun z => if avoids v z then F z ^ 2 else 0)] at he
  linarith

private noncomputable def root {m : ℕ} (v : Fin m) (x : Fin m) : ℝ :=
  if x = v then 1 else 0

-- Adapted from the path mass identity in the reduction by @zepedroc.
private lemma root_mass {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) :
    pathExpect (n := k) P (root v) (fun _ => 1) = 1 := by
  induction k with
  | zero =>
    simp only [pathExpect, pathWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact ((Equiv.funUnique (Fin 1) (Fin m)).sum_comp (root v)).trans (by simp [root])
  | succ k ih => exact (pathExpect_init hP.2.2.2.1 (fun _ => 1)).trans ih

private lemma root_jensen {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) (a : ℝ) :
    (a - pathExpect P (root v) F) ^ 2 ≤ pathExpect P (root v) (fun z => (a - F z) ^ 2) := by
  let c := pathExpect P (root v) F
  have hnon (z : OMA.S_arxiv_2609_27836.Path m k) : 0 ≤ pathWeight P (root v) z :=
    mul_nonneg (by simp [root]; split_ifs <;> norm_num)
      (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)
  have hs : 0 ≤ pathExpect P (root v) (fun z => ((a - F z) - (a - c)) ^ 2) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hnon z) (sq_nonneg _)
  have hid (z : OMA.S_arxiv_2609_27836.Path m k) :
      ((a - F z) - (a - c)) ^ 2 = (a - F z) ^ 2 -
        (2 * (a - c) * (a - F z) - (a - c) ^ 2 * 1) := by ring
  simp_rw [hid, expect_sub, expect_scale, root_mass hP v] at hs
  have ha : pathExpect (n := k) P (root v) (fun _ => a) = a := by
    rw [show (fun _ : OMA.S_arxiv_2609_27836.Path m k => a) = fun _ => a * 1 by
      funext; ring, expect_scale, root_mass hP v, mul_one]
  rw [expect_sub, ha] at hs
  change (a - c) ^ 2 ≤ _
  change 0 ≤ _ - (2 * (a - c) * (a - c) - (a - c) ^ 2 * 1) at hs
  nlinarith only [hs]

-- The append reindexing follows KLowH1Proof.lean by @zepedroc.
private def joinEquiv {m k : ℕ} :
    OMA.S_arxiv_2609_27836.Path m k × OMA.S_arxiv_2609_27836.Path m k ≃
      OMA.S_arxiv_2609_27836.Path m (k + 1 + k) :=
  (Equiv.sumArrowEquivProdArrow (Fin (k + 1)) (Fin (k + 1)) (Fin m)).symm.trans
    (finSumFinEquiv.arrowCongr (Equiv.refl _))

private lemma joinEquiv_apply {m k : ℕ} (u z : OMA.S_arxiv_2609_27836.Path m k) :
    joinEquiv (u, z) = Fin.append u z := by
  funext i
  refine Fin.addCases (m := k+1) (n := k+1) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, ← finSumFinEquiv_apply_left]
    show (Equiv.sumArrowEquivProdArrow _ _ _).symm (u, z)
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = u j
    rw [Equiv.symm_apply_apply]
    rfl
  · rw [Fin.append_right, ← finSumFinEquiv_apply_right]
    show (Equiv.sumArrowEquivProdArrow _ _ _).symm (u, z)
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = z j
    rw [Equiv.symm_apply_apply]
    rfl

private def longExit {m k : ℕ} (v : Fin m)
    (w : OMA.S_arxiv_2609_27836.Path m (k + 1 + k)) : Prop :=
  avoids v (segment (k := k) w 0 (by omega)) ∧ w ⟨k + 1, by omega⟩ = v

private def suffixValue {m k : ℕ} (F : OMA.S_arxiv_2609_27836.Path m k → ℝ)
    (w : OMA.S_arxiv_2609_27836.Path m (k + 1 + k)) (j : ℕ) : ℝ :=
  if h : j + 1 + k ≤ k + 1 + k then F (segment w (j + 1) h) else 0

private lemma append_exit {m k : ℕ} (v : Fin m) (u z : OMA.S_arxiv_2609_27836.Path m k) :
    longExit (k := k) v (Fin.append (m := k+1) (n := k+1) u z) ↔ avoids v u ∧ z 0 = v := by
  have hpre : segment (k := k)
      (Fin.append (m := k+1) (n := k+1) u z : OMA.S_arxiv_2609_27836.Path m (k+1+k))
      0 (by change 0 + k ≤ k + 1 + k; omega) = u := by
    funext i
    calc
      _ = Fin.append u z (i.castAdd (k + 1)) := by
        apply congrArg (Fin.append (m := k+1) (n := k+1) u z)
        exact Fin.ext (Nat.zero_add _)
      _ = u i := Fin.append_left u z i
  have ha : Fin.append (m := k+1) (n := k+1) u z ⟨k+1, by omega⟩ =
    z 0 := Fin.append_right u z 0
  unfold longExit
  rw [hpre, ha]

private def nextWindow {m k : ℕ} (u : OMA.S_arxiv_2609_27836.Path m k) (a : Fin m) :
    OMA.S_arxiv_2609_27836.Path m k :=
  Fin.tail (Fin.snoc (α := fun _ : Fin (k + 2) => Fin m) u a)

private lemma append_values {m k : ℕ} (F : OMA.S_arxiv_2609_27836.Path m k → ℝ)
    (u z : OMA.S_arxiv_2609_27836.Path m k) :
    suffixValue F (Fin.append (m := k+1) (n := k+1) u z) 0 = F (nextWindow u (z 0)) ∧
      suffixValue F (Fin.append (m := k+1) (n := k+1) u z) k = F z := by
  constructor
  · simp only [suffixValue, dif_pos (show 0 + 1 + k ≤ k + 1 + k by omega)]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.append (m := k+1) (n := k+1) u z ⟨1 + k, by omega⟩ =
        Fin.snoc (α := fun _ : Fin (k+2) => Fin m) u (z 0) (Fin.last (k + 1))
      rw [Fin.snoc_last]
      convert Fin.append_right u z (0 : Fin (k+1)) using 2
      exact Fin.ext (by simp; omega)
    · change Fin.append (m := k+1) (n := k+1) u z ⟨1 + j.val, by omega⟩ =
        Fin.snoc (α := fun _ : Fin (k+2) => Fin m) u (z 0) j.castSucc.succ
      rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
      convert Fin.append_left u z j.succ using 2
      exact Fin.ext (by simp; omega)
  · simp only [suffixValue, dif_pos (le_refl _)]
    congr 1
    funext i
    exact Fin.append_right u z i

private lemma exit_boundary_jensen {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π
      (fun w => if exits v w then (F (Fin.tail w) - pathExpect P (root v) F) ^ 2 else 0) ≤
    pathExpect P π (fun w => if longExit v w then
      (suffixValue F w 0 - suffixValue F w k) ^ 2 else 0) := by
  let c := pathExpect P (root v) F
  let a (u : OMA.S_arxiv_2609_27836.Path m k) := F (nextWindow u v)
  have hleft : pathExpect P π (fun w => if exits v w then (F (Fin.tail w) - c) ^ 2 else 0) =
      ∑ u, if avoids v u then pathWeight P π u * P (u (Fin.last k)) v * (a u - c) ^ 2 else 0 := by
    unfold pathExpect
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 2) => Fin m)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    change (∑ x : Fin m, pathWeight (n := k+1) P π (Fin.snoc u x) *
      (if exits (k := k) v (Fin.snoc u x) then (F (nextWindow u x) - c) ^ 2 else 0)) = _
    by_cases hu : avoids v u
    · simp only [exits, Fin.snoc_last, Fin.init_snoc, hu, true_and, if_true,
        pathWeight_snoc, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, a, c]
    · simp [exits, hu]
  change _ ≤ _
  rw [hleft]
  unfold pathExpect
  rw [← (joinEquiv (m := m) (k := k)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro u _
  change _ ≤ ∑ z, pathWeight P π (joinEquiv (u, z)) *
    (if longExit v (joinEquiv (u, z)) then
      (suffixValue F (joinEquiv (u, z)) 0 - suffixValue F (joinEquiv (u, z)) k) ^ 2 else 0)
  simp only [joinEquiv_apply, append_exit, append_values]
  by_cases hu : avoids v u
  · simp only [hu, true_and, if_true]
    refine (mul_le_mul_of_nonneg_left (root_jensen hP v F (a u))
      (mul_nonneg (pathWeight_nonneg hP u) (hP.2.2.1 _ _))).trans_eq ?_
    unfold pathExpect
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [weight_append P π u z]
    by_cases hz : z 0 = v
    · simp only [hz, a, if_true, pathWeight, root, factors, mul_assoc,
        one_mul]
    · simp [hz, root, pathWeight]
  · simp [hu]

private def firstAnchorAt {m k : ℕ} (v : Fin m) (w : OMA.S_arxiv_2609_27836.Path m k)
    (q : ℕ) : Prop :=
  ∃ i : Fin (k + 1), i.val = q ∧ w i = v ∧ ∀ j : Fin (k + 1), j.val < q → w j ≠ v

private lemma firstAnchor_unique {m k q r : ℕ} {v : Fin m}
    {w : OMA.S_arxiv_2609_27836.Path m k}
    (hq : firstAnchorAt v w q) (hr : firstAnchorAt v w r) : q = r := by
  obtain ⟨i, hi, hvi, hqi⟩ := hq
  obtain ⟨j, hj, hvj, hrj⟩ := hr
  rcases lt_trichotomy q r with h | h | h
  · exact (hrj i (hi ▸ h) hvi).elim
  · exact h
  · exact (hqi j (hj ▸ h) hvj).elim

-- The exit edge is extended to the right as in Xiang and Zhang, Lemma 4.5.
-- For each translated edge the first anchor lies at a different index.
private lemma exit_boundary_energy {m k : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) (v : Fin m) (F : OMA.S_arxiv_2609_27836.Path m k → ℝ) :
    pathExpect P π (fun w => if longExit v w then
      (suffixValue F w 0 - suffixValue F w k) ^ 2 else 0) ≤
      (k : ℝ) * pathExpect P π (fun w => (F (Fin.init w) - F (Fin.tail w)) ^ 2) := by
  let d (w : OMA.S_arxiv_2609_27836.Path m (k + 1)) :=
    (F (Fin.init w) - F (Fin.tail w)) ^ 2
  let J (w : OMA.S_arxiv_2609_27836.Path m (k + 1 + k)) (j : ℕ) :=
    if longExit v w then (suffixValue F w (j + 1) - suffixValue F w j) ^ 2 else 0
  let G (j : ℕ) (s : OMA.S_arxiv_2609_27836.Path m (k + 1)) :=
    if firstAnchorAt v s (k - j) then d s else 0
  have hpoint (w : OMA.S_arxiv_2609_27836.Path m (k + 1 + k)) :
      (if longExit v w then (suffixValue F w 0 - suffixValue F w k) ^ 2 else 0) ≤
        (k : ℝ) * ∑ j ∈ Finset.range k, J w j := by
    by_cases hw : longExit v w
    · have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
        (fun j => suffixValue F w (j + 1) - suffixValue F w j) (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
      rw [Finset.sum_range_sub, mul_comm] at h
      simp only [hw, if_true, J]
      nlinarith only [h]
    · simp [hw, J]
  have htrace (j : ℕ) (hj : j < k) :
      pathExpect P π (fun w => J w j) ≤ pathExpect P π (G j) := by
    let b : j + 1 + (k + 1) ≤ k + 1 + k := by omega
    rw [← pathExpect_segment hP (j + 1) b (G j)]
    apply expect_mono hP
    intro w
    let s := segment w (j + 1) b
    have hs (hw : longExit v w) : firstAnchorAt v s (k - j) := by
      refine ⟨⟨k-j, by omega⟩, rfl, ?_, ?_⟩
      · change w ⟨j+1+(k-j), by omega⟩ = v
        convert hw.2 using 2
        exact Fin.ext (by dsimp; omega)
      · intro i hi
        have hpre := hw.1 ⟨j+1+i.val, by omega⟩
        simpa [s, segment] using hpre
    have hinit : segment (k := k) w (j + 1) (by omega) = Fin.init s := by
      funext i
      rfl
    have htail : segment (k := k) w (j + 1 + 1) (by omega) = Fin.tail s := by
      funext i
      apply congrArg w
      exact Fin.ext (by simp; omega)
    change J w j ≤ G j s
    by_cases hw : longExit v w
    · simp only [J, G, hw, hs hw, if_true, suffixValue,
        dif_pos (show j + 1 + k ≤ k + 1 + k by omega),
        dif_pos (show j + 1 + 1 + k ≤ k + 1 + k by omega), hinit, htail, d]
      nlinarith
    · simp only [J, G, if_neg hw]
      split_ifs <;> positivity
  have hdisjoint (s : OMA.S_arxiv_2609_27836.Path m (k + 1)) :
      (∑ j ∈ Finset.range k, G j s) ≤ d s := by
    by_cases hs : ∃ j ∈ Finset.range k, firstAnchorAt v s (k-j)
    · obtain ⟨j, hj, hja⟩ := hs
      rw [Finset.sum_eq_single j]
      · simp [G, hja]
      · intro l hl hlj
        have hn : ¬ firstAnchorAt v s (k-l) := by
          intro ha
          have he := firstAnchor_unique hja ha
          simp only [Finset.mem_range] at hj hl
          exact hlj (by omega)
        simp [G, hn]
      · exact fun hn => (hn hj).elim
    · have hz : (∑ j ∈ Finset.range k, G j s) = 0 := by
        exact Finset.sum_eq_zero fun j hj => if_neg (fun ha => hs ⟨j, hj, ha⟩)
      rw [hz]
      exact sq_nonneg _
  have hsum {l : ℕ} (g : ℕ → OMA.S_arxiv_2609_27836.Path m l → ℝ) :
      pathExpect P π (fun w => ∑ j ∈ Finset.range k, g j w) =
        ∑ j ∈ Finset.range k, pathExpect P π (g j) := by
    unfold pathExpect
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  calc
    _ ≤ pathExpect P π (fun w => (k : ℝ) * ∑ j ∈ Finset.range k, J w j) :=
      expect_mono hP hpoint
    _ = (k : ℝ) * ∑ j ∈ Finset.range k, pathExpect P π (fun w => J w j) := by
      rw [expect_scale, hsum]
    _ ≤ (k : ℝ) * ∑ j ∈ Finset.range k, pathExpect P π (G j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => htrace j (Finset.mem_range.mp hj))
        (Nat.cast_nonneg k)
    _ ≤ _ := by
      rw [← hsum]
      exact mul_le_mul_of_nonneg_left (expect_mono hP hdisjoint) (Nat.cast_nonneg k)

private lemma avoids_occupation {m k : ℕ} (v : Fin m) (w : OMA.S_arxiv_2609_27836.Path m k) :
    occupation w v = 0 ↔ avoids v w := by
  simp [occupation, avoids, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

end AnchorFreeProof

open AnchorFreeProof in
theorem OMA.solution : OMA.R_arxiv_2609_27836_R1_H1_R1_H1_R1.H2 := by
  intro m n P π hm hn hP f v hheavy
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  dsimp only
  let F (z : OMA.S_arxiv_2609_27836.Path m k) := f (occupation z)
  let c := pathExpect P (root v) F
  let B := 3 * (m : ℝ) / baseGap P π
  let E := windowEnergy (k + 1) P π f
  obtain ⟨h, hv, h₀, hB, hrec⟩ := hitting_function hm hP v hheavy
  have hc : (∑ w : OMA.S_arxiv_2609_27836.Path m (k + 1),
      pathWeight P (root v) w * f (occupation (Fin.init w))) = c :=
    pathExpect_init hP.2.2.2.1 F
  change (∑ w, if occupation (Fin.init w) v = 0 then pathWeight P π w *
      (F (Fin.init w) - ∑ z : OMA.S_arxiv_2609_27836.Path m (k + 1),
        pathWeight P (root v) z * f (occupation (Fin.init z))) ^ 2 else 0) ≤
      (60 * B ^ 2 + 4 * ((k + 1 : ℕ) : ℝ) * B) * E
  rw [hc]
  simp only [avoids_occupation]
  have hmain : (∑ w : OMA.S_arxiv_2609_27836.Path m (k + 1), if avoids v (Fin.init w) then
      pathWeight P π w * (F (Fin.init w) - c) ^ 2 else 0) =
      pathExpect P π (fun w => if avoids v (Fin.init w) then (F (Fin.init w) - c) ^ 2 else 0) := by
    unfold pathExpect
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : avoids v (Fin.init w) <;> simp [hw]
  rw [hmain, pathExpect_init hP.2.2.2.1 (fun z => if avoids v z then (F z - c) ^ 2 else 0)]
  have hkill := killed_window hP v hv h₀ hB hrec (fun w => F w - c)
  have hE : pathExpect P π (fun w => (F (Fin.init w) - F (Fin.tail w)) ^ 2) = 2 * E := by
    let D := pathExpect P π (fun w => (F (Fin.init w) - F (Fin.tail w)) ^ 2)
    change D = 2 * (D / 2)
    ring
  have hdiff (w : OMA.S_arxiv_2609_27836.Path m (k + 1)) :
      ((F (Fin.init w) - c) - (F (Fin.tail w) - c)) ^ 2 =
        (F (Fin.init w) - F (Fin.tail w)) ^ 2 := by ring
  simp only [hdiff, hE] at hkill
  have hex := (exit_boundary_jensen hP v F).trans (exit_boundary_energy hP v F)
  rw [hE] at hex
  have hB₀ : 0 ≤ B := div_nonneg (by positivity) (baseGap_pos hm hP).le
  have hE₀ : 0 ≤ E := by
    unfold E windowEnergy
    exact div_nonneg (Finset.sum_nonneg fun w _ =>
      mul_nonneg (pathWeight_nonneg hP w) (sq_nonneg _)) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hex (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB₀)
  have hslack := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 52) (sq_nonneg B)) hE₀
  have hslack' := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hB₀) hE₀
  push_cast
  linarith only [hkill, hmul, hslack, hslack']
