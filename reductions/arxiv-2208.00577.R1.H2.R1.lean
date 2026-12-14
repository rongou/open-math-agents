import OMAReductions.R_arxiv_2208_00577_R1

/-!
# Reduction of `arxiv-2208.00577.R1.H2` by proving the three-row case `s = 3`

We prove the signed symmetric-string identity for the rational `q, t`-Catalan polynomial in the
full three-row regime `s = 3` (for every `r ≥ 1` coprime to `3`), and split the remaining signed
regime `s ≥ 4` into `H1` (`s = 4`, the first row count with negative-sign cancellations) and
`H2` (`5 ≤ s`).

For `s = 3` and `r = 3m + 1` or `r = 3m + 2`, the `m + 1` maximal Dyck paths are indexed by
`d ∈ {0, ..., m}` with `area = d`, `degree = d`, and `dinv = triangleCells r 3 - 2d ≥ d`.
Their symmetric strings are all positive and cover the sigma set
`{(d, k) : 0 ≤ d ≤ m, d ≤ k ≤ triangleCells r 3 - 2d}`.
The map `x ↦ (degree x, area x)` is an explicit bijection from `paths r 3` onto this sigma set:
writing `S = 2 x₀ + x₁ = triangleCells r 3 - area x`, the three regimes
- `S ≤ m + d` (`x₀ = d`, `x₁ = S - 2d`),
- `m + d < S` with `S - (m + d)` even (`x₀ = d + (S - m - d) / 2`, `x₁ = m - d`), and
- `m + d < S` with `S - (m + d)` odd (`x₀ = (S - m - d - 1) / 2`, `x₁ = m + 1 + d`)
partition `paths r 3` and invert `(degree, area)` directly.
-/

open scoped BigOperators

namespace OMA.R_arxiv_2208_00577_R1_H2_R1

open OMA.S_arxiv_2208_00577

/-- The four-row case `s = 4`, the smallest row count exhibiting negative-sign cancellations. -/
def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → Nat.Coprime r 4 →
    (∑ x ∈ paths r 4, qtMonomial (area x) (dinv x)) =
      ∑ x ∈ maximalPaths r 4, symString (area x) (dinv x)

/-- The general higher-row case `5 ≤ s`. -/
def H2 : Prop :=
  ∀ r s : ℕ, 1 ≤ r → 5 ≤ s → Nat.Coprime r s →
    (∑ x ∈ paths r s, qtMonomial (area x) (dinv x)) =
      ∑ x ∈ maximalPaths r s, symString (area x) (dinv x)

section ThreeRow

private def mkStep3 {r : ℕ} (a b : ℕ) (hab : a + b ≤ r) : Steps r 3 :=
  ![⟨a, by omega⟩, ⟨b, by omega⟩, ⟨r - a - b, by omega⟩]

private lemma mkStep3_0 {r a b : ℕ} (hab : a + b ≤ r) : (mkStep3 a b hab 0).val = a := rfl
private lemma mkStep3_1 {r a b : ℕ} (hab : a + b ≤ r) : (mkStep3 a b hab 1).val = b := rfl
private lemma mkStep3_2 {r a b : ℕ} (hab : a + b ≤ r) : (mkStep3 a b hab 2).val = r - a - b := rfl

private lemma step3_ext {r : ℕ} {x y : Steps r 3}
    (h0 : (x 0).val = (y 0).val) (h1 : (x 1).val = (y 1).val) (h2 : (x 2).val = (y 2).val) :
    x = y := by
  funext i
  fin_cases i
  · exact Fin.ext h0
  · exact Fin.ext h1
  · exact Fin.ext h2

private lemma heightThrough_three_0 {r : ℕ} (x : Steps r 3) :
    heightThrough x 0 = (x 0).val := by
  simp [heightThrough]

private lemma heightThrough_three_1 {r : ℕ} (x : Steps r 3) :
    heightThrough x 1 = (x 0).val + (x 1).val := by
  simp [heightThrough, Fin.sum_univ_three]

private lemma triangleCells_three (r : ℕ) :
    triangleCells r 3 = r / 3 + (2 * r) / 3 := by
  simp [triangleCells, Fin.sum_univ_three, Nat.mul_comm]

private lemma triangleCells_three_mod (r : ℕ) (hcop : Nat.Coprime r 3) :
    (r % 3 = 1 ∧ triangleCells r 3 = 3 * (r / 3)) ∨
    (r % 3 = 2 ∧ triangleCells r 3 = 3 * (r / 3) + 1) := by
  have hmod : r % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
    have h1 : 3 ∣ Nat.gcd r 3 := Nat.dvd_gcd hdvd (dvd_refl 3)
    rw [hcop.gcd_eq_one] at h1
    omega
  rw [triangleCells_three]
  omega

private lemma isDyck_three {r : ℕ} (x : Steps r 3) :
    IsDyck x ↔
      (x 0).val + (x 1).val + (x 2).val = r ∧
      3 * (x 0).val < r ∧
      3 * ((x 0).val + (x 1).val) < 2 * r := by
  unfold IsDyck
  rw [Fin.sum_univ_three]
  constructor
  · rintro ⟨hsum, hlt⟩
    refine ⟨hsum, ?_, ?_⟩
    · have h0 := hlt 0 (by decide)
      rw [heightThrough_three_0] at h0
      simpa using h0
    · have h1 := hlt 1 (by decide)
      rw [heightThrough_three_1] at h1
      simp only [Fin.val_one] at h1
      omega
  · rintro ⟨hsum, h0, h1⟩
    refine ⟨hsum, ?_⟩
    intro i hi
    fin_cases i
    · change 3 * heightThrough x 0 < r * (0 + 1)
      rw [heightThrough_three_0]; omega
    · change 3 * heightThrough x 1 < r * (1 + 1)
      rw [heightThrough_three_1]; omega
    · exfalso; simp at hi

private lemma isMaximal_three {r : ℕ} (x : Steps r 3) :
    IsMaximal x ↔
      3 * (x 0).val + 1 = r ∨ 3 * ((x 0).val + (x 1).val) + 1 = 2 * r := by
  unfold IsMaximal
  constructor
  · rintro ⟨i, hi, heq⟩
    fin_cases i
    · left
      change 3 * heightThrough x 0 + 1 = r * (0 + 1) at heq
      rw [heightThrough_three_0] at heq; omega
    · right
      change 3 * heightThrough x 1 + 1 = r * (1 + 1) at heq
      rw [heightThrough_three_1] at heq; omega
    · exfalso; simp at hi
  · rintro (h0 | h1)
    · refine ⟨0, by decide, ?_⟩
      rw [heightThrough_three_0]; simp only [Fin.val_zero]; omega
    · refine ⟨1, by decide, ?_⟩
      rw [heightThrough_three_1]; simp only [Fin.val_one]; omega

private lemma area_three {r : ℕ} (x : Steps r 3) :
    area x = triangleCells r 3 - (2 * (x 0).val + (x 1).val) := by
  unfold area
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  congr 1
  omega

private lemma scaledExcess_three_11 {r : ℕ} (x : Steps r 3) :
    scaledExcess x 1 1 = 3 * ((x 1).val : ℤ) - (r : ℤ) := by
  unfold scaledExcess
  simp [Fin.sum_univ_three]

private lemma degree_three_raw {r : ℕ} (x : Steps r 3) :
    degree x =
      min (if 3 * ((x 1).val : ℤ) - (r : ℤ) < 0 then (x 0).val else (x 1).val)
        ((3 * ((x 1).val : ℤ) - (r : ℤ)).natAbs / 3) := by
  unfold degree
  simp [Fin.sum_univ_three, scaledExcess_three_11]

private lemma degree_three_closed {r : ℕ} (hcop : Nat.Coprime r 3) (x : Steps r 3) :
    degree x =
      if (x 1).val ≤ r / 3 then min (x 0).val (r / 3 - (x 1).val)
      else (x 1).val - (r / 3 + 1) := by
  rcases triangleCells_three_mod r hcop with ⟨hmod, _⟩ | ⟨hmod, _⟩ <;>
  · rw [degree_three_raw]
    by_cases hle : (x 1).val ≤ r / 3
    · rw [if_pos hle]
      have hneg : 3 * ((x 1).val : ℤ) - (r : ℤ) < 0 := by omega
      rw [if_pos hneg]
      have habs : (3 * ((x 1).val : ℤ) - (r : ℤ)).natAbs = r - 3 * (x 1).val := by omega
      rw [habs]
      have hdiv : (r - 3 * (x 1).val) / 3 = r / 3 - (x 1).val := by omega
      rw [hdiv]
    · rw [if_neg hle]
      have hnn : ¬ (3 * ((x 1).val : ℤ) - (r : ℤ) < 0) := by omega
      rw [if_neg hnn]
      have habs : (3 * ((x 1).val : ℤ) - (r : ℤ)).natAbs = 3 * (x 1).val - r := by omega
      rw [habs]
      have hdiv : (3 * (x 1).val - r) / 3 = (x 1).val - (r / 3 + 1) := by omega
      rw [hdiv]
      omega

private def maxPath3 (r : ℕ) (hcop : Nat.Coprime r 3) (d : ℕ) (hd : d ≤ r / 3) : Steps r 3 :=
  if h1 : r % 3 = 1 then
    mkStep3 (r / 3) (r / 3 - d) (by omega)
  else
    mkStep3 (r / 3 - d) (r / 3 + 1 + d) (by
      rcases triangleCells_three_mod r hcop with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact (h1 hm).elim
      · omega)

private lemma maxPath3_mem {r : ℕ} (hcop : Nat.Coprime r 3) {d : ℕ} (hd : d ≤ r / 3) :
    maxPath3 r hcop d hd ∈ maximalPaths r 3 := by
  rcases triangleCells_three_mod r hcop with ⟨hm, _⟩ | ⟨hm, _⟩
  · simp only [maximalPaths, paths, Finset.mem_filter, Finset.mem_univ, true_and,
      isDyck_three, isMaximal_three, maxPath3, dif_pos hm, mkStep3_0, mkStep3_1, mkStep3_2]
    omega
  · have hne : r % 3 ≠ 1 := by omega
    simp only [maximalPaths, paths, Finset.mem_filter, Finset.mem_univ, true_and,
      isDyck_three, isMaximal_three, maxPath3, dif_neg hne, mkStep3_0, mkStep3_1, mkStep3_2]
    omega

private lemma maxPath3_stats {r : ℕ} (hcop : Nat.Coprime r 3) {d : ℕ} (hd : d ≤ r / 3) :
    area (maxPath3 r hcop d hd) = d ∧
    degree (maxPath3 r hcop d hd) = d ∧
    dinv (maxPath3 r hcop d hd) = triangleCells r 3 - 2 * d ∧
    area (maxPath3 r hcop d hd) ≤ dinv (maxPath3 r hcop d hd) := by
  rcases triangleCells_three_mod r hcop with ⟨hm, htri⟩ | ⟨hm, htri⟩
  · have ha : area (maxPath3 r hcop d hd) = d := by
      rw [area_three, maxPath3, dif_pos hm, mkStep3_0, mkStep3_1, htri]
      omega
    have hdeg : degree (maxPath3 r hcop d hd) = d := by
      rw [degree_three_closed hcop, maxPath3, dif_pos hm, mkStep3_0, mkStep3_1]
      rw [if_pos (by omega)]
      omega
    have hdinv : dinv (maxPath3 r hcop d hd) = triangleCells r 3 - 2 * d := by
      unfold dinv; rw [ha, hdeg]; omega
    exact ⟨ha, hdeg, hdinv, by omega⟩
  · have hne : r % 3 ≠ 1 := by omega
    have ha : area (maxPath3 r hcop d hd) = d := by
      rw [area_three, maxPath3, dif_neg hne, mkStep3_0, mkStep3_1, htri]
      omega
    have hdeg : degree (maxPath3 r hcop d hd) = d := by
      rw [degree_three_closed hcop, maxPath3, dif_neg hne, mkStep3_0, mkStep3_1]
      rw [if_neg (by omega)]
      omega
    have hdinv : dinv (maxPath3 r hcop d hd) = triangleCells r 3 - 2 * d := by
      unfold dinv; rw [ha, hdeg]; omega
    exact ⟨ha, hdeg, hdinv, by omega⟩

private lemma sum_maximalPaths_three {r : ℕ} (hcop : Nat.Coprime r 3) :
    (∑ x ∈ maximalPaths r 3, symString (area x) (dinv x)) =
      ∑ d ∈ Finset.Icc 0 (r / 3),
        ∑ k ∈ Finset.Icc d (triangleCells r 3 - 2 * d),
          qtMonomial k (triangleCells r 3 - d - k) := by
  symm
  refine Finset.sum_bij
    (fun d hd => maxPath3 r hcop d (Finset.mem_Icc.mp hd).2)
    (fun d hd => maxPath3_mem hcop (Finset.mem_Icc.mp hd).2)
    ?_ ?_ ?_
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (maxPath3_stats hcop (Finset.mem_Icc.mp hd₁).2).1
    have h2 := (maxPath3_stats hcop (Finset.mem_Icc.mp hd₂).2).1
    rw [heq] at h1
    omega
  · intro x hx
    simp only [maximalPaths, paths, Finset.mem_filter, Finset.mem_univ, true_and,
      isDyck_three, isMaximal_three] at hx
    rcases hx with ⟨⟨hsum, h0, h1⟩, hmax⟩
    rcases triangleCells_three_mod r hcop with ⟨hm, _⟩ | ⟨hm, _⟩
    · have hx0 : (x 0).val = r / 3 := by omega
      have hx1 : (x 1).val ≤ r / 3 := by omega
      refine ⟨r / 3 - (x 1).val, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
      apply step3_ext
      · simp [maxPath3, dif_pos hm, mkStep3_0, hx0]
      · simp [maxPath3, dif_pos hm, mkStep3_1]; omega
      · simp [maxPath3, dif_pos hm, mkStep3_2]; omega
    · have hne : r % 3 ≠ 1 := by omega
      have h01 : (x 0).val + (x 1).val = 2 * (r / 3) + 1 := by omega
      have hx0 : (x 0).val ≤ r / 3 := by omega
      refine ⟨r / 3 - (x 0).val, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
      apply step3_ext
      · simp [maxPath3, dif_neg hne, mkStep3_0]; omega
      · simp [maxPath3, dif_neg hne, mkStep3_1]; omega
      · simp [maxPath3, dif_neg hne, mkStep3_2]; omega
  · intro d hd
    have hst := maxPath3_stats hcop (Finset.mem_Icc.mp hd).2
    rcases hst with ⟨ha, _, hdinv, hle⟩
    rcases triangleCells_three_mod r hcop with ⟨_, htri⟩ | ⟨_, htri⟩ <;>
    · have hdle : d ≤ r / 3 := (Finset.mem_Icc.mp hd).2
      unfold symString
      rw [if_pos hle, ha, hdinv]
      refine Finset.sum_congr rfl ?_
      intro k _
      congr 1
      omega

private def invStep3 {r : ℕ} (hcop : Nat.Coprime r 3) (d k : ℕ)
    (hd : d ≤ r / 3) (hk1 : d ≤ k) (_hk2 : k ≤ triangleCells r 3 - 2 * d) : Steps r 3 :=
  let m := r / 3
  let S := triangleCells r 3 - k
  if hA : S ≤ m + d then
    mkStep3 d (S - 2 * d) (by
      rcases triangleCells_three_mod r hcop with ⟨_, htri⟩ | ⟨_, htri⟩ <;> omega)
  else if hE : (S - (m + d)) % 2 = 0 then
    mkStep3 (d + (S - (m + d)) / 2) (m - d) (by
      rcases triangleCells_three_mod r hcop with ⟨_, htri⟩ | ⟨_, htri⟩ <;> omega)
  else
    mkStep3 ((S - (m + d) - 1) / 2) (m + 1 + d) (by
      rcases triangleCells_three_mod r hcop with ⟨_, htri⟩ | ⟨_, htri⟩ <;> omega)

private lemma invStep3_mem_and_stats {r : ℕ} (hcop : Nat.Coprime r 3) {d k : ℕ}
    (hd : d ≤ r / 3) (hk1 : d ≤ k) (hk2 : k ≤ triangleCells r 3 - 2 * d) :
    let x := invStep3 hcop d k hd hk1 hk2
    x ∈ paths r 3 ∧ degree x = d ∧ area x = k := by
  rcases triangleCells_three_mod r hcop with ⟨hm, htri⟩ | ⟨hm, htri⟩ <;>
  · dsimp only [invStep3]
    set m := r / 3
    set S := triangleCells r 3 - k
    by_cases hA : S ≤ m + d
    · rw [dif_pos hA]
      refine ⟨?_, ?_, ?_⟩
      · simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and, isDyck_three,
          mkStep3_0, mkStep3_1, mkStep3_2]
        omega
      · rw [degree_three_closed hcop, mkStep3_0, mkStep3_1, if_pos (by omega)]
        omega
      · rw [area_three, mkStep3_0, mkStep3_1]
        omega
    · rw [dif_neg hA]
      by_cases hE : (S - (m + d)) % 2 = 0
      · rw [dif_pos hE]
        refine ⟨?_, ?_, ?_⟩
        · simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and, isDyck_three,
            mkStep3_0, mkStep3_1, mkStep3_2]
          omega
        · rw [degree_three_closed hcop, mkStep3_0, mkStep3_1, if_pos (by omega)]
          omega
        · rw [area_three, mkStep3_0, mkStep3_1]
          omega
      · rw [dif_neg hE]
        refine ⟨?_, ?_, ?_⟩
        · simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and, isDyck_three,
            mkStep3_0, mkStep3_1, mkStep3_2]
          omega
        · rw [degree_three_closed hcop, mkStep3_0, mkStep3_1, if_neg (by omega)]
          omega
        · rw [area_three, mkStep3_0, mkStep3_1]
          omega

private lemma path_bounds_three {r : ℕ} (hcop : Nat.Coprime r 3) {x : Steps r 3}
    (hx : x ∈ paths r 3) :
    degree x ≤ r / 3 ∧
    degree x ≤ area x ∧
    area x ≤ triangleCells r 3 - 2 * degree x := by
  simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and, isDyck_three] at hx
  rcases hx with ⟨hsum, h0, h1⟩
  rcases triangleCells_three_mod r hcop with ⟨hm, htri⟩ | ⟨hm, htri⟩ <;>
  · rw [degree_three_closed hcop, area_three]
    split_ifs <;> omega

private lemma path_inj_three {r : ℕ} (hcop : Nat.Coprime r 3) {x y : Steps r 3}
    (hx : x ∈ paths r 3) (hy : y ∈ paths r 3)
    (hdeg : degree x = degree y) (harea : area x = area y) : x = y := by
  simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and, isDyck_three] at hx hy
  rcases hx with ⟨hxsum, hx0, hx1⟩
  rcases hy with ⟨hysum, hy0, hy1⟩
  rw [degree_three_closed hcop, degree_three_closed hcop] at hdeg
  rw [area_three, area_three] at harea
  rcases triangleCells_three_mod r hcop with ⟨hm, htri⟩ | ⟨hm, htri⟩ <;>
  · have hS : 2 * (x 0).val + (x 1).val = 2 * (y 0).val + (y 1).val := by omega
    apply step3_ext
    · split_ifs at hdeg <;> omega
    · split_ifs at hdeg <;> omega
    · split_ifs at hdeg <;> omega

private theorem case_s_eq_three (r : ℕ) (hcop : Nat.Coprime r 3) :
    (∑ x ∈ paths r 3, qtMonomial (area x) (dinv x)) =
      ∑ x ∈ maximalPaths r 3, symString (area x) (dinv x) := by
  rw [sum_maximalPaths_three hcop]
  have hsig :
      (∑ d ∈ Finset.Icc 0 (r / 3),
        ∑ k ∈ Finset.Icc d (triangleCells r 3 - 2 * d),
          qtMonomial k (triangleCells r 3 - d - k)) =
      ∑ p ∈ (Finset.Icc 0 (r / 3)).sigma (fun d => Finset.Icc d (triangleCells r 3 - 2 * d)),
        qtMonomial p.2 (triangleCells r 3 - p.1 - p.2) := by
    rw [Finset.sum_sigma]
  rw [hsig]
  refine Finset.sum_bij
    (fun x _ => (⟨degree x, area x⟩ : Σ _ : ℕ, ℕ))
    (fun x hx => ?_)
    (fun x₁ hx₁ x₂ hx₂ heq => ?_)
    (fun p hp => ?_)
    (fun x _ => ?_)
  · have hb := path_bounds_three hcop hx
    simp only [Finset.mem_sigma, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, hb.1⟩, ⟨hb.2.1, hb.2.2⟩⟩
  · exact path_inj_three hcop hx₁ hx₂
      (congrArg Sigma.fst heq) (by simpa using congrArg Sigma.snd heq)
  · rcases p with ⟨d, k⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨_, hd⟩, ⟨hk1, hk2⟩⟩
    have hinv := invStep3_mem_and_stats hcop hd hk1 hk2
    refine ⟨invStep3 hcop d k hd hk1 hk2, hinv.1, ?_⟩
    exact Sigma.ext hinv.2.1 (heq_of_eq hinv.2.2)
  · rfl

end ThreeRow

theorem main : H1 → H2 → OMA.R_arxiv_2208_00577_R1.H2 := by
  intro h1 h2 r s hr hs hcop
  rcases (show s = 3 ∨ s = 4 ∨ 5 ≤ s by omega) with rfl | rfl | h5
  · exact case_s_eq_three r hcop
  · exact h1 r hr hcop
  · exact h2 r s hr h5 hcop

end OMA.R_arxiv_2208_00577_R1_H2_R1
