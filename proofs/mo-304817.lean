import OMAStatements.S_mo_304817
import Mathlib

lemma sc304817 (a b c : ℤ) :
    OMA.S_mo_304817.score (![139/159, 62/159, 46/159] : Fin 3 → ℝ) ![a, b, c] =
      (139 * (a:ℝ) + 62 * b + 46 * c) / (159 * √((a:ℝ)^2 + b^2 + c^2)) := by
  unfold OMA.S_mo_304817.score OMA.S_mo_304817.normSq
  simp only [Fin.sum_univ_three]
  simp
  rw [← div_div]
  congr 1
  ring

lemma sc304817_one :
    OMA.S_mo_304817.score (![139/159, 62/159, 46/159] : Fin 3 → ℝ) ![1, 1, 1] =
      247 / (159 * √3) := by
  rw [sc304817]; norm_num

lemma key304817 (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) (h : 3 * p^2 < 247^2 * q) :
    p / (159 * √q) < 247 / (159 * √3) := by
  have h3 : (0:ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hq' : 0 < √q := Real.sqrt_pos.mpr hq
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : p * √3 < 247 * √q := by
    have e1 : p * √3 = √(3 * p^2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hp]; ring
    have e2 : 247 * √q = √(247^2 * q) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [e1, e2]
    exact Real.sqrt_lt_sqrt (by positivity) h
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304817.main) := by
  intro h
  obtain ⟨y, ⟨hy0, hyr⟩, hopt, t, ht, hround⟩ := h 3 ![139/159, 62/159, 46/159] (9/5)
    (by simp [Fin.sum_univ_three]; norm_num) (by norm_num)
    ⟨![1, 0, 0], by
      simp [OMA.S_mo_304817.admissible, OMA.S_mo_304817.normSq, Fin.sum_univ_three]
      norm_num⟩
  have hy : y = ![y 0, y 1, y 2] := by
    funext i; fin_cases i <;> rfl
  obtain ⟨a, ha⟩ : ∃ a, a = y 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = y 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = y 2 := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hc] at hy
  clear ha hb hc
  subst hy
  have r0 : |t * (139/159) - (a:ℝ)| ≤ 1/2 := by simpa using hround 0
  have r1 : |t * (62/159) - (b:ℝ)| ≤ 1/2 := by simpa using hround 1
  have r2 : |t * (46/159) - (c:ℝ)| ≤ 1/2 := by simpa using hround 2
  rw [abs_le] at r0 r1 r2
  have hn : OMA.S_mo_304817.normSq ![a, b, c] = a^2 + b^2 + c^2 := by
    simp [OMA.S_mo_304817.normSq, Fin.sum_univ_three]
  rw [hn] at hy0 hyr
  have h4 : ((a^2 + b^2 + c^2 : ℤ) : ℝ) < 4 := lt_of_le_of_lt hyr (by norm_num)
  have h4' : a^2 + b^2 + c^2 < 4 := by exact_mod_cast h4
  have ha1 : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb1 : -1 ≤ b ∧ b ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc1 : -1 ≤ c ∧ c ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hadm : OMA.S_mo_304817.admissible (9/5 : ℝ) (![1, 1, 1] : Fin 3 → ℤ) := by
    simp [OMA.S_mo_304817.admissible, OMA.S_mo_304817.normSq, Fin.sum_univ_three]
    norm_num
  have hopt2 := hopt _ hadm
  rw [sc304817_one, sc304817] at hopt2
  obtain ⟨ha1, ha2⟩ := ha1
  obtain ⟨hb1, hb2⟩ := hb1
  obtain ⟨hc1, hc2⟩ := hc1
  clear hopt hround hn h4 hyr
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
    | (push_cast at r0 r1 r2; linarith [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2])
    | (norm_num at hy0; done)
    | exact absurd hopt2 (not_le.mpr (key304817 _ _ (by norm_num) (by norm_num) (by norm_num)))
