import OMAStatements.S_arxiv_2203_13468
import Mathlib

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_13468.main := by
  intro ε hε0 hε1 W V hW hV
  set c : ℝ := (1 / 4) * (1 + ε) ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hsq : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := fun u => by
    simpa using hasDerivAt_pow 2 u
  have hid2 : ∀ u : ℝ, HasDerivAt (fun x : ℝ => 2 * x) 2 u := fun u => by
    simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
  obtain ⟨g, hgfun⟩ : ∃ g : ℝ → ℝ, g = fun x => (x ^ 2 - 1) * (ε * x ^ 2 - 1) := ⟨_, rfl⟩
  obtain ⟨G1, hG1fun⟩ : ∃ G1 : ℝ → ℝ,
      G1 = fun x => 2 * x * (ε * x ^ 2 - 1) + (x ^ 2 - 1) * (ε * (2 * x)) := ⟨_, rfl⟩
  obtain ⟨G2, hG2fun⟩ : ∃ G2 : ℝ → ℝ,
      G2 = fun x => 2 * (ε * x ^ 2 - 1) + 2 * x * (ε * (2 * x)) +
        (2 * x * (ε * (2 * x)) + (x ^ 2 - 1) * (ε * 2)) := ⟨_, rfl⟩
  have hdg : ∀ u, HasDerivAt g (G1 u) u := fun u => by
    rw [hgfun, hG1fun]
    exact ((hsq u).sub_const 1).mul (((hsq u).const_mul ε).sub_const 1)
  have hdG1 : ∀ u, HasDerivAt G1 (G2 u) u := fun u => by
    rw [hG1fun, hG2fun]
    exact ((hid2 u).mul (((hsq u).const_mul ε).sub_const 1)).add
      (((hsq u).sub_const 1).mul ((hid2 u).const_mul ε))
  have hWfun : W = fun x => c * (g x * g x) := by
    funext x; rw [hW, hgfun]; ring
  have hderW : deriv W = fun u => c * (G1 u * g u + g u * G1 u) := by
    funext u
    rw [hWfun]
    exact (((hdg u).mul (hdg u)).const_mul c).deriv
  have hder2 : deriv (deriv W) =
      fun u => c * (G2 u * g u + G1 u * G1 u + (G1 u * G1 u + g u * G2 u)) := by
    rw [hderW]
    funext u
    exact ((((hdG1 u).mul (hdg u)).add ((hdg u).mul (hdG1 u))).const_mul c).deriv
  obtain ⟨Vp, hVpfun⟩ : ∃ Vp : ℝ → ℝ, Vp = fun u => 2 * c * (4 * ε ^ 2 * u ^ 6 -
      2 * ε * (1 + ε) * u ^ 4 + (2 * (1 + ε) ^ 2 - 12 * ε) * u ^ 2 + 2 * (1 + ε)) := ⟨_, rfl⟩
  have hVeq : ∀ u ∈ Ioo (-1 : ℝ) 1, V u = Vp u := by
    intro u hu
    have hu2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
    have hgpos : 0 < g u := by
      rw [hgfun]
      have : ε * u ^ 2 < 1 := by nlinarith [sq_nonneg u]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    rw [hV, hder2, hderW, hWfun]
    simp only []
    have hgne : g u ≠ 0 := hgpos.ne'
    have hcne : c ≠ 0 := hc0.ne'
    field_simp
    rw [hgfun, hG1fun, hG2fun, hVpfun]
    simp only []
    ring
  have hdVp : ∀ u, HasDerivAt Vp
      (2 * c * (24 * ε ^ 2 * u ^ 5 - 8 * ε * (1 + ε) * u ^ 3 +
        2 * (2 * (1 + ε) ^ 2 - 12 * ε) * u)) u := by
    intro u
    rw [hVpfun]
    have := (((((hasDerivAt_pow 6 u).const_mul (4 * ε ^ 2)).sub
      ((hasDerivAt_pow 4 u).const_mul (2 * ε * (1 + ε)))).add
      ((hasDerivAt_pow 2 u).const_mul (2 * (1 + ε) ^ 2 - 12 * ε))).add_const
      (2 * (1 + ε))).const_mul (2 * c)
    convert this using 1
    · rfl
    · rfl
    · funext y
      simp only [Pi.add_apply, Pi.sub_apply]
    · rw [show (6 : ℕ) - 1 = 5 from rfl, show (4 : ℕ) - 1 = 3 from rfl,
        show (2 : ℕ) - 1 = 1 from rfl]
      push_cast
      ring
  have hderV : ∀ u ∈ Ioo (-1 : ℝ) 1, deriv V u =
      2 * c * (24 * ε ^ 2 * u ^ 5 - 8 * ε * (1 + ε) * u ^ 3 +
        2 * (2 * (1 + ε) ^ 2 - 12 * ε) * u) := by
    intro u hu
    have hev : V =ᶠ[𝓝 u] Vp := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with y hy
      exact hVeq y hy
    exact ((hdVp u).congr_of_eventuallyEq hev).deriv
  -- the sign
  have hkey : ∀ u ∈ Ioo (-1 : ℝ) 1, u * deriv V u =
      4 * c * u ^ 2 * (12 * ε ^ 2 * (u ^ 2) ^ 2 - 4 * ε * (1 + ε) * u ^ 2 +
        2 * (ε ^ 2 - 4 * ε + 1)) := by
    intro u hu
    rw [hderV u hu]
    ring
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor
  · intro H
    by_contra hlt
    push Not at hlt
    set q := ε ^ 2 - 4 * ε + 1 with hq
    have hq0 : 0 < q := by
      have : ε ^ 2 - 4 * ε + 1 = (2 - Real.sqrt 3 - ε) * (2 + Real.sqrt 3 - ε) := by
        ring_nf; rw [h3]; ring
      rw [hq, this]
      apply mul_pos <;> linarith
    set δ := q / (q + 8) with hδ
    have hδ0 : 0 < δ := div_pos hq0 (by linarith)
    have hδ1 : δ < 1 := by rw [hδ, div_lt_one (by linarith)]; linarith
    have hδq : 8 * δ < q := by
      rw [hδ, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
      nlinarith
    have hu : δ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hδ1⟩
    have := H δ hu
    rw [hkey δ hu] at this
    have hs : δ ^ 2 ≤ δ := by nlinarith
    have hP : 0 < 12 * ε ^ 2 * (δ ^ 2) ^ 2 - 4 * ε * (1 + ε) * δ ^ 2 + 2 * q := by
      have : 4 * ε * (1 + ε) * δ ^ 2 ≤ 8 * δ := by
        have h1 : 4 * ε * (1 + ε) ≤ 8 := by nlinarith
        have h2 : 0 ≤ δ ^ 2 := sq_nonneg _
        nlinarith
      nlinarith [sq_nonneg (δ ^ 2), sq_nonneg ε]
    have : 0 < 4 * c * δ ^ 2 * (12 * ε ^ 2 * (δ ^ 2) ^ 2 - 4 * ε * (1 + ε) * δ ^ 2 + 2 * q) := by
      positivity
    linarith
  · intro hε u hu
    rw [hkey u hu]
    have hu2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
    have hs0 : 0 ≤ u ^ 2 := sq_nonneg u
    have h5 : 1 / 5 < ε := by nlinarith
    have hq : ε ^ 2 - 4 * ε + 1 ≤ 0 := by
      have : ε ^ 2 - 4 * ε + 1 = (2 - Real.sqrt 3 - ε) * (2 + Real.sqrt 3 - ε) := by
        ring_nf; rw [h3]; ring
      rw [this]
      apply mul_nonpos_of_nonpos_of_nonneg <;> linarith
    have hP1 : 10 * ε ^ 2 - 12 * ε + 2 ≤ 0 := by nlinarith
    have hconv : 12 * ε ^ 2 * (u ^ 2) ^ 2 - 4 * ε * (1 + ε) * u ^ 2 + 2 * (ε ^ 2 - 4 * ε + 1) =
        (1 - u ^ 2) * (2 * (ε ^ 2 - 4 * ε + 1)) + u ^ 2 * (10 * ε ^ 2 - 12 * ε + 2) -
          12 * ε ^ 2 * (u ^ 2 * (1 - u ^ 2)) := by ring
    have hP : 12 * ε ^ 2 * (u ^ 2) ^ 2 - 4 * ε * (1 + ε) * u ^ 2 + 2 * (ε ^ 2 - 4 * ε + 1) ≤ 0 := by
      rw [hconv]
      have a1 : 0 ≤ (1 - u ^ 2) := by linarith
      have a2 : (1 - u ^ 2) * (2 * (ε ^ 2 - 4 * ε + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos a1 (by linarith)
      have a3 : u ^ 2 * (10 * ε ^ 2 - 12 * ε + 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 hP1
      have a4 : 0 ≤ 12 * ε ^ 2 * (u ^ 2 * (1 - u ^ 2)) := by positivity
      linarith
    have : 0 ≤ 4 * c * u ^ 2 := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos this hP
