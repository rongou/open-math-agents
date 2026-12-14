import OMAReductions.R_arxiv_1807_04826_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_1807_04826_R1.H2 := by
  unfold OMA.R_arxiv_1807_04826_R1.H2
  intro r d F hr hd hne hFD
  have hFD' : ∀ e ∈ F, ∃ p : ℤ × ℤ,
      e = (Finset.range r).image (fun i : ℕ ↦ p + (i : ℤ) • (d : ℤ × ℤ)) := hFD
  show ∃ e ∈ F, ∃ v ∈ e, ∀ f ∈ F, ¬ Disjoint e f → v ∈ f
  choose! P hP using hFD'
  have hpos : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    rcases lt_or_eq_of_le (add_nonneg (sq_nonneg d.1) (sq_nonneg d.2)) with h | h
    · exact h
    · exfalso
      have ha : d.1 ^ 2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
      have hb : d.2 ^ 2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
      exact hd (Prod.ext ((pow_eq_zero_iff two_ne_zero).1 ha)
        ((pow_eq_zero_iff two_ne_zero).1 hb))
  obtain ⟨e0, he0, hmin⟩ := F.exists_min_image
    (fun e => (P e).1 * d.1 + (P e).2 * d.2) hne
  have hmin' : ∀ f ∈ F, (P e0).1 * d.1 + (P e0).2 * d.2 ≤ (P f).1 * d.1 + (P f).2 * d.2 :=
    hmin
  have hE0 : e0 = (Finset.range r).image (fun i : ℕ ↦ P e0 + (i : ℤ) • (d : ℤ × ℤ)) :=
    hP e0 he0
  generalize hp0 : P e0 = p0 at hE0 hmin'
  refine ⟨e0, he0, p0 + ((r - 1 : ℕ) : ℤ) • (d : ℤ × ℤ), ?_, ?_⟩
  · rw [hE0]
    exact Finset.mem_image.2 ⟨r - 1, Finset.mem_range.2 (by omega), rfl⟩
  · intro f hf hnd
    obtain ⟨x, hxe, hxf⟩ := Finset.not_disjoint_iff.1 hnd
    rw [hE0] at hxe
    have hF : f = (Finset.range r).image (fun i : ℕ ↦ P f + (i : ℤ) • (d : ℤ × ℤ)) :=
      hP f hf
    rw [hF] at hxf ⊢
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hxe
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hxf
    rw [Finset.mem_range] at hi hj
    have h1 : (P f).1 + (j : ℤ) * d.1 = p0.1 + (i : ℤ) * d.1 := by
      have := congrArg Prod.fst hji
      simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zsmul_eq_mul] using this
    have h2 : (P f).2 + (j : ℤ) * d.2 = p0.2 + (i : ℤ) * d.2 := by
      have := congrArg Prod.snd hji
      simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zsmul_eq_mul] using this
    have key : (P f).1 * d.1 + (P f).2 * d.2
        = p0.1 * d.1 + p0.2 * d.2 + ((i : ℤ) - j) * (d.1 ^ 2 + d.2 ^ 2) := by
      linear_combination d.1 * h1 + d.2 * h2
    have hm := hmin' f hf
    have hji' : j ≤ i := by
      by_contra hcon
      have hlt : (0 : ℤ) < (j : ℤ) - i := by omega
      have hprod := mul_pos hlt hpos
      nlinarith [key, hm, hprod]
    have c1 : ((r - 1 - i + j : ℕ) : ℤ) = (r : ℤ) - 1 - i + j := by omega
    have c2 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    refine Finset.mem_image.2 ⟨r - 1 - i + j, Finset.mem_range.2 (by omega), ?_⟩
    show P f + ((r - 1 - i + j : ℕ) : ℤ) • (d : ℤ × ℤ) = p0 + ((r - 1 : ℕ) : ℤ) • (d : ℤ × ℤ)
    rw [c1, c2]
    apply Prod.ext
    · first
        | (simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination h1)
        | (simp [zsmul_eq_mul]; linear_combination h1)
    · first
        | (simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination h2)
        | (simp [zsmul_eq_mul]; linear_combination h2)
