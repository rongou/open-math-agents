import OMAStatements.S_mo_300435
import Mathlib
open OMA.S_mo_300435
open IntermediateField
open scoped ComplexConjugate
namespace Work
lemma roots (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : z^n=1) :
    ∃ j < n, z = rootAt n j := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨j, hj, he⟩ := (Complex.isPrimitiveRoot_exp n hn.ne').eq_pow_of_pow_eq_one hz
  refine ⟨j, hj, ?_⟩
  rw [← he]
  unfold rootAt
  rw [← Complex.exp_nat_mul]
  congr 1
  ring
lemma conjroot (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : z^n=1) : conj z = z⁻¹ := by
  have hnorm : ‖z‖ = 1 := by
    have h : ‖z‖ ^ n = 1 ^ n := by simpa using congrArg norm hz
    exact (pow_left_inj₀ (norm_nonneg z) (by norm_num) hn.ne').mp h
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
  simp
lemma real_sum (n k j : ℕ) (a : ℕ → ℚ) :
    (∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * rootAt n j ^ i).re = cosineSum n k j a := by
  simp only [cosineSum, Complex.re_sum, Complex.mul_re, Complex.ratCast_re,
    Complex.ratCast_im, zero_mul, sub_zero]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  unfold rootAt
  rw [← Complex.exp_nat_mul]
  have he : (i : ℂ) * (2 * Real.pi * Complex.I * (j / (n : ℂ))) =
      ((2 * Real.pi * (j : ℝ) * i / n : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.exp_ofReal_mul_I_re]
end Work

theorem OMA.solution : type_of% @OMA.S_mo_300435.main := by
  intro n k hn hk z hz a σ
  dsimp only
  intro ha
  let g := generator z
  let α : ℚ⟮z⟯ := ∑ i ∈ Finset.Icc 1 k, (a i : ℚ⟮z⟯) * g^i
  have hg : g^n = 1 := by apply Subtype.ext; exact hz
  have hsg : (↑(σ g) : ℂ)^n = 1 := by
    have := congrArg (fun x : ℚ⟮z⟯ => (x : ℂ)) (congrArg σ hg)
    simpa using this
  have hc : conj (α : ℂ) = (α : ℂ) := by
    change (α : ℂ).im = 0 at ha
    apply Complex.ext
    · exact Complex.conj_re _
    · simp only [Complex.conj_im, ha, neg_zero]
  have he : (∑ i ∈ Finset.Icc 1 k, (a i : ℚ⟮z⟯) * (g⁻¹)^i) = α := by
    apply Subtype.ext
    simpa [α, g, generator, map_sum, map_mul, map_pow, Work.conjroot n hn z hz] using hc
  have heσ := congrArg (fun x : ℚ⟮z⟯ => (σ x : ℂ)) he
  have hcσ : conj (σ α : ℂ) = (σ α : ℂ) := by
    simpa [α, map_sum, map_mul, map_pow, Work.conjroot n hn _ hsg] using heσ
  constructor
  · have := congrArg Complex.im hcσ
    simp only [Complex.conj_im] at this
    change (σ α : ℂ).im = 0
    linarith
  · obtain ⟨j,hj,hjz⟩ := Work.roots n hn z hz
    obtain ⟨j',hj',hj'z⟩ := Work.roots n hn (σ g : ℂ) hsg
    refine ⟨j,hj,j',hj',hjz,hj'z,?_,?_⟩
    · simpa [g, generator, hjz] using Work.real_sum n k j a
    · simpa [map_sum, map_mul, map_pow, ← hj'z, g] using Work.real_sum n k j' a
