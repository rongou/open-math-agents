import OMAReductions.R_mo_136061_R2
import Mathlib

/-!
Credit: @bigdegenenergy (reduction step H1); original question by @Midvoy on MathOverflow.

Degree at most 3: constant width kills the second harmonic, translating the origin removes
the first harmonic, and a rotation turns the third harmonic into a pure cosine.
-/

open OMA.S_mo_136061

lemma mo136061_polar (A B : ℝ) :
    ∃ r ψ : ℝ, A = r * Real.cos ψ ∧ B = r * Real.sin ψ ∧ (A = 0 → B = 0 → r = 0) := by
  refine ⟨‖(Complex.mk A B)‖, Complex.arg (Complex.mk A B), ?_, ?_, ?_⟩
  · exact (Complex.norm_mul_cos_arg (Complex.mk A B)).symm
  · exact (Complex.norm_mul_sin_arg (Complex.mk A B)).symm
  · intro h1 h2
    have : Complex.mk A B = 0 := Complex.ext (by simpa using h1) (by simpa using h2)
    rw [this]; simp

lemma mo136061_shift (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hne : K.Nonempty)
    (o : ℝ × ℝ) (θ : ℝ) :
    supportAt K o θ = supportAt K 0 θ - (o.1 * Real.cos θ + o.2 * Real.sin θ) := by
  unfold supportAt
  set c : ℝ := o.1 * Real.cos θ + o.2 * Real.sin θ with hc
  have hcont : Continuous (fun p : ℝ × ℝ =>
      (p.1 - (0 : ℝ × ℝ).1) * Real.cos θ + (p.2 - (0 : ℝ × ℝ).2) * Real.sin θ) := by
    fun_prop
  have hS : ((fun p : ℝ × ℝ =>
      (p.1 - o.1) * Real.cos θ + (p.2 - o.2) * Real.sin θ) '' K) =
      (fun x : ℝ => x - c) '' ((fun p : ℝ × ℝ =>
      (p.1 - (0 : ℝ × ℝ).1) * Real.cos θ + (p.2 - (0 : ℝ × ℝ).2) * Real.sin θ) '' K) := by
    rw [Set.image_image]
    congr 1
    funext p
    simp only [hc]
    simp
    ring
  rw [hS]
  have hmono : Monotone (fun x : ℝ => x - c) := fun a b h => sub_le_sub_right h c
  have := Monotone.map_csSup_of_continuousAt (f := fun x : ℝ => x - c)
    (A := ((fun p : ℝ × ℝ =>
      (p.1 - (0 : ℝ × ℝ).1) * Real.cos θ + (p.2 - (0 : ℝ × ℝ).2) * Real.sin θ) '' K))
    (by fun_prop : Continuous (fun x : ℝ => x - c)).continuousAt hmono (hne.image _)
    (hK.image hcont).bddAbove
  exact this.symm

lemma mo136061_final (w : ℝ) (N : ℕ) (K : Set (ℝ × ℝ)) (hN : N ≤ 3)
    (hK : IsCompact K) (hne : K.Nonempty)
    (hw : ∀ θ : ℝ, supportAt K 0 θ + supportAt K 0 (θ + Real.pi) = w)
    (A0 A1 B1 A2 B2 A3 B3 : ℝ)
    (hh : ∀ θ : ℝ, supportAt K 0 θ = A0 + A1 * Real.cos θ + B1 * Real.sin θ
      + A2 * Real.cos (2 * θ) + B2 * Real.sin (2 * θ)
      + A3 * Real.cos (3 * θ) + B3 * Real.sin (3 * θ))
    (h3 : N < 3 → A3 = 0 ∧ B3 = 0) :
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ θ : ℝ,
      supportAt K o (φ + θ) =
        ∑ j ∈ Finset.range (N + 1), c j * Real.cos ((j : ℝ) * θ) := by
  have hper : ∀ θ : ℝ, 2 * A0 + 2 * A2 * Real.cos (2 * θ) + 2 * B2 * Real.sin (2 * θ) = w := by
    intro θ
    have h1 := hw θ
    rw [hh θ, hh (θ + Real.pi)] at h1
    have e2 : 2 * (θ + Real.pi) = 2 * θ + 2 * Real.pi := by ring
    have e3 : 3 * (θ + Real.pi) = (3 * θ + Real.pi) + 2 * Real.pi := by ring
    have c1 : Real.cos (θ + Real.pi) = - Real.cos θ := Real.cos_add_pi θ
    have s1 : Real.sin (θ + Real.pi) = - Real.sin θ := Real.sin_add_pi θ
    have c2 : Real.cos (2 * (θ + Real.pi)) = Real.cos (2 * θ) := by
      rw [e2]; exact Real.cos_add_two_pi _
    have s2 : Real.sin (2 * (θ + Real.pi)) = Real.sin (2 * θ) := by
      rw [e2]; exact Real.sin_add_two_pi _
    have c3 : Real.cos (3 * (θ + Real.pi)) = - Real.cos (3 * θ) := by
      rw [e3, Real.cos_add_two_pi, Real.cos_add_pi]
    have s3 : Real.sin (3 * (θ + Real.pi)) = - Real.sin (3 * θ) := by
      rw [e3, Real.sin_add_two_pi, Real.sin_add_pi]
    rw [c1, s1, c2, s2, c3, s3] at h1
    linarith
  have p0 := hper 0
  have p1 := hper (Real.pi / 2)
  have p2 := hper (Real.pi / 4)
  have e1 : 2 * (Real.pi / 2) = Real.pi := by ring
  have e2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [e1, Real.cos_pi, Real.sin_pi] at p1
  rw [e2, Real.cos_pi_div_two, Real.sin_pi_div_two] at p2
  rw [mul_zero, Real.cos_zero, Real.sin_zero] at p0
  have hA2 : A2 = 0 := by linarith
  have hB2 : B2 = 0 := by linarith
  obtain ⟨r, ψ, hA3, hB3, hr0⟩ := mo136061_polar A3 B3
  have hr : N < 3 → r = 0 := fun h => hr0 (h3 h).1 (h3 h).2
  refine ⟨(A1, B1), ψ / 3,
    fun j => if j = 0 then A0 else if j = 3 then r else 0, fun θ => ?_⟩
  have hsum : ∑ j ∈ Finset.range (N + 1),
      (fun j : ℕ => if j = 0 then A0 else if j = 3 then r else 0) j * Real.cos ((j : ℝ) * θ)
      = A0 + r * Real.cos (3 * θ) := by
    interval_cases N
    · have := hr (by norm_num)
      simp [Finset.sum_range_succ, this]
    · have := hr (by norm_num)
      simp [Finset.sum_range_succ, this]
    · have := hr (by norm_num)
      simp [Finset.sum_range_succ, this]
    · simp [Finset.sum_range_succ]
  rw [hsum, mo136061_shift K hK hne, hh, hA2, hB2]
  have e : 3 * (ψ / 3 + θ) = ψ + 3 * θ := by ring
  rw [e, hA3, hB3]
  simp only [Real.cos_add, Real.sin_add]
  have hs := Real.sin_sq_add_cos_sq ψ
  simp only [zero_mul, add_zero]
  linear_combination (r * Real.cos (3 * θ)) * hs

theorem OMA.solution : OMA.R_mo_136061_R2.H1 := by
  intro w N K hN hA
  obtain ⟨hKc, hKcv, hint, hw, a, b, hab⟩ := hA
  have hne : K.Nonempty := hint.mono interior_subset
  have hcoef : ∃ A0 A1 B1 A2 B2 A3 B3 : ℝ,
      (∀ θ : ℝ, supportAt K 0 θ = A0 + A1 * Real.cos θ + B1 * Real.sin θ
        + A2 * Real.cos (2 * θ) + B2 * Real.sin (2 * θ)
        + A3 * Real.cos (3 * θ) + B3 * Real.sin (3 * θ)) ∧ (N < 3 → A3 = 0 ∧ B3 = 0) := by
    interval_cases N
    · refine ⟨a 0, 0, 0, 0, 0, 0, 0, fun θ => ?_, by simp⟩
      rw [hab]; simp [Finset.sum_range_succ]
    · refine ⟨a 0, a 1, b 1, 0, 0, 0, 0, fun θ => ?_, by simp⟩
      rw [hab]; simp [Finset.sum_range_succ]; ring
    · refine ⟨a 0, a 1, b 1, a 2, b 2, 0, 0, fun θ => ?_, by simp⟩
      rw [hab]; simp [Finset.sum_range_succ]; ring
    · refine ⟨a 0, a 1, b 1, a 2, b 2, a 3, b 3, fun θ => ?_, by intro h; omega⟩
      rw [hab]; simp [Finset.sum_range_succ]; ring
  obtain ⟨A0, A1, B1, A2, B2, A3, B3, hh, h3⟩ := hcoef
  exact mo136061_final w N K hN hKc hne hw A0 A1 B1 A2 B2 A3 B3 hh h3
