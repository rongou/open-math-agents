import OMAStatements.S_mo_482538
import Mathlib

namespace OMA.P_mo_482538

abbrev S3 := Equiv.Perm (Fin 3)
abbrev X3 := S3 ⊕ Unit ⊕ Unit
abbrev Y3 := Fin 3 ⊕ Fin 3 ⊕ Fin 2

def signBit (g : S3) : Fin 2 :=
  if Equiv.Perm.sign g = 1 then 0 else 1

lemma signBit_one : signBit 1 = 0 := by
  simp [signBit]

lemma signBit_mul (g h : S3) : signBit (g * h) = signBit g + signBit h := by
  simp only [signBit, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg <;>
  rcases Int.units_eq_one_or (Equiv.Perm.sign h) with hh | hh <;>
  simp [hg, hh]

def smulX (g : S3) : X3 → X3
  | Sum.inl σ => Sum.inl (g * σ)
  | Sum.inr u => Sum.inr u

def mulActionX : MulAction S3 X3 where
  smul := smulX
  one_smul x := by
    change smulX 1 x = x
    cases x <;> simp [smulX]
  mul_smul g h x := by
    change smulX (g * h) x = smulX g (smulX h x)
    cases x <;> simp [smulX, mul_assoc]

def smulY (g : S3) : Y3 → Y3
  | Sum.inl i => Sum.inl (g i)
  | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl (g i))
  | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr (j + signBit g))

def mulActionY : MulAction S3 Y3 where
  smul := smulY
  one_smul y := by
    change smulY 1 y = y
    rcases y with i | (i | j) <;> simp [smulY, signBit_one]
  mul_smul g h y := by
    change smulY (g * h) y = smulY g (smulY h y)
    rcases y with i | (i | j)
    · simp [smulY]
    · simp [smulY]
    · simp [smulY, signBit_mul]; abel

def phiFun (f : X3 → ℚ) : Y3 → ℚ
  | Sum.inl i =>
      (∑ σ ∈ Finset.univ.filter (fun σ : S3 => σ 0 = i), f (Sum.inl σ)) +
        f (Sum.inr (Sum.inl ()))
  | Sum.inr (Sum.inl i) =>
      (∑ σ ∈ Finset.univ.filter (fun σ : S3 => σ 1 = i), f (Sum.inl σ)) +
        f (Sum.inr (Sum.inr ()))
  | Sum.inr (Sum.inr j) =>
      ∑ σ ∈ Finset.univ.filter (fun σ : S3 => signBit σ = j), f (Sum.inl σ)

def psiFun (g : Y3 → ℚ) : X3 → ℚ
  | Sum.inl σ =>
      (g (Sum.inl (σ 0)) - g (Sum.inl (σ 2)) +
        g (Sum.inr (Sum.inl (σ 1))) - g (Sum.inr (Sum.inl (σ 2))) +
        g (Sum.inr (Sum.inr (signBit σ)))) / 3
  | Sum.inr (Sum.inl ()) =>
      (g (Sum.inl 0) + g (Sum.inl 1) + g (Sum.inl 2) -
        g (Sum.inr (Sum.inr 0)) - g (Sum.inr (Sum.inr 1))) / 3
  | Sum.inr (Sum.inr ()) =>
      (g (Sum.inr (Sum.inl 0)) + g (Sum.inr (Sum.inl 1)) + g (Sum.inr (Sum.inl 2)) -
        g (Sum.inr (Sum.inr 0)) - g (Sum.inr (Sum.inr 1))) / 3

lemma phiFun_add (f₁ f₂ : X3 → ℚ) : phiFun (f₁ + f₂) = phiFun f₁ + phiFun f₂ := by
  funext y
  rcases y with i | (i | j) <;>
    simp [phiFun, Finset.sum_add_distrib] <;> ring

lemma phiFun_smul (c : ℚ) (f : X3 → ℚ) : phiFun (c • f) = c • phiFun f := by
  funext y
  rcases y with i | (i | j) <;>
    simp [phiFun, ← Finset.mul_sum] <;> ring

abbrev s02 : S3 := Equiv.swap 0 2
abbrev s12 : S3 := Equiv.swap 1 2

lemma filter_zero_eq (σ : S3) :
    Finset.univ.filter (fun τ : S3 => τ 0 = σ 0) = {σ, σ * s12} := by
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  have h : ∀ ρ : S3, ρ 0 = 0 ↔ ρ = 1 ∨ ρ = s12 := by decide
  have h1 : τ 0 = σ 0 ↔ (σ⁻¹ * τ) 0 = 0 := by
    constructor
    · intro h0; simp [h0]
    · intro h0; simpa using congrArg σ h0
  rw [h1, h]
  constructor
  · rintro (h2 | h2)
    · left; rw [← mul_one σ, ← h2, mul_inv_cancel_left]
    · right; rw [← h2, mul_inv_cancel_left]
  · rintro (rfl | rfl)
    · left; simp
    · right; simp

lemma filter_zero_two_eq (σ : S3) :
    Finset.univ.filter (fun τ : S3 => τ 0 = σ 2) = {σ * s02, σ * s02 * s12} := by
  have h := filter_zero_eq (σ * s02)
  simpa [s02] using h

lemma filter_one_eq (σ : S3) :
    Finset.univ.filter (fun τ : S3 => τ 1 = σ 1) = {σ, σ * s02} := by
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  have h : ∀ ρ : S3, ρ 1 = 1 ↔ ρ = 1 ∨ ρ = s02 := by decide
  have h1 : τ 1 = σ 1 ↔ (σ⁻¹ * τ) 1 = 1 := by
    constructor
    · intro h0; simp [h0]
    · intro h0; simpa using congrArg σ h0
  rw [h1, h]
  constructor
  · rintro (h2 | h2)
    · left; rw [← mul_one σ, ← h2, mul_inv_cancel_left]
    · right; rw [← h2, mul_inv_cancel_left]
  · rintro (rfl | rfl)
    · left; simp
    · right; simp

lemma filter_one_two_eq (σ : S3) :
    Finset.univ.filter (fun τ : S3 => τ 1 = σ 2) = {σ * s12, σ * s12 * s02} := by
  have h := filter_one_eq (σ * s12)
  simpa [s12] using h

lemma filter_sign_eq (σ : S3) :
    Finset.univ.filter (fun τ : S3 => signBit τ = signBit σ) =
      {σ, σ * s02 * s12, σ * s12 * s02} := by
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  have h : ∀ ρ : S3, signBit ρ = 0 ↔ ρ = 1 ∨ ρ = s02 * s12 ∨ ρ = s12 * s02 := by decide
  have h1 : signBit τ = signBit σ ↔ signBit (σ⁻¹ * τ) = 0 := by
    rw [signBit_mul]
    have hinv : signBit σ⁻¹ + signBit σ = 0 := by
      rw [← signBit_mul, inv_mul_cancel, signBit_one]
    constructor
    · intro h0; rw [h0, hinv]
    · intro h0
      calc signBit τ = 0 + signBit τ := (zero_add _).symm
        _ = (signBit σ + signBit σ⁻¹) + signBit τ := by rw [add_comm (signBit σ), hinv]
        _ = signBit σ + (signBit σ⁻¹ + signBit τ) := add_assoc _ _ _
        _ = signBit σ + 0 := by rw [h0]
        _ = signBit σ := add_zero _
  rw [h1, h]
  constructor
  · rintro (h2 | h2 | h2)
    · left; rw [← mul_one σ, ← h2, mul_inv_cancel_left]
    · right; left; rw [mul_assoc, ← h2, mul_inv_cancel_left]
    · right; right; rw [mul_assoc, ← h2, mul_inv_cancel_left]
  · rintro (rfl | rfl | rfl)
    · left; simp
    · right; left; simp [mul_assoc]
    · right; right; simp [mul_assoc]

lemma sum_filter_eq_univ {α : Type*} [Fintype α] [DecidableEq α] (p : S3 → α) (f : S3 → ℚ) :
    ∑ a : α, ∑ σ ∈ Finset.univ.filter (fun σ : S3 => p σ = a), f σ = ∑ σ : S3, f σ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]

lemma left_inv_aux (f : X3 → ℚ) (x : X3) : psiFun (phiFun f) x = f x := by
  rcases x with σ | (⟨⟩ | ⟨⟩)
  · simp only [psiFun, phiFun, filter_zero_eq, filter_zero_two_eq,
      filter_one_eq, filter_one_two_eq, filter_sign_eq]
    have hne1 : σ ≠ σ * s12 := by intro h; exact (by decide : (1 : S3) ≠ s12) (by simpa using congrArg (σ⁻¹ * ·) h)
    have hne2 : σ * s02 ≠ σ * s02 * s12 := by intro h; exact (by decide : (1 : S3) ≠ s12) (by simpa [mul_assoc] using congrArg ((σ * s02)⁻¹ * ·) h)
    have hne3 : σ ≠ σ * s02 := by intro h; exact (by decide : (1 : S3) ≠ s02) (by simpa using congrArg (σ⁻¹ * ·) h)
    have hne4 : σ * s12 ≠ σ * s12 * s02 := by intro h; exact (by decide : (1 : S3) ≠ s02) (by simpa [mul_assoc] using congrArg ((σ * s12)⁻¹ * ·) h)
    have hne5 : σ ≠ σ * s02 * s12 := by intro h; exact (by decide : (1 : S3) ≠ s02 * s12) (by simpa [mul_assoc] using congrArg (σ⁻¹ * ·) h)
    have hne6 : σ ≠ σ * s12 * s02 := by intro h; exact (by decide : (1 : S3) ≠ s12 * s02) (by simpa [mul_assoc] using congrArg (σ⁻¹ * ·) h)
    have hne7 : σ * s02 * s12 ≠ σ * s12 * s02 := by intro h; exact (by decide : s02 * s12 ≠ s12 * s02) (by simpa [mul_assoc] using congrArg (σ⁻¹ * ·) h)
    rw [Finset.sum_pair hne1, Finset.sum_pair hne2, Finset.sum_pair hne3, Finset.sum_pair hne4,
      Finset.sum_insert (by simp [hne5, hne6]), Finset.sum_pair hne7]
    ring
  · simp only [psiFun, phiFun]
    have h1 := sum_filter_eq_univ (fun σ : S3 => σ 0) (fun σ => f (Sum.inl σ))
    have h2 := sum_filter_eq_univ signBit (fun σ => f (Sum.inl σ))
    rw [Fin.sum_univ_three] at h1
    rw [Fin.sum_univ_two] at h2
    linarith
  · simp only [psiFun, phiFun]
    have h1 := sum_filter_eq_univ (fun σ : S3 => σ 1) (fun σ => f (Sum.inl σ))
    have h2 := sum_filter_eq_univ signBit (fun σ => f (Sum.inl σ))
    rw [Fin.sum_univ_three] at h1
    rw [Fin.sum_univ_two] at h2
    linarith

lemma right_inv_aux (g : Y3 → ℚ) (y : Y3) : phiFun (psiFun g) y = g y := by
  rcases y with i | (i | j)
  · fin_cases i
    · have h : Finset.univ.filter (fun σ : S3 => σ 0 = 0) = {1, s12} := by decide
      change (∑ σ ∈ Finset.univ.filter (fun σ : S3 => σ 0 = 0), psiFun g (Sum.inl σ)) +
        psiFun g (Sum.inr (Sum.inl ())) = g (Sum.inl 0)
      rw [h, Finset.sum_pair (by decide : (1 : S3) ≠ s12)]
      simp only [psiFun,
        show (1 : S3) 0 = 0 by decide, show (1 : S3) 1 = 1 by decide, show (1 : S3) 2 = 2 by decide,
        show s12 0 = 0 by decide, show s12 1 = 2 by decide, show s12 2 = 1 by decide,
        show signBit (1 : S3) = 0 by decide, show signBit s12 = 1 by decide]
      ring
    · have h : Finset.univ.filter (fun σ : S3 => σ 0 = 1) = {Equiv.swap 0 1, Equiv.swap 0 1 * s12} := by
        simpa using filter_zero_eq (Equiv.swap (0 : Fin 3) 1)
      change (∑ σ ∈ Finset.univ.filter (fun σ : S3 => σ 0 = 1), psiFun g (Sum.inl σ)) +
        psiFun g (Sum.inr (Sum.inl ())) = g (Sum.inl 1)
      rw [h, Finset.sum_pair (by decide : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 1 * s12)]
      simp only [psiFun,
        show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide,
        show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
        show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide,
        show (Equiv.swap (0 : Fin 3) 1 * s12) 0 = 1 by decide,
        show (Equiv.swap (0 : Fin 3) 1 * s12) 1 = 2 by decide,
        show (Equiv.swap (0 : Fin 3) 1 * s12) 2 = 0 by decide,
        show signBit (Equiv.swap (0 : Fin 3) 1) = 1 by decide,
        show signBit (Equiv.swap (0 : Fin 3) 1 * s12) = 0 by decide]
      ring
    · have h : Finset.univ.filter (fun σ : S3 => σ 0 = 2) = {s02, s02 * s12} := by
        simpa [s02] using filter_zero_eq s02
      change (∑ σ ∈ Finset.univ.filter (fun σ : S3 => σ 0 = 2), psiFun g (Sum.inl σ)) +
        psiFun g (Sum.inr (Sum.inl ())) = g (Sum.inl 2)
      rw [h, Finset.sum_pair (by decide : s02 ≠ s02 * s12)]
      simp only [psiFun,
        show s02 0 = 2 by decide, show s02 1 = 1 by decide, show s02 2 = 0 by decide,
        show (s02 * s12) 0 = 2 by decide, show (s02 * s12) 1 = 0 by decide, show (s02 * s12) 2 = 1 by decide,
        show signBit s02 = 1 by decide, show signBit (s02 * s12) = 0 by decide]
      ring
  · fin_cases i
    · have h : Finset.univ.filter (fun σ : S3 => σ 1 = 0) = {Equiv.swap 0 1, Equiv.swap 0 1 * s02} := by
        simpa using filter_one_eq (Equiv.swap (0 : Fin 3) 1)
      change (∑ σ ∈ Finset.univ.filter (fun σ : S3 => σ 1 = 0), psiFun g (Sum.inl σ)) +
        psiFun g (Sum.inr (Sum.inr ())) = g (Sum.inr (Sum.inl 0))
      rw [h, Finset.sum_pair (by decide : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 1 * s02)]
      simp only [psiFun,
        show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide,
        show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
        show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide,
        show (Equiv.swap (0 : Fin 3) 1 * s02) 0 = 2 by decide,
        show (Equiv.swap (0 : Fin 3) 1 * s02) 1 = 0 by decide,
        show (Equiv.swap (0 : Fin 3) 1 * s02) 2 = 1 by decide,
        show signBit (Equiv.swap (0 : Fin 3) 1) = 1 by decide,
        show signBit (Equiv.swap (0 : Fin 3) 1 * s02) = 0 by decide]
      ring
    · have h : Finset.univ.filter (fun σ : S3 => σ 1 = 1) = {1, s02} := by decide
      change (∑ σ ∈ Finset.univ.filter (fun σ : S3 => σ 1 = 1), psiFun g (Sum.inl σ)) +
        psiFun g (Sum.inr (Sum.inr ())) = g (Sum.inr (Sum.inl 1))
      rw [h, Finset.sum_pair (by decide : (1 : S3) ≠ s02)]
      simp only [psiFun,
        show (1 : S3) 0 = 0 by decide, show (1 : S3) 1 = 1 by decide, show (1 : S3) 2 = 2 by decide,
        show s02 0 = 2 by decide, show s02 1 = 1 by decide, show s02 2 = 0 by decide,
        show signBit (1 : S3) = 0 by decide, show signBit s02 = 1 by decide]
      ring
    · have h : Finset.univ.filter (fun σ : S3 => σ 1 = 2) = {s12, s12 * s02} := by
        simpa [s12] using filter_one_eq s12
      change (∑ σ ∈ Finset.univ.filter (fun σ : S3 => σ 1 = 2), psiFun g (Sum.inl σ)) +
        psiFun g (Sum.inr (Sum.inr ())) = g (Sum.inr (Sum.inl 2))
      rw [h, Finset.sum_pair (by decide : s12 ≠ s12 * s02)]
      simp only [psiFun,
        show s12 0 = 0 by decide, show s12 1 = 2 by decide, show s12 2 = 1 by decide,
        show (s12 * s02) 0 = 1 by decide, show (s12 * s02) 1 = 2 by decide, show (s12 * s02) 2 = 0 by decide,
        show signBit s12 = 1 by decide, show signBit (s12 * s02) = 0 by decide]
      ring
  · fin_cases j
    · have h : Finset.univ.filter (fun σ : S3 => signBit σ = 0) = {1, s02 * s12, s12 * s02} := by
        simpa [signBit_one] using filter_sign_eq (1 : S3)
      change (∑ σ ∈ Finset.univ.filter (fun σ : S3 => signBit σ = 0), psiFun g (Sum.inl σ)) =
        g (Sum.inr (Sum.inr 0))
      rw [h, Finset.sum_insert (by decide : (1 : S3) ∉ ({s02 * s12, s12 * s02} : Finset S3)),
        Finset.sum_pair (by decide : s02 * s12 ≠ s12 * s02)]
      simp only [psiFun,
        show (1 : S3) 0 = 0 by decide, show (1 : S3) 1 = 1 by decide, show (1 : S3) 2 = 2 by decide,
        show (s02 * s12) 0 = 2 by decide, show (s02 * s12) 1 = 0 by decide, show (s02 * s12) 2 = 1 by decide,
        show (s12 * s02) 0 = 1 by decide, show (s12 * s02) 1 = 2 by decide, show (s12 * s02) 2 = 0 by decide,
        show signBit (1 : S3) = 0 by decide, show signBit (s02 * s12) = 0 by decide, show signBit (s12 * s02) = 0 by decide]
      ring
    · have h : Finset.univ.filter (fun σ : S3 => signBit σ = 1) = {s02, s12, Equiv.swap 0 1} := by
        have h' := filter_sign_eq s02
        have hs : signBit s02 = 1 := by decide
        have h1 : s02 * s02 * s12 = s12 := by decide
        have h2 : s02 * s12 * s02 = Equiv.swap 0 1 := by decide
        rw [hs, h1, h2] at h'
        exact h'
      change (∑ σ ∈ Finset.univ.filter (fun σ : S3 => signBit σ = 1), psiFun g (Sum.inl σ)) =
        g (Sum.inr (Sum.inr 1))
      rw [h, Finset.sum_insert (by decide : s02 ∉ ({s12, Equiv.swap 0 1} : Finset S3)),
        Finset.sum_pair (by decide : s12 ≠ Equiv.swap 0 1)]
      simp only [psiFun,
        show s02 0 = 2 by decide, show s02 1 = 1 by decide, show s02 2 = 0 by decide,
        show s12 0 = 0 by decide, show s12 1 = 2 by decide, show s12 2 = 1 by decide,
        show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide, show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide, show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide,
        show signBit s02 = 1 by decide, show signBit s12 = 1 by decide, show signBit (Equiv.swap (0 : Fin 3) 1) = 1 by decide]
      ring

end OMA.P_mo_482538

theorem OMA.solution : type_of% @OMA.S_mo_482538.main := by
  refine ⟨OMA.P_mo_482538.S3, inferInstance, inferInstance,
    OMA.P_mo_482538.X3, OMA.P_mo_482538.Y3, inferInstance, inferInstance,
    OMA.P_mo_482538.mulActionX, OMA.P_mo_482538.mulActionY, ?_, ?_⟩
  · rintro ⟨e, he⟩
    have hfix : ∀ g : OMA.P_mo_482538.S3,
        OMA.P_mo_482538.smulY g (e (Sum.inr (Sum.inl ()))) = e (Sum.inr (Sum.inl ())) := by
      intro g
      exact (he g (Sum.inr (Sum.inl ()))).symm
    rcases hy : e (Sum.inr (Sum.inl ())) with i | (i | j)
    · have h1 := hfix (Equiv.swap i (i + 1))
      rw [hy] at h1
      simp only [OMA.P_mo_482538.smulY, Sum.inl.injEq, Equiv.swap_apply_left] at h1
      fin_cases i <;> exact absurd h1 (by decide)
    · have h1 := hfix (Equiv.swap i (i + 1))
      rw [hy] at h1
      simp only [OMA.P_mo_482538.smulY, Sum.inr.injEq, Sum.inl.injEq, Equiv.swap_apply_left] at h1
      fin_cases i <;> exact absurd h1 (by decide)
    · have h1 := hfix (Equiv.swap (0 : Fin 3) 1)
      rw [hy] at h1
      simp only [OMA.P_mo_482538.smulY, Sum.inr.injEq, OMA.P_mo_482538.signBit] at h1
      have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
        Equiv.Perm.sign_swap (by decide)
      rw [hsign] at h1
      fin_cases j <;> exact absurd h1 (by decide)
  · refine ⟨{
      toFun := OMA.P_mo_482538.phiFun
      map_add' := OMA.P_mo_482538.phiFun_add
      map_smul' := OMA.P_mo_482538.phiFun_smul
      invFun := OMA.P_mo_482538.psiFun
      left_inv := fun f => funext (OMA.P_mo_482538.left_inv_aux f)
      right_inv := fun g => funext (OMA.P_mo_482538.right_inv_aux g)
    }, ?_⟩
    intro g f y
    change OMA.P_mo_482538.phiFun (fun x => f (OMA.P_mo_482538.smulX g⁻¹ x)) y =
      OMA.P_mo_482538.phiFun f (OMA.P_mo_482538.smulY g⁻¹ y)
    rcases y with i | (i | j)
    · simp only [OMA.P_mo_482538.phiFun, OMA.P_mo_482538.smulX, OMA.P_mo_482538.smulY]
      congr 1
      refine Finset.sum_bij (fun σ _ => g⁻¹ * σ) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simp [hσ]
      · intro σ₁ _ σ₂ _ h
        exact mul_left_cancel h
      · intro τ hτ
        refine ⟨g * τ, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp [hτ]
      · intro σ _; rfl
    · simp only [OMA.P_mo_482538.phiFun, OMA.P_mo_482538.smulX, OMA.P_mo_482538.smulY]
      congr 1
      refine Finset.sum_bij (fun σ _ => g⁻¹ * σ) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simp [hσ]
      · intro σ₁ _ σ₂ _ h
        exact mul_left_cancel h
      · intro τ hτ
        refine ⟨g * τ, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp [hτ]
      · intro σ _; rfl
    · simp only [OMA.P_mo_482538.phiFun, OMA.P_mo_482538.smulX, OMA.P_mo_482538.smulY]
      refine Finset.sum_bij (fun σ _ => g⁻¹ * σ) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [OMA.P_mo_482538.signBit_mul, hσ, add_comm]
      · intro σ₁ _ σ₂ _ h
        exact mul_left_cancel h
      · intro τ hτ
        refine ⟨g * τ, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        have hinv : OMA.P_mo_482538.signBit g + OMA.P_mo_482538.signBit g⁻¹ = 0 := by
          rw [← OMA.P_mo_482538.signBit_mul, mul_inv_cancel, OMA.P_mo_482538.signBit_one]
        rw [OMA.P_mo_482538.signBit_mul, hτ]
        calc OMA.P_mo_482538.signBit g + (j + OMA.P_mo_482538.signBit g⁻¹)
            = j + (OMA.P_mo_482538.signBit g + OMA.P_mo_482538.signBit g⁻¹) := by abel
          _ = j + 0 := by rw [hinv]
          _ = j := add_zero j
      · intro σ _; rfl
