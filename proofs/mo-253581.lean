import OMAStatements.S_mo_253581

namespace P

open Multiplicative

abbrev F2 := FreeGroup (Fin 2)
abbrev G5 := Multiplicative (ZMod 5 × ZMod 5)

def az : F2 →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift (fun i => ofAdd (if i = 0 then ((1 : ℤ), (0 : ℤ)) else (0, 1)))

lemma fo {R : Type} [CommRing R] (f : F2 →* Multiplicative (R × R)) (w : F2) :
    toAdd (f w) =
      (toAdd (az w)).1 • toAdd (f (FreeGroup.of 0)) +
      (toAdd (az w)).2 • toAdd (f (FreeGroup.of 1)) := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp
  · intro x
    fin_cases x <;> simp [az]
  · intro x hx
    simp only [map_inv, toAdd_inv, Prod.fst_neg, Prod.snd_neg, neg_smul]
    rw [hx]
    abel
  · intro x y hx hy
    simp only [map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add, add_smul]
    rw [hx, hy]
    abel

def D {R : Type} [CommRing R] (f : F2 →* Multiplicative (R × R)) : R :=
  (toAdd (f (FreeGroup.of 0))).1 * (toAdd (f (FreeGroup.of 1))).2 -
    (toAdd (f (FreeGroup.of 0))).2 * (toAdd (f (FreeGroup.of 1))).1

def dz (τ : F2 →* F2) : ℤ := D (az.comp τ)

lemma Dc {R : Type} [CommRing R] (f : F2 →* Multiplicative (R × R)) (τ : F2 →* F2) :
    D (f.comp τ) = (dz τ : R) * D f := by
  simp only [D, dz, MonoidHom.comp_apply]
  rw [fo f (τ (FreeGroup.of 0)), fo f (τ (FreeGroup.of 1))]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [zsmul_eq_mul]
  push_cast
  ring

lemma Da : D az = 1 := by simp [D, az]

lemma dp (σ : MulAut F2) : dz σ.toMonoidHom = 1 ∨ dz σ.toMonoidHom = -1 := by
  have h := Dc (R := ℤ) (az.comp σ.toMonoidHom) σ⁻¹.toMonoidHom
  have e : (az.comp σ.toMonoidHom).comp σ⁻¹.toMonoidHom = az := by
    apply FreeGroup.ext_hom
    intro i
    simp
  rw [e, Da] at h
  have h2 : dz σ.toMonoidHom * dz σ⁻¹.toMonoidHom = 1 := by
    rw [mul_comm]; exact (h.symm.trans (by simp [dz]))
  exact Int.eq_one_or_neg_one_of_mul_eq_one h2

lemma Dq (f : F2 →* G5) (σ : MulAut F2) :
    D (f.comp σ.toMonoidHom) ^ 2 = D f ^ 2 := by
  rw [Dc]
  rcases dp σ with h | h <;> rw [h] <;> push_cast <;> ring

lemma Di (f : F2 →* G5) : D f⁻¹ = D f := by
  simp [D]

abbrev S := {f : F2 →* G5 // Function.Surjective f}

def iv (f : S) : S :=
  ⟨f.1⁻¹, fun y => by
    obtain ⟨x, hx⟩ := f.2 y⁻¹
    exact ⟨x, by simp [hx]⟩⟩

def gs (f : S) : S := if D f.1 ^ 2 = 1 then f else iv f

lemma gi : Function.Involutive gs := by
  intro f
  by_cases h : D f.1 ^ 2 = 1
  · simp [gs, h]
  · have h' : ¬ D (iv f).1 ^ 2 = 1 := by simpa [iv, Di] using h
    simp only [gs, h, if_false, h']
    apply Subtype.ext
    simp [iv]

lemma so (a b : ZMod 5 × ZMod 5)
    (h : ∀ y : ZMod 5 × ZMod 5, ∃ k l : Fin 5, (k : ℕ) • a + (l : ℕ) • b = y) :
    Function.Surjective (FreeGroup.lift (fun i : Fin 2 =>
      if i = 0 then ofAdd a else ofAdd b) : F2 →* G5) := by
  intro y
  obtain ⟨k, l, hkl⟩ := h (toAdd y)
  refine ⟨FreeGroup.of 0 ^ (k : ℕ) * FreeGroup.of 1 ^ (l : ℕ), ?_⟩
  apply toAdd.injective
  simpa [nsmul_eq_mul] using hkl

lemma surj1 : ∀ y : ZMod 5 × ZMod 5, ∃ k l : Fin 5,
    (k : ℕ) • ((1 : ZMod 5), (0 : ZMod 5)) + (l : ℕ) • ((0 : ZMod 5), (1 : ZMod 5)) = y := by
  decide +kernel

lemma surj2 : ∀ y : ZMod 5 × ZMod 5, ∃ k l : Fin 5,
    (k : ℕ) • ((2 : ZMod 5), (0 : ZMod 5)) + (l : ℕ) • ((0 : ZMod 5), (1 : ZMod 5)) = y := by
  decide +kernel

end P

open P Multiplicative in
theorem OMA.solution : type_of% @OMA.S_mo_253581.main := by
  refine ⟨G5, inferInstance, inferInstance, Function.Involutive.toPerm gs gi, ?_, ?_⟩
  · intro σ f g hg
    simp only [Function.Involutive.coe_toPerm]
    have hD : D g.1 ^ 2 = D f.1 ^ 2 := by rw [hg]; exact Dq f.1 σ
    by_cases h : D f.1 ^ 2 = 1
    · have h' : D g.1 ^ 2 = 1 := hD ▸ h
      rw [show gs g = g from if_pos h', show gs f = f from if_pos h]
      exact hg
    · have h' : ¬ D g.1 ^ 2 = 1 := hD ▸ h
      rw [show gs g = iv g from if_neg h', show gs f = iv f from if_neg h]
      show g.1⁻¹ = f.1⁻¹.comp _
      rw [hg]
      exact MonoidHom.ext fun w => rfl
  · rintro ⟨α, hα⟩
    let f1 : S := ⟨_, so _ _ surj1⟩
    let f2 : S := ⟨_, so _ _ surj2⟩
    have hf1 : D f1.1 = 1 := by simp [f1, D]
    have hf2 : D f2.1 = 2 := by simp [f2, D]
    have e1 := hα f1
    have e2 := hα f2
    have g1 : gs f1 = f1 := by simp [gs, hf1]
    have g2 : gs f2 = iv f2 := by
      have : ¬ D f2.1 ^ 2 = 1 := by rw [hf2]; decide
      simp [gs, this]
    simp only [Function.Involutive.coe_toPerm] at e1 e2
    rw [g1] at e1
    rw [g2] at e2
    have a1 := congrArg (fun h => h (FreeGroup.of 0)) e1
    have a2 := congrArg (fun h => h (FreeGroup.of 0)) e2
    simp [f1, f2, iv] at a1 a2
    have h2 : (ofAdd ((2 : ZMod 5), (0 : ZMod 5)) : G5) =
        ofAdd ((1 : ZMod 5), (0 : ZMod 5)) *
          ofAdd ((1 : ZMod 5), (0 : ZMod 5)) := by decide
    rw [h2, map_mul, ← a1] at a2
    revert a2
    decide
