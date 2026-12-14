import OMAStatements.S_mo_81614
import Mathlib
-- Credit: @pankajarm

namespace OMA.X81614

open OMA.S_mo_81614

noncomputable def w : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem hw : w * w = -1 - w := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem w_im : w.im ≠ 0 := by
  simp [w]

noncomputable def emb (x : ℚ × ℚ) : ℂ := ((x.1 : ℚ) : ℂ) + ((x.2 : ℚ) : ℂ) * w

theorem emb_mul (x y : ℚ × ℚ) : emb (cMul x y) = emb x * emb y := by
  simp only [emb, cMul]
  push_cast
  linear_combination (-(x.2 : ℂ) * (y.2 : ℂ)) * hw

theorem emb_add (x y : ℚ × ℚ) : emb (cAdd x y) = emb x + emb y := by
  simp only [emb, cAdd]; push_cast; ring

theorem emb_sub (x y : ℚ × ℚ) : emb (cSub x y) = emb x - emb y := by
  simp only [emb, cSub]; push_cast; ring

theorem emb_one : emb cOne = 1 := by simp [emb, cOne]

theorem emb_zero : emb cZero = 0 := by simp [emb, cZero]

theorem emb_omega : emb cOmega = w := by simp [emb, cOmega]

theorem emb_cube (x : ℚ × ℚ) : emb (cCube x) = emb x * (emb x * emb x) := by
  simp only [cCube, emb_mul]

theorem emb_inj {x y : ℚ × ℚ} (h : emb x = emb y) : x = y := by
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp [emb, w] at him hre
  have h2 : x.2 = y.2 := by exact_mod_cast him
  have h1 : (x.1 : ℝ) = y.1 := by
    have : ((x.2 : ℝ)) = y.2 := by exact_mod_cast h2
    rw [this] at hre; linarith
  exact Prod.ext (by exact_mod_cast h1) h2

theorem emb_ne {x : ℚ × ℚ} (h : x ≠ cZero) : emb x ≠ 0 := by
  intro h'
  apply h
  apply emb_inj
  rw [h', emb_zero]

theorem cMul_inv (k : ℚ × ℚ) (hk : k ≠ cZero) : cMul k (cInv k) = cOne := by
  have hN : cNorm k ≠ 0 := by
    intro hN
    apply hk
    simp only [cNorm] at hN
    have h2 : k.2 = 0 := by nlinarith [sq_nonneg (2 * k.1 - k.2), sq_nonneg k.2]
    have h1 : k.1 = 0 := by rw [h2] at hN; nlinarith
    exact Prod.ext h1 h2
  simp only [cMul, cInv, cOne]
  refine Prod.ext ?_ ?_
  · simp only
    field_simp
    simp only [cNorm]; ring
  · simp only
    field_simp
    ring

theorem emb_inv (k : ℚ × ℚ) (hk : k ≠ cZero) : emb (cInv k) = (emb k)⁻¹ := by
  have := congrArg emb (cMul_inv k hk)
  rw [emb_mul, emb_one] at this
  exact (eq_inv_of_mul_eq_one_right this)

theorem char_add_r (l x y : Fin 3) : char3 l (x + y) = cMul (char3 l x) (char3 l y) := by
  fin_cases l <;> fin_cases x <;> fin_cases y <;> simp [char3, cMul, cOne, cOmega]

theorem char_add_l (l l' x : Fin 3) : char3 (l + l') x = cMul (char3 l x) (char3 l' x) := by
  fin_cases l <;> fin_cases l' <;> fin_cases x <;> simp [char3, cMul, cOne, cOmega]

@[simp] theorem char_zero_r (l : Fin 3) : char3 l 0 = cOne := by
  fin_cases l <;> simp [char3, cOne]

@[simp] theorem char_zero_l (x : Fin 3) : char3 0 x = cOne := by
  fin_cases x <;> simp [char3, cOne]

theorem char_neg_l (l x : Fin 3) : cMul (char3 l x) (char3 (-l) x) = cOne := by
  rw [← char_add_l, add_neg_cancel, char_zero_l]

theorem char_neg_r (l x : Fin 3) : cMul (char3 l x) (char3 l (-x)) = cOne := by
  rw [← char_add_r, add_neg_cancel, char_zero_r]

theorem char_one_r (t : Fin 3) (h : char3 1 t = cOne) : t = 0 := by
  fin_cases t <;> simp_all [char3, cOne, cOmega]

theorem char_one_l (t : Fin 3) (h : char3 t 1 = cOne) : t = 0 := by
  fin_cases t <;> simp_all [char3, cOne, cOmega]

theorem part1 : ((∀ g₁ g₂ g₃, h3Mul (h3Mul g₁ g₂) g₃ = h3Mul g₁ (h3Mul g₂ g₃)) ∧
      (∀ g, h3Mul h3One g = g ∧ h3Mul g h3One = g) ∧
      (∀ g, g.1 ≠ cZero → h3Mul g (h3Inv g) = h3One ∧ h3Mul (h3Inv g) g = h3One) ∧
      (h3Mul h3Sigma (h3Mul h3Sigma h3Sigma) = h3One ∧
        h3Mul h3Tau (h3Mul h3Tau h3Tau) = h3One ∧
        h3Mul (h3Mul h3Sigma h3Tau) (h3Mul (h3Inv h3Sigma) (h3Inv h3Tau)) = (cOmega, 0, 0)) ∧
      (∀ g, g.1 ≠ cZero → ((∀ h, h.1 ≠ cZero → h3Mul g h = h3Mul h g) ↔ g.2.1 = 0 ∧ g.2.2 = 0))) := by
  have hone : cOne ≠ cZero := by simp [cOne, cZero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k1, t1, l1⟩ ⟨k2, t2, l2⟩ ⟨k3, t3, l3⟩
    simp only [h3Mul]
    refine Prod.ext ?_ (Prod.ext (add_assoc _ _ _) (add_assoc _ _ _))
    apply emb_inj
    simp only [char_add_r, char_add_l, emb_mul]
    ring
  · rintro ⟨k, t, l⟩
    simp only [h3Mul, h3One]
    refine ⟨Prod.ext ?_ (Prod.ext (zero_add _) (zero_add _)),
      Prod.ext ?_ (Prod.ext (add_zero _) (add_zero _))⟩
    · apply emb_inj; simp only [char_zero_r, emb_mul, emb_one]; ring
    · apply emb_inj; simp only [char_zero_l, emb_mul, emb_one]; ring
  · rintro ⟨k, t, l⟩ hk
    simp only at hk
    have hi := emb_inv k hk
    have hk' := emb_ne hk
    have c1 := congrArg emb (char_neg_l l t)
    have c2 := congrArg emb (char_neg_r l t)
    rw [emb_mul, emb_one] at c1 c2
    simp only [h3Mul, h3Inv, h3One]
    refine ⟨Prod.ext ?_ (Prod.ext (add_neg_cancel _) (add_neg_cancel _)),
      Prod.ext ?_ (Prod.ext (neg_add_cancel _) (neg_add_cancel _))⟩
    · apply emb_inj
      simp only [emb_mul, emb_one, hi]
      field_simp
      linear_combination c1
    · apply emb_inj
      simp only [emb_mul, emb_one, hi]
      field_simp
      linear_combination c2
  · refine ⟨?_, ?_, ?_⟩
    · simp only [h3Mul, h3Sigma, h3One]
      refine Prod.ext ?_ (Prod.ext (by decide) rfl)
      apply emb_inj
      simp [emb_mul, emb_one]
    · simp only [h3Mul, h3Tau, h3One]
      refine Prod.ext ?_ (Prod.ext rfl (by decide))
      apply emb_inj
      simp [emb_mul, emb_one]
    · simp only [h3Mul, h3Tau, h3Sigma, h3Inv]
      refine Prod.ext ?_ (Prod.ext (by decide) (by decide))
      apply emb_inj
      have hi := emb_inv cOne hone
      rw [emb_one, inv_one] at hi
      have e1 : char3 1 1 = cOmega := by simp [char3]
      have e2 : char3 (-1) 1 = cMul cOmega cOmega := by
        simp [char3, cMul, cOmega]
      have e3 : char3 (-1) (-1) = cOmega := by simp [char3]
      simp only [neg_zero, e3, emb_mul, emb_inv cOne hone, emb_one, char_add_l, char_add_r, e1, e2, emb_omega, char_zero_l, char_zero_r]
      linear_combination (w * (w - 1)) * hw
  · rintro ⟨k, t, l⟩ hk
    simp only at hk ⊢
    have hk' := emb_ne hk
    constructor
    · intro H
      have H1 := congrArg (fun g => emb g.1) (H (cOne, 0, 1) hone)
      have H2 := congrArg (fun g => emb g.1) (H (cOne, 1, 0) hone)
      simp only [h3Mul, emb_mul, emb_one, char_zero_r, char_zero_l] at H1 H2
      refine ⟨char_one_r t (emb_inj ?_), char_one_l l (emb_inj ?_)⟩
      · rw [emb_one]
        apply mul_left_cancel₀ hk'
        linear_combination H1
      · rw [emb_one]
        apply mul_left_cancel₀ hk'
        linear_combination -H2
    · rintro ⟨rfl, rfl⟩ ⟨k2, t2, l2⟩ _
      simp only [h3Mul]
      refine Prod.ext ?_ (Prod.ext (add_comm _ _) (add_comm _ _))
      apply emb_inj
      simp only [emb_mul, char_zero_r, char_zero_l, emb_one]
      ring

theorem char_tau1 : char3 1 1 = cOmega := by simp [char3]
theorem char_tau2 : char3 1 2 = cMul cOmega cOmega := by simp [char3, cMul, cOmega]

theorem act_smul (g : (ℚ × ℚ) × Fin 3 × Fin 3) (c : ℚ × ℚ) (f : Fin 3 → ℚ × ℚ) :
    schrodAct g (vSmul c f) = vSmul c (schrodAct g f) := by
  funext x
  simp only [schrodAct, vSmul]
  apply emb_inj; simp only [emb_mul]; ring

theorem part2 : ((∀ g₁ g₂ f, schrodAct (h3Mul g₁ g₂) f = schrodAct g₁ (schrodAct g₂ f)) ∧
      (∀ f, schrodAct h3One f = f) ∧
      (∀ g c f₁ f₂, schrodAct g (vAdd (vSmul c f₁) f₂) =
        vAdd (vSmul c (schrodAct g f₁)) (schrodAct g f₂)) ∧
      (schrodAct h3Sigma (delta3 0) = delta3 2 ∧
        schrodAct h3Sigma (delta3 1) = delta3 0 ∧
        schrodAct h3Sigma (delta3 2) = delta3 1) ∧
      (schrodAct h3Tau (delta3 0) = delta3 0 ∧
        schrodAct h3Tau (delta3 1) = vSmul cOmega (delta3 1) ∧
        schrodAct h3Tau (delta3 2) = vSmul (cMul cOmega cOmega) (delta3 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k1, t1, l1⟩ ⟨k2, t2, l2⟩ f
    funext x
    simp only [schrodAct, h3Mul]
    have : t1 + t2 + x = t2 + (t1 + x) := by abel
    rw [this]
    apply emb_inj
    simp only [emb_mul, char_add_l, char_add_r]
    ring
  · intro f
    funext x
    simp only [schrodAct, h3One, zero_add, char_zero_l]
    apply emb_inj; simp only [emb_mul, emb_one]; ring
  · rintro ⟨k, t, l⟩ c f1 f2
    funext x
    simp only [schrodAct, vAdd, vSmul]
    apply emb_inj; simp only [emb_mul, emb_add]; ring
  · refine ⟨?_, ?_, ?_⟩ <;> funext x <;> fin_cases x <;>
      simp [schrodAct, h3Sigma, delta3, cMul, cOne, cZero]
  · refine ⟨?_, ?_, ?_⟩ <;> funext x <;> fin_cases x <;>
      simp [schrodAct, h3Tau, delta3, vSmul, cMul, cOne, cZero, cOmega, char3]

theorem w_ne_one : w ≠ 1 := by
  intro h; apply w_im; rw [h]; simp

theorem w_sq_ne_one : w * w ≠ 1 := by
  intro h
  have : w = -2 := by linear_combination -h + hw
  apply w_im; rw [this]; simp

theorem decomp (v : Fin 3 → ℚ × ℚ) :
    v = vAdd (vSmul (v 0) (delta3 0)) (vAdd (vSmul (v 1) (delta3 1)) (vSmul (v 2) (delta3 2))) := by
  funext y
  apply emb_inj
  fin_cases y <;> simp [vAdd, vSmul, delta3, emb_add, emb_mul, emb_one, emb_zero]

theorem part3 : ((∀ W : (Fin 3 → ℚ × ℚ) → Prop,
        (∀ f₁ f₂, W f₁ → W f₂ → W (vAdd f₁ f₂)) →
        (∀ c f, W f → W (vSmul c f)) →
        (∀ g f, W f → W (schrodAct g f)) →
        (∃ f, W f ∧ ∃ x, f x ≠ cZero) →
        ∀ v, W v) ∧
      (∀ T : (Fin 3 → ℚ × ℚ) → (Fin 3 → ℚ × ℚ),
        (∀ f₁ f₂, T (vAdd f₁ f₂) = vAdd (T f₁) (T f₂)) →
        (∀ c f, T (vSmul c f) = vSmul c (T f)) →
        (∀ f, T (schrodAct h3Sigma f) = schrodAct h3Sigma (T f)) →
        (∀ f, T (schrodAct h3Tau f) = schrodAct h3Tau (T f)) →
        ∃ c : ℚ × ℚ, ∀ f, T f = vSmul c f)) := by
  obtain ⟨-, -, -, ⟨hs0, hs1, hs2⟩, ⟨ht0, -, -⟩⟩ := part2
  refine ⟨?_, ?_⟩
  · intro W hadd hsmul hact ⟨f, hf, x0, hx0⟩ v
    set g := schrodAct (cOne, x0, 0) f with hg
    have hgW : W g := hact _ _ hf
    have hg0 : emb (g 0) = emb (f x0) := by
      simp only [hg, schrodAct, add_zero, char_zero_l, emb_mul, emb_one]; ring
    set c := cAdd (g 0) (cAdd (g 0) (g 0)) with hc
    have hcne : c ≠ cZero := by
      intro h
      have := congrArg emb h
      rw [hc, emb_add, emb_add, emb_zero, hg0] at this
      apply emb_ne hx0
      linear_combination this / 3
    have hh : vAdd (vAdd g (schrodAct h3Tau g)) (schrodAct h3Tau (schrodAct h3Tau g))
        = vSmul c (delta3 0) := by
      funext y
      apply emb_inj
      fin_cases y
      · simp [vAdd, vSmul, schrodAct, h3Tau, delta3, hc, emb_add, emb_mul, emb_one]
        ring
      · simp [vAdd, vSmul, schrodAct, h3Tau, delta3, emb_add, emb_mul, emb_one, emb_zero,
          char_tau1, emb_omega]
        linear_combination (emb (g 1)) * hw
      · simp [vAdd, vSmul, schrodAct, h3Tau, delta3, emb_add, emb_mul, emb_one, emb_zero,
          char_tau2, emb_omega]
        linear_combination (emb (g 2)) * (w * w - w + 1) * hw
    have hd0 : W (delta3 0) := by
      have := hsmul (cInv c) _ (hh ▸ hadd _ _ (hadd _ _ hgW (hact _ _ hgW))
        (hact _ _ (hact _ _ hgW)))
      convert this using 1
      funext y
      apply emb_inj
      simp only [vSmul, emb_mul, emb_inv c hcne]
      field_simp [emb_ne hcne]
    have hd2 : W (delta3 2) := hs0 ▸ hact _ _ hd0
    have hd1 : W (delta3 1) := hs2 ▸ hact _ _ hd2
    rw [decomp v]
    exact hadd _ _ (hsmul _ _ hd0) (hadd _ _ (hsmul _ _ hd1) (hsmul _ _ hd2))
  · intro T hadd hsmul hsig htau
    set u := T (delta3 0) with hu
    have hfix : schrodAct h3Tau u = u := by rw [hu, ← htau, ht0]
    have hu1 : u 1 = cZero := by
      have := congrFun hfix 1
      simp only [schrodAct, h3Tau, char_tau1, zero_add] at this
      apply emb_inj
      have := congrArg emb this
      simp only [emb_mul, emb_one, emb_omega] at this
      rw [emb_zero]
      have h2 : (w - 1) * emb (u 1) = 0 := by linear_combination this
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr w_ne_one)
    have hu2 : u 2 = cZero := by
      have := congrFun hfix 2
      simp only [schrodAct, h3Tau, char_tau2, zero_add] at this
      apply emb_inj
      have := congrArg emb this
      simp only [emb_mul, emb_one, emb_omega] at this
      rw [emb_zero]
      have h2 : (w * w - 1) * emb (u 2) = 0 := by linear_combination this
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr w_sq_ne_one)
    have hT0 : T (delta3 0) = vSmul (u 0) (delta3 0) := by
      rw [← hu]
      funext y
      apply emb_inj
      fin_cases y <;> simp [vSmul, delta3, hu1, hu2, emb_mul, emb_one, emb_zero]
    have hT2 : T (delta3 2) = vSmul (u 0) (delta3 2) := by
      rw [← hs0, hsig, hT0, act_smul, hs0]
    have hT1 : T (delta3 1) = vSmul (u 0) (delta3 1) := by
      rw [← hs2, hsig, hT2, act_smul, hs2]
    refine ⟨u 0, fun f => ?_⟩
    rw [decomp f, hadd, hadd, hsmul, hsmul, hsmul, hT0, hT1, hT2]
    funext y
    apply emb_inj
    simp only [vAdd, vSmul, emb_add, emb_mul]
    ring

theorem emb_eval (c : Fin 10 → ℚ × ℚ) (x y z : ℚ × ℚ) :
    emb (evalCubic c x y z) = emb (c 0) * emb x ^ 3 + emb (c 1) * emb y ^ 3 + emb (c 2) * emb z ^ 3
      + emb (c 3) * emb x ^ 2 * emb y + emb (c 4) * emb x * emb y ^ 2
      + emb (c 5) * emb y ^ 2 * emb z + emb (c 6) * emb y * emb z ^ 2
      + emb (c 7) * emb x * emb z ^ 2 + emb (c 8) * emb x ^ 2 * emb z
      + emb (c 9) * emb x * emb y * emb z := by
  simp only [evalCubic, emb_add, emb_mul, emb_cube]
  ring

theorem emb_hesse (a b x y z : ℚ × ℚ) :
    emb (hesseCubic a b x y z) = emb a * (emb x ^ 3 + emb y ^ 3 + emb z ^ 3)
      + emb b * (emb x * emb y * emb z) := by
  simp only [hesseCubic, emb_add, emb_mul, emb_cube]
  ring

theorem w_cube : w * w * w = 1 := by linear_combination (w - 1) * hw

theorem emb_two : emb ((2 : ℚ), (0 : ℚ)) = 2 := by simp [emb]

theorem part4 : ((∀ a b x y z,
        hesseCubic a b z x y = hesseCubic a b x y z ∧
        hesseCubic a b x (cMul cOmega y) (cMul (cMul cOmega cOmega) z) = hesseCubic a b x y z) ∧
      (∀ c : Fin 10 → ℚ × ℚ,
        (∀ x y z, evalCubic c z x y = evalCubic c x y z) →
        (∀ x y z, evalCubic c x (cMul cOmega y) (cMul (cMul cOmega cOmega) z) = evalCubic c x y z) →
        ∃ a b : ℚ × ℚ, ∀ x y z, evalCubic c x y z = hesseCubic a b x y z)) := by
  refine ⟨?_, ?_⟩
  · intro a b x y z
    refine ⟨?_, ?_⟩
    · apply emb_inj; simp only [emb_hesse]; ring
    · apply emb_inj; simp only [emb_hesse, emb_mul, emb_omega]
      linear_combination (emb b * emb x * emb y * emb z) * w_cube
        + (emb a * (emb y ^ 3 + emb z ^ 3 * (w * w * w + 1))) * w_cube
  · intro c H1 H2
    have q := fun x y z => congrArg emb (H1 x y z)
    have r := fun x y z => congrArg emb (H2 x y z)
    simp only [emb_eval, emb_mul, emb_omega] at q r
    have a1 := q cOne cZero cZero
    have a2 := q cZero cOne cZero
    have a3 := q cOne cOne cZero
    have a4 := q (2, 0) cOne cZero
    have a5 := q cZero cOne cOne
    have a6 := q cZero (2, 0) cOne
    have b1 := r cOne cOne cZero
    have b2 := r cOne (2, 0) cZero
    simp only [emb_one, emb_zero, emb_two] at a1 a2 a3 a4 a5 a6 b1 b2
    have e1 : emb (c 1) = emb (c 0) := by linear_combination a1
    have e2 : emb (c 2) = emb (c 0) := by linear_combination a2 + a1
    rw [e1, e2] at a3 a4 a5 a6 b1 b2
    have e5 : emb (c 5) = emb (c 3) := by linear_combination (a4 - 2 * a3) / 2
    have e6 : emb (c 6) = emb (c 4) := by linear_combination a3 - e5
    have e7 : emb (c 7) = emb (c 5) := by linear_combination (a6 - 2 * a5) / 2
    have e8 : emb (c 8) = emb (c 6) := by linear_combination a5 - e7
    have f4 : emb (c 4) * (w * w - 1) = 0 := by
      linear_combination (b2 - 2 * b1) / 2 - 3 * emb (c 0) * w_cube
    have z4 : emb (c 4) = 0 := (mul_eq_zero.mp f4).resolve_right (sub_ne_zero.mpr w_sq_ne_one)
    have f3 : emb (c 3) * (w - 1) = 0 := by
      linear_combination b1 - emb (c 0) * w_cube - (w * w - 1) * z4
    have z3 : emb (c 3) = 0 := (mul_eq_zero.mp f3).resolve_right (sub_ne_zero.mpr w_ne_one)
    refine ⟨c 0, c 9, fun x y z => ?_⟩
    apply emb_inj
    rw [emb_eval, emb_hesse]
    linear_combination emb y ^ 3 * e1 + emb z ^ 3 * e2 + emb x ^ 2 * emb y * z3
      + emb x * emb y ^ 2 * z4 + emb y ^ 2 * emb z * (e5 + z3) + emb y * emb z ^ 2 * (e6 + z4)
      + emb x * emb z ^ 2 * (e7 + e5 + z3) + emb x ^ 2 * emb z * (e8 + e6 + z4)

theorem sub_eq_cZero {a b : ℚ × ℚ} (h : cSub a b = cZero) : emb a - emb b = 0 := by
  rw [← emb_sub, h, emb_zero]

theorem part5 : (∀ lam : ℚ × ℚ,
      (∃ x y z : ℚ × ℚ, (x ≠ cZero ∨ y ≠ cZero ∨ z ≠ cZero) ∧ IsHesseSingular lam x y z) ↔
        cCube lam = cOne) := by
  intro lam
  constructor
  · rintro ⟨x, y, z, hnz, h1, h2, h3⟩
    have A := sub_eq_cZero h1
    have B := sub_eq_cZero h2
    have C := sub_eq_cZero h3
    simp only [emb_mul] at A B C
    apply emb_inj
    rw [emb_cube, emb_one]
    set X := emb x
    set Y := emb y
    set Z := emb z
    set L := emb lam
    have hX : X ≠ 0 := by
      intro hx
      rcases hnz with h | h | h
      · exact emb_ne h hx
      · apply emb_ne h
        rw [hx] at B; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination B)
      · apply emb_ne h
        rw [hx] at C; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination C)
    have hY : Y ≠ 0 := by
      intro hy
      rw [hy] at A
      exact hX (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination A))
    have hZ : Z ≠ 0 := by
      intro hz
      rw [hz] at A
      exact hX (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination A))
    have key : (X * Y * Z) ^ 2 * (L * (L * L) - 1) = 0 := by
      linear_combination (-(Y ^ 2 * Z ^ 2)) * A - (L * Y * Z * Z ^ 2) * B
        - (L * Y * Z * (L * Z * X)) * C
    have hP : (X * Y * Z) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero (mul_ne_zero hX hY) hZ)
    have := (mul_eq_zero.mp key).resolve_left hP
    linear_combination this
  · intro h
    have hL := congrArg emb h
    rw [emb_cube, emb_one] at hL
    refine ⟨cOne, lam, lam, Or.inl (by simp [cOne, cZero]), ?_, ?_, ?_⟩ <;>
    · apply emb_inj
      simp only [emb_sub, emb_mul, emb_one, emb_zero]
      first | ring1 | linear_combination -hL

end OMA.X81614

theorem OMA.solution : type_of% @OMA.S_mo_81614.main :=
  ⟨OMA.X81614.part1, OMA.X81614.part2, OMA.X81614.part3, OMA.X81614.part4, OMA.X81614.part5⟩
