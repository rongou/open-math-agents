import OMAStatements.S_mo_423834
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_423834

namespace X171w4C

section
variable {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits)

theorem divInv (f : RegUnits) : C.divMap f⁻¹ = -C.divMap f := by
  have h0 : C.divMap (f * f⁻¹) = 0 := by rw [mul_inv_cancel, C.divMap_one]
  rw [C.divMap_mul] at h0
  exact eq_neg_of_add_eq_zero_right h0

theorem evalInv (f : RegUnits) (i : Fin n) : C.evalAt f⁻¹ i = (C.evalAt f i)⁻¹ := by
  have h0 : C.evalAt (f * f⁻¹) i = 1 := by rw [mul_inv_cancel, C.evalAt_one]
  rw [C.evalAt_mul] at h0
  exact eq_inv_of_mul_eq_one_right h0

theorem relOf (f g : RegUnits) (c : Units k) (h : ∀ i, C.evalAt f i = c * C.evalAt g i) :
    (Quotient.mk (genJacSetoid C) (C.divMap f) : GenJac C) =
      Quotient.mk (genJacSetoid C) (C.divMap g) := by
  apply Quotient.sound
  refine ⟨f * g⁻¹, ?_, c, fun i => ?_⟩
  · rw [C.divMap_mul, divInv, sub_eq_add_neg]
  · rw [C.evalAt_mul, evalInv, h i, mul_assoc, mul_inv_cancel, mul_one]

theorem chooseSpec (u : Fin n → Units k) :
    C.evalAt (Classical.choose (C.weak_approx u)) = u :=
  Classical.choose_spec (C.weak_approx u)

theorem iotaMk (u : Fin n → Units k) :
    genJacIota C (Quotient.mk (torusSetoid n k) u) =
      Quotient.mk (genJacSetoid C) (C.divMap (Classical.choose (C.weak_approx u))) := rfl

theorem iotaInj : Function.Injective (genJacIota C) := by
  intro t₁ t₂
  obtain ⟨u, rfl⟩ := Quotient.exists_rep (s := torusSetoid n k) t₁
  obtain ⟨v, rfl⟩ := Quotient.exists_rep (s := torusSetoid n k) t₂
  intro h
  have h' := Quotient.exact (s := genJacSetoid C)
    ((iotaMk C u).symm.trans (h.trans (iotaMk C v)))
  obtain ⟨g, hg, c, hc⟩ := h'
  set fu := Classical.choose (C.weak_approx u)
  set fv := Classical.choose (C.weak_approx v)
  have hfu : C.evalAt fu = u := chooseSpec C u
  have hfv : C.evalAt fv = v := chooseSpec C v
  have hd : C.divMap (fu * fv⁻¹ * g⁻¹) = 0 := by
    rw [C.divMap_mul, C.divMap_mul, divInv, divInv, ← hg]; abel
  obtain ⟨c', hc'⟩ := C.ker_div_const _ hd
  apply Quotient.sound
  refine ⟨c' * c, fun i => ?_⟩
  have e := hc' i
  rw [C.evalAt_mul, C.evalAt_mul, evalInv, evalInv, hfu, hfv, hc i] at e
  rw [← e]
  group

theorem iotaMul (t₁ t₂ : Torus n k) :
    genJacIota C (torusMul t₁ t₂) = genJacAdd C (genJacIota C t₁) (genJacIota C t₂) := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep (s := torusSetoid n k) t₁
  obtain ⟨v, rfl⟩ := Quotient.exists_rep (s := torusSetoid n k) t₂
  show genJacIota C (Quotient.mk (torusSetoid n k) (fun i => u i * v i)) = _
  rw [iotaMk]
  show _ = Quotient.mk (genJacSetoid C) (C.divMap (Classical.choose (C.weak_approx u)) +
    C.divMap (Classical.choose (C.weak_approx v)))
  rw [← C.divMap_mul]
  apply relOf C _ _ 1
  intro i
  rw [chooseSpec, C.evalAt_mul, chooseSpec, chooseSpec, one_mul]

theorem iotaOne : genJacIota C (torusOne n k) = genJacZero C := by
  show Quotient.mk (genJacSetoid C) (C.divMap (Classical.choose (C.weak_approx (fun _ => 1)))) = _
  show _ = Quotient.mk (genJacSetoid C) 0
  rw [← C.divMap_one]
  apply relOf C _ _ 1
  intro i
  rw [chooseSpec, C.evalAt_one, one_mul]

theorem piSurj : Function.Surjective (genJacPi C) := by
  intro y
  obtain ⟨d, rfl⟩ := Quotient.exists_rep (s := ordJacSetoid C) y
  exact ⟨Quotient.mk (genJacSetoid C) d, rfl⟩

theorem piKer (x : GenJac C) :
    genJacPi C x = ordJacZero C ↔ ∃ t : Torus n k, genJacIota C t = x := by
  constructor
  · intro h
    obtain ⟨d, rfl⟩ := Quotient.exists_rep (s := genJacSetoid C) x
    obtain ⟨f, hf⟩ := Quotient.exact (s := ordJacSetoid C) h
    refine ⟨Quotient.mk (torusSetoid n k) (C.evalAt f), ?_⟩
    rw [iotaMk, sub_zero] at *
    show _ = Quotient.mk (genJacSetoid C) d
    rw [hf]
    apply relOf C _ _ 1
    intro i
    rw [chooseSpec, one_mul]
  · rintro ⟨t, rfl⟩
    obtain ⟨u, rfl⟩ := Quotient.exists_rep (s := torusSetoid n k) t
    rw [iotaMk]
    apply Quotient.sound
    exact ⟨Classical.choose (C.weak_approx u), sub_zero _⟩

theorem liftAJ (x : {x : X // ∀ i : Fin n, x ≠ C.p i}) :
    genJacPi C (genAJ C x) = ordAJ C x.1 :=
  Quotient.sound (C.classicalAJ_compat x)

theorem ajInj (h : Function.Injective (ordAJ C)) : Function.Injective (genAJ C) := by
  intro x y hxy
  have := congrArg (genJacPi C) hxy
  rw [liftAJ, liftAJ] at this
  exact Subtype.ext (h this)

end

section
variable {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData 1 k X Div0 RegUnits)

theorem oneBij : Function.Bijective (genJacPi C) := by
  refine ⟨?_, piSurj C⟩
  intro x y
  obtain ⟨d₁, rfl⟩ := Quotient.exists_rep (s := genJacSetoid C) x
  obtain ⟨d₂, rfl⟩ := Quotient.exists_rep (s := genJacSetoid C) y
  intro h
  obtain ⟨f, hf⟩ := Quotient.exact (s := ordJacSetoid C) h
  apply Quotient.sound
  refine ⟨f, hf, C.evalAt f 0, fun i => ?_⟩
  rw [Subsingleton.elim i 0]

theorem oneMiss (hb : Function.Bijective (ordAJ C)) :
    ∃ y : GenJac C, genJacPi C y = ordAJ C (C.p 0) ∧
      ∀ x : {x : X // ∀ i : Fin 1, x ≠ C.p i}, genAJ C x ≠ y := by
  obtain ⟨y, hy⟩ := piSurj C (ordAJ C (C.p 0))
  refine ⟨y, hy, fun x hx => ?_⟩
  have := liftAJ C x
  rw [hx, hy] at this
  exact x.2 0 (hb.1 this).symm

end

theorem torusPart {m : ℕ} {k : Type*} [CommRing k] :
    (∀ t : Torus (m + 1) k, coordToTorus (torusToCoord t) = t) ∧
      (∀ w : Fin m → Units k, torusToCoord (coordToTorus w) = w) ∧
      (∀ a : Div0Supported (m + 1), coordToDiv0 (div0ToCoord a) = a) ∧
      (∀ v : Fin m → ℤ, div0ToCoord (coordToDiv0 v) = v) := by
  refine ⟨fun t => ?_, fun w => ?_, fun a => ?_, fun v => ?_⟩
  · obtain ⟨u, rfl⟩ := Quotient.exists_rep (s := torusSetoid (m + 1) k) t
    apply Quotient.sound
    refine ⟨(u (Fin.last m))⁻¹, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
      show u j.castSucc * (u (Fin.last m))⁻¹ = _
      rw [mul_comm]
  · funext i
    show (Fin.snoc w 1 : Fin (m + 1) → Units k) i.castSucc *
      ((Fin.snoc w 1 : Fin (m + 1) → Units k) (Fin.last m))⁻¹ = w i
    simp
  · apply Subtype.ext
    funext i
    have hs := a.2
    rw [Fin.sum_univ_castSucc] at hs
    refine Fin.lastCases ?_ (fun j => ?_) i
    · show (Fin.snoc (fun i => a.1 i.castSucc) (-∑ i : Fin m, a.1 i.castSucc) :
        Fin (m + 1) → ℤ) (Fin.last m) = a.1 (Fin.last m)
      rw [Fin.snoc_last]; linarith
    · show (Fin.snoc (fun i => a.1 i.castSucc) (-∑ i : Fin m, a.1 i.castSucc) :
        Fin (m + 1) → ℤ) j.castSucc = a.1 j.castSucc
      rw [Fin.snoc_castSucc]
  · funext i
    show (Fin.snoc v (-∑ i : Fin m, v i) : Fin (m + 1) → ℤ) i.castSucc = v i
    rw [Fin.snoc_castSucc]

theorem companion (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i ∧
    ∀ (v : Fin n → ℤ) (s : ℤ), v i = 1 → v j = 0 → v i - s ≠ v j - s := by
  by_cases hi : i.val = 0
  · refine ⟨⟨1, by omega⟩, fun h => ?_, fun v s h1 h0 => ?_⟩
    · rw [Fin.ext_iff] at h; simp at h; omega
    · rw [h1, h0]; omega
  · refine ⟨⟨0, by omega⟩, fun h => ?_, fun v s h1 h0 => ?_⟩
    · rw [Fin.ext_iff] at h; simp at h; omega
    · rw [h1, h0]; omega

theorem hvPart {m : ℕ} {k : Type*} [Field k] (p : Fin (m + 2) → k) (hp : Function.Injective p) :
    (∀ z : k, (∀ j : Fin (m + 2), z ≠ p j) →
        ∀ i : Fin (m + 1), harariVolochMap p z i ≠ 0) ∧
      (∀ z₁ z₂ : k, (∀ j : Fin (m + 2), z₁ ≠ p j) → (∀ j : Fin (m + 2), z₂ ≠ p j) →
        harariVolochMap p z₁ = harariVolochMap p z₂ → z₁ = z₂) ∧
      (∀ z : k, (∀ j : Fin (m + 2), z ≠ p j) → ∀ i j : Fin (m + 1),
        (p j.castSucc - p (Fin.last (m + 1))) * harariVolochMap p z i -
        (p i.castSucc - p (Fin.last (m + 1))) * harariVolochMap p z j =
        p j.castSucc - p i.castSucc) := by
  refine ⟨fun z hz i => ?_, fun z₁ z₂ h₁ h₂ h => ?_, fun z hz i j => ?_⟩
  · exact div_ne_zero (sub_ne_zero.2 (hz _)) (sub_ne_zero.2 (hz _))
  · have e := congrFun h 0
    unfold harariVolochMap at e
    have d1 : z₁ - p (Fin.last (m + 1)) ≠ 0 := sub_ne_zero.2 (h₁ _)
    have d2 : z₂ - p (Fin.last (m + 1)) ≠ 0 := sub_ne_zero.2 (h₂ _)
    rw [div_eq_div_iff d1 d2] at e
    have hab : p (0 : Fin (m + 1)).castSucc - p (Fin.last (m + 1)) ≠ 0 := by
      refine sub_ne_zero.2 (fun hh => ?_)
      have := hp hh
      exact (Fin.castSucc_lt_last _).ne this
    have : (p (0 : Fin (m + 1)).castSucc - p (Fin.last (m + 1))) * (z₁ - z₂) = 0 := by
      linear_combination e
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hab
    · exact sub_eq_zero.1 h0
  · unfold harariVolochMap
    have d : z - p (Fin.last (m + 1)) ≠ 0 := sub_ne_zero.2 (hz _)
    field_simp
    ring

end X171w4C

theorem OMA.solution : type_of% @OMA.S_mo_423834.main := by
  refine ⟨fun C => ⟨X171w4C.iotaInj C, X171w4C.iotaMul C, X171w4C.iotaOne C,
      X171w4C.piSurj C, X171w4C.piKer C⟩,
    X171w4C.torusPart,
    fun C => ⟨X171w4C.liftAJ C, X171w4C.ajInj C⟩,
    fun C => ⟨X171w4C.oneBij C, X171w4C.oneMiss C⟩,
    X171w4C.companion,
    fun p hp => X171w4C.hvPart p hp⟩
