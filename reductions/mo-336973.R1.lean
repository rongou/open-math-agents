import OMAStatements.S_mo_336973
import Mathlib.FieldTheory.RatFunc.Luroth

namespace OMA.R_mo_336973_R1

/-!
Credit: @bigdegenenergy.

In characteristic seven the explicit seed is for `b = 2`. Scaling both
horizontal coordinates by `c` transports it to `b = 2 * c^3` (in particular,
to both 2 and 5 over F₇). On the complementary parameters it suffices to
find a nonconstant rational map into the chart: Lüroth's theorem turns its
image field into a rational function field with the transported coordinates
as generators.
-/

/-- The characteristic-seven seed, written with cleared inner denominators. -/
def H1 : Prop :=
  ∀ [Fact (Nat.Prime 7)],
    let t : RatFunc (ZMod 7) := RatFunc.X
    let s := t ^ 2
    let d := 3 - s
    let h := 6 + s - s ^ 2 + 2 * s ^ 3
    let n := s ^ 3 + 2 * s ^ 2 + 2 * s + 6
    let x₁ := 3 * s + 1
    let x₂ := -n / (s * d ^ 2)
    let y := 3 * h / (t ^ 3 * d ^ 3)
    (x₁ ^ 3 + 2) * y ^ 2 + x₂ ^ 3 + 2 = 0 ∧
      x₁ ∉ Set.range (algebraMap (ZMod 7) (RatFunc (ZMod 7)))

/-- The open remainder requires a nonconstant map, not a birational parametrization. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 3 = 1 → p % 4 = 3 →
    ∀ b : ZMod p, b ≠ 0 → (¬ ∃ c : ZMod p, c ^ 3 = b) →
      (p ≠ 7 ∨ ¬ ∃ c : ZMod p, b = 2 * c ^ 3) →
      ∃ x₁ x₂ y : RatFunc (ZMod p),
        (x₁ ^ 3 + algebraMap (ZMod p) (RatFunc (ZMod p)) b) * y ^ 2 +
          x₂ ^ 3 + algebraMap (ZMod p) (RatFunc (ZMod p)) b = 0 ∧
        ∃ u ∈ ({x₁, x₂, y} : Set (RatFunc (ZMod p))),
          u ∉ Set.range (algebraMap (ZMod p) (RatFunc (ZMod p)))

lemma affine_square_nonconstant {K : Type*} [Field K] (a c : K) (ha : a ≠ 0) :
    algebraMap K (RatFunc K) a * (RatFunc.X : RatFunc K) ^ 2 +
      algebraMap K (RatFunc K) c ∉ Set.range (algebraMap K (RatFunc K)) := by
  rintro ⟨v, hv⟩
  have he : Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C c = Polynomial.C v := by
    apply (transcendental_iff_injective.mp (RatFunc.transcendental_X (K := K)))
    simpa using hv.symm
  have hc := congrArg (fun f : Polynomial K => f.coeff 2) he
  exact ha (by simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc)

/-- Verification of the explicit seed by clearing denominators in characteristic seven. -/
lemma seed : H1 := by
  intro hp
  let t : RatFunc (ZMod 7) := RatFunc.X
  let s := t ^ 2
  let d := 3 - s
  let h := 6 + s - s ^ 2 + 2 * s ^ 3
  let n := s ^ 3 + 2 * s ^ 2 + 2 * s + 6
  have ht : t ≠ 0 := RatFunc.X_ne_zero
  have hs : s ≠ 0 := pow_ne_zero _ ht
  have hd : d ≠ 0 := by
    intro hd
    have hnc := affine_square_nonconstant (1 : ZMod 7) 0 one_ne_zero
    simp only [map_one, one_mul, map_zero, add_zero] at hnc
    exact hnc ⟨3, by simpa only [map_ofNat] using sub_eq_zero.mp hd⟩
  have hchar : (7 : RatFunc (ZMod 7)) = 0 := by
    have hz : (7 : ZMod 7) = 0 := ZMod.natCast_self 7
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 7) (RatFunc (ZMod 7))) hz
  have hn : ((3 * s + 1) ^ 3 + 2) * (9 * h ^ 2) - n ^ 3 + 2 * (s ^ 3 * d ^ 6) = 0 := by
    dsimp [h, n, d]
    linear_combination (108 + 432 * s + 1305 * s ^ 2 + 1795 * s ^ 3 - 132 * s ^ 4 +
      756 * s ^ 5 + 745 * s ^ 6 + 117 * s ^ 7 - 6 * s ^ 8 + 139 * s ^ 9) * hchar
  refine ⟨?_, ?_⟩
  · change ((3 * s + 1) ^ 3 + 2) * (3 * h / (t ^ 3 * d ^ 3)) ^ 2 +
      (-n / (s * d ^ 2)) ^ 3 + 2 = 0
    have hd₁ : (t ^ 3 * d ^ 3) ^ 2 = s ^ 3 * d ^ 6 := by dsimp [s]; ring
    have hd₂ : (s * d ^ 2) ^ 3 = s ^ 3 * d ^ 6 := by ring
    rw [div_pow, hd₁, div_pow, hd₂, ← mul_div_assoc, ← add_div]
    have hnum : ((3 * s + 1) ^ 3 + 2) * (3 * h) ^ 2 + (-n) ^ 3 =
        -(2 * (s ^ 3 * d ^ 6)) := by linear_combination hn
    rw [hnum, neg_div, mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hd)),
      neg_add_cancel]
  · change 3 * (RatFunc.X : RatFunc (ZMod 7)) ^ 2 + 1 ∉ _
    have hthree : (3 : ZMod 7) ≠ 0 := by
      intro hv
      have hv' := congrArg ZMod.val hv
      norm_num [ZMod.val_ofNat, ZMod.val_zero] at hv'
    simpa only [map_ofNat, map_one] using
      affine_square_nonconstant (3 : ZMod 7) 1 hthree

/-- Reparametrize the image field rather than the initial covering parameter. -/
private lemma reparametrize {K : Type*} [Field K] (b : K) (x₁ x₂ y : RatFunc K)
    (he : (x₁ ^ 3 + algebraMap K (RatFunc K) b) * y ^ 2 +
      x₂ ^ 3 + algebraMap K (RatFunc K) b = 0)
    (hn : ∃ u ∈ ({x₁, x₂, y} : Set (RatFunc K)), u ∉ Set.range (algebraMap K (RatFunc K))) :
    ∃ w₁ w₂ v : RatFunc K,
      (w₁ ^ 3 + algebraMap K (RatFunc K) b) * v ^ 2 +
        w₂ ^ 3 + algebraMap K (RatFunc K) b = 0 ∧
      IntermediateField.adjoin K ({w₁, w₂, v} : Set (RatFunc K)) = ⊤ := by
  let E := IntermediateField.adjoin K ({x₁, x₂, y} : Set (RatFunc K))
  have hE : E ≠ ⊥ := by
    rintro hbot
    obtain ⟨u, hu, hnc⟩ := hn
    have hm : u ∈ E := IntermediateField.subset_adjoin K _ hu
    exact hnc (IntermediateField.mem_bot.mp (hbot ▸ hm))
  let u₁ : E := ⟨x₁, IntermediateField.subset_adjoin K _ (by simp)⟩
  let u₂ : E := ⟨x₂, IntermediateField.subset_adjoin K _ (by simp)⟩
  let z : E := ⟨y, IntermediateField.subset_adjoin K _ (by simp)⟩
  let e : E ≃ₐ[K] RatFunc K := (RatFunc.Luroth.algEquiv hE).symm
  have heE : (u₁ ^ 3 + algebraMap K E b) * z ^ 2 + u₂ ^ 3 + algebraMap K E b = 0 := by
    apply Subtype.ext
    exact he
  let A := IntermediateField.adjoin K ({u₁, u₂, z} : Set E)
  have hmap : A.map E.val = E := by
    dsimp only [A]
    rw [IntermediateField.adjoin_map, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    rfl
  have hA : A = ⊤ := by
    apply top_unique
    intro u _
    have hu : (u : RatFunc K) ∈ A.map E.val := hmap.symm ▸ u.property
    obtain ⟨v, hv, huv⟩ := (IntermediateField.mem_map A).mp hu
    exact (Subtype.ext huv : v = u) ▸ hv
  refine ⟨e u₁, e u₂, e z, ?_, ?_⟩
  · simpa only [map_add, map_mul, map_pow, map_zero, AlgHom.commutes, AlgEquiv.toAlgHom_apply] using
      congrArg e.toAlgHom heE
  · have htop : A.map e.toAlgHom = ⊤ := by
      rw [hA]
      apply top_unique
      intro r _
      obtain ⟨u, hu⟩ := e.surjective r
      exact (IntermediateField.mem_map ⊤).mpr ⟨u, by simp, hu⟩
    simpa only [A, IntermediateField.adjoin_map, Set.image_insert_eq, Set.image_singleton,
      AlgEquiv.toAlgHom_apply] using htop

/-- Scaling preserves the surface equation and nonconstancy of the first coordinate. -/
private lemma scale_seed {K : Type*} [Field K] (c : K) (hc : c ≠ 0) (u v w : RatFunc K)
    (he : (u ^ 3 + 2) * w ^ 2 + v ^ 3 + 2 = 0)
    (hn : u ∉ Set.range (algebraMap K (RatFunc K))) :
    ∃ x₁ x₂ y : RatFunc K,
      (x₁ ^ 3 + algebraMap K (RatFunc K) (2 * c ^ 3)) * y ^ 2 +
        x₂ ^ 3 + algebraMap K (RatFunc K) (2 * c ^ 3) = 0 ∧
      ∃ r ∈ ({x₁, x₂, y} : Set (RatFunc K)), r ∉ Set.range (algebraMap K (RatFunc K)) := by
  let a := algebraMap K (RatFunc K) c
  refine ⟨a * u, a * v, w, ?_, a * u, by simp, ?_⟩
  · simp only [map_mul, map_pow, map_ofNat]
    change ((a * u) ^ 3 + 2 * a ^ 3) * w ^ 2 + (a * v) ^ 3 + 2 * a ^ 3 = 0
    linear_combination a ^ 3 * he
  · rintro ⟨k, hk⟩
    apply hn
    refine ⟨k / c, ?_⟩
    rw [map_div₀, hk, mul_div_cancel_left₀]
    simpa only [a, map_zero] using (algebraMap K (RatFunc K)).injective.ne hc

theorem main : H1 → H2 → type_of% @OMA.S_mo_336973.main := by
  intro h₁ h₂ p hp h3 h4 b hb hcube
  classical
  by_cases h7 : p = 7
  · subst p
    by_cases hclass : ∃ c : ZMod 7, b = 2 * c ^ 3
    · obtain ⟨c, rfl⟩ := hclass
      have hc : c ≠ 0 := by
        intro hc
        simp [hc] at hb
      obtain ⟨he, hn⟩ := @h₁ hp
      obtain ⟨x₁, x₂, y, hEq, hNonconst⟩ := scale_seed c hc _ _ _ he hn
      exact reparametrize (2 * c ^ 3) x₁ x₂ y hEq hNonconst
    · obtain ⟨x₁, x₂, y, he, hn⟩ := h₂ 7 h3 h4 b hb hcube (Or.inr hclass)
      exact reparametrize b x₁ x₂ y he hn
  · obtain ⟨x₁, x₂, y, he, hn⟩ := h₂ p h3 h4 b hb hcube (Or.inl h7)
    exact reparametrize b x₁ x₂ y he hn

end OMA.R_mo_336973_R1
