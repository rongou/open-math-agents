import OMAStatements.S_mo_238334
import Mathlib
-- Credit: @pankajarm

namespace OMA.X186w6A

open OMA.S_mo_238334

theorem part1 {R H_rel H_X H_F H_rel' : Type} [CommRing R]
      [AddCommGroup H_rel] [Module R H_rel]
      [AddCommGroup H_X] [Module R H_X]
      [AddCommGroup H_F] [Module R H_F]
      [AddCommGroup H_rel'] [Module R H_rel']
      (S : Submonoid R)
      (j : H_rel →ₗ[R] H_X) (iStar : H_X →ₗ[R] H_F) (δ : H_F →ₗ[R] H_rel')
      (hexact₁ : ∀ x : H_X, iStar x = 0 ↔ ∃ u : H_rel, j u = x)
      (hexact₂ : ∀ y : H_F, δ y = 0 ↔ ∃ x : H_X, iStar x = y)
      (hloc₁ : isLocZero (M := H_rel) S)
      (hloc₂ : isLocZero (M := H_rel') S) :
      (∀ a b : H_X × S, locRel S a b → locRel S (locMap S iStar a) (locMap S iStar b)) ∧
      (∀ a b : H_X × S, locRel S (locMap S iStar a) (locMap S iStar b) → locRel S a b) ∧
      (∀ y : H_F × S, ∃ x : H_X × S, locRel S (locMap S iStar x) y) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨t, ht⟩
    refine ⟨t, ?_⟩
    simp only [locMap] at ht ⊢
    rw [← map_smul, ← map_smul, ← map_sub, ← map_smul, ht, map_zero]
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨t, ht⟩
    simp only [locMap] at ht ⊢
    rw [← map_smul, ← map_smul, ← map_sub, ← map_smul] at ht
    obtain ⟨u, hu⟩ := (hexact₁ _).1 ht
    obtain ⟨s', hs'⟩ := hloc₁ u
    refine ⟨s' * t, ?_⟩
    rw [Submonoid.coe_mul, mul_smul, ← hu, ← map_smul, hs', map_zero]
  · rintro ⟨y1, s⟩
    obtain ⟨s', hs'⟩ := hloc₂ (δ y1)
    rw [← map_smul] at hs'
    obtain ⟨x, hx⟩ := (hexact₂ _).1 hs'
    refine ⟨(x, s' * s), 1, ?_⟩
    simp only [locMap, hx, Submonoid.coe_mul, Submonoid.coe_one, one_smul]
    rw [smul_smul, mul_comm (s : R), sub_self]

theorem coeffCp (p : ℕ) (n : ℕ) (s : Polynomial ℤ) :
    (Polynomial.C (p : ℤ) * s).coeff n = (p : ℤ) * s.coeff n :=
  Polynomial.coeff_C_mul s

theorem notdvd1 (p : ℕ) (hp : 2 ≤ p) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have := Int.eq_one_of_dvd_one (by positivity) h
  omega

theorem part2 (p : ℕ) (hp : 2 ≤ p) :
      ¬ zpRel p (Polynomial.C (p : ℤ)) 0 ∧
      ¬ zpRel p Polynomial.X 0 ∧
      zpRel p (Polynomial.C (p : ℤ) * Polynomial.X) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h0, -⟩
    simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h0
    omega
  · rintro ⟨-, h1⟩
    have := h1 1 le_rfl
    simp only [Polynomial.coeff_X_one, Polynomial.coeff_zero, sub_zero] at this
    exact notdvd1 p hp this
  · refine ⟨?_, ?_⟩
    · simp [coeffCp]
    · intro n _
      rw [coeffCp]
      simp

theorem part3 (p : ℕ) (hp : 2 ≤ p) :
      (∀ s : Polynomial ℤ, s.coeff 0 = 0 → zpRel p (Polynomial.C (p : ℤ) * s) 0) ∧
      (∀ k : ℕ, ¬ zpRel p (Polynomial.X ^ k) 0) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    refine ⟨?_, ?_⟩
    · simp [coeffCp, hs]
    · intro n _
      rw [coeffCp]
      simp
  · intro k ⟨h0, h1⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp at h0
    · have := h1 k hk
      simp only [Polynomial.coeff_X_pow_self, Polynomial.coeff_zero, sub_zero] at this
      exact notdvd1 p hp this

theorem part4 {R : Type} [CommRing R] (p q : ℕ) (a b : ℤ)
      (hcoprime : a * (p : ℤ) + b * (q : ℤ) = 1)
      (x y : R) (hpx : (p : R) * x = 0) (hqy : (q : R) * y = 0)
      (S : Submonoid R)
      (hxS : ∃ r₁ : R, r₁ * x ∈ S) (hyS : ∃ r₂ : R, r₂ * y ∈ S) :
      (0 : R) ∈ S ∧
      ∀ {M : Type} [AddCommGroup M] [Module R M], isLocZero (M := M) S := by
  have h0 : (0 : R) ∈ S := by
    obtain ⟨r1, h1⟩ := hxS
    obtain ⟨r2, h2⟩ := hyS
    have hm := S.mul_mem h1 h2
    have hc : ((a * (p : ℤ) + b * (q : ℤ) : ℤ) : R) = 1 := by rw [hcoprime]; simp
    push_cast at hc
    have : r1 * x * (r2 * y) = 0 := by
      calc r1 * x * (r2 * y) = r1 * x * (r2 * y) * ((a : R) * p + (b : R) * q) := by
              rw [hc, mul_one]
        _ = r1 * r2 * (a : R) * y * ((p : R) * x) + r1 * r2 * (b : R) * x * ((q : R) * y) := by
              ring
        _ = 0 := by rw [hpx, hqy]; ring
    rwa [this] at hm
  refine ⟨h0, ?_⟩
  intro M _ _ m
  exact ⟨⟨0, h0⟩, zero_smul R m⟩

theorem part5 {R : Type} [CommRing R] (p : ℕ) (u : R) (hpu : u * (p : R) = 1)
      (x : R) (hpx : (p : R) * x = 0)
      (S : Submonoid R) (hxS : ∃ r : R, r * x ∈ S) :
      x = 0 ∧ (0 : R) ∈ S ∧
      ∀ {M : Type} [AddCommGroup M] [Module R M], isLocZero (M := M) S := by
  have hx : x = 0 := by
    calc x = u * (p : R) * x := by rw [hpu, one_mul]
      _ = u * ((p : R) * x) := by ring
      _ = 0 := by rw [hpx, mul_zero]
  have h0 : (0 : R) ∈ S := by
    obtain ⟨r, hr⟩ := hxS
    rwa [hx, mul_zero] at hr
  refine ⟨hx, h0, ?_⟩
  intro M _ _ m
  exact ⟨⟨0, h0⟩, zero_smul R m⟩

end OMA.X186w6A

open OMA.S_mo_238334 OMA.X186w6A in
theorem OMA.solution : type_of% @OMA.S_mo_238334.main :=
  ⟨fun S j iStar δ h1 h2 l1 l2 => part1 S j iStar δ h1 h2 l1 l2,
    part2, part3, fun p q a b hc x y hpx hqy S hx hy => part4 p q a b hc x y hpx hqy S hx hy,
    fun p u hpu x hpx S hxS => part5 p u hpu x hpx S hxS⟩
