-- Upstream: statements/mo-499836.lean (declaration OMA.S_mo_499836.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_499836
import Mathlib

namespace OMA.S_mo_499836

theorem r1 : ∀ N n : ℕ, 1 ≤ N → 1 ≤ n →
    ∀ q : ℚ, q ^ n = 1 → (q = 1 ∨ q = -1) ∧ isSUnit N q := by
  intro N n _ hn q hq
  have ha : |q| ^ n = 1 := by rw [pow_abs, hq, abs_one]
  have ha1 : |q| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg q) (by omega)).1 ha
  have hq1 : q = 1 ∨ q = -1 := abs_eq (zero_le_one) |>.1 ha1
  refine ⟨hq1, ?_⟩
  rcases hq1 with rfl | rfl <;> exact ⟨by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩

theorem cube1 (t : ℚ) (h : t ^ 3 = 1) : t = 1 := by
  have h' : (t - 1) * (t ^ 2 + t + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h | h
  · linarith
  · exfalso
    nlinarith [sq_nonneg (t + 1 / 2)]

theorem e3 (a b : ℚ) : eisPow (a, b) 3 = (a ^ 3 - 3 * a * b ^ 2 + b ^ 3, 3 * a ^ 2 * b - 3 * a * b ^ 2) := by
  simp only [eisPow, eisMul]
  ext <;> ring

theorem emb_inj {y z : ℤ × ℤ} (h : eisEmbed y = eisEmbed z) : y = z := by
  obtain ⟨y1, y2⟩ := y
  obtain ⟨z1, z2⟩ := z
  simp only [eisEmbed, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : y1 = z1 := by exact_mod_cast h1
  have h2' : y2 = z2 := by exact_mod_cast h2
  rw [h1', h2']

theorem r2a : ∀ z : ℤ × ℤ, isEisIntUnit z → eisNorm (eisEmbed z) = 1 := by
  rintro ⟨z1, z2⟩ ⟨⟨w1, w2⟩, hw⟩
  simp only [eisIntMul, Prod.mk.injEq] at hw
  obtain ⟨h1, h2⟩ := hw
  have hn : (z1 ^ 2 - z1 * z2 + z2 ^ 2) * (w1 ^ 2 - w1 * w2 + w2 ^ 2) = 1 := by
    have e : (z1 ^ 2 - z1 * z2 + z2 ^ 2) * (w1 ^ 2 - w1 * w2 + w2 ^ 2) =
        (z1 * w1 - z2 * w2) ^ 2 - (z1 * w1 - z2 * w2) * (z1 * w2 + z2 * w1 - z2 * w2) +
          (z1 * w2 + z2 * w1 - z2 * w2) ^ 2 := by ring
    rw [e, h1, h2]
    ring
  have hnz : 0 ≤ z1 ^ 2 - z1 * z2 + z2 ^ 2 := by
    nlinarith [sq_nonneg (z1 - z2), sq_nonneg z1, sq_nonneg z2]
  have h3 : z1 ^ 2 - z1 * z2 + z2 ^ 2 = 1 := Int.eq_one_of_mul_eq_one_right hnz hn
  simp only [eisNorm, eisEmbed]
  exact_mod_cast h3

theorem r2c : ¬ isEisIntUnit (3, 0) := by
  rintro ⟨⟨w1, w2⟩, hw⟩
  simp only [eisIntMul, Prod.mk.injEq] at hw
  omega

theorem r2d : ∀ x : ℚ × ℚ, eisPow x 3 = (1, 0) ↔
    x = (1, 0) ∨ x = (0, 1) ∨ x = (-1, -1) := by
  rintro ⟨a, b⟩
  rw [e3]
  constructor
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hm : a * b * (a - b) = 0 := by linear_combination h2 / 3
    rcases mul_eq_zero.1 hm with h | h
    · rcases mul_eq_zero.1 h with ha | hb
      · subst ha
        right; left
        rw [cube1 b (by linear_combination h1)]
      · subst hb
        left
        rw [cube1 a (by linear_combination h1)]
    · have hab : b = a := by linarith
      subst hab
      right; right
      have : -b = 1 := cube1 (-b) (by linear_combination h1)
      have hb : b = -1 := by linarith
      rw [hb]
  · rintro (h | h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> norm_num

theorem r2e : ∀ x : ℚ × ℚ, eisPow x 3 = (1, 0) →
    ∃! z : ℤ × ℤ, isEisIntUnit z ∧ eisEmbed z = x := by
  intro x hx
  rcases (r2d x).1 hx with rfl | rfl | rfl
  · refine ⟨(1, 0), ⟨⟨(1, 0), by norm_num [eisIntMul]⟩, by norm_num [eisEmbed]⟩, fun y hy => emb_inj ?_⟩
    rw [hy.2]; norm_num [eisEmbed]
  · refine ⟨(0, 1), ⟨⟨(-1, -1), by norm_num [eisIntMul]⟩, by norm_num [eisEmbed]⟩, fun y hy => emb_inj ?_⟩
    rw [hy.2]; norm_num [eisEmbed]
  · refine ⟨(-1, -1), ⟨⟨(0, 1), by norm_num [eisIntMul]⟩, by norm_num [eisEmbed]⟩, fun y hy => emb_inj ?_⟩
    rw [hy.2]; norm_num [eisEmbed]

theorem itm {M A : Type} (zeroM : M) (addM : M → M → M) (oneA : A) (mulA : A → A → A)
    (ψ : M → A) (h : isAddToMulHom addM mulA ψ) (h0 : ψ zeroM = oneA) :
    ∀ (n : ℕ) (x : M), iterMul oneA mulA n (ψ x) = ψ (iterAdd zeroM addM n x) := by
  intro n x
  induction n with
  | zero => simp [iterMul, iterAdd, h0]
  | succ n ih => simp only [iterMul, iterAdd, h x, ih]

theorem r3 :     (∀ {G M A R : Type}
      (invG : G → G) (actM : G → M → M) (actA : G → A → A) (actR : G → R → R)
      (zeroM : M) (addM : M → M → M)
      (oneA : A) (mulA : A → A → A)
      (oneR : R) (mulR : R → R → R)
      (ι : R → A) (n : ℕ),
      (∀ g x, actM g (actM (invG g) x) = x) →
      (∀ g x, actM (invG g) (actM g x) = x) →
      (ι oneR = oneA) →
      (∀ r₁ r₂, ι (mulR r₁ r₂) = mulA (ι r₁) (ι r₂)) →
      (∀ r₁ r₂, ι r₁ = ι r₂ → r₁ = r₂) →
      (∀ g r, ι (actR g r) = actA g (ι r)) →
      (∀ x, iterAdd zeroM addM n x = zeroM) →
      (∀ a : A, iterMul oneA mulA n a = oneA → ∃ r : R, ι r = a) →
      ((∀ φ₁ φ₂ : M → R, (∀ x, ι (φ₁ x) = ι (φ₂ x)) → φ₁ = φ₂) ∧
       (∀ φ : M → R,
         isAddToMulHom addM mulR φ → isGEquivariant actM actR φ →
         isAddToMulHom addM mulA (fun x => ι (φ x)) ∧
         isCartierGInvariant invG actM actA (fun x => ι (φ x))) ∧
       (∀ ψ : M → A,
         isAddToMulHom addM mulA ψ → ψ zeroM = oneA →
         isCartierGInvariant invG actM actA ψ →
         ∃ φ : M → R,
           isAddToMulHom addM mulR φ ∧
           isGEquivariant actM actR φ ∧
           (∀ x, ι (φ x) = ψ x)))) := by
  intro G M A R invG actM actA actR zeroM addM oneA mulA oneR mulR ι n H1 H2 hone hmul hinj hact htor hlift
  refine ⟨fun φ₁ φ₂ h => funext fun x => hinj _ _ (h x), fun φ hφ he => ⟨?_, ?_⟩, fun ψ hψ h0 hc => ?_⟩
  · intro x y
    simp only [hφ x y, hmul]
  · intro g x
    show actA g (ι (φ (actM (invG g) x))) = ι (φ x)
    rw [← hact, ← he, H1]
  · have hex : ∀ x, ∃ r : R, ι r = ψ x := fun x =>
      hlift (ψ x) (by rw [itm zeroM addM oneA mulA ψ hψ h0, htor, h0])
    choose φ hφ using hex
    refine ⟨φ, fun x y => hinj _ _ ?_, fun g x => hinj _ _ ?_, hφ⟩
    · rw [hmul, hφ, hφ, hφ, hψ]
    · rw [hact, hφ, hφ, ← hc g (actM g x), H2]

theorem r4 : ∀ p : ℕ, 2 ≤ p →
    (∀ u v : ℤ, (p : ℤ) ∣ u * v → (p : ℤ) ∣ u ∨ (p : ℤ) ∣ v) →
    ∀ x : ℤ,
    (p : ℤ) ∣ (x ^ p - 1) - (x - 1) ^ p →
    (p : ℤ) ∣ x ^ p - 1 →
    (p : ℤ) ∣ x - 1 := by
  intro p hp hpr x h1 h2
  have h3 : (p : ℤ) ∣ (x - 1) ^ p := by
    have e : (x - 1) ^ p = (x ^ p - 1) - ((x ^ p - 1) - (x - 1) ^ p) := by ring
    rw [e]
    exact dvd_sub h2 h1
  have key : ∀ n : ℕ, (p : ℤ) ∣ (x - 1) ^ (n + 1) → (p : ℤ) ∣ x - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro h
      rw [pow_succ] at h
      rcases hpr _ _ h with h | h
      · exact ih h
      · exact h
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  exact key m h3

end OMA.S_mo_499836

open OMA.S_mo_499836 in
theorem OMA.solution : type_of% @OMA.S_mo_499836.main :=
  ⟨r1, ⟨r2a, by norm_num [eisNorm, eisEmbed], r2c, r2d, r2e⟩, r3, ⟨r4, by decide, by decide⟩⟩
