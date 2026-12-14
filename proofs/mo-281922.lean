import OMAStatements.S_mo_281922
import Mathlib
-- Credit: @pankajarm

namespace OMA.X176w2B

open OMA.S_mo_281922

section V
variable {K : Type} [Field K] (v : DiscreteVal K)

lemma val_sq {x : K} (hx : x ≠ 0) : v.val (x * x) = 2 * v.val x := by
  rw [v.val_mul x x hx hx]; ring

lemma val_inv {x : K} (hx : x ≠ 0) : v.val x⁻¹ = - v.val x := by
  have h := v.val_mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, v.val_one] at h
  omega

lemma val_add_ne {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hne : v.val x ≠ v.val y) :
    x + y ≠ 0 ∧ v.val (x + y) = min (v.val x) (v.val y) := by
  have hs : x + y ≠ 0 := by
    intro h
    have : x = -y := by linear_combination h
    rw [this, v.val_neg] at hne
    exact hne rfl
  refine ⟨hs, ?_⟩
  have h1 := v.val_add_ge x y hx hy hs
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h2 := v.val_add_ge (x + y) (-y) hs (neg_ne_zero.mpr hy) (by simpa using hx)
    rw [v.val_neg, show x + y + -y = x by ring] at h2
    omega
  · have h2 := v.val_add_ge (x + y) (-x) hs (neg_ne_zero.mpr hx) (by simpa using hy)
    rw [v.val_neg, show x + y + -x = y by ring] at h2
    omega

lemma dvr_add {x y : K} (hx : InDVR v x) (hy : InDVR v y) : InDVR v (x + y) := by
  by_cases h0x : x = 0
  · rw [h0x, zero_add]; exact hy
  by_cases h0y : y = 0
  · rw [h0y, add_zero]; exact hx
  by_cases hs : x + y = 0
  · exact Or.inl hs
  right
  have := v.val_add_ge x y h0x h0y hs
  rcases hx with hx | hx
  · exact absurd hx h0x
  rcases hy with hy | hy
  · exact absurd hy h0y
  omega

lemma dvr_mul {x y : K} (hx : InDVR v x) (hy : InDVR v y) : InDVR v (x * y) := by
  by_cases h0x : x = 0
  · left; rw [h0x, zero_mul]
  by_cases h0y : y = 0
  · left; rw [h0y, mul_zero]
  right
  rw [v.val_mul x y h0x h0y]
  rcases hx with hx | hx
  · exact absurd hx h0x
  rcases hy with hy | hy
  · exact absurd hy h0y
  omega

lemma val_pow {x : K} (hx : x ≠ 0) (k : ℕ) : v.val (x ^ k) = k * v.val x := by
  induction k with
  | zero => simp [v.val_one]
  | succ k ih =>
    rw [pow_succ, v.val_mul _ _ (pow_ne_zero _ hx) hx, ih]; push_cast; ring

end V

/-- valuation of the norm -/
lemma norm_val {K0 : Type} [Field K0] (v0 : DiscreteVal K0) (x : QuadExt K0)
    (hx : x ≠ (0, 0)) :
    quadNorm v0.pi x ≠ 0 ∧
    ((x.2 = 0 ∧ x.1 ≠ 0 ∧ v0.val (quadNorm v0.pi x) = 2 * v0.val x.1) ∨
     (x.1 = 0 ∧ x.2 ≠ 0 ∧ v0.val (quadNorm v0.pi x) = 2 * v0.val x.2 + 1) ∨
     (x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
       v0.val (quadNorm v0.pi x) = min (2 * v0.val x.1) (2 * v0.val x.2 + 1))) := by
  obtain ⟨a, b⟩ := x
  simp only [quadNorm]
  have hpi := v0.pi_ne_zero
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by rintro rfl; exact hx (by rw [hb])
    subst hb
    simp only [mul_zero, sub_zero]
    exact ⟨mul_ne_zero ha ha, Or.inl ⟨by simp, ha, val_sq v0 ha⟩⟩
  by_cases ha : a = 0
  · subst ha
    have hne : v0.pi * b * b ≠ 0 := mul_ne_zero (mul_ne_zero hpi hb) hb
    have hv : v0.val (0 * 0 - v0.pi * b * b) = 2 * v0.val b + 1 := by
      rw [show (0 : K0) * 0 - v0.pi * b * b = -(v0.pi * (b * b)) by ring, v0.val_neg,
        v0.val_mul _ _ hpi (mul_ne_zero hb hb), val_sq v0 hb, v0.val_pi]; ring
    refine ⟨by rw [show (0 : K0) * 0 - v0.pi * b * b = -(v0.pi * b * b) by ring]; exact neg_ne_zero.mpr hne,
      Or.inr (Or.inl ⟨rfl, hb, hv⟩)⟩
  · have h1 : a * a ≠ 0 := mul_ne_zero ha ha
    have h2 : -(v0.pi * (b * b)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hpi (mul_ne_zero hb hb))
    have hv2 : v0.val (-(v0.pi * (b * b))) = 2 * v0.val b + 1 := by
      rw [v0.val_neg, v0.val_mul _ _ hpi (mul_ne_zero hb hb), val_sq v0 hb, v0.val_pi]; ring
    have hne : v0.val (a * a) ≠ v0.val (-(v0.pi * (b * b))) := by
      rw [hv2, val_sq v0 ha]; omega
    obtain ⟨hs, hval⟩ := val_add_ne v0 h1 h2 hne
    rw [hv2, val_sq v0 ha] at hval
    have e : a * a - v0.pi * b * b = a * a + -(v0.pi * (b * b)) := by ring
    rw [e]
    exact ⟨hs, Or.inr (Or.inr ⟨ha, hb, hval⟩)⟩

lemma norm_ge {K0 : Type} [Field K0] (v0 : DiscreteVal K0) (x : QuadExt K0)
    (hx : x ≠ (0, 0)) (k : ℤ) :
    k ≤ v0.val (quadNorm v0.pi x) ↔
      ((x.1 = 0 ∨ k ≤ 2 * v0.val x.1) ∧ (x.2 = 0 ∨ k ≤ 2 * v0.val x.2 + 1)) := by
  obtain ⟨_, h⟩ := norm_val v0 x hx
  rcases h with ⟨h2, h1, hv⟩ | ⟨h1, h2, hv⟩ | ⟨h1, h2, hv⟩
  · rw [hv]; simp only [h2, h1, true_or, and_true, false_or]
  · rw [hv]; simp only [h2, h1, true_or, true_and, false_or]
  · rw [hv]; simp only [h1, h2, false_or]; omega

lemma ultra_comp {K0 : Type} [Field K0] (v0 : DiscreteVal K0) (a a' : K0) (k : ℤ)
    (h : a = 0 ∨ k ≤ 2 * v0.val a) (h' : a' = 0 ∨ k ≤ 2 * v0.val a') :
    a + a' = 0 ∨ k ≤ 2 * v0.val (a + a') := by
  by_cases ha : a = 0
  · rw [ha, zero_add]; exact h'
  by_cases ha' : a' = 0
  · rw [ha', add_zero]; exact h
  by_cases hs : a + a' = 0
  · exact Or.inl hs
  right
  have := v0.val_add_ge a a' ha ha' hs
  rcases h with h | h
  · exact absurd h ha
  rcases h' with h' | h'
  · exact absurd h' ha'
  omega

lemma ultra_comp1 {K0 : Type} [Field K0] (v0 : DiscreteVal K0) (a a' : K0) (k : ℤ)
    (h : a = 0 ∨ k ≤ 2 * v0.val a + 1) (h' : a' = 0 ∨ k ≤ 2 * v0.val a' + 1) :
    a + a' = 0 ∨ k ≤ 2 * v0.val (a + a') + 1 := by
  have := ultra_comp v0 a a' (k - 1) (by rcases h with h | h; exact Or.inl h; right; omega)
    (by rcases h' with h | h; exact Or.inl h; right; omega)
  rcases this with h | h
  · exact Or.inl h
  · right; omega

lemma part6 (K0 : Type) [Field K0] (v0 : DiscreteVal K0) :
      ramVal v0 quadT = 1 ∧
      ramVal v0 (quadEmbed v0.pi) = 2 ∧
      (∀ x y : QuadExt K0, x ≠ (0, 0) -> y ≠ (0, 0) ->
        ramVal v0 (quadMul v0.pi x y) = ramVal v0 x + ramVal v0 y) ∧
      (∀ x y : QuadExt K0, x ≠ (0, 0) -> y ≠ (0, 0) -> quadAdd x y ≠ (0, 0) ->
        min (ramVal v0 x) (ramVal v0 y) <= ramVal v0 (quadAdd x y)) ∧
      ramVal v0 (quadEmbed v0.pi⁻¹) = -2 := by
  have hpi := v0.pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [ramVal, quadNorm, quadT]
    rw [show (0 : K0) * 0 - v0.pi * 1 * 1 = -v0.pi by ring, v0.val_neg, v0.val_pi]
  · simp only [ramVal, quadNorm, quadEmbed]
    rw [show v0.pi * v0.pi - v0.pi * 0 * 0 = v0.pi * v0.pi by ring, val_sq v0 hpi, v0.val_pi]
    rfl
  · intro x y hx hy
    simp only [ramVal]
    have e : quadNorm v0.pi (quadMul v0.pi x y) = quadNorm v0.pi x * quadNorm v0.pi y := by
      simp only [quadNorm, quadMul]; ring
    rw [e, v0.val_mul _ _ (norm_val v0 x hx).1 (norm_val v0 y hy).1]
  · intro x y hx hy hxy
    simp only [ramVal]
    set k := min (v0.val (quadNorm v0.pi x)) (v0.val (quadNorm v0.pi y))
    have h1 := (norm_ge v0 x hx k).mp (min_le_left _ _)
    have h2 := (norm_ge v0 y hy k).mp (min_le_right _ _)
    rw [norm_ge v0 _ hxy k]
    exact ⟨ultra_comp v0 _ _ k h1.1 h2.1, ultra_comp1 v0 _ _ k h1.2 h2.2⟩
  · simp only [ramVal, quadNorm, quadEmbed]
    rw [show v0.pi⁻¹ * v0.pi⁻¹ - v0.pi * 0 * 0 = v0.pi⁻¹ * v0.pi⁻¹ by ring,
      val_sq v0 (inv_ne_zero hpi), val_inv v0 hpi, v0.val_pi]
    rfl

lemma part2 (K0 : Type) [Field K0] (v0 : DiscreteVal K0) :
      (quadMul v0.pi quadT quadT = quadEmbed v0.pi) ∧
      (∀ x : QuadExt K0, x ≠ (0, 0) ->
        quadNorm v0.pi x ≠ 0 ∧ quadMul v0.pi x (quadInv v0.pi x) = (1, 0)) := by
  refine ⟨?_, fun x hx => ?_⟩
  · simp [quadMul, quadT, quadEmbed]
  · have hn := (norm_val v0 x hx).1
    refine ⟨hn, ?_⟩
    simp only [quadMul, quadInv]
    simp only [quadNorm] at hn ⊢
    ext
    · simp only
      rw [show x.1 * (x.1 / (x.1 * x.1 - v0.pi * x.2 * x.2)) +
          v0.pi * x.2 * (-x.2 / (x.1 * x.1 - v0.pi * x.2 * x.2)) =
          (x.1 * x.1 - v0.pi * x.2 * x.2) / (x.1 * x.1 - v0.pi * x.2 * x.2) by ring,
        div_self hn]
    · simp only
      ring

lemma part1 : ∃ v : DiscreteVal Rat, v.pi = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : padicValRat 3 (3 : ℚ) = 1 := by
    have := padicValRat.self (p := 3) (by norm_num)
    exact_mod_cast this
  exact ⟨⟨padicValRat 3, 3, by norm_num, h3, padicValRat.one, fun x => padicValRat.neg x,
    fun x y hx hy => padicValRat.mul hx hy,
    fun x y hx hy hxy => padicValRat.min_le_padicValRat_add hxy⟩, rfl⟩

section Psi
variable {K0 K : Type} [Field K0] [Field K] {v0 : DiscreteVal K0} {vR : DiscreteVal K}
  {iota : DVRMorphism v0 vR}

lemma dvr0 : InDVR v0 (0 : K0) := Or.inl rfl
lemma dvr1 : InDVR v0 (1 : K0) := Or.inr (by rw [v0.val_one])

lemma psi_zero (psi : CounterexampleHom v0 vR iota) : psi.toFun (0, 0) 0 = 0 := by
  have h := psi.map_add (0, 0) (0, 0) 0 0 dvr0 dvr0
  simp only [quadAdd, add_zero] at h
  have : psi.toFun (0, 0) 0 = 0 := by linear_combination -h
  exact this

lemma psi_split (psi : CounterexampleHom v0 vR iota) (a : QuadExt K0) (r : K0)
    (hr : InDVR v0 r) : psi.toFun a r = psi.toFun a 0 + psi.toFun (0, 0) r := by
  have h := psi.map_add a (0, 0) 0 r dvr0 hr
  have e : quadAdd a (0, 0) = a := by simp [quadAdd]
  rw [e, zero_add] at h
  exact h

/-- the two cases -/
lemma dichotomy (psi : CounterexampleHom v0 vR iota) :
    (∀ a r, InDVR v0 r → psi.toFun a r = iota.toFun r) ∨
    ((∀ a r, InDVR v0 r → psi.toFun a r = psi.toFun a 0) ∧
     psi.toFun (1, 0) 0 = 1 ∧
     (∀ a b, psi.toFun (quadAdd a b) 0 = psi.toFun a 0 + psi.toFun b 0) ∧
     (∀ a b, psi.toFun (quadMul v0.pi a b) 0 = psi.toFun a 0 * psi.toFun b 0) ∧
     (∀ r, InDVR v0 r → psi.toFun (r, 0) 0 = iota.toFun r)) := by
  have hadd : ∀ a b, psi.toFun (quadAdd a b) 0 = psi.toFun a 0 + psi.toFun b 0 := by
    intro a b
    have h := psi.map_add a b 0 0 dvr0 dvr0
    rwa [add_zero] at h
  have hmul : ∀ a b, psi.toFun (quadMul v0.pi a b) 0 = psi.toFun a 0 * psi.toFun b 0 := by
    intro a b
    have h := psi.map_mul a b 0 0 dvr0 dvr0
    rwa [mul_zero] at h
  set e := psi.toFun (1, 0) 0 with he
  have hidem : e * e = e := by
    have h := hmul (1, 0) (1, 0)
    have q : quadMul v0.pi ((1 : K0), (0 : K0)) (1, 0) = (1, 0) := by
      simp [quadMul]
    rw [q] at h
    rw [he]; exact h.symm
  have hsum : e + psi.toFun (0, 0) 1 = 1 := by
    have h := psi.map_add (1, 0) (0, 0) 0 1 dvr0 dvr1
    have q : quadAdd ((1 : K0), (0 : K0)) (0, 0) = (1, 0) := by simp [quadAdd]
    rw [q, zero_add, psi.map_one] at h
    rw [he]; exact h.symm
  have hcompat : ∀ r, InDVR v0 r →
      psi.toFun (r, 0) 0 + psi.toFun (0, 0) r = iota.toFun r := by
    intro r hr
    rw [← psi_split psi (r, 0) r hr]
    exact psi.compat_base r hr
  have he01 : e = 0 ∨ e = 1 := by
    have : e * (e - 1) = 0 := by linear_combination hidem
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination h)
  rcases he01 with h0 | h1
  · left
    have hphi : ∀ a, psi.toFun a 0 = 0 := by
      intro a
      have h := hmul a (1, 0)
      have q : quadMul v0.pi a (1, 0) = a := by
        ext <;> simp [quadMul]
      rw [q, ← he, h0, mul_zero] at h
      exact h
    intro a r hr
    rw [psi_split psi a r hr, hphi, ← hcompat r hr, hphi, zero_add]
  · right
    have he2 : psi.toFun (0, 0) 1 = 0 := by linear_combination hsum - h1
    have hsecond : ∀ r, InDVR v0 r → psi.toFun (0, 0) r = 0 := by
      intro r hr
      have h := psi.map_mul (0, 0) (0, 0) 1 r dvr1 hr
      have q : quadMul v0.pi ((0 : K0), (0 : K0)) (0, 0) = (0, 0) := by simp [quadMul]
      rw [q, one_mul, he2, zero_mul] at h
      exact h
    refine ⟨fun a r hr => ?_, h1, hadd, hmul, fun r hr => ?_⟩
    · rw [psi_split psi a r hr, hsecond r hr, add_zero]
    · rw [← hcompat r hr, hsecond r hr, add_zero]

lemma decomp_t (a : QuadExt K0) :
    a = quadAdd (a.1, 0) (quadMul v0.pi (a.2, 0) quadT) := by
  ext <;> simp [quadAdd, quadMul, quadT]

lemma tsq : quadMul v0.pi (quadT : QuadExt K0) quadT = (v0.pi, 0) := by
  simp [quadMul, quadT]

/-- in the second case, alpha is a unit-like element -/
lemma alpha_ne (psi : CounterexampleHom v0 vR iota)
    (hmul : ∀ a b, psi.toFun (quadMul v0.pi a b) 0 = psi.toFun a 0 * psi.toFun b 0)
    (h1 : psi.toFun (1, 0) 0 = 1) : psi.toFun quadT 0 ≠ 0 := by
  intro h
  have q : quadMul v0.pi (quadT : QuadExt K0) (0, v0.pi⁻¹) = (1, 0) := by
    ext <;> simp [quadMul, quadT, v0.pi_ne_zero]
  have := hmul quadT (0, v0.pi⁻¹)
  rw [q, h1, h, zero_mul] at this
  exact one_ne_zero this

lemma iota_pow (k : ℕ) : iota.toFun (v0.pi ^ k) = (iota.toFun v0.pi) ^ k := by
  have hpi : InDVR v0 v0.pi := Or.inr (by rw [v0.val_pi]; norm_num)
  induction k with
  | zero => simp [iota.map_one]
  | succ k ih =>
    have hk : InDVR v0 (v0.pi ^ k) := by
      right; rw [val_pow v0 v0.pi_ne_zero, v0.val_pi]; positivity
    rw [pow_succ, iota.map_mul _ _ hk hpi, ih, pow_succ]

end Psi

theorem part3 (K0 K : Type) [Field K0] [Field K] (v0 : DiscreteVal K0) (vR : DiscreteVal K)
      (iota : DVRMorphism v0 vR) (psi : CounterexampleHom v0 vR iota) :
      iota.toFun v0.pi ≠ 0 -> vR.val (iota.toFun v0.pi) = 0 ->
      LiftsToDVR psi := by
  intro hne hval a r hr
  rcases dichotomy psi with h | ⟨hdrop, h1, hadd, hmul, hemb⟩
  · rw [h a r hr]; exact iota.maps_to_dvr r hr
  · rw [hdrop a r hr]
    set α := psi.toFun quadT 0 with hα
    have hαne := alpha_ne psi hmul h1
    have hαsq : α * α = iota.toFun v0.pi := by
      rw [hα, ← hmul, tsq, hemb _ (Or.inr (by rw [v0.val_pi]; norm_num))]
    have hαval : vR.val α = 0 := by
      have := val_sq vR hαne
      rw [hαsq, hval] at this
      rw [hα]; omega
    have hαdvr : InDVR vR α := Or.inr (by rw [hαval])
    -- embedded constants
    have hc : ∀ c : K0, InDVR vR (psi.toFun (c, 0) 0) := by
      intro c
      by_cases hc0 : c = 0
      · rw [hc0]; exact Or.inl (psi_zero psi)
      by_cases hcv : 0 ≤ v0.val c
      · rw [hemb c (Or.inr hcv)]; exact iota.maps_to_dvr c (Or.inr hcv)
      · push Not at hcv
        set k : ℕ := (-v0.val c).toNat with hk
        have hkk : (k : ℤ) = -v0.val c := by rw [hk]; omega
        set u := c * v0.pi ^ k with hu
        have hpk : v0.pi ^ k ≠ 0 := pow_ne_zero _ v0.pi_ne_zero
        have huv : v0.val u = 0 := by
          rw [hu, v0.val_mul _ _ hc0 hpk, val_pow v0 v0.pi_ne_zero, v0.val_pi, hkk]; ring
        have hpkd : InDVR v0 (v0.pi ^ k) := by
          right; rw [val_pow v0 v0.pi_ne_zero, v0.val_pi]; positivity
        have hprod : psi.toFun (c, 0) 0 * iota.toFun (v0.pi ^ k) = iota.toFun u := by
          rw [← hemb _ hpkd, ← hmul, ← hemb u (Or.inr (by rw [huv]))]
          congr 1
          ext <;> simp [quadMul, hu]
        rw [iota_pow] at hprod
        have hipk : iota.toFun v0.pi ^ k ≠ 0 := pow_ne_zero _ hne
        have hipkv : vR.val (iota.toFun v0.pi ^ k) = 0 := by
          rw [val_pow vR hne, hval]; ring
        by_cases hz : psi.toFun (c, 0) 0 = 0
        · exact Or.inl hz
        right
        have hiu := iota.maps_to_dvr u (Or.inr (by rw [huv]))
        have hune : iota.toFun u ≠ 0 := by rw [← hprod]; exact mul_ne_zero hz hipk
        rcases hiu with hiu | hiu
        · exact absurd hiu hune
        have := vR.val_mul _ _ hz hipk
        rw [hprod, hipkv] at this
        omega
    rw [decomp_t (v0 := v0) a, hadd, hmul, ← hα]
    exact dvr_add vR (hc _) (dvr_mul vR (hc _) hαdvr)

theorem part4 (K0 K : Type) [Field K0] [Field K] (v0 : DiscreteVal K0) (vR : DiscreteVal K)
      (iota : DVRMorphism v0 vR) (psi : CounterexampleHom v0 vR iota) :
      iota.toFun v0.pi = 0 ->
      (∀ (a : QuadExt K0) (r : K0), InDVR v0 r -> psi.toFun a r = iota.toFun r) ∧
      LiftsToDVR psi := by
  intro h0
  rcases dichotomy psi with h | ⟨_, h1, _, hmul, hemb⟩
  · exact ⟨h, fun a r hr => by rw [h a r hr]; exact iota.maps_to_dvr r hr⟩
  · exfalso
    have hαne := alpha_ne psi hmul h1
    have hαsq : psi.toFun quadT 0 * psi.toFun quadT 0 = iota.toFun v0.pi := by
      rw [← hmul, tsq, hemb _ (Or.inr (by rw [v0.val_pi]; norm_num))]
    rw [h0] at hαsq
    exact hαne (mul_self_eq_zero.mp hαsq)

theorem part5 (K0 K : Type) [Field K0] [Field K] (v0 : DiscreteVal K0) (vR : DiscreteVal K)
      (iota : DVRMorphism v0 vR) (psi : CounterexampleHom v0 vR iota) :
      iota.toFun v0.pi ≠ 0 -> vR.val (iota.toFun v0.pi) = 1 ->
      (∀ (a : QuadExt K0) (r : K0), InDVR v0 r -> psi.toFun a r = iota.toFun r) ∧
      LiftsToDVR psi := by
  intro _ h1v
  rcases dichotomy psi with h | ⟨_, h1, _, hmul, hemb⟩
  · exact ⟨h, fun a r hr => by rw [h a r hr]; exact iota.maps_to_dvr r hr⟩
  · exfalso
    have hαne := alpha_ne psi hmul h1
    have hαsq : psi.toFun quadT 0 * psi.toFun quadT 0 = iota.toFun v0.pi := by
      rw [← hmul, tsq, hemb _ (Or.inr (by rw [v0.val_pi]; norm_num))]
    have := val_sq vR hαne
    rw [hαsq, h1v] at this
    omega

end OMA.X176w2B

theorem OMA.solution : type_of% @OMA.S_mo_281922.main :=
  ⟨OMA.X176w2B.part1, OMA.X176w2B.part2, OMA.X176w2B.part3, OMA.X176w2B.part4,
    OMA.X176w2B.part5, OMA.X176w2B.part6⟩
