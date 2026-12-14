import OMAStatements.S_mo_29478
import Mathlib

namespace OMA.W238b

open OMA.S_mo_29478

noncomputable def sfG {K : Type} [Field K] (b : ℕ → K) (m : ℕ) : K :=
  ∏ t ∈ Finset.range m, b (t + 1)

noncomputable def aG {K : Type} [Field K] (b : ℕ → K) (n k i : ℕ) : K :=
  sfG b (i + k - 2) * sfG b (n - i + k - 2) / (sfG b (k - 2) * sfG b (n + k - 2))

noncomputable def tG {K : Type} [Field K] (b : ℕ → K) (n k j : ℕ) : K :=
  1 - b (k - 1) * b (n + k - 1) / (b (j + k - 1) * b (n - j + k - 1))

noncomputable def factorG {K : Type} [Field K] {n : ℕ} (x : Idx n → K) (t : Factor n) : K :=
  if t.1 then 1 + x t.2.1 * (t.2.2.map x).prod else 1 - x t.2.1 * (t.2.2.map x).prod

noncomputable def outerProdG {K : Type} [Field K] {n : ℕ} (x : Idx n → K) (L : List (Factor n)) :
    K := (L.map (factorG x)).prod

theorem outerProd_eq {n : ℕ} (x : Idx n → ℝ) (L : List (Factor n)) :
    outerProd x L = outerProdG x L := by
  unfold outerProd outerProdG
  congr 1

theorem map_sfG {K K' : Type} [Field K] [Field K'] (τ : K →+* K') (b : ℕ → K) (m : ℕ) :
    τ (sfG b m) = sfG (fun r => τ (b r)) m := by
  simp [sfG, map_prod]

theorem map_aG {K K' : Type} [Field K] [Field K'] (τ : K →+* K') (b : ℕ → K) (n k i : ℕ) :
    τ (aG b n k i) = aG (fun r => τ (b r)) n k i := by
  simp only [aG, map_div₀, map_mul, map_sfG]

theorem map_tG {K K' : Type} [Field K] [Field K'] (τ : K →+* K') (b : ℕ → K) (n k i : ℕ) :
    τ (tG b n k i) = tG (fun r => τ (b r)) n k i := by
  simp only [tG, map_sub, map_one, map_div₀, map_mul]

theorem map_listprod {K K' : Type} [Field K] [Field K'] (τ : K →+* K') {n : ℕ}
    (x : Idx n → K) (l : List (Idx n)) :
    τ ((l.map x).prod) = (l.map (fun i => τ (x i))).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.prod_cons, map_mul, ih]

theorem map_outerProdG {K K' : Type} [Field K] [Field K'] (τ : K →+* K') {n : ℕ}
    (x : Idx n → K) (L : List (Factor n)) :
    τ (outerProdG x L) = outerProdG (fun i => τ (x i)) L := by
  unfold outerProdG
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih]
    congr 1
    unfold factorG
    split_ifs <;> simp [map_listprod]

theorem sfG_smul {K : Type} [Field K] (c : K) (y : ℕ → K) (m : ℕ) :
    sfG (fun r => c * y r) m = c ^ m * sfG y m := by
  simp [sfG, Finset.prod_mul_distrib, Finset.prod_const]

theorem aG_smul {K : Type} [Field K] (c : K) (hc : c ≠ 0) (y : ℕ → K) (n k i : ℕ)
    (h1 : 1 ≤ i) (h2 : i < n) (hk : 2 ≤ k) :
    aG (fun r => c * y r) n k i = aG y n k i := by
  simp only [aG, sfG_smul]
  have e : c ^ (i + k - 2) * c ^ (n - i + k - 2) = c ^ (k - 2) * c ^ (n + k - 2) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [mul_mul_mul_comm, mul_mul_mul_comm (c ^ (k - 2)), e, mul_div_mul_left]
  exact mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hc)

theorem tG_smul {K : Type} [Field K] (c : K) (hc : c ≠ 0) (y : ℕ → K) (n k i : ℕ) :
    tG (fun r => c * y r) n k i = tG y n k i := by
  simp only [tG]
  have e : ∀ p q r s : K, (c * p) * (c * q) / ((c * r) * (c * s)) = p * q / (r * s) := by
    intro p q r s
    rw [show (c * p) * (c * q) = (c * c) * (p * q) by ring,
      show (c * r) * (c * s) = (c * c) * (r * s) by ring, mul_div_mul_left _ _ (mul_ne_zero hc hc)]
  rw [e]

theorem listprod_abs_le {n : ℕ} (x : Idx n → ℝ) (hx : ∀ i, |x i| < 1) (l : List (Idx n)) :
    |(l.map x).prod| ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul]
    have := hx a
    have h0 := abs_nonneg (x a)
    have h1 := abs_nonneg (l.map x).prod
    nlinarith

theorem outerProdG_pos {n : ℕ} (x : Idx n → ℝ) (hx : ∀ i, |x i| < 1) (L : List (Factor n)) :
    0 < outerProdG x L := by
  unfold outerProdG
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_pos ?_ ih
    have hp : |x t.2.1 * (t.2.2.map x).prod| < 1 := by
      rw [abs_mul]
      have := hx t.2.1
      have h1 := listprod_abs_le x hx t.2.2
      have h0 := abs_nonneg (x t.2.1)
      have h2 := abs_nonneg (t.2.2.map x).prod
      nlinarith
    rw [abs_lt] at hp
    unfold factorG
    split_ifs <;> linarith

noncomputable abbrev Lf := CyclotomicField 26 ℚ

instance instNZ26 : NeZero ((26 : ℕ) : ℚ) := ⟨by norm_num⟩

instance instCyc26 : IsCyclotomicExtension {26} ℚ Lf := CyclotomicField.isCyclotomicExtension 26 ℚ

noncomputable def zL : Lf := IsCyclotomicExtension.zeta 26 ℚ Lf

noncomputable def wL (m : ℕ) : Lf := zL⁻¹ ^ m - zL ^ m

theorem exists_emb (i : ℕ) (hi : i.Coprime 26) : ∃ τ : Lf →+* ℂ,
    τ zL = Complex.exp (2 * Real.pi * Complex.I * (i / 26)) := by
  have hz : IsPrimitiveRoot zL 26 := IsCyclotomicExtension.zeta_spec 26 ℚ Lf
  have hirr : Irreducible (Polynomial.cyclotomic 26 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by norm_num)
  have hp := Complex.isPrimitiveRoot_exp_of_coprime i 26 (by norm_num) hi
  have hmem : Complex.exp (2 * Real.pi * Complex.I * (i / 26)) ∈ primitiveRoots 26 ℂ := by
    rw [mem_primitiveRoots (by norm_num)]; exact_mod_cast hp
  let e := hz.embeddingsEquivPrimitiveRoots ℂ hirr
  refine ⟨(e.symm ⟨_, hmem⟩ : Lf →ₐ[ℚ] ℂ).toRingHom, ?_⟩
  have := hz.embeddingsEquivPrimitiveRoots_apply_coe ℂ hirr (e.symm ⟨_, hmem⟩)
  have h2 := congrArg Subtype.val ((hz.embeddingsEquivPrimitiveRoots ℂ hirr).apply_symm_apply
    ⟨_, hmem⟩)
  exact this.symm.trans h2

theorem emb_wL (i : ℕ) (τ : Lf →+* ℂ)
    (hτ : τ zL = Complex.exp (2 * Real.pi * Complex.I * (i / 26))) (m : ℕ) :
    τ (wL m) = (-2 * Complex.I) * ((Real.sin (2 * Real.pi * (i / 26) * m) : ℝ) : ℂ) := by
  rw [wL, map_sub, map_pow, map_pow, map_inv₀, hτ, ← Complex.exp_neg, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, Complex.ofReal_sin, Complex.sin]
  push_cast
  have e1 : (m : ℂ) * -(2 * Real.pi * Complex.I * (i / 26)) =
      -(2 * Real.pi * (i / 26) * m) * Complex.I := by ring
  have e2 : (m : ℂ) * (2 * Real.pi * Complex.I * (i / 26)) =
      (2 * Real.pi * (i / 26) * m) * Complex.I := by ring
  rw [e1, e2]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (Complex.exp (-(2 * ↑Real.pi * (↑i / 26) * ↑m) * Complex.I) -
    Complex.exp (2 * ↑Real.pi * (↑i / 26) * ↑m * Complex.I)) * hI

theorem transfer (i : ℕ) (τ : Lf →+* ℂ)
    (hτ : τ zL = Complex.exp (2 * Real.pi * Complex.I * (i / 26))) :
    (∀ j : Idx 4, τ (aG wL 4 3 j.val) =
      ((aG (fun m : ℕ => Real.sin (2 * Real.pi * (i / 26) * m)) 4 3 j.val : ℝ) : ℂ)) ∧
    τ (tG wL 4 3 1) = ((tG (fun m : ℕ => Real.sin (2 * Real.pi * (i / 26) * m)) 4 3 1 : ℝ) : ℂ) := by
  have hc : (-2 * Complex.I) ≠ 0 := by simp
  constructor
  · intro j
    rw [map_aG]
    simp only [emb_wL i τ hτ]
    rw [aG_smul _ hc _ _ _ _ j.2.1 j.2.2 (by norm_num)]
    have := map_aG Complex.ofRealHom (fun m : ℕ => Real.sin (2 * Real.pi * (i / 26) * m)) 4 3 j.val
    simpa using this.symm
  · rw [map_tG]
    simp only [emb_wL i τ hτ]
    rw [tG_smul _ hc]
    have := map_tG Complex.ofRealHom (fun m : ℕ => Real.sin (2 * Real.pi * (i / 26) * m)) 4 3 1
    simpa using this.symm

theorem conj_facts :
    (∀ j : Idx 4, |aG (fun m : ℕ => Real.sin (2 * Real.pi * ((9 : ℕ) / 26) * m)) 4 3 j.val| < 1) ∧
    tG (fun m : ℕ => Real.sin (2 * Real.pi * ((9 : ℕ) / 26) * m)) 4 3 1 < 0 := by
  set θ := Real.pi / 13 with hθ
  have hpi := Real.pi_pos
  have S : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → 0 < Real.sin (k * θ) := fun k h1 h2 => by
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hθ]; have : (1 : ℝ) ≤ k := by exact_mod_cast h1
      positivity
    · rw [hθ]; have : (k : ℝ) ≤ 12 := by exact_mod_cast h2
      nlinarith
  have s1 := S 1 (by norm_num) (by norm_num)
  have s2 := S 2 (by norm_num) (by norm_num)
  have s3 := S 3 (by norm_num) (by norm_num)
  have s4 := S 4 (by norm_num) (by norm_num)
  have s5 := S 5 (by norm_num) (by norm_num)
  have s6 := S 6 (by norm_num) (by norm_num)
  push_cast at s1 s2 s3 s4 s5 s6
  have m13 : Real.sin (1 * θ) < Real.sin (3 * θ) := by
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> rw [hθ] <;> nlinarith
  have m56 : Real.sin (5 * θ) < Real.sin (6 * θ) := by
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> rw [hθ] <;> nlinarith
  have h2 : Real.sin (2 * θ) = 2 * Real.sin (1 * θ) * Real.cos (1 * θ) := by
    rw [one_mul, Real.sin_two_mul]
  have h6 : Real.sin (6 * θ) = Real.sin (5 * θ) * Real.cos (1 * θ) +
      Real.cos (5 * θ) * Real.sin (1 * θ) := by
    rw [← Real.sin_add]; ring_nf
  have h4 : Real.sin (4 * θ) = Real.sin (5 * θ) * Real.cos (1 * θ) -
      Real.cos (5 * θ) * Real.sin (1 * θ) := by
    rw [← Real.sin_sub]; ring_nf
  set f : ℕ → ℝ := fun m : ℕ => Real.sin (2 * Real.pi * ((9 : ℕ) / 26) * m) with hf
  have f1 : f 1 = Real.sin (4 * θ) := by
    show Real.sin (2 * Real.pi * ((9 : ℕ) / 26) * ((1 : ℕ) : ℝ)) = _
    rw [show 2 * Real.pi * ((9 : ℕ) / 26) * ((1 : ℕ) : ℝ) = Real.pi - 4 * θ by
      rw [hθ]; push_cast; ring]
    exact Real.sin_pi_sub _
  have f2 : f 2 = -Real.sin (5 * θ) := by
    show Real.sin (2 * Real.pi * ((9 : ℕ) / 26) * ((2 : ℕ) : ℝ)) = _
    rw [show 2 * Real.pi * ((9 : ℕ) / 26) * ((2 : ℕ) : ℝ) = 5 * θ + Real.pi by
      rw [hθ]; push_cast; ring]
    exact Real.sin_add_pi _
  have f3 : f 3 = Real.sin (1 * θ) := by
    show Real.sin (2 * Real.pi * ((9 : ℕ) / 26) * ((3 : ℕ) : ℝ)) = _
    rw [show 2 * Real.pi * ((9 : ℕ) / 26) * ((3 : ℕ) : ℝ) = 1 * θ + 2 * Real.pi by
      rw [hθ]; push_cast; ring]
    exact Real.sin_add_two_pi _
  have f4 : f 4 = Real.sin (3 * θ) := by
    show Real.sin (2 * Real.pi * ((9 : ℕ) / 26) * ((4 : ℕ) : ℝ)) = _
    rw [show 2 * Real.pi * ((9 : ℕ) / 26) * ((4 : ℕ) : ℝ) = (Real.pi - 3 * θ) + 2 * Real.pi by
      rw [hθ]; push_cast; ring]
    rw [Real.sin_add_two_pi, Real.sin_pi_sub]
  have f5 : f 5 = -Real.sin (6 * θ) := by
    show Real.sin (2 * Real.pi * ((9 : ℕ) / 26) * ((5 : ℕ) : ℝ)) = _
    rw [show 2 * Real.pi * ((9 : ℕ) / 26) * ((5 : ℕ) : ℝ) = (6 * θ + Real.pi) + 2 * Real.pi by
      rw [hθ]; push_cast; ring]
    rw [Real.sin_add_two_pi, Real.sin_add_pi]
  have f6 : f 6 = Real.sin (2 * θ) := by
    show Real.sin (2 * Real.pi * ((9 : ℕ) / 26) * ((6 : ℕ) : ℝ)) = _
    rw [show 2 * Real.pi * ((9 : ℕ) / 26) * ((6 : ℕ) : ℝ) = (2 * θ + 2 * Real.pi) + 2 * Real.pi by
      rw [hθ]; push_cast; ring]
    rw [Real.sin_add_two_pi, Real.sin_add_two_pi]
  have a1 : aG f 4 3 1 = Real.sin (5 * θ) / Real.sin (6 * θ) := by
    simp only [aG, sfG, Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceAdd,
      Nat.reduceSub, one_mul]
    rw [f1, f2, f3, f4, f5, div_eq_div_iff (by
      have : 0 < Real.sin (4 * θ) * (Real.sin (4 * θ) * Real.sin (5 * θ) * Real.sin (1 * θ) *
        Real.sin (3 * θ) * Real.sin (6 * θ)) := by positivity
      intro h0; apply this.ne'; linear_combination h0) s6.ne']
    ring_nf
  have a3 : aG f 4 3 3 = Real.sin (5 * θ) / Real.sin (6 * θ) := by
    simp only [aG, sfG, Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceAdd,
      Nat.reduceSub, one_mul]
    rw [f1, f2, f3, f4, f5, div_eq_div_iff (by
      have : 0 < Real.sin (4 * θ) * (Real.sin (4 * θ) * Real.sin (5 * θ) * Real.sin (1 * θ) *
        Real.sin (3 * θ) * Real.sin (6 * θ)) := by positivity
      intro h0; apply this.ne'; linear_combination h0) s6.ne']
    ring_nf
  have a2 : aG f 4 3 2 =
      Real.sin (5 * θ) * Real.sin (1 * θ) / (Real.sin (3 * θ) * Real.sin (6 * θ)) := by
    simp only [aG, sfG, Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceAdd,
      Nat.reduceSub, one_mul]
    rw [f1, f2, f3, f4, f5, div_eq_div_iff (by
      have : 0 < Real.sin (4 * θ) * (Real.sin (4 * θ) * Real.sin (5 * θ) * Real.sin (1 * θ) *
        Real.sin (3 * θ) * Real.sin (6 * θ)) := by positivity
      intro h0; apply this.ne'; linear_combination h0) (by positivity)]
    ring_nf
  have t1 : tG f 4 3 1 =
      1 - Real.sin (5 * θ) * Real.sin (2 * θ) / (Real.sin (1 * θ) * Real.sin (6 * θ)) := by
    simp only [tG, Nat.reduceAdd, Nat.reduceSub]
    rw [f2, f3, f5, f6]
    congr 1
    rw [div_eq_div_iff (by
      have : 0 < Real.sin (1 * θ) * Real.sin (6 * θ) := by positivity
      intro h0; apply this.ne'; linear_combination -h0) (by positivity)]
    ring_nf
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj1, hj2⟩
    simp only
    interval_cases j
    · rw [a1, abs_lt]; constructor
      · have : 0 < Real.sin (5 * θ) / Real.sin (6 * θ) := by positivity
        linarith
      · rw [div_lt_one s6]; exact m56
    · rw [a2, abs_lt]; constructor
      · have : 0 < Real.sin (5 * θ) * Real.sin (1 * θ) / (Real.sin (3 * θ) * Real.sin (6 * θ)) := by
          positivity
        linarith
      · rw [div_lt_one (by positivity)]
        nlinarith
    · rw [a3, abs_lt]; constructor
      · have : 0 < Real.sin (5 * θ) / Real.sin (6 * θ) := by positivity
        linarith
      · rw [div_lt_one s6]; exact m56
  · rw [t1, sub_neg, one_lt_div (by positivity)]
    have key : Real.sin (5 * θ) * Real.sin (2 * θ) - Real.sin (1 * θ) * Real.sin (6 * θ) =
        Real.sin (1 * θ) * Real.sin (4 * θ) := by
      rw [h2, h6, h4]; ring
    nlinarith

end OMA.W238b

open OMA.W238b in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29478.main) := by
  intro h
  have h' := h 4 3 (by norm_num) (by norm_num) ⟨1, by norm_num⟩
  dsimp only at h'
  obtain ⟨P, Q, hQ, hPQ⟩ := h'
  simp only [OMA.W238b.outerProd_eq] at hPQ hQ
  have hb : OMA.S_mo_29478.bracket 4 3 =
      fun m : ℕ => Real.sin (2 * Real.pi * ((1 : ℕ) / 26) * m) := by
    funext m; unfold OMA.S_mo_29478.bracket; congr 1; push_cast; ring_nf
  have e0 : outerProdG (fun i : OMA.S_mo_29478.Idx 4 =>
        aG (fun m : ℕ => Real.sin (2 * Real.pi * ((1 : ℕ) / 26) * m)) 4 3 i.val) P =
      tG (fun m : ℕ => Real.sin (2 * Real.pi * ((1 : ℕ) / 26) * m)) 4 3 1 *
      outerProdG (fun i : OMA.S_mo_29478.Idx 4 =>
        aG (fun m : ℕ => Real.sin (2 * Real.pi * ((1 : ℕ) / 26) * m)) 4 3 i.val) Q := by
    have hPQ' : tG (OMA.S_mo_29478.bracket 4 3) 4 3 1 =
        outerProdG (fun i : OMA.S_mo_29478.Idx 4 => aG (OMA.S_mo_29478.bracket 4 3) 4 3 i.val) P /
        outerProdG (fun i : OMA.S_mo_29478.Idx 4 => aG (OMA.S_mo_29478.bracket 4 3) 4 3 i.val) Q :=
      hPQ
    have hQ' : outerProdG (fun i : OMA.S_mo_29478.Idx 4 =>
        aG (OMA.S_mo_29478.bracket 4 3) 4 3 i.val) Q ≠ 0 := hQ
    rw [hb] at hPQ' hQ'
    rw [hPQ', div_mul_cancel₀ _ hQ']
  obtain ⟨τ1, hτ1⟩ := exists_emb 1 (by norm_num)
  obtain ⟨τ9, hτ9⟩ := exists_emb 9 (by norm_num)
  obtain ⟨A1, B1⟩ := transfer 1 τ1 hτ1
  obtain ⟨A9, B9⟩ := transfer 9 τ9 hτ9
  -- move to Lf
  have eL : outerProdG (fun i : OMA.S_mo_29478.Idx 4 => aG wL 4 3 i.val) P =
      tG wL 4 3 1 * outerProdG (fun i : OMA.S_mo_29478.Idx 4 => aG wL 4 3 i.val) Q := by
    apply τ1.injective
    rw [map_mul, map_outerProdG, map_outerProdG, B1]
    simp only [A1]
    have := congrArg Complex.ofRealHom e0
    rw [map_mul, map_outerProdG, map_outerProdG] at this
    simpa using this
  have e9 := congrArg τ9 eL
  rw [map_mul, map_outerProdG, map_outerProdG, B9] at e9
  simp only [A9] at e9
  have e9' : outerProdG (fun i : OMA.S_mo_29478.Idx 4 =>
        aG (fun m : ℕ => Real.sin (2 * Real.pi * ((9 : ℕ) / 26) * m)) 4 3 i.val) P =
      tG (fun m : ℕ => Real.sin (2 * Real.pi * ((9 : ℕ) / 26) * m)) 4 3 1 *
      outerProdG (fun i : OMA.S_mo_29478.Idx 4 =>
        aG (fun m : ℕ => Real.sin (2 * Real.pi * ((9 : ℕ) / 26) * m)) 4 3 i.val) Q := by
    apply Complex.ofReal_injective
    have h1 := map_outerProdG Complex.ofRealHom (fun i : OMA.S_mo_29478.Idx 4 =>
        aG (fun m : ℕ => Real.sin (2 * Real.pi * ((9 : ℕ) / 26) * m)) 4 3 i.val) P
    have h2 := map_outerProdG Complex.ofRealHom (fun i : OMA.S_mo_29478.Idx 4 =>
        aG (fun m : ℕ => Real.sin (2 * Real.pi * ((9 : ℕ) / 26) * m)) 4 3 i.val) Q
    simp only [Complex.ofRealHom_eq_coe] at h1 h2
    rw [Complex.ofReal_mul, h1, h2]
    exact e9
  obtain ⟨F1, F2⟩ := conj_facts
  have p1 := outerProdG_pos _ F1 P
  have p2 := outerProdG_pos _ F1 Q
  rw [e9'] at p1
  nlinarith
