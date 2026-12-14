import OMAReductions.R_Green4_large_green_4_R1_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green4.large_green_4.R1.H2.lean (credits as in the file below)
-- Copied verbatim except its final theorem; its embedded copy of reduction Green4.large_green_4.R1.H2.R1 (source lines 13-909)
-- is dropped, it is imported instead. Its theorem OMA.Green4Completed.heavy_star proves H1. (proverF2v for @YevhenDiachenko0)

/-! Unconditional approximate containment for sufficiently large product-free
subsets of alternating groups, the second child of the registered Green4
reduction by steveDOTdigital (#13999). The proof combines the heavy-star
and point-stabilizer mixing estimates from Keevash, Lifshitz and Minzer,
On the largest product-free subsets of the alternating groups (arXiv:2205.15191).
Formalization by jacklarmer for Left to Solve; the avoidance count is due
to minimumnz (#40103). The spectral and entropy arguments also draw on
Eberhard (arXiv:1512.03517) and Carlen, Lieb and Loss (arXiv:math/0508096). -/

-- (the embedded copy of reductions/Green4.large_green_4.R1.H2.R1.lean is dropped here: this file imports it)

section
/- Heavy-star concentration for a dense product-free set in the alternating group.

For all sufficiently large n, a product-free set of alternating density at
least n^(-33/50), after possible inversion, is contained up to an error of
size O((log n)^k n^(-2/3)) in the union of the image fibres at one point
whose relative density is at least n^(-1/3).

Formalization by jacklarmer for Left to Solve. The mathematical sources are
Peter Keevash, Noam Lifshitz and Dor Minzer, On the largest product-free subsets
of the alternating groups, sections 2–6 (arXiv:2205.15191), Sean Eberhard,
Product mixing in the alternating group (arXiv:1512.03517), and the permanent
inequality of Eric Carlen, Elliott Lieb and Michael Loss (arXiv:math/0508096).
The parent stability reduction credits minimumnz for the avoidance count. -/

section
/- Unbalanced three-set mixing in a point stabilizer of the alternating group.

Formalized for Left to Solve by jacklarmer. This proof combines the higher-degree
error estimate with the degree-one trace lower bound and transports the resulting
pair estimate to each point stabilizer. The density, trace and probability
normalizations agree with those of Keevash, Lifshitz and Minzer, sections 2–3
(arXiv:2205.15191). The argument also uses the convolution and entropy estimates
of Eberhard (arXiv:1512.03517) and the permanent inequality of Carlen, Lieb
and Loss (arXiv:math/0508096). -/

section
/- Separate the high-degree Fourier error of KLM Proposition 2.14 from the negative
degree-one contribution in the proof of Lemma 3.8. The coefficient formula is
Lemma 3.2 and the trace normalization is Lemma 3.4. The resulting pair-product
bound gives Corollary 3.9 on ordinary A_m, then the required stabilizer bound.
Keevash, Lifshitz, Minzer, https://arxiv.org/abs/2205.15191. -/

open Filter

namespace OMA.Green4Stability

theorem sparse_end_of_pair_min {t α β γ M : ℝ}
    (ht : 0 ≤ t) (hα : 0 ≤ α) (hb : t ≤ β) (hc : t ≤ γ)
    (hsmall : M < t*t) (mix : min (α*β) (min (β*γ) (γ*α)) ≤ M) :
    α*t ≤ M := by
  simp only [min_le_iff] at mix
  rcases mix with h | h | h
  · exact (mul_le_mul_of_nonneg_left hb hα).trans h
  · exact False.elim ((not_le_of_gt hsmall)
      ((mul_le_mul hb hc ht (ht.trans hb)).trans h))
  · rw [mul_comm γ α] at h
    exact (mul_le_mul_of_nonneg_left hc hα).trans h

/-- Applied to KLM Corollary 3.9 in the stabilizer, after changing the absolute
constant to absorb the shift from n to n-1. -/
theorem eventually_sparse_end_of_pair_min (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ α β γ : ℝ, 0 ≤ α →
      (n:ℝ)^(-(1:ℝ)/3) ≤ β → (n:ℝ)^(-(1:ℝ)/3) ≤ γ →
      min (α*β) (min (β*γ) (γ*α)) ≤ C * Real.log n ^ k * (n:ℝ)^(-1:ℝ) →
      α ≤ C * Real.log n ^ k * (n:ℝ)^(-(2:ℝ)/3) := by
  have small := eventually_log_loss_lt C k
    (show (-1:ℝ) < -(2:ℝ)/3 by norm_num)
  filter_upwards [small, eventually_ge_atTop 1] with n hsmall hn α β γ hα hb hc mix
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let t := (n:ℝ)^(-(1:ℝ)/3)
  have ht : 0 < t := Real.rpow_pos_of_pos hn' _
  have tt : t*t = (n:ℝ)^(-(2:ℝ)/3) := by
    dsimp [t]
    rw [← Real.rpow_add hn', show -(1:ℝ)/3 + -(1:ℝ)/3 = -(2:ℝ)/3 by norm_num]
  have weight : (C * Real.log n ^ k * (n:ℝ)^(-(2:ℝ)/3)) * t =
      C * Real.log n ^ k * (n:ℝ)^(-1:ℝ) := by
    dsimp [t]
    rw [mul_assoc, ← Real.rpow_add hn',
      show -(2:ℝ)/3 + -(1:ℝ)/3 = -1 by norm_num]
  apply le_of_mul_le_mul_right _ ht
  rw [weight]
  exact sparse_end_of_pair_min ht.le hα hb hc (tt.symm ▸ hsmall) mix

end OMA.Green4Stability


namespace OMA.Green4Fourier

theorem sqrt_error_of_three_pairs {m L a b c : ℝ} (hm : 0 < m)
    (hmL : (2*L)^4 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 1/m ≤ a*b) (hbc : 1/m ≤ b*c) (hca : 1/m ≤ c*a) :
    L/m * Real.sqrt (a*b*c) ≤ a*b*c / 2 := by
  have h₁ := (div_le_iff₀ hm).mp hab
  have h₂ := (div_le_iff₀ hm).mp hbc
  have h₃ := (div_le_iff₀ hm).mp hca
  have hmul := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ h₂) h₃
  have hp : 0 ≤ a*b*c := by positivity
  have hsq : (Real.sqrt (a*b*c))^4 = (a*b*c)^2 := by
    rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hp]
  have hd : m ≤ (m * Real.sqrt (a*b*c))^4 := calc
    m = m * 1 := by ring
    _ ≤ m * ((a*b*m)*(b*c*m)*(c*a*m)) := mul_le_mul_of_nonneg_left hmul hm.le
    _ = _ := by rw [mul_pow, hsq]; ring
  have hr : 2*L ≤ m * Real.sqrt (a*b*c) :=
    le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) (hmL.trans hd)
  have hlast : 2*L*Real.sqrt (a*b*c) ≤ m*(a*b*c) := calc
    _ ≤ m*Real.sqrt (a*b*c)*Real.sqrt (a*b*c) :=
      mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc, ← sq, Real.sq_sqrt hp]
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  linarith only [hlast]

theorem eventually_sqrt_error_of_three_pairs (L : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      1/(m:ℝ) ≤ a*b → 1/(m:ℝ) ≤ b*c → 1/(m:ℝ) ≤ c*a →
      L/m * Real.sqrt (a*b*c) ≤ a*b*c/2 := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ((2*L)^4))
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with m hL hm
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  exact fun _ _ _ ↦ sqrt_error_of_three_pairs hm' hL

theorem eventually_one_le_log_nat : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log (m:ℝ) :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (1:ℝ))

theorem eventually_pair_floor (C : ℝ) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, 1/(m:ℝ) ≤ max 1 C * Real.log (m:ℝ)^k / m := by
  filter_upwards [eventually_one_le_log_nat] with m hlog
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hlog)


end OMA.Green4Fourier

namespace OMA.Green4MixingSpectral

/-- Higher-degree error in the product probability. -/
def H1 : Prop := ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ m : ℕ in atTop,
  ∀ A B D : Set (alternatingGroup (Fin m)),
    let μ (S : Set (alternatingGroup (Fin m))) : ℝ := (S.ncard : ℝ) / m.factorial
    let coeff (S : Set (alternatingGroup (Fin m))) (i j : Fin m) : ℝ :=
      ((m:ℝ)-1)/m * ((({g ∈ S | g.val i = j}.ncard : ℕ) : ℝ) / (m-1).factorial - μ S)
    let trace := (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
      coeff B i l * coeff A l j * coeff D i j) / ((m:ℝ)-1)^2
    let probability := (({p : alternatingGroup (Fin m) × alternatingGroup (Fin m) |
      p.1 ∈ A ∧ p.2 ∈ B ∧ p.1*p.2 ∈ D}.ncard : ℕ) : ℝ) / (m.factorial : ℝ)^2
    |probability - 2*(μ A * μ B * μ D) - 2*trace| ≤ L / m * Real.sqrt (μ A * μ B * μ D)

/-- The negative level-one correlation when all pair products exceed the threshold.
This estimate involves only the matrices of one-point conditional densities. -/
def H2 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
  ∀ A B D : Set (alternatingGroup (Fin m)),
    let μ (S : Set (alternatingGroup (Fin m))) : ℝ := (S.ncard : ℝ) / m.factorial
    let coeff (S : Set (alternatingGroup (Fin m))) (i j : Fin m) : ℝ :=
      ((m:ℝ)-1)/m * ((({g ∈ S | g.val i = j}.ncard : ℕ) : ℝ) / (m-1).factorial - μ S)
    let trace := (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
      coeff B i l * coeff A l j * coeff D i j) / ((m:ℝ)-1)^2
    C * Real.log m ^ k / m < min (μ A * μ B) (min (μ B * μ D) (μ D * μ A)) →
      -(μ A * μ B * μ D)/4 ≤ trace

theorem stabilizerIso {m : ℕ} (x : Fin (m+1)) :
    Nonempty (MulAction.stabilizer (alternatingGroup (Fin (m+1))) x ≃* alternatingGroup (Fin m)) := by
  classical
  let s : Finset (Fin (m+1)) := Finset.univ.erase x
  let e : Fin m ≃ s := (finSuccAboveEquiv x).trans (Equiv.subtypeEquivRight (fun y ↦ by
    simp [s]))
  have range_eq : (alternatingGroup.ofSubtype s).range =
      MulAction.stabilizer (alternatingGroup (Fin (m+1))) x := by
    ext g
    rw [alternatingGroup.mem_range_ofSubtype_iff, MulAction.mem_stabilizer_iff]
    change (g : Equiv.Perm _).support ⊆ s ↔ (g : Equiv.Perm _) x = x
    constructor
    · intro h
      apply Equiv.Perm.notMem_support.mp
      intro hx
      exact Finset.notMem_erase x _ (h hx)
    · intro h y hy
      simp only [s, Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      exact Equiv.Perm.mem_support.mp hy h
  exact ⟨((e.altCongrHom.trans (MonoidHom.ofInjective alternatingGroup.ofSubtype_injective)).trans
    (MulEquiv.subgroupCongr range_eq)).symm⟩

theorem image_product_free {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (A B D : Set G) (h : ∀ a ∈ A, ∀ b ∈ B, a*b ∉ D) :
    ∀ a ∈ e '' A, ∀ b ∈ e '' B, a*b ∉ e '' D := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ⟨d, hd, eq⟩
  rw [← e.map_mul] at eq
  exact h a ha b hb (e.injective eq ▸ hd)

theorem shift_loss {C : ℝ} (hC : 0 ≤ C) (k m : ℕ) (hm : 2 ≤ m) :
    4 * (C * Real.log m ^ k / m) ≤
      (8*C) * Real.log (m+1 : ℕ) ^ k * ((m+1 : ℕ):ℝ)^(-1:ℝ) := by
  push_cast
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hpow : Real.log m ^ k ≤ Real.log ((m:ℝ)+1) ^ k :=
    pow_le_pow_left₀ hlog (Real.log_le_log (by linarith) (by linarith)) k
  have hmul := mul_le_mul_of_nonneg_left hpow hC
  have hcm : 0 ≤ C * Real.log m ^ k := mul_nonneg hC (pow_nonneg hlog _)
  rw [mul_div_assoc' 4, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [mul_nonneg hcm (show 0 ≤ (m:ℝ)-1 by linarith),
    mul_le_mul_of_nonneg_right hmul (show 0 ≤ (m:ℝ) by linarith)]

theorem main : H1 → H2 → OMA.R_Green4_large_green_4_R1_H2_R1.H2 := by
  classical
  let paperMass {m : ℕ} (A : Set (alternatingGroup (Fin m))) : ℝ :=
    (A.ncard : ℝ) / m.factorial
  let PaperPairBound : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ A B D : Set (alternatingGroup (Fin m)), (∀ a ∈ A, ∀ b ∈ B, a * b ∉ D) →
      min (paperMass A * paperMass B)
        (min (paperMass B * paperMass D) (paperMass D * paperMass A)) ≤
        C * Real.log m ^ k / m
  let density {G : Type} (A : Set G) : ℝ := (A.ncard : ℝ) / Nat.card G
  let productProbability {m : ℕ} (A B D : Set (alternatingGroup (Fin m))) : ℝ :=
    (({p : alternatingGroup (Fin m) × alternatingGroup (Fin m) |
      p.1 ∈ A ∧ p.2 ∈ B ∧ p.1*p.2 ∈ D}.ncard : ℕ) : ℝ) / (m.factorial : ℝ)^2
  let firstCoefficient {m : ℕ} (A : Set (alternatingGroup (Fin m)))
      (i j : Fin m) : ℝ :=
    ((m:ℝ)-1)/m * ((({g ∈ A | g.val i = j}.ncard : ℕ) : ℝ) / (m-1).factorial - paperMass A)
  let firstTrace {m : ℕ} (A B D : Set (alternatingGroup (Fin m))) : ℝ :=
    (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
        firstCoefficient B i l * firstCoefficient A l j * firstCoefficient D i j) / ((m:ℝ)-1)^2
  have density_image_factor {m : ℕ} (hm : 2 ≤ m) {G : Type} [Group G]
      (e : G ≃* alternatingGroup (Fin m)) (A : Set G) :
      density A = 2 * paperMass (e '' A) := by
    letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
    have hcard : 2 * Nat.card G = m.factorial := by
      rw [Nat.card_congr e.toEquiv]
      simpa only [Nat.card_perm, Nat.card_fin] using (two_mul_nat_card_alternatingGroup (α := Fin m))
    have hc : (2:ℝ) * Nat.card G = m.factorial := by exact_mod_cast hcard
    have hpos : (0:ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    have hg : (0:ℝ) < Nat.card G := by linarith
    simp only [density, paperMass, Set.ncard_image_of_injective _ e.injective]
    field_simp [ne_of_gt hg,ne_of_gt hpos]
    nlinarith only [congrArg (fun z : ℝ => (A.ncard : ℝ) * z) hc]
  have pair_estimate_on_model {C : ℝ} (hC : 0 ≤ C) {k m : ℕ} (hm : 2 ≤ m)
      (hpaper : ∀ A B D : Set (alternatingGroup (Fin m)), (∀ a ∈ A, ∀ b ∈ B, a*b ∉ D) →
        min (paperMass A * paperMass B) (min (paperMass B * paperMass D) (paperMass D * paperMass A))
          ≤ C * Real.log m ^ k / m)
      {G : Type} [Group G] (e : G ≃* alternatingGroup (Fin m)) (A B D : Set G)
      (hp : ∀ a ∈ A, ∀ b ∈ B, a*b ∉ D) :
      min (density A * density B) (min (density B * density D) (density D * density A)) ≤
        (8*C) * Real.log (m+1 : ℕ) ^ k * ((m+1 : ℕ):ℝ)^(-1:ℝ) := by
    have mix := hpaper _ _ _ (image_product_free e A B D hp)
    rw [density_image_factor hm e A, density_image_factor hm e B, density_image_factor hm e D]
    apply le_trans _ (shift_loss hC k m hm)
    simp only [min_le_iff] at mix ⊢
    rcases mix with h | h | h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (Or.inl (by linarith only [h]))
    · exact Or.inr (Or.inr (by linarith only [h]))
  have productProbability_zero {m : ℕ} (A B D : Set (alternatingGroup (Fin m)))
      (hp : ∀ a ∈ A, ∀ b ∈ B, a*b ∉ D) : productProbability A B D = 0 := by
    have empty : {p : alternatingGroup (Fin m) × alternatingGroup (Fin m) |
        p.1 ∈ A ∧ p.2 ∈ B ∧ p.1*p.2 ∈ D} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ⟨a,b⟩ ⟨ha,hb,hd⟩
      exact hp a ha b hb hd
    simp [productProbability,empty]
  have mixing_of_paper_pair : PaperPairBound → OMA.R_Green4_large_green_4_R1_H2_R1.H2 := by
    rintro ⟨C, hC, k, paper⟩
    refine ⟨8*C, by positivity, k, ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 paper
    filter_upwards [eventually_ge_atTop (N+3),
      OMA.Green4Stability.eventually_sparse_end_of_pair_min (8*C) k] with n hn hsparse
    cases n with
    | zero => omega
    | succ m =>
      intro x A B D hp hB hD
      apply hsparse (density A) (density B) (density D) (by unfold density; positivity) hB hD
      exact pair_estimate_on_model hC (by omega : 2 ≤ m) (hN m (by omega))
        (Classical.choice (stabilizerIso x)) A B D hp
  have paperPair_of_fourier : H1 → H2 → PaperPairBound := by
    rintro ⟨L,hL,high⟩ ⟨C,hC,k,linear⟩
    refine ⟨C+1, by linarith, k, ?_⟩
    filter_upwards [high,linear,OMA.Green4Fourier.eventually_sqrt_error_of_three_pairs L,
      OMA.Green4Fourier.eventually_one_le_log_nat, eventually_ge_atTop 1] with m hh hl hs hlog hm
    intro A B D hp
    by_contra! contrary
    have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hpw : 1 ≤ Real.log m ^ k := one_le_pow₀ hlog
    have norm_nonneg : 0 ≤ C * Real.log m ^ k := mul_nonneg hC (by linarith)
    have shift : C * Real.log m ^ k / m ≤ (C+1) * Real.log m ^ k / m := by
      apply div_le_div_of_nonneg_right _ hm0.le
      rw [add_mul,one_mul]; linarith
    have threshold : 1 / (m:ℝ) ≤ (C+1) * Real.log m ^ k / m := by
      apply div_le_div_of_nonneg_right _ hm0.le
      rw [add_mul,one_mul]; linarith
    have bounds := threshold.trans_lt contrary
    rw [lt_min_iff,lt_min_iff] at bounds
    have ha : 0 ≤ paperMass A := by unfold paperMass; positivity
    have hb : 0 ≤ paperMass B := by unfold paperMass; positivity
    have hd : 0 ≤ paperMass D := by unfold paperMass; positivity
    have hab : 0 < paperMass A * paperMass B := lt_trans (by positivity) bounds.1
    have hbd : 0 < paperMass B * paperMass D := lt_trans (by positivity) bounds.2.1
    have hd' : 0 < paperMass D := by
      by_contra! h
      rw [le_antisymm h hd,mul_zero] at hbd; linarith
    have positive := mul_pos hab hd'
    have highErr := (hh A B D).trans (hs (paperMass A) (paperMass B) (paperMass D)
      ha hb hd bounds.1.le bounds.2.1.le bounds.2.2.le)
    change |productProbability A B D - 2*(paperMass A * paperMass B * paperMass D) - 2*firstTrace A B D| ≤
      paperMass A * paperMass B * paperMass D / 2 at highErr
    rw [productProbability_zero _ _ _ hp] at highErr
    have lowErr := hl A B D (shift.trans_lt contrary)
    change -(paperMass A * paperMass B * paperMass D) / 4 ≤ firstTrace A B D at lowErr
    linarith only [(abs_le.mp highErr).1, lowErr, positive]
  intro high linear
  exact mixing_of_paper_pair (paperPair_of_fourier high linear)

end OMA.Green4MixingSpectral
end

section
/- The higher-degree product-count error on the alternating group, in symmetric-group
normalization. The analytic trace method and degree-one identities formalize Keevash,
Lifshitz and Minzer, §§2.7–2.9 and Lemmas 3.1–3.4 (arXiv:2205.15191), and the spectral
method of Eberhard, §3 (arXiv:1512.03517). -/

section
/- Joint signs and the orbit dimension bound for a permutation of commuting involutions. -/

namespace OMA.GreenMatching

open Module

variable {K ι V : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V]

def weight (s : Finset ι) (i : ι) : K := if i ∈ s then -1 else 1

def Joint (T : ι → Module.End K V) (s : Finset ι) (v : V) : Prop :=
  ∀ i, T i v = weight (K := K) s i • v

omit [Fintype ι] in
theorem weight_injective : Function.Injective (weight (K := K) : Finset ι → ι → K) := by
  intro s t h
  ext i
  have hi := congrFun h i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [weight] <;> norm_num at hi

omit [Fintype ι] in
/-- Any family of nonzero vectors of distinct joint signs is linearly independent. -/
theorem independent_joint {I : Type*} (T : ι → Module.End K V)
    (hc : ∀ i j, Commute (T i) (T j)) (s : I → Finset ι) (hs : Function.Injective s)
    (v : I → V) (hv : ∀ i, Joint T (s i) (v i)) (hn : ∀ i, v i ≠ 0) : LinearIndependent K v := by
  apply ((Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T
    (fun i j ↦ Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i))).comp
    ((weight_injective (K := K)).comp hs)).linearIndependent _ _ hn
  intro x
  refine (Submodule.mem_iInf _).mpr fun i ↦ Module.End.eigenspace_le_maxGenEigenspace ?_
  exact Module.End.mem_eigenspace_iff.mpr (hv x i)

theorem perm_of_eq_card (s t : Finset ι) (hst : s.card = t.card) :
    ∃ σ : Equiv.Perm ι, ∀ i, σ i ∈ t ↔ i ∈ s := by
  classical
  let e : {i // i ∈ s} ≃ {i // i ∈ t} := Fintype.equivOfCardEq (by simpa using hst)
  refine ⟨e.extendSubtype,fun i ↦ ?_⟩
  by_cases h : i ∈ s
  · exact iff_of_true (e.extendSubtype_mem i h) h
  · exact iff_of_false (e.extendSubtype_not_mem i h) h

/-- A realizable sign pattern of weight `r` forces a family of `choose k r` independent
vectors if arbitrary permutations of the `k` generators are implemented on the space. -/
theorem choose_le_finrank_of_joint [FiniteDimensional K V] (T : ι → Module.End K V)
    (hc : ∀ i j, Commute (T i) (T j))
    (lift : ∀ σ : Equiv.Perm ι, ∃ U : V ≃ₗ[K] V,
      ∀ i x, T (σ i) (U x) = U (T i x))
    (s : Finset ι) (x : V) (hx : Joint T s x) (hne : x ≠ 0) :
    (Fintype.card ι).choose s.card ≤ Module.finrank K V := by
  classical
  let S := (Finset.univ : Finset ι).powersetCard s.card
  have ex (j : S) : ∃ y, Joint T j.val y ∧ y ≠ 0 := by
    have card : j.val.card = s.card := (Finset.mem_powersetCard.mp j.property).2
    obtain ⟨σ,hσ⟩ := perm_of_eq_card s j.val card.symm
    obtain ⟨U,hU⟩ := lift σ
    refine ⟨U x, ?_, by simpa using hne⟩
    intro i
    obtain ⟨i,rfl⟩ := σ.surjective i
    rw [hU, hx i, map_smul]
    simp only [weight, hσ i]
  choose v hv hn using ex
  have hi := independent_joint T hc (fun j : S ↦ j.val) Subtype.val_injective v hv hn
  simpa [S] using hi.fintype_card_le_finrank

theorem choose_two_le_interior {k r : ℕ} (hr : 2 ≤ r) (hkr : r + 2 ≤ k) :
    k.choose 2 ≤ k.choose r := by
  have lo (j : ℕ) (hj : 2 ≤ j) (half : j ≤ k/2) : k.choose 2 ≤ k.choose j := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ l _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : r ≤ k/2
  · exact lo r hr h
  · rw [← Nat.choose_symm (show r ≤ k by omega)]
    exact lo _ (by omega) (by omega)


end OMA.GreenMatching
end

section
/- A perfect matching with an arbitrary complementary set of unused points. -/

namespace OMA.GreenMatching

variable {K ι β V : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [DecidableEq β]
  [AddCommGroup V] [Module K V]

abbrev MatchPoint (ι β : Type*) := (ι × Bool) ⊕ β

def flip (i : ι) : Equiv.Perm (MatchPoint ι β) :=
  Equiv.swap (Sum.inl (i,false)) (Sum.inl (i,true))

def relabel (σ : Equiv.Perm ι) : Equiv.Perm (MatchPoint ι β) :=
  (σ.prodCongr (Equiv.refl Bool)).sumCongr (Equiv.refl β)

omit [Fintype ι] in
theorem commute_flip (i j : ι) : Commute (flip (β := β) i) (flip j) := by
  by_cases h : i = j
  · subst j; exact Commute.refl _
  · apply Equiv.Perm.Disjoint.commute
    apply Equiv.Perm.disjoint_swap_swap
    simp [List.nodup_cons,h]

omit [Fintype ι] in
theorem relabel_flip (σ : Equiv.Perm ι) (i : ι) :
    flip (β := β) (σ i) * relabel σ = relabel σ * flip i := by
  symm
  simpa [flip,relabel] using Equiv.mul_swap_eq_swap_mul (relabel (β := β) σ)
    (Sum.inl (i,false)) (Sum.inl (i,true))

theorem choose_le_finrank_of_matching [FiniteDimensional K V]
    (ρ : Equiv.Perm (MatchPoint ι β) →* Module.End K V)
    (s : Finset ι) (x : V) (hx : Joint (fun i ↦ ρ (flip i)) s x) (hne : x ≠ 0) :
    (Fintype.card ι).choose s.card ≤ Module.finrank K V := by
  apply choose_le_finrank_of_joint (fun i ↦ ρ (flip i)) (fun i j ↦ (commute_flip i j).map ρ) _ s x hx hne
  intro σ
  let U : V ≃ₗ[K] V := LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.toHomUnits (relabel σ))
  refine ⟨U, fun i y ↦ ?_⟩
  change (ρ (flip (σ i)) * ρ (relabel σ)) y = (ρ (relabel σ) * ρ (flip i)) y
  rw [← map_mul, ← map_mul, relabel_flip]

theorem weight_extreme_of_small_matching [FiniteDimensional K V]
    (ρ : Equiv.Perm (MatchPoint ι β) →* Module.End K V)
    (hsmall : Module.finrank K V < (Fintype.card ι).choose 2)
    (s : Finset ι) (x : V) (hx : Joint (fun i ↦ ρ (flip i)) s x) (hne : x ≠ 0) :
    s.card ≤ 1 ∨ Fintype.card ι ≤ s.card + 1 := by
  by_contra! h
  have hdim := choose_le_finrank_of_matching ρ s x hx hne
  have hbin := choose_two_le_interior (by omega : 2 ≤ s.card)
    (by omega : s.card+2 ≤ Fintype.card ι)
  omega


end OMA.GreenMatching
end

section
namespace OMA.GreenMatching

variable {K ι V : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V]

def agreeAway (J s t : Finset ι) : Prop := ∀ i ∉ J, i ∈ t ↔ i ∈ s

omit [Fintype ι] in
/-- Splitting off unresolved signs preserves each sign which was already fixed. -/
theorem partial_joint_span (T : ι → Module.End K V) (hc : ∀ i j x, T i (T j x) = T j (T i x))
    (ht : ∀ i x, T i (T i x) = x) (p : Submodule K V) (J s : Finset ι) (v : V)
    (hv : ∀ i ∉ J, T i v = weight (K := K) s i • v)
    (hp : ∀ t y, agreeAway J s t → Joint T t y → y ∈ p) : v ∈ p := by
  classical
  induction J using Finset.induction_on generalizing s v with
  | empty => exact hp s v (fun _ _ ↦ Iff.rfl) (fun i ↦ hv i (by simp))
  | @insert j J hj ih =>
    have plus : v + T j v ∈ p := by
      apply ih (s.erase j)
      · intro i hi
        by_cases hij : i = j
        · subst i; simp [weight,ht,add_comm]
        · have hi' : i ∉ insert j J := by simp [hij,hi]
          rw [map_add,hc i j,hv i hi',map_smul,smul_add]
          simp only [weight, Finset.mem_erase, ne_eq, hij, not_false_eq_true, true_and]
      · intro t y ha hy
        apply hp t y _ hy
        intro i hi
        have hij : i ≠ j := by intro e; subst i; exact hi (Finset.mem_insert_self _ _)
        have hi' : i ∉ J := fun h ↦ hi (Finset.mem_insert_of_mem h)
        simpa [hij] using ha i hi'
    have minus : v - T j v ∈ p := by
      apply ih (insert j s)
      · intro i hi
        by_cases hij : i = j
        · subst i; simp [weight,ht]
        · have hi' : i ∉ insert j J := by simp [hij,hi]
          rw [map_sub,hc i j,hv i hi',map_smul,smul_sub]
          simp only [weight, Finset.mem_insert, hij, false_or]
      · intro t y ha hy
        apply hp t y _ hy
        intro i hi
        have hij : i ≠ j := by intro e; subst i; exact hi (Finset.mem_insert_self _ _)
        have hi' : i ∉ J := fun h ↦ hi (Finset.mem_insert_of_mem h)
        simpa [hij] using ha i hi'
    have h := p.smul_mem ((2:K)⁻¹) (p.add_mem plus minus)
    have e : (v + T j v) + (v - T j v) = (2:K) • v := by rw [two_smul]; abel
    simpa [e,smul_smul] using h

/-- A finite family of commuting involutions spans by simultaneous signed eigenvectors.
The proof averages with the last involution and uses no spectral decomposition theorem. -/
theorem joint_span (T : ι → Module.End K V) (hc : ∀ i j x, T i (T j x) = T j (T i x))
    (ht : ∀ i x, T i (T i x) = x) (p : Submodule K V)
    (hp : ∀ s v, Joint T s v → v ∈ p) : p = ⊤ := by
  classical
  exact top_unique fun v _ ↦ partial_joint_span T hc ht p Finset.univ ∅ v (by simp) (fun s y _ hy ↦ hp s y hy)


end OMA.GreenMatching
end

section
namespace OMA.GreenMatching

open Submodule

variable {K ι β V : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V]

def lowSpace (T : ι → Module.End K V) : Submodule K V :=
  span K {v | ∃ s : Finset ι, s.card ≤ 1 ∧ Joint T s v}

omit [Fintype ι] in
theorem agreeAway_card_le {J s t : Finset ι} (h : agreeAway J s t) : t.card ≤ s.card + J.card := by
  apply (Finset.card_le_card ?_).trans (Finset.card_union_le s J)
  intro i hi
  by_cases hj : i ∈ J
  · exact Finset.mem_union_right _ hj
  · exact Finset.mem_union_left _ ((h i hj).1 hi)

theorem map_lowSpace (T : ι → Module.End K V) (hc : ∀ i j x, T i (T j x) = T j (T i x))
    (ht : ∀ i x, T i (T i x) = x) (hk : 5 ≤ Fintype.card ι)
    (extreme : ∀ t y, Joint T t y → y ≠ 0 → t.card ≤ 1 ∨ Fintype.card ι ≤ t.card+1)
    (F : Module.End K V) (J : Finset ι) (hJ : J.card ≤ 2)
    (comm : ∀ i ∉ J, ∀ v, T i (F v) = F (T i v)) :
    (lowSpace T).map F ≤ lowSpace T := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro v ⟨s,hs,hv⟩
  change F v ∈ lowSpace T
  apply partial_joint_span T hc ht _ J s
  · intro i hi
    rw [comm i hi,hv i,map_smul]
  · intro t y ha hy
    by_cases hzero : y = 0
    · simp [hzero]
    have small := agreeAway_card_le ha
    have hx := extreme t y hy hzero
    exact Submodule.subset_span ⟨t,by omega,hy⟩

def highSpace (T : ι → Module.End K V) : Submodule K V :=
  span K {v | ∃ s : Finset ι, Fintype.card ι ≤ s.card+1 ∧ Joint T s v}

theorem map_highSpace (T : ι → Module.End K V) (hc : ∀ i j x, T i (T j x) = T j (T i x))
    (ht : ∀ i x, T i (T i x) = x) (hk : 5 ≤ Fintype.card ι)
    (extreme : ∀ t y, Joint T t y → y ≠ 0 → t.card ≤ 1 ∨ Fintype.card ι ≤ t.card+1)
    (F : Module.End K V) (J : Finset ι) (hJ : J.card ≤ 2)
    (comm : ∀ i ∉ J, ∀ v, T i (F v) = F (T i v)) :
    (highSpace T).map F ≤ highSpace T := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro v ⟨s,hs,hv⟩
  change F v ∈ highSpace T
  apply partial_joint_span T hc ht _ J s
  · intro i hi
    rw [comm i hi,hv i,map_smul]
  · intro t y ha hy
    by_cases hzero : y = 0
    · simp [hzero]
    have bound := agreeAway_card_le (J := J) (s := t) (t := s) (fun i hi ↦ (ha i hi).symm)
    have hx := extreme t y hy hzero
    exact Submodule.subset_span ⟨t,by omega,hy⟩

theorem band_sup (T : ι → Module.End K V) (hc : ∀ i j x, T i (T j x) = T j (T i x))
    (ht : ∀ i x, T i (T i x) = x)
    (extreme : ∀ t y, Joint T t y → y ≠ 0 → t.card ≤ 1 ∨ Fintype.card ι ≤ t.card+1) :
    lowSpace T ⊔ highSpace T = ⊤ := by
  apply joint_span T hc ht
  intro s v hv
  by_cases h : v = 0
  · simp [h]
  rcases extreme s v hv h with hlow | hhigh
  · exact (le_sup_left : lowSpace T ≤ lowSpace T ⊔ highSpace T) (subset_span ⟨s,hlow,hv⟩)
  · exact (le_sup_right : highSpace T ≤ lowSpace T ⊔ highSpace T) (subset_span ⟨s,hhigh,hv⟩)

omit [CharZero K] [Fintype ι] in
theorem low_double (T : ι → Module.End K V) {i j : ι} (hij : i ≠ j) {v : V}
    (hv : v ∈ lowSpace T) : ((1 - T i) * (1 - T j) : Module.End K V) v = 0 := by
  change v ∈ LinearMap.ker ((1 - T i) * (1 - T j))
  revert hv
  apply (Submodule.span_le.mpr ?_ : lowSpace T ≤ _)
  rintro x ⟨s,hs,hx⟩
  by_cases hj : j ∈ s
  · have hi : i ∉ s := by
      intro hi
      have hpair : ({i,j} : Finset ι) ⊆ s := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
      have c := Finset.card_le_card hpair
      simp [hij] at c
      omega
    change x - T j x - T i (x - T j x) = 0
    have ei : T i x = x := by simpa [weight,hi] using hx i
    have ej : T j x = -x := by simpa [weight,hj] using hx j
    simp [ej,ei]
  · change x - T j x - T i (x - T j x) = 0
    have ej : T j x = x := by simpa [weight,hj] using hx j
    simp [ej]

omit [CharZero K] in
theorem high_double (T : ι → Module.End K V) {i j : ι} (hij : i ≠ j) {v : V}
    (hv : v ∈ highSpace T) : ((1 + T i) * (1 + T j) : Module.End K V) v = 0 := by
  change v ∈ LinearMap.ker ((1 + T i) * (1 + T j))
  revert hv
  apply (Submodule.span_le.mpr ?_ : highSpace T ≤ _)
  rintro x ⟨s,hs,hx⟩
  by_cases hj : j ∈ s
  · change x + T j x + T i (x + T j x) = 0
    have ej : T j x = -x := by simpa [weight,hj] using hx j
    simp [ej]
  · have hi : i ∈ s := by
      by_contra hi
      have hpair : ({i,j} : Finset ι) ⊆ sᶜ :=
        Finset.insert_subset (Finset.mem_compl.mpr hi) (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hj))
      have c := Finset.card_le_card hpair
      simp [hij,Finset.card_compl] at c
      have c' := Finset.card_le_univ s
      omega
    change x + T j x + T i (x + T j x) = 0
    have ei : T i x = -x := by simpa [weight,hi] using hx i
    have ej : T j x = x := by simpa [weight,hj] using hx j
    rw [ej,map_add,ei]
    abel


end OMA.GreenMatching
end

section
namespace OMA.GreenMatching

variable {K ι β V : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [DecidableEq β]
  [Finite β] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The matching block touched by a point, empty for points outside the matching. -/
def block : MatchPoint ι β → Finset ι
  | Sum.inl p => {p.1}
  | Sum.inr _ => ∅

omit [Fintype ι] [DecidableEq ι] [DecidableEq β] [Finite β] in
theorem card_block (a : MatchPoint ι β) : (block a).card ≤ 1 := by
  cases a <;> simp [block]

omit [Fintype ι] [Finite β] in
theorem flip_fixed_outside {i : ι} (a : MatchPoint ι β) (h : i ∉ block a) : flip i a = a := by
  apply Equiv.swap_apply_of_ne_of_ne <;> rintro rfl <;> simp [block] at h

omit [Fintype ι] [Finite β] in
theorem commute_outside_swap {i : ι} (a b : MatchPoint ι β)
    (h : i ∉ block a ∪ block b) : Commute (flip i) (Equiv.swap a b) := by
  have ha : i ∉ block a := fun hi ↦ h (Finset.mem_union_left _ hi)
  have hb : i ∉ block b := fun hi ↦ h (Finset.mem_union_right _ hi)
  exact (Equiv.mul_swap_eq_swap_mul (flip i) a b).trans (by rw [flip_fixed_outside a ha, flip_fixed_outside b hb])

/-- Below the middle-sign orbit dimension, the low and high spans together cover the
representation, and every permutation preserves both spans. -/
theorem matching_bands (ρ : Equiv.Perm (MatchPoint ι β) →* Module.End K V)
    (hk : 5 ≤ Fintype.card ι) (hsmall : Module.finrank K V < (Fintype.card ι).choose 2) :
    let T := fun i : ι ↦ ρ (flip i)
    lowSpace T ⊔ highSpace T = ⊤ ∧
    (∀ σ v, v ∈ lowSpace T → ρ σ v ∈ lowSpace T) ∧
    (∀ σ v, v ∈ highSpace T → ρ σ v ∈ highSpace T) := by
  let T := fun i : ι ↦ ρ (flip i)
  have hc (i j : ι) (x : V) : T i (T j x) = T j (T i x) :=
    congrArg (fun F : Module.End K V ↦ F x) ((commute_flip i j).map ρ).eq
  have ht (i : ι) (x : V) : T i (T i x) = x := by
    change (ρ (flip i) * ρ (flip i)) x = x
    rw [← map_mul, flip, Equiv.swap_mul_self, map_one]
    rfl
  have he := weight_extreme_of_small_matching ρ hsmall
  refine ⟨band_sup T hc ht he, ?_⟩
  have swaps (a b : MatchPoint ι β) :
      (lowSpace T).map (ρ (Equiv.swap a b)) ≤ lowSpace T ∧
      (highSpace T).map (ρ (Equiv.swap a b)) ≤ highSpace T := by
    let J := block a ∪ block b
    have hJ : J.card ≤ 2 := (Finset.card_union_le _ _).trans (Nat.add_le_add (card_block a) (card_block b))
    have comm (i : ι) (hi : i ∉ J) (v : V) : T i (ρ (Equiv.swap a b) v) = ρ (Equiv.swap a b) (T i v) :=
      congrArg (fun F : Module.End K V ↦ F v) ((commute_outside_swap a b hi).map ρ).eq
    exact ⟨map_lowSpace T hc ht hk he _ J hJ comm, map_highSpace T hc ht hk he _ J hJ comm⟩
  have stable (p : Submodule K V) (h : ∀ a b, p.map (ρ (Equiv.swap a b)) ≤ p)
      (σ : Equiv.Perm (MatchPoint ι β)) : ∀ v ∈ p, ρ σ v ∈ p := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul σ a b _ ih =>
      intro v hv
      rw [map_mul]
      exact h a b ⟨ρ σ v,ih v hv,rfl⟩
  exact ⟨stable _ (fun a b ↦ (swaps a b).1),stable _ (fun a b ↦ (swaps a b).2)⟩


end OMA.GreenMatching
end

section
/- Disjoint mixed swap differences of a function and its antisymmetric two-point derivative. -/

open Equiv
namespace OMA.Green4HighDegree

variable {X : Type*} [DecidableEq X]

def DoubleSwapZero (f : Perm X → ℝ) : Prop := ∀ (σ : Perm X) (a b c d : X),
  a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
  f σ - f (σ*swap a b) - f (σ*swap c d) + f ((σ*swap a b)*swap c d) = 0

def swapDifference (f : Perm X → ℝ) (i j : X) (σ : Perm X) : ℝ := f σ - f (σ*swap i j)

theorem difference_invariant {f : Perm X → ℝ} (H : DoubleSwapZero f) {i j : X} (hij : i ≠ j)
    (σ : Perm X) (a b : X) (hai : a≠i) (haj : a≠j) (hbi : b≠i) (hbj : b≠j) :
    swapDifference f i j (σ*swap a b) = swapDifference f i j σ := by
  by_cases hab : a=b
  · subst b; rw [swap_self]; change swapDifference f i j (σ*1) = _; rw [mul_one]
  have h := H σ a b i j hab hij hai haj hbi hbj
  unfold swapDifference
  linarith only [h]

theorem double_swap_left {f : Perm X → ℝ} (H : DoubleSwapZero f)
    (σ : Perm X) (a b c d : X) (hab : a≠b) (hcd : c≠d) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) :
    f σ - f (swap a b*σ) - f (swap c d*σ) + f (swap a b * (swap c d*σ)) = 0 := by
  have h := H σ (σ.symm a) (σ.symm b) (σ.symm c) (σ.symm d)
    (σ.symm.injective.ne hab) (σ.symm.injective.ne hcd) (σ.symm.injective.ne hac)
    (σ.symm.injective.ne had) (σ.symm.injective.ne hbc) (σ.symm.injective.ne hbd)
  have left (u v : X) : σ * swap (σ.symm u) (σ.symm v) = swap u v * σ := by
    simp only [Equiv.mul_swap_eq_swap_mul,apply_symm_apply]
  rw [left a b,left c d,mul_assoc,left c d] at h
  exact h

theorem difference_left_rectangle {f : Perm X → ℝ} (H : DoubleSwapZero f) (i j : X)
    (σ : Perm X) (a b c d : X) (hab : a≠b) (hcd : c≠d) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) :
    swapDifference f i j σ - swapDifference f i j (swap a b*σ) -
      swapDifference f i j (swap c d*σ) + swapDifference f i j (swap a b * (swap c d*σ)) = 0 := by
  have h := double_swap_left H σ a b c d hab hcd hac had hbc hbd
  have h' := double_swap_left H (σ*swap i j) a b c d hab hcd hac had hbc hbd
  simp only [swapDifference, mul_assoc]
  linarith only [h,h']

theorem difference_skew {f : Perm X → ℝ} (i j : X) (σ : Perm X) :
    swapDifference f i j (σ*swap i j) = -swapDifference f i j σ := by
  simp [swapDifference,mul_assoc,neg_sub]

theorem pair_rectangle_of_factor {f : Perm X → ℝ} (H : DoubleSwapZero f) (i j : X)
    (F : X → X → ℝ) (factor : ∀ σ, swapDifference f i j σ = F (σ i) (σ j))
    (relabel : ∀ a c : X, a ≠ c → ∃ σ : Perm X, σ i = a ∧ σ j = c)
    (a b c d : X) (hab : a≠b) (hcd : c≠d) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) :
    F a c - F b c - F a d + F b d = 0 := by
  obtain ⟨σ,hσi,hσj⟩ := relabel a c hac
  have h := difference_left_rectangle H i j σ a b c d hab hcd hac had hbc hbd
  simp only [factor,Equiv.Perm.mul_apply,hσi,hσj,swap_apply_left,
    swap_apply_of_ne_of_ne hac had,swap_apply_of_ne_of_ne hac.symm hbc.symm,
    swap_apply_of_ne_of_ne had.symm hbd.symm] at h
  exact h

theorem pair_skew_of_factor {f : Perm X → ℝ} (i j : X) (F : X → X → ℝ)
    (factor : ∀ σ, swapDifference f i j σ = F (σ i) (σ j)) (diagonal : ∀ x, F x x=0)
    (relabel : ∀ a b : X, a ≠ b → ∃ σ : Perm X, σ i=a ∧ σ j=b) (a b : X) :
    F a b = -F b a := by
  by_cases hab : a=b
  · subst b; simp [diagonal]
  obtain ⟨σ,hσi,hσj⟩ := relabel b a (Ne.symm hab)
  have h := difference_skew (f:=f) i j σ
  simpa only [factor,Equiv.Perm.mul_apply,swap_apply_left,swap_apply_right,hσi,hσj] using h


end OMA.Green4HighDegree
end

section
/- An elementary two-point factorization for functions on permutations. -/

namespace OMA.Green4HighDegree

open Equiv

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem pair_relabel (a b i j : X) (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Perm X, σ a = i ∧ σ b = j := by
  let s := Equiv.swap a i
  have ha : s a = i := Equiv.swap_apply_left _ _
  have hbi : s b ≠ i := fun h => hab (s.injective (ha.trans h.symm))
  refine ⟨Equiv.swap (s b) j * s, ?_, ?_⟩
  · rw [Perm.mul_apply, ha, Equiv.swap_apply_of_ne_of_ne hbi.symm hij]
  · exact Equiv.swap_apply_left _ _

/-- A permutation fixing both marked points is generated by swaps away from them. -/
theorem fixed_pair_invariant (w : Perm X → ℝ) (a b : X)
    (inv : ∀ (σ : Perm X) (i j : X), i ≠ a → i ≠ b → j ≠ a → j ≠ b →
      w (σ * Equiv.swap i j) = w σ)
    (σ g : Perm X) (ha : g a = a) (hb : g b = b) : w (σ*g) = w σ := by
  classical
  let p : X → Prop := fun x => x ≠ a ∧ x ≠ b
  have hg : g ∈ (Perm.ofSubtype : Perm (Subtype p) →* Perm X).range := by
    rw [Perm.mem_range_ofSubtype_iff]
    intro x hx
    have hn : g x ≠ x := Perm.mem_support.mp hx
    exact ⟨fun h => hn (h ▸ ha), fun h => hn (h ▸ hb)⟩
  obtain ⟨k,rfl⟩ := hg
  clear ha hb
  induction k using Perm.swap_induction_on' with
  | one => simp
  | mul_swap k i j _ ih =>
    rw [map_mul, Perm.ofSubtype_swap_eq, ← mul_assoc,
      inv _ _ _ i.property.1 i.property.2 j.property.1 j.property.2, ih]

theorem pair_fibre_eq (w : Perm X → ℝ) (a b : X)
    (inv : ∀ (σ : Perm X) (i j : X), i ≠ a → i ≠ b → j ≠ a → j ≠ b →
      w (σ * Equiv.swap i j) = w σ)
    (σ τ : Perm X) (ha : σ a = τ a) (hb : σ b = τ b) : w σ = w τ := by
  have fix {i : X} (h : σ i = τ i) : (σ⁻¹*τ) i = i := by
    simp [Perm.mul_apply, ← h]
  simpa only [mul_inv_cancel_left] using
    (fixed_pair_invariant w a b inv σ (σ⁻¹*τ) (fix ha) (fix hb)).symm

/-- The factor can be set to zero on the diagonal, which two distinct marked points never hit. -/
theorem pair_factor (w : Perm X → ℝ) (a b : X) (hab : a ≠ b)
    (inv : ∀ (σ : Perm X) (i j : X), i ≠ a → i ≠ b → j ≠ a → j ≠ b →
      w (σ * Equiv.swap i j) = w σ) :
    ∃ F : X → X → ℝ, (∀ i, F i i = 0) ∧ ∀ σ : Perm X, w σ = F (σ a) (σ b) := by
  classical
  let F (i j : X) : ℝ := if h : i ≠ j then w (Classical.choose (pair_relabel a b i j hab h)) else 0
  refine ⟨F, fun i => by simp [F], ?_⟩
  intro σ
  have h : σ a ≠ σ b := σ.injective.ne hab
  rw [show F (σ a) (σ b) = w (Classical.choose (pair_relabel a b (σ a) (σ b) hab h)) by simp [F,h]]
  obtain ⟨h₁,h₂⟩ := Classical.choose_spec (pair_relabel a b (σ a) (σ b) hab h)
  exact pair_fibre_eq w a b inv _ _ h₁.symm h₂.symm


end OMA.Green4HighDegree
end

section
/- A permutation function orthogonal to the one-point coordinates vanishes
when every swap difference is a one-coordinate gradient. -/

open Finset Equiv

namespace OMA.Green4HighDegree

variable {X : Type*} [Fintype X] [DecidableEq X]

def MarginalsZero (f : Perm X → ℝ) : Prop :=
  ∀ i j : X, (∑ σ : Perm X, if σ i = j then f σ else 0) = 0

theorem orthogonal_coordinate {f : Perm X → ℝ} (hm : MarginalsZero f) (i : X) (h : X → ℝ) :
    (∑ σ : Perm X, f σ * h (σ i)) = 0 := by
  classical
  calc
    _ = ∑ j : X, (∑ σ : Perm X, if σ i=j then f σ else 0) * h j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      simp [ite_mul]
    _ = ∑ j : X, 0 * h j := Finset.sum_congr rfl (fun j _ => congrArg (fun t : ℝ => t * h j) (hm i j))
    _ = 0 := by simp

theorem fixed_by_swap_of_gradient {f : Perm X → ℝ} (hm : MarginalsZero f) (i j : X)
    (h : X → ℝ) (hg : ∀ σ : Perm X, f σ - f (σ*swap i j) = h (σ i) - h (σ j))
    (σ : Perm X) : f (σ*swap i j) = f σ := by
  classical
  let s := swap i j
  have ortho : (∑ τ : Perm X, f τ * (f τ - f (τ*s))) = 0 := by
    change (∑ τ : Perm X, f τ * (f τ - f (τ*swap i j))) = 0
    simp_rw [hg, mul_sub, Finset.sum_sub_distrib,orthogonal_coordinate hm,sub_zero]
  have norm : (∑ τ : Perm X, f (τ*s)^2) = ∑ τ : Perm X, f τ^2 :=
    Equiv.sum_comp (Equiv.mulRight s) (fun τ => f τ^2)
  have sqzero : (∑ τ : Perm X, (f (τ*s)-f τ)^2) = 0 := by
    calc
      _ = ∑ τ : Perm X, ((f (τ*s))^2 - (f τ)^2 + 2 * (f τ * (f τ-f (τ*s)))) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,norm,ortho]; ring
  have eq := (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => sq_nonneg (f (τ*s)-f τ))).mp sqzero σ (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp eq)

theorem zero_of_swap_gradients [Nonempty X] (f : Perm X → ℝ) (hm : MarginalsZero f)
    (hgrad : ∀ i j : X, i≠j → ∃ h : X → ℝ, ∀ σ : Perm X,
      f σ - f (σ*swap i j) = h (σ i) - h (σ j)) : ∀ σ : Perm X, f σ = 0 := by
  classical
  have same (σ : Perm X) : f σ = f 1 := by
    induction σ using Equiv.Perm.swap_induction_on' with
    | one => rfl
    | mul_swap τ i j hne ih =>
      obtain ⟨h,hg⟩ := hgrad _ _ hne
      exact (fixed_by_swap_of_gradient hm i j h hg τ).trans ih
  have z := orthogonal_coordinate hm (Classical.arbitrary X) (fun _ => 1)
  simp_rw [mul_one,same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at z
  have cardpos : (0:ℝ) < Fintype.card (Perm X) := by exact_mod_cast Fintype.card_pos
  exact fun σ => (same σ).trans ((mul_eq_zero.mp z).resolve_left cardpos.ne')


end OMA.Green4HighDegree
end

section
/- An elementary characterization of alternating edge arrays with zero disjoint rectangles. -/

open Finset

namespace OMA.Green4HighDegree

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The mixed difference on disjoint row and column pairs. -/
def RectanglesZero (F : X → X → ℝ) : Prop := ∀ i j k l, i ≠ j → k ≠ l →
  i ≠ k → i ≠ l → j ≠ k → j ≠ l → F i k - F j k - F i l + F j l = 0

theorem edge_triangle (hm : 4 ≤ Fintype.card X) (F : X → X → ℝ)
    (skew : ∀ i j, F i j = -F j i) (rectangle : RectanglesZero F) (i j k : X) :
    F i j + F j k + F k i = 0 := by
  have diag (i : X) : F i i = 0 := by linarith only [skew i i]
  by_cases hij : i=j
  · subst j; linarith only [diag i,skew k i]
  by_cases hik : i=k
  · subst k; linarith only [diag i,skew i j]
  by_cases hjk : j=k
  · subst k; linarith only [diag j,skew i j]
  have sz : ({i,j,k}:Finset X).card < (Finset.univ : Finset X).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt Finset.card_le_three (by omega)
  obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card sz
  have hli : l≠i := fun h => hl (by simp [h])
  have hlj : l≠j := fun h => hl (by simp [h])
  have hlk : l≠k := fun h => hl (by simp [h])
  have r1 := rectangle i l j k hli.symm hjk hij hik hlj hlk
  have r2 := rectangle j i k l (Ne.symm hij) hlk.symm hjk hlj.symm hik hli.symm
  have r3 := rectangle l j i k hlj hik hli hlk (Ne.symm hij) hjk
  linarith only [r1,r2,r3,skew j i,skew k i,skew j l,skew l i]

theorem edge_gradient (hm : 4 ≤ Fintype.card X) (F : X → X → ℝ)
    (skew : ∀ i j, F i j = -F j i) (rectangle : RectanglesZero F) (base i j : X) :
    F i j = F i base - F j base := by
  linarith only [edge_triangle hm F skew rectangle i j base, skew base i]

/-- A centered alternating edge kernel cannot have degree one unless it vanishes. -/
theorem edge_zero_of_centered (hm : 4 ≤ Fintype.card X) (F : X → X → ℝ)
    (skew : ∀ i j, F i j = -F j i) (rectangle : RectanglesZero F)
    (rows : ∀ i, ∑ j, F i j = 0) (i j : X) : F i j = 0 := by
  have point (z : X) : F i z-F j z = F i j := (edge_gradient hm F skew rectangle z i j).symm
  have sum := Finset.sum_congr (s₁ := (univ : Finset X)) rfl (fun z _ => point z)
  rw [Finset.sum_sub_distrib, rows, rows] at sum
  simp only [sub_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  exact (mul_eq_zero.mp sum.symm).resolve_left (by exact_mod_cast (show Fintype.card X ≠ 0 by omega))


end OMA.Green4HighDegree
end

section
/- Vanishing disjoint differences force a permutation function with zero marginals to vanish. -/

open Equiv
namespace OMA.Green4HighDegree

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem gradient_of_double_swap (hm : 4 ≤ Fintype.card X) {f : Perm X → ℝ} (H : DoubleSwapZero f)
    (i j : X) (hij : i ≠ j) :
    ∃ h : X → ℝ, ∀ σ : Perm X, f σ - f (σ * swap i j) = h (σ i) - h (σ j) := by
  classical
  obtain ⟨F,hdiag,hfactor⟩ := pair_factor (swapDifference f i j) i j hij (difference_invariant H hij)
  have relabel := pair_relabel i j
  have rel : ∀ a b : X, a ≠ b → ∃ σ : Perm X, σ i = a ∧ σ j = b :=
    fun a b hab => relabel a b hij hab
  have skew := pair_skew_of_factor i j F hfactor hdiag rel
  have rect : RectanglesZero F := pair_rectangle_of_factor H i j F hfactor rel
  exact ⟨fun x => F x i, fun σ => (hfactor σ).trans (edge_gradient hm F skew rect i (σ i) (σ j))⟩

theorem zero_of_double_swap (hm : 4 ≤ Fintype.card X) (f : Perm X → ℝ)
    (hzero : MarginalsZero f) (H : DoubleSwapZero f) : ∀ σ, f σ = 0 := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  exact zero_of_swap_gradients f hzero (gradient_of_double_swap hm H)


end OMA.Green4HighDegree
end

section
/- The sign twist turns the high transposition-weight band into the degree-one case. -/

open Equiv Finset
namespace OMA.Green4HighDegree

variable {X : Type*} [Fintype X] [DecidableEq X]

def signTwist (f : Perm X → ℝ) (σ : Perm X) : ℝ := (Perm.sign σ : ℝ) * f σ

def DoubleSwapPlusZero (f : Perm X → ℝ) : Prop := ∀ (σ : Perm X) (a b c d : X),
  a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
  f σ + f (σ*swap a b) + f (σ*swap c d) + f ((σ*swap a b)*swap c d) = 0

theorem sign_twist_double {f : Perm X → ℝ} (hf : DoubleSwapPlusZero f) :
    DoubleSwapZero (signTwist f) := by
  intro σ a b c d hab hcd hac had hbc hbd
  have h := hf σ a b c d hab hcd hac had hbc hbd
  unfold signTwist
  simp [Perm.sign_mul, Perm.sign_swap hab,Perm.sign_swap hcd]
  linear_combination (Perm.sign σ : ℝ) * h

theorem zero_of_double_swap_plus (hm : 4 ≤ Fintype.card X) (f : Perm X → ℝ)
    (hzero : MarginalsZero (signTwist f)) (H : DoubleSwapPlusZero f) : ∀ σ, f σ = 0 := by
  intro σ
  have hx := zero_of_double_swap hm _ hzero (sign_twist_double H) σ
  have hs : (Perm.sign σ : ℝ) ≠ 0 := by exact_mod_cast (Perm.sign σ).ne_zero
  exact (mul_eq_zero.mp hx).resolve_left hs

end OMA.Green4HighDegree
end

section
/- The sign twist interchanges low and high transposition characters and
preserves the zero one-point constraints on each parity. -/

open Finset Equiv

namespace OMA.Green4IndexTwo

variable {X : Type*} [Fintype X] [DecidableEq X]
abbrev Permutation (X : Type*) := Equiv.Perm X

def parity (g : Permutation X) : ℝ := ((Equiv.Perm.sign g : ℤˣ) : ℤ)

theorem parity_mul (g t : Permutation X) : parity (g*t) = parity g * parity t := by
  simp [parity]

theorem parity_eq_one {g : Permutation X} (h : Equiv.Perm.sign g = 1) : parity g = 1 := by
  simp [parity,h]

theorem parity_eq_neg_one {g : Permutation X} (h : Equiv.Perm.sign g = -1) : parity g = -1 := by
  simp [parity,h]

theorem parity_sq (g : Permutation X) : parity g * parity g = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
  · simp [parity_eq_one h]
  · simp [parity_eq_neg_one h]

def twist (f : Permutation X → ℝ) : Permutation X → ℝ := fun g => parity g * f g

theorem twist_involutive : Function.Involutive (twist (X := X)) := by
  intro f
  funext g
  simp only [twist, ← mul_assoc, parity_sq, one_mul]

def twistEquiv : (Permutation X → ℝ) ≃ₗ[ℝ] (Permutation X → ℝ) where
  toFun := twist
  invFun := twist
  left_inv := twist_involutive
  right_inv := twist_involutive
  map_add' f b := funext fun g => mul_add _ _ _
  map_smul' c f := by
    funext g
    change parity g*(c*f g) = c*(parity g*f g)
    ring

theorem right_twist (t : Permutation X) (f : Permutation X → ℝ) :
    (fun g => twist f (g*t)) = parity t • twist (fun g => f (g*t)) := by
  funext g
  change parity (g*t) * f (g*t) = parity t * (parity g * f (g*t))
  rw [parity_mul]
  ring

theorem twist_stable (W : Submodule ℝ (Permutation X → ℝ))
    (hs : ∀ (t : Permutation X) (f : Permutation X → ℝ), f ∈ W → (fun g => f (g*t)) ∈ W)
    (t : Permutation X) (F : Permutation X → ℝ) (hF : F ∈ W.map twistEquiv.toLinearMap) :
    (fun g => F (g*t)) ∈ W.map twistEquiv.toLinearMap := by
  rcases hF with ⟨f,hf,rfl⟩
  change (fun g => twist f (g*t)) ∈ _
  rw [right_twist]
  exact Submodule.smul_mem _ _ ⟨_,hs t f hf,rfl⟩

/-- Both lanes of the one-coordinate constraints vanish, so their sum and difference do. -/
theorem ordinary_and_twisted_marginals (f : Permutation X → ℝ)
    (h : ∀ (ε : ℤˣ) (i j : X), (∑ g : Permutation X,
      if Equiv.Perm.sign g = ε ∧ g i=j then f g else 0) = 0) (i j : X) :
    (∑ g : Permutation X, if g i=j then f g else 0) = 0 ∧
    (∑ g : Permutation X, if g i=j then twist f g else 0) = 0 := by
  classical
  let e (g : Permutation X) : ℝ := if Equiv.Perm.sign g = 1 ∧ g i=j then f g else 0
  let o (g : Permutation X) : ℝ := if Equiv.Perm.sign g = -1 ∧ g i=j then f g else 0
  have he : ∑ g, e g = 0 := h 1 i j
  have ho : ∑ g, o g = 0 := h (-1) i j
  have pt (g : Permutation X) :
      (if g i=j then f g else 0) = e g + o g ∧
      (if g i=j then twist f g else 0) = e g - o g := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with s | s <;> by_cases q : g i=j <;>
      simp [e,o,twist,parity,s,q]
  constructor
  · simp_rw [fun g => (pt g).1, Finset.sum_add_distrib, he, ho, add_zero]
  · simp_rw [fun g => (pt g).2, Finset.sum_sub_distrib, he, ho, sub_zero]

/-- A double positive difference for two odd elements becomes the ordinary
double negative difference after applying the sign character. -/
theorem twist_double_difference (f : Permutation X → ℝ) (g t r : Permutation X)
    (ht : Equiv.Perm.sign t = -1) (hr : Equiv.Perm.sign r = -1) :
    twist f g - twist f (g*t) - twist f (g*r) + twist f (g*t*r) =
      parity g * (f g + f (g*t) + f (g*r) + f (g*t*r)) := by
  simp only [twist,parity_mul,parity_eq_neg_one ht,parity_eq_neg_one hr]
  ring


end OMA.Green4IndexTwo
end

section
/- Right translation on an invariant function space and the two sign components
of its one-point marginal constraints. -/

open Equiv Finset

namespace OMA.Green4HighDegree

variable {X : Type*}

def rightRep (W : Submodule ℝ (Perm X → ℝ))
    (stable : ∀ (t : Perm X) (x : Perm X → ℝ), x ∈ W → (fun g => x (g*t)) ∈ W) :
    Perm X →* Module.End ℝ W where
  toFun t := {
    toFun := fun x => ⟨fun g => x.val (g*t),stable t x.val x.property⟩
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext g
    simp only [mul_one]
    rfl
  map_mul' t s := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext g
    change x.val (g*(t*s)) = x.val ((g*t)*s)
    rw [mul_assoc]

theorem rightRep_apply (W : Submodule ℝ (Perm X → ℝ))
    (stable : ∀ (t : Perm X) (x : Perm X → ℝ), x ∈ W → (fun g => x (g*t)) ∈ W)
    (t : Perm X) (x : W) (g : Perm X) : (rightRep W stable t x).val g = x.val (g*t) := rfl

theorem marginals_of_parity [Fintype X] [DecidableEq X] (f : Perm X → ℝ)
    (h : ∀ (ε : ℤˣ) (i j : X), (∑ g : Perm X,
      if Equiv.Perm.sign g = ε ∧ g i=j then f g else 0) = 0) :
    MarginalsZero f ∧ MarginalsZero (signTwist f) := by
  exact ⟨fun i j => (OMA.Green4IndexTwo.ordinary_and_twisted_marginals f h i j).1,
    fun i j => (OMA.Green4IndexTwo.ordinary_and_twisted_marginals f h i j).2⟩


end OMA.Green4HighDegree
end

section
/- Transport a two-swap identity on the entire translate orbit to any ordered disjoint pair. -/

open Equiv
namespace OMA.Green4HighDegree

variable {X : Type*} [Fintype X] [DecidableEq X]

def FourDistinct (a b c d : X) : Prop := a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d

private def quad (a b c d : X) (h : FourDistinct a b c d) : Fin 4 ↪ X where
  toFun := ![a,b,c,d]
  inj' := by
    obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := h
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all

theorem four_relabel (a b c d p q r s : X) (h : FourDistinct a b c d) (h' : FourDistinct p q r s) :
    ∃ τ : Perm X, τ a=p ∧ τ b=q ∧ τ c=r ∧ τ d=s := by
  letI : MulAction.IsMultiplyPretransitive (Perm X) X 4 := Perm.isMultiplyPretransitive X 4
  obtain ⟨τ,ht⟩ := MulAction.exists_smul_eq (M := Perm X) (quad a b c d h) (quad p q r s h')
  exact ⟨τ,DFunLike.congr_fun ht (0:Fin 4),DFunLike.congr_fun ht (1:Fin 4),
    DFunLike.congr_fun ht (2:Fin 4),DFunLike.congr_fun ht (3:Fin 4)⟩

def mixedAt (sign : ℝ) (f : Perm X → ℝ) (σ : Perm X) (a b c d : X) : ℝ :=
  f σ + sign * f (σ*swap a b) + sign * f (σ*swap c d) + f ((σ*swap a b)*swap c d)

theorem mixed_transport (sign : ℝ) (f : Perm X → ℝ) (p q r s : X) (h' : FourDistinct p q r s)
    (fixed : ∀ τ σ : Perm X, mixedAt sign (fun γ => f (γ*τ)) σ p q r s = 0)
    (σ : Perm X) (a b c d : X) (h : FourDistinct a b c d) : mixedAt sign f σ a b c d = 0 := by
  obtain ⟨τ,rfl,rfl,rfl,rfl⟩ := four_relabel a b c d p q r s h h'
  have H := fixed τ (σ*τ⁻¹)
  have conj (i j : X) : swap (τ i) (τ j) = τ*swap i j*τ⁻¹ := Equiv.swap_apply_apply τ i j
  simpa [mixedAt,conj,mul_assoc] using H

theorem mixed_minus_orbit (f : Perm X → ℝ) (p q r s : X) (h' : FourDistinct p q r s)
    (fixed : ∀ τ σ : Perm X, mixedAt (-1) (fun γ => f (γ*τ)) σ p q r s = 0) :
    DoubleSwapZero f := by
  intro σ a b c d hab hcd hac had hbc hbd
  simpa [mixedAt,sub_eq_add_neg] using
    mixed_transport (-1) f p q r s h' fixed σ a b c d ⟨hab,hac,had,hbc,hbd,hcd⟩

theorem mixed_plus_orbit (f : Perm X → ℝ) (p q r s : X) (h' : FourDistinct p q r s)
    (fixed : ∀ τ σ : Perm X, mixedAt 1 (fun γ => f (γ*τ)) σ p q r s = 0) :
    DoubleSwapPlusZero f := by
  intro σ a b c d hab hcd hac had hbc hbd
  simpa [mixedAt] using mixed_transport 1 f p q r s h' fixed σ a b c d ⟨hab,hac,had,hbc,hbd,hcd⟩

end OMA.Green4HighDegree
end

section
/- Pointwise evaluation of a two-flip operator on the right regular representation. -/

open Equiv OMA.GreenMatching
namespace OMA.Green4HighDegree

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

omit [DecidableEq ι] [DecidableEq β] in
theorem matching_four_distinct {i j : ι} (hij : i ≠ j) :
    FourDistinct (X := MatchPoint ι β) (.inl (i,false)) (.inl (i,true)) (.inl (j,false)) (.inl (j,true)) := by
  simp [FourDistinct,hij]

section Operators

variable (V : Submodule ℝ (Perm (MatchPoint ι β) → ℝ))
variable (ρ : Perm (MatchPoint ι β) →* Module.End ℝ V)
variable (heval : ∀ (g : Perm (MatchPoint ι β)) (v : V) (σ : Perm (MatchPoint ι β)),
    ((ρ g v : V) : Perm (MatchPoint ι β) → ℝ) σ = (v : Perm (MatchPoint ι β) → ℝ) (σ*g))

include heval

theorem flip_test_minus (i j : ι) (v : V)
    (h : ((1 - ρ (OMA.GreenMatching.flip (β := β) i)) * (1 - ρ (OMA.GreenMatching.flip (β := β) j)) : Module.End ℝ V) v = 0)
    (σ : Perm (MatchPoint ι β)) :
    mixedAt (-1) v.val σ (.inl (i,false)) (.inl (i,true)) (.inl (j,false)) (.inl (j,true)) = 0 := by
  change v - ρ (OMA.GreenMatching.flip (β := β) j) v - ρ (OMA.GreenMatching.flip (β := β) i) (v - ρ (OMA.GreenMatching.flip (β := β) j) v) = 0 at h
  rw [map_sub] at h
  have pv := congrArg (fun u : V => u.val σ) h
  change v.val σ - (ρ (OMA.GreenMatching.flip (β := β) j) v).val σ - ((ρ (OMA.GreenMatching.flip (β := β) i) v).val σ - (ρ (OMA.GreenMatching.flip (β := β) i) (ρ (OMA.GreenMatching.flip (β := β) j) v)).val σ) = 0 at pv
  simp only [heval] at pv
  change v.val σ + (-1)*v.val (σ*OMA.GreenMatching.flip (β := β) i) + (-1)*v.val (σ*OMA.GreenMatching.flip (β := β) j) + v.val ((σ*OMA.GreenMatching.flip (β := β) i)*OMA.GreenMatching.flip (β := β) j) = 0
  linarith only [pv]

theorem flip_test_plus (i j : ι) (v : V)
    (h : ((1 + ρ (OMA.GreenMatching.flip (β := β) i)) * (1 + ρ (OMA.GreenMatching.flip (β := β) j)) : Module.End ℝ V) v = 0)
    (σ : Perm (MatchPoint ι β)) :
    mixedAt 1 v.val σ (.inl (i,false)) (.inl (i,true)) (.inl (j,false)) (.inl (j,true)) = 0 := by
  change v + ρ (OMA.GreenMatching.flip (β := β) j) v + ρ (OMA.GreenMatching.flip (β := β) i) (v + ρ (OMA.GreenMatching.flip (β := β) j) v) = 0 at h
  rw [map_add] at h
  have pv := congrArg (fun u : V => u.val σ) h
  change v.val σ + (ρ (OMA.GreenMatching.flip (β := β) j) v).val σ + ((ρ (OMA.GreenMatching.flip (β := β) i) v).val σ + (ρ (OMA.GreenMatching.flip (β := β) i) (ρ (OMA.GreenMatching.flip (β := β) j) v)).val σ) = 0 at pv
  simp only [heval] at pv
  change v.val σ + 1*v.val (σ*OMA.GreenMatching.flip (β := β) i) + 1*v.val (σ*OMA.GreenMatching.flip (β := β) j) + v.val ((σ*OMA.GreenMatching.flip (β := β) i)*OMA.GreenMatching.flip (β := β) j) = 0
  linarith only [pv]

end Operators


end OMA.Green4HighDegree
end

section
/- Relabel the domain of a permutation without changing the dimension,
right translates, or parity-refined coordinate sums of a subspace. -/

open Equiv Finset

namespace OMA.Green4IndexTwo

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def relabel (e : X ≃ Y) : (Equiv.Perm X → ℝ) ≃ₗ[ℝ] (Equiv.Perm Y → ℝ) where
  toFun f := fun g => f (e.permCongr.symm g)
  invFun f := fun g => f (e.permCongr g)
  left_inv f := by funext g; exact congrArg f (e.permCongr.symm_apply_apply g)
  right_inv f := by funext g; exact congrArg f (e.permCongr.apply_symm_apply g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem perm_mul_relabel (e : X ≃ Y) (g t : Equiv.Perm X) :
    e.permCongr (g*t) = e.permCongr g * e.permCongr t := by
  ext i
  simp [Equiv.Perm.mul_apply]

theorem relabel_right (e : X ≃ Y) (f : Equiv.Perm X → ℝ) (t : Equiv.Perm Y) :
    (fun g => relabel e f (g*t)) =
      relabel e (fun g => f (g * e.permCongr.symm t)) := by
  funext g
  change f (e.symm.permCongr (g*t)) = f (e.symm.permCongr g * e.symm.permCongr t)
  rw [perm_mul_relabel]

theorem relabel_marginal (e : X ≃ Y) (f : Equiv.Perm X → ℝ)
    (ε : ℤˣ) (i j : Y) :
    (∑ g : Equiv.Perm Y, if Equiv.Perm.sign g = ε ∧ g i = j then relabel e f g else 0) =
    ∑ h : Equiv.Perm X, if Equiv.Perm.sign h = ε ∧ h (e.symm i) = e.symm j then f h else 0 := by
  classical
  calc
    _ = ∑ h : Equiv.Perm X, if Equiv.Perm.sign (e.permCongr h) = ε ∧ e.permCongr h i = j
        then relabel e f (e.permCongr h) else 0 :=
      (Equiv.sum_comp e.permCongr (fun g => if Equiv.Perm.sign g = ε ∧ g i = j then relabel e f g else 0)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      have cond : e.permCongr h i = j ↔ h (e.symm i) = e.symm j := by
        change e (h (e.symm i)) = j ↔ _
        exact e.apply_eq_iff_eq_symm_apply
      have val : relabel e f (e.permCongr h) = f h := congrArg f (e.permCongr.symm_apply_apply h)
      simp only [Equiv.Perm.sign_permCongr, cond, val]

def SymmetricDimensionFloor (X : Type*) [Fintype X] [DecidableEq X] (d : ℕ) : Prop :=
  ∀ V : Submodule ℝ (Equiv.Perm X → ℝ), V ≠ ⊥ →
    (∀ (t : Equiv.Perm X) (f : Equiv.Perm X → ℝ), f ∈ V → (fun g => f (g*t)) ∈ V) →
    (∀ f ∈ V, ∀ (ε : ℤˣ) (i j : X), (∑ g : Equiv.Perm X,
      if Equiv.Perm.sign g = ε ∧ g i=j then f g else 0) = 0) → d ≤ Module.finrank ℝ V

theorem symmetric_floor_relabel (e : X ≃ Y) (d : ℕ)
    (floorY : SymmetricDimensionFloor Y d) : SymmetricDimensionFloor X d := by
  intro V hV stable marg
  let F := relabel e
  let U := V.map F.toLinearMap
  have dim : Module.finrank ℝ U = Module.finrank ℝ V := LinearEquiv.finrank_map_eq F V
  have hU : U ≠ ⊥ := by
    intro hb
    apply hV (eq_bot_iff.mpr ?_)
    intro f hf
    have hu : F f ∈ U := ⟨_,hf,rfl⟩
    rw [hb,Submodule.mem_bot] at hu
    rw [Submodule.mem_bot]
    exact F.injective (hu.trans F.map_zero.symm)
  rw [← dim]
  apply floorY U hU
  · intro t b hb
    rcases hb with ⟨f,hf,rfl⟩
    change (fun g => relabel e f (g*t)) ∈ U
    rw [relabel_right]
    exact ⟨_,stable _ f hf,rfl⟩
  · intro b hb ε i j
    rcases hb with ⟨f,hf,rfl⟩
    exact (relabel_marginal e f ε i j).trans (marg f hf ε _ _)


end OMA.Green4IndexTwo
end

section
/- A quadratic dimension gap on the right regular representation of a symmetric group,
outside the permutation module and its sign twist. The proof uses only a matching
of disjoint swaps and the four-point rigidity of their second differences. -/

open Equiv OMA.GreenMatching
namespace OMA.Green4HighDegree

theorem symmetric_matching_floor (ι β : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] (hk : 5 ≤ Fintype.card ι) :
    OMA.Green4IndexTwo.SymmetricDimensionFloor (MatchPoint ι β) ((Fintype.card ι).choose 2) := by
  classical
  intro W hW stable marg
  by_contra! small
  let X := MatchPoint ι β
  let ρ : Perm X →* Module.End ℝ W := rightRep W stable
  let T : ι → Module.End ℝ W := fun i => ρ (flip i)
  have evalR (t : Perm X) (v : W) (g : Perm X) : (ρ t v).val g = v.val (g*t) := rfl
  have hx : 4 ≤ Fintype.card X := by
    simp only [X,MatchPoint,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
    omega
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  have four := matching_four_distinct (β := β) hij
  obtain ⟨sumBands,lowStable,highStable⟩ := matching_bands ρ hk small
  have lowZero : lowSpace T ≤ ⊥ := by
    intro v hv
    apply (Submodule.mem_bot ℝ).mpr
    apply Subtype.ext
    funext σ
    apply zero_of_double_swap hx v.val (marginals_of_parity v.val (marg v.val v.property)).1 _ σ
    apply mixed_minus_orbit v.val _ _ _ _ four
    intro τ g
    exact flip_test_minus W ρ evalR i j (ρ τ v) (low_double T hij (lowStable τ v hv)) g
  have highZero : highSpace T ≤ ⊥ := by
    intro v hv
    apply (Submodule.mem_bot ℝ).mpr
    apply Subtype.ext
    funext σ
    apply zero_of_double_swap_plus hx v.val (marginals_of_parity v.val (marg v.val v.property)).2 _ σ
    apply mixed_plus_orbit v.val _ _ _ _ four
    intro τ g
    exact flip_test_plus W ρ evalR i j (ρ τ v) (high_double T hij (highStable τ v hv)) g
  have trivial : (⊤ : Submodule ℝ W) ≤ ⊥ := sumBands ▸ sup_le lowZero highZero
  apply hW (eq_bot_iff.mpr ?_)
  intro f hf
  have h : (⟨f,hf⟩ : W) = 0 := (Submodule.mem_bot ℝ).mp
    (trivial (Submodule.mem_top : (⟨f,hf⟩ : W) ∈ (⊤ : Submodule ℝ W)))
  exact (Submodule.mem_bot ℝ).mpr (congrArg Subtype.val h)


end OMA.Green4HighDegree
end

section
/- Induct spaces of right translates across a subgroup of index two.
The construction is the subspace of functions all of whose right-coset
charts belong to the original space, so right-translation invariance is exact. -/

open Finset Equiv

namespace OMA.Green4IndexTwo

variable {G : Type*} [Group G] (H : Subgroup G)

def chart (t : G) (f : G → ℝ) : H → ℝ := fun h => f (h.val*t)

def induced (W : Submodule ℝ (H → ℝ)) : Submodule ℝ (G → ℝ) where
  carrier := {f | ∀ t, chart H t f ∈ W}
  zero_mem' := fun _ => W.zero_mem
  add_mem' := fun hf hg t => W.add_mem (hf t) (hg t)
  smul_mem' := fun c _ hf t => W.smul_mem c (hf t)

theorem right_mem (W : Submodule ℝ (H → ℝ)) {f : G → ℝ} (hf : f ∈ induced H W) (t : G) :
    (fun g => f (g*t)) ∈ induced H W := by
  intro p
  change (fun h : H => f ((h.val*p)*t)) ∈ W
  simp_rw [mul_assoc]
  exact hf (p*t)

noncomputable def extend (f : H → ℝ) (x : G) : ℝ := by
  classical
  exact if hx : x ∈ H then f ⟨x,hx⟩ else 0

@[simp] theorem extend_coe (f : H → ℝ) (x : H) : extend H f x.val = f x := by
  simp [extend, x.property]

theorem extend_mem (W : Submodule ℝ (H → ℝ))
    (stable : ∀ (s : H) (f : H → ℝ), f ∈ W → (fun h : H => f (h*s)) ∈ W)
    {f : H → ℝ} (hf : f ∈ W) : extend H f ∈ induced H W := by
  classical
  intro t
  by_cases ht : t ∈ H
  · let s : H := ⟨t,ht⟩
    have eq : chart H t (extend H f) = fun h => f (h*s) := by
      funext h
      exact extend_coe H f (h*s)
    rw [eq]
    exact stable s f hf
  · have eq : chart H t (extend H f) = 0 := by
      funext h
      have hnot : h.val*t ∉ H := by
        intro hh
        exact ht ((H.mul_mem_cancel_left h.property).mp hh)
      simp [chart, extend, hnot]
    rw [eq]
    exact W.zero_mem

theorem induced_nonzero (W : Submodule ℝ (H → ℝ)) (hW : W ≠ ⊥)
    (stable : ∀ (s : H) (f : H → ℝ), f ∈ W → (fun h : H => f (h*s)) ∈ W) :
    induced H W ≠ ⊥ := by
  intro zero
  apply hW (eq_bot_iff.mpr ?_)
  intro f hf
  have hh := extend_mem H W stable hf
  rw [zero, Submodule.mem_bot] at hh
  rw [Submodule.mem_bot]
  funext x
  simpa using congrFun hh x.val

/-- The chart at 1 and a representative of the other right coset give
an injective map into two copies of the source space. -/
noncomputable def pairCharts (W : Submodule ℝ (H → ℝ)) (s : G) :
    induced H W →ₗ[ℝ] W × W where
  toFun f := (⟨chart H 1 f.val, f.property 1⟩, ⟨chart H s f.val, f.property s⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pairCharts_injective (W : Submodule ℝ (H → ℝ)) (s : G)
    (cover : ∀ g : G, g ∈ H ∨ g*s⁻¹ ∈ H) : Function.Injective (pairCharts H W s) := by
  intro f b eq
  apply Subtype.ext
  funext g
  rcases cover g with h | h
  · have hh := congrArg (fun p : W × W => p.1.val ⟨g,h⟩) eq
    change f.val (g*1) = b.val (g*1) at hh
    simpa only [mul_one] using hh
  · have hh := congrArg (fun p : W × W => p.2.val ⟨g*s⁻¹,h⟩) eq
    change f.val ((g*s⁻¹)*s) = b.val ((g*s⁻¹)*s) at hh
    simpa only [inv_mul_cancel_right] using hh

theorem dim_le_twice [Fintype G] (W : Submodule ℝ (H → ℝ)) (s : G)
    (cover : ∀ g : G, g ∈ H ∨ g*s⁻¹ ∈ H) :
    Module.finrank ℝ (induced H W) ≤ 2 * Module.finrank ℝ W := by
  have b := LinearMap.finrank_le_finrank_of_injective (pairCharts_injective H W s cover)
  rw [Module.finrank_prod] at b
  omega

theorem chart_marginals {X : Type*} [MulAction G X] [DecidableEq X] [Fintype H]
    (W : Submodule ℝ (H → ℝ))
    (marg : ∀ f ∈ W, ∀ i j : X, (∑ h : H, if h.val • i = j then f h else 0) = 0)
    {F : G → ℝ} (hF : F ∈ induced H W) (r : G) (i j : X) :
    (∑ h : H, if (h.val*r) • i = j then F (h.val*r) else 0) = 0 := by
  simpa only [mul_smul,chart] using marg (chart H r F) (hF r) (r • i) j

theorem alternating_cover {X : Type*} [Fintype X] [DecidableEq X] (s : Equiv.Perm X)
    (hs : Equiv.Perm.sign s = -1) (g : Equiv.Perm X) :
    g ∈ alternatingGroup X ∨ g*s⁻¹ ∈ alternatingGroup X := by
  by_cases hg : Equiv.Perm.sign g = 1
  · exact Or.inl (Equiv.Perm.mem_alternatingGroup.mpr hg)
  · right
    have hg' := Int.units_eq_one_or (Equiv.Perm.sign g)
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hs, hg'.resolve_left hg]
    norm_num


end OMA.Green4IndexTwo


/- Restriction of finite permutation sums to either parity, by a coset chart. -/

open Finset
open scoped Classical

namespace OMA.Green4IndexTwo

section Cosets

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]

theorem sum_on_right_coset (r : G) (f : G → ℝ) :
    (∑ g : G, if g * r⁻¹ ∈ H then f g else 0) = ∑ h : H, f (h.val*r) := by
  classical
  calc
    _ = ∑ k : G, if k ∈ H then f (k*r) else 0 := by
      simpa using (Equiv.sum_comp (Equiv.mulRight r) (fun g => if g*r⁻¹ ∈ H then f g else 0)).symm
    _ = _ := by
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ H) (fun k : G => if k ∈ H then f (k*r) else 0)]
      have hz : (∑ k : {x : G // x ∉ H}, if k.val ∈ H then f (k.val*r) else 0) = 0 :=
        Finset.sum_eq_zero (fun k _ => if_neg k.property)
      rw [hz, add_zero]
      exact Finset.sum_congr (by ext; simp) (fun k _ => if_pos k.property)

end Cosets

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem sign_coordinate_sum (F : Equiv.Perm X → ℝ)
    (charts : ∀ (r : Equiv.Perm X) (i j : X),
      (∑ h : alternatingGroup X, if ((h.val*r) i = j) then F (h.val*r) else 0) = 0)
    (ε : ℤˣ) (i j : X) :
    (∑ g : Equiv.Perm X, if Equiv.Perm.sign g = ε ∧ g i = j then F g else 0) = 0 := by
  classical
  by_cases hr : ∃ r : Equiv.Perm X, Equiv.Perm.sign r = ε
  · obtain ⟨r,rfl⟩ := hr
    calc
      _ = ∑ g : Equiv.Perm X, if g*r⁻¹ ∈ alternatingGroup X then (if g i=j then F g else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro g _
        have test : g*r⁻¹ ∈ alternatingGroup X ↔ Equiv.Perm.sign g = Equiv.Perm.sign r := by
          simp only [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, mul_inv_eq_one]
        by_cases hg : Equiv.Perm.sign g = Equiv.Perm.sign r <;> simp [test,hg]
      _ = _ := (sum_on_right_coset (alternatingGroup X) r (fun g => if g i=j then F g else 0)).trans (charts r i j)
  · exact Finset.sum_eq_zero fun g _ => if_neg fun hg => hr ⟨g,hg.1⟩

theorem parity_coordinate_sum (F : Equiv.Perm X → ℝ)
    (charts : ∀ (r : Equiv.Perm X) (i j : X),
      (∑ h : alternatingGroup X, if ((h.val*r) i = j) then F (h.val*r) else 0) = 0)
    (b : Bool) (i j : X) :
    (∑ g : Equiv.Perm X, if (g ∈ alternatingGroup X ↔ b = true) ∧ g i=j then F g else 0) = 0 := by
  classical
  cases b with
  | true => simpa using sign_coordinate_sum F charts 1 i j
  | false =>
    have parity (g : Equiv.Perm X) : g ∉ alternatingGroup X ↔ Equiv.Perm.sign g = -1 := by
      rw [Equiv.Perm.mem_alternatingGroup]
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]
    have key (g : Equiv.Perm X) : (g ∈ alternatingGroup X ↔ false = true) ↔ Equiv.Perm.sign g = -1 := by
      simpa only [Bool.false_eq_true, iff_false] using parity g
    simp_rw [key]
    exact sign_coordinate_sum F charts (-1) i j


end OMA.Green4IndexTwo

namespace OMA.Green4IndexTwo

open Finset Equiv

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Lift a nonzero right-translation-stable space from the alternating group
to the symmetric group, preserving one-point vanishing on each parity. -/
theorem alternating_lift (a b : X) (hab : a ≠ b)
    (W : Submodule ℝ (alternatingGroup X → ℝ)) (hW : W ≠ ⊥)
    (stable : ∀ (t : alternatingGroup X) (f : alternatingGroup X → ℝ), f ∈ W →
      (fun h => f (h*t)) ∈ W)
    (marg : ∀ f ∈ W, ∀ i j : X,
      (∑ h : alternatingGroup X, if h.val i = j then f h else 0) = 0) :
    ∃ V : Submodule ℝ (Equiv.Perm X → ℝ), V ≠ ⊥ ∧
      (∀ (t : Equiv.Perm X) (f : Equiv.Perm X → ℝ), f ∈ V → (fun g => f (g*t)) ∈ V) ∧
      (∀ f ∈ V, ∀ (ε : ℤˣ) (i j : X),
        (∑ g : Equiv.Perm X, if Equiv.Perm.sign g = ε ∧ g i = j then f g else 0) = 0) ∧
      Module.finrank ℝ V ≤ 2 * Module.finrank ℝ W := by
  classical
  let H := alternatingGroup X
  refine ⟨induced H W, induced_nonzero H W hW stable, fun t f hf => right_mem H W hf t, ?_, ?_⟩
  · intro f hf ε i j
    apply sign_coordinate_sum f _ ε i j
    intro r u v
    exact chart_marginals H W marg hf r u v
  · exact dim_le_twice H W (Equiv.swap a b) (alternating_cover _ (Equiv.Perm.sign_swap hab))

/-- A lower bound on every nonzero high subspace of the symmetric regular
representation implies half that bound for the alternating regular representation. -/
theorem alternating_gap_of_symmetric (a b : X) (hab : a ≠ b) (d : ℕ)
    (symmetric : ∀ V : Submodule ℝ (Equiv.Perm X → ℝ), V ≠ ⊥ →
      (∀ (t : Equiv.Perm X) (f : Equiv.Perm X → ℝ), f ∈ V → (fun g => f (g*t)) ∈ V) →
      (∀ f ∈ V, ∀ (ε : ℤˣ) (i j : X),
        (∑ g : Equiv.Perm X, if Equiv.Perm.sign g = ε ∧ g i = j then f g else 0) = 0) →
      d ≤ Module.finrank ℝ V)
    (W : Submodule ℝ (alternatingGroup X → ℝ)) (hW : W ≠ ⊥)
    (stable : ∀ (t : alternatingGroup X) (f : alternatingGroup X → ℝ), f ∈ W →
      (fun h => f (h*t)) ∈ W)
    (marg : ∀ f ∈ W, ∀ i j : X,
      (∑ h : alternatingGroup X, if h.val i = j then f h else 0) = 0) :
    d ≤ 2 * Module.finrank ℝ W := by
  obtain ⟨V,hV,hs,hm,hd⟩ := alternating_lift a b hab W hW stable marg
  exact (symmetric V hV hs hm).trans hd


end OMA.Green4IndexTwo
end

section
/- Split a finite permutation alphabet into disjoint pairs and an optional last label. -/

namespace OMA.Green4IndexTwo

def matchAlphabet (m : ℕ) : Fin m ≃ ((Fin (m/2) × Bool) ⊕ Fin (m%2)) :=
  let pairs : Fin ((m/2)*2) ≃ (Fin (m/2) × Bool) :=
    finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finTwoEquiv)
  let dimensions : m = (m/2)*2 + m%2 := by omega
  ((finCongr dimensions).trans finSumFinEquiv.symm).trans (pairs.sumCongr (Equiv.refl _))

theorem card_matchAlphabet (m : ℕ) : Fintype.card ((Fin (m/2) × Bool) ⊕ Fin (m%2)) = m := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr (matchAlphabet m)).symm

/-- Two-element subsets of the matching already give a quadratic lower bound. -/
theorem sq_le_sixteen_mul_choose_half {m : ℕ} (hm : 8 ≤ m) : m^2 ≤ 16 * (m/2).choose 2 := by
  let k := m/2
  have hk : 4 ≤ k := by dsimp [k]; omega
  have htop : m ≤ 2*k+1 := by dsimp [k]; omega
  calc
    m^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left htop 2
    _ ≤ 16 * k.choose 2 := by
      obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hk
      rw [hq]
      have hf : (4+q)*(3+q) ≤ 2*(4+q).choose 2+1 := by
        rw [Nat.choose_two_right,show 4+q-1=3+q by omega]
        omega
      nlinarith only [hf,Nat.zero_le q,Nat.zero_le (q*q)]


end OMA.Green4IndexTwo
end

section
namespace OMA.Green4IndexTwo

open Equiv Finset

/-- A matching-band floor on the paired alphabet suffices for the required
quadratic dimension bound on every alternating-group high subspace. -/
theorem alternating_quadratic_floor {m : ℕ} (hm : 8 ≤ m)
    (paired : SymmetricDimensionFloor ((Fin (m/2) × Bool) ⊕ Fin (m%2)) ((m/2).choose 2))
    (W : Submodule ℝ (alternatingGroup (Fin m) → ℝ)) (hW : W ≠ ⊥)
    (stable : ∀ (t : alternatingGroup (Fin m)) (f : alternatingGroup (Fin m) → ℝ),
      f ∈ W → (fun h => f (h*t)) ∈ W)
    (marg : ∀ f ∈ W, ∀ i j : Fin m, (∑ h : alternatingGroup (Fin m),
      if h.val i=j then f h else 0) = 0) :
    m^2 ≤ 32 * Module.finrank ℝ W := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b] at this
  have floor := symmetric_floor_relabel (matchAlphabet m) _ paired
  have lower := alternating_gap_of_symmetric a b hab _ floor W hW stable marg
  have scaled := sq_le_sixteen_mul_choose_half hm
  omega


end OMA.Green4IndexTwo
end

section
/- Quadratic dimension floor for the high part of the real alternating
regular representation. -/

open Equiv Finset

namespace OMA.Green4HighDegree

theorem alternating_regular_high_gap {m : ℕ} (hm : 10 ≤ m)
    (W : Submodule ℝ (alternatingGroup (Fin m) → ℝ)) (hW : W ≠ ⊥)
    (stable : ∀ (t : alternatingGroup (Fin m)) (f : alternatingGroup (Fin m) → ℝ),
      f ∈ W → (fun h => f (h*t)) ∈ W)
    (marg : ∀ f ∈ W, ∀ i j : Fin m, (∑ h : alternatingGroup (Fin m),
      if h.val i=j then f h else 0) = 0) :
    m^2 ≤ 32 * Module.finrank ℝ W := by
  apply OMA.Green4IndexTwo.alternating_quadratic_floor (by omega : 8 ≤ m) _ W hW stable marg
  simpa only [Fintype.card_fin] using
    symmetric_matching_floor (Fin (m/2)) (Fin (m%2))
      (by simp only [Fintype.card_fin]; omega)


end OMA.Green4HighDegree
end

section
/- # Exact degree-one correction to the alternating-group product count

For subsets of A_m with symmetric-group densities α, β, γ and normalized one-point
coefficient matrices M_A, M_B, M_D, the degree-one triple average on S_m is
⟨M_B M_A,M_D⟩/(m−1)². Testing the unprojected first two indicators produces
the same answer. Subtracting twice this trace and 2αβγ from the normalized
triple count equals the cut of the remaining function on A_m, exactly.

Mathematical sources: Peter Keevash, Noam Lifshitz and Dor Minzer,
*On the largest product-free subsets of the alternating groups*, Lemmas 3.1–3.4
and Proposition 2.14. https://arxiv.org/abs/2205.15191. Lean formalization for
Left to Solve by jacklarmer. Checked with Lean 4.33.1, Mathlib revision
0df444a360eaa60ab8c11dca51a86af692955474. -/

section
/- # The degree-one coefficient bound on permutations

For any `m ≥ 2` and `A ⊆ A_m`, let `μ = |A|/m!` and let `cᵢⱼ` be `(m−1)/m`
times the difference between the density of A on `σ(i)=j` and `μ`, with all densities
computed in the symmetric group. Then `∑ᵢⱼ cᵢⱼ² ≤ (m−1) μ`.

Mathematics: Peter Keevash, Noam Lifshitz and Dor Minzer,
*On the largest product-free subsets of the alternating groups*, §§3.1 and 3.4,
https://arxiv.org/abs/2205.15191. Lean formalization for Left to Solve by jacklarmer.
This finite argument computes the conditional response using one- and two-point
permutation counts and bounds the squared coefficients by summing a nonnegative residual.

Replays with Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. -/

section
/- One- and two-point fibres of a uniform permutation. -/

namespace OMA.UniformPerm

open scoped Classical

private theorem uniform_card {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (x y : X) :
    Fintype.card X * {g : G | g • x = y}.ncard = Fintype.card G := by
  classical
  let F (v : X) := {g : G // g • x = v}
  have eq (v : X) : Fintype.card (F v) = Fintype.card (F y) := by
    obtain ⟨b,hb⟩ := MulAction.exists_smul_eq G v y
    exact Fintype.card_congr {
      toFun := fun g => ⟨b*g.1, by rw [mul_smul, g.2, hb]⟩
      invFun := fun g => ⟨b⁻¹*g.1, by rw [mul_smul, g.2, ← hb, inv_smul_smul]⟩
      left_inv := fun g => Subtype.ext (inv_mul_cancel_left b g.1)
      right_inv := fun g => Subtype.ext (mul_inv_cancel_left b g.1) }
  have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun g : G => g • x))
  rw [Fintype.card_sigma] at hsum
  change (∑ v : X, Fintype.card (F v)) = _ at hsum
  have ey : Fintype.card (F y) = {g : G | g • x = y}.ncard := Set.fintypeCard_eq_ncard _
  simpa only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ey] using hsum

private def pair {m : ℕ} (i k : Fin m) (h : i ≠ k) : Fin 2 ↪ Fin m where
  toFun := ![i,k]
  inj' := by intro a b e; fin_cases a <;> fin_cases b <;> simp_all

theorem one_scaled {m : ℕ} (i j : Fin m) :
    m * {σ : Equiv.Perm (Fin m) | σ i = j}.ncard = m.factorial := by
  simpa only [Fintype.card_fin,Fintype.card_perm,Equiv.Perm.smul_def] using
    uniform_card (G:=Equiv.Perm (Fin m)) i j

theorem two_scaled {m : ℕ} (i k j l : Fin m) (hik : i ≠ k) (hjl : j ≠ l) :
    (m*(m-1)) * {σ : Equiv.Perm (Fin m) | σ i=j ∧ σ k=l}.ncard = m.factorial := by
  let : MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin m)) (Fin m) 2 :=
    Equiv.Perm.isMultiplyPretransitive _ _
  have lift : {σ : Equiv.Perm (Fin m) | σ • pair i k hik = pair j l hjl} =
      {σ : Equiv.Perm (Fin m) | σ i=j ∧ σ k=l} := by
    ext σ
    constructor
    · intro h
      exact ⟨DFunLike.congr_fun h (0:Fin 2),DFunLike.congr_fun h (1:Fin 2)⟩
    · rintro ⟨h₁,h₂⟩
      apply Function.Embedding.ext
      intro v
      fin_cases v
      · exact h₁
      · exact h₂
  have h := uniform_card (G:=Equiv.Perm (Fin m)) (pair i k hik) (pair j l hjl)
  rw [lift, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_perm, Fintype.card_fin, Nat.descFactorial_succ, Nat.descFactorial_one] at h
  simpa only [mul_comm (m-1) m] using h

theorem one_fibre_card {m : ℕ} (i j : Fin m) :
    {σ : Equiv.Perm (Fin m) | σ i=j}.ncard = (m-1).factorial := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n:=m) (by have := i.isLt; omega)
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ m)
  simpa [Nat.factorial_succ] using one_scaled i j

theorem two_fibre_card {m : ℕ} (i k j l : Fin m) (hik : i ≠ k) (hjl : j ≠ l) :
    {σ : Equiv.Perm (Fin m) | σ i=j ∧ σ k=l}.ncard = (m-2).factorial := by
  have hm : 2 ≤ m := by
    by_contra! h
    apply hik
    apply Fin.ext
    have := i.isLt
    have := k.isLt
    omega
  obtain ⟨n,rfl⟩ : ∃ n, m=n+2 := ⟨m-2, by omega⟩
  have h := two_scaled i k j l hik hjl
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (n+2)*(n+1))
  simpa [Nat.factorial_succ, Nat.mul_assoc] using h


end OMA.UniformPerm
end

section
/- Finite permutation marginals and double centering. -/

namespace OMA.Green4Parseval

open Finset

noncomputable def weightSum {m : ℕ} (f : Equiv.Perm (Fin m) → ℝ) (i j : Fin m) : ℝ :=
  ∑ σ, if σ i = j then f σ else 0

noncomputable def centered {m : ℕ} (f : Equiv.Perm (Fin m) → ℝ) (i j : Fin m) : ℝ :=
  weightSum f i j - (∑ σ, f σ) / (m : ℝ)

theorem weightSum_row {m : ℕ} (f : Equiv.Perm (Fin m) → ℝ) (i : Fin m) :
    ∑ j, weightSum f i j = ∑ σ, f σ := by
  classical
  unfold weightSum
  rw [Finset.sum_comm]
  simp

theorem weightSum_col {m : ℕ} (f : Equiv.Perm (Fin m) → ℝ) (j : Fin m) :
    ∑ i, weightSum f i j = ∑ σ, f σ := by
  classical
  unfold weightSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp [← σ.eq_symm_apply]

theorem centered_row {m : ℕ} (f : Equiv.Perm (Fin m) → ℝ) (hm : 0 < m) (i : Fin m) :
    ∑ j, centered f i j = 0 := by
  simp only [centered,Finset.sum_sub_distrib,weightSum_row,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hm.ne']
  ring

theorem centered_col {m : ℕ} (f : Equiv.Perm (Fin m) → ℝ) (hm : 0 < m) (j : Fin m) :
    ∑ i, centered f i j = 0 := by
  simp only [centered,Finset.sum_sub_distrib,weightSum_col,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hm.ne']
  ring

theorem sum_erase_erase {m : ℕ} (c : Fin m → Fin m → ℝ) (row : ∀ i, ∑ j, c i j = 0)
    (col : ∀ j, ∑ i, c i j = 0) (i j : Fin m) :
    ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase j, c k l = c i j := by
  classical
  have eliminate (k : Fin m) : ∑ l ∈ Finset.univ.erase j, c k l = -c k j := by
    have h := Finset.sum_erase_add Finset.univ (c k) (Finset.mem_univ j)
    rw [row] at h
    linarith
  simp_rw [eliminate,Finset.sum_neg_distrib]
  have h := Finset.sum_erase_add Finset.univ (fun k => c k j) (Finset.mem_univ i)
  rw [col] at h
  linarith


end OMA.Green4Parseval
end

section
/- The indicator on the symmetric group, its fibres and the factorial scale in the first projection. -/

namespace OMA.Green4Parseval

open scoped Classical

noncomputable def indicator {m : ℕ} (A : Set (alternatingGroup (Fin m)))
    (σ : Equiv.Perm (Fin m)) : ℝ :=
  if σ ∈ Subtype.val '' A then 1 else 0

theorem sum_indicator {m : ℕ} (A : Set (alternatingGroup (Fin m))) :
    (∑ σ, indicator A σ) = (A.ncard : ℝ) := by
  classical
  unfold indicator
  rw [Finset.sum_boole, Set.filter_mem_univ_eq_toFinset, ← Set.ncard_eq_toFinset_card',
    Set.ncard_image_of_injective _ Subtype.val_injective]

theorem sum_indicator_sq {m : ℕ} (A : Set (alternatingGroup (Fin m))) :
    (∑ σ, (indicator A σ)^2) = (A.ncard : ℝ) := by
  rw [← sum_indicator]
  apply Finset.sum_congr rfl
  intro σ _
  unfold indicator
  split <;> norm_num

theorem sum_fibre_indicator {m : ℕ} (A : Set (alternatingGroup (Fin m))) (i j : Fin m) :
    (∑ σ, if σ i = j then indicator A σ else 0) = ({g ∈ A | g.val i = j}.ncard : ℝ) := by
  rw [← sum_indicator]
  apply Finset.sum_congr rfl
  intro σ _
  unfold indicator
  have h : σ ∈ Subtype.val '' {g ∈ A | g.val i = j} ↔ σ i = j ∧ σ ∈ Subtype.val '' A := by
    constructor
    · rintro ⟨g,⟨ha,he⟩,rfl⟩
      exact ⟨he,g,ha,rfl⟩
    · rintro ⟨he,g,ha,rfl⟩
      exact ⟨g,⟨ha,he⟩,rfl⟩
  by_cases he : σ i = j <;> simp [he,h]

theorem lambda_eq (m : ℕ) (hm : 2 ≤ m) :
    (((m-1).factorial : ℝ) + (m-2).factorial) = (m.factorial : ℝ) / ((m:ℝ)-1) := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
  simp only [Nat.add_sub_cancel, show ∀ n : ℕ, n+2-1 = n+1 by omega,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  have hn : 0 ≤ (n:ℝ) := by positivity
  apply (eq_div_iff (by linarith)).2
  ring

theorem lambda_mul_coefficient (m : ℕ) (hm : 2 ≤ m) (a b : ℝ) :
    (((m-1).factorial : ℝ) + (m-2).factorial) *
      (((m:ℝ)-1)/m * (a / (m-1).factorial - b / m.factorial)) = a - b/m := by
  rw [lambda_eq m hm]
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hf : (m.factorial : ℝ) = (m:ℝ) * (m-1).factorial := by
    have h : m.factorial = m * (m-1).factorial := by
      cases m with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    exact_mod_cast h
  rw [hf]
  have hfac : (0:ℝ) < (m-1).factorial := by positivity
  field_simp [hm0.ne', hfac.ne', (sub_pos.mpr hm1).ne']


end OMA.Green4Parseval
end

section
/- A finite Bessel inequality for linear tests on permutation incidences. -/

open Finset
namespace OMA.Green4Parseval

def linearStatistic {m : ℕ} (c : Fin m → Fin m → ℝ) (σ : Equiv.Perm (Fin m)) : ℝ :=
  ∑ i, c i (σ i)

theorem sum_linear_mul {m : ℕ} (c : Fin m → Fin m → ℝ) (f : Equiv.Perm (Fin m) → ℝ) :
    ∑ σ, linearStatistic c σ * f σ =
      ∑ i, ∑ j, c i j * (∑ σ : Equiv.Perm (Fin m), if σ i = j then f σ else 0) := by
  classical
  unfold linearStatistic
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp [mul_ite]

/-- If the residual is orthogonal to all the coordinate tests and the
conditional linear response has gain λ, the squared coefficient norm is bounded. -/
theorem coefficient_bessel {m : ℕ} (f : Equiv.Perm (Fin m) → ℝ) (c : Fin m → Fin m → ℝ)
    (gain z : ℝ) (row : ∀ i, ∑ j, c i j = 0)
    (data : ∀ i j, (∑ σ : Equiv.Perm (Fin m), if σ i = j then f σ else 0) = gain*c i j+z)
    (projection : ∀ i j, (∑ σ : Equiv.Perm (Fin m), if σ i = j then linearStatistic c σ else 0) = gain*c i j) :
    gain * (∑ i, ∑ j, (c i j)^2) ≤ ∑ σ, (f σ)^2 := by
  classical
  let g := linearStatistic c
  have weighted : ∑ i, ∑ j, c i j*(gain*c i j) = gain * (∑ i, ∑ j, (c i j)^2) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have cross : ∑ σ, g σ * f σ = gain * (∑ i, ∑ j, (c i j)^2) := by
    rw [sum_linear_mul]
    have hz (i : Fin m) : ∑ j, c i j*z = 0 := by rw [← sum_mul,row,zero_mul]
    simp only [data, mul_add, sum_add_distrib, hz, add_zero]
    exact weighted
  have diagonal : ∑ σ, (g σ)^2 = gain * (∑ i, ∑ j, (c i j)^2) := by
    change (∑ σ, (linearStatistic c σ)^2) = _
    simp only [sq]
    rw [sum_linear_mul c (linearStatistic c)]
    simp_rw [projection]
    simpa only [sq] using weighted
  have pos : 0 ≤ ∑ σ, (f σ-g σ)^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [show ∀ σ, (f σ-g σ)^2 = (f σ)^2 - 2*(g σ*f σ) + (g σ)^2 by intro σ; ring,
    sum_add_distrib, sum_sub_distrib, ← mul_sum] at pos
  rw [cross, diagonal] at pos
  linarith

/-- Expand a single coordinate conditional linear statistic into the
matrix of ordered-pair counts. -/
theorem conditional_linear_expand {m : ℕ} (c : Fin m → Fin m → ℝ) (i j : Fin m) :
    (∑ σ : Equiv.Perm (Fin m), if σ i = j then linearStatistic c σ else 0) =
      ∑ k, ∑ l, c k l * (({σ : Equiv.Perm (Fin m) | σ i=j ∧ σ k=l}.ncard:ℕ):ℝ) := by
  classical
  have h := sum_linear_mul c (fun σ : Equiv.Perm (Fin m) => if σ i=j then (1:ℝ) else 0)
  convert h using 1
  · apply Finset.sum_congr rfl
    intro σ _
    by_cases e : σ i = j <;> simp [e]
  · apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    rw [Set.ncard_eq_toFinset_card']
    have hf : ({σ : Equiv.Perm (Fin m) | σ i = j ∧ σ k = l}.toFinset) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ i=j ∧ σ k=l) := by ext σ; simp
    rw [hf,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases ei : σ i=j <;> by_cases ek : σ k=l <;> simp [ei,ek]

end OMA.Green4Parseval
end

section
/- Conditional expectation of a doubly centered sum on a uniform permutation. -/

open Finset
namespace OMA.Green4Parseval

theorem conditional_linear {m : ℕ} (c : Fin m → Fin m → ℝ)
    (row : ∀ i, ∑ j, c i j = 0) (col : ∀ j, ∑ i, c i j = 0) (i j : Fin m) :
    (∑ σ : Equiv.Perm (Fin m), if σ i=j then linearStatistic c σ else 0) =
      (((m-1).factorial:ℝ)+(m-2).factorial)*c i j := by
  classical
  rw [conditional_linear_expand]
  let F (k l : Fin m) : ℝ := ({σ : Equiv.Perm (Fin m) | σ i = j ∧ σ k = l}.ncard : ℕ)
  change ∑ k, ∑ l, c k l*F k l = _
  have diag : F i j = (m-1).factorial := by
    simp only [F, and_self]
    exact_mod_cast OMA.UniformPerm.one_fibre_card i j
  have offrow {l} (h : l ≠ j) : F i l = 0 := by
    have hz : {σ : Equiv.Perm (Fin m) | σ i = j ∧ σ i = l} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro σ ⟨hj,hl⟩
      exact h (hl.symm.trans hj)
    simp [F,hz]
  have offcol {k} (h : k ≠ i) : F k j = 0 := by
    have hz : {σ : Equiv.Perm (Fin m) | σ i = j ∧ σ k = j} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro σ ⟨hi,hk⟩
      exact h (σ.injective (hk.trans hi.symm))
    simp [F,hz]
  have other {k l} (hk : k ≠ i) (hl : l ≠ j) : F k l = (m-2).factorial := by
    dsimp [F]
    exact_mod_cast OMA.UniformPerm.two_fibre_card i k j l hk.symm hl.symm
  rw [← Finset.add_sum_erase _ (fun k => ∑ l, c k l * F k l) (Finset.mem_univ i)]
  have fst : (∑ l, c i l*F i l) = c i j * (m-1).factorial := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), diag]
    rw [Finset.sum_eq_zero (fun l hl => by rw [offrow (Finset.ne_of_mem_erase hl),mul_zero]), add_zero]
  have rest : (∑ k ∈ univ.erase i, ∑ l, c k l*F k l) = c i j * (m-2).factorial := by
    calc
      _ = ∑ k ∈ univ.erase i, ∑ l ∈ univ.erase j, c k l * (m-2).factorial := by
        apply Finset.sum_congr rfl
        intro k hk
        have hki := Finset.ne_of_mem_erase hk
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), offcol hki, mul_zero, zero_add]
        apply Finset.sum_congr rfl
        intro l hl
        rw [other hki (Finset.ne_of_mem_erase hl)]
      _ = _ := by rw [← sum_erase_erase c row col i j]; simp only [Finset.sum_mul]
  rw [fst,rest]
  ring


end OMA.Green4Parseval
end

section
/- Bessel's inequality for the degree-one projection of an alternating-group set,
with the factorial normalization of Keevash, Lifshitz and Minzer, Lemmas 3.1–3.2. -/

namespace OMA.Green4Parseval

noncomputable def coefficient {m : ℕ} (A : Set (alternatingGroup (Fin m))) (i j : Fin m) : ℝ :=
  ((m:ℝ)-1)/m * ((({g ∈ A | g.val i = j}.ncard : ℕ) : ℝ) / (m-1).factorial - (A.ncard : ℝ) / m.factorial)

theorem coefficient_frobenius_bound {m : ℕ} (hm : 2 ≤ m) (A : Set (alternatingGroup (Fin m))) :
    (∑ i, ∑ j, (coefficient A i j)^2) ≤ ((m:ℝ)-1) * ((A.ncard : ℝ) / m.factorial) := by
  classical
  let f := indicator A
  let gain : ℝ := (m-1).factorial + ((m-2).factorial : ℝ)
  have hg : 0 < gain := by unfold gain; positivity
  have scaled (i j : Fin m) : gain * coefficient A i j = centered f i j := by
    dsimp only [gain, coefficient, centered, weightSum, f]
    rw [sum_fibre_indicator, sum_indicator]
    apply lambda_mul_coefficient m hm
  have row (i : Fin m) : ∑ j, coefficient A i j = 0 := by
    suffices gain * (∑ j, coefficient A i j) = 0 from (mul_eq_zero.mp this).resolve_left hg.ne'
    simp_rw [Finset.mul_sum, scaled]
    exact centered_row f (by omega) i
  have col (j : Fin m) : ∑ i, coefficient A i j = 0 := by
    suffices gain * (∑ i, coefficient A i j) = 0 from (mul_eq_zero.mp this).resolve_left hg.ne'
    simp_rw [Finset.mul_sum, scaled]
    exact centered_col f (by omega) j
  have hdata (i j : Fin m) : (∑ σ : Equiv.Perm (Fin m), if σ i=j then f σ else 0) =
      gain * coefficient A i j + (∑ σ, f σ) / (m:ℝ) := by
    change weightSum f i j = _
    rw [scaled]
    simp [centered]
  have projection (i j : Fin m) := conditional_linear (coefficient A) row col i j
  have bessel := coefficient_bessel f (coefficient A) gain ((∑ σ, f σ) / (m:ℝ)) row hdata projection
  change gain * (∑ i, ∑ j, coefficient A i j ^ 2) ≤ ∑ σ, indicator A σ ^ 2 at bessel
  rw [sum_indicator_sq] at bessel
  have hpos : (0:ℝ) < m.factorial := by positivity
  have hm1 : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have identity : ((m:ℝ)-1) * gain = m.factorial := by
    dsimp only [gain]
    rw [lambda_eq m hm]
    field_simp
  have result := mul_le_mul_of_nonneg_left bessel hm1.le
  rw [← mul_assoc, identity] at result
  rw [← mul_div_assoc, le_div_iff₀ hpos, mul_comm]
  exact result


end OMA.Green4Parseval
end
end

namespace OMA.Green4Pair

noncomputable def paperMass {m : ℕ} (A : Set (alternatingGroup (Fin m))) : ℝ :=
  (A.ncard : ℝ) / m.factorial

noncomputable def productProbability {m : ℕ} (A B D : Set (alternatingGroup (Fin m))) : ℝ :=
  (({p : alternatingGroup (Fin m) × alternatingGroup (Fin m) |
    p.1 ∈ A ∧ p.2 ∈ B ∧ p.1*p.2 ∈ D}.ncard : ℕ) : ℝ) / (m.factorial : ℝ)^2

noncomputable def firstCoefficient {m : ℕ} (A : Set (alternatingGroup (Fin m)))
    (i j : Fin m) : ℝ :=
  ((m:ℝ)-1)/m * ((({g ∈ A | g.val i = j}.ncard : ℕ) : ℝ) / (m-1).factorial - paperMass A)

noncomputable def firstTrace {m : ℕ} (A B D : Set (alternatingGroup (Fin m))) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
      firstCoefficient B i l * firstCoefficient A l j * firstCoefficient D i j) / ((m:ℝ)-1)^2

end OMA.Green4Pair

section
/- On two independent uniform permutations, the correlation of the three
degree-one statistics is the normalized coefficient-matrix contraction.
Keevash, Lifshitz and Minzer, arXiv:2205.15191, Lemma 3.4. -/

open Finset
open OMA.Green4Parseval

namespace OMA.Green4Triple

theorem along_fibres {m : ℕ} (f : Equiv.Perm (Fin m) → ℝ) (i : Fin m) (h : Fin m → ℝ) :
    (∑ σ, f σ * h (σ i)) = ∑ j, weightSum f i j * h j := by
  classical
  simp only [weightSum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  simp [ite_mul]

theorem product_linear_statistic {m : ℕ} (f g : Equiv.Perm (Fin m) → ℝ)
    (d : Fin m → Fin m → ℝ) :
    (∑ σ, ∑ τ, f σ * g τ * linearStatistic d (σ*τ)) =
      ∑ i, ∑ l, ∑ j, weightSum g i l * weightSum f l j * d i j := by
  classical
  have inner (σ : Equiv.Perm (Fin m)) :
      (∑ τ, f σ * g τ * linearStatistic d (σ*τ)) =
        ∑ i, ∑ l, f σ * (weightSum g i l * d i (σ l)) := by
    calc
      _ = ∑ τ, ∑ i, f σ * (g τ * d i (σ (τ i))) := by
        simp only [linearStatistic, Equiv.Perm.mul_apply, Finset.mul_sum, mul_assoc]
      _ = ∑ i, f σ * (∑ τ, g τ * d i (σ (τ i))) := by
        rw [sum_comm]; simp only [mul_sum]
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [along_fibres g i (fun l => d i (σ l)), mul_sum]
  simp only [inner]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  calc
    _ = weightSum g i l * (∑ σ, f σ * d i (σ l)) := by
      simp only [Finset.mul_sum]
      apply sum_congr rfl
      intro σ _
      ring
    _ = _ := by rw [along_fibres f l (d i)]; simp only [mul_sum,mul_assoc]

theorem centered_coefficients {m : ℕ} (hm : 2 ≤ m) (A : Set (alternatingGroup (Fin m))) :
    (∀ i, ∑ j, coefficient A i j = 0) ∧ (∀ j, ∑ i, coefficient A i j = 0) := by
  classical
  let G : ℝ := (m-1).factorial + ((m-2).factorial : ℝ)
  have hg : 0 < G := by unfold G; positivity
  have rescale (i j : Fin m) : G * coefficient A i j = centered (indicator A) i j := by
    dsimp only [G, coefficient, centered, weightSum]
    rw [sum_fibre_indicator, sum_indicator]
    apply lambda_mul_coefficient m hm
  constructor
  · intro i
    apply (mul_eq_zero.mp ?_).resolve_left hg.ne'
    simp_rw [Finset.mul_sum, rescale]
    exact centered_row _ (by omega) i
  · intro j
    apply (mul_eq_zero.mp ?_).resolve_left hg.ne'
    simp_rw [Finset.mul_sum, rescale]
    exact centered_col _ (by omega) j

theorem normalized_triple {m : ℕ} (hm : 2 ≤ m)
    (A B D : Set (alternatingGroup (Fin m))) :
    (∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m), linearStatistic (coefficient A) σ *
      linearStatistic (coefficient B) τ * linearStatistic (coefficient D) (σ*τ)) / (m.factorial : ℝ)^2 =
    (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
      coefficient B i l * coefficient A l j * coefficient D i j) / ((m:ℝ)-1)^2 := by
  classical
  let G : ℝ := (m-1).factorial + ((m-2).factorial : ℝ)
  have marginal (S : Set (alternatingGroup (Fin m))) (i j : Fin m) :
      weightSum (linearStatistic (coefficient S)) i j = G * coefficient S i j :=
    conditional_linear _ (centered_coefficients hm S).1 (centered_coefficients hm S).2 i j
  have scaled : (∑ i : Fin m, ∑ l : Fin m, ∑ j : Fin m,
      (G * coefficient B i l) * (G * coefficient A l j) * coefficient D i j) =
    G^2 * (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
      coefficient B i l * coefficient A l j * coefficient D i j) := by
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro l _
    ring
  rw [product_linear_statistic]
  simp only [marginal]
  rw [scaled]
  have h1 : (m:ℝ)-1 ≠ 0 := by exact ne_of_gt (sub_pos.mpr (by exact_mod_cast (show 1 < m by omega)))
  have hF : (m.factorial:ℝ) ≠ 0 := by positivity
  have hG : G = (m.factorial : ℝ)/((m:ℝ)-1) := lambda_eq m hm
  rw [hG]
  field_simp


end OMA.Green4Triple
end

section
/- Exact contribution of the constant and degree-one functions to the product count,
including the change from symmetric-group density to alternating-group density. -/

open Finset
open scoped Classical
open OMA.Green4Parseval OMA.Green4Pair

namespace OMA.Green4Triple

theorem indicator_marginal {m : ℕ} (hm : 2 ≤ m) (S : Set (alternatingGroup (Fin m))) (i j : Fin m) :
    weightSum (indicator S) i j = weightSum (linearStatistic (coefficient S)) i j + S.ncard/(m:ℝ) := by
  have hc := conditional_linear (coefficient S) (centered_coefficients hm S).1
    (centered_coefficients hm S).2 i j
  change weightSum (linearStatistic (coefficient S)) i j = _ at hc
  rw [hc]
  change (∑ σ, if σ i = j then indicator S σ else 0) = _
  rw [sum_fibre_indicator]
  unfold coefficient
  rw [lambda_mul_coefficient m hm]; ring

theorem raw_pair_trace {m : ℕ} (hm : 2 ≤ m) (A B D : Set (alternatingGroup (Fin m))) :
    (∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m), indicator A σ * indicator B τ *
      linearStatistic (coefficient D) (σ*τ)) / (m.factorial : ℝ)^2 = firstTrace A B D := by
  classical
  change _ = (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
      coefficient B i l * coefficient A l j * coefficient D i j) / ((m:ℝ)-1)^2
  rw [← normalized_triple hm A B D, product_linear_statistic, product_linear_statistic]
  congr 1
  let X := weightSum (linearStatistic (coefficient A))
  let Y := weightSum (linearStatistic (coefficient B))
  let T := coefficient D
  let a : ℝ := A.ncard / (m:ℝ)
  let b : ℝ := B.ncard / (m:ℝ)
  simp only [indicator_marginal hm]
  change (∑ i, ∑ l, ∑ j, (Y i l+b)*(X l j+a)*T i j) = _
  have row : ∀ i, ∑ j, T i j = 0 := (centered_coefficients hm D).1
  have col : ∀ j, ∑ i, T i j = 0 := (centered_coefficients hm D).2
  have killrow (i l : Fin m) : (∑ j, ((Y i l+b)*a)*T i j) = 0 := by rw [← mul_sum,row,mul_zero]
  have killcol : (∑ i, ∑ l, ∑ j, (b*X l j)*T i j) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro l _
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [← mul_sum,col,mul_zero]
  have expand (i l j : Fin m) : (Y i l+b)*(X l j+a)*T i j =
    Y i l*X l j*T i j+(b*X l j)*T i j+((Y i l+b)*a)*T i j := by ring
  simp only [expand,sum_add_distrib,killrow,killcol,add_zero]
  rfl

theorem sum_indicator_weight {m : ℕ} (A : Set (alternatingGroup (Fin m)))
    (f : Equiv.Perm (Fin m) → ℝ) : (∑ σ, indicator A σ * f σ) = ∑ a ∈ A.toFinset, f a.val := by
  classical
  simp only [indicator, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    Set.filter_mem_univ_eq_toFinset]
  rw [Set.toFinset_image]
  exact Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)

noncomputable def altResidual {m : ℕ} (D : Set (alternatingGroup (Fin m)))
    (σ : Equiv.Perm (Fin m)) : ℝ := indicator D σ - 2*paperMass D - 2*linearStatistic (coefficient D) σ

theorem sum_over_groups {m : ℕ} (A B : Set (alternatingGroup (Fin m)))
    (f : Equiv.Perm (Fin m) → ℝ) :
    (∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m), indicator A σ * indicator B τ * f (σ*τ)) =
      ∑ a ∈ A.toFinset, ∑ b ∈ B.toFinset, f ((a*b).val) := by
  classical
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_indicator_weight]
  apply sum_congr rfl
  intro a _
  exact sum_indicator_weight B (fun τ => f (a.val*τ))

theorem normalized_product_count {m : ℕ} (A B D : Set (alternatingGroup (Fin m))) :
    (∑ a ∈ A.toFinset, ∑ b ∈ B.toFinset, indicator D (a*b).val) / (m.factorial : ℝ)^2 =
      productProbability A B D := by
  classical
  unfold productProbability
  congr 1
  have one (a b : alternatingGroup (Fin m)) : indicator D (a*b).val = if a*b ∈ D then 1 else 0 := by
    have e : (a*b).val ∈ Subtype.val '' D ↔ a*b ∈ D := by
      constructor
      · rintro ⟨g,hg,eq⟩
        exact (Subtype.val_injective eq) ▸ hg
      · exact fun h => ⟨a*b,h,rfl⟩
    simp only [indicator,e]
  simp only [one]
  rw [Set.ncard_eq_toFinset_card']
  let F := (A.toFinset ×ˢ B.toFinset).filter (fun p => p.1 * p.2 ∈ D)
  have he : {p : alternatingGroup (Fin m) × alternatingGroup (Fin m) |
    p.1 ∈ A ∧ p.2 ∈ B ∧ p.1*p.2 ∈ D}.toFinset = F := by
    ext p
    simp [F, and_assoc]
  rw [he]
  simp only [F,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_product]

theorem residual_identity {m : ℕ} (hm : 2 ≤ m) (A B D : Set (alternatingGroup (Fin m))) :
    (∑ a ∈ A.toFinset, ∑ b ∈ B.toFinset, altResidual D (a*b).val) / (m.factorial : ℝ)^2 =
    productProbability A B D - 2*(paperMass A*paperMass B*paperMass D) - 2*firstTrace A B D := by
  classical
  have trace := raw_pair_trace hm A B D
  rw [sum_over_groups] at trace
  have count := normalized_product_count A B D
  simp only [altResidual,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [sub_div, mul_div_assoc, count, trace]
  congr 1
  simp only [Finset.sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card']
  unfold paperMass
  have hp : (m.factorial:ℝ) ≠ 0 := by positivity
  field_simp


end OMA.Green4Triple
end
end

section
/- Group convolution matrices, their squared Frobenius energy, and the low permutation module. -/

open Finset Matrix

namespace OMA.Green4HighDegree

variable {G X : Type*} [Group G] [Fintype G]

/-- Unnormalized left convolution on the right regular representation. -/
def kernel (f : G → ℝ) : Matrix G G ℝ := fun x y => f (x*y⁻¹)

def energy (f : G → ℝ) : ℝ := ∑ x, f x ^ 2

theorem kernel_energy (f : G → ℝ) : (∑ x, ∑ y, (kernel f x y)^2) = (Fintype.card G : ℝ)*energy f := by
  classical
  have row (x : G) : (∑ y, (kernel f x y)^2) = energy f := by
    exact Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft x)) (fun g => f g ^ 2)
  simp_rw [row]
  simp

theorem kernel_right_translate (f : G → ℝ) (x y t : G) : kernel f (x*t) (y*t) = kernel f x y := by
  simp [kernel, mul_assoc]

def rightTranslate (t : G) (v : G → ℝ) : G → ℝ := fun x => v (x*t)

theorem mulVec_rightTranslate (f v : G → ℝ) (t : G) :
    (kernel f).mulVec (rightTranslate t v) = rightTranslate t ((kernel f).mulVec v) := by
  ext x
  change (∑ y, kernel f x y * v (y*t)) = ∑ z, kernel f (x*t) z * v z
  calc
    _ = ∑ y, kernel f (x*t) (y*t) * v (y*t) := by simp_rw [kernel_right_translate]
    _ = _ := Equiv.sum_comp (Equiv.mulRight t) (fun z => kernel f (x*t) z * v z)

theorem transpose_kernel (f : G → ℝ) : (kernel f)ᵀ = kernel (fun g => f g⁻¹) := by
  ext x y
  simp [kernel]

theorem gram_rightTranslate (f v : G → ℝ) (t : G) :
    ((kernel f)ᵀ * kernel f).mulVec (rightTranslate t v) =
      rightTranslate t (((kernel f)ᵀ * kernel f).mulVec v) := by
  rw [transpose_kernel, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    mulVec_rightTranslate, mulVec_rightTranslate]

theorem triple_count (f b d : G → ℝ) :
    (∑ x, ∑ y, kernel f x y * b y * d x) = ∑ y, ∑ g, f g * b y * d (g*y) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ g, kernel f (g*y) y * b y * d (g*y) :=
      (Equiv.sum_comp (Equiv.mulRight y) (fun z => kernel f z y * b y * d z)).symm
    _ = _ := by simp [kernel,mul_assoc]

section Action

variable [MulAction G X] [DecidableEq X]

def coordinate (i j : X) (g : G) : ℝ := if g • i = j then 1 else 0

/-- Acting on a one-point coordinate gives a one-point sum of the convolution kernel. -/
theorem mulVec_coordinate (f : G → ℝ) (i j : X) (x : G) :
    ((kernel f).mulVec (coordinate i j)) x = ∑ g : G, if g • j = x • i then f g else 0 := by
  classical
  change (∑ y, kernel f x y * coordinate i j y) = _
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulRight x)
  calc
    _ = ∑ g : G, kernel f x (g⁻¹*x) * coordinate i j (g⁻¹*x) :=
      (Equiv.sum_comp e (fun y => kernel f x y * coordinate i j y)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      have test : (g⁻¹*x) • i = j ↔ g • j = x • i := by
        rw [mul_smul, inv_smul_eq_iff]
        exact eq_comm
      simp [kernel,coordinate,test,mul_assoc]

theorem gram_kills_coordinate (f : G → ℝ)
    (hf : ∀ i j : X, (∑ g : G, if g • i = j then f g else 0) = 0) (i j : X) :
    ((kernel f)ᵀ * kernel f).mulVec (coordinate i j) = 0 := by
  have h : (kernel f).mulVec (coordinate i j) = 0 := by
    funext x
    exact (mulVec_coordinate f i j x).trans (hf j (x • i))
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

end Action


end OMA.Green4HighDegree
end

section
/- Reindex the set product cut as an ordinary convolution-matrix bilinear form.
Change from the unnormalized counting inequality to symmetric-group density. -/

open Finset OMA.Green4HighDegree OMA.Green4Pair
open scoped Classical

namespace OMA.Green4Triple

theorem output_as_kernel {G : Type*} [Group G] [Fintype G] (A B f : G → ℝ) :
    (∑ a, ∑ b, A a * B b * f (a*b)) =
      ∑ x, ∑ y, kernel f x y * B y⁻¹ * A x := by
  classical
  apply sum_congr rfl
  intro x _
  calc
    _ = ∑ y, A x * B y⁻¹ * f (x*y⁻¹) := (Equiv.sum_comp (Equiv.inv G) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro y _
      dsimp [kernel]
      ring

theorem cut_as_kernel {G : Type*} [Group G] [Fintype G] (A B : Set G) (f : G → ℝ) :
    (∑ a ∈ A.toFinset, ∑ b ∈ B.toFinset, f (a*b)) =
      ∑ x, ∑ y, kernel f x y * (if y⁻¹∈B then 1 else 0) * (if x∈A then 1 else 0) := by
  have h := output_as_kernel (fun x => if x∈A then 1 else 0) (fun y => if y∈B then 1 else 0) f
  rw [← h]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    ← Finset.sum_filter, Set.filter_mem_univ_eq_toFinset]

theorem indicator_energy {G : Type*} [Fintype G] (A : Set G) :
    energy (fun a => if a∈A then 1 else 0) = (A.ncard : ℝ) := by
  simp only [energy,ite_pow,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_boole,
    Set.filter_mem_univ_eq_toFinset,← Set.ncard_eq_toFinset_card']

theorem inv_indicator_energy {G : Type*} [Group G] [Fintype G] (B : Set G) :
    energy (fun b => if b⁻¹∈B then 1 else 0) = (B.ncard : ℝ) := by
  rw [← indicator_energy B]
  exact Equiv.sum_comp (Equiv.inv G) (fun b => (if b∈B then (1:ℝ) else 0)^2)

theorem normalize_cut {S F X Y Z m L : ℝ} (hF : 0 < F) (hm : 0 < m) (hL : 0 ≤ L)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (h : S^2*m^2 ≤ L^2*F*X*Y*Z) :
    |S/F^2| ≤ L/m*Real.sqrt ((X/F)*(Y/F)*(Z/F)) := by
  have hp : 0 ≤ (X/F)*(Y/F)*(Z/F) := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hp]
  calc
    _ = (S^2*m^2)/(m^2*F^4) := by field_simp
    _ ≤ (L^2*F*X*Y*Z)/(m^2*F^4) := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp


end OMA.Green4Triple
end

section
/- Exact normalization of the unnormalized high-degree cut bound into the
registered first hypothesis, using the ordinary alternating-group residual. -/

open Filter Finset OMA.Green4HighDegree OMA.Green4Pair
open scoped Classical

namespace OMA.Green4Triple

def NullMarginals {m : ℕ} (f : alternatingGroup (Fin m) → ℝ) : Prop :=
  ∀ i j : Fin m, (∑ g : alternatingGroup (Fin m), if g.val i = j then f g else 0) = 0

/-- This form keeps the integer multiplicity floor visible in the unnormalized
regular representation. The group cardinality is in alternating normalization. -/
def HighCutGap : Prop := ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ m : ℕ in atTop, ∃ d : ℕ,
  (m:ℝ)^2 ≤ L^2 * (d:ℝ) ∧ ∀ f : alternatingGroup (Fin m) → ℝ, NullMarginals f →
  ∀ A B : Set (alternatingGroup (Fin m)),
    (∑ a ∈ A.toFinset, ∑ b ∈ B.toFinset, f (a*b))^2 * d ≤
      (Fintype.card (alternatingGroup (Fin m)):ℝ) * energy f * A.ncard * B.ncard

theorem registered_of_residual_cut (gap : HighCutGap)
    (orth : ∀ᶠ m : ℕ in atTop, ∀ D : Set (alternatingGroup (Fin m)),
      NullMarginals (fun g : alternatingGroup (Fin m) => altResidual D g.val) ∧
        energy (fun g : alternatingGroup (Fin m) => altResidual D g.val) ≤ D.ncard) :
    OMA.Green4MixingSpectral.H1 := by
  rcases gap with ⟨L,hL,h⟩
  refine ⟨L,hL,?_⟩
  filter_upwards [h,orth,eventually_ge_atTop 2] with m hd ho hm
  obtain ⟨d,hscale,cut⟩ := hd
  intro A B D
  let f (g : alternatingGroup (Fin m)) := altResidual D g.val
  let S := ∑ a ∈ A.toFinset, ∑ b ∈ B.toFinset, f (a*b)
  obtain ⟨null,ebound⟩ := ho D
  have cardG : (Fintype.card (alternatingGroup (Fin m)):ℝ) ≤ m.factorial := by
    have hv := Fintype.card_le_of_injective (fun g : alternatingGroup (Fin m) => g.val) Subtype.val_injective
    rw [Fintype.card_perm,Fintype.card_fin] at hv
    exact_mod_cast hv
  have estimate := cut f null A B
  change S^2 * d ≤ _ at estimate
  have epos : 0 ≤ energy f := Finset.sum_nonneg fun g _ => sq_nonneg (f g)
  have comparison : S^2*(m:ℝ)^2 ≤ L^2*(m.factorial:ℝ)*A.ncard*B.ncard*D.ncard := calc
    _ ≤ S^2*(L^2*d) := mul_le_mul_of_nonneg_left hscale (sq_nonneg _)
    _ = L^2*(S^2*d) := by ring
    _ ≤ L^2*((Fintype.card (alternatingGroup (Fin m)):ℝ)*energy f*A.ncard*B.ncard) :=
      mul_le_mul_of_nonneg_left estimate (sq_nonneg _)
    _ ≤ L^2*((m.factorial:ℝ)*D.ncard*A.ncard*B.ncard) := by gcongr
    _ = _ := by ring
  change |productProbability A B D - 2*(paperMass A * paperMass B * paperMass D) - 2*firstTrace A B D| ≤
    L / m * Real.sqrt (paperMass A * paperMass B * paperMass D)
  rw [← residual_identity hm A B D]
  change |S/(m.factorial:ℝ)^2| ≤ _
  exact normalize_cut (by positivity) (by exact_mod_cast (show 0 < m by omega)) hL
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) comparison


end OMA.Green4Triple
end

section
/- Twice each one-point and two-point fibre count in the alternating group equals
the corresponding symmetric-group count, including coincident coordinates. -/

namespace OMA.Green4Alt

open scoped Classical

private theorem uniform_card {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (x y : X) :
    Fintype.card X * {g : G | g • x = y}.ncard = Fintype.card G := by
  classical
  let F (v : X) := {g : G // g • x = v}
  have eq (v : X) : Fintype.card (F v) = Fintype.card (F y) := by
    obtain ⟨b,hb⟩ := MulAction.exists_smul_eq G v y
    exact Fintype.card_congr {
      toFun := fun g => ⟨b*g.1, by rw [mul_smul, g.2, hb]⟩
      invFun := fun g => ⟨b⁻¹*g.1, by rw [mul_smul, g.2, ← hb, inv_smul_smul]⟩
      left_inv := fun g => Subtype.ext (inv_mul_cancel_left b g.1)
      right_inv := fun g => Subtype.ext (mul_inv_cancel_left b g.1) }
  have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun g : G => g • x))
  rw [Fintype.card_sigma] at hsum
  change (∑ v : X, Fintype.card (F v)) = _ at hsum
  have ey : Fintype.card (F y) = {g : G | g • x = y}.ncard := Set.fintypeCard_eq_ncard _
  simpa only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ey] using hsum

private def pair {m : ℕ} (i k : Fin m) (h : i ≠ k) : Fin 2 ↪ Fin m where
  toFun := ![i,k]
  inj' := by intro a b e; fin_cases a <;> fin_cases b <;> simp_all

theorem alt_card {m : ℕ} (hm : 2 ≤ m) :
    2*Fintype.card (alternatingGroup (Fin m)) = m.factorial := by
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  simpa only [← Nat.card_eq_fintype_card, Nat.card_perm, Nat.card_fin] using
    two_mul_nat_card_alternatingGroup (α := Fin m)

theorem alt_one_card {m : ℕ} (hm : 4 ≤ m) (i j : Fin m) :
    2 * ({g : alternatingGroup (Fin m) | g.val i=j}.ncard : ℝ) = (m-1).factorial := by
  letI := alternatingGroup.isPretransitive_of_three_le_card (Fin m) (by simpa using (show 3 ≤ m by omega))
  have u := uniform_card (G:=alternatingGroup (Fin m)) i j
  change Fintype.card (Fin m) * {g : alternatingGroup (Fin m) | g.val i=j}.ncard = _ at u
  rw [Fintype.card_fin] at u
  have v := OMA.UniformPerm.one_scaled i j
  rw [OMA.UniformPerm.one_fibre_card] at v
  have eq : m * (2 * {g : alternatingGroup (Fin m) | g.val i=j}.ncard) = m * (m-1).factorial := by
    rw [← mul_left_comm, u, alt_card (by omega), v]
  exact_mod_cast Nat.eq_of_mul_eq_mul_left (show 0 < m by omega) eq

theorem alt_two_card {m : ℕ} (hm : 4 ≤ m) (i k j l : Fin m) (hik : i ≠ k) (hjl : j ≠ l) :
    2 * ({g : alternatingGroup (Fin m) | g.val i=j ∧ g.val k=l}.ncard : ℝ) = (m-2).factorial := by
  have nc : Nat.card (Fin m) = m := by simp
  letI : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin m)) (Fin m) (Nat.card (Fin m)-2) :=
    alternatingGroup.isMultiplyPretransitive (Fin m)
  letI : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin m)) (Fin m) 2 :=
    MulAction.isMultiplyPretransitive_of_le (n:=Nat.card (Fin m)-2) (by rw [nc]; omega) (Nat.sub_le _ _)
  letI pairTrans : MulAction.IsPretransitive (alternatingGroup (Fin m)) (Fin 2 ↪ Fin m) := by
    constructor
    intro x y
    obtain ⟨g,hx,hy⟩ := (MulAction.is_two_pretransitive_iff (G:=alternatingGroup (Fin m)) (α:=Fin m)).mp
      (inferInstance : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin m)) (Fin m) 2)
      (x.injective.ne (by decide : (0:Fin 2) ≠ 1))
      (y.injective.ne (by decide : (0:Fin 2) ≠ 1))
    refine ⟨g, Function.Embedding.ext (fun v => ?_)⟩
    fin_cases v
    · exact hx
    · exact hy
  have lift : {σ : alternatingGroup (Fin m) | σ • pair i k hik = pair j l hjl} =
      {σ : alternatingGroup (Fin m) | σ.val i=j ∧ σ.val k=l} := by
    ext σ
    constructor
    · intro h
      exact ⟨DFunLike.congr_fun h (0:Fin 2),DFunLike.congr_fun h (1:Fin 2)⟩
    · rintro ⟨h₁,h₂⟩
      apply Function.Embedding.ext
      intro v
      fin_cases v
      · exact h₁
      · exact h₂
  have h := @uniform_card (alternatingGroup (Fin m)) (Fin 2 ↪ Fin m) _ _ _ _ pairTrans (pair i k hik) (pair j l hjl)
  have counted : Fintype.card (Fin 2 ↪ Fin m) * {g : alternatingGroup (Fin m) | g.val i=j ∧ g.val k=l}.ncard = Fintype.card (alternatingGroup (Fin m)) := by
    rw [← lift]
    exact h
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_succ, Nat.descFactorial_one] at counted
  have v := OMA.UniformPerm.two_scaled i k j l hik hjl
  rw [OMA.UniformPerm.two_fibre_card i k j l hik hjl] at v
  rw [mul_comm (m-1) m] at counted
  have eq : (m*(m-1)) * (2 * {g : alternatingGroup (Fin m) | g.val i=j ∧ g.val k=l}.ncard) =
      (m*(m-1)) * (m-2).factorial := by rw [← mul_left_comm,counted,alt_card (by omega),v]
  exact_mod_cast Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) eq

theorem alt_joint_half {m : ℕ} (hm : 4 ≤ m) (i k j l : Fin m) :
    2 * ({g : alternatingGroup (Fin m) | g.val i=j ∧ g.val k=l}.ncard : ℝ) =
      ({σ : Equiv.Perm (Fin m) | σ i=j ∧ σ k=l}.ncard : ℝ) := by
  by_cases hik : i=k
  · subst k
    by_cases hjl : j=l
    · subst l
      simpa [and_self, OMA.UniformPerm.one_fibre_card] using alt_one_card hm i j
    · have emp {X : Type} (u : X → Fin m) : {g : X | u g=j ∧ u g=l} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ h => hjl (h.1.symm.trans h.2)
      rw [emp (fun g : alternatingGroup (Fin m) => g.val i),emp (fun σ : Equiv.Perm (Fin m) => σ i)]
      simp
  · by_cases hjl : j=l
    · subst l
      have emp {X : Type} (u : X → Equiv.Perm (Fin m)) : {g : X | u g i=j ∧ u g k=j} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun g h => hik ((u g).injective (h.1.trans h.2.symm))
      rw [emp (fun g : alternatingGroup (Fin m) => g.val), emp (fun σ : Equiv.Perm (Fin m) => σ)]
      simp
    · rw [alt_two_card hm _ _ _ _ hik hjl, OMA.UniformPerm.two_fibre_card _ _ _ _ hik hjl]


end OMA.Green4Alt
end

section
/- Orthogonal residual of an indicator on the alternating group after removing
the constant and the degree-one part, in symmetric-group normalization. -/

open Finset OMA.Green4Parseval
open scoped Classical

namespace OMA.Green4Alt

noncomputable def cell {m : ℕ} (f : alternatingGroup (Fin m) → ℝ) (i j : Fin m) : ℝ :=
  ∑ g, if g.val i=j then f g else 0

noncomputable def memInd {m : ℕ} (D : Set (alternatingGroup (Fin m))) (g : alternatingGroup (Fin m)) : ℝ :=
  if g ∈ D then 1 else 0

noncomputable def mass {m : ℕ} (D : Set (alternatingGroup (Fin m))) : ℝ := (D.ncard:ℝ)/m.factorial

noncomputable def residual {m : ℕ} (D : Set (alternatingGroup (Fin m))) (g : alternatingGroup (Fin m)) : ℝ :=
  memInd D g - 2 * mass D - 2 * linearStatistic (coefficient D) g.val

private theorem weighted_card {X : Type*} [Fintype X] (S : Set X) (z : ℝ) :
    (∑ g, if g∈S then z else 0) = (S.ncard:ℝ)*z := by
  rw [← sum_filter, Set.filter_mem_univ_eq_toFinset, sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']

private theorem weighted_pred {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] (z : ℝ) :
    (∑ x, if P x then z else 0) = ({x | P x}.ncard:ℝ)*z := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card']
  have eq : (Finset.univ.filter P) = {x | P x}.toFinset := by ext x; simp
  rw [eq]


theorem cells_expand {m : ℕ} {X : Type*} [Fintype X] (v : X → Equiv.Perm (Fin m))
    (c : Fin m → Fin m → ℝ) (i j : Fin m) :
    (∑ g : X, if v g i=j then linearStatistic c (v g) else 0) =
      ∑ k, ∑ l, ({g : X | v g i=j ∧ v g k=l}.ncard:ℝ)*c k l := by
  classical
  have h (g : X) : (if v g i=j then linearStatistic c (v g) else 0) =
      ∑ k, ∑ l, if v g i=j ∧ v g k=l then c k l else 0 := by
    by_cases he : v g i=j <;> simp [he,linearStatistic]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  exact weighted_pred (fun g => v g i = j ∧ v g k = l) _

theorem cell_linear {m : ℕ} (hm : 4 ≤ m) (c : Fin m → Fin m → ℝ) (i j : Fin m) :
    2 * cell (fun g => linearStatistic c g.val) i j = weightSum (linearStatistic c) i j := by
  unfold cell weightSum
  rw [cells_expand (fun g : alternatingGroup (Fin m) => g.val), cells_expand (fun σ : Equiv.Perm (Fin m) => σ)]
  simp only [Finset.mul_sum, ← mul_assoc, alt_joint_half hm]

theorem cell_memInd {m : ℕ} (D : Set (alternatingGroup (Fin m))) (i j : Fin m) :
    cell (memInd D) i j = ({g ∈ D | g.val i=j}.ncard:ℝ) := by
  unfold cell memInd
  have eq (g : alternatingGroup (Fin m)) :
      (if g.val i=j then (if g∈D then (1:ℝ) else 0) else 0) =
        if g ∈ {h ∈ D | h.val i=j} then 1 else 0 := by
    by_cases p : g∈D <;> simp [p]
  simp_rw [eq]
  rw [Finset.sum_boole,Set.ncard_eq_toFinset_card']
  have fs : (Finset.univ.filter (fun g : alternatingGroup (Fin m) => g ∈ {h ∈ D | h.val i=j})) =
      {h ∈ D | h.val i=j}.toFinset := by ext g; simp
  rw [fs]

theorem cell_const {m : ℕ} (hm : 4 ≤ m) (D : Set (alternatingGroup (Fin m))) (i j : Fin m) :
    2 * cell (fun _ => mass D) i j = (D.ncard:ℝ)/m := by
  unfold cell
  rw [weighted_pred (fun g : alternatingGroup (Fin m) => g.val i=j) (mass D), ← mul_assoc, alt_one_card hm]
  have fac : m.factorial = m * (m-1).factorial := by cases m <;> simp_all [Nat.factorial_succ]
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold mass
  rw [fac,Nat.cast_mul]
  field_simp

theorem residual_cell_zero {m : ℕ} (hm : 4 ≤ m) (D : Set (alternatingGroup (Fin m))) (i j : Fin m) :
    cell (residual D) i j = 0 := by
  have hL := cell_linear hm (coefficient D) i j
  have hcenter := OMA.Green4Triple.centered_coefficients (show 2 ≤ m by omega) D
  change 2 * cell _ _ _ = ∑ σ : Equiv.Perm (Fin m), if σ i = j then linearStatistic (coefficient D) σ else 0 at hL
  rw [conditional_linear _ hcenter.1 hcenter.2 i j] at hL
  change 2 * cell _ _ _ = (((m-1).factorial:ℝ)+(m-2).factorial)*
    (((m:ℝ)-1)/m * ((({g ∈ D | g.val i = j}.ncard : ℕ) : ℝ)/(m-1).factorial - (D.ncard:ℝ)/m.factorial)) at hL
  rw [lambda_mul_coefficient m (by omega)] at hL
  have hadd : cell (residual D) i j = cell (memInd D) i j - 2*cell (fun _ => mass D) i j -
      2*cell (fun g => linearStatistic (coefficient D) g.val) i j := by
    unfold cell residual
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro g _
    by_cases h : g.val i=j <;> simp [h]
  rw [hadd,cell_memInd,cell_const hm,hL]
  ring

theorem residual_sum_zero {m : ℕ} (hm : 4 ≤ m) (D : Set (alternatingGroup (Fin m))) :
    ∑ g, residual D g = 0 := by
  let i : Fin m := ⟨0,by omega⟩
  have e : (∑ j, cell (residual D) i j) = ∑ g, residual D g := by
    unfold cell
    rw [sum_comm]
    simp
  rw [← e]
  simp [residual_cell_zero hm]

theorem residual_orthogonal {m : ℕ} (hm : 4 ≤ m) (D : Set (alternatingGroup (Fin m)))
    (c : Fin m → Fin m → ℝ) : ∑ g, residual D g * linearStatistic c g.val = 0 := by
  have e : (∑ g, residual D g * linearStatistic c g.val) = ∑ i, ∑ j, c i j * cell (residual D) i j := by
    unfold linearStatistic cell
    simp only [Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    simp [mul_ite,mul_comm]
  rw [e]
  simp [residual_cell_zero hm]

theorem residual_energy {m : ℕ} (hm : 4 ≤ m) (D : Set (alternatingGroup (Fin m))) :
    ∑ g, (residual D g)^2 ≤ (D.ncard:ℝ) := by
  let low (g : alternatingGroup (Fin m)) := 2*mass D + 2*linearStatistic (coefficient D) g.val
  have orth : ∑ g, residual D g * low g = 0 := by
    have e (g : alternatingGroup (Fin m)) : residual D g * low g = 2*mass D*residual D g +
        2*(residual D g*linearStatistic (coefficient D) g.val) := by dsimp [low]; ring
    simp only [e,sum_add_distrib,← mul_sum,residual_sum_zero hm D,residual_orthogonal hm D,mul_zero,add_zero]
  have decomp (g : alternatingGroup (Fin m)) : (memInd D g)^2 =
      residual D g ^ 2 + 2*(residual D g * low g) + low g ^ 2 := by dsimp [residual,low]; ring
  have indSq : (∑ g, (memInd D g)^2) = (D.ncard : ℝ) := by
    simpa [memInd,ite_pow] using weighted_card D 1
  have p := Finset.sum_nonneg (s:=Finset.univ) fun g _ => sq_nonneg (low g)
  simp only [decomp,sum_add_distrib,← mul_sum,orth,mul_zero,add_zero] at indSq
  linarith


end OMA.Green4Alt
end

section
/- The high-frequency convolution cut on the alternating group suffices for
the exact factorial-normalized estimate in KLM Proposition 2.14. -/

open Filter OMA.Green4HighDegree OMA.Green4Pair OMA.Green4Alt
open scoped Classical

namespace OMA.Green4Triple

theorem residual_even {m : ℕ} (D : Set (alternatingGroup (Fin m))) (g : alternatingGroup (Fin m)) :
    OMA.Green4Alt.residual D g = altResidual D g.val := by
  have e : g.val ∈ Subtype.val '' D ↔ g ∈ D := by
    constructor
    · rintro ⟨a,ha,eq⟩
      exact Subtype.val_injective eq ▸ ha
    · exact fun h => ⟨g,h,rfl⟩
  simp only [OMA.Green4Alt.residual,OMA.Green4Alt.memInd,OMA.Green4Alt.mass,altResidual,
    OMA.Green4Parseval.indicator,e,paperMass]

theorem registered_of_high_cut (gap : HighCutGap) :
    OMA.Green4MixingSpectral.H1 := by
  apply registered_of_residual_cut gap
  filter_upwards [eventually_ge_atTop 4] with m hm
  intro D
  constructor
  · intro i j
    simpa only [OMA.Green4Alt.cell, ← residual_even] using residual_cell_zero hm D i j
  · simpa only [energy, ← residual_even] using residual_energy hm D


end OMA.Green4Triple
end

section
/- A real finite-dimensional multiplicity estimate for the Hilbert–Schmidt trace.
The positive eigenspaces alone enter the lower bound on multiplicity.
The analytical step is the trace method used in KLM, Section 2.7. -/

open Module Module.End
open scoped RealInnerProductSpace

namespace OMA.Green4Multiplicity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- In the trace of a positive operator, every eigenvalue occurs with its geometric multiplicity. -/
theorem eigenspace_mul_le_trace {T : E →ₗ[ℝ] E} (hT : T.IsPositive) (u : ℝ) :
    (Module.finrank ℝ (eigenspace T u) : ℝ) * u ≤ LinearMap.trace ℝ E T := by
  classical
  let v := hT.isSymmetric.eigenvalues (n := Module.finrank ℝ E) rfl
  let s := Finset.univ.filter fun i => v i = u
  have hc : s.card = Module.finrank ℝ (eigenspace T u) :=
    hT.isSymmetric.card_filter_eigenvalues_eq rfl u
  have ht : LinearMap.trace ℝ E T = ∑ i, v i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hT.isSymmetric.trace_eq_sum_eigenvalues (n := Module.finrank ℝ E) rfl
  rw [← hc,ht]
  calc
    (s.card : ℝ)*u = ∑ _i ∈ s, u := by simp
    _ = ∑ i ∈ s, v i := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2.symm
    _ ≤ ∑ i, v i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => hT.nonneg_eigenvalues rfl i)

/-- Positive operators with nonzero eigenspaces at least `d`-dimensional
have Rayleigh quotients at most `trace(T)/d`. The statement also covers `d=0`. -/
theorem rayleigh_mul_le_trace {T : E →ₗ[ℝ] E} (hT : T.IsPositive) (d : ℕ)
    (hgap : ∀ u : ℝ, 0 < u → HasEigenvalue T u → d ≤ Module.finrank ℝ (eigenspace T u))
    (x : E) : (d:ℝ) * ⟪x,T x⟫ ≤ LinearMap.trace ℝ E T * ‖x‖^2 := by
  classical
  let v := hT.isSymmetric.eigenvalues (n := Module.finrank ℝ E) rfl
  let b := hT.isSymmetric.eigenvectorBasis (n := Module.finrank ℝ E) rfl
  have hev (i) : (d:ℝ)*v i ≤ LinearMap.trace ℝ E T := by
    have bound := eigenspace_mul_le_trace hT (v i)
    rcases (hT.nonneg_eigenvalues (n := Module.finrank ℝ E) rfl i).eq_or_lt with h|h
    · change 0 = v i at h
      simpa [← h] using bound
    · have hf := hgap (v i) h (hT.isSymmetric.hasEigenvalue_eigenvalues rfl i)
      have hf' : (d:ℝ) ≤ Module.finrank ℝ (eigenspace T (v i)) := by exact_mod_cast hf
      exact (mul_le_mul_of_nonneg_right hf' h.le).trans bound
  have action (i) : ⟪b i, T x⟫ = v i * ⟪b i,x⟫ := by
    rw [← hT.isSymmetric (b i) x]
    change ⟪T (hT.isSymmetric.eigenvectorBasis rfl i),x⟫ = _
    rw [hT.isSymmetric.apply_eigenvectorBasis]
    exact real_inner_smul_left _ _ _
  rw [← b.sum_inner_mul_inner x (T x), ← b.sum_sq_inner_right x, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [action, real_inner_comm (b i) x]
  calc
    _ = ((d:ℝ)*v i) * ⟪b i,x⟫^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hev i) (sq_nonneg _)

/-- Squared-norm form, with the Gram trace of an arbitrary operator. -/
theorem gram_norm_bound (L : E →ₗ[ℝ] F) (d : ℕ)
    (hgap : ∀ u : ℝ, 0 < u → HasEigenvalue (L.adjoint.comp L) u →
      d ≤ Module.finrank ℝ (eigenspace (L.adjoint.comp L) u)) (x : E) :
    (d:ℝ) * ‖L x‖^2 ≤ LinearMap.trace ℝ E (L.adjoint.comp L) * ‖x‖^2 := by
  have h := rayleigh_mul_le_trace (LinearMap.isPositive_adjoint_comp_self L) d hgap x
  simpa only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] using h


theorem gram_trace_eq_basis_energy {ι : Type*} [Fintype ι] (L : E →ₗ[ℝ] F)
    (b : OrthonormalBasis ι ℝ E) :
    LinearMap.trace ℝ E (L.adjoint.comp L) = ∑ i, ‖L (b i)‖^2 := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- On a part of the regular representation whose positive Gram eigenspaces
have dimension at least `d`, the norm loses the factor `sqrt d`. -/
theorem gram_operator_bound (L : E →ₗ[ℝ] F) (d : ℕ) (hd : 0 < d)
    (hgap : ∀ u : ℝ, 0 < u → HasEigenvalue (L.adjoint.comp L) u →
      d ≤ Module.finrank ℝ (eigenspace (L.adjoint.comp L) u)) :
    ‖L.toContinuousLinearMap‖ ≤ Real.sqrt (LinearMap.trace ℝ E (L.adjoint.comp L) / d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have htr : 0 ≤ LinearMap.trace ℝ E (L.adjoint.comp L) := by
    rw [gram_trace_eq_basis_energy L (stdOrthonormalBasis ℝ E)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  change ‖L x‖ ≤ _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (div_nonneg htr hd'.le), div_mul_eq_mul_div, le_div_iff₀ hd']
  simpa only [mul_comm (d:ℝ) _] using gram_norm_bound L d hgap x


end OMA.Green4Multiplicity
end

section
/- From the dimension of invariant subspaces to the high-degree convolution estimate. -/

open Module Module.End

namespace OMA.Green4Multiplicity

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A nonzero Gram eigenspace lies in the range of the Gram operator and is
invariant under every commuting symmetry. No complete reducibility hypothesis is needed. -/
theorem gram_bound_of_invariant_gap (L : E →ₗ[ℝ] F) (d : ℕ)
    (ρ : ι → E →ₗ[ℝ] E) (U : Submodule ℝ E)
    (hrange : LinearMap.range (L.adjoint.comp L) ≤ U)
    (hcomm : ∀ i x, (L.adjoint.comp L) (ρ i x) = ρ i ((L.adjoint.comp L) x))
    (gap : ∀ W : Submodule ℝ E, W ≠ ⊥ → W ≤ U →
      (∀ i x, x ∈ W → ρ i x ∈ W) → d ≤ Module.finrank ℝ W)
    (x : E) : (d:ℝ)*‖L x‖^2 ≤ LinearMap.trace ℝ E (L.adjoint.comp L)*‖x‖^2 := by
  apply gram_norm_bound L d _ x
  intro μ hμ heig
  apply gap _ (hasEigenvalue_iff.mp heig)
  · intro y hy
    have eq := mem_eigenspace_iff.mp hy
    have hmem := U.smul_mem μ⁻¹ (hrange (show (L.adjoint.comp L) y ∈
      LinearMap.range (L.adjoint.comp L) from ⟨y,rfl⟩))
    simpa only [eq, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul] using hmem
  · intro i y hy
    rw [mem_eigenspace_iff, hcomm, mem_eigenspace_iff.mp hy, map_smul]


end OMA.Green4Multiplicity
end

section
/- Euclidean normalization of the regular convolution matrix and its right action. -/

open Finset Matrix WithLp
open scoped RealInnerProductSpace

namespace OMA.Green4HighDegree

variable {G X : Type*} [Group G] [Fintype G] [DecidableEq G]

noncomputable def convolutionOp (f : G → ℝ) := (kernel f).toEuclideanLin

noncomputable def translationOp (t : G) : EuclideanSpace ℝ G →ₗ[ℝ] EuclideanSpace ℝ G where
  toFun v := toLp 2 (rightTranslate t (ofLp v))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem gram_apply (f : G → ℝ) (v : EuclideanSpace ℝ G) :
    ofLp (((convolutionOp f).adjoint.comp (convolutionOp f)) v) =
    ((kernel f)ᵀ * kernel f).mulVec (ofLp v) := by
  simp only [convolutionOp,LinearMap.comp_apply,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.toEuclideanLin_apply, ofLp_toLp, Matrix.mulVec_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial]

theorem gram_commutes_translation (f : G → ℝ) (t : G) (v : EuclideanSpace ℝ G) :
    ((convolutionOp f).adjoint.comp (convolutionOp f)) (translationOp t v) =
      translationOp t (((convolutionOp f).adjoint.comp (convolutionOp f)) v) := by
  apply (WithLp.ofLp_injective 2)
  rw [gram_apply]
  change ((kernel f)ᵀ * kernel f).mulVec (rightTranslate t (ofLp v)) = rightTranslate t _
  exact (gram_rightTranslate f (ofLp v) t).trans (congrArg (rightTranslate t) (gram_apply f v).symm)

theorem gram_trace_energy (f : G → ℝ) :
    LinearMap.trace ℝ _ ((convolutionOp f).adjoint.comp (convolutionOp f)) = (Fintype.card G : ℝ)*energy f := by
  rw [OMA.Green4Multiplicity.gram_trace_eq_basis_energy (convolutionOp f) (EuclideanSpace.basisFun G ℝ),
    ← kernel_energy, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp [convolutionOp,EuclideanSpace.basisFun_apply,Matrix.toEuclideanLin_apply,Matrix.mulVec,dotProduct,
    EuclideanSpace.single_apply]

theorem product_test (f a b : G → ℝ) :
    ⟪toLp 2 a, (convolutionOp f) (toLp 2 (fun y => b y⁻¹))⟫ =
      ∑ x, ∑ y, a x * b y * f (x*y) := by
  rw [convolutionOp, Matrix.toEuclideanLin_apply_piLp_toLp, EuclideanSpace.inner_toLp_toLp]
  change (∑ x, ((kernel f).mulVec (fun y => b y⁻¹)) x * star (a x)) = _
  apply Finset.sum_congr rfl
  intro x _
  simp only [Matrix.mulVec, dotProduct, star_trivial, Finset.sum_mul]
  calc
    _ = ∑ y : G, a x*b y⁻¹*f (x*y⁻¹) := Finset.sum_congr rfl (fun y _ => by simp [kernel]; ring)
    _ = _ := Equiv.sum_comp (Equiv.inv G) (fun y => a x*b y*f (x*y))


end OMA.Green4HighDegree
end

section
/- Transport an invariant dimension bound from the coordinate vector space. -/

open Module

namespace OMA.Green4Multiplicity

variable {E P ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup P] [Module ℝ P]

theorem invariant_gap_transport (e : E ≃ₗ[ℝ] P) (ρ : ι → E →ₗ[ℝ] E)
    (σ : ι → P →ₗ[ℝ] P) (U : Submodule ℝ E) (V : Submodule ℝ P)
    (hU : ∀ x ∈ U, e x ∈ V) (equivariance : ∀ i x, e (ρ i x) = σ i (e x))
    (d : ℕ) (gap : ∀ W : Submodule ℝ P, W ≠ ⊥ → W ≤ V →
      (∀ i x, x ∈ W → σ i x ∈ W) → d ≤ finrank ℝ W) :
    ∀ W : Submodule ℝ E, W ≠ ⊥ → W ≤ U →
      (∀ i x, x ∈ W → ρ i x ∈ W) → d ≤ finrank ℝ W := by
  intro W hW inc stab
  let W' := W.map e.toLinearMap
  have hn : W' ≠ ⊥ := by
    intro hb
    apply hW
    apply le_bot_iff.mp
    intro x hx
    have mem : e x ∈ W' := ⟨x,hx,rfl⟩
    rw [hb,Submodule.mem_bot] at mem
    exact (Submodule.mem_bot ℝ).mpr (e.map_eq_zero_iff.mp mem)
  have hin : W' ≤ V := by rintro _ ⟨x,hx,rfl⟩; exact hU x (inc hx)
  have hs : ∀ i x, x ∈ W' → σ i x ∈ W' := by
    rintro i _ ⟨x,hx,rfl⟩
    exact ⟨ρ i x,stab i x hx,equivariance i x⟩
  exact (gap W' hn hin hs).trans_eq (e.finrank_map_eq W)


end OMA.Green4Multiplicity
end

section
/- The unnormalized product cut bound from a dimension gap in the residual regular representation. -/

open Finset Matrix WithLp Module
open scoped RealInnerProductSpace

namespace OMA.Green4HighDegree

variable {G X : Type*} [Group G] [Fintype G] [DecidableEq G] [MulAction G X] [DecidableEq X]

def rawTranslation (t : G) : (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun := rightTranslate t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def zeroSpace (G X : Type*) [Group G] [Fintype G] [MulAction G X] [DecidableEq X] : Submodule ℝ (G → ℝ) where
  carrier := {f | ∀ i j : X, ∑ g, coordinate i j g * f g = 0}
  zero_mem' := by simp
  add_mem' := by intro f h hf hh i j; simp only [Pi.add_apply,mul_add,sum_add_distrib,hf i j,hh i j,add_zero]
  smul_mem' := by
    intro c f hf i j
    change (∑ g, coordinate i j g * (c*f g)) = 0
    simpa only [mul_left_comm (coordinate i j _) c,← Finset.mul_sum,hf i j,mul_zero]

theorem mem_zeroSpace (f : G → ℝ) : f ∈ zeroSpace G X ↔
    ∀ i j : X, (∑ g, if g • i = j then f g else 0) = 0 := by
  change (∀ i j : X, ∑ g, coordinate i j g*f g = 0) ↔ _
  simp only [coordinate,ite_mul,one_mul,zero_mul]

/-- Every nonzero right-translation-invariant subspace with vanishing one-point marginals
has dimension at least d. This assumption contains neither convolutions nor product counts. -/
def GroupDimensionGap (G X : Type*) [Group G] [Fintype G] [MulAction G X] [DecidableEq X] (d : ℕ) : Prop :=
  ∀ W : Submodule ℝ (G → ℝ), W ≠ ⊥ → W ≤ zeroSpace G X →
    (∀ t x, x∈W → rightTranslate t x∈W) → d ≤ finrank ℝ W

theorem gram_range_in_zeroSpace (f : G → ℝ) (hf : f ∈ zeroSpace G X) :
    LinearMap.range ((convolutionOp f).adjoint.comp (convolutionOp f)) ≤
      (zeroSpace G X).comap (WithLp.linearEquiv 2 ℝ (G → ℝ)).toLinearMap := by
  rintro _ ⟨x,rfl⟩ i j
  have hz : convolutionOp f (toLp 2 (coordinate i j)) = 0 := by
    apply (WithLp.ofLp_injective 2)
    funext t
    exact (mulVec_coordinate f i j t).trans ((mem_zeroSpace f).mp hf j (t • i))
  have h := LinearMap.adjoint_inner_left (convolutionOp f) (toLp 2 (coordinate i j)) ((convolutionOp f) x)
  rw [hz,inner_zero_right] at h
  change (∑ g, coordinate i j g * (ofLp ((convolutionOp f).adjoint ((convolutionOp f) x))) g) = 0
  simpa only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial,ofLp_toLp] using h

theorem finite_cut_of_dimension_gap {d : ℕ} (gap : GroupDimensionGap G X d) (f : G → ℝ)
    (hf : f ∈ zeroSpace G X) (a b : G → ℝ) :
    (∑ x, ∑ y, a x*b y*f (x*y))^2 * d ≤ (Fintype.card G : ℝ)*energy f*energy a*energy b := by
  let e := WithLp.linearEquiv 2 ℝ (G → ℝ)
  let U := (zeroSpace G X).comap e.toLinearMap
  have gt := OMA.Green4Multiplicity.invariant_gap_transport e translationOp rawTranslation U
    (zeroSpace G X) (fun _ h => h) (fun _ _ => rfl) d gap
  let v := toLp 2 (fun y => b y⁻¹)
  let u := toLp 2 a
  have bound := OMA.Green4Multiplicity.gram_bound_of_invariant_gap (convolutionOp f) d translationOp U
    (gram_range_in_zeroSpace f hf) (gram_commutes_translation f) gt v
  rw [gram_trace_energy] at bound
  have hu : ‖u‖^2 = energy a := EuclideanSpace.real_norm_sq_eq _
  have hv : ‖v‖^2 = energy b := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp (Equiv.inv G) (fun y => b y ^ 2)
  rw [hv] at bound
  have cauchy := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u ((convolutionOp f) v)) 2
  rw [sq_abs,mul_pow,hu] at cauchy
  have ce := mul_le_mul_of_nonneg_right cauchy (Nat.cast_nonneg d)
  have be := mul_le_mul_of_nonneg_left bound (show 0 ≤ energy a from Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [← product_test]
  change ⟪u,(convolutionOp f) v⟫^2 * d ≤ _
  linarith only [ce,be]


end OMA.Green4HighDegree
end

section
/- Only a quadratic lower bound on the dimension of nonzero invariant
subspaces of the high-degree part of the regular representation remains. -/

open Filter Finset OMA.Green4HighDegree
open scoped Classical

namespace OMA.Green4Triple

def QuadraticDimensionGap : Prop := ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ m : ℕ in atTop,
  ∃ d : ℕ, (m:ℝ)^2 ≤ L^2 * (d:ℝ) ∧ GroupDimensionGap (alternatingGroup (Fin m)) (Fin m) d

theorem cut_gap_of_dimension_gap (h : QuadraticDimensionGap) : HighCutGap := by
  rcases h with ⟨L,hL,hg⟩
  refine ⟨L,hL,?_⟩
  filter_upwards [hg] with m hg
  obtain ⟨d,scale,dim⟩ := hg
  refine ⟨d,scale,?_⟩
  intro f null A B
  have hf : f ∈ zeroSpace (alternatingGroup (Fin m)) (Fin m) := (mem_zeroSpace f).mpr null
  have bound := finite_cut_of_dimension_gap dim f hf (fun a => if a∈A then 1 else 0)
    (fun b => if b∈B then 1 else 0)
  rw [indicator_energy A,indicator_energy B,output_as_kernel] at bound
  rw [cut_as_kernel A B f]
  exact bound

theorem registered_of_quadratic_dimension_gap (h : QuadraticDimensionGap) :
    OMA.Green4MixingSpectral.H1 :=
  registered_of_high_cut (cut_gap_of_dimension_gap h)


end OMA.Green4Triple
end

section
/- The uniform alternating-group higher-degree product-count estimate. -/

open Filter Finset

namespace OMA.Green4HighDegree

theorem quadratic_dimension_gap : OMA.Green4Triple.QuadraticDimensionGap := by
  refine ⟨8, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 16] with m hm
  let d := m^2 / 32
  refine ⟨d, ?_, ?_⟩
  · have hs : 32 ≤ m^2 := by nlinarith [Nat.mul_le_mul hm hm]
    have hscale : m^2 ≤ 64*d := by dsimp [d]; omega
    norm_num
    exact_mod_cast hscale
  · intro W hW inside stable
    have bound := alternating_regular_high_gap (by omega : 10 ≤ m) W hW stable
      (fun f hf => (mem_zeroSpace f).mp (inside hf))
    dsimp [d]
    omega

theorem complete : OMA.Green4MixingSpectral.H1 :=
  OMA.Green4Triple.registered_of_quadratic_dimension_gap quadratic_dimension_gap


end OMA.Green4HighDegree
end

theorem OMA.Green4Mixing.higher_degree : OMA.Green4MixingSpectral.H1 := OMA.Green4HighDegree.complete
end

section
/- Unconditional control of the degree-one correlation in Green's fourth problem.
The proof combines finite Bessel/Parseval with the negative-part entropy estimate, the
Carlen–Lieb–Loss permanent inequality, and the four-sign Frobenius contraction bound.
Keevash, Lifshitz and Minzer (arXiv:2205.15191), §§3.1–3.4; Sean Eberhard (arXiv:1512.03517),
§4; Eric Carlen, Elliott Lieb and Michael Loss (arXiv:math/0508096). -/

section
/- The four-term trace bound gives the registered bounded negative-correlation estimate. -/



section

/- Quantitative absorption of the level-one errors in the KLM mixing estimate. -/

open Filter

namespace OMA.Green4Fourier

theorem log_inv_between {m a : ℝ} (hm : 0 < m) (ha : 1/m ≤ a) (ha' : a ≤ 1) :
    0 ≤ Real.log (1/a) ∧ Real.log (1/a) ≤ Real.log m := by
  have ha₀ : 0 < a := (by positivity : 0 < 1/m).trans_le ha
  refine ⟨Real.log_nonneg ((le_div_iff₀ ha₀).mpr (by simpa using ha')), ?_⟩
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ ha₀]
  simpa [mul_comm] using (div_le_iff₀ hm).mp ha

theorem single_linear_error {m D L a q : ℝ} (k : ℕ) (hm : 1 ≤ m) (hD : 0 < D)
    (hL : 0 ≤ L) (ha : 1/m ≤ a) (ha' : a ≤ 1) (hq : 0 ≤ q)
    (hlarge : (D*L)^2 * Real.log m^(2*k) / m ≤ q) :
    a * L * Real.log (1/a)^k * Real.sqrt (q/m) ≤ a*q / D := by
  have hm₀ : 0 < m := by linarith
  have ha₀ : 0 ≤ a := le_trans (by positivity: 0 ≤ 1/m) ha
  have hlog := log_inv_between hm₀ ha ha'
  have hpow := pow_le_pow_left₀ hlog.1 hlog.2 k
  have hqdiv : 0 ≤ q/m := by positivity
  have hlimit : (D*L*Real.log m^k)^2 ≤ q*m := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
    exact (div_le_iff₀ hm₀).mp hlarge
  have hbase : D*L*Real.log m^k*Real.sqrt (q/m) ≤ q := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hq
    calc
      _ = (D*L*Real.log m^k)^2 * (q/m) := by rw [mul_pow, Real.sq_sqrt hqdiv]
      _ ≤ (q*m) * (q/m) := mul_le_mul_of_nonneg_right hlimit hqdiv
      _ = _ := by field_simp
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
    (mul_nonneg hD.le hL)) (Real.sqrt_nonneg (q/m))
  have h := mul_le_mul_of_nonneg_left (hs.trans hbase) ha₀
  rw [le_div_iff₀ hD]
  linarith only [h]

theorem eventually_three_log_error (D L : ℝ) (k : ℕ) (hD : 0 < D) (hL : 0 ≤ L) :
    ∀ᶠ m : ℕ in atTop, ∀ a b c : ℝ,
      1/(m:ℝ) ≤ a → a ≤ 1 → 1/(m:ℝ) ≤ b → b ≤ 1 → 1/(m:ℝ) ≤ c → c ≤ 1 →
      L*(a*b*c)*Real.log (1/(a*b*c))^k / Real.sqrt m ≤ (a*b*c)/D := by
  have eventually_dom := OMA.Green4Stability.eventually_log_loss_lt (D*L*3^k) k
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [eventually_dom,eventually_ge_atTop (1:ℕ)] with m hdom hm a b c ha ha' hb hb' hc hc'
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ha₀ := lt_of_lt_of_le (by positivity : 0 < 1/(m:ℝ)) ha
  have hb₀ := lt_of_lt_of_le (by positivity : 0 < 1/(m:ℝ)) hb
  have hc₀ := lt_of_lt_of_le (by positivity : 0 < 1/(m:ℝ)) hc
  have hla := log_inv_between hm₀ ha ha'
  have hlb := log_inv_between hm₀ hb hb'
  have hlc := log_inv_between hm₀ hc hc'
  have hadd : Real.log (1/(a*b*c)) = Real.log (1/a) + Real.log (1/b) + Real.log (1/c) := by
    simp only [one_div, Real.log_inv, Real.log_mul (mul_ne_zero ha₀.ne' hb₀.ne') hc₀.ne',
      Real.log_mul ha₀.ne' hb₀.ne']; ring
  have hlo : 0 ≤ Real.log (1/(a*b*c)) := by rw [hadd]; linarith only [hla.1,hlb.1,hlc.1]
  have hhi : Real.log (1/(a*b*c)) ≤ 3*Real.log m := by rw [hadd]; linarith only [hla.2,hlb.2,hlc.2]
  have hpow := pow_le_pow_left₀ hlo hhi k
  rw [mul_pow] at hpow
  rw [Real.rpow_zero, mul_one, ← Real.sqrt_eq_rpow] at hdom
  have hbound : D*L*Real.log (1/(a*b*c))^k ≤ Real.sqrt m := by
    linarith only [mul_le_mul_of_nonneg_left hpow (mul_nonneg hD.le hL), hdom]
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hm₀) hD]
  linarith only [mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ a*b*c)]


end OMA.Green4Fourier
end

section

/- A single density threshold absorbs all four terms of the degree-one trace estimate. -/

open Filter

namespace OMA.Green4Fourier

noncomputable def traceErrors (m L : ℝ) (k j : ℕ) (a b c : ℝ) : ℝ :=
  a*L*Real.log (1/a)^k*Real.sqrt (b*c/m) +
  b*L*Real.log (1/b)^k*Real.sqrt (c*a/m) +
  c*L*Real.log (1/c)^k*Real.sqrt (a*b/m) +
  L*(a*b*c)*Real.log (1/(a*b*c))^j / Real.sqrt m

theorem eventually_absorb_trace_errors (L : ℝ) (k j : ℕ) (hL : 0 ≤ L) :
    ∀ᶠ m : ℕ in atTop, ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      max 1 ((16*L)^2) * Real.log (m:ℝ)^(2*k) / m ≤ min (a*b) (min (b*c) (c*a)) →
      traceErrors m L k j a b c ≤ (a*b*c)/4 := by
  filter_upwards [eventually_three_log_error 16 L j (by norm_num) hL,
    eventually_pair_floor ((16*L)^2) (2*k), eventually_one_le_log_nat, eventually_ge_atTop (1:ℕ)]
    with m herr hfloor hlog hm a b c ha ha' hb hb' hc hc' hlarge
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hpoly : (16*L)^2 * Real.log (m:ℝ)^(2*k) / m ≤
       max 1 ((16*L)^2) * Real.log (m:ℝ)^(2*k) / m := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith) _)
  rw [le_min_iff, le_min_iff] at hlarge
  have alo : 1/(m:ℝ) ≤ a := (hfloor.trans hlarge.1).trans (by simpa using mul_le_mul_of_nonneg_left hb' ha)
  have blo : 1/(m:ℝ) ≤ b := (hfloor.trans hlarge.2.1).trans (by simpa using mul_le_mul_of_nonneg_left hc' hb)
  have clo : 1/(m:ℝ) ≤ c := (hfloor.trans hlarge.2.2).trans (by simpa using mul_le_mul_of_nonneg_left ha' hc)
  have h₁ := single_linear_error k hm' (by norm_num : (0:ℝ)<16) hL alo ha'
    (mul_nonneg hb hc) (hpoly.trans hlarge.2.1)
  have h₂ := single_linear_error k hm' (by norm_num : (0:ℝ)<16) hL blo hb'
    (mul_nonneg hc ha) (hpoly.trans hlarge.2.2)
  have h₃ := single_linear_error k hm' (by norm_num : (0:ℝ)<16) hL clo hc'
    (mul_nonneg ha hb) (hpoly.trans hlarge.1)
  have h₄ := herr a b c alo ha' blo hb' clo hc'
  unfold traceErrors
  linarith only [h₁,h₂,h₃,h₄]


end OMA.Green4Fourier
end

section

/- Deduce the submitted degree-one hypothesis from a four-term trace bound. -/

open Filter OMA.Green4Pair

namespace OMA.Green4Fourier

theorem paperMass_le_one {m : ℕ} (A : Set (alternatingGroup (Fin m))) : paperMass A ≤ 1 := by
  have h := Nat.card_le_card_of_injective (fun g : alternatingGroup (Fin m) => (g : Equiv.Perm (Fin m)))
    Subtype.val_injective
  rw [Nat.card_perm, Nat.card_fin] at h
  unfold paperMass
  apply (div_le_one (show 0 < (m.factorial : ℝ) by positivity)).mpr
  exact_mod_cast A.ncard_le_card.trans h

/-- The absolute coefficient and both logarithmic exponents are uniform in rank
and in the three sets, as in the negative-sign estimates in KLM's Lemma 3.8. -/
def FourTermTraceBound : Prop := ∃ L : ℝ, 0 ≤ L ∧ ∃ k j : ℕ, ∀ᶠ m : ℕ in atTop,
  ∀ A B D : Set (alternatingGroup (Fin m)),
    0 < paperMass A → 0 < paperMass B → 0 < paperMass D →
    -traceErrors m L k j (paperMass A) (paperMass B) (paperMass D) ≤ firstTrace A B D

theorem trace_hypothesis_of_four_terms (H : FourTermTraceBound) :
    OMA.Green4MixingSpectral.H2 := by
  obtain ⟨L,hL,k,j,hb⟩ := H
  refine ⟨max 1 ((16*L)^2), by positivity, 2*k, ?_⟩
  filter_upwards [hb,eventually_absorb_trace_errors L k j hL,
    eventually_pair_floor ((16*L)^2) (2*k),eventually_ge_atTop (1:ℕ)] with m htrace hsmall hfloor hm
  intro A B D
  change max 1 ((16*L)^2) * Real.log (m:ℝ)^(2*k) / m < min (paperMass A * paperMass B)
    (min (paperMass B * paperMass D) (paperMass D * paperMass A)) →
    -(paperMass A * paperMass B * paperMass D)/4 ≤ firstTrace A B D
  intro hbig
  have ha : 0 ≤ paperMass A := by unfold paperMass; positivity
  have hb' : 0 ≤ paperMass B := by unfold paperMass; positivity
  have hd : 0 ≤ paperMass D := by unfold paperMass; positivity
  have hn : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpos := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/m) hfloor
  have hprod := hpos.trans hbig
  simp only [lt_min_iff] at hprod
  have posA : 0 < paperMass A := by
    rcases ha.eq_or_lt with he | he
    · simp [← he] at hprod
    · exact he
  have posB : 0 < paperMass B := by
    rcases hb'.eq_or_lt with he | he
    · simp [← he] at hprod
    · exact he
  have posD : 0 < paperMass D := by
    rcases hd.eq_or_lt with he | he
    · simp [← he] at hprod
    · exact he
  have numerical := hsmall _ _ _ ha (paperMass_le_one _) hb' (paperMass_le_one _) hd (paperMass_le_one _) hbig.le
  have analytic := htrace A B D posA posB posD
  linarith only [numerical,analytic]


end OMA.Green4Fourier
end
end

section
/- Frobenius norm control of the triple tensor contraction in KLM Lemma 3.7. -/

open scoped BigOperators Matrix.Norms.Frobenius

namespace OMA.Green4MatrixTrace

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

theorem norm_eq_sqrt_sum (X : Matrix I J ℝ) :
    ‖X‖ = Real.sqrt (∑ i, ∑ j, (X i j)^2) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

theorem pairing_le (X Y : Matrix I J ℝ) :
    ∑ i, ∑ j, X i j * Y i j ≤ ‖X‖ * ‖Y‖ := by
  rw [norm_eq_sqrt_sum, norm_eq_sqrt_sum]
  simpa only [Fintype.sum_prod_type] using
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p : I × J ↦ X p.1 p.2) (fun p ↦ Y p.1 p.2))

theorem abs_pairing_le (X Y : Matrix I J ℝ) :
    |∑ i, ∑ j, X i j * Y i j| ≤ ‖X‖ * ‖Y‖ := by
  apply abs_le.mpr
  constructor
  · have h := pairing_le X (-Y)
    simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, norm_neg] at h
    linarith
  · exact pairing_le X Y

noncomputable def contraction (B : Matrix I K ℝ) (A : Matrix K J ℝ) (D : Matrix I J ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, B i k * A k j * D i j

theorem abs_contraction_le (B : Matrix I K ℝ) (A : Matrix K J ℝ) (D : Matrix I J ℝ) :
    |contraction B A D| ≤ ‖B‖ * ‖A‖ * ‖D‖ := by
  calc
    |contraction B A D| = |∑ i, ∑ j, (B * A) i j * D i j| := by
      simp only [contraction, Matrix.mul_apply, Finset.sum_mul]
    _ ≤ ‖B*A‖ * ‖D‖ := abs_pairing_le _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul B A) (norm_nonneg D)


theorem contraction_nonneg (B : Matrix I K ℝ) (A : Matrix K J ℝ) (D : Matrix I J ℝ)
    (hB : ∀ i k, 0 ≤ B i k) (hA : ∀ k j, 0 ≤ A k j) (hD : ∀ i j, 0 ≤ D i j) :
    0 ≤ contraction B A D := by
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (hB i k) (hA k j)) (hD i j)

theorem contraction_sub_left (B C : Matrix I K ℝ) (A : Matrix K J ℝ) (D : Matrix I J ℝ) :
    contraction (B-C) A D = contraction B A D - contraction C A D := by
  simp only [contraction, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem contraction_sub_middle (B : Matrix I K ℝ) (A C : Matrix K J ℝ) (D : Matrix I J ℝ) :
    contraction B (A-C) D = contraction B A D - contraction B C D := by
  simp only [contraction, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem contraction_sub_right (B : Matrix I K ℝ) (A : Matrix K J ℝ) (D C : Matrix I J ℝ) :
    contraction B A (D-C) = contraction B A D - contraction B A C := by
  simp only [contraction, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Four combinations have an odd number of negative components. Their norms control
the negative part of the whole contraction. The row and column types may differ. -/
theorem lower_of_signed_parts (Bp Bn : Matrix I K ℝ) (Ap An : Matrix K J ℝ)
    (Dp Dn : Matrix I J ℝ) (hBp : ∀ i k, 0 ≤ Bp i k) (hBn : ∀ i k, 0 ≤ Bn i k)
    (hAp : ∀ k j, 0 ≤ Ap k j) (hAn : ∀ k j, 0 ≤ An k j)
    (hDp : ∀ i j, 0 ≤ Dp i j) (hDn : ∀ i j, 0 ≤ Dn i j) :
    -(‖Bn‖ * ‖Ap‖ * ‖Dp‖ + ‖Bp‖ * ‖An‖ * ‖Dp‖ + ‖Bp‖ * ‖Ap‖ * ‖Dn‖ +
      ‖Bn‖ * ‖An‖ * ‖Dn‖) ≤ contraction (Bp-Bn) (Ap-An) (Dp-Dn) := by
  rw [contraction_sub_left]
  simp only [contraction_sub_middle, contraction_sub_right]
  linarith only [contraction_nonneg Bp Ap Dp hBp hAp hDp,
    contraction_nonneg Bn An Dp hBn hAn hDp, contraction_nonneg Bn Ap Dn hBn hAp hDn,
    contraction_nonneg Bp An Dn hBp hAn hDn,
    (abs_le.mp (abs_contraction_le Bn Ap Dp)).2, (abs_le.mp (abs_contraction_le Bp An Dp)).2,
    (abs_le.mp (abs_contraction_le Bp Ap Dn)).2, (abs_le.mp (abs_contraction_le Bn An Dn)).2]


noncomputable def entryPositive (X : Matrix I J ℝ) : Matrix I J ℝ := X.map (fun x ↦ max x 0)

noncomputable def entryNegative (X : Matrix I J ℝ) : Matrix I J ℝ := X.map (fun x ↦ max (-x) 0)

theorem signed_decomposition (X : Matrix I J ℝ) : entryPositive X - entryNegative X = X := by
  ext i j
  change max (X i j) 0 - max (-(X i j)) 0 = X i j
  by_cases h : 0 ≤ X i j
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · have h' := le_of_not_ge h
    simp [max_eq_right h', max_eq_left (neg_nonneg.mpr h')]

theorem norm_entryPositive_le (X : Matrix I J ℝ) : ‖entryPositive X‖ ≤ ‖X‖ := by
  rw [norm_eq_sqrt_sum, norm_eq_sqrt_sum]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  change (max (X i j) 0)^2 ≤ (X i j)^2
  by_cases h : 0 ≤ X i j
  · simp [max_eq_left h]
  · simp [max_eq_right (le_of_not_ge h),sq_nonneg]

/-- Only the norms of the negative parts and of the full coefficient matrices
are needed for the level-one estimate. -/
theorem contraction_lower (B : Matrix I K ℝ) (A : Matrix K J ℝ) (D : Matrix I J ℝ) :
    -(‖entryNegative B‖ * ‖A‖ * ‖D‖ + ‖B‖ * ‖entryNegative A‖ * ‖D‖ +
      ‖B‖ * ‖A‖ * ‖entryNegative D‖ + ‖entryNegative B‖ * ‖entryNegative A‖ * ‖entryNegative D‖)
      ≤ contraction B A D := by
  have h := lower_of_signed_parts (entryPositive B) (entryNegative B) (entryPositive A)
    (entryNegative A) (entryPositive D) (entryNegative D) (fun _ _ ↦ le_max_right _ _)
    (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _)
    (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _)
  rw [signed_decomposition, signed_decomposition, signed_decomposition] at h
  apply le_trans _ h
  apply neg_le_neg
  gcongr <;> apply norm_entryPositive_le


end OMA.Green4MatrixTrace
end

section
/- Convert Frobenius norm estimates for degree-one coefficients to the four trace errors. -/

namespace OMA.Green4Fourier

private theorem denominator_cost {m : ℝ} (hm : 2 ≤ m) :
    (Real.sqrt m)^3/(m-1)^2 ≤ 4/Real.sqrt m := by
  have hm₀ : 0 < m := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < m-1)) (Real.sqrt_pos.mpr hm₀)]
  have hsq := Real.sq_sqrt hm₀.le
  calc
    (Real.sqrt m)^3 * Real.sqrt m = ((Real.sqrt m)^2)^2 := by ring
    _ = m^2 := by rw [hsq]
    _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ m-2 by linarith) (show 0 ≤ 3*m-2 by linarith)]

private theorem norm_triple {m u v w A B C : ℝ} (hm : 2 ≤ m)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu' : u ≤ Real.sqrt m * A) (hv' : v ≤ Real.sqrt m * B) (hw' : w ≤ Real.sqrt m * C) :
    u*v*w/(m-1)^2 ≤ 4/Real.sqrt m*(A*B*C) := calc
  _ ≤ (Real.sqrt m*A)*(Real.sqrt m*B)*(Real.sqrt m*C)/(m-1)^2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul hu' hv' hv (by positivity))
      hw' hw (by positivity)) (sq_nonneg _)
  _ = (Real.sqrt m)^3/(m-1)^2*(A*B*C) := by ring
  _ ≤ _ := mul_le_mul_of_nonneg_right (denominator_cost hm) (by positivity)

private theorem norm_one_negative {m L a b c vA uB uC : ℝ} (k : ℕ) (hm : 2 ≤ m)
    (hL : 1 ≤ L) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hc : 0 < c)
    (hvA : 0 ≤ vA) (huB : 0 ≤ uB) (huC : 0 ≤ uC)
    (vbound : vA ≤ Real.sqrt m*a*L*Real.log (1/a)^k)
    (bbound : uB ≤ Real.sqrt (m*b)) (cbound : uC ≤ Real.sqrt (m*c)) :
    vA*uB*uC/(m-1)^2 ≤ a*(4*L^3)*Real.log (1/a)^k*Real.sqrt (b*c/m) := by
  have hm₀ : 0 ≤ m := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have hl := Real.log_nonneg (show 1 ≤ 1/a from (le_div_iff₀ ha).mpr (by simpa using ha'))
  rw [Real.sqrt_mul hm₀] at bbound cbound
  have vbound' : vA ≤ Real.sqrt m*(a*L*Real.log (1/a)^k) := by linarith only [vbound]
  have h := norm_triple hm hvA huB huC (by positivity) (Real.sqrt_nonneg b) (Real.sqrt_nonneg c)
    vbound' bbound cbound
  calc
    _ ≤ _ := h
    _ = a*(4*L)*Real.log (1/a)^k*Real.sqrt (b*c/m) := by
      rw [Real.sqrt_div (mul_nonneg hb.le hc.le),Real.sqrt_mul hb.le]; ring
    _ ≤ _ := by
      have hpow := le_self_pow₀ hL (by decide : 3 ≠ 0)
      have factor : 0 ≤ 4*a*Real.log (1/a)^k*Real.sqrt (b*c/m) := by positivity
      linarith only [mul_le_mul_of_nonneg_right hpow factor]

private theorem log_triple {a b c : ℝ} (k : ℕ) (ha : 0 < a) (ha' : a ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (hc : 0 < c) (hc' : c ≤ 1) :
    Real.log (1/a)^k * Real.log (1/b)^k * Real.log (1/c)^k ≤ Real.log (1/(a*b*c))^(3*k) := by
  have nonneg {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) : 0 ≤ Real.log (1/x) :=
    Real.log_nonneg ((le_div_iff₀ hx).mpr (by simpa using hx'))
  have a₀ := nonneg ha ha'
  have b₀ := nonneg hb hb'
  have c₀ := nonneg hc hc'
  have hadd : Real.log (1/(a*b*c)) = Real.log (1/a) + Real.log (1/b) + Real.log (1/c) := by
    simp only [one_div, Real.log_inv, Real.log_mul (mul_ne_zero ha.ne' hb.ne') hc.ne',
      Real.log_mul ha.ne' hb.ne']; ring
  let logP := Real.log (1/(a*b*c))
  have hp₀ : 0 ≤ logP := by dsimp [logP]; linarith only [hadd,a₀,b₀,c₀]
  have hpow {x : ℝ} (h : 0 ≤ x) (h' : x ≤ logP) : x^k ≤ logP^k := pow_le_pow_left₀ h h' k
  have A := hpow a₀ (by dsimp [logP]; linarith only [hadd,b₀,c₀])
  have B := hpow b₀ (by dsimp [logP]; linarith only [hadd,a₀,c₀])
  have C := hpow c₀ (by dsimp [logP]; linarith only [hadd,a₀,b₀])
  calc
    _ ≤ logP^k * logP^k * logP^k :=
      mul_le_mul (mul_le_mul A B (by positivity) (by positivity)) C (by positivity) (by positivity)
    _ = _ := by change _ = logP^(3*k); rw [show 3*k = k+k+k by omega,pow_add,pow_add]

theorem norm_errors_le_traceErrors {m L a b c uA uB uC vA vB vC : ℝ} (k : ℕ)
    (hm : 2 ≤ m) (hL : 1 ≤ L) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : 0 < c) (hc' : c ≤ 1) (uA₀ : 0 ≤ uA) (uB₀ : 0 ≤ uB) (uC₀ : 0 ≤ uC)
    (vA₀ : 0 ≤ vA) (vB₀ : 0 ≤ vB) (vC₀ : 0 ≤ vC)
    (uAb : uA ≤ Real.sqrt (m*a)) (uBb : uB ≤ Real.sqrt (m*b)) (uCb : uC ≤ Real.sqrt (m*c))
    (vAb : vA ≤ Real.sqrt m*a*L*Real.log (1/a)^k)
    (vBb : vB ≤ Real.sqrt m*b*L*Real.log (1/b)^k)
    (vCb : vC ≤ Real.sqrt m*c*L*Real.log (1/c)^k) :
    (vB*uA*uC + uB*vA*uC + uB*uA*vC + vB*vA*vC)/(m-1)^2 ≤
      traceErrors m (4*L^3) k (3*k) a b c := by
  have sA := norm_one_negative k hm hL ha ha' hb hc vA₀ uB₀ uC₀ vAb uBb uCb
  have sB := norm_one_negative k hm hL hb hb' hc ha vB₀ uC₀ uA₀ vBb uCb uAb
  have sC := norm_one_negative k hm hL hc hc' ha hb vC₀ uA₀ uB₀ vCb uAb uBb
  have hL₀ : 0 ≤ L := by linarith
  have five {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) : 0 ≤ Real.log (1/x) :=
    Real.log_nonneg ((le_div_iff₀ hx).mpr (by simpa using hx'))
  have al₀ := five ha ha'
  have bl₀ := five hb hb'
  have cl₀ := five hc hc'
  have den := norm_triple hm vB₀ vA₀ vC₀
    (by positivity : 0 ≤ b*L*Real.log (1/b)^k)
    (by positivity : 0 ≤ a*L*Real.log (1/a)^k)
    (by positivity : 0 ≤ c*L*Real.log (1/c)^k)
    (by linarith only [vBb]) (by linarith only [vAb]) (by linarith only [vCb])
  have fac : 0 ≤ 4*L^3*(a*b*c)/Real.sqrt m := by positivity
  have logBound := mul_le_mul_of_nonneg_left (log_triple k ha ha' hb hb' hc hc') fac
  have allneg : vB*vA*vC/(m-1)^2 ≤ 4*L^3*(a*b*c)*Real.log (1/(a*b*c))^(3*k)/Real.sqrt m := by
    calc
      _ ≤ _ := den
      _ = (4*L^3*(a*b*c)/Real.sqrt m) *
          (Real.log (1/a)^k * Real.log (1/b)^k * Real.log (1/c)^k) := by ring
      _ ≤ _ := logBound
      _ = _ := by ring
  unfold traceErrors
  simp only [add_div]
  have eA : vA*uB*uC/(m-1)^2 = uB*vA*uC/(m-1)^2 := by ring
  have eB : vB*uC*uA/(m-1)^2 = vB*uA*uC/(m-1)^2 := by ring
  have eC : vC*uA*uB/(m-1)^2 = uB*uA*vC/(m-1)^2 := by ring
  rw [eA] at sA
  rw [eB] at sB
  rw [eC] at sC
  linarith only [sA,sB,sC,allneg]


end OMA.Green4Fourier
end

section
/- Deduce the degree-one hypothesis from the full and negative Frobenius norm bounds. -/

open Filter OMA.Green4Pair OMA.Green4Fourier OMA.Green4MatrixTrace
open scoped Matrix.Norms.Frobenius

namespace OMA.Green4CoefficientBounds

noncomputable def coefficientMatrix {m : ℕ} (A : Set (alternatingGroup (Fin m))) :
    Matrix (Fin m) (Fin m) ℝ := firstCoefficient A

/-- The whole-matrix Parseval estimate, in the weaker form with m instead of m−1. -/
def FullNormBound : Prop := ∀ᶠ m : ℕ in atTop, ∀ A : Set (alternatingGroup (Fin m)),
  ‖coefficientMatrix A‖ ≤ Real.sqrt ((m:ℝ)*paperMass A)

/-- Single-set, negative-level-one norm estimate from KLM Lemma 3.6. -/
def NegativeNormBound : Prop := ∃ L : ℝ, 1 ≤ L ∧ ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
  ∀ A : Set (alternatingGroup (Fin m)), 0 < paperMass A →
    ‖entryNegative (coefficientMatrix A)‖ ≤ Real.sqrt m * paperMass A * L * Real.log (1 / paperMass A) ^ k

theorem normalized_contraction {m : ℕ} (A B D : Set (alternatingGroup (Fin m))) :
    firstTrace A B D =
      contraction (coefficientMatrix B) (coefficientMatrix A) (coefficientMatrix D) / ((m:ℝ)-1)^2 := rfl

theorem trace_of_coefficient_bounds : FullNormBound → NegativeNormBound → FourTermTraceBound := by
  rintro hfull ⟨L,hL,k,hnegative⟩
  refine ⟨4*L^3, by positivity, k, 3*k, ?_⟩
  filter_upwards [hfull,hnegative,eventually_ge_atTop 2] with m hu hv hm
  intro A B D ha hb hd
  let X := coefficientMatrix A
  let Y := coefficientMatrix B
  let Z := coefficientMatrix D
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have scalar := norm_errors_le_traceErrors k hm' hL ha (paperMass_le_one _) hb (paperMass_le_one _)
    hd (paperMass_le_one _) (norm_nonneg X) (norm_nonneg Y) (norm_nonneg Z)
    (norm_nonneg (entryNegative X)) (norm_nonneg (entryNegative Y)) (norm_nonneg (entryNegative Z))
    (hu A) (hu B) (hu D) (hv A ha) (hv B hb) (hv D hd)
  have transfer := div_le_div_of_nonneg_right (contraction_lower Y X Z)
    (sq_nonneg ((m:ℝ)-1))
  rw [neg_div] at transfer
  rw [normalized_contraction]
  exact (neg_le_neg scalar).trans transfer

theorem spectral_trace_of_coefficient_bounds (p : FullNormBound) (n : NegativeNormBound) :
    OMA.Green4MixingSpectral.H2 :=
  trace_hypothesis_of_four_terms (trace_of_coefficient_bounds p n)


end OMA.Green4CoefficientBounds
end

section
/- # The degree-one coefficient bound on permutations

For any `m ≥ 2` and `A ⊆ A_m`, let `μ = |A|/m!` and let `cᵢⱼ` be `(m−1)/m`
times the difference between the density of A on `σ(i)=j` and `μ`, with all densities
computed in the symmetric group. Then `∑ᵢⱼ cᵢⱼ² ≤ (m−1) μ`.

Mathematics: Peter Keevash, Noam Lifshitz and Dor Minzer,
*On the largest product-free subsets of the alternating groups*, §§3.1 and 3.4,
https://arxiv.org/abs/2205.15191. Lean formalization for Left to Solve by jacklarmer.
This finite argument computes the conditional response using one- and two-point
permutation counts and bounds the squared coefficients by summing a nonnegative residual.

Replays with Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. -/

section
/- One- and two-point fibres of a uniform permutation. -/


end

section
/- Finite permutation marginals and double centering. -/


end

section
/- The indicator on the symmetric group, its fibres and the factorial scale in the first projection. -/


end

section
/- A finite Bessel inequality for linear tests on permutation incidences. -/

open Finset

end

section
/- Conditional expectation of a doubly centered sum on a uniform permutation. -/

open Finset

end

section
/- Bessel's inequality for the degree-one projection of an alternating-group set,
with the factorial normalization of Keevash, Lifshitz and Minzer, Lemmas 3.1–3.2. -/


end
end

section
/- The finite Bessel inequality discharges the full Frobenius norm input. -/

open Filter OMA.Green4Pair OMA.Green4MatrixTrace
open scoped Matrix.Norms.Frobenius

namespace OMA.Green4CoefficientBounds

theorem full_norm_bound : FullNormBound := by
  filter_upwards [eventually_ge_atTop 2] with m hm
  intro A
  rw [norm_eq_sqrt_sum]
  apply Real.sqrt_le_sqrt
  have h := OMA.Green4Parseval.coefficient_frobenius_bound hm A
  change (∑ i : Fin m, ∑ j : Fin m, (coefficientMatrix A i j)^2) ≤ ((m:ℝ)-1)*paperMass A at h
  have h0 : 0 ≤ paperMass A := by unfold paperMass; positivity
  linarith

theorem spectral_trace_of_negative_norm (H : NegativeNormBound) :
    OMA.Green4MixingSpectral.H2 :=
  spectral_trace_of_coefficient_bounds full_norm_bound H


end OMA.Green4CoefficientBounds
end

section
/- A permutation coordinate marginal of a uniform measure on a nonempty set. -/

open Filter OMA.Green4Pair OMA.Green4Parseval

namespace OMA.Green4Entropy

noncomputable def marginal {m : ℕ} (A : Set (alternatingGroup (Fin m))) (i j : Fin m) : ℝ :=
  (m:ℝ) * ({g ∈ A | g.val i = j}.ncard : ℝ) / A.ncard

/-- Eberhard Theorem 4.2 specialized to the normalized indicator on A. -/
def IndicatorEntropyBound : Prop := ∀ᶠ m : ℕ in atTop, ∀ A : Set (alternatingGroup (Fin m)),
  0 < paperMass A → ∑ i, ∑ j, marginal A i j * Real.log (marginal A i j) ≤
    2*(m:ℝ)*Real.log (1/paperMass A)

theorem cardinal_pos {m : ℕ} {A : Set (alternatingGroup (Fin m))} (h : 0 < paperMass A) :
    0 < (A.ncard : ℝ) := (div_pos_iff_of_pos_right (by positivity : 0 < (m.factorial:ℝ))).mp h

theorem marginal_nonneg {m : ℕ} (A : Set (alternatingGroup (Fin m))) (i j : Fin m) :
    0 ≤ marginal A i j := by unfold marginal; positivity

theorem marginal_row {m : ℕ} (A : Set (alternatingGroup (Fin m))) (ha : 0 < paperMass A) (i : Fin m) :
    ∑ j, marginal A i j = m := by
  have hs := weightSum_row (indicator A) i
  simp only [weightSum, sum_fibre_indicator, sum_indicator] at hs
  simp only [marginal, ← Finset.sum_div, ← Finset.mul_sum, hs]
  field_simp [(cardinal_pos ha).ne']

theorem coefficient_marginal {m : ℕ} (hm : 2 ≤ m) (A : Set (alternatingGroup (Fin m)))
    (ha : 0 < paperMass A) (i j : Fin m) :
    firstCoefficient A i j = ((m:ℝ)-1)/m * paperMass A * (marginal A i j - 1) := by
  have hcard := cardinal_pos ha
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hfac : (0:ℝ) < (m-1).factorial := by positivity
  have hf : m.factorial = m * (m-1).factorial := by cases m <;> simp_all [Nat.factorial_succ]
  simp only [firstCoefficient, paperMass, marginal, hf, Nat.cast_mul]
  field_simp [hcard.ne',hm0.ne',hfac.ne'] <;> ring

theorem mass_half {m : ℕ} (hm : 2 ≤ m) (A : Set (alternatingGroup (Fin m))) :
    paperMass A ≤ (1:ℝ)/2 := by
  letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have card : 2 * Nat.card (alternatingGroup (Fin m)) = m.factorial := by
    simpa only [Nat.card_perm, Nat.card_fin] using two_mul_nat_card_alternatingGroup (α := Fin m)
  have hc : 2 * A.ncard ≤ m.factorial := by rw [← card]; exact Nat.mul_le_mul_left _ A.ncard_le_card
  have hr : 2 * (A.ncard:ℝ) ≤ m.factorial := by exact_mod_cast hc
  unfold paperMass
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

end OMA.Green4Entropy
end

section
/- The one-sided quadratic deficit controlled by relative entropy. -/

namespace OMA.Green4Entropy

theorem deficit_square_le_entropy {x : ℝ} (hx : 0 ≤ x) :
    max (1-x) 0 ^ 2 ≤ 2 * (x * Real.log x - x + 1) := by
  rcases hx.eq_or_lt with rfl | hx
  · norm_num
  by_cases hsmall : x ≤ 1
  · have b := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr (Real.log_nonpos hx.le hsmall))
    rw [Real.sinh_eq, neg_neg, Real.exp_neg, Real.exp_log hx] at b
    have bound := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp b) hx.le
    rw [mul_sub, mul_inv_cancel₀ hx.ne'] at bound
    rw [max_eq_left (by linarith)]
    nlinarith
  · have bound := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hx.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hx.ne'] at bound
    rw [max_eq_right (by linarith)]
    nlinarith

theorem half_le_log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (x := (2:ℝ)) (by norm_num)
  norm_num at h ⊢
  linarith

theorem sqrt_log_le_twice_log {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) :
    Real.sqrt (Real.log (1/a)) ≤ 2*Real.log (1/a) := by
  have htwo : (2:ℝ) ≤ 1/a := (le_div_iff₀ ha).mpr (by linarith)
  have hlog := half_le_log_two.trans (Real.log_le_log (by norm_num) htwo)
  have h := Real.sq_sqrt (show 0 ≤ Real.log (1/a) by linarith)
  nlinarith [Real.sqrt_nonneg (Real.log (1/a)), sq_nonneg (Real.sqrt (Real.log (1/a)) - 1/2)]


end OMA.Green4Entropy
end

section
/- The entropy deficit bounds the negative part of the first-coefficient matrix. -/

open Filter OMA.Green4Pair OMA.Green4MatrixTrace
open scoped Matrix.Norms.Frobenius

namespace OMA.Green4Entropy

theorem negative_entry_sq {m : ℕ} (hm : 2 ≤ m) (A : Set (alternatingGroup (Fin m)))
    (ha : 0 < paperMass A) (i j : Fin m) :
    (max (-(firstCoefficient A i j)) 0)^2 ≤ ((paperMass A)^2 * 2) *
      (marginal A i j * Real.log (marginal A i j) - marginal A i j + 1) := by
  set x := marginal A i j
  have hx : 0 ≤ x := marginal_nonneg _ _ _
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hscale : 0 ≤ ((m:ℝ)-1)/m := div_nonneg (by linarith) (by linarith)
  have hone : ((m:ℝ)-1)/m ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hsa := mul_le_of_le_one_left ha.le hone
  have hs := mul_nonneg hscale ha.le
  have point : max (-(firstCoefficient A i j)) 0 ≤ paperMass A * max (1-x) 0 := by
    rw [coefficient_marginal hm A ha]
    change max (-(((m:ℝ)-1)/m * paperMass A * (x-1))) 0 ≤ _
    rw [show -(((m:ℝ)-1)/m * paperMass A * (x-1)) = ((m:ℝ)-1)/m * paperMass A * (1-x) by ring]
    by_cases h : 0 ≤ 1-x
    · rw [max_eq_left (mul_nonneg hs h), max_eq_left h]
      exact mul_le_mul_of_nonneg_right hsa h
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs (le_of_not_ge h)),
        max_eq_right (le_of_not_ge h), mul_zero]
  have sqle := pow_le_pow_left₀ (le_max_right _ _) point 2
  rw [mul_pow] at sqle
  refine sqle.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (deficit_square_le_entropy hx) (sq_nonneg _)

theorem neg_energy_from_entropy {m : ℕ} (hm : 2 ≤ m) (A : Set (alternatingGroup (Fin m)))
    (ha : 0 < paperMass A)
    (ent : ∑ i, ∑ j, marginal A i j * Real.log (marginal A i j) ≤ 2*(m:ℝ)*Real.log (1/paperMass A)) :
    ∑ i, ∑ j, (max (-(firstCoefficient A i j)) 0)^2 ≤
      4*(m:ℝ)*(paperMass A)^2*Real.log (1/paperMass A) := by
  have row (i : Fin m) :
      (∑ j, (marginal A i j * Real.log (marginal A i j) - marginal A i j + 1)) =
      ∑ j, marginal A i j * Real.log (marginal A i j) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, marginal_row A ha i]
    simp
  calc
    _ ≤ ∑ i, ∑ j, ((paperMass A)^2 * 2) *
        (marginal A i j * Real.log (marginal A i j) - marginal A i j + 1) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => negative_entry_sq hm A ha i j
    _ = ((paperMass A)^2 * 2) * ∑ i, ∑ j, marginal A i j * Real.log (marginal A i j) := by
      simp_rw [← Finset.mul_sum,row]
    _ ≤ ((paperMass A)^2 * 2) * (2*(m:ℝ)*Real.log (1/paperMass A)) :=
      mul_le_mul_of_nonneg_left ent (by positivity)
    _ = _ := by ring

theorem neg_norm_from_entropy {m : ℕ} (hm : 2 ≤ m) (A : Set (alternatingGroup (Fin m)))
    (ha : 0 < paperMass A)
    (ent : ∑ i, ∑ j, marginal A i j * Real.log (marginal A i j) ≤ 2*(m:ℝ)*Real.log (1/paperMass A)) :
    ‖entryNegative (firstCoefficient A : Matrix (Fin m) (Fin m) ℝ)‖ ≤
      Real.sqrt m * paperMass A * 4 * Real.log (1/paperMass A) := by
  let t := Real.log (1 / paperMass A)
  have half := mass_half hm A
  have htwo : (2:ℝ) ≤ 1 / paperMass A := (le_div_iff₀ ha).mpr (by linarith)
  have ht : (1:ℝ)/2 ≤ t := half_le_log_two.trans (Real.log_le_log (by norm_num) htwo)
  have ht0 : 0 ≤ t := by linarith
  rw [norm_eq_sqrt_sum]
  apply Real.sqrt_le_iff.mpr
  constructor
  · change 0 ≤ Real.sqrt m * paperMass A * 4 * t
    positivity
  · change ∑ i, ∑ j, (max (-(firstCoefficient A i j)) 0)^2 ≤ (Real.sqrt m * paperMass A * 4 * t)^2
    have q : 4*t ≤ (4*t)^2 := by nlinarith [mul_nonneg ht0 (show 0 ≤ 2*t-1 by linarith)]
    calc
      _ ≤ 4*(m:ℝ)*(paperMass A)^2*t := neg_energy_from_entropy hm A ha ent
      _ = ((m:ℝ)*(paperMass A)^2)*(4*t) := by ring
      _ ≤ ((m:ℝ)*(paperMass A)^2)*(4*t)^2 := mul_le_mul_of_nonneg_left q (by positivity)
      _ = _ := by simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring


end OMA.Green4Entropy
end

section
/- Entropy subadditivity supplies the negative-coefficient input with constants 4 and 1. -/

open Filter OMA.Green4Pair OMA.Green4CoefficientBounds

namespace OMA.Green4Entropy

theorem negative_norm_of_entropy : IndicatorEntropyBound → NegativeNormBound := by
  intro h
  refine ⟨4, by norm_num, 1, ?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with m ent hm
  intro A ha
  simpa only [pow_one,coefficientMatrix] using neg_norm_from_entropy hm A ha (ent A ha)


end OMA.Green4Entropy
end

section
/- A row-normalized nonnegative matrix and the two-row root-mean-square operation. -/

namespace OMA.Green4Entropy

noncomputable def permanent {m : ℕ} (f : Fin m → Fin m → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin m), ∏ i, f i (σ i)

noncomputable def energy {m : ℕ} (f : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, (f i j)^4

def Feasible {m : ℕ} (f : Fin m → Fin m → ℝ) : Prop :=
  (∀ i j, 0 ≤ f i j) ∧ ∀ i, ∑ j, (f i j)^2 = m

noncomputable def smooth {m : ℕ} (f : Fin m → Fin m → ℝ) (a b i j : Fin m) : ℝ :=
  if i=a ∨ i=b then Real.sqrt (((f a j)^2 + (f b j)^2) / 2) else f i j

end OMA.Green4Entropy
end

section
/- Compact maximization on the product of nonnegative row spheres. -/

namespace OMA.Green4Entropy

theorem extremizer (m : ℕ) : ∃ f : Fin m → Fin m → ℝ, Feasible f ∧
    (∀ g : Fin m → Fin m → ℝ, Feasible g → permanent g ≤ permanent f) ∧
    (∀ g : Fin m → Fin m → ℝ, Feasible g → permanent g = permanent f → energy f ≤ energy g) := by
  classical
  let S : Set (Fin m → Fin m → ℝ) := {f | Feasible f}
  have closed : IsClosed S := by
    have eq : S = (⋂ i : Fin m, ⋂ j : Fin m, {f : Fin m → Fin m → ℝ | 0 ≤ f i j}) ∩
        ⋂ i : Fin m, {f : Fin m → Fin m → ℝ | ∑ j, (f i j)^2 = m} := by
      ext f; simp [S, Feasible]
    rw [eq]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  have compact : IsCompact S := by
    apply (isCompact_Icc (a := fun (_ _ : Fin m) => (0:ℝ)) (b := fun _ _ => (m:ℝ)+1)).of_isClosed_subset closed
    intro f hf
    refine ⟨hf.1, ?_⟩
    intro i j
    have hs : (f i j)^2 ≤ m := by
      rw [← hf.2 i]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (f i k)) (Finset.mem_univ j)
    nlinarith [sq_nonneg (f i j - (1:ℝ)/2)]
  have nonempty : S.Nonempty := by
    refine ⟨fun _ _ => 1, ?_⟩
    constructor <;> simp
  have hp : Continuous (permanent (m := m)) := by unfold permanent; fun_prop
  have he : Continuous (energy (m := m)) := by unfold energy; fun_prop
  obtain ⟨x,hx,hmax⟩ := compact.exists_isMaxOn nonempty hp.continuousOn
  let T := S ∩ {y | permanent y = permanent x}
  have ct : IsCompact T := compact.inter_right (isClosed_eq hp continuous_const)
  obtain ⟨y,hy,hmin⟩ := ct.exists_isMinOn ⟨x,hx,rfl⟩ he.continuousOn
  refine ⟨y,hy.1,?_,?_⟩
  · intro g hg
    rw [hy.2]
    exact hmax hg
  · intro g hg hgy
    exact hmin ⟨hg,hgy.trans hy.2⟩


end OMA.Green4Entropy
end

section
/- Pairing permutations across a row swap proves monotonicity under root-mean-square smoothing. -/

namespace OMA.Green4Entropy

private theorem pair_cauchy (x y z w : ℝ) :
    x*w + y*z ≤ 2 * Real.sqrt ((x^2+y^2)/2) * Real.sqrt ((z^2+w^2)/2) := by
  have h₁ : 0 ≤ (x^2+y^2)/2 := by positivity
  have h₂ : 0 ≤ (z^2+w^2)/2 := by positivity
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt h₂]
  nlinarith only [sq_nonneg (x*z-y*w)]

private theorem prod_split {m : ℕ} (v : Fin m → ℝ) (a b : Fin m) (hab : a ≠ b) :
    ∏ i, v i = (v a * v b) * ∏ i ∈ (Finset.univ.erase a).erase b, v i := by
  rw [mul_assoc, Finset.mul_prod_erase _ _ (by simp [hab.symm]),
    Finset.mul_prod_erase _ _ (Finset.mem_univ _)]

private theorem paired_mono {m : ℕ} (f : Fin m → Fin m → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    (a b : Fin m) (hab : a ≠ b) (σ : Equiv.Perm (Fin m)) :
    (∏ i, f i (σ i)) + (∏ i, f i (((Equiv.swap a b).trans σ) i)) ≤
      (∏ i, smooth f a b i (σ i)) + (∏ i, smooth f a b i (((Equiv.swap a b).trans σ) i)) := by
  classical
  let S : Finset (Fin m) := (Finset.univ.erase a).erase b
  let R : ℝ := ∏ i ∈ S, f i (σ i)
  have off (i : Fin m) (hi : i ∈ S) : i ≠ a ∧ i ≠ b := by
    simpa [S, and_comm] using hi
  have r₁ : (∏ i ∈ S, f i (((Equiv.swap a b).trans σ) i)) = R := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [Equiv.swap_apply_of_ne_of_ne (off i hi).1 (off i hi).2]
  have r₂ : (∏ i ∈ S, smooth f a b i (σ i)) = R := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [smooth, (off i hi).1, (off i hi).2]
  have r₃ : (∏ i ∈ S, smooth f a b i (((Equiv.swap a b).trans σ) i)) = R := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [smooth, (off i hi).1, (off i hi).2, Equiv.swap_apply_of_ne_of_ne (off i hi).1 (off i hi).2]
  have hR : 0 ≤ R := Finset.prod_nonneg (fun _ _ => hf _ _)
  rw [prod_split (fun i => f i (σ i)) a b hab,
    prod_split (fun i => f i (((Equiv.swap a b).trans σ) i)) a b hab,
    prod_split (fun i => smooth f a b i (σ i)) a b hab,
    prod_split (fun i => smooth f a b i (((Equiv.swap a b).trans σ) i)) a b hab]
  change (_ * R + _ * (∏ i ∈ S, f i (((Equiv.swap a b).trans σ) i))) ≤
    _ * (∏ i ∈ S, smooth f a b i (σ i)) + _ * (∏ i ∈ S, smooth f a b i (((Equiv.swap a b).trans σ) i))
  rw [r₁, r₂, r₃, ← add_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ hR
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, smooth,
    true_or, or_true, if_true]
  linarith only [pair_cauchy (f a (σ a)) (f b (σ a)) (f a (σ b)) (f b (σ b))]

/-- Replacing two distinct nonnegative rows by their component-wise RMS increases the permanent weakly. -/
theorem permanent_le_smooth {m : ℕ} (f : Fin m → Fin m → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    (a b : Fin m) (hab : a ≠ b) : permanent f ≤ permanent (smooth f a b) := by
  classical
  have reindex (g : Fin m → Fin m → ℝ) :
      (∑ σ : Equiv.Perm (Fin m), ∏ i, g i (((Equiv.swap a b).trans σ) i)) = permanent g := by
    exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap a b)) (fun σ : Equiv.Perm (Fin m) => ∏ i, g i (σ i))
  have paired := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => paired_mono f hf a b hab σ)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, reindex, reindex] at paired
  change permanent f + permanent f ≤ permanent (smooth f a b) + permanent (smooth f a b) at paired
  linarith


end OMA.Green4Entropy
end

section
/- Row equalization preserves the row norms and lowers the fourth-moment sum. -/

namespace OMA.Green4Entropy

theorem feasible_smooth {m : ℕ} {f : Fin m → Fin m → ℝ} (hf : Feasible f) (a b : Fin m) :
    Feasible (smooth f a b) := by
  constructor
  · intro i j
    by_cases h : i=a ∨ i=b
    · simp only [smooth,if_pos h]; exact Real.sqrt_nonneg _
    · simpa [smooth,h] using hf.1 i j
  · intro i
    by_cases h : i=a ∨ i=b
    · have hn (j : Fin m) : 0 ≤ ((f a j)^2+(f b j)^2)/2 := by positivity
      simp only [smooth,if_pos h, Real.sq_sqrt (hn _), ← Finset.sum_div, Finset.sum_add_distrib,
        hf.2 a,hf.2 b]
      ring
    · simpa [smooth,h] using hf.2 i

private theorem sum_two {m : ℕ} (u : Fin m → ℝ) {a b : Fin m} (hab : a ≠ b) :
    (∑ i, u i) = u a + u b + ∑ i ∈ (Finset.univ.erase a).erase b, u i := by
  have h₁ := Finset.add_sum_erase Finset.univ u (Finset.mem_univ a)
  have h₂ := Finset.add_sum_erase (Finset.univ.erase a) u (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩)
  linarith

theorem energy_smooth_lt {m : ℕ} {f : Fin m → Fin m → ℝ} (hf : Feasible f) {a b j₀ : Fin m}
    (hab : a ≠ b) (hdiff : f a j₀ ≠ f b j₀) : energy (smooth f a b) < energy f := by
  let g := smooth f a b
  have hfour (i j : Fin m) (hi : i=a ∨ i=b) : (g i j)^4 = (((f a j)^2+(f b j)^2)/2)^2 := by
    have hn : 0 ≤ ((f a j)^2+(f b j)^2)/2 := by positivity
    simp only [g,smooth,if_pos hi,show 4=2*2 by decide,pow_mul,Real.sq_sqrt hn]
  have rowdrop : (∑ j, ((g a j)^4 + (g b j)^4)) < ∑ j, ((f a j)^4 + (f b j)^4) := by
    apply Finset.sum_lt_sum
    · intro j _
      rw [hfour a j (Or.inl rfl), hfour b j (Or.inr rfl)]
      nlinarith only [sq_nonneg ((f a j)^2-(f b j)^2)]
    · refine ⟨j₀,Finset.mem_univ _,?_⟩
      have hs : (f a j₀)^2 ≠ (f b j₀)^2 := ((pow_left_inj₀ (hf.1 a _) (hf.1 b _) two_ne_zero)).not.mpr hdiff
      have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hs)
      rw [hfour a j₀ (Or.inl rfl),hfour b j₀ (Or.inr rfl)]
      nlinarith only [hp]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at rowdrop
  change (∑ i, ∑ j, (g i j)^4) < ∑ i, ∑ j, (f i j)^4
  rw [sum_two (fun i => ∑ j, (g i j)^4) hab,sum_two (fun i => ∑ j, (f i j)^4) hab]
  have hrest : (∑ i ∈ (Finset.univ.erase a).erase b, ∑ j, (g i j)^4) =
      ∑ i ∈ (Finset.univ.erase a).erase b, ∑ j, (f i j)^4 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hn : ¬ (i=a ∨ i=b) := not_or.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
      (Finset.mem_erase.mp hi).1⟩
    simp only [g,smooth,if_neg hn]
  linarith only [rowdrop,hrest]


end OMA.Green4Entropy
end

section
/- At a matrix with identical rows, the permanent bound is the usual arithmetic–geometric mean inequality. -/

namespace OMA.Green4Entropy

theorem prod_le_one_of_sum_sq {m : ℕ} (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, (w j)^2 = m) : ∏ j, w j ≤ 1 := by
  classical
  by_cases hz : ∃ j, w j = 0
  · obtain ⟨j,hj⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]
    norm_num
  have hpos (j : Fin m) : 0 < w j := (hw j).lt_of_ne (fun h => hz ⟨j,h.symm⟩)
  have hlog (j : Fin m) : 2*Real.log (w j) ≤ (w j)^2 - 1 := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_sub_one_of_pos (sq_pos_of_pos (hpos j))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hlog j)
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,hs,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_self] at hsum
  apply (Real.log_nonpos_iff (Finset.prod_nonneg fun j _ => hw j)).mp
  rw [Real.log_prod (fun j _ => (hpos j).ne')]
  linarith

theorem permanent_constant_rows_le {m : ℕ} {f : Fin m → Fin m → ℝ} (hf : Feasible f)
    (a : Fin m) (heq : ∀ i j, f i j = f a j) : permanent f ≤ m.factorial := by
  have row := prod_le_one_of_sum_sq (f a) (hf.1 a) (hf.2 a)
  have uniform (σ : Equiv.Perm (Fin m)) : (∏ i, f i (σ i)) = ∏ j, f a j := by
    calc
      _ = ∏ i, f a (σ i) := Finset.prod_congr rfl fun i _ => heq i _
      _ = _ := Equiv.prod_comp σ (f a)
  unfold permanent
  simp only [uniform,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left row (show 0 ≤ (m.factorial:ℝ) by positivity)


end OMA.Green4Entropy
end

section
/- Finite Jensen inequality for the product test in entropy subadditivity. -/

namespace OMA.Green4Entropy

theorem logarithm_product_test {G I : Type*} [Fintype I] (S : Finset G)
    (x : G → I → ℝ) (a F : ℝ) (ha : 0 < a) (hx : ∀ g ∈ S, ∀ i, 0 < x g i)
    (hcard : (S.card : ℝ) = a * F)
    (hper : ∑ g ∈ S, (∏ i, Real.sqrt (x g i)) ≤ F) :
    (∑ g ∈ S, ∑ i, Real.log (x g i)) ≤
      2 * S.card * Real.log (1/a) := by
  have hpoint (g : G) (hg : g ∈ S) :
      (∑ i, Real.log (x g i)) / 2 + Real.log a ≤ a * (∏ i, Real.sqrt (x g i)) - 1 := by
    have pos : ∀ i : I, 0 < Real.sqrt (x g i) := fun i => Real.sqrt_pos.2 (hx g hg i)
    have prodpos : 0 < ∏ i, Real.sqrt (x g i) := Finset.prod_pos fun i _ => pos i
    have h := Real.log_le_sub_one_of_pos (mul_pos ha prodpos)
    rw [Real.log_mul ha.ne' prodpos.ne', Real.log_prod (fun i _ => (pos i).ne')] at h
    simp_rw [Real.log_sqrt (hx g hg _).le] at h
    rw [← Finset.sum_div] at h
    linarith only [h]
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hbound := mul_le_mul_of_nonneg_left hper ha.le
  rw [one_div, Real.log_inv]
  linarith only [hsum,hbound,hcard]


end OMA.Green4Entropy
end

section
/- Group finite sums by a coordinate fibre and extend nonnegative sums to all permutations. -/

namespace OMA.Green4Entropy

open scoped Classical

theorem sum_by_fiber {G J : Type*} [Fintype G] [Fintype J] (A : Set G) (b : G → J)
    (f : J → ℝ) : (∑ g ∈ A.toFinset, f (b g)) =
    ∑ j, (({g ∈ A | b g = j}.ncard : ℕ) : ℝ) * f j := by
  rw [← Finset.sum_fiberwise' A.toFinset b f]
  apply Finset.sum_congr rfl
  intro j _
  have sets : A.toFinset.filter (fun g => b g = j) = {g ∈ A | b g = j}.toFinset := by
    ext g
    simp
  rw [sets, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card']

theorem sum_alternating_le_permutations {m : ℕ} (A : Set (alternatingGroup (Fin m)))
    (f : Equiv.Perm (Fin m) → ℝ) (hf : ∀ σ, 0 ≤ f σ) :
    (∑ g ∈ A.toFinset, f g.val) ≤ ∑ σ, f σ := by
  let e : alternatingGroup (Fin m) ↪ Equiv.Perm (Fin m) := ⟨Subtype.val, Subtype.val_injective⟩
  have transfer : (∑ g ∈ A.toFinset, f g.val) = ∑ σ ∈ A.toFinset.map e, f σ := by
    rw [Finset.sum_map]
    rfl
  rw [transfer]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun σ _ _ => hf σ)


end OMA.Green4Entropy
end

section
/- The finite permanent inequality of Carlen, Lieb and Loss gives Eberhard's
entropy-subadditivity bound for indicators, with factorial normalization. -/

open Filter OMA.Green4Pair

namespace OMA.Green4Entropy

/-- The nonnegative row-normalized form of the Carlen–Lieb–Loss permanent bound.
Each row has mean square one, so the permanent is at most m!. -/
def NormalizedPermanentBound : Prop := ∀ᶠ m : ℕ in atTop,
  ∀ f : Fin m → Fin m → ℝ, (∀ i j, 0 ≤ f i j) → (∀ i, ∑ j, (f i j)^2 = m) →
    ∑ σ : Equiv.Perm (Fin m), (∏ i, f i (σ i)) ≤ m.factorial

theorem marginal_at_member_pos {m : ℕ} (hm : 0 < m) (A : Set (alternatingGroup (Fin m)))
    (ha : 0 < paperMass A) {g : alternatingGroup (Fin m)} (hg : g ∈ A) (i : Fin m) :
    0 < marginal A i (g.val i) := by
  have hmem : ({g' ∈ A | g'.val i = g.val i} : Set _).Nonempty := ⟨g,hg,rfl⟩
  have hnat := (Set.ncard_pos (Set.toFinite _)).mpr hmem
  have hpos : (0:ℝ) < ({g' ∈ A | g'.val i = g.val i}.ncard : ℕ) := by exact_mod_cast hnat
  exact div_pos (mul_pos (by exact_mod_cast hm) hpos) (cardinal_pos ha)

theorem indicator_entropy_of_permanent : NormalizedPermanentBound → IndicatorEntropyBound := by
  intro hcll
  filter_upwards [hcll,eventually_ge_atTop 1] with m hper hm
  intro A ha
  classical
  let f (i j : Fin m) := Real.sqrt (marginal A i j)
  have hrow (i : Fin m) : ∑ j, (f i j)^2 = m := by
    simpa only [f, Real.sq_sqrt (marginal_nonneg A _ _)] using marginal_row A ha i
  have hsub := sum_alternating_le_permutations A (fun σ => ∏ i, f i (σ i))
    (fun _ => Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))
  have hh := hsub.trans (hper f (fun _ _ => Real.sqrt_nonneg _) hrow)
  have hsize : (A.toFinset.card : ℝ) = paperMass A * m.factorial := by
    rw [← Set.ncard_eq_toFinset_card',paperMass,div_mul_cancel₀ _ (by positivity : (m.factorial:ℝ) ≠ 0)]
  have hj := logarithm_product_test A.toFinset (fun g i => marginal A i (g.val i)) (paperMass A)
    (m.factorial : ℝ) ha (fun g hg i => marginal_at_member_pos (by omega) A ha (Set.mem_toFinset.mp hg) i) hsize hh
  rw [← Set.ncard_eq_toFinset_card'] at hj
  have distribute : (∑ i, ∑ j, marginal A i j * Real.log (marginal A i j)) =
      ((m:ℝ)/A.ncard) * (∑ g ∈ A.toFinset, ∑ i, Real.log (marginal A i (g.val i))) := by
    rw [Finset.sum_comm (s := A.toFinset),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_by_fiber A (fun g => g.val i) (fun j => Real.log (marginal A i j)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ((m:ℝ)* _ / A.ncard) * _ = (m/A.ncard)*(_*_)
    ring
  rw [distribute]
  calc
    _ ≤ ((m:ℝ)/A.ncard) * (2 * A.ncard * Real.log (1/paperMass A)) :=
      mul_le_mul_of_nonneg_left hj (by positivity)
    _ = _ := by field_simp [(cardinal_pos ha).ne']


end OMA.Green4Entropy
end

section
/- The permanent bound follows by equalizing two rows at an extremizer of least fourth moment. -/

open Filter

namespace OMA.Green4Entropy

/-- Row-normalized Carlen–Lieb–Loss permanent inequality in positive dimension. -/
theorem normalized_permanent_for_rank {m : ℕ} (hm : 0 < m) {f : Fin m → Fin m → ℝ}
    (hf : Feasible f) : permanent f ≤ m.factorial := by
  obtain ⟨g,hg,hmax,hmin⟩ := extremizer m
  let a : Fin m := ⟨0,hm⟩
  have rows (i j : Fin m) : g i j = g a j := by
    by_contra hd
    have hia : i ≠ a := by rintro rfl; exact hd rfl
    have hfeas := feasible_smooth hg i a
    have hp := le_antisymm (hmax _ hfeas) (permanent_le_smooth g hg.1 i a hia)
    exact (not_lt_of_ge (hmin _ hfeas hp)) (energy_smooth_lt hg hia hd)
  exact (hmax f hf).trans (permanent_constant_rows_le hg a rows)

theorem normalized_permanent_bound : NormalizedPermanentBound := by
  filter_upwards [eventually_ge_atTop 1] with m hm
  intro f hpos hrow
  exact normalized_permanent_for_rank (by omega : 0 < m) ⟨hpos,hrow⟩

theorem indicator_entropy : IndicatorEntropyBound :=
  indicator_entropy_of_permanent normalized_permanent_bound


end OMA.Green4Entropy
end

theorem OMA.Green4Mixing.degree_one : OMA.Green4MixingSpectral.H2 :=
  OMA.Green4CoefficientBounds.spectral_trace_of_negative_norm
    (OMA.Green4Entropy.negative_norm_of_entropy OMA.Green4Entropy.indicator_entropy)
end

theorem OMA.Green4Heavy.certified_mixing : OMA.R_Green4_large_green_4_R1_H2_R1.H2 :=
  OMA.Green4MixingSpectral.main OMA.Green4Mixing.higher_degree OMA.Green4Mixing.degree_one
end

section
/- Explicit cutoff and constant for the alternating-group higher-degree error in
symmetric-group density normalization. -/

open Finset OMA.Green4HighDegree OMA.Green4Pair OMA.Green4Alt
open scoped Classical

namespace OMA.Green4Triple

/-- A pointwise error bound, using the alternating group order in the trace estimate. -/
theorem explicit_high_error {m : ℕ} (hm : 10 ≤ m) (A B D : Set (alternatingGroup (Fin m))) :
    |productProbability A B D - 2*(paperMass A * paperMass B * paperMass D) - 2*firstTrace A B D| ≤
      4 / m * Real.sqrt (paperMass A * paperMass B * paperMass D) := by
  let d := (m^2+31)/32
  have scale : (m:ℝ)^2 ≤ 32*(d:ℝ) := by
    exact_mod_cast (show m^2 ≤ 32*d by dsimp [d]; omega)
  have gap : GroupDimensionGap (alternatingGroup (Fin m)) (Fin m) d := by
    intro W hW inside stable
    have floor := alternating_regular_high_gap hm W hW stable
      (fun f hf => (mem_zeroSpace f).mp (inside hf))
    dsimp [d]
    omega
  let f (g : alternatingGroup (Fin m)) := altResidual D g.val
  let S := ∑ a ∈ A.toFinset, ∑ b ∈ B.toFinset, f (a*b)
  have null : NullMarginals f := by
    intro i j
    simpa only [f,OMA.Green4Alt.cell,← residual_even] using
      residual_cell_zero (by omega) D i j
  have hf : f ∈ zeroSpace (alternatingGroup (Fin m)) (Fin m) := (mem_zeroSpace f).mpr null
  have ebound : energy f ≤ D.ncard := by
    simpa only [f,energy,← residual_even] using residual_energy (by omega) D
  have cut := finite_cut_of_dimension_gap gap f hf (fun a => if a∈A then 1 else 0)
    (fun b => if b∈B then 1 else 0)
  rw [indicator_energy A,indicator_energy B,output_as_kernel,← cut_as_kernel A B f] at cut
  change S^2 * d ≤ _ at cut
  have card : 2*(Fintype.card (alternatingGroup (Fin m)):ℝ) = m.factorial := by
    exact_mod_cast alt_card (show 2 ≤ m by omega)
  have comparison : S^2*(m:ℝ)^2 ≤ 4^2*(m.factorial:ℝ)*A.ncard*B.ncard*D.ncard := calc
    _ ≤ S^2*(32*(d:ℝ)) := mul_le_mul_of_nonneg_left scale (sq_nonneg _)
    _ = 32*(S^2*d) := by ring
    _ ≤ 32*((Fintype.card (alternatingGroup (Fin m)):ℝ)*energy f*A.ncard*B.ncard) :=
      mul_le_mul_of_nonneg_left cut (by norm_num)
    _ ≤ 32*((Fintype.card (alternatingGroup (Fin m)):ℝ)*D.ncard*A.ncard*B.ncard) := by gcongr
    _ = _ := by rw [← card]; ring
  rw [← residual_identity (by omega) A B D]
  change |S/(m.factorial:ℝ)^2| ≤ _
  exact normalize_cut (by positivity) (by exact_mod_cast (show 0 < m by omega)) (by norm_num)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) comparison


theorem registered_from_explicit : OMA.Green4MixingSpectral.H1 := by
  refine ⟨4, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 10] with m hm
  exact explicit_high_error hm


end OMA.Green4Triple
end

section
/- Reduce heavy-star concentration to two weaker statements: a fixed fraction of
one product-free set belongs to a star, and two of (A,A,C) share a substantial star.
The density normalization in both hypotheses is relative to the alternating group.
The argument formalizes Keevash, Lifshitz and Minzer, Lemma 5.12 and Proposition 5.2
imply Proposition 5.1, using their section 5.10 (arXiv:2205.15191).
Lean formalization for Left to Solve by jacklarmer. -/

open Filter Finset Green4 OMA.Green4Stability
open scoped Classical

namespace OMA.Green4HeavyBootstrap

def H1 : Prop := ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
  let δ : ℝ := 1/(100*Real.log n^k)
  let mass (A : Set (alternatingGroup (Fin n))) : ℝ :=
    (A.ncard : ℝ) / Fintype.card (alternatingGroup (Fin n))
  let position (d : Bool) (g : alternatingGroup (Fin n)) (x : Fin n) : Fin n :=
    if d then (g⁻¹).val x else g.val x
  let star (d : Bool) (x : Fin n) (I : Set (Fin n)) : Set (alternatingGroup (Fin n)) :=
    {g | position d g x ∈ I}
  let sectionMass (A : Set (alternatingGroup (Fin n))) (d : Bool) (x j : Fin n) : ℝ :=
    n * mass (A ∩ star d x {j})
  ∀ S : Set (alternatingGroup (Fin n)), ProdFree S →
      (n:ℝ)^(-(2:ℝ)/3)/δ^2 ≤ mass S →
        ∃ (A : Set (alternatingGroup (Fin n))) (x : Fin n) (I₀ : Set (Fin n)),
          (A = S ∨ A = S.image (·⁻¹)) ∧ mass (A \ star false x I₀) ≤ mass A/200 ∧
          ∀ j ∈ I₀, (n:ℝ)*δ*mass A*mass A ≤ sectionMass A false x j

def H2 : Prop := ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
  let δ : ℝ := 1/(100*Real.log n^k)
  let mass (A : Set (alternatingGroup (Fin n))) : ℝ :=
    (A.ncard : ℝ) / Fintype.card (alternatingGroup (Fin n))
  let position (d : Bool) (g : alternatingGroup (Fin n)) (x : Fin n) : Fin n :=
    if d then (g⁻¹).val x else g.val x
  let star (d : Bool) (x : Fin n) (I : Set (Fin n)) : Set (alternatingGroup (Fin n)) :=
    {g | position d g x ∈ I}
  let sectionMass (A : Set (alternatingGroup (Fin n))) (d : Bool) (x j : Fin n) : ℝ :=
    n * mass (A ∩ star d x {j})
  ∀ A : Set (alternatingGroup (Fin n)), ProdFree A →
      (n:ℝ)^(-(2:ℝ)/3)/δ^2 ≤ mass A →
      ∀ C ⊆ A, (n:ℝ)^(-(2:ℝ)/3)/δ^2 < mass C →
        (∃ y J, (∀ j ∈ J, (n:ℝ)*δ*mass A*mass C ≤ sectionMass A true y j) ∧
          mass A/100 ≤ mass (A ∩ star true y J)) ∨
        (∃ y J, (∀ j ∈ J, (n:ℝ)*δ*mass A*mass C ≤ sectionMass A false y j) ∧
          mass A/100 ≤ mass (A ∩ star false y J) ∧
          ∃ j, (n:ℝ)*δ*mass C*mass A ≤ sectionMass C false y j)

end OMA.Green4HeavyBootstrap

namespace OMA.Green4StarGeometry

private theorem uniform_fibre_card {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (x y : X) :
    Fintype.card X * {g : G | g • x = y}.ncard = Fintype.card G := by
  classical
  let F (v : X) := {g : G // g • x = v}
  have eq (v : X) : Fintype.card (F v) = Fintype.card (F y) := by
    obtain ⟨b,hb⟩ := MulAction.exists_smul_eq G v y
    exact Fintype.card_congr {
      toFun := fun g => ⟨b*g.1, by rw [mul_smul, g.2, hb]⟩
      invFun := fun g => ⟨b⁻¹*g.1, by rw [mul_smul, g.2, ← hb, inv_smul_smul]⟩
      left_inv := fun g => Subtype.ext (inv_mul_cancel_left b g.1)
      right_inv := fun g => Subtype.ext (mul_inv_cancel_left b g.1) }
  have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun g : G => g • x))
  rw [Fintype.card_sigma] at hsum
  change (∑ v : X, Fintype.card (F v)) = _ at hsum
  have ey : Fintype.card (F y) = {g : G | g • x = y}.ncard := Set.fintypeCard_eq_ncard _
  simpa only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ey] using hsum

private theorem alt_pair_fibre {n : ℕ} (hn : 4 ≤ n) (x y i j : Fin n) (hxy : x ≠ y) :
    ({g : alternatingGroup (Fin n) | g.val x = i ∧ g.val y = j}.ncard:ℝ) ≤
      Fintype.card (alternatingGroup (Fin n))/((n:ℝ)*(n-1)) := by
  classical
  let orderedPair {X : Type} (x y : X) (h : x ≠ y) : Fin 2 ↪ X :=
    { toFun := ![x,y]
      inj' := by intro a b eq; fin_cases a <;> fin_cases b <;> simp_all }
  let G := alternatingGroup (Fin n)
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have denom : (0:ℝ) < (n:ℝ)*(n-1) := mul_pos (by linarith) (by linarith)
  by_cases hij : i=j
  · subst j
    have emp : {g : G | g.val x = i ∧ g.val y = i} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun g hg => hxy (g.val.injective (hg.1.trans hg.2.symm))
    change (({g : G | g.val x = i ∧ g.val y = i}).ncard:ℝ) ≤ _
    rw [emp, Set.ncard_empty, Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg _) denom.le
  have nc : Nat.card (Fin n) = n := by simp
  let : MulAction.IsMultiplyPretransitive G (Fin n) (Nat.card (Fin n)-2) :=
    alternatingGroup.isMultiplyPretransitive (Fin n)
  let : MulAction.IsMultiplyPretransitive G (Fin n) 2 :=
    MulAction.isMultiplyPretransitive_of_le (n:=Nat.card (Fin n)-2) (by rw [nc]; omega) (Nat.sub_le _ _)
  letI pairTrans : MulAction.IsPretransitive G (Fin 2 ↪ Fin n) := by
    constructor
    intro x y
    obtain ⟨g,hx,hy⟩ := (MulAction.is_two_pretransitive_iff (G:=G) (α:=Fin n)).mp
      (inferInstance : MulAction.IsMultiplyPretransitive G (Fin n) 2)
      (x.injective.ne (by decide : (0:Fin 2) ≠ 1))
      (y.injective.ne (by decide : (0:Fin 2) ≠ 1))
    refine ⟨g, Function.Embedding.ext (fun v => ?_)⟩
    fin_cases v
    · exact hx
    · exact hy
  let u := orderedPair x y hxy
  let v := orderedPair i j hij
  have inc : {g : G | g.val x=i ∧ g.val y=j} ⊆ {g : G | g • u = v} := by
    intro g hg
    apply Function.Embedding.ext
    intro a
    fin_cases a
    · exact hg.1
    · exact hg.2
  have c := @uniform_fibre_card G (Fin 2 ↪ Fin n) _ _ _ _ pairTrans u v
  have c' : (Fintype.card (Fin 2 ↪ Fin n):ℝ)*({g : G | g • u = v}.ncard:ℝ)=Fintype.card G := by
    exact_mod_cast c
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,Nat.cast_descFactorial_two] at c'
  apply (le_div_iff₀ denom).mpr
  rw [← c',mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Set.ncard_le_ncard inc) denom.le

theorem alt_single_fibre {n : ℕ} (hn : 4 ≤ n) (x y : Fin n) :
    ({g : alternatingGroup (Fin n) | g.val x = y}.ncard:ℝ) =
      Fintype.card (alternatingGroup (Fin n))/(n:ℝ) := by
  let := alternatingGroup.isPretransitive_of_three_le_card (Fin n) (by simpa using (show 3≤n by omega))
  have c := uniform_fibre_card (G:=alternatingGroup (Fin n)) x y
  rw [Fintype.card_fin] at c
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  apply (eq_div_iff hn'.ne').mpr
  rw [mul_comm]
  exact_mod_cast c

private theorem rectangle_bound {G X : Type*} [Finite G] [Fintype X] (I J : Set X)
    (F : X → X → Set G) (B : ℝ)
    (bound : ∀ i ∈ I, ∀ j ∈ J, ((F i j).ncard:ℝ) ≤ B) :
    ((⋃ i ∈ I.toFinset, ⋃ j ∈ J.toFinset, F i j).ncard:ℝ) ≤
      (I.ncard:ℝ)*(J.ncard:ℝ)*B := by
  have h := I.toFinset.set_ncard_biUnion_le (fun i => ⋃ j ∈ J.toFinset, F i j)
  have natbound := h.trans (sum_le_sum (fun i _ => J.toFinset.set_ncard_biUnion_le (F i)))
  calc
    _ ≤ ((∑ i ∈ I.toFinset, ∑ j ∈ J.toFinset, (F i j).ncard : ℕ):ℝ) := by exact_mod_cast natbound
    _ = ∑ i ∈ I.toFinset, ∑ j ∈ J.toFinset, ((F i j).ncard:ℝ) := by simp
    _ ≤ ∑ i ∈ I.toFinset, ∑ _j ∈ J.toFinset, B := sum_le_sum fun i hi =>
      sum_le_sum fun j hj => bound i (by simpa using hi) j (by simpa using hj)
    _ = _ := by simp [Set.ncard_eq_toFinset_card',mul_assoc]

private theorem ncard_real_cover {G : Type*} [Finite G] (A B C : Set G) (h : A ⊆ B ∪ C) :
    (A.ncard:ℝ) ≤ (B.ncard:ℝ)+(C.ncard:ℝ) := by
  exact_mod_cast (Set.ncard_le_ncard h).trans (Set.ncard_union_le B C)

theorem forward_star_le_outside_add {n : ℕ} (hn : 4 ≤ n)
    (A : Set (alternatingGroup (Fin n))) (x y : Fin n) (hxy : x ≠ y) (I J : Set (Fin n)) :
    ({g ∈ A | g.val y ∈ J}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n)) ≤
      ({g ∈ A | g.val x ∉ I}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n)) +
      (I.ncard:ℝ)*(J.ncard:ℝ)/((n:ℝ)*(n-1)) := by
  let G := alternatingGroup (Fin n)
  let D : ℝ := Fintype.card G
  let O : Set G := {g ∈ A | g.val x ∉ I}
  let M : Set G := {g ∈ A | g.val y ∈ J}
  let F (i j : Fin n) : Set G := {g | g.val x=i ∧ g.val y=j}
  let U := ⋃ i ∈ I.toFinset, ⋃ j ∈ J.toFinset, F i j
  have inc : M ⊆ O ∪ U := by
    intro g hg
    by_cases h : g.val x ∈ I
    · right
      exact Set.mem_iUnion.mpr ⟨g.val x, Set.mem_iUnion.mpr ⟨by simpa using h,
        Set.mem_iUnion.mpr ⟨g.val y, Set.mem_iUnion.mpr ⟨by simpa using hg.2, rfl, rfl⟩⟩⟩⟩
    · exact Or.inl ⟨hg.1,h⟩
  have cover := ncard_real_cover M O U inc
  have rect := rectangle_bound I J F (D/((n:ℝ)*(n-1))) (fun i _ j _ => alt_pair_fibre hn x y i j hxy)
  have hD : 0<D := by dsimp [D]; exact_mod_cast Fintype.card_pos (α:=G)
  change (M.ncard:ℝ)/D ≤ (O.ncard:ℝ)/D+_
  calc
    _ ≤ ((O.ncard:ℝ) + (I.ncard:ℝ)*(J.ncard:ℝ)*(D/((n:ℝ)*(n-1))))/D := by
      apply div_le_div_of_nonneg_right _ hD.le
      exact cover.trans (add_le_add le_rfl rect)
    _ = _ := by rw [add_div]; congr 1; field_simp

theorem inverse_star_le_outside_add {n : ℕ} (hn : 4 ≤ n)
    (A : Set (alternatingGroup (Fin n))) (x y : Fin n) (I J : Set (Fin n)) :
    ({g ∈ A | g.val.symm y ∈ J}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n)) ≤
      ({g ∈ A | g.val x ∉ I}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n)) +
      (I.ncard:ℝ)*(J.ncard:ℝ)/((n:ℝ)*(n-1)) + 1/(n:ℝ) := by
  let G := alternatingGroup (Fin n)
  let D : ℝ := Fintype.card G
  let O : Set G := {g ∈ A | g.val x ∉ I}
  let M : Set G := {g ∈ A | g.val.symm y ∈ J}
  let V : Set G := {g | g.val x=y}
  let F (i j : Fin n) : Set G := {g | x≠j ∧ g.val x=i ∧ g.val j=y}
  let U := ⋃ i ∈ I.toFinset, ⋃ j ∈ J.toFinset, F i j
  have inc : M ⊆ (O ∪ U) ∪ V := by
    intro g hg
    by_cases h : g.val x ∈ I
    · by_cases hit : x=g.val.symm y
      · exact Or.inr ((congrArg g.val hit).trans (g.val.apply_symm_apply y))
      · left; right
        exact Set.mem_iUnion.mpr ⟨g.val x, Set.mem_iUnion.mpr ⟨by simpa using h,
          Set.mem_iUnion.mpr ⟨g.val.symm y, Set.mem_iUnion.mpr ⟨by simpa using hg.2,
            hit,rfl,g.val.apply_symm_apply y⟩⟩⟩⟩
    · exact Or.inl (Or.inl ⟨hg.1,h⟩)
  have hD : 0<D := by dsimp [D]; exact_mod_cast Fintype.card_pos (α:=G)
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have rect := rectangle_bound I J F (D/((n:ℝ)*(n-1))) (by
    intro i _ j _
    by_cases hj : x=j
    · have emp : F i j = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun g hg => hg.1 hj
      rw [emp,Set.ncard_empty,Nat.cast_zero]
      exact div_nonneg hD.le (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    · have incl : F i j ⊆ {g : G | g.val x=i ∧ g.val j=y} := fun _ hg => hg.2
      exact (show ((F i j).ncard:ℝ) ≤ _ by exact_mod_cast Set.ncard_le_ncard incl).trans
        (alt_pair_fibre hn x j i y hj))
  have cover := ncard_real_cover M (O ∪ U) V inc
  have coverOU := ncard_real_cover (O ∪ U) O U (fun _ hg => hg)
  have single : (V.ncard:ℝ)=D/n := alt_single_fibre hn x y
  change (M.ncard:ℝ)/D ≤ (O.ncard:ℝ)/D+_+_
  calc
    _ ≤ (((O.ncard:ℝ) + (I.ncard:ℝ)*(J.ncard:ℝ)*(D/((n:ℝ)*(n-1))))+D/n)/D := by
      apply div_le_div_of_nonneg_right _ hD.le
      exact cover.trans (add_le_add (coverOU.trans (add_le_add le_rfl rect)) single.le)
    _ = _ := by rw [add_div,add_div]; congr 1 <;> field_simp

end OMA.Green4StarGeometry

open OMA.Green4StarGeometry
namespace OMA.Green4HeavyBootstrap

theorem main : H1 → H2 → OMA.R_Green4_large_green_4_R1_H2_R1.H1 := by
  classical
  let mass {n : ℕ} (A : Set (alternatingGroup (Fin n))) : ℝ :=
    (A.ncard : ℝ) / Fintype.card (alternatingGroup (Fin n))
  let position {n : ℕ} (d : Bool) (g : alternatingGroup (Fin n)) (x : Fin n) : Fin n :=
    if d then (g⁻¹).val x else g.val x
  let star {n : ℕ} (d : Bool) (x : Fin n) (I : Set (Fin n)) : Set (alternatingGroup (Fin n)) :=
    {g | position d g x ∈ I}
  let sectionMass {n : ℕ} (A : Set (alternatingGroup (Fin n))) (d : Bool) (x j : Fin n) : ℝ :=
    n * mass (A ∩ star d x {j})
  let heavy {n : ℕ} (A : Set (alternatingGroup (Fin n))) (d : Bool) (x : Fin n) (t : ℝ) : Set (Fin n) :=
    {j | t ≤ sectionMass A d x j}
  have residual_section_lt {n : ℕ} (A : Set (alternatingGroup (Fin n))) (d : Bool) (x j : Fin n)
      {t : ℝ} (ht : 0 < t) : sectionMass (A \ star d x (heavy A d x t)) d x j < t := by
    by_cases hj : j ∈ heavy A d x t
    · have hempty : (A \ star d x (heavy A d x t)) ∩ star d x {j} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro g ⟨⟨_, hg⟩, hgj⟩
        change position d g x = j at hgj
        apply hg
        change position d g x ∈ heavy A d x t
        rwa [hgj]
      simpa [sectionMass, hempty, mass] using ht
    · have heq : (A \ star d x (heavy A d x t)) ∩ star d x {j} = A ∩ star d x {j} := by
        ext g
        constructor
        · exact fun h => ⟨h.1.1,h.2⟩
        · rintro ⟨hA,hgj⟩
          change position d g x = j at hgj
          exact ⟨⟨hA,fun hg => hj (hgj ▸ hg)⟩,hgj⟩
      simpa only [sectionMass, heq] using (lt_of_not_ge hj : sectionMass A d x j < t)
  have competing_mass_le {n : ℕ} (A S T : Set (alternatingGroup (Fin n))) :
      mass (A ∩ T) ≤ mass (A \ S) + mass (S ∩ T) := by
    have incl : A ∩ T ⊆ (A \ S) ∪ (S ∩ T) := by
      rintro g ⟨hg, ht⟩
      by_cases hs : g ∈ S
      · exact Or.inr ⟨hs,ht⟩
      · exact Or.inl ⟨hg,hs⟩
    unfold mass
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (Set.ncard_le_ncard incl).trans (Set.ncard_union_le _ _)
  have residual_cutoff_lt {N δ α γ : ℝ} (hN : 0 < N) (hd : 0 < δ) (hd' : δ ≤ 1)
      (hα : N^(-(2:ℝ)/3)/δ^2 ≤ α) (hγ : N^(-(2:ℝ)/3)/δ^2 < γ) :
      N^(-(1:ℝ)/3) < N*δ*γ*α := by
    let u := N^(-(2:ℝ)/3)
    have hu : 0 < u := Real.rpow_pos_of_pos hN _
    have small : u ≤ u/δ^2 := (le_div_iff₀ (sq_pos_of_pos hd)).mpr
      (mul_le_of_le_one_right hu.le (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd')]))
    have scaled : u ≤ δ*(u/δ^2) := by
      rw [show δ*(u/δ^2)=u/δ by field_simp]
      exact (le_div_iff₀ hd).mpr (mul_le_of_le_one_right hu.le hd')
    have h₁ : u < δ*γ := scaled.trans_lt (mul_lt_mul_of_pos_left hγ hd)
    have h₂ : u ≤ α := small.trans hα
    calc
      N^(-(1:ℝ)/3) = N*(u*u) := by
        dsimp [u]
        rw [← Real.rpow_add hN, ← Real.rpow_one_add' hN.le (by norm_num)]
        norm_num
      _ < N*((δ*γ)*u) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h₁ hu) hN
      _ ≤ N*((δ*γ)*α) := by gcongr; exact hu.le.trans h₁.le
      _ = _ := by ring
  have prune_of_competing_stars {n : ℕ} (A : Set (alternatingGroup (Fin n))) (x : Fin n)
      (I₀ : Set (Fin n)) {t τ : ℝ} (ht : 0 < t)
      (eligible : Bool → Fin n → Set (Fin n) → Prop)
      (separated : ∀ d y J, eligible d y J → (d = true ∨ y ≠ x) →
        mass (A \ star false x I₀) + mass (star false x I₀ ∩ star d y J) < mass A / 100)
      (triple : ∀ C ⊆ A, τ < mass C →
        (∃ y J, eligible true y J ∧ mass A/100 ≤ mass (A ∩ star true y J)) ∨
        (∃ y J, eligible false y J ∧ mass A/100 ≤ mass (A ∩ star false y J) ∧
          ∃ j, t ≤ sectionMass C false y j)) :
      ∃ I : Set (Fin n), mass (A \ star false x I) ≤ τ ∧
        ∀ j ∈ I, t ≤ sectionMass A false x j := by
    let I := heavy A false x t
    let C := A \ star false x I
    refine ⟨I, ?_, fun _ h => h⟩
    by_contra! large
    have exclude (d y J) (he : eligible d y J) (hother : d = true ∨ y ≠ x) :
        mass (A ∩ star d y J) < mass A/100 :=
      (competing_mass_le A (star false x I₀) (star d y J)).trans_lt (separated d y J he hother)
    rcases triple C Set.sdiff_subset large with ⟨y,J,he,hbig⟩ | ⟨y,J,he,hbig,j,hj⟩
    · exact (exclude true y J he (Or.inl rfl)).not_ge hbig
    · have hy : y = x := by
        by_contra hy
        exact (exclude false y J he (Or.inr hy)).not_ge hbig
      subst y
      exact (residual_section_lt A false x j ht).not_ge hj
  have forward_section_eq {n : ℕ} (hn : 3 ≤ n) (A : Set (alternatingGroup (Fin n))) (x j : Fin n) :
      sectionMass A false x j = ({π ∈ A | π.val x = j}.ncard : ℝ) /
        Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x) := by
    change (n:ℝ) * (({π ∈ A | π.val x = j}.ncard : ℝ) / _) = _
    rw [alternating_density_rescale hn x]
    field_simp
  have witness_from_coarse_and_triple {n : ℕ} (hn : 3 ≤ n)
      (A : Set (alternatingGroup (Fin n))) (x : Fin n) (I₀ : Set (Fin n))
      {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
      (hα : (n:ℝ)^(-(2:ℝ)/3)/δ^2 ≤ mass A)
      (eligible : Bool → Fin n → Set (Fin n) → Prop)
      (separated : ∀ d y J, eligible d y J → (d = true ∨ y ≠ x) →
        mass (A \ star false x I₀) + mass (star false x I₀ ∩ star d y J) < mass A / 100)
      (triple : ∀ C ⊆ A, (n:ℝ)^(-(2:ℝ)/3)/δ^2 < mass C →
        (∃ y J, eligible true y J ∧ mass A/100 ≤ mass (A ∩ star true y J)) ∨
        (∃ y J, eligible false y J ∧ mass A/100 ≤ mass (A ∩ star false y J) ∧
         ∃ j, (n:ℝ)*δ*mass C*mass A ≤ sectionMass C false y j)) :
      ∃ I : Set (Fin n),
        (∀ j ∈ I, (n:ℝ)^(-(1:ℝ)/3) ≤ ({π ∈ A | π.val x = j}.ncard : ℝ) /
          Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x)) ∧
        ({π ∈ A | π.val x ∉ I}.ncard : ℝ) / Fintype.card (alternatingGroup (Fin n)) ≤
          (n:ℝ)^(-(2:ℝ)/3)/δ^2 := by
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨I,small,large⟩ := prune_of_competing_stars A x I₀
      (Real.rpow_pos_of_pos hn₀ (-(1:ℝ)/3)) eligible separated (by
        intro C hC hmass
        rcases triple C hC hmass with hinv | ⟨y,J,he,hbig,j,hj⟩
        · exact Or.inl hinv
        · exact Or.inr ⟨y,J,he,hbig,j,(residual_cutoff_lt hn₀ hδ hδ' hα hmass).le.trans hj⟩)
    refine ⟨I, fun j hj => ?_, small⟩
    exact (large j hj).trans_eq (forward_section_eq hn A x j)
  have width_of_section_floor {n : ℕ} (A : Set (alternatingGroup (Fin n)))
      (d : Bool) (x : Fin n) (J : Set (Fin n)) (e : ℝ)
      (dense : ∀ j ∈ J, e ≤ sectionMass A d x j) :
      J.ncard * e ≤ n * mass A := by
    classical
    let f (g : alternatingGroup (Fin n)) := position d g x
    have hcell (j : Fin n) : (A ∩ star d x {j}).ncard =
        (A.toFinset.filter (fun g => f g = j)).card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext g
      simp [star,f]
    have counts : (∑ j ∈ J.toFinset, (A ∩ star d x {j}).ncard) ≤ A.ncard := by
      simp_rw [hcell]
      rw [sum_card_fiberwise_eq_card_filter, Set.ncard_eq_toFinset_card' A]
      exact card_le_card (filter_subset _ _)
    calc
      _ = ∑ _j ∈ J.toFinset, e := by simp [Set.ncard_eq_toFinset_card']
      _ ≤ ∑ j ∈ J.toFinset, sectionMass A d x j :=
        sum_le_sum fun j hj => dense j (by simpa using hj)
      _ = (n:ℝ) * (((∑ j ∈ J.toFinset, (A ∩ star d x {j}).ncard : ℕ):ℝ) /
          Fintype.card (alternatingGroup (Fin n))) := by
        simp [sectionMass, mass, mul_sum, sum_div]
      _ ≤ _ := by
        unfold mass
        gcongr
  have overlap_cost_of_section_floor {n : ℕ} (hn : 4 ≤ n)
      (A : Set (alternatingGroup (Fin n))) (d : Bool) (x y : Fin n) (I J : Set (Fin n))
      {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/100)
      (ha : (n:ℝ)^(-(2:ℝ)/3)/δ^2 ≤ mass A)
      (hI : ∀ i ∈ I, (n:ℝ)*δ*mass A*((n:ℝ)^(-(2:ℝ)/3)/δ^2) ≤ sectionMass A false x i)
      (hJ : ∀ j ∈ J, (n:ℝ)*δ*mass A*((n:ℝ)^(-(2:ℝ)/3)/δ^2) ≤ sectionMass A d y j) :
      (I.ncard:ℝ)*J.ncard/((n:ℝ)*(n-1)) + 1/(n:ℝ) < mass A/200 := by
    let N : ℝ := n
    let q := N^(-(2:ℝ)/3)
    have hN4 : 4 ≤ N := by dsimp [N]; exact_mod_cast hn
    have hN : 0 < N := by linarith
    have hq : 0 < q := Real.rpow_pos_of_pos hN _
    change q/δ^2 ≤ mass A at ha
    have hp : 0 < mass A := lt_of_lt_of_le (div_pos hq (sq_pos_of_pos hd)) ha
    have qsmall : q ≤ mass A * δ^2 := (div_le_iff₀ (sq_pos_of_pos hd)).mp ha
    have widths {k c} {L : Set (Fin n)}
        (hf : ∀ j ∈ L, N*δ*mass A*(q/δ^2) ≤ sectionMass A k c j) :
        (L.ncard:ℝ) ≤ δ/q := by
      have h := width_of_section_floor A k c L _ hf
      change (L.ncard:ℝ)*(N*δ*mass A*(q/δ^2)) ≤ N*mass A at h
      have eq : N*δ*mass A*(q/δ^2) = (N*mass A)*(q/δ) := by field_simp
      rw [eq, ← mul_assoc, mul_comm (L.ncard:ℝ), mul_assoc] at h
      have h' : (L.ncard:ℝ)*(q/δ) ≤ 1 := le_of_mul_le_mul_left (by simpa using h) (mul_pos hN hp)
      rw [← mul_div_assoc] at h'
      exact (le_div_iff₀ hq).mpr (by simpa using (div_le_iff₀ hd).mp h')
    have rect := mul_le_mul (widths hI) (widths hJ) (Nat.cast_nonneg _) (div_nonneg hd.le hq.le)
    have hpow : N^2*q^3 = 1 := by
      dsimp [q]
      rw [← Real.rpow_natCast N 2, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hN.le,
        ← Real.rpow_add hN]
      norm_num
    have hden : 0 < N*(N-1) := mul_pos hN (by linarith)
    have rectcost : (I.ncard:ℝ)*J.ncard/(N*(N-1)) ≤ 2*δ^2*q := by
      apply (div_le_iff₀ hden).mpr
      apply rect.trans
      rw [div_mul_div_comm]
      apply (div_le_iff₀ (mul_pos hq hq)).mpr
      have hlow : N^2 ≤ 2*N*(N-1) := by nlinarith [mul_nonneg hN.le (show 0≤N-2 by linarith)]
      have scaled := mul_le_mul_of_nonneg_right hlow (show 0 ≤ δ^2*q^3 by positivity)
      calc
        δ*δ = N^2*q^3 * δ^2 := by rw [hpow]; ring
        _ = N^2*(δ^2*q^3) := by ring
        _ ≤ (2*N*(N-1))*(δ^2*q^3) := scaled
        _ = 2*δ^2*q*(N*(N-1))*(q*q) := by ring
    have invcost : 1/N ≤ q := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hdsq : δ^2 ≤ 1/10000 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd') (show 0≤1/100+δ by linarith)]
    change (I.ncard:ℝ)*J.ncard/(N*(N-1))+1/N < mass A/200
    have qs := qsmall.trans (mul_le_mul_of_nonneg_left hdsq hp.le)
    have hterm := mul_le_mul_of_nonneg_right hdsq hq.le
    linarith
  have bootstrap_from_coarse_and_shared_star {n : ℕ} (hn : 4 ≤ n)
      (A : Set (alternatingGroup (Fin n))) (x : Fin n) (I₀ : Set (Fin n))
      {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/100)
      (ha : (n:ℝ)^(-(2:ℝ)/3)/δ^2 ≤ mass A)
      (coarse : mass (A \ star false x I₀) ≤ mass A/200)
      (core : ∀ j ∈ I₀, (n:ℝ)*δ*mass A*mass A ≤ sectionMass A false x j)
      (shared : ∀ C ⊆ A, (n:ℝ)^(-(2:ℝ)/3)/δ^2 < mass C →
        (∃ y J, (∀ j ∈ J, (n:ℝ)*δ*mass A*mass C ≤ sectionMass A true y j) ∧
          mass A/100 ≤ mass (A ∩ star true y J)) ∨
        (∃ y J, (∀ j ∈ J, (n:ℝ)*δ*mass A*mass C ≤ sectionMass A false y j) ∧
          mass A/100 ≤ mass (A ∩ star false y J) ∧
          ∃ j, (n:ℝ)*δ*mass C*mass A ≤ sectionMass C false y j)) :
      ∃ I : Set (Fin n),
        (∀ j ∈ I, (n:ℝ)^(-(1:ℝ)/3) ≤ ({π ∈ A | π.val x = j}.ncard : ℝ) /
          Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x)) ∧
        ({π ∈ A | π.val x ∉ I}.ncard : ℝ) / Fintype.card (alternatingGroup (Fin n)) ≤
          (n:ℝ)^(-(2:ℝ)/3)/δ^2 := by
    let τ := (n:ℝ)^(-(2:ℝ)/3)/δ^2
    let base := (n:ℝ)*δ*mass A
    let eligible (d : Bool) (y : Fin n) (J : Set (Fin n)) :=
      ∀ j ∈ J, base*τ ≤ sectionMass A d y j
    have hmass : 0 ≤ mass A := by unfold mass; positivity
    have hbase : 0 ≤ base := by dsimp [base]; positivity
    have hI : eligible false x I₀ := fun j hj =>
      (mul_le_mul_of_nonneg_left ha hbase).trans (core j hj)
    refine witness_from_coarse_and_triple (by omega) A x I₀ hd (by linarith) ha eligible ?_ ?_
    · intro d y J hj hother
      have cost := overlap_cost_of_section_floor hn A d x y I₀ J hd hd' ha hI hj
      let S := star false x I₀
      have empty : {g ∈ S | g.val x ∉ I₀} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun g h => h.2 h.1
      have huv : mass (S ∩ star d y J) ≤
          (I₀.ncard:ℝ)*J.ncard/((n:ℝ)*(n-1)) + 1/(n:ℝ) := by
        cases d with
        | false =>
          have hxy : x ≠ y := (hother.resolve_left (by decide)).symm
          have overlap := forward_star_le_outside_add hn S x y hxy I₀ J
          rw [empty,Set.ncard_empty,Nat.cast_zero,zero_div,zero_add] at overlap
          exact overlap.trans (le_add_of_nonneg_right (by positivity))
        | true =>
          have overlap := inverse_star_le_outside_add hn S x y I₀ J
          rw [empty,Set.ncard_empty,Nat.cast_zero,zero_div,zero_add] at overlap
          exact overlap
      have small := huv.trans_lt cost
      dsimp [S] at small
      linarith only [small,coarse]
    · intro C hC large
      have scale := mul_le_mul_of_nonneg_left large.le hbase
      rcases shared C hC large with ⟨y,J,hj,compete⟩ | ⟨y,J,hj,compete,cell⟩
      · exact Or.inl ⟨y,J,(fun j h => scale.trans (hj j h)),compete⟩
      · exact Or.inr ⟨y,J,(fun j h => scale.trans (hj j h)),compete,cell⟩
  let CoarseStar (n : ℕ) (δ : ℝ) : Prop :=
    ∀ S : Set (alternatingGroup (Fin n)), ProdFree S →
      (n:ℝ)^(-(2:ℝ)/3)/δ^2 ≤ mass S →
        ∃ (A : Set (alternatingGroup (Fin n))) (x : Fin n) (I₀ : Set (Fin n)),
          (A = S ∨ A = S.image (·⁻¹)) ∧ mass (A \ star false x I₀) ≤ mass A/200 ∧
          ∀ j ∈ I₀, (n:ℝ)*δ*mass A*mass A ≤ sectionMass A false x j
  let SharedStar (n : ℕ) (δ : ℝ) : Prop :=
    ∀ A : Set (alternatingGroup (Fin n)), ProdFree A →
      (n:ℝ)^(-(2:ℝ)/3)/δ^2 ≤ mass A →
      ∀ C ⊆ A, (n:ℝ)^(-(2:ℝ)/3)/δ^2 < mass C →
        (∃ y J, (∀ j ∈ J, (n:ℝ)*δ*mass A*mass C ≤ sectionMass A true y j) ∧
          mass A/100 ≤ mass (A ∩ star true y J)) ∨
        (∃ y J, (∀ j ∈ J, (n:ℝ)*δ*mass A*mass C ≤ sectionMass A false y j) ∧
          mass A/100 ≤ mass (A ∩ star false y J) ∧
          ∃ j, (n:ℝ)*δ*mass C*mass A ≤ sectionMass C false y j)
  have registered_heavy_star_of_coarse_and_shared (k : ℕ)
      (coarse : ∀ᶠ n : ℕ in atTop, CoarseStar n (1/(100*Real.log n^k)))
      (shared : ∀ᶠ n : ℕ in atTop, SharedStar n (1/(100*Real.log n^k))) :
      OMA.R_Green4_large_green_4_R1_H2_R1.H1 := by
    refine ⟨10000, by norm_num, k*2, ?_⟩
    have loglarge : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (eventually_ge_atTop 1)
    have gap := eventually_log_loss_lt 10000 (k*2)
      (show -(2:ℝ)/3 < -(33:ℝ)/50 by norm_num)
    filter_upwards [eventually_ge_atTop 4, loglarge, gap, coarse, shared] with n hn hlog hgap hc hs
    intro S hS hmass
    let δ : ℝ := 1/(100*Real.log n^k)
    have hpow : 1 ≤ Real.log n^k := one_le_pow₀ hlog
    have hd : 0 < δ := by dsimp [δ]; positivity
    have hd' : δ ≤ 1/100 := by
      dsimp [δ]
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    have normalize : (n:ℝ)^(-(2:ℝ)/3)/δ^2 = 10000*Real.log n^(k*2)*(n:ℝ)^(-(2:ℝ)/3) := by
      dsimp [δ]
      rw [pow_mul]
      norm_num [div_pow]
      ring_nf <;> simp
    have enough : (n:ℝ)^(-(2:ℝ)/3)/δ^2 ≤ mass S := normalize.le.trans (hgap.le.trans hmass)
    obtain ⟨A,x,I₀,hA,near,core⟩ := hc S hS enough
    have hf : ProdFree A := by
      rcases hA with rfl | rfl
      · exact hS
      · exact OMA.R_Green4_large_green_4_R1.inverse_product_free hS
    have same : mass A = mass S := by
      rcases hA with rfl | rfl
      · rfl
      · simp only [mass, Set.ncard_image_of_injective _ inv_injective]
    have hdense := enough.trans_eq same.symm
    obtain ⟨I,heavy,small⟩ := bootstrap_from_coarse_and_shared_star hn A x I₀ hd hd' hdense near core
      (hs A hf hdense)
    exact ⟨A,x,I,hA,heavy,small.trans_eq normalize⟩
  have cut_antitone {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      (n:ℝ)^(-(2:ℝ)/3)/b^2 ≤ (n:ℝ)^(-(2:ℝ)/3)/a^2 := by
    apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha)
    gcongr
  have floor_monotone {n : ℕ} {a b A C : ℝ} (hab : a ≤ b) (hA : 0 ≤ A) (hC : 0 ≤ C) :
      (n:ℝ)*a*A*C ≤ (n:ℝ)*b*A*C := by gcongr
  have coarse_monotone {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
      (coarse : CoarseStar n b) : CoarseStar n a := by
    intro S hS hα
    obtain ⟨A,x,I,hA,near,core⟩ := coarse S hS ((cut_antitone ha hab).trans hα)
    have h : 0 ≤ mass A := by unfold mass; positivity
    exact ⟨A,x,I,hA,near,fun j hj => (floor_monotone hab h h).trans (core j hj)⟩
  have shared_monotone {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
      (shared : SharedStar n b) : SharedStar n a := by
    intro A hA hα C sub hγ
    have cut := cut_antitone (n:=n) ha hab
    have h : 0 ≤ mass A := by unfold mass; positivity
    have g : 0 ≤ mass C := by unfold mass; positivity
    have f := floor_monotone (n:=n) hab h g
    have f' := floor_monotone (n:=n) hab g h
    rcases shared A hA (cut.trans hα) C sub (cut.trans_lt hγ) with ⟨y,J,hj,sz⟩ | ⟨y,J,hj,sz,j,cell⟩
    · exact Or.inl ⟨y,J,fun j t => f.trans (hj j t),sz⟩
    · exact Or.inr ⟨y,J,(fun j t => f.trans (hj j t)),sz,j,f'.trans cell⟩
  have independent_scales
      (coarse : ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, CoarseStar n (1/(100*Real.log n^k)))
      (shared : ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, SharedStar n (1/(100*Real.log n^k))) :
      OMA.R_Green4_large_green_4_R1_H2_R1.H1 := by
    obtain ⟨k,hk⟩ := coarse
    obtain ⟨l,hl⟩ := shared
    have loglarge : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (eventually_ge_atTop 1)
    have dec {n i j : ℕ} (logpos : 1 ≤ Real.log n) (le : i ≤ j) :
        1/(100*Real.log n^j) ≤ 1/(100*Real.log n^i) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    refine registered_heavy_star_of_coarse_and_shared (max k l) ?_ ?_
    · filter_upwards [hk,loglarge] with n h hlog
      exact coarse_monotone (by positivity) (dec hlog (le_max_left _ _)) h
    · filter_upwards [hl,loglarge] with n h hlog
      exact shared_monotone (by positivity) (dec hlog (le_max_right _ _)) h
  exact independent_scales

end OMA.Green4HeavyBootstrap
end

section
/- The concentration step in Keevash, Lifshitz and Minzer,
*On the largest product-free subsets of the alternating groups*,
Claim 5.11 and the vector inequality in Lemma 5.10. -/

namespace OMA.Green4Stability

open Finset

/-- The scaled version of Claim 5.11 includes zero mass and the empty index set. -/
theorem star_vector_concentration {ι : Type*} [Fintype ι] (v u : ι → ℝ) {ζ T : ℝ}
    (hζ : 0 ≤ ζ) (hmass : ∑ j, (v j + u j) = T)
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ (1-ζ)*T)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ (1-ζ)*T) :
    ∑ j, (v j ^ 2 + u j ^ 2 + v j * u j) ≤ (1-ζ*(1-ζ))*T^2 := by
  classical
  by_cases hpop : (univ : Finset ι).Nonempty
  · obtain ⟨i, hi, hmax⟩ := exists_max_image univ (fun j => v j + u j) hpop
    have hpos (j : ι) : 0 ≤ v j + u j := add_nonneg (hv j).1 (hu j).1
    have hT : 0 ≤ T := hmass ▸ sum_nonneg (fun j _ => hpos j)
    have hwi : v i + u i ≤ T := hmass ▸ single_le_sum (fun j _ => hpos j) hi
    have hpen : v i*u i ≤ ∑ j, v j*u j :=
      single_le_sum (fun j _ => mul_nonneg (hv j).1 (hu j).1) hi
    have hsq : ∑ j, (v j + u j)^2 ≤ (v i + u i)*T := by
      rw [← hmass, mul_sum]
      apply sum_le_sum
      intro j hj
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hmax j hj) (hpos j)
    have hid : (∑ j, (v j ^ 2 + u j ^ 2 + v j * u j)) + ∑ j, v j*u j =
        ∑ j, (v j + u j)^2 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    calc
      _ ≤ (v i+u i)*T-v i*u i := by linarith only [hid, hsq, hpen]
      _ ≤ _ := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hv i).2) (sub_nonneg.mpr (hu i).2),
          mul_nonneg (mul_nonneg hζ hT) (sub_nonneg.mpr hwi)]
  · have h := not_nonempty_iff_eq_empty.mp hpop
    simp only [h, sum_empty] at hmass ⊢
    simp [← hmass]

/-- KLM Claim 5.11 in the unit-mass normalization. -/
theorem star_claim_5_11 {ι : Type*} [Fintype ι] (v u : ι → ℝ) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hmass : ∑ j, (v j + u j) = 1)
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1-ζ)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1-ζ) :
    ∑ j, (v j ^ 2 + u j ^ 2 + v j * u j) ≤ 1-ζ*(1-ζ) := by
  simpa only [one_pow, mul_one] using star_vector_concentration v u hζ hmass
    (by simpa only [mul_one] using hv) (by simpa only [mul_one] using hu)

/-- KLM Lemma 5.10 applied to the two vectors of star row sums. -/
theorem star_lemma_5_10 {ι : Type*} [Fintype ι] (v u : ι → ℝ) {ζ T : ℝ}
    (hζ : 0 ≤ ζ) (hhalf : ζ ≤ 1/2) (hmass : ∑ j, (v j + u j) = T)
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ (1-ζ)*T)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ (1-ζ)*T) :
    ∑ j, (v j ^ 2 + u j ^ 2 + v j * u j) ≤ (1-ζ/2)*T^2 := by
  apply (star_vector_concentration v u hζ hmass hv hu).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [mul_nonneg hζ (sub_nonneg.mpr hhalf)]

end OMA.Green4Stability
end

section
/- Quantitative extraction of a forward or inverse star from the mass and
quadratic estimates of Keevash, Lifshitz and Minzer, Lemmas 5.7, 5.8, and 5.12
in "On the largest product-free subsets of the alternating groups". -/

open Finset

namespace OMA.Green4Stability

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A near-maximal overlap forces one coordinate of one of the two vectors
to absorb the mass. This form applies to any nonnegative pair of vectors. -/
theorem star_overlap_le_max (v u : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, 0 ≤ u i)
    {T : ℝ} (hT : ∑ i, (v i + u i) = T) :
    ∃ i, 2 * ∑ j, (v j ^ 2 + u j ^ 2 + v j * u j) ≤ T * (T + max (v i) (u i)) := by
  classical
  obtain ⟨i, hi, hmax⟩ := exists_max_image univ (fun j => max (v j) (u j)) univ_nonempty
  let M := max (v i) (u i)
  have vcap (j) : v j ≤ M := (le_max_left _ _).trans (hmax j (mem_univ _))
  have ucap (j) : u j ≤ M := (le_max_right _ _).trans (hmax j (mem_univ _))
  have hsmall : v i + u i ≤ T := hT ▸ single_le_sum (fun j _ => add_nonneg (hv j) (hu j)) hi
  have hMT : M ≤ T := max_le ((le_add_of_nonneg_right (hu i)).trans hsmall)
    ((le_add_of_nonneg_left (hv i)).trans hsmall)
  have hM : 0 ≤ M := (hv i).trans (vcap i)
  have tn : 0 ≤ T := hM.trans hMT
  refine ⟨i, ?_⟩
  change _ ≤ T * (T + M)
  by_cases half : 2 * M ≤ T
  · calc
      2 * ∑ j, (v j ^ 2 + u j ^ 2 + v j * u j) =
        ∑ j, 2*(v j ^ 2 + u j ^ 2 + v j * u j) := mul_sum ..
      _ ≤ ∑ j, (3*M)*(v j + u j) := by
        apply sum_le_sum
        intro j _
        nlinarith only [mul_le_mul_of_nonneg_right (vcap j) (hv j),
          mul_le_mul_of_nonneg_right (ucap j) (hu j),
          mul_le_mul_of_nonneg_right (vcap j) (hu j),
          mul_le_mul_of_nonneg_right (ucap j) (hv j)]
      _ = (3*M)*T := by rw [← mul_sum, hT]
      _ ≤ _ := by nlinarith only [mul_nonneg tn (sub_nonneg.mpr half)]
  · have tp : 0 < T := by linarith
    let ζ := (T-M)/T
    have hz : 0 ≤ ζ := div_nonneg (sub_nonneg.mpr hMT) tn
    have hz' : ζ ≤ 1/2 := (div_le_iff₀ tp).mpr (by linarith)
    have hfactor : (1-ζ)*T = M := by dsimp [ζ]; field_simp; ring
    have he := star_lemma_5_10 v u hz hz' hT
      (fun j => ⟨hv j, hfactor.symm ▸ vcap j⟩)
      (fun j => ⟨hu j, hfactor.symm ▸ ucap j⟩)
    calc
      _ ≤ 2 * ((1-ζ/2)*T^2) := by linarith only [he]
      _ = T*(T+M) := by dsimp [ζ]; field_simp; ring

/-- A relative error ε in the lower overlap estimate and η in the mass
estimate cost at most 2ε+3η in the recovered forward or inverse row. -/
theorem star_coordinate_of_overlap (v u : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, 0 ≤ u i)
    {R ε η : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (mass : ∑ i, (v i + u i) ≤ (1+η)*R)
    (overlap : (1-ε)*R^2 ≤ ∑ i, (v i ^ 2 + u i ^ 2 + v i * u i)) :
    ∃ i, (1-2*ε-3*η)*R ≤ v i ∨ (1-2*ε-3*η)*R ≤ u i := by
  let T := ∑ i, (v i + u i)
  obtain ⟨i,cap⟩ := star_overlap_le_max v u hv hu (show ∑ i, (v i + u i) = T from rfl)
  refine ⟨i, le_max_iff.mp ?_⟩
  let M := max (v i) (u i)
  have tn : 0 ≤ T := sum_nonneg fun j _ => add_nonneg (hv j) (hu j)
  have mn : 0 ≤ M := (hv i).trans (le_max_left _ _)
  have pos : 0 < (1+η)*R := by positivity
  have upper : T*(T+M) ≤ ((1+η)*R)*((1+η)*R+M) :=
    mul_le_mul mass (by dsimp [T]; linarith only [mass]) (add_nonneg tn mn) pos.le
  by_contra! strict
  have lose := mul_lt_mul_of_pos_left (add_lt_add_right strict ((1+η)*R)) pos
  have squeeze : 2*((1-ε)*R^2) < ((1+η)*R)*((1+η)*R+(1-2*ε-3*η)*R) :=
    ((mul_le_mul_of_nonneg_left overlap (by norm_num : (0:ℝ) ≤ 2)).trans (cap.trans upper)).trans_lt lose
  nlinarith only [squeeze, mul_nonneg (mul_nonneg hε hη) (sq_nonneg R),
    mul_nonneg (sq_nonneg η) (sq_nonneg R)]

/-- The exact normalizations in KLM 5.7 and 5.8. The n versus n−1 correction
costs at most 4/n in the concentrated row. -/
theorem star_coordinate_5_12 (v u : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, 0 ≤ u i)
    {N α ε η : ℝ} (hN : 0 < N) (hα : 0 < α) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hη : 0 ≤ η)
    (mass : ∑ i, (v i + u i) ≤ (1+η)*(N*α))
    (overlap : (1-ε)*((N-1)*α)^2 ≤ ∑ i, (v i ^ 2 + u i ^ 2 + v i * u i)) :
    ∃ i, (1-2*ε-3*η-4/N)*(N*α) ≤ v i ∨ (1-2*ε-3*η-4/N)*(N*α) ≤ u i := by
  have adjust : (1-ε)*((N-1)*α)^2 - (1-(ε+2/N))*(N*α)^2 =
      (2*ε*N + (1-ε))*α^2 := by field_simp; ring
  have nonneg : 0 ≤ (2*ε*N + (1-ε))*α^2 :=
    mul_nonneg (add_nonneg (by positivity) (sub_nonneg.mpr hε')) (sq_nonneg _)
  have almost : (1-(ε+2/N))*(N*α)^2 ≤ ∑ i, (v i ^ 2 + u i ^ 2 + v i * u i) := by
    linarith only [adjust, nonneg, overlap]
  obtain ⟨i, h⟩ := star_coordinate_of_overlap v u hv hu (mul_pos hN hα)
    (add_nonneg hε (by positivity : 0 ≤ 2/N)) hη mass almost
  have eqconst : 1-2*(ε+2/N)-3*η = 1-2*ε-3*η-4/N := by ring
  rw [eqconst] at h
  exact ⟨i,h⟩

end OMA.Green4Stability
end

section
/- The exact coefficient mass of an associated forward or inverse star
in the symmetric-group normalization used by Keevash, Lifshitz and Minzer,
§5.2. Applying the eigenvalue-free coordinate extraction gives §5.9's
bound for the mass outside one associated star. -/

open Finset OMA.Green4Pair
open scoped Classical

namespace OMA.Green4Heavy

variable {n : ℕ}

private theorem count_fibres {G : Type*} [Fintype G] (A : Set G) (f : G → Fin n) (J : Finset (Fin n)) :
    (∑ j ∈ J, {g ∈ A | f g = j}.ncard) = {g ∈ A | f g ∈ J}.ncard := by
  classical
  let S : Set G := {g ∈ A | f g ∈ J}
  have h := card_eq_sum_card_fiberwise (f := f) (s := S.toFinset) (t := J)
    (fun g hg => (Set.mem_toFinset.mp hg).2)
  rw [Set.toFinset_card, Set.fintypeCard_eq_ncard] at h
  rw [h]
  apply sum_congr rfl
  intro j hj
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext g
  simp only [S, Set.mem_toFinset, Finset.mem_filter, Set.mem_setOf_eq]
  aesop

noncomputable def marginalCoefficient (A : Set (alternatingGroup (Fin n)))
    (f : alternatingGroup (Fin n) → Fin n) (j : Fin n) : ℝ :=
  ((n:ℝ)-1)/n * (({g ∈ A | f g = j}.ncard : ℝ) / (n-1).factorial - paperMass A)

theorem forward_marginal (A : Set (alternatingGroup (Fin n))) (i j : Fin n) :
    marginalCoefficient A (fun g => g.val i) j = firstCoefficient A i j := rfl

theorem inverse_marginal (A : Set (alternatingGroup (Fin n))) (i j : Fin n) :
    marginalCoefficient A (fun g => g.val.symm i) j = firstCoefficient A j i := by
  have eqset : {g ∈ A | g.val.symm i = j} = {g ∈ A | g.val j = i} := by
    ext g
    change (g ∈ A ∧ g.val.symm i = j) ↔ (g ∈ A ∧ g.val j = i)
    rw [g.val.symm_apply_eq]
    constructor <;> rintro ⟨h,e⟩ <;> exact ⟨h,e.symm⟩
  unfold marginalCoefficient firstCoefficient
  rw [eqset]

/-- The row coefficient sum is exactly the centered mass of its fibres.
Here `J` may be any subset, including the thresholded associated target set. -/
theorem star_coefficient_mass (hn : 0 < n) (A : Set (alternatingGroup (Fin n)))
    (f : alternatingGroup (Fin n) → Fin n) (J : Finset (Fin n)) :
    ∑ j ∈ J, marginalCoefficient A f j =
      ((n:ℝ)-1) * (paperMass {g ∈ A | f g ∈ J} - (J.card : ℝ)/n * paperMass A) := by
  classical
  have fac : (n.factorial:ℝ) = n * ((n-1).factorial:ℝ) := by
    exact_mod_cast (show n.factorial = n*(n-1).factorial by
      cases n with | zero => omega | succ k => simp [Nat.factorial_succ])
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have df : ((n-1).factorial:ℝ) ≠ 0 := by positivity
  simp only [marginalCoefficient, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, count_fibres]
  unfold paperMass
  rw [fac]
  field_simp

theorem star_outside_mass_of_coordinate (hn : 1 ≤ n) (A : Set (alternatingGroup (Fin n)))
    (f : alternatingGroup (Fin n) → Fin n) (J : Finset (Fin n)) {κ : ℝ}
    (hrow : (1-κ)*((n:ℝ)*paperMass A) ≤ ∑ j ∈ J, marginalCoefficient A f j) :
    paperMass {g ∈ A | f g ∉ J} ≤ κ*paperMass A := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have an : 0 ≤ paperMass A := by unfold paperMass; positivity
  have sn : 0 ≤ paperMass {g ∈ A | f g ∈ J} := by unfold paperMass; positivity
  rw [star_coefficient_mass (by omega) A f J] at hrow
  have loss : 0 ≤ ((n:ℝ)-1)*((J.card:ℝ)/n*paperMass A) :=
    mul_nonneg (sub_nonneg.mpr hn1) (mul_nonneg (by positivity) an)
  have inside : (n:ℝ)*((1-κ)*paperMass A) ≤ (n:ℝ)*paperMass {g ∈ A | f g ∈ J} := by
    nlinarith only [hrow, loss, sn]
  have card := Set.ncard_inter_add_ncard_sdiff_eq_ncard A {g | f g ∈ J}
  have mass : paperMass {g ∈ A | f g ∈ J} + paperMass {g ∈ A | f g ∉ J} = paperMass A := by
    unfold paperMass
    rw [← add_div, ← Nat.cast_add]
    exact congrArg (fun k : ℕ => (k : ℝ)/n.factorial) card
  linarith only [le_of_mul_le_mul_left inside hpos,mass]

end OMA.Green4Heavy
end

section
/- Coefficient truncation from entropy for the structured and random parts
of alternating-group indicators. See Keevash, Lifshitz and Minzer, §§3–5
(arXiv:2205.15191), and Eberhard, §4 (arXiv:1512.03517). -/

open Filter Finset OMA.Green4Pair OMA.Green4Entropy

namespace OMA.Green4Heavy

noncomputable def divergence (x : ℝ) : ℝ := x * Real.log x - x + 1

theorem divergence_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ divergence x := by
  unfold divergence
  linarith [sq_nonneg (max (1-x) 0), deficit_square_le_entropy hx]

theorem deviation_square {x : ℝ} (hx : 0 ≤ x) :
    (x-1)^2 ≤ 2*(x+1)*divergence x := by
  let r := Real.sqrt x
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hx2 : r^2 = x := Real.sq_sqrt hx
  have hlog : Real.log x = 2*Real.log r := by rw [← hx2,Real.log_pow]; norm_num
  have hd : (r-1)^2 ≤ divergence x := by
    have h := mul_nonneg (show 0 ≤ 2*r by positivity) (divergence_nonneg hr)
    unfold divergence at h ⊢
    rw [hlog,← hx2]
    nlinarith only [h]
  calc
    _ = (r+1)^2*(r-1)^2 := by rw [← hx2]; ring
    _ ≤ 2*(x+1)*divergence x := mul_le_mul (by nlinarith [sq_nonneg (r-1)])
      hd (sq_nonneg _) (by positivity)

theorem scaled_deviation_square {b a x : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hx : 0 ≤ x) :
    (b*(x-1))^2 ≤ 2*a*(b*(x-1)+2*a)*divergence x := by
  have ha := hb.trans hba
  calc
    _ = b^2*(x-1)^2 := by ring
    _ ≤ b^2*(2*(x+1)*divergence x) :=
      mul_le_mul_of_nonneg_left (deviation_square hx) (sq_nonneg _)
    _ = (2*b*(b*(x+1)))*divergence x := by ring
    _ ≤ (2*a*(b*(x-1)+2*a))*divergence x := by
      apply mul_le_mul_of_nonneg_right _ (divergence_nonneg hx)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem coefficient_square {m : ℕ} (hm : 2 ≤ m) (A : Set (alternatingGroup (Fin m)))
    (ha : 0 < paperMass A) (i j : Fin m) :
    (firstCoefficient A i j)^2 ≤
      2*paperMass A*(firstCoefficient A i j+2*paperMass A)*divergence (marginal A i j) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have pos : 0 ≤ ((m:ℝ)-1)/m := div_nonneg (by linarith) (by linarith)
  have one : ((m:ℝ)-1)/m ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  rw [coefficient_marginal hm A ha]
  exact scaled_deviation_square (mul_nonneg pos ha.le)
    (mul_le_of_le_one_left ha.le one) (marginal_nonneg A i j)

theorem strong_entry {m : ℕ} (hm : 2 ≤ m) (A : Set (alternatingGroup (Fin m)))
    (ha : 0 < paperMass A) (i j : Fin m) (h : paperMass A ≤ firstCoefficient A i j) :
    firstCoefficient A i j ≤ 6*paperMass A*divergence (marginal A i j) := by
  have hcoef := coefficient_square hm A ha i j
  have scale : 2*paperMass A*(firstCoefficient A i j + 2*paperMass A) ≤
      6*paperMass A*firstCoefficient A i j := by nlinarith only [mul_le_mul_of_nonneg_left h ha.le]
  have bound := hcoef.trans (mul_le_mul_of_nonneg_right scale (divergence_nonneg (marginal_nonneg A i j)))
  apply le_of_mul_le_mul_right _ (ha.trans_le h)
  nlinarith only [bound]

theorem coefficient_entropy_sum {m : ℕ} (A : Set (alternatingGroup (Fin m)))
    (ha : 0 < paperMass A) :
    (∑ i, ∑ j, divergence (marginal A i j)) = ∑ i, ∑ j, marginal A i j * Real.log (marginal A i j) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [divergence,Finset.sum_add_distrib,Finset.sum_sub_distrib,marginal_row A ha i]
  simp

noncomputable def smallEnergy {m : ℕ} (A : Set (alternatingGroup (Fin m))) (ε : ℝ) : ℝ := by
  classical exact ∑ i, ∑ j, if firstCoefficient A i j ≤ ε then (firstCoefficient A i j)^2 else 0

noncomputable def strongMass {m : ℕ} (A : Set (alternatingGroup (Fin m))) (ε : ℝ) : ℝ := by
  classical exact ∑ i, ∑ j, if ε ≤ firstCoefficient A i j then firstCoefficient A i j else 0

theorem truncation_bounds : ∀ᶠ m : ℕ in atTop, ∀ (A : Set (alternatingGroup (Fin m))) (ε : ℝ),
    0 < paperMass A → paperMass A ≤ ε →
    smallEnergy A ε ≤ 12*(m:ℝ)*paperMass A*ε*Real.log (1/paperMass A) ∧
    strongMass A ε ≤ 12*(m:ℝ)*paperMass A*Real.log (1/paperMass A) := by
  classical
  filter_upwards [indicator_entropy,eventually_ge_atTop 2] with m ent hm
  intro A ε ha he
  have he0 := ha.le.trans he
  have e := ent A ha
  rw [← coefficient_entropy_sum A ha] at e
  constructor
  · calc
      _ ≤ ∑ i, ∑ j, (6*paperMass A*ε)*divergence (marginal A i j) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        split_ifs with h
        · apply (coefficient_square hm A ha i j).trans
          apply mul_le_mul_of_nonneg_right _ (divergence_nonneg (marginal_nonneg A i j))
          nlinarith only [mul_le_mul_of_nonneg_left h ha.le, mul_le_mul_of_nonneg_left he ha.le]
        · exact mul_nonneg (by positivity) (divergence_nonneg (marginal_nonneg A i j))
      _ = (6*paperMass A*ε)*(∑ i, ∑ j, divergence (marginal A i j)) := by simp_rw [← Finset.mul_sum]
      _ ≤ (6*paperMass A*ε)*(2*m*Real.log (1/paperMass A)) :=
        mul_le_mul_of_nonneg_left e (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ ∑ i, ∑ j, (6*paperMass A)*divergence (marginal A i j) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        split_ifs with h
        · exact strong_entry hm A ha i j (he.trans h)
        · exact mul_nonneg (by positivity) (divergence_nonneg (marginal_nonneg A i j))
      _ = (6*paperMass A)*(∑ i, ∑ j, divergence (marginal A i j)) := by simp_rw [← Finset.mul_sum]
      _ ≤ (6*paperMass A)*(2*m*Real.log (1/paperMass A)) :=
        mul_le_mul_of_nonneg_left e (by positivity)
      _ = _ := by ring


end OMA.Green4Heavy
end

section
/- Once the total mass of strong coefficients is controlled by entropy,
discarding rows of small mass costs only their cutoff times the opposite
matrix's total mass. This supplies the row-truncation step of KLM §5.5. -/

open Finset Filter OMA.Green4Pair

namespace OMA.Green4Heavy

theorem trim_dot {ι : Type*} [Fintype ι] (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∑ i, p i * q i ≤
      (∑ i, (if s < p i then p i else 0)*(if t < q i then q i else 0)) +
      s*(∑ i, q i) + t*(∑ i, p i) := by
  simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h₁ h₂ h₂
  · nlinarith only [mul_nonneg hs (hq i),mul_nonneg ht (hp i)]
  · simp only [mul_zero,zero_add]
    nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_gt h₂) (hp i),mul_nonneg hs (hq i)]
  · simp only [zero_mul,zero_add]
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_gt h₁) (hq i),mul_nonneg ht (hp i)]
  · simp only [zero_mul,zero_add]
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_gt h₁) (hq i),mul_nonneg ht (hp i)]

noncomputable def strongRows {m : ℕ} (A : Set (alternatingGroup (Fin m))) (ε : ℝ)
    (transpose : Bool) (i : Fin m) : ℝ := ∑ j, if transpose then
      (if ε ≤ firstCoefficient A j i then firstCoefficient A j i else 0)
    else (if ε ≤ firstCoefficient A i j then firstCoefficient A i j else 0)

theorem sum_strongRows {m : ℕ} (A : Set (alternatingGroup (Fin m))) (ε : ℝ) (b : Bool) :
    ∑ i, strongRows A ε b i = strongMass A ε := by
  cases b
  · simp [strongRows,strongMass]
  · simp only [strongRows,ite_true,strongMass]; exact Finset.sum_comm

theorem strongRows_nonneg {m : ℕ} (A : Set (alternatingGroup (Fin m))) {ε : ℝ}
    (hε : 0 ≤ ε) (b : Bool) (i : Fin m) : 0 ≤ strongRows A ε b i := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs with h h₁ h₂ <;> first | exact le_rfl | exact hε.trans h₁ | exact hε.trans h₂

theorem trim_associated_stars : ∀ᶠ m : ℕ in atTop,
    ∀ (A B : Set (alternatingGroup (Fin m))) (ε η s t : ℝ) (revA revB : Bool),
    0 < paperMass A → paperMass A ≤ ε → 0 < paperMass B → paperMass B ≤ η →
    0 ≤ s → 0 ≤ t →
    let p := strongRows A ε revA
    let q := strongRows B η revB
    (∑ i, p i*q i) ≤ (∑ i, (if s < p i then p i else 0)*(if t < q i then q i else 0)) +
      s*(12*m*paperMass B*Real.log (1/paperMass B)) +
      t*(12*m*paperMass A*Real.log (1/paperMass A)) := by
  filter_upwards [truncation_bounds] with m bounds
  intro A B ε η s t revA revB hA he hB hη hs ht
  dsimp only
  apply (trim_dot _ _ (strongRows_nonneg A (hA.le.trans he) revA)
    (strongRows_nonneg B (hB.le.trans hη) revB) hs ht).trans
  simp only [sum_strongRows]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bounds B η hB hη).2 hs))
    (mul_le_mul_of_nonneg_left (bounds A ε hA he).2 ht)


end OMA.Green4Heavy
end

section
/- KLM Lemma 5.12, reduced to the two estimates of Lemmas 5.7 and 5.8,
with concrete sets, the factorial density, and a uniform explicit error. -/

open Finset OMA.Green4Pair OMA.Green4Stability
open scoped Classical

namespace OMA.Green4Heavy

variable {n : ℕ}

def starImage (b : Bool) (i : Fin n) (g : alternatingGroup (Fin n)) : Fin n :=
  if b then g.val.symm i else g.val i

noncomputable def associatedTargets (A : Set (alternatingGroup (Fin n))) (t : ℝ)
    (b : Bool) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => t ≤ marginalCoefficient A (starImage b i) j

theorem strongRows_as_marginals (A : Set (alternatingGroup (Fin n))) (t : ℝ)
    (b : Bool) (i : Fin n) : strongRows A t b i =
    ∑ j ∈ associatedTargets A t b i, marginalCoefficient A (starImage b i) j := by
  have fw (j) : marginalCoefficient A (starImage false i) j = firstCoefficient A i j := rfl
  have iv (j) : marginalCoefficient A (starImage true i) j = firstCoefficient A j i :=
    inverse_marginal A i j
  cases b <;> simp [strongRows, associatedTargets, Finset.sum_filter, fw, iv]

noncomputable def retainedRow (A : Set (alternatingGroup (Fin n))) (t s : ℝ)
    (b : Bool) (i : Fin n) : ℝ :=
  if s < strongRows A t b i then strongRows A t b i else 0

theorem retainedRow_nonneg (A : Set (alternatingGroup (Fin n))) {t : ℝ} (s : ℝ)
    (ht : 0 ≤ t) (b : Bool) (i : Fin n) : 0 ≤ retainedRow A t s b i := by
  unfold retainedRow
  split <;> first | exact strongRows_nonneg A ht b i | exact le_rfl

theorem retainedRow_le (A : Set (alternatingGroup (Fin n))) {t : ℝ} (s : ℝ)
    (ht : 0 ≤ t) (b : Bool) (i : Fin n) : retainedRow A t s b i ≤ strongRows A t b i := by
  unfold retainedRow
  split <;> first | exact le_rfl | exact strongRows_nonneg A ht b i

/-- The total retained row mass and its quadratic overlap imply that all
but a 2ε+3η+4/n fraction of A lies in one concrete associated (inverse) star. -/
theorem rough_capture (hn : 1 ≤ n) (A : Set (alternatingGroup (Fin n)))
    {t s ε η : ℝ} (ht : 0 ≤ t) (hA : 0 < paperMass A)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hη : 0 ≤ η)
    (mass : ∑ i, (retainedRow A t s false i + retainedRow A t s true i) ≤
      (1+η)*((n:ℝ)*paperMass A))
    (overlap : (1-ε)*(((n:ℝ)-1)*paperMass A)^2 ≤ ∑ i,
      (retainedRow A t s false i ^ 2 + retainedRow A t s true i ^ 2 +
        retainedRow A t s false i * retainedRow A t s true i)) :
    ∃ (b : Bool) (i : Fin n),
      paperMass {g ∈ A | starImage b i g ∉ associatedTargets A t b i} ≤
        (2*ε+3*η+4/n)*paperMass A := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hN : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨i, picked⟩ := star_coordinate_5_12 _ _
    (retainedRow_nonneg A s ht false) (retainedRow_nonneg A s ht true)
    hN hA hε hε' hη mass overlap
  have extract (b) (h : (1-2*ε-3*η-4/n)*((n:ℝ)*paperMass A) ≤ retainedRow A t s b i) :
      paperMass {g ∈ A | starImage b i g ∉ associatedTargets A t b i} ≤
        (2*ε+3*η+4/n)*paperMass A := by
    apply star_outside_mass_of_coordinate hn A (starImage b i) (associatedTargets A t b i)
    rw [← strongRows_as_marginals, show 1-(2*ε+3*η+4/n) = 1-2*ε-3*η-4/n by ring]
    exact h.trans (retainedRow_le A s ht b i)
  rcases picked with fwd | inv
  · exact ⟨false,i,extract false fwd⟩
  · exact ⟨true,i,extract true inv⟩

end OMA.Green4Heavy
end

section
/- Common-coordinate detection from KLM Lemma 5.9 and Proposition 5.2. -/

open Finset

namespace OMA.Green4Heavy

variable {ι : Type*} [Fintype ι]

def rowProduct (v w : ι → ℝ) : ℝ := ∑ i, v i*w i

theorem rowProduct_no_common (v w : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (small : ∀ i, v i ≤ s ∨ w i ≤ t) :
    rowProduct v w ≤ s * (∑ i, w i) + t * (∑ i, v i) := by
  unfold rowProduct
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rcases small i with h | h
  · nlinarith only [mul_le_mul_of_nonneg_right h (hw i),mul_nonneg ht (hv i)]
  · nlinarith only [mul_le_mul_of_nonneg_left h (hv i),mul_nonneg hs (hw i)]

/-- The alternatives needed by the pruning step for (A,A,C). Taking C=A
also covers the self triple. P and R stand for n times the two set masses. -/
theorem shared_coordinate_of_overlap (af ar cf cr : ι → ℝ)
    (haf : ∀ i, 0 ≤ af i) (har : ∀ i, 0 ≤ ar i) (hcf : ∀ i, 0 ≤ cf i)
    (hcr : ∀ i, 0 ≤ cr i) {P R : ℝ} (hp : 0 < P) (hr : 0 < R)
    (massA : ∑ i, (af i + ar i) ≤ 2*P) (massC : ∑ i, (cf i + cr i) ≤ 2*R)
    (overlap : P^2*R/2 ≤
      P*rowProduct ar cr + R*rowProduct af ar + P*rowProduct af cf) :
    (∃ i, P/100 < ar i) ∨ (∃ i, P/100 < af i ∧ R/100 < cf i) := by
  rw [sum_add_distrib] at massA massC
  by_contra! fail
  have inverse := fun i => fail.1 i
  have noAC (i : ι) : af i ≤ P/100 ∨ cf i ≤ R/100 :=
    or_iff_not_imp_left.mpr fun hi => fail.2 i (lt_of_not_ge hi)
  have ae := rowProduct_no_common ar cr har hcr (s := P/100) (t := 0)
    (by positivity) le_rfl (fun i => Or.inl (inverse i))
  have aa := rowProduct_no_common af ar haf har (s := 0) (t := P/100)
    le_rfl (by positivity) (fun i => Or.inr (inverse i))
  have ac := rowProduct_no_common af cf haf hcf (s := P/100) (t := R/100)
    (by positivity) (by positivity) noAC
  have sa : ∑ i, af i ≤ 2*P := by linarith only [massA, sum_nonneg fun i (_ : i ∈ univ) => har i]
  have sc : ∑ i, cf i ≤ 2*R := by linarith only [massC, sum_nonneg fun i (_ : i ∈ univ) => hcr i]
  have sr : ∑ i, cr i ≤ 2*R := by linarith only [massC, sum_nonneg fun i (_ : i ∈ univ) => hcf i]
  have be : rowProduct ar cr ≤ P*R/50 := by nlinarith only [ae,mul_le_mul_of_nonneg_left sr hp.le]
  have ba : rowProduct af ar ≤ P^2/50 := by nlinarith only [aa,mul_le_mul_of_nonneg_left sa hp.le]
  have bc : rowProduct af cf ≤ P*R/25 := by
    nlinarith only [ac,mul_le_mul_of_nonneg_left sc hp.le,mul_le_mul_of_nonneg_left sa hr.le]
  nlinarith only [overlap,mul_le_mul_of_nonneg_left be hp.le,mul_le_mul_of_nonneg_left ba hr.le,
    mul_le_mul_of_nonneg_left bc hp.le,mul_pos (sq_pos_of_pos hp) hr]

end OMA.Green4Heavy
end

section
/- Conversion of the star overlap to the two concrete alternatives for
(A,A,C) of KLM Proposition 5.2 in alternating-group density. -/

open Finset OMA.Green4Pair
open scoped Classical

namespace OMA.Green4Heavy

variable {n : ℕ}

noncomputable def ambient (A : Set (alternatingGroup (Fin n))) : ℝ :=
  (A.ncard : ℝ) / Fintype.card (alternatingGroup (Fin n))

theorem ambient_as_paper (hn : 2 ≤ n) (A : Set (alternatingGroup (Fin n))) :
    ambient A = 2*paperMass A := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have card : 2*Fintype.card (alternatingGroup (Fin n)) = n.factorial := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] using
      two_mul_nat_card_alternatingGroup (α := Fin n)
  have eqcard : (2:ℝ)*Fintype.card (alternatingGroup (Fin n)) = n.factorial := by exact_mod_cast card
  unfold ambient paperMass
  rw [← eqcard]
  field_simp

theorem member_fibre_large (hn : 2 ≤ n) (A : Set (alternatingGroup (Fin n))) (t : ℝ)
    (b : Bool) (i j : Fin n) (hj : j ∈ associatedTargets A t b i) :
    2*t ≤ (n:ℝ)*ambient {g ∈ A | starImage b i g = j} := by
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have a0 : 0 ≤ paperMass A := by unfold paperMass; positivity
  let V := {g ∈ A | starImage b i g = j}
  have x0 : 0 ≤ paperMass V := by unfold paperMass; positivity
  have cap := star_coefficient_mass (by omega : 0 < n) A (starImage b i) {j}
  simp only [sum_singleton, card_singleton, Nat.cast_one, Finset.mem_singleton] at cap
  have z := (Finset.mem_filter.mp hj).2
  change t ≤ marginalCoefficient A (starImage b i) j at z
  change marginalCoefficient A (starImage b i) j = ((n:ℝ)-1)*(paperMass V - 1/n*paperMass A) at cap
  rw [ambient_as_paper hn]
  change 2*t ≤ (n:ℝ)*(2*paperMass V)
  have cost : 0 ≤ ((n:ℝ)-1)*(1/n * paperMass A) :=
    mul_nonneg (sub_nonneg.mpr hN) (mul_nonneg (by positivity) a0)
  nlinarith only [z,cap,cost,x0]

theorem retained_capture (hn : 2 ≤ n) (A : Set (alternatingGroup (Fin n))) {t s : ℝ}
    (ht : 0 ≤ t) (b : Bool) (i : Fin n) (big : (n:ℝ)*paperMass A/100 < retainedRow A t s b i) :
    ambient A/100 ≤ ambient {g ∈ A | starImage b i g ∈ associatedTargets A t b i} := by
  let J := associatedTargets A t b i
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have pos : (0:ℝ) < n := by linarith
  have large := big.trans_le (retainedRow_le A s ht b i)
  rw [strongRows_as_marginals, star_coefficient_mass (by omega : 0 < n)] at large
  let V := {g ∈ A | starImage b i g ∈ J}
  have v0 : 0 ≤ paperMass V := by unfold paperMass; positivity
  have a0 : 0 ≤ paperMass A := by unfold paperMass; positivity
  have loss : 0 ≤ ((n:ℝ)-1)*((J.card:ℝ)/n*paperMass A) :=
    mul_nonneg (sub_nonneg.mpr hN) (mul_nonneg (by positivity) a0)
  change (n:ℝ)*paperMass A/100 < ((n:ℝ)-1)*(paperMass V - (J.card:ℝ)/n*paperMass A) at large
  have inside : (n:ℝ)*(paperMass A/100) ≤ (n:ℝ)*paperMass V := by nlinarith only [large,loss,v0]
  rw [ambient_as_paper hn, ambient_as_paper hn]
  change 2*paperMass A/100 ≤ 2*paperMass V
  linarith only [le_of_mul_le_mul_left inside pos]

theorem retained_nonempty (A : Set (alternatingGroup (Fin n))) {t s : ℝ}
    (ht : 0 ≤ t) (b : Bool) (i : Fin n) (big : 0 < retainedRow A t s b i) :
    (associatedTargets A t b i).Nonempty := by
  have h := big.trans_le (retainedRow_le A s ht b i)
  rw [strongRows_as_marginals] at h
  by_contra! empty
  rw [empty, sum_empty] at h
  exact h.false

def RowPacking {n : ℕ} (A : Set (alternatingGroup (Fin n))) (t s : ℝ) : Prop :=
  ∑ i, (retainedRow A t s false i + retainedRow A t s true i) ≤ 2*((n:ℝ)*paperMass A)

def TripleOverlap {n : ℕ} (A C : Set (alternatingGroup (Fin n))) (ta sa tc sc : ℝ) : Prop :=
  let P := (n:ℝ)*paperMass A
  let R := (n:ℝ)*paperMass C
  P^2*R/2 ≤ P*rowProduct (retainedRow A ta sa true) (retainedRow C tc sc true) +
    R*rowProduct (retainedRow A ta sa false) (retainedRow A ta sa true) +
    P*rowProduct (retainedRow A ta sa false) (retainedRow C tc sc false)

/-- KLM Lemma 5.8 with relative loss at most 1/2, in its published
three-set normalization, directly implies the input of common-coordinate detection. -/
theorem tripleOverlap_of_normalized (A C : Set (alternatingGroup (Fin n))) (ta sa tc sc : ℝ)
    (h : (n:ℝ)^2 * paperMass A^2 * paperMass C / 2 ≤
      paperMass A*rowProduct (retainedRow A ta sa true) (retainedRow C tc sc true) +
      paperMass C*rowProduct (retainedRow A ta sa false) (retainedRow A ta sa true) +
      paperMass A*rowProduct (retainedRow A ta sa false) (retainedRow C tc sc false)) :
    TripleOverlap A C ta sa tc sc := by
  dsimp only [TripleOverlap]
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

theorem shared_capture (hn : 2 ≤ n) (A C : Set (alternatingGroup (Fin n))) {ta sa tc sc κ : ℝ}
    (ha : 0 < paperMass A) (hc : 0 < paperMass C) (hta : 0 ≤ ta) (htc : 0 ≤ tc)
    (ka : κ ≤ 2*ta) (kc : κ ≤ 2*tc) (packA : RowPacking A ta sa) (packC : RowPacking C tc sc)
    (ol : TripleOverlap A C ta sa tc sc) :
    (∃ (i : Fin n) (J : Set (Fin n)), (∀ j ∈ J, κ ≤ (n:ℝ)*ambient {g ∈ A | starImage true i g = j}) ∧
      ambient A/100 ≤ ambient {g ∈ A | starImage true i g ∈ J}) ∨
    (∃ (i : Fin n) (J : Set (Fin n)), (∀ j ∈ J, κ ≤ (n:ℝ)*ambient {g ∈ A | starImage false i g = j}) ∧
      ambient A/100 ≤ ambient {g ∈ A | starImage false i g ∈ J} ∧
      ∃ j, κ ≤ (n:ℝ)*ambient {g ∈ C | starImage false i g = j}) := by
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rcases shared_coordinate_of_overlap _ _ _ _ (retainedRow_nonneg A sa hta false)
    (retainedRow_nonneg A sa hta true) (retainedRow_nonneg C sc htc false)
    (retainedRow_nonneg C sc htc true) (mul_pos npos ha) (mul_pos npos hc) packA packC ol
    with ⟨i,h⟩ | ⟨i,h,hc'⟩
  · exact Or.inl ⟨i,(associatedTargets A ta true i : Set (Fin n)),
      fun j hj => ka.trans (member_fibre_large hn A ta true i j hj), retained_capture hn A hta true i h⟩
  · obtain ⟨j,hj⟩ := retained_nonempty C htc false i ((by positivity : 0 < (n:ℝ)*paperMass C/100).trans hc')
    exact Or.inr ⟨i,(associatedTargets A ta false i : Set (Fin n)),
      fun j hj => ka.trans (member_fibre_large hn A ta false i j hj), retained_capture hn A hta false i h,
      j,kc.trans (member_fibre_large hn C tc false i j hj)⟩

end OMA.Green4Heavy
end

section
/- Conversion of the near-saturated self triple to the coarse star
of KLM Proposition 5.1, in the orientation used by the Green4 reduction. -/

open Finset OMA.Green4Pair
open scoped Classical

namespace OMA.Green4Heavy

variable {n : ℕ}

def orientSet (b : Bool) (A : Set (alternatingGroup (Fin n))) :
    Set (alternatingGroup (Fin n)) := if b then (·⁻¹) '' A else A

theorem orient_mass (b : Bool) (A : Set (alternatingGroup (Fin n))) :
    ambient (orientSet b A) = ambient A := by
  cases b <;> simp [orientSet,ambient,Set.ncard_image_of_injective _ inv_injective]

theorem orient_fibre_mass (b : Bool) (A : Set (alternatingGroup (Fin n))) (i : Fin n)
    (P : Fin n → Prop) :
    ambient {g ∈ orientSet b A | P (g.val i)} = ambient {g ∈ A | P (starImage b i g)} := by
  cases b with
  | false => rfl
  | true =>
    have eqset : {g ∈ orientSet true A | P (g.val i)} = (·⁻¹) '' {g ∈ A | P (starImage true i g)} := by
      ext g
      constructor
      · rintro ⟨⟨x,hx,rfl⟩, hp⟩
        exact ⟨x,⟨hx,hp⟩,rfl⟩
      · rintro ⟨x,⟨hx,hp⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,hp⟩
    unfold ambient
    rw [eqset, Set.ncard_image_of_injective _ inv_injective]

theorem coarse_capture (hn : 2 ≤ n) (A : Set (alternatingGroup (Fin n))) {t s ε η κ : ℝ}
    (ht : 0 ≤ t) (ha : 0 < paperMass A) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hη : 0 ≤ η)
    (small : 2*ε+3*η+4/n ≤ 1/200) (hk : κ ≤ 2*t)
    (mass : ∑ i, (retainedRow A t s false i + retainedRow A t s true i) ≤
      (1+η)*((n:ℝ)*paperMass A))
    (overlap : (1-ε)*(((n:ℝ)-1)*paperMass A)^2 ≤ ∑ i,
      (retainedRow A t s false i ^ 2 + retainedRow A t s true i ^ 2 +
        retainedRow A t s false i * retainedRow A t s true i)) :
    ∃ (T : Set (alternatingGroup (Fin n))) (i : Fin n) (J : Set (Fin n)),
      (T=A ∨ T=(·⁻¹) '' A) ∧ ambient {g ∈ T | g.val i ∉ J} ≤ ambient T/200 ∧
      ∀ j ∈ J, κ ≤ (n:ℝ)*ambient {g ∈ T | g.val i = j} := by
  obtain ⟨b,i,resid⟩ := rough_capture (by omega) A ht ha hε hε' hη mass overlap
  let J := associatedTargets A t b i
  refine ⟨orientSet b A,i,(J : Set (Fin n)),?_,?_,?_⟩
  · cases b <;> simp [orientSet]
  · rw [orient_mass,orient_fibre_mass b A i (fun x => x ∉ (J : Set (Fin n)))]
    rw [ambient_as_paper hn, ambient_as_paper hn]
    change 2*paperMass {g ∈ A | starImage b i g ∉ J} ≤ 2*paperMass A/200
    linarith only [resid, mul_le_mul_of_nonneg_right small ha.le]
  · intro j hj
    rw [orient_fibre_mass b A i (fun x => x=j)]
    exact hk.trans (member_fibre_large hn A t b i j hj)

end OMA.Green4Heavy
end

section
/- Exact assembly into the point-stabilizer reduction. The remaining inputs
involve only the mass and quadratic overlap of arrays of retained coefficients
on a single set and a triple. Neither input mentions an unknown star. -/

open Filter Finset Green4 OMA.Green4Pair
open scoped Classical

namespace OMA.Green4Heavy

def SelfRowInputs (n : ℕ) (δ : ℝ) : Prop :=
  ∀ A : Set (alternatingGroup (Fin n)), ProdFree A → (n:ℝ)^(-(2:ℝ)/3)/δ^2 ≤ ambient A →
    ∃ t s ε η : ℝ, 0 ≤ t ∧ 0 ≤ ε ∧ ε ≤ 1 ∧ 0 ≤ η ∧ 2*ε+3*η+4/n ≤ 1/200 ∧
      (n:ℝ)*δ*ambient A*ambient A ≤ 2*t ∧
      ∑ i, (retainedRow A t s false i + retainedRow A t s true i) ≤ (1+η)*((n:ℝ)*paperMass A) ∧
      (1-ε)*(((n:ℝ)-1)*paperMass A)^2 ≤ ∑ i,
        (retainedRow A t s false i ^ 2 + retainedRow A t s true i ^ 2 +
          retainedRow A t s false i * retainedRow A t s true i)

def MixedRowInputs (n : ℕ) (δ : ℝ) : Prop :=
  ∀ A : Set (alternatingGroup (Fin n)), ProdFree A → (n:ℝ)^(-(2:ℝ)/3)/δ^2 ≤ ambient A →
    ∀ C ⊆ A, (n:ℝ)^(-(2:ℝ)/3)/δ^2 < ambient C →
      ∃ ta sa tc sc : ℝ, 0 ≤ ta ∧ 0 ≤ tc ∧
        (n:ℝ)*δ*ambient A*ambient C ≤ 2*ta ∧ (n:ℝ)*δ*ambient A*ambient C ≤ 2*tc ∧
        RowPacking A ta sa ∧ RowPacking C tc sc ∧ TripleOverlap A C ta sa tc sc

private theorem paper_pos_of_density {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hd : 0 < δ)
    (A : Set (alternatingGroup (Fin n))) (h : (n:ℝ)^(-(2:ℝ)/3)/δ^2 ≤ ambient A) :
    0 < paperMass A := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have positive := (div_pos (Real.rpow_pos_of_pos np (-(2:ℝ)/3)) (sq_pos_of_pos hd)).trans_le h
  rw [ambient_as_paper hn] at positive
  linarith

theorem coarse_child_of_rows (k : ℕ) (inputs : ∀ᶠ n : ℕ in atTop, SelfRowInputs n (1/(100*Real.log n^k))) :
    OMA.Green4HeavyBootstrap.H1 := by
  refine ⟨k,?_⟩
  filter_upwards [inputs,eventually_ge_atTop 2] with n rows hn
  let δ : ℝ := 1/(100*Real.log n^k)
  have logpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hd : 0 < δ := by dsimp [δ]; positivity
  dsimp only
  intro S pf hs
  obtain ⟨t,s,ε,η,ht,he,he',hη,small,cut,pack,ol⟩ := rows S pf hs
  obtain ⟨T,i,J,ht',resid,fib⟩ := coarse_capture hn S ht (paper_pos_of_density hn hd S hs)
    he he' hη small cut pack ol
  have eqm : ambient T = ambient S := by
    rcases ht' with h | h
    · rw [h]
    · rw [h]
      exact orient_mass true S
  refine ⟨T,i,J,ht',resid,?_⟩
  intro j hj
  change (n:ℝ)*δ*ambient T*ambient T ≤ _
  rw [eqm]
  exact fib j hj

theorem shared_child_of_rows (k : ℕ) (inputs : ∀ᶠ n : ℕ in atTop, MixedRowInputs n (1/(100*Real.log n^k))) :
    OMA.Green4HeavyBootstrap.H2 := by
  refine ⟨k,?_⟩
  filter_upwards [inputs,eventually_ge_atTop 2] with n rows hn
  let δ : ℝ := 1/(100*Real.log n^k)
  have logpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hd : 0 < δ := by dsimp [δ]; positivity
  dsimp only
  intro A pf ha C sub hc
  obtain ⟨ta,sa,tc,sc,hta,htc,ka,kc,pa,pc,ol⟩ := rows A pf ha C sub hc
  have prod := shared_capture hn A C (paper_pos_of_density hn hd A ha)
    (paper_pos_of_density hn hd C (le_of_lt hc)) hta htc ka kc pa pc ol
  rcases prod with inv | ⟨i,J,eligible,cap,j,cell⟩
  · exact Or.inl inv
  · refine Or.inr ⟨i,J,eligible,cap,j,?_⟩
    change (n:ℝ)*δ*ambient C*ambient A ≤ _
    rw [show (n:ℝ)*δ*ambient C*ambient A = (n:ℝ)*δ*ambient A*ambient C by ring]
    exact cell

theorem registered_heavy_from_rows
    (self : ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, SelfRowInputs n (1/(100*Real.log n^k)))
    (mixed : ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, MixedRowInputs n (1/(100*Real.log n^k))) :
    OMA.R_Green4_large_green_4_R1_H2_R1.H1 := by
  obtain ⟨k,hk⟩ := self
  obtain ⟨l,hl⟩ := mixed
  exact OMA.Green4HeavyBootstrap.main (coarse_child_of_rows k hk) (shared_child_of_rows l hl)

end OMA.Green4Heavy
end

section
/- Transport of the three permutation fibres in Keevash–Lifshitz–Minzer,
Lemma 6.1 (arXiv:2205.15191), to the same point stabilizer. -/

namespace OMA.Green4Stability

variable {G X : Type*} [Group G] [MulAction G X]

def actionFibre (S : Set G) (i j : X) : Set G := {g | g ∈ S ∧ g • i = j}

/-- Pull the fibre from `a • x` to `b • x` back to the stabilizer of `x`. -/
def stabilizerFibre (S : Set G) (x : X) (a b : G) : Set (MulAction.stabilizer G x) :=
  {u | b * (u:G) * a⁻¹ ∈ S}

def stabilizerFibreEquiv (S : Set G) (x : X) (a b : G) :
    stabilizerFibre S x a b ≃ actionFibre S (a • x) (b • x) where
  toFun u := ⟨b*(u.val:G)*a⁻¹, u.property, by
    have fix : (u.val:G) • x = x := u.val.property
    simp only [mul_smul, inv_smul_smul, fix]⟩
  invFun g := ⟨⟨b⁻¹*g.val*a, by
    have hg : g.val • (a • x) = b • x := g.property.2
    change ((b⁻¹*g.val)*a) • x = x
    rw [mul_smul, mul_smul, hg, inv_smul_smul]⟩, by
    change b*(b⁻¹*g.val*a)*a⁻¹ ∈ S
    simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using g.property.1⟩
  left_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    change b⁻¹*(b*(u.val:G)*a⁻¹)*a = (u.val:G)
    simp [mul_assoc]
  right_inv g := by
    apply Subtype.ext
    change b*(b⁻¹*g.val*a)*a⁻¹ = g.val
    simp [mul_assoc]

theorem stabilizerFibre_ncard (S : Set G) (x : X) (a b : G) :
    (stabilizerFibre S x a b).ncard = (actionFibre S (a • x) (b • x)).ncard :=
  Set.ncard_congr' (stabilizerFibreEquiv S x a b)


end OMA.Green4Stability
end

section
/- Intersections of forward and inverse stars in the alternating group. -/

namespace OMA.Green4Stability

open Finset
open scoped Classical

private theorem uniform_fibre_card {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (x y : X) :
    Fintype.card X * {g : G | g • x = y}.ncard = Fintype.card G := by
  classical
  obtain ⟨b,hb⟩ := MulAction.exists_smul_eq G x y
  have h := stabilizerFibre_ncard (Set.univ : Set G) x (1:G) b
  have h' : Nat.card (MulAction.stabilizer G x) = {g : G | g • x = y}.ncard := by
    simpa [stabilizerFibre,actionFibre,hb] using h
  letI := Fintype.ofFinite (MulAction.orbit G x)
  letI := Fintype.ofFinite (MulAction.stabilizer G x)
  have orbit : Fintype.card (MulAction.orbit G x) = Fintype.card X := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, MulAction.orbit_eq_univ, Set.ncard_univ]
    exact Nat.card_eq_fintype_card
  simpa only [orbit, ← Nat.card_eq_fintype_card (α := MulAction.stabilizer G x), h'] using
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x

private def orderedPair {X : Type*} (x y : X) (h : x ≠ y) : Fin 2 ↪ X where
  toFun := ![x,y]
  inj' := by intro a b eq; fin_cases a <;> fin_cases b <;> simp_all

private theorem alt_pair_fibre {n : ℕ} (hn : 4 ≤ n) (x y i j : Fin n) (hxy : x ≠ y) :
    ({g : alternatingGroup (Fin n) | g.val x = i ∧ g.val y = j}.ncard:ℝ) ≤
      Fintype.card (alternatingGroup (Fin n))/((n:ℝ)*(n-1)) := by
  classical
  let G := alternatingGroup (Fin n)
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have denom : (0:ℝ) < (n:ℝ)*(n-1) := mul_pos (by linarith) (by linarith)
  by_cases hij : i=j
  · subst j
    have emp : {g : G | g.val x = i ∧ g.val y = i} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun g hg => hxy (g.val.injective (hg.1.trans hg.2.symm))
    change (({g : G | g.val x = i ∧ g.val y = i}).ncard:ℝ) ≤ _
    rw [emp, Set.ncard_empty, Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg _) denom.le
  have nc : Nat.card (Fin n) = n := by simp
  let : MulAction.IsMultiplyPretransitive G (Fin n) (Nat.card (Fin n)-2) :=
    alternatingGroup.isMultiplyPretransitive (Fin n)
  let : MulAction.IsMultiplyPretransitive G (Fin n) 2 :=
    MulAction.isMultiplyPretransitive_of_le (n:=Nat.card (Fin n)-2) (by rw [nc]; omega) (Nat.sub_le _ _)
  letI pairTrans : MulAction.IsPretransitive G (Fin 2 ↪ Fin n) := by
    constructor
    intro x y
    obtain ⟨g,hx,hy⟩ := (MulAction.is_two_pretransitive_iff (G:=G) (α:=Fin n)).mp
      (inferInstance : MulAction.IsMultiplyPretransitive G (Fin n) 2)
      (x.injective.ne (by decide : (0:Fin 2) ≠ 1))
      (y.injective.ne (by decide : (0:Fin 2) ≠ 1))
    refine ⟨g, Function.Embedding.ext (fun v => ?_)⟩
    fin_cases v
    · exact hx
    · exact hy
  let u := orderedPair x y hxy
  let v := orderedPair i j hij
  have inc : {g : G | g.val x=i ∧ g.val y=j} ⊆ {g : G | g • u = v} := by
    intro g hg
    apply Function.Embedding.ext
    intro a
    fin_cases a
    · exact hg.1
    · exact hg.2
  have c := @uniform_fibre_card G (Fin 2 ↪ Fin n) _ _ _ _ pairTrans u v
  have c' : (Fintype.card (Fin 2 ↪ Fin n):ℝ)*({g : G | g • u = v}.ncard:ℝ)=Fintype.card G := by
    exact_mod_cast c
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,Nat.cast_descFactorial_two] at c'
  apply (le_div_iff₀ denom).mpr
  rw [← c',mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Set.ncard_le_ncard inc) denom.le

theorem alt_single_fibre {n : ℕ} (hn : 4 ≤ n) (x y : Fin n) :
    ({g : alternatingGroup (Fin n) | g.val x = y}.ncard:ℝ) =
      Fintype.card (alternatingGroup (Fin n))/(n:ℝ) := by
  let := alternatingGroup.isPretransitive_of_three_le_card (Fin n) (by simpa using (show 3≤n by omega))
  have c := uniform_fibre_card (G:=alternatingGroup (Fin n)) x y
  rw [Fintype.card_fin] at c
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  apply (eq_div_iff hn'.ne').mpr
  rw [mul_comm]
  exact_mod_cast c

private theorem rectangle_bound {G X : Type*} [Finite G] [Fintype X] (I J : Set X)
    (F : X → X → Set G) (B : ℝ)
    (bound : ∀ i ∈ I, ∀ j ∈ J, ((F i j).ncard:ℝ) ≤ B) :
    ((⋃ i ∈ I.toFinset, ⋃ j ∈ J.toFinset, F i j).ncard:ℝ) ≤
      (I.ncard:ℝ)*(J.ncard:ℝ)*B := by
  have h := I.toFinset.set_ncard_biUnion_le (fun i => ⋃ j ∈ J.toFinset, F i j)
  have natbound := h.trans (sum_le_sum (fun i _ => J.toFinset.set_ncard_biUnion_le (F i)))
  calc
    _ ≤ ((∑ i ∈ I.toFinset, ∑ j ∈ J.toFinset, (F i j).ncard : ℕ):ℝ) := by exact_mod_cast natbound
    _ = ∑ i ∈ I.toFinset, ∑ j ∈ J.toFinset, ((F i j).ncard:ℝ) := by simp
    _ ≤ ∑ i ∈ I.toFinset, ∑ _j ∈ J.toFinset, B := sum_le_sum fun i hi =>
      sum_le_sum fun j hj => bound i (by simpa using hi) j (by simpa using hj)
    _ = _ := by simp [Set.ncard_eq_toFinset_card',mul_assoc]

private theorem ncard_real_cover {G : Type*} [Finite G] (A B C : Set G) (h : A ⊆ B ∪ C) :
    (A.ncard:ℝ) ≤ (B.ncard:ℝ)+(C.ncard:ℝ) := by
  exact_mod_cast (Set.ncard_le_ncard h).trans (Set.ncard_union_le B C)

/-- Two distinct forward centers determine a uniform ordered pair of distinct images. -/
theorem forward_star_le_outside_add {n : ℕ} (hn : 4 ≤ n)
    (A : Set (alternatingGroup (Fin n))) (x y : Fin n) (hxy : x ≠ y) (I J : Set (Fin n)) :
    ({g ∈ A | g.val y ∈ J}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n)) ≤
      ({g ∈ A | g.val x ∉ I}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n)) +
      (I.ncard:ℝ)*(J.ncard:ℝ)/((n:ℝ)*(n-1)) := by
  let G := alternatingGroup (Fin n)
  let D : ℝ := Fintype.card G
  let O : Set G := {g ∈ A | g.val x ∉ I}
  let M : Set G := {g ∈ A | g.val y ∈ J}
  let F (i j : Fin n) : Set G := {g | g.val x=i ∧ g.val y=j}
  let U := ⋃ i ∈ I.toFinset, ⋃ j ∈ J.toFinset, F i j
  have inc : M ⊆ O ∪ U := by
    intro g hg
    by_cases h : g.val x ∈ I
    · right
      exact Set.mem_iUnion.mpr ⟨g.val x, Set.mem_iUnion.mpr ⟨by simpa using h,
        Set.mem_iUnion.mpr ⟨g.val y, Set.mem_iUnion.mpr ⟨by simpa using hg.2, rfl, rfl⟩⟩⟩⟩
    · exact Or.inl ⟨hg.1,h⟩
  have cover := ncard_real_cover M O U inc
  have rect := rectangle_bound I J F (D/((n:ℝ)*(n-1))) (fun i _ j _ => alt_pair_fibre hn x y i j hxy)
  have hD : 0<D := by dsimp [D]; exact_mod_cast Fintype.card_pos (α:=G)
  change (M.ncard:ℝ)/D ≤ (O.ncard:ℝ)/D+_
  calc
    _ ≤ ((O.ncard:ℝ) + (I.ncard:ℝ)*(J.ncard:ℝ)*(D/((n:ℝ)*(n-1))))/D := by
      apply div_le_div_of_nonneg_right _ hD.le
      exact cover.trans (add_le_add le_rfl rect)
    _ = _ := by rw [add_div]; congr 1; field_simp

/-- A forward and a backward star match two distinct source coordinates, except for the
single fibre where the first source maps to the inverse-star center. -/
theorem inverse_star_le_outside_add {n : ℕ} (hn : 4 ≤ n)
    (A : Set (alternatingGroup (Fin n))) (x y : Fin n) (I J : Set (Fin n)) :
    ({g ∈ A | g.val.symm y ∈ J}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n)) ≤
      ({g ∈ A | g.val x ∉ I}.ncard:ℝ)/Fintype.card (alternatingGroup (Fin n)) +
      (I.ncard:ℝ)*(J.ncard:ℝ)/((n:ℝ)*(n-1)) + 1/(n:ℝ) := by
  let G := alternatingGroup (Fin n)
  let D : ℝ := Fintype.card G
  let O : Set G := {g ∈ A | g.val x ∉ I}
  let M : Set G := {g ∈ A | g.val.symm y ∈ J}
  let V : Set G := {g | g.val x=y}
  let F (i j : Fin n) : Set G := {g | x≠j ∧ g.val x=i ∧ g.val j=y}
  let U := ⋃ i ∈ I.toFinset, ⋃ j ∈ J.toFinset, F i j
  have inc : M ⊆ (O ∪ U) ∪ V := by
    intro g hg
    by_cases h : g.val x ∈ I
    · by_cases hit : x=g.val.symm y
      · exact Or.inr ((congrArg g.val hit).trans (g.val.apply_symm_apply y))
      · left; right
        exact Set.mem_iUnion.mpr ⟨g.val x, Set.mem_iUnion.mpr ⟨by simpa using h,
          Set.mem_iUnion.mpr ⟨g.val.symm y, Set.mem_iUnion.mpr ⟨by simpa using hg.2,
            hit,rfl,g.val.apply_symm_apply y⟩⟩⟩⟩
    · exact Or.inl (Or.inl ⟨hg.1,h⟩)
  have hD : 0<D := by dsimp [D]; exact_mod_cast Fintype.card_pos (α:=G)
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have rect := rectangle_bound I J F (D/((n:ℝ)*(n-1))) (by
    intro i _ j _
    by_cases hj : x=j
    · have emp : F i j = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun g hg => hg.1 hj
      rw [emp,Set.ncard_empty,Nat.cast_zero]
      exact div_nonneg hD.le (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    · have incl : F i j ⊆ {g : G | g.val x=i ∧ g.val j=y} := fun _ hg => hg.2
      exact (show ((F i j).ncard:ℝ) ≤ _ by exact_mod_cast Set.ncard_le_ncard incl).trans
        (alt_pair_fibre hn x j i y hj))
  have cover := ncard_real_cover M (O ∪ U) V inc
  have coverOU := ncard_real_cover (O ∪ U) O U (fun _ hg => hg)
  have single : (V.ncard:ℝ)=D/n := alt_single_fibre hn x y
  change (M.ncard:ℝ)/D ≤ (O.ncard:ℝ)/D+_+_
  calc
    _ ≤ (((O.ncard:ℝ) + (I.ncard:ℝ)*(J.ncard:ℝ)*(D/((n:ℝ)*(n-1))))+D/n)/D := by
      apply div_le_div_of_nonneg_right _ hD.le
      exact cover.trans (add_le_add (coverOU.trans (add_le_add le_rfl rect)) single.le)
    _ = _ := by rw [add_div,add_div]; congr 1 <;> field_simp

end OMA.Green4Stability
end

section
/- The pruning step in Keevash, Lifshitz and Minzer, Proposition 5.1.
See https://doi.org/10.1007/s00222-024-01273-1, Section 5.10.
The density normalization below uses the alternating group as the ambient space. -/

namespace OMA.Green4Stability

namespace StarPruning

variable {n : ℕ}

noncomputable def mass (A : Set (alternatingGroup (Fin n))) : ℝ :=
  (A.ncard : ℝ) / Fintype.card (alternatingGroup (Fin n))

/-- `false` selects the usual image at the centre, `true` the inverse image. -/
def position (d : Bool) (g : alternatingGroup (Fin n)) (x : Fin n) : Fin n :=
  if d then (g⁻¹).val x else g.val x

def star (d : Bool) (x : Fin n) (I : Set (Fin n)) : Set (alternatingGroup (Fin n)) :=
  {g | position d g x ∈ I}


end StarPruning
end OMA.Green4Stability
end

section
/- An integer-free second-moment argument for the star-packing estimate
in Keevash, Lifshitz and Minzer, Lemma 5.6 (arXiv:2205.15191). -/

namespace OMA.Green4Packing

open Finset
open scoped Classical

noncomputable def measure {Ω : Type*} (N : ℝ) (A : Set Ω) : ℝ := A.ncard / N

private theorem sum_flag {Ω : Type*} [Fintype Ω] (E A : Set Ω) :
    (∑ x ∈ E.toFinset, if x ∈ A then (1:ℝ) else 0) = (E ∩ A).ncard := by
  rw [sum_boole, Set.ncard_eq_toFinset_card']
  congr 2
  ext x
  simp

theorem incidence_second_moment {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (N : ℝ) (hN : 0 < N) (E : Set Ω) (A : ι → Set Ω) (B : ℝ) (hB : 0 ≤ B)
    (overlap : ∀ i j, i ≠ j → measure N (A i ∩ A j) ≤ B) :
    (∑ i, measure N (E ∩ A i))^2 ≤
      measure N E * ((∑ i, measure N (E ∩ A i)) + (Fintype.card ι:ℝ)^2 * B) := by
  let v (i : ι) (x : Ω) : ℝ := if x ∈ A i then 1 else 0
  let w (x : Ω) : ℝ := ∑ i, v i x
  have first : ∑ x ∈ E.toFinset, w x = ∑ i, ((E ∩ A i).ncard:ℝ) := by
    dsimp [w]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_flag _ _
  have cross (i j : ι) : (∑ x ∈ E.toFinset, v i x*v j x) =
      ((E ∩ (A i ∩ A j)).ncard:ℝ) := by
    rw [← sum_flag]
    apply sum_congr rfl
    intro x hx
    by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [v,hi,hj]
  have bound (i j : ι) : (∑ x ∈ E.toFinset, v i x * v j x) ≤
      (if i=j then ((E ∩ A i).ncard:ℝ) else 0) + B*N := by
    rw [cross]
    by_cases h : i=j
    · subst j
      simpa using mul_nonneg hB hN.le
    · simp only [if_neg h,zero_add]
      exact (show ((E ∩ (A i ∩ A j)).ncard:ℝ) ≤ (A i ∩ A j).ncard by
        exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right).trans
        ((div_le_iff₀ hN).mp (overlap i j h))
  have second : ∑ x ∈ E.toFinset, w x^2 ≤
      (∑ i, ((E ∩ A i).ncard:ℝ)) + (Fintype.card ι:ℝ)^2*(B*N) := calc
    _ = ∑ i, ∑ j, ∑ x ∈ E.toFinset, v i x * v j x := by
      simp_rw [w, sq, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ i, ∑ j, ((if i=j then ((E ∩ A i).ncard:ℝ) else 0) + B*N) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => bound i j
    _ = _ := by simp [sum_add_distrib, sq, mul_assoc]
  have sqle := (sq_sum_le_card_mul_sum_sq (s:=E.toFinset) (f:=w)).trans
    (mul_le_mul_of_nonneg_left second (Nat.cast_nonneg _))
  rw [first, ← Set.ncard_eq_toFinset_card'] at sqle
  simp only [measure, ← sum_div]
  field_simp [hN.ne']
  nlinarith only [sqle]

/-- If each member captures a fraction δ of E and the two-way overlaps are
small, the sum of the captured masses differs from the mass of E by at
most 2 B / δ². No divisibility of 2/δ is required. -/
theorem heavy_family_packing {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (N : ℝ) (hN : 0 < N) (E : Set Ω) (A : ι → Set Ω) {δ B : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B) (small : 2*B ≤ δ^2 * measure N E)
    (heavy : ∀ i, δ * measure N E ≤ measure N (E ∩ A i))
    (overlap : ∀ i j, i ≠ j → measure N (A i ∩ A j) ≤ B) :
    ∑ i, measure N (E ∩ A i) ≤ measure N E + 2*B/δ^2 := by
  let S := ∑ i, measure N (E ∩ A i)
  let a := measure N E
  let k : ℝ := Fintype.card ι
  have hS : 0 ≤ S := sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) hN.le
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hN.le
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have count : k*(δ*a) ≤ S := by simpa [S,a,k] using sum_le_sum (s:=univ) (fun i _ => heavy i)
  have moments : S^2 ≤ a*(S + k^2*B) := incidence_second_moment N hN E A B hB overlap
  change 2*B ≤ δ^2*a at small
  change S ≤ a + 2*B/δ^2
  by_cases ha0 : a=0
  · rw [ha0,zero_mul] at moments
    have : S=0 := by nlinarith
    rw [this,ha0,zero_add]
    positivity
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have count_sq : (k*(δ*a))^2 ≤ S^2 := by gcongr
  have scaled := mul_le_mul_of_nonneg_right moments (by positivity : 0 ≤ δ^2*a)
  have size := mul_le_mul_of_nonneg_right count_sq hB
  have ratio : S^2*(δ^2*a-B) ≤ S*(δ^2*a^2) := by nlinarith only [scaled,size]
  by_cases hS0 : S=0
  · rw [hS0]; positivity
  have hS' : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
  have lin : S*(δ^2*a-B) ≤ δ^2*a^2 := by
    apply le_of_mul_le_mul_left ?_ hS'
    nlinarith only [ratio]
  have pos : 0 < δ^2*a-B := by nlinarith [mul_pos (sq_pos_of_pos hδ) ha']
  apply le_of_mul_le_mul_right ?_ pos
  apply lin.trans
  field_simp [hδ.ne']
  nlinarith only [mul_nonneg hB (sub_nonneg.mpr small)]


end OMA.Green4Packing
end

section
/- Uniform masses and pair-overlap estimates for alternating-group image and inverse-image stars. -/

namespace OMA.Green4Packing

open Finset OMA.Green4Stability OMA.Green4Stability.StarPruning
open scoped Classical

private theorem sum_indicator {Ω : Type*} [Fintype Ω] (S : Set Ω) :
    (∑ x, if x ∈ S then (1:ℝ) else 0) = S.ncard := by
  rw [sum_boole,Set.ncard_eq_toFinset_card']
  congr 2
  ext x
  simp

private theorem inv_mass {n : ℕ} (S : Set (alternatingGroup (Fin n))) :
    mass ((·⁻¹) ⁻¹' S) = mass S := by
  unfold mass
  rw [Set.ncard_preimage_of_injective_subset_range inv_injective
    (by simp [inv_surjective.range_eq])]

theorem star_mass {n : ℕ} (hn : 4 ≤ n) (d : Bool) (x : Fin n) (I : Set (Fin n)) :
    mass (star d x I) = (I.ncard:ℝ) / n := by
  have fwd : mass (star false x I) = (I.ncard:ℝ)/n := by
    have row (g : alternatingGroup (Fin n)) :
        (∑ j ∈ I.toFinset, if g.val x = j then (1:ℝ) else 0) =
        if g ∈ star false x I then 1 else 0 := by simp [StarPruning.star,position]
    have count : ((star false x I).ncard:ℝ) =
        (I.ncard:ℝ) * (Fintype.card (alternatingGroup (Fin n)) / (n:ℝ)) := calc
      _ = ∑ g : alternatingGroup (Fin n), ∑ j ∈ I.toFinset, if g.val x=j then (1:ℝ) else 0 := by
        rw [← sum_indicator]; simp_rw [row]
      _ = ∑ j ∈ I.toFinset, ∑ g : alternatingGroup (Fin n), if g.val x=j then (1:ℝ) else 0 := sum_comm
      _ = ∑ _j ∈ I.toFinset, (Fintype.card (alternatingGroup (Fin n)) / (n:ℝ)) := by
        apply sum_congr rfl
        intro j hj
        calc
          _ = ∑ g : alternatingGroup (Fin n), @ite ℝ (g ∈ {h : alternatingGroup (Fin n) | h.val x=j})
              (Classical.propDecidable _) 1 0 := by
            apply sum_congr rfl
            intro g hg
            by_cases h : g.val x = j <;> simp [h]
          _ = _ := (sum_indicator {g : alternatingGroup (Fin n) | g.val x=j}).trans (alt_single_fibre hn x j)
      _ = _ := by simp [Set.ncard_eq_toFinset_card']
    unfold mass; rw [count]
    have hG : (Fintype.card (alternatingGroup (Fin n)):ℝ) ≠ 0 := by positivity
    change _ / (Fintype.card (alternatingGroup (Fin n)):ℝ) = _
    field_simp
  cases d
  · exact fwd
  · exact (inv_mass (star false x I)).trans fwd

private theorem overlap_forward {n : ℕ} (hn : 4 ≤ n) (x y : Fin n) (I J : Set (Fin n))
    (hxy : x ≠ y) :
    mass (star false x I ∩ star false y J) ≤ (I.ncard:ℝ)*J.ncard/((n:ℝ)*(n-1)) := by
  have h := forward_star_le_outside_add hn (star false x I) x y hxy I J
  have empty : {g ∈ star false x I | g.val x ∉ I} = ∅ := by ext g; simp [StarPruning.star,position]
  rw [empty,Set.ncard_empty,Nat.cast_zero,zero_div,zero_add] at h
  exact h

private theorem overlap_mixed {n : ℕ} (hn : 4 ≤ n) (x y : Fin n) (I J : Set (Fin n)) :
    mass (star false x I ∩ star true y J) ≤ (I.ncard:ℝ)*J.ncard/((n:ℝ)*(n-1)) + 1/n := by
  have h := inverse_star_le_outside_add hn (star false x I) x y I J
  have empty : {g ∈ star false x I | g.val x ∉ I} = ∅ := by ext g; simp [StarPruning.star,position]
  rw [empty,Set.ncard_empty,Nat.cast_zero,zero_div,zero_add] at h
  exact h

theorem oriented_star_overlap {n : ℕ} (hn : 4 ≤ n) (d e : Bool) (x y : Fin n)
    (I J : Set (Fin n)) (distinct : d = e → x ≠ y) :
    mass (star d x I ∩ star e y J) ≤ (I.ncard:ℝ)*J.ncard/((n:ℝ)*(n-1)) + 1/n := by
  cases d <;> cases e
  · exact (overlap_forward hn x y I J (distinct rfl)).trans (le_add_of_nonneg_right (by positivity))
  · exact overlap_mixed hn x y I J
  · rw [Set.inter_comm,mul_comm (I.ncard:ℝ)]
    exact overlap_mixed hn y x J I
  · exact (inv_mass (star false x I ∩ star false y J)).le.trans
      ((overlap_forward hn x y I J (distinct rfl)).trans (le_add_of_nonneg_right (by positivity)))


end OMA.Green4Packing
end

section
/- KLM Lemma 5.6 for a family with at most one associated star per orientation
and center, with all densities relative to the alternating group. -/

namespace OMA.Green4Packing

open Finset OMA.Green4Stability.StarPruning
open scoped Classical

theorem associated_star_packing {ι : Type*} [Fintype ι] {n : ℕ} (hn : 5 ≤ n)
    (E : Set (alternatingGroup (Fin n))) (d : ι → Bool) (x : ι → Fin n)
    (I : ι → Set (Fin n)) (centers : Function.Injective (fun i => (d i,x i)))
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε)
    (rich : ∀ i, δ * mass E ≤ mass (E ∩ star (d i) (x i) (I i)))
    (dense : ∀ i, ε / 2 * mass (star (d i) (x i) (I i)) ≤ mass (E ∩ star (d i) (x i) (I i)))
    (lo : 100 / (δ^2 * n) ≤ mass E) (hi : mass E ≤ δ^2*ε^2 / 100) :
    ∑ i, mass (E ∩ star (d i) (x i) (I i)) ≤
      mass E + 10*(mass E)^2/(δ^2*ε^2) + 2/(δ^2*n) := by
  let a := mass E
  let N : ℝ := Fintype.card (alternatingGroup (Fin n))
  let B := 5*a^2/ε^2 + 1/n
  have hN : 0 < N := by dsimp [N]; positivity
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have ha : 0 ≤ a := by dsimp [a,mass]; positivity
  have size (i : ι) : ((I i).ncard:ℝ) / n ≤ 2*a/ε := by
    have cap := dense i
    rw [star_mass (by omega)] at cap
    have sub : mass (E ∩ star (d i) (x i) (I i)) ≤ a :=
      div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left) hN.le
    apply (le_div_iff₀ he).mpr
    linarith only [cap.trans sub]
  have ratio : (n:ℝ)/(n-1) ≤ 5/4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have overlap (i j : ι) (hne : i ≠ j) :
      mass (star (d i) (x i) (I i) ∩ star (d j) (x j) (I j)) ≤ B := by
    have distinct (h : d i = d j) (hh : x i = x j) : False :=
      hne (centers (Prod.ext h hh))
    apply (oriented_star_overlap (by omega) _ _ _ _ _ _ distinct).trans
    change _ ≤ 5*a^2/ε^2 + 1/n
    refine add_le_add ?_ le_rfl
    calc
      _ = ((n:ℝ)/(n-1)) * (((I i).ncard:ℝ)/n) * (((I j).ncard:ℝ)/n) := by
        field_simp
      _ ≤ (5/4) * (2*a/ε) * (2*a/ε) := by
        exact mul_le_mul (mul_le_mul ratio (size i) (by positivity) (by norm_num))
          (size j) (by positivity) (by positivity)
      _ = _ := by ring
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have l := (div_le_iff₀ (mul_pos (sq_pos_of_pos hd) hn₀)).mp lo
  change 100 ≤ a*(δ^2*n) at l
  change a ≤ δ^2*ε^2 / 100 at hi
  have upper : 10*a^2/ε^2 ≤ δ^2*a/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos he)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hi ha]
  have lower : 2/(n:ℝ) ≤ δ^2*a/2 := by
    apply (div_le_iff₀ hn₀).mpr
    nlinarith only [l]
  have small : 2*B ≤ δ^2*a := calc
    _ = 10*a^2/ε^2 + 2/n := by dsimp [B]; ring
    _ ≤ δ^2*a/2 + δ^2*a/2 := add_le_add upper lower
    _ = _ := by ring
  have packing := heavy_family_packing N hN E (fun i => star (d i) (x i) (I i)) hd hB small rich overlap
  change _ ≤ a + 2*B/δ^2 at packing
  apply packing.trans_eq
  dsimp [B,a]
  ring


/-- A relative error version, useful for the star-structure matrix bound of
KLM Lemma 5.7. Any nonnegative coefficient row sum divided by n−1 is
admissible when it is at most the measure captured by its associated star. -/
theorem associated_weight_sum {ι : Type*} [Fintype ι] {n : ℕ} (hn : 5 ≤ n)
    (E : Set (alternatingGroup (Fin n))) (d : ι → Bool) (x : ι → Fin n)
    (I : ι → Set (Fin n)) (centers : Function.Injective (fun i => (d i,x i)))
    {δ ε : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < ε)
    (rich : ∀ i, δ * mass E ≤ mass (E ∩ star (d i) (x i) (I i)))
    (dense : ∀ i, ε / 2 * mass (star (d i) (x i) (I i)) ≤ mass (E ∩ star (d i) (x i) (I i)))
    (lo : 100 ≤ δ^3 * n * mass E) (hi : 100 * mass E ≤ δ^3*ε^2)
    (w : ι → ℝ) (dom : ∀ i, w i ≤ mass (E ∩ star (d i) (x i) (I i))) :
    ∑ i, w i ≤ (1+δ)*mass E := by
  let a := mass E
  have ha : 0 ≤ a := by dsimp [a,mass]; positivity
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change 100 ≤ δ^3 * n * a at lo
  change 100*a ≤ δ^3*ε^2 at hi
  have dec : δ^3 ≤ δ^2 := by nlinarith only [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hd')]
  have lower : 100/(δ^2*n) ≤ a := (div_le_iff₀ (by positivity)).mpr (by
    nlinarith only [lo,mul_le_mul_of_nonneg_right dec (mul_nonneg hn₀.le ha)])
  have upper : a ≤ δ^2*ε^2/100 := by
    linarith only [hi,mul_le_mul_of_nonneg_right dec (sq_nonneg ε)]
  have errorA : 10*a^2/(δ^2*ε^2) ≤ δ*a/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hi ha, sq_nonneg a]
  have errorB : 2/(δ^2*n) ≤ δ*a/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [lo]
  have total := associated_star_packing hn E d x I centers hd he rich dense lower upper
  apply (sum_le_sum (s:=univ) fun i _ => dom i).trans (total.trans ?_)
  change a + 10*a^2/(δ^2*ε^2) + 2/(δ^2*n) ≤ (1+δ)*a
  linarith only [errorA,errorB]


end OMA.Green4Packing
end

section
/- KLM Lemma 5.7 for the actual retained coefficient rows of both orientations. -/

open Finset OMA.Green4Pair OMA.Green4Packing OMA.Green4Stability.StarPruning
open scoped Classical

namespace OMA.Green4Heavy

private theorem mass_eq_twice {n : ℕ} (hn : 2 ≤ n) (A : Set (alternatingGroup (Fin n))) :
    mass A = 2*paperMass A := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hc : 2*Fintype.card (alternatingGroup (Fin n)) = n.factorial := by
    simpa only [← Nat.card_eq_fintype_card,Nat.card_perm,Nat.card_fin] using
      two_mul_nat_card_alternatingGroup (α:=Fin n)
  have hcr : (2:ℝ)*Fintype.card (alternatingGroup (Fin n)) = n.factorial := by exact_mod_cast hc
  unfold mass paperMass
  rw [← hcr]
  ring

theorem retained_row_mass_bound {n : ℕ} (hn : 5 ≤ n) (A : Set (alternatingGroup (Fin n)))
    {δ t s : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (ht : 0 < t)
    (hs : δ*(n*paperMass A) ≤ s)
    (large : 50 ≤ δ^3*n*paperMass A) (sparse : 50*paperMass A ≤ δ^3*t^2) :
    ∑ i, (retainedRow A t s false i + retainedRow A t s true i) ≤
      (1+δ)*((n:ℝ)*paperMass A) := by
  classical
  let a := paperMass A
  let K := {q : Bool × Fin n // s < strongRows A t q.1 q.2}
  let b (q : K) := q.1.1
  let x (q : K) := q.1.2
  let J (q : K) := associatedTargets A t (b q) (x q)
  let S (q : K) := star (b q) (x q) ((J q : Finset _) : Set (Fin n))
  let row (q : K) := strongRows A t (b q) (x q)
  let w (q : K) := 2*row q / ((n:ℝ)-1)
  have ha : 0 ≤ a := by dsimp [a,paperMass]; positivity
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : (0:ℝ) < n-1 := by linarith
  have norm (U : Set (alternatingGroup (Fin n))) := mass_eq_twice (by omega : 2 ≤ n) U
  have star_eq (q : K) : {g ∈ A | starImage (b q) (x q) g ∈ J q} = A ∩ S q := by
    ext g
    cases word : b q <;> simp [S,starImage,OMA.Green4Stability.StarPruning.star,position,word]
  have dom (q : K) : w q ≤ mass (A ∩ S q) := by
    dsimp only [w,row]
    rw [norm,strongRows_as_marginals,star_coefficient_mass (by omega),star_eq]
    apply (div_le_iff₀ hn1).mpr
    have : 0 ≤ ((J q).card:ℝ)/n*a := by positivity
    change 2*(((n:ℝ)-1)*(paperMass (A ∩ S q) - ((J q).card:ℝ)/n*a)) ≤ _
    nlinarith only [mul_nonneg hn1.le this]
  have rich (q : K) : δ*mass A ≤ mass (A ∩ S q) := by
    apply le_trans _ (dom q)
    rw [norm]
    apply (le_div_iff₀ hn1).mpr
    have hq : s < row q := q.2
    change δ*((n:ℝ)*a) ≤ s at hs
    change δ*(2*a)*((n:ℝ)-1) ≤ 2*row q
    nlinarith only [hs,hq,mul_nonneg hd.le ha]
  have dense (q : K) : (2*t)/2 * mass (S q) ≤ mass (A ∩ S q) := by
    apply le_trans _ (dom q)
    have threshold : (J q).card*t ≤ row q := by
      change _ ≤ strongRows A t (b q) (x q)
      rw [strongRows_as_marginals]
      exact (by simpa [J] using (sum_le_sum (s:=J q) (f:=fun _ => t)
        (g:=fun j => marginalCoefficient A (starImage (b q) (x q)) j)
        fun j hj => (mem_filter.mp hj).2))
    rw [show mass (S q) = (↑(J q).card : ℝ)/n by
      simpa only [S,Set.ncard_coe_finset] using star_mass (by omega) (b q) (x q) (↑(J q))]
    apply (le_div_iff₀ hn1).mpr
    apply (le_of_mul_le_mul_right ?_ hn0)
    have hn1' : 0 ≤ (J q).card*t := mul_nonneg (Nat.cast_nonneg _) ht.le
    have scaled := mul_le_mul_of_nonneg_right threshold hn0.le
    field_simp
    nlinarith only [scaled,hn1',mul_nonneg hn1' hn0.le]
  have injs : Function.Injective (fun q : K => (b q,x q)) := fun _ _ h => Subtype.ext h
  have lo : 100 ≤ δ^3*n*mass A := by rw [norm]; linarith only [large]
  have hi : 100*mass A ≤ δ^3*(2*t)^2 := by rw [norm]; nlinarith only [sparse]
  have pack := associated_weight_sum hn A b x (fun q => (↑(J q) : Set (Fin n))) injs
    hd hd' (mul_pos (by norm_num) ht) rich dense lo hi w dom
  have rowSum : (∑ q : K, row q) = ∑ i, (retainedRow A t s false i + retainedRow A t s true i) := by
    change (∑ q : {q : Bool × Fin n // s < strongRows A t q.1 q.2},
      strongRows A t q.val.1 q.val.2) = _
    rw [← sum_toFinset_eq_subtype (fun q : Bool × Fin n => s < strongRows A t q.1 q.2)
      (fun q => strongRows A t q.1 q.2), Set.toFinset_ofPred, sum_filter,Fintype.sum_prod_type]
    simp only [retainedRow, Fintype.sum_bool, sum_add_distrib]
    ring
  rw [norm] at pack
  have scaled : 2*(∑ q : K, row q) / ((n:ℝ)-1) ≤ (1+δ)*(2*a) := by
    simpa only [w,← sum_div,← mul_sum] using pack
  rw [← rowSum]
  nlinarith only [(div_le_iff₀ hn1).mp scaled,mul_nonneg (by linarith : 0 ≤ 1+δ) ha]


end OMA.Green4Heavy
end

section
/- Pure overlap estimates and scalar threshold conditions suffice for
the registered heavy-star branch; keep the two cardinality packing facts
out of the hypotheses by using the alternating-group intersection counts. -/

open Filter Finset Green4 OMA.Green4Pair

namespace OMA.Green4Heavy

def PackedAt {n : ℕ} (A : Set (alternatingGroup (Fin n))) (t s d : ℝ) : Prop :=
  0 < d ∧ d ≤ 1 ∧ 0 < t ∧ d*((n:ℝ)*paperMass A) ≤ s ∧
    50 ≤ d^3*n*paperMass A ∧ 50*paperMass A ≤ d^3*t^2

theorem rowPacking_of_scalar {n : ℕ} (hn : 5 ≤ n) (A : Set (alternatingGroup (Fin n)))
    {t s d : ℝ} (h : PackedAt A t s d) : RowPacking A t s := by
  obtain ⟨hd,hd',ht,hs,large,sparse⟩ := h
  apply (retained_row_mass_bound hn A hd hd' ht hs large sparse).trans
  apply mul_le_mul_of_nonneg_right (by linarith only [hd'])
  unfold paperMass
  positivity

def SelfOverlapInputs (n : ℕ) (δ : ℝ) : Prop :=
  ∀ A : Set (alternatingGroup (Fin n)), ProdFree A → (n:ℝ)^(-(2:ℝ)/3)/δ^2 ≤ ambient A →
    ∃ t s ε d : ℝ, PackedAt A t s d ∧ 0 ≤ ε ∧ ε ≤ 1 ∧ 2*ε+3*d+4/n ≤ 1/200 ∧
      (n:ℝ)*δ*ambient A*ambient A ≤ 2*t ∧
      (1-ε)*(((n:ℝ)-1)*paperMass A)^2 ≤ ∑ i,
        (retainedRow A t s false i ^ 2 + retainedRow A t s true i ^ 2 +
          retainedRow A t s false i * retainedRow A t s true i)

def MixedOverlapInputs (n : ℕ) (δ : ℝ) : Prop :=
  ∀ A : Set (alternatingGroup (Fin n)), ProdFree A → (n:ℝ)^(-(2:ℝ)/3)/δ^2 ≤ ambient A →
    ∀ C ⊆ A, (n:ℝ)^(-(2:ℝ)/3)/δ^2 < ambient C →
      ∃ ta sa da tc sc dc : ℝ, PackedAt A ta sa da ∧ PackedAt C tc sc dc ∧
        (n:ℝ)*δ*ambient A*ambient C ≤ 2*ta ∧ (n:ℝ)*δ*ambient A*ambient C ≤ 2*tc ∧
        TripleOverlap A C ta sa tc sc

theorem self_of_packed_overlap {n : ℕ} (hn : 5 ≤ n) {δ : ℝ} (h : SelfOverlapInputs n δ) :
    SelfRowInputs n δ := by
  intro A pf ha
  obtain ⟨t,s,ε,d,⟨hd,hd',ht,hs,large,sparse⟩,he,he',small,k,ol⟩ := h A pf ha
  exact ⟨t,s,ε,d,ht.le,he,he',hd.le,small,k,retained_row_mass_bound hn A hd hd' ht hs large sparse,ol⟩

theorem mixed_of_packed_overlap {n : ℕ} (hn : 5 ≤ n) {δ : ℝ} (h : MixedOverlapInputs n δ) :
    MixedRowInputs n δ := by
  intro A pf ha C sub hc
  obtain ⟨ta,sa,da,tc,sc,dc,pa,pc,ka,kc,ol⟩ := h A pf ha C sub hc
  exact ⟨ta,sa,tc,sc,pa.2.2.1.le,pc.2.2.1.le,ka,kc,
    rowPacking_of_scalar hn A pa,rowPacking_of_scalar hn C pc,ol⟩

theorem registered_heavy_from_overlaps
    (self : ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, SelfOverlapInputs n (1/(100*Real.log n^k)))
    (mixed : ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, MixedOverlapInputs n (1/(100*Real.log n^k))) :
    OMA.R_Green4_large_green_4_R1_H2_R1.H1 := by
  obtain ⟨k,hk⟩ := self
  obtain ⟨l,hl⟩ := mixed
  apply registered_heavy_from_rows
  · exact ⟨k,(hk.and (eventually_ge_atTop 5)).mono fun _ h => self_of_packed_overlap h.2 h.1⟩
  · exact ⟨l,(hl.and (eventually_ge_atTop 5)).mono fun _ h => mixed_of_packed_overlap h.2 h.1⟩

end OMA.Green4Heavy
end

section
/- Numerical hypotheses for the KLM star parameters when all three sets
have ordinary density at least n^(-2/3)/q². Their symmetric-group masses
therefore exceed r=n^(-2/3)/(2q²). -/

open Filter Asymptotics
namespace OMA.Green4Heavy

def RowBudget (N d a b c : ℝ) : Prop :=
  0 < a ∧ 50 ≤ d^3*N*a ∧ 50*a ≤ d^3*(N*d*a*min b c)^2 ∧
    a ≤ N*d*a*min b c ∧ Real.log (1/a) ≤ Real.log N

theorem budgets_from_common_floor {N d r : ℝ} (hN : 0 < N) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hd₅₀ : 50*d ≤ 8) (hr : 0 < r) (hrow : 50 ≤ d^3*N*r)
    (hcube : N^2*d^6*r^3 = 8) {a b c : ℝ} (ha : r ≤ a) (hb : r ≤ b) (hc : r ≤ c) :
    RowBudget N d a b c ∧ RowBudget N d b c a ∧ RowBudget N d c a b ∧
      1 ≤ N^2*d^4*a*b*c := by
  have loc : 50 ≤ N^2*d^5*r^3 := by
    apply le_of_mul_le_mul_left ?_ hd
    nlinarith only [hd₅₀,hcube]
  have row {a b c : ℝ} (ha : r ≤ a) (hb : r ≤ b) (hc : r ≤ c) : RowBudget N d a b c := by
    have hn : 0 < a := hr.trans_le ha
    have hmin := le_min hb hc
    have growth : d^3 ≤ d := by
      simpa only [pow_one] using (pow_le_pow_of_le_one hd.le hd₁ (by decide : 1 ≤ 3))
    have size : 1 ≤ N*d*r := by
      nlinarith only [hrow,mul_le_mul_of_nonneg_right growth (mul_nonneg hN.le hr.le)]
    have size' : 1 ≤ N*r := by
      nlinarith only [size,mul_le_mul_of_nonneg_right hd₁ (mul_nonneg hN.le hr.le)]
    have scale : 50 ≤ N^2*d^5*(a*(min b c)^2) := calc
      _ ≤ N^2*d^5*r^3 := loc
      _ = (N^2*d^5)*(r*r^2) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul ha (by gcongr) (sq_nonneg _) hn.le
    refine ⟨hn,hrow.trans (mul_le_mul_of_nonneg_left ha (by positivity)), ?_, ?_, ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_right scale hn.le]
    · have h := size.trans (mul_le_mul_of_nonneg_left hmin (mul_nonneg hN.le hd.le))
      nlinarith only [mul_le_mul_of_nonneg_right h hn.le]
    · apply Real.log_le_log (by positivity)
      apply (div_le_iff₀ hn).mpr
      nlinarith only [size',mul_le_mul_of_nonneg_left ha hN.le]
  refine ⟨row ha hb hc,row hb hc ha,row hc ha hb,?_⟩
  have power : d^6 ≤ d^4 := pow_le_pow_of_le_one hd.le hd₁ (by decide)
  have prod : r*r*r ≤ a*b*c :=
    mul_le_mul (mul_le_mul ha hb hr.le (hr.trans_le ha).le) hc hr.le
      (mul_nonneg (hr.trans_le ha).le (hr.trans_le hb).le)
  have bound : N^2*d^6*(r*r*r) ≤ N^2*d^4*(a*b*c) :=
    mul_le_mul (mul_le_mul_of_nonneg_left power (sq_nonneg N)) prod (by positivity) (by positivity)
  nlinarith only [hcube,bound]

/-- The logarithmic scale used in the Green4 residual bootstrap makes all
three per-set matrix budgets and the joint high-degree error budget hold. -/
theorem eventual_density_budgets : ∀ᶠ n : ℕ in atTop,
    let N : ℝ := n
    let q := 1/(100*Real.log N^6)
    let d := 2*q
    let r := N^(-(2:ℝ)/3)/(2*q^2)
    0 < q ∧ q ≤ 1/100 ∧ 0 < r ∧ ∀ a b c : ℝ, r ≤ a → r ≤ b → r ≤ c →
      RowBudget N d a b c ∧ RowBudget N d b c a ∧ RowBudget N d c a b ∧
        1 ≤ N^2*d^4*a*b*c := by
  have logLarge : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)
  have little : (fun x : ℝ => 1250*Real.log x^6) =o[atTop] (fun x : ℝ => x^(1/3:ℝ)) := by
    simpa only [Real.rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (6:ℝ) (by norm_num : 0 < (1/3:ℝ))).const_mul_left (1250:ℝ)
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < ‖x^(1/3:ℝ)‖ := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact norm_pos_iff.mpr (Real.rpow_pos_of_pos hx _).ne'
  have logSmall := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (little.eventuallyLT_norm_of_eventually_pos hpos)
  filter_upwards [logLarge,logSmall,eventually_ge_atTop (1:ℕ)] with n hL hB hn
  dsimp only
  let N : ℝ := n
  let q := 1/(100*Real.log N^6)
  let r := N^(-(2:ℝ)/3)/(2*q^2)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  change 1 ≤ Real.log N at hL
  have hlog₀ : 0 < Real.log N := by linarith
  have hlog := one_le_pow₀ hL (n:=6)
  have positive := Real.rpow_pos_of_pos hN (1/3:ℝ)
  change ‖1250*Real.log N^6‖ < ‖N^(1/3:ℝ)‖ at hB
  have hB' : 1250*Real.log N^6 < N^(1/3:ℝ) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1250*Real.log N^6),
      abs_of_nonneg positive.le] using hB
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q ≤ 1/100 := by
    dsimp [q]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hr : 0 < r := div_pos (Real.rpow_pos_of_pos hN _) (by positivity)
  refine ⟨hq,hq',hr,?_⟩
  intro a b c ha hb hc
  apply budgets_from_common_floor (r:=r) hN (by positivity) (by linarith) (by linarith) hr _ _ ha hb hc
  · have shift : N*N^(-(2:ℝ)/3) = N^(1/3:ℝ) := by
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      norm_num
    have eq : (2*q)^3*N*r = 4*N^(1/3:ℝ)/(100*Real.log N^6) := calc
      _ = 4*q*(N*N^(-(2:ℝ)/3)) := by dsimp [r]; field_simp; ring
      _ = _ := by rw [shift]; dsimp [q]; ring
    rw [eq]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hB']
  · have core : N^2*(N^(-(2:ℝ)/3))^3 = 1 := by
      rw [← Real.rpow_natCast N 2, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hN.le,← Real.rpow_add hN]
      norm_num
    calc
      _ = 8*(N^2*(N^(-(2:ℝ)/3))^3) := by dsimp [r]; field_simp; ring
      _ = _ := by rw [core]; ring


end OMA.Green4Heavy
end

section
/- The three significant negative terms of the degree-one trace. The underlying
matrix inequality and its interpretation by rows and columns follow §4.2 and
Lemma 5.3 in Keevash, Lifshitz and Minzer, arXiv:2205.15191. -/

open Finset OMA.Green4MatrixTrace OMA.Green4CoefficientBounds OMA.Green4Pair
open scoped Matrix.Norms.Frobenius

namespace OMA.Green4Heavy

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

noncomputable def strongPart (A : Matrix I J ℝ) (ε : ℝ) : Matrix I J ℝ :=
  fun i j => if ε ≤ A i j then A i j else 0

noncomputable def weakPart (A : Matrix I J ℝ) (ε : ℝ) : Matrix I J ℝ :=
  entryPositive A - strongPart A ε

noncomputable def rows (A : Matrix I J ℝ) (i : I) : ℝ := ∑ j, A i j

noncomputable def cols (A : Matrix I J ℝ) (j : J) : ℝ := ∑ i, A i j

theorem contraction_mono (B B' : Matrix I K ℝ) (A A' : Matrix K J ℝ)
    (D D' : Matrix I J ℝ)
    (hB : ∀ i k, 0 ≤ B i k) (lB : ∀ i k, B i k ≤ B' i k)
    (hA : ∀ k j, 0 ≤ A k j) (lA : ∀ k j, A k j ≤ A' k j)
    (hD : ∀ i j, 0 ≤ D i j) (lD : ∀ i j, D i j ≤ D' i j) :
    contraction B A D ≤ contraction B' A' D' := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul (mul_le_mul (lB i k) (lA k j) (hA k j) ((hB i k).trans (lB i k)))
    (lD i j) (hD i j) (mul_nonneg ((hB i k).trans (lB i k)) ((hA k j).trans (lA k j)))

theorem contraction_const_left (b : ℝ) (A : Matrix K J ℝ) (D : Matrix I J ℝ) :
    contraction (fun _ _ => b) A D = b * ∑ j, cols A j * cols D j := by
  unfold contraction cols
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset J))]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem contraction_const_middle (B : Matrix I K ℝ) (a : ℝ) (D : Matrix I J ℝ) :
    contraction B (fun _ _ => a) D = a * ∑ i, rows B i * rows D i := by
  simp only [contraction, rows, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem contraction_const_right (B : Matrix I K ℝ) (A : Matrix K J ℝ) (d : ℝ) :
    contraction B A (fun _ _ => d) = d * ∑ k, cols B k * rows A k := by
  unfold contraction cols rows
  change (∑ i, ∑ j, ∑ k, B i k * A k j * d) = _
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset K))]
  conv_lhs =>
    enter [2,k]
    rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fintype I] [Fintype J] in
theorem strongPart_nonneg (A : Matrix I J ℝ) {ε : ℝ} (hε : 0 ≤ ε) (i : I) (j : J) :
    0 ≤ strongPart A ε i j := by
  unfold strongPart
  split_ifs with h
  · exact hε.trans h
  · rfl

/-- The six terms containing a weak positive part, followed by the term with
three negative parts. Their scales differ when the three densities differ. -/
noncomputable def weakError (B : Matrix I K ℝ) (A : Matrix K J ℝ)
    (D : Matrix I J ℝ) (b a d : ℝ) : ℝ :=
    ‖entryNegative B‖ * ‖weakPart A a‖ * ‖entryPositive D‖ +
    ‖entryNegative B‖ * ‖strongPart A a‖ * ‖weakPart D d‖ +
    ‖weakPart B b‖ * ‖entryNegative A‖ * ‖entryPositive D‖ +
    ‖strongPart B b‖ * ‖entryNegative A‖ * ‖weakPart D d‖ +
    ‖weakPart B b‖ * ‖entryPositive A‖ * ‖entryNegative D‖ +
    ‖strongPart B b‖ * ‖weakPart A a‖ * ‖entryNegative D‖ +
    ‖entryNegative B‖ * ‖entryNegative A‖ * ‖entryNegative D‖

theorem structured_trace_lower (B : Matrix I K ℝ) (A : Matrix K J ℝ) (D : Matrix I J ℝ)
    {b a d β α γ : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (boundB : ∀ i k, entryNegative B i k ≤ β)
    (boundA : ∀ k j, entryNegative A k j ≤ α)
    (boundD : ∀ i j, entryNegative D i j ≤ γ) :
    -(β*(∑ j, cols (strongPart A a) j * cols (strongPart D d) j) +
      α*(∑ i, rows (strongPart B b) i * rows (strongPart D d) i) +
      γ*(∑ k, cols (strongPart B b) k * rows (strongPart A a) k) +
      weakError B A D b a d) ≤ contraction B A D := by
  have left := contraction_mono (entryNegative B) (fun _ _ => β)
    (strongPart A a) _ (strongPart D d) _ (fun _ _ => le_max_right _ _) boundB
    (strongPart_nonneg A ha) (fun _ _ => le_rfl) (strongPart_nonneg D hd) (fun _ _ => le_rfl)
  have middle := contraction_mono (strongPart B b) _ (entryNegative A) (fun _ _ => α)
    (strongPart D d) _ (strongPart_nonneg B hb) (fun _ _ => le_rfl)
    (fun _ _ => le_max_right _ _) boundA (strongPart_nonneg D hd) (fun _ _ => le_rfl)
  have right := contraction_mono (strongPart B b) _ (strongPart A a) _ (entryNegative D)
    (fun _ _ => γ) (strongPart_nonneg B hb) (fun _ _ => le_rfl) (strongPart_nonneg A ha)
    (fun _ _ => le_rfl) (fun _ _ => le_max_right _ _) boundD
  rw [contraction_const_left] at left
  rw [contraction_const_middle] at middle
  rw [contraction_const_right] at right
  have e₁ := (abs_le.mp (abs_contraction_le (entryNegative B) (weakPart A a) (entryPositive D))).2
  have e₂ := (abs_le.mp (abs_contraction_le (entryNegative B) (strongPart A a) (weakPart D d))).2
  have e₃ := (abs_le.mp (abs_contraction_le (weakPart B b) (entryNegative A) (entryPositive D))).2
  have e₄ := (abs_le.mp (abs_contraction_le (strongPart B b) (entryNegative A) (weakPart D d))).2
  have e₅ := (abs_le.mp (abs_contraction_le (weakPart B b) (entryPositive A) (entryNegative D))).2
  have e₆ := (abs_le.mp (abs_contraction_le (strongPart B b) (weakPart A a) (entryNegative D))).2
  have e₇ := (abs_le.mp (abs_contraction_le (entryNegative B) (entryNegative A) (entryNegative D))).2
  simp only [weakPart, contraction_sub_left,contraction_sub_middle,contraction_sub_right] at e₁ e₂ e₃ e₄ e₅ e₆
  have signed : contraction B A D =
      contraction (entryPositive B-entryNegative B) (entryPositive A-entryNegative A)
        (entryPositive D-entryNegative D) := by simp only [signed_decomposition]
  rw [signed]
  simp only [contraction_sub_left,contraction_sub_middle,contraction_sub_right,weakError,weakPart]
  linarith only [left,middle,right,e₁,e₂,e₃,e₄,e₅,e₆,e₇,
    contraction_nonneg (entryPositive B) (entryPositive A) (entryPositive D)
      (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _),
    contraction_nonneg (entryNegative B) (entryNegative A) (entryPositive D)
      (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _),
    contraction_nonneg (entryNegative B) (entryPositive A) (entryNegative D)
      (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _),
    contraction_nonneg (entryPositive B) (entryNegative A) (entryNegative D)
      (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _)]


end OMA.Green4Heavy
end

section
/- KLM's structured trace bound and Frobenius estimates for the normalized
one-point coefficient matrices of alternating-group sets. -/

open Filter Finset OMA.Green4MatrixTrace OMA.Green4CoefficientBounds
  OMA.Green4Pair OMA.Green4Entropy
open scoped Matrix.Norms.Frobenius

namespace OMA.Green4Heavy

theorem entryNegative_le_mass {m : ℕ} (hm : 2 ≤ m) (A : Set (alternatingGroup (Fin m)))
    (ha : 0 < paperMass A) (i j : Fin m) :
    entryNegative (coefficientMatrix A) i j ≤ paperMass A := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hs₀ : 0 ≤ ((m:ℝ)-1)/m := div_nonneg (by linarith) (by linarith)
  have hs : ((m:ℝ)-1)/m ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h₁ := mul_le_of_le_one_left ha.le hs
  have h₂ := mul_nonneg (mul_nonneg hs₀ ha.le) (marginal_nonneg A i j)
  change max (-(firstCoefficient A i j)) 0 ≤ paperMass A
  rw [coefficient_marginal hm A ha]
  exact max_le (by linarith only [h₁,h₂]) ha.le

theorem coefficient_trace_lower {m : ℕ} (hm : 2 ≤ m)
    (A B D : Set (alternatingGroup (Fin m))) {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hA : 0 < paperMass A) (hB : 0 < paperMass B) (hD : 0 < paperMass D) :
    -(paperMass B*(∑ j, strongRows A a true j * strongRows D d true j) +
      paperMass A*(∑ i, strongRows B b false i * strongRows D d false i) +
      paperMass D*(∑ k, strongRows B b true k * strongRows A a false k) +
      weakError (coefficientMatrix B) (coefficientMatrix A) (coefficientMatrix D) b a d)
      ≤ ((m:ℝ)-1)^2 * firstTrace A B D := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [normalized_contraction, mul_div_cancel₀ _ (pow_ne_zero 2 (by linarith))]
  have col (T : Set (alternatingGroup (Fin m))) (e : ℝ) :
      cols (strongPart (coefficientMatrix T) e) = strongRows T e true := by
    funext i
    simp [cols,strongPart,coefficientMatrix,strongRows]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · exact if_pos h
    · exact if_neg h
  have row (T : Set (alternatingGroup (Fin m))) (e : ℝ) :
      rows (strongPart (coefficientMatrix T) e) = strongRows T e false := by
    funext i
    simp [rows,strongPart,coefficientMatrix,strongRows]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · exact if_pos h
    · exact if_neg h
  have h := structured_trace_lower (coefficientMatrix B) (coefficientMatrix A) (coefficientMatrix D)
    hb ha hd (entryNegative_le_mass hm B hB) (entryNegative_le_mass hm A hA)
    (entryNegative_le_mass hm D hD)
  simpa only [col,row] using h

theorem squared_frobenius {I J : Type*} [Fintype I] [Fintype J] (X : Matrix I J ℝ) :
    ‖X‖^2 = ∑ i, ∑ j, (X i j)^2 := by
  rw [norm_eq_sqrt_sum,Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem weak_squared_le {m : ℕ} (A : Set (alternatingGroup (Fin m))) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖weakPart (coefficientMatrix A) ε‖^2 ≤ smallEnergy A ε := by
  rw [squared_frobenius]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  change (max (firstCoefficient A i j) 0 -
    (if ε ≤ firstCoefficient A i j then firstCoefficient A i j else 0))^2 ≤
    if firstCoefficient A i j ≤ ε then (firstCoefficient A i j)^2 else 0
  by_cases h : ε ≤ firstCoefficient A i j
  · rw [if_pos h, max_eq_left (hε.trans h), sub_self]
    split_ifs <;> simp [sq_nonneg]
  · rw [if_neg h, sub_zero, if_pos (le_of_not_ge h)]
    by_cases h' : 0 ≤ firstCoefficient A i j
    · simp [max_eq_left h']
    · simp [max_eq_right (le_of_not_ge h'),sq_nonneg]

theorem strong_squared_le {I J : Type*} [Fintype I] [Fintype J] (X : Matrix I J ℝ) (ε : ℝ) :
    ‖strongPart X ε‖^2 ≤ ‖X‖^2 := by
  rw [squared_frobenius,squared_frobenius]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  change (if ε ≤ X i j then X i j else 0)^2 ≤ (X i j)^2
  split_ifs <;> simp [sq_nonneg]

/-- All four upper bounds required by the seven terms in `weakError`. -/
theorem coefficient_part_energies : ∀ᶠ m : ℕ in atTop,
    ∀ (A : Set (alternatingGroup (Fin m))) (ε : ℝ), 0 < paperMass A → paperMass A ≤ ε →
    let X := coefficientMatrix A
    ‖entryNegative X‖^2 ≤ 4*m*(paperMass A)^2*Real.log (1/paperMass A) ∧
    ‖weakPart X ε‖^2 ≤ 12*m*paperMass A*ε*Real.log (1/paperMass A) ∧
    ‖strongPart X ε‖^2 ≤ m*paperMass A ∧ ‖entryPositive X‖^2 ≤ m*paperMass A := by
  filter_upwards [indicator_entropy, truncation_bounds,eventually_ge_atTop 2] with m ent trunc hm
  intro A ε ha he
  dsimp only
  have full := OMA.Green4Parseval.coefficient_frobenius_bound hm A
  change (∑ i, ∑ j, (coefficientMatrix A i j)^2) ≤ ((m:ℝ)-1)*paperMass A at full
  rw [← squared_frobenius] at full
  have full' : ‖coefficientMatrix A‖^2 ≤ m*paperMass A := by linarith only [full,ha]
  refine ⟨?_,(weak_squared_le A (ha.le.trans he)).trans (trunc A ε ha he).1,
    (strong_squared_le _ _).trans full',?_⟩
  · rw [squared_frobenius]
    exact neg_energy_from_entropy hm A ha (ent A ha)
  · apply le_trans _ full'
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_entryPositive_le _) 2


end OMA.Green4Heavy
end

section
/- The structured-trace expansion has six one-negative/one-weak
errors and one triple-negative error. Each fits the same scale. -/

namespace OMA.Green4Heavy

theorem weak_trace_error {n a b c L δ N R P : ℝ}
    (hn : 0 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (neg : N^2 ≤ 4*n*a^2*L)
    (weak : R^2 ≤ 12*n*b*(n*δ*b*min a c)*L) (full : P^2 ≤ n*c) :
    N*R*P ≤ 7*n^2*a*b*c*L*Real.sqrt δ := by
  have hq := mul_le_mul (mul_le_mul neg weak (sq_nonneg _) (by positivity)) full
    (sq_nonneg _) (by positivity)
  have scale : (4*n*a^2*L)*(12*n*b*(n*δ*b*min a c)*L)*(n*c) ≤
      (7*n^2*a*b*c*L*Real.sqrt δ)^2 := by
    simp only [mul_pow,Real.sq_sqrt hδ]
    calc
      _ = (48*n^4*a^2*b^2*c*L^2*δ)*min a c := by ring
      _ ≤ (48*n^4*a^2*b^2*c*L^2*δ)*c := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ n^4*a^2*b^2*c^2*L^2*δ by positivity]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  simpa only [mul_pow] using hq.trans scale

theorem negative_trace_error {n a b c L δ X Y Z : ℝ}
    (hn : 0 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (budget : L ≤ n*δ) (hx : X^2 ≤ 4*n*a^2*L) (hy : Y^2 ≤ 4*n*b^2*L)
    (hz : Z^2 ≤ 4*n*c^2*L) :
    X*Y*Z ≤ 8*n^2*a*b*c*L*Real.sqrt δ := by
  have hq := mul_le_mul (mul_le_mul hx hy (sq_nonneg _) (by positivity)) hz
    (sq_nonneg _) (by positivity)
  have scale : (4*n*a^2*L)*(4*n*b^2*L)*(4*n*c^2*L) ≤ (8*n^2*a*b*c*L*Real.sqrt δ)^2 := by
    simp only [mul_pow,Real.sq_sqrt hδ]
    calc
      _ = (64*n^3*a^2*b^2*c^2*L^2)*L := by ring
      _ ≤ (64*n^3*a^2*b^2*c^2*L^2)*(n*δ) := mul_le_mul_of_nonneg_left budget (by positivity)
      _ = _ := by ring
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  simpa only [mul_pow] using hq.trans scale


end OMA.Green4Heavy
end

section
/- Seven weak trace terms at the canonical KLM §4 cutoff, with uniform
constant 50. The three strong row/column terms are retained exactly. -/

open Filter OMA.Green4MatrixTrace OMA.Green4CoefficientBounds OMA.Green4Pair
open scoped Matrix.Norms.Frobenius

namespace OMA.Green4Heavy

/-- The structured part of the matrix of density α is cut at nδα min(β,γ). -/
def structureCut (n δ α β γ : ℝ) : ℝ := n*δ*α*min β γ

theorem coefficient_weak_error_le : ∀ᶠ m : ℕ in atTop,
    ∀ (A B D : Set (alternatingGroup (Fin m))) (δ L : ℝ),
    let a := paperMass A
    let b := paperMass B
    let c := paperMass D
    0 ≤ δ → 0 ≤ L → L ≤ m*δ →
    0 < a → 0 < b → 0 < c →
    Real.log (1/a) ≤ L → Real.log (1/b) ≤ L → Real.log (1/c) ≤ L →
    a ≤ structureCut m δ a b c → b ≤ structureCut m δ b a c → c ≤ structureCut m δ c a b →
    weakError (coefficientMatrix B) (coefficientMatrix A) (coefficientMatrix D)
      (structureCut m δ b a c) (structureCut m δ a b c) (structureCut m δ c a b) ≤
      50*(m:ℝ)^2*a*b*c*L*Real.sqrt δ := by
  filter_upwards [coefficient_part_energies] with m energies
  intro A B D δ L a b c hδ hL budget ha hb hc la lb lc ea eb ec
  let eA := structureCut m δ a b c
  let eB := structureCut m δ b a c
  let eD := structureCut m δ c a b
  let MA := coefficientMatrix A
  let MB := coefficientMatrix B
  let MD := coefficientMatrix D
  have bound (T : Set (alternatingGroup (Fin m))) (ε : ℝ)
      (hT : 0 < paperMass T) (large : paperMass T ≤ ε) (cap : Real.log (1/paperMass T) ≤ L) :
      let M := coefficientMatrix T
      ‖entryNegative M‖^2 ≤ 4*m*(paperMass T)^2*L ∧
      ‖weakPart M ε‖^2 ≤ 12*m*paperMass T*ε*L ∧
      ‖strongPart M ε‖^2 ≤ m*paperMass T ∧ ‖entryPositive M‖^2 ≤ m*paperMass T := by
    obtain ⟨hn,hr,hs,hp⟩ := energies T ε hT large
    have hε := hT.le.trans large
    exact ⟨hn.trans (mul_le_mul_of_nonneg_left cap (by positivity)),
      hr.trans (mul_le_mul_of_nonneg_left cap (by positivity)),hs,hp⟩
  obtain ⟨aN,aW,aS,aP⟩ := bound A eA ha ea la
  obtain ⟨bN,bW,bS,bP⟩ := bound B eB hb eb lb
  obtain ⟨dN,dW,dS,dP⟩ := bound D eD hc ec lc
  have hn : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have e₁ := weak_trace_error hn hb.le ha.le hc.le hL hδ bN aW dP
  have e₂ := weak_trace_error hn hb.le hc.le ha.le hL hδ bN
    (by simpa only [eD,structureCut,min_comm b a] using dW :
       ‖weakPart MD eD‖^2 ≤ 12*(m:ℝ)*c*(m*δ*c*min b a)*L) aS
  have e₃ := weak_trace_error hn ha.le hb.le hc.le hL hδ aN bW dP
  have e₄ := weak_trace_error hn ha.le hc.le hb.le hL hδ aN dW bS
  have e₅ := weak_trace_error hn hc.le hb.le ha.le hL hδ dN
    (by simpa only [eB,structureCut,min_comm c a] using bW :
       ‖weakPart MB eB‖^2 ≤ 12*(m:ℝ)*b*(m*δ*b*min c a)*L) aP
  have e₆ := weak_trace_error hn hc.le ha.le hb.le hL hδ dN
    (by simpa only [eA,structureCut,min_comm c b] using aW :
       ‖weakPart MA eA‖^2 ≤ 12*(m:ℝ)*a*(m*δ*a*min c b)*L) bS
  have e₇ := negative_trace_error hn hb.le ha.le hc.le hL hδ budget bN aN dN
  change weakError MB MA MD eB eA eD ≤ _
  unfold weakError
  dsimp only [MA, MB, MD, a, b, c] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ ⊢
  linarith only [e₁,e₂,e₃,e₄,e₅,e₆,e₇]


end OMA.Green4Heavy
end

section
/- A dense product-free triple forces a nearly saturated negative degree-one
trace. The cutoff is the directly verified uniform four-over-m bound. -/

open Finset OMA.Green4Pair

namespace OMA.Green4Heavy

theorem probability_zero {m : ℕ} (A B D : Set (alternatingGroup (Fin m)))
    (h : ∀ a ∈ A, ∀ b ∈ B, a*b ∉ D) : productProbability A B D = 0 := by
  have empty : {p : alternatingGroup (Fin m) × alternatingGroup (Fin m) |
      p.1 ∈ A ∧ p.2 ∈ B ∧ p.1*p.2 ∈ D} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,b⟩ ⟨ha,hb,hd⟩
    exact h a ha b hb hd
  simp [productProbability,empty]

theorem sqrt_error_to_relative {n q δ : ℝ} (hn : 0 < n) (hq : 0 ≤ q)
    (h : 1 ≤ n^2*δ^4*q) : 2/n * Real.sqrt q ≤ 2*δ^2*q := by
  have hs := Real.sq_sqrt hq
  have lo : 1 ≤ n*δ^2*Real.sqrt q := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    simpa only [one_pow, mul_pow,← pow_mul,hs,show 2*2=4 by decide] using h
  have hh := mul_le_mul_of_nonneg_right lo (Real.sqrt_nonneg q)
  rw [one_mul, mul_assoc, ← sq,hs] at hh
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  linarith only [hh]

theorem productfree_trace_signal {m : ℕ} (hm : 10 ≤ m)
    (A B D : Set (alternatingGroup (Fin m))) (δ : ℝ)
    (h : ∀ a ∈ A, ∀ b ∈ B, a*b ∉ D)
    (hd : 1 ≤ (m:ℝ)^2*δ^4*(paperMass A*paperMass B*paperMass D)) :
    ((m:ℝ)-1)^2*(paperMass A*paperMass B*paperMass D)*(1-2*δ^2) ≤
      -(((m:ℝ)-1)^2*firstTrace A B D) := by
  let q := paperMass A*paperMass B*paperMass D
  have hq : 0 ≤ q := by unfold q paperMass; positivity
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hh := OMA.Green4Triple.explicit_high_error hm A B D
  rw [probability_zero A B D h,zero_sub] at hh
  have bound := (abs_le.mp hh).1
  have small := sqrt_error_to_relative hm0 hq hd
  change -(4/(m:ℝ)*Real.sqrt q) ≤ -(2*q)-2*firstTrace A B D at bound
  have scale : q*(1-2*δ^2) ≤ -(firstTrace A B D) := by
    rw [show 4/(m:ℝ)*Real.sqrt q = 2*(2/(m:ℝ)*Real.sqrt q) by ring] at bound
    linarith only [bound,small]
  calc
    _ = ((m:ℝ)-1)^2*(q*(1-2*δ^2)) := by ring
    _ ≤ ((m:ℝ)-1)^2*(-firstTrace A B D) := mul_le_mul_of_nonneg_left scale (sq_nonneg _)
    _ = _ := by ring


end OMA.Green4Heavy
end

section
/- A finite, constant-explicit lower bound on the overlap of the heavy rows
and columns in a product-free triple, after removing the weak Frobenius error. -/

open Filter Finset OMA.Green4Pair OMA.Green4CoefficientBounds

namespace OMA.Green4Heavy

noncomputable def dotRows {m : ℕ} (p q : Fin m → ℝ) : ℝ := ∑ i, p i*q i

theorem trim_cross : ∀ᶠ m : ℕ in atTop,
    ∀ (A B : Set (alternatingGroup (Fin m))) {a b δ L : ℝ} (f g : Bool),
    0 < paperMass A → paperMass A ≤ a → 0 < paperMass B → paperMass B ≤ b →
    0 ≤ δ → Real.log (1/paperMass A) ≤ L → Real.log (1/paperMass B) ≤ L →
    dotRows (strongRows A a f) (strongRows B b g) ≤
      dotRows (retainedRow A a (δ*m*paperMass A) f) (retainedRow B b (δ*m*paperMass B) g) +
      24*δ*m^2*paperMass A*paperMass B*L := by
  filter_upwards [trim_associated_stars] with m h
  intro A B a b δ L f g ha ha' hb hb' hδ la lb
  have h₁ := h A B a b (δ*m*paperMass A) (δ*m*paperMass B) f g ha ha' hb hb'
    (by positivity) (by positivity)
  have g₁ := mul_le_mul_of_nonneg_left lb
    (show 0 ≤ δ*m*paperMass A*(12*m*paperMass B) by positivity)
  have g₂ := mul_le_mul_of_nonneg_left la
    (show 0 ≤ δ*m*paperMass B*(12*m*paperMass A) by positivity)
  unfold dotRows retainedRow
  dsimp only at h₁
  linarith only [h₁,g₁,g₂]

noncomputable def pairedRowOverlap {m : ℕ} (A B D : Set (alternatingGroup (Fin m)))
    (a b d δ : ℝ) : ℝ :=
  let ra := retainedRow A a (δ*m*paperMass A)
  let rb := retainedRow B b (δ*m*paperMass B)
  let rd := retainedRow D d (δ*m*paperMass D)
  paperMass B*dotRows (ra true) (rd true) + paperMass A*dotRows (rb false) (rd false) +
    paperMass D*dotRows (rb true) (ra false)

theorem overlap_from_weak : ∀ᶠ m : ℕ in atTop,
    ∀ (A B D : Set (alternatingGroup (Fin m))) {a b d δ L : ℝ},
    0 < paperMass A → paperMass A ≤ a → 0 < paperMass B → paperMass B ≤ b →
    0 < paperMass D → paperMass D ≤ d → 0 ≤ δ →
    Real.log (1/paperMass A) ≤ L → Real.log (1/paperMass B) ≤ L →
    Real.log (1/paperMass D) ≤ L → (∀ x ∈ A, ∀ y ∈ B, x*y ∉ D) →
    let q := paperMass A*paperMass B*paperMass D
    1 ≤ (m:ℝ)^2*δ^4*q →
    weakError (coefficientMatrix B) (coefficientMatrix A) (coefficientMatrix D) b a d ≤
      50*m^2*q*L*Real.sqrt δ →
    ((m:ℝ)-1)^2*q*(1-2*δ^2) ≤ pairedRowOverlap A B D a b d δ +
      (72*δ*L+50*L*Real.sqrt δ)*m^2*q := by
  filter_upwards [trim_cross,eventually_ge_atTop 10] with m trim hm
  intro A B D a b d δ L ha hta hb htb hd htd hδ la lb ld free
  dsimp only
  intro dense small
  have sig := productfree_trace_signal hm A B D δ free dense
  have tr := coefficient_trace_lower (by omega : 2 ≤ m) A B D (ha.le.trans hta)
    (hb.le.trans htb) (hd.le.trans htd) ha hb hd
  have cross₁ := mul_le_mul_of_nonneg_left (trim A D true true ha hta hd htd hδ la ld) hb.le
  have cross₂ := mul_le_mul_of_nonneg_left (trim B D false false hb htb hd htd hδ lb ld) ha.le
  have cross₃ := mul_le_mul_of_nonneg_left (trim B A true false hb htb ha hta hδ lb la) hd.le
  simp only [pairedRowOverlap,dotRows] at *
  linarith only [sig,tr,cross₁,cross₂,cross₃,small]


end OMA.Green4Heavy
end

section
/- The analytic overlap bounds for the self- and mixed-set inputs of
the Green4 heavy-star reduction. -/

open Filter Finset Green4 OMA.Green4Pair

namespace OMA.Green4Heavy

private theorem absorb_overlap_loss {n δ L ε q v : ℝ} (hn : 2 ≤ n)
    (hd : 0 ≤ δ) (hL : 0 ≤ L) (hq : 0 ≤ q)
    (loss : 2*δ^2 + 4*(72*δ*L+50*L*Real.sqrt δ) ≤ ε)
    (h : (n-1)^2*q*(1-2*δ^2) ≤ v+(72*δ*L+50*L*Real.sqrt δ)*n^2*q) :
    (1-ε)*(n-1)^2*q ≤ v := by
  let E := 72*δ*L+50*L*Real.sqrt δ
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have nscale : n^2 ≤ 4*(n-1)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 3*n-2 by linarith)]
  have es := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left nscale hE) hq
  have ls := mul_le_mul_of_nonneg_right loss (mul_nonneg (sq_nonneg (n-1)) hq)
  dsimp only [E] at es
  linarith only [ls,es,h]

theorem canonical_pair_overlap : ∀ᶠ n : ℕ in atTop,
    ∀ (A C : Set (alternatingGroup (Fin n))) (δ L ε : ℝ),
    let a := paperMass A
    let c := paperMass C
    let tA := structureCut n δ a a c
    let tC := structureCut n δ c a a
    0 ≤ δ → 0 ≤ L → L ≤ n*δ → 0 < a → 0 < c →
    Real.log (1/a) ≤ L → Real.log (1/c) ≤ L → a ≤ tA → c ≤ tC →
    ProdFree A → C ⊆ A → 1 ≤ (n:ℝ)^2*δ^4*(a*a*c) →
    2*δ^2 + 4*(72*δ*L+50*L*Real.sqrt δ) ≤ ε →
    (1-ε)*((n:ℝ)-1)^2*(a*a*c) ≤ pairedRowOverlap A A C tA tA tC δ := by
  filter_upwards [coefficient_weak_error_le,overlap_from_weak,eventually_ge_atTop 2] with n weak overlapBound hn
  intro A C δ L ε a c tA tC hd hL budget ha hc la lc eA eC free sub dense small
  have wh := weak A A C δ L hd hL budget ha ha hc la la lc eA eA eC
  have h := overlapBound A A C ha eA ha eA hc eC hd la la lc
    (fun x hx y hy hxy => free x hx y hy (sub hxy)) dense (by linarith only [wh])
  exact absorb_overlap_loss (by exact_mod_cast hn) hd hL (by positivity) small h

theorem self_row_overlap : ∀ᶠ n : ℕ in atTop,
    ∀ (A : Set (alternatingGroup (Fin n))) (δ L ε : ℝ),
    let a := paperMass A
    let t := structureCut n δ a a a
    let s := δ*n*a
    0 ≤ δ → 0 ≤ L → L ≤ n*δ → 0 < a →
    Real.log (1/a) ≤ L → a ≤ t → ProdFree A →
    1 ≤ (n:ℝ)^2*δ^4*(a*a*a) → 2*δ^2+4*(72*δ*L+50*L*Real.sqrt δ) ≤ ε →
    (1-ε)*(((n:ℝ)-1)*a)^2 ≤ ∑ i,
      (retainedRow A t s false i ^ 2 + retainedRow A t s true i ^ 2 +
       retainedRow A t s false i * retainedRow A t s true i) := by
  filter_upwards [canonical_pair_overlap] with n overlap
  intro A δ L ε a t s hd hL budget ha la ea pf dense small
  have h := overlap A A δ L ε hd hL budget ha ha la la ea ea pf Set.Subset.rfl dense small
  change (1-ε)*((n:ℝ)-1)^2*(a*a*a) ≤
    a * (∑ i, retainedRow A t s true i * retainedRow A t s true i) +
    a * (∑ i, retainedRow A t s false i * retainedRow A t s false i) +
    a * (∑ i, retainedRow A t s true i * retainedRow A t s false i) at h
  apply le_of_mul_le_mul_left _ ha
  simp only [Finset.sum_add_distrib, mul_add, sq]
  simpa only [sq, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using h

theorem mixed_row_overlap : ∀ᶠ n : ℕ in atTop,
    ∀ (A C : Set (alternatingGroup (Fin n))) (δ L : ℝ),
    let a := paperMass A
    let c := paperMass C
    let tA := structureCut n δ a a c
    let tC := structureCut n δ c a a
    0 ≤ δ → 0 ≤ L → L ≤ n*δ → 0 < a → 0 < c →
    Real.log (1/a) ≤ L → Real.log (1/c) ≤ L → a ≤ tA → c ≤ tC →
    ProdFree A → C ⊆ A → 1 ≤ (n:ℝ)^2*δ^4*(a*a*c) →
    2*δ^2+4*(72*δ*L+50*L*Real.sqrt δ) ≤ 1/4 →
    TripleOverlap A C tA (δ*n*a) tC (δ*n*c) := by
  filter_upwards [canonical_pair_overlap,eventually_ge_atTop 10] with n overlap hn
  intro A C δ L a c tA tC hd hL budget ha hc la lc eA eC pf sub dense small
  have h := overlap A C δ L (1/4) hd hL budget ha hc la lc eA eC pf sub dense small
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hscale : (n:ℝ)^2/2 ≤ (1-1/4)*((n:ℝ)-1)^2 := by
    nlinarith only [sq_nonneg ((n:ℝ)-10),hn']
  have h0 := (mul_le_mul_of_nonneg_right hscale (show 0 ≤ a*a*c by positivity)).trans h
  have h1 := mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  let u := retainedRow A tA (δ*n*a)
  let v := retainedRow C tC (δ*n*c)
  change n*(n^2/2*(a*a*c)) ≤ (n:ℝ)*(a*(∑ i, u true i*v true i) +
    a*(∑ i, u false i*v false i) + c*(∑ i, u true i*u false i)) at h1
  change ((n:ℝ)*a)^2*(n*c)/2 ≤ (n*a)*(∑ i, u true i*v true i) +
    (n*c)*(∑ i, u false i*u true i) + (n*a)*(∑ i, u false i*v false i)
  have cross : (∑ i, u false i*u true i) = ∑ i, u true i*u false i := by
    apply Finset.sum_congr rfl; intro i _; ac_rfl
  rw [cross]
  linarith only [h1]


end OMA.Green4Heavy
end

section
/- A single inverse-logarithmic precision parameter for the dense
self-star and shared-star conclusions in KLM Proposition 5.1. -/

open Filter

namespace OMA.Green4Heavy

noncomputable def delta (n : ℕ) : ℝ := 1/(100*Real.log n^6)

theorem small_log_errors {L d : ℝ} (hL : 1 ≤ L) (hd : 0 ≤ d) (small : d*L^6 ≤ 1) :
    2*d^2 + 4*(72*d*L+50*L*Real.sqrt d) ≤ 490/L := by
  have L0 : 0 < L := by linarith
  have root : Real.sqrt d * L^3 ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
    simpa only [mul_pow,Real.sq_sqrt hd,← pow_mul,show 3*2=6 by decide,one_pow] using small
  have dL3 : d*L^3 ≤ 1 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 3 ≤ 6)) hd).trans small
  have dL2 : d*L^2 ≤ 1 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 2 ≤ 6)) hd).trans small
  have d1 : d ≤ 1 := by have := mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n:=6)) hd; simpa using this.trans small
  have rL2 : Real.sqrt d*L^2 ≤ 1 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hL (by decide : 2 ≤ 3)) (Real.sqrt_nonneg d)).trans root
  have dL : d*L ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith) hd
    exact h.trans dL2
  have ddL : d*(d*L) ≤ 1 := (mul_le_mul_of_nonneg_right d1 (mul_nonneg hd L0.le)).trans (by simpa using dL)
  apply (le_div_iff₀ L0).mpr
  nlinarith only [dL2,rL2,ddL]

theorem eventual_parameters {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ n : ℕ in atTop,
    1 ≤ Real.log n ∧ 0 < delta n ∧ delta n ≤ 1/100 ∧ Real.log n ≤ n*(2*delta n) ∧
      2*(2*delta n)^2 + 4*(72*(2*delta n)*Real.log n+50*Real.log n*Real.sqrt (2*delta n)) ≤ ρ := by
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hn := OMA.Green4Stability.eventually_log_loss_lt 100 7 (show (0:ℝ)<1 by norm_num)
  filter_upwards [logs.eventually (eventually_ge_atTop 1),
    logs.eventually (eventually_ge_atTop (490/ρ)),hn] with n hl hlarge hg
  change 1 ≤ Real.log (n:ℝ) at hl
  change 490/ρ ≤ Real.log (n:ℝ) at hlarge
  simp only [Real.rpow_zero,Real.rpow_one,mul_one] at hg
  let L := Real.log n
  change 1 ≤ L at hl
  change 490/ρ ≤ L at hlarge
  change 100*L^7 < n at hg
  have pos : 0 < L := by linarith
  have hden : 0 < 100*L^6 := by positivity
  have hd : 0 < delta n := by unfold delta; exact one_div_pos.mpr hden
  have upper : delta n ≤ 1/100 := by
    apply one_div_le_one_div_of_le (by norm_num)
    change 100 ≤ 100*L^6
    nlinarith only [one_le_pow₀ hl (n:=6)]
  refine ⟨hl,hd,upper,?_,?_⟩
  · change L ≤ (n:ℝ)*(2*(1/(100*L^6)))
    rw [show (n:ℝ)*(2*(1/(100*L^6))) = (2*n)/(100*L^6) by ring]
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hg, Nat.cast_nonneg (α:=ℝ) n]
  · have d6 : (2*delta n)*L^6 ≤ 1 := by
      change (2*(1/(100*L^6)))*L^6 ≤ 1
      rw [show (2*(1/(100*L^6)))*L^6 = 2/100 by field_simp [pos.ne']]
      norm_num
    apply (small_log_errors hl (by positivity) d6).trans
    exact (div_le_iff₀ pos).mpr (by linarith only [(div_le_iff₀ hρ).mp hlarge])


theorem eventual_self_tolerance : ∀ᶠ n : ℕ in atTop,
    2*(1/10000:ℝ)+3*(2*delta n)+4/n ≤ 1/200 := by
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [logs.eventually (eventually_ge_atTop 100),
    eventually_ge_atTop (10000:ℕ)] with n hl hn
  change 100 ≤ Real.log (n:ℝ) at hl
  have nlarge : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have l6 : 100 ≤ Real.log (n:ℝ)^6 := by
    have h : 100 ≤ (100:ℝ)^6 := by norm_num
    exact h.trans (pow_le_pow_left₀ (by norm_num) hl 6)
  have hd : delta n ≤ 1/10000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    change 10000 ≤ 100*Real.log (n:ℝ)^6
    linarith only [l6]
  have ht : (4:ℝ)/n ≤ 4/10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) nlarge
  linarith


end OMA.Green4Heavy
end

section
/- Unconditional heavy-star concentration for dense product-free sets. -/

open Filter Finset Green4 OMA.Green4Pair

namespace OMA.Green4Heavy

private theorem paper_floor {n : ℕ} (hn : 2 ≤ n) (A : Set (alternatingGroup (Fin n))) {q : ℝ}
    (hq : 0 < q) (h : (n:ℝ)^(-(2:ℝ)/3)/q^2 ≤ ambient A) :
    (n:ℝ)^(-(2:ℝ)/3)/(2*q^2) ≤ paperMass A := by
  rw [ambient_as_paper hn] at h
  have split : (n:ℝ)^(-(2:ℝ)/3)/(2*q^2) = ((n:ℝ)^(-(2:ℝ)/3)/q^2)/2 := by field_simp
  rw [split]
  linarith

private theorem packed_of_rowBudget {n : ℕ} (A : Set (alternatingGroup (Fin n))) {d b c : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1) (r : RowBudget n d (paperMass A) b c) :
    PackedAt A (structureCut n d (paperMass A) b c) (d*n*paperMass A) d := by
  rcases r with ⟨ha,large,sparse,cut,_⟩
  refine ⟨hd,hd',ha.trans_le cut,?_,large,sparse⟩
  exact le_of_eq (by ring)

theorem complete_row_inputs : ∀ᶠ n : ℕ in atTop, SelfOverlapInputs n (delta n) ∧ MixedOverlapInputs n (delta n) := by
  filter_upwards [eventually_ge_atTop 5,eventual_density_budgets,
    eventual_parameters (show (0:ℝ)<1/10000 by norm_num), eventual_self_tolerance,
    self_row_overlap, mixed_row_overlap] with n hn param logs tolerance self mixed
  let q := delta n
  let d := 2*q
  let L := Real.log n
  let r := (n:ℝ)^(-(2:ℝ)/3)/(2*q^2)
  change 0 < q ∧ q ≤ 1/100 ∧ 0 < r ∧ ∀ a b c : ℝ, r ≤ a → r ≤ b → r ≤ c →
    RowBudget n d a b c ∧ RowBudget n d b c a ∧ RowBudget n d c a b ∧
      1 ≤ (n:ℝ)^2*d^4*a*b*c at param
  obtain ⟨hq,hq',hr,budget⟩ := param
  change 1 ≤ L ∧ 0 < q ∧ q ≤ 1/100 ∧ L ≤ n*d ∧
    2*d^2+4*(72*d*L+50*L*Real.sqrt d) ≤ 1/10000 at logs
  obtain ⟨lpos,_,_,lupper,err⟩ := logs
  have hL : 0 ≤ L := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d ≤ 1 := by dsimp [d]; linarith
  have hn' : 2 ≤ n := by omega
  constructor
  · intro A pf scale
    let a := paperMass A
    have floor : r ≤ a := paper_floor hn' A hq scale
    obtain ⟨row,_,_,fat⟩ := budget a a a floor floor floor
    let t := structureCut n d a a a
    refine ⟨t,d*n*a,1/10000,d,packed_of_rowBudget A hd hd' row,by norm_num,by norm_num,tolerance,?_,?_⟩
    · rw [ambient_as_paper hn']
      dsimp only [t,structureCut,d,q,a]
      rw [min_self]
      exact le_of_eq (by ring)
    · apply self A d L (1/10000) hd.le hL lupper row.1 row.2.2.2.2 row.2.2.2.1 pf _ err
      simpa only [mul_assoc] using fat
  · intro A pf scale C sub scaleC
    let a := paperMass A
    let c := paperMass C
    have floorA : r ≤ a := paper_floor hn' A hq scale
    have floorC : r ≤ c := paper_floor hn' C hq scaleC.le
    have ca : c ≤ a := by
      apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (n.factorial:ℝ))
      exact_mod_cast Set.ncard_le_ncard sub
    obtain ⟨rowA,_,rowC,fat⟩ := budget a a c floorA floorA floorC
    let ta := structureCut n d a a c
    let tc := structureCut n d c a a
    refine ⟨ta,d*n*a,d,tc,d*n*c,d,packed_of_rowBudget A hd hd' rowA,
      packed_of_rowBudget C hd hd' rowC,?_,?_,?_⟩
    · rw [ambient_as_paper hn' A,ambient_as_paper hn' C]
      change (n:ℝ)*q*(2*a)*(2*c) ≤ 2*((n:ℝ)*(2*q)*a*min a c)
      rw [min_eq_right ca]; exact le_of_eq (by ring)
    · rw [ambient_as_paper hn' A,ambient_as_paper hn' C]
      change (n:ℝ)*q*(2*a)*(2*c) ≤ 2*((n:ℝ)*(2*q)*c*min a a)
      rw [min_self]; exact le_of_eq (by ring)
    · apply mixed A C d L hd.le hL lupper rowA.1 rowC.1 rowA.2.2.2.2 rowC.2.2.2.2
        rowA.2.2.2.1 rowC.2.2.2.1 pf sub _ (err.trans (by norm_num))
      simpa only [mul_assoc] using fat

theorem heavy_star_complete : OMA.R_Green4_large_green_4_R1_H2_R1.H1 :=
  registered_heavy_from_overlaps ⟨6,complete_row_inputs.mono fun _ h => h.1⟩
    ⟨6,complete_row_inputs.mono fun _ h => h.2⟩


end OMA.Green4Heavy
end

theorem OMA.Green4Completed.heavy_star : OMA.R_Green4_large_green_4_R1_H2_R1.H1 := OMA.Green4Heavy.heavy_star_complete
end


theorem OMA.solution : OMA.R_Green4_large_green_4_R1_H2_R1.H1 := OMA.Green4Completed.heavy_star
