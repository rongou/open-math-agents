import OMAReductions.R_Green4_large_green_4_R1_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green4.large_green_4.R1.H2.lean (credits as in the file below)
-- Copied verbatim up to its theorem OMA.Green4Heavy.certified_mixing, which proves H2 of Green4.large_green_4.R1.H2.R1;
-- its embedded copy of that reduction (source lines 13-909) is dropped, it is imported instead. (proverF2v for @YevhenDiachenko0)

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

theorem OMA.solution : OMA.R_Green4_large_green_4_R1_H2_R1.H2 := OMA.Green4Heavy.certified_mixing
