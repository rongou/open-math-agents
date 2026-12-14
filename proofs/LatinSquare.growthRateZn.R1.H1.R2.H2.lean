import OMAReductions.R_LatinSquare_growthRateZn_R1_H1_R2
-- Step LatinSquare.growthRateZn.R1.H1.R2.H2: hypothesis H2 of reduction LatinSquare.growthRateZn.R1.H1.R2
-- Credit: @MatEE404
-- H2 := let coeff (n : ℕ) [NeZero n] (ξ : Fin n → ZMod n) : ℂ :=     ∑ π : Fin n ≃ ZMod n, ∏ i, ZMod.stdAddChar (ξ i * π i)   ∀ ε > (0 : ℝ), ∃ M₀ : ℕ, ∀ M ≥ M₀,     ∀ᶠ n : ℕ in atTop ⊓ principal {n : ℕ | Odd n},       |if hn : n = 0 then 0 else         letI : NeZero n := ⟨hn⟩         (∑ ξ : Fin n → ZMod n,           if ∃ a : ZMod n, (Finset.univ.filter fun i ↦ ξ i ≠ a).card ≤ 2 * M then             0           else (coeff n ξ ^ 2 * coeff n (-ξ)).re / (n.factorial : ℝ) ^ 3) / (n : ℝ)| < ε

-- Reused by lts-wiki: OMA.R_LatinSquare_growthRateZn_R1_H1_R2.H2 states the same proposition as OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R2.H2,
-- solved in proofs/Green97.green_97.variants.eberhard_manners_mrazovic.R2.H2.lean (LTS 4f38022). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f38022c6c237c63e73c0904b82354516aa0bb48/proofs/Green97.green_97.variants.eberhard_manners_mrazovic.R2.H2.lean (via LTS Wiki)

/-! Finite Fourier estimates for the minor arcs of the bijection sum. -/

namespace OMA.Green97Minor

open Finset
open scoped BigOperators Classical

variable {n : ℕ} [NeZero n]

lemma orthogonal (t : ZMod n) :
    (∑ a : ZMod n, ZMod.stdAddChar (a * t)) = if t = 0 then (n : ℂ) else 0 := by
  by_cases h : t = 0
  · simp [h, ZMod.card]
  · rw [if_neg h]
    simpa only [AddChar.mulShift_apply, mul_comm _ t] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

noncomputable def phase {ι : Type*} [Fintype ι] (ξ x : ι → ZMod n) : ℂ :=
  ∏ i, ZMod.stdAddChar (ξ i * x i)

lemma phase_add {ι : Type*} [Fintype ι] (ξ η x : ι → ZMod n) :
    phase (ξ + η) x = phase ξ x * phase η x := by
  simp only [phase, Pi.add_apply, add_mul, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

lemma phase_sub_right {ι : Type*} [Fintype ι] (ξ x y : ι → ZMod n) :
    phase ξ (x - y) = phase ξ x * phase (-ξ) y := by
  simp only [phase, Pi.sub_apply, Pi.neg_apply, sub_eq_add_neg, mul_add, mul_neg, neg_mul,
    AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

lemma char_conj (a : ZMod n) : star (ZMod.stdAddChar (-a)) = ZMod.stdAddChar a := by
  have h : Complex.normSq (ZMod.stdAddChar a) = 1 := by
    rw [← Complex.sq_norm, AddChar.norm_apply, one_pow]
  rw [AddChar.map_neg_eq_inv, Complex.inv_def, h, inv_one, Complex.ofReal_one,
    mul_one, Complex.star_def]
  exact star_star _

lemma phase_conj {ι : Type*} [Fintype ι] (ξ x : ι → ZMod n) :
    star (phase ξ x) = phase (-ξ) x := by
  change (starRingEnd ℂ) (∏ i, ZMod.stdAddChar (ξ i * x i)) =
    ∏ i, ZMod.stdAddChar ((-ξ) i * x i)
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply, neg_mul]
  change star _ = _
  simpa only [neg_neg] using char_conj (-(ξ i * x i))

@[simp] lemma norm_phase {ι : Type*} [Fintype ι] (ξ x : ι → ZMod n) : ‖phase ξ x‖ = 1 := by
  simp [phase, norm_prod, AddChar.norm_apply]

noncomputable def coeff (ξ : Fin n → ZMod n) : ℂ :=
  ∑ π : Fin n ≃ ZMod n, phase ξ π

noncomputable def avg (ξ : Fin n → ZMod n) : ℂ := coeff ξ / (n.factorial : ℂ)

lemma card_bij : Fintype.card (Fin n ≃ ZMod n) = n.factorial := by
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n)
  simpa using Fintype.card_equiv e

lemma avg_zero : avg (0 : Fin n → ZMod n) = 1 := by
  simp [avg, coeff, phase, card_bij, Nat.factorial_ne_zero]

lemma avg_norm_le_one (ξ : Fin n → ZMod n) : ‖avg ξ‖ ≤ 1 := by
  rw [avg, norm_div, Complex.norm_natCast, div_le_one (by positivity)]
  calc
    ‖coeff ξ‖ ≤ ∑ π : Fin n ≃ ZMod n, ‖phase ξ π‖ := norm_sum_le _ _
    _ = n.factorial := by simp [card_bij]

lemma avg_neg (ξ : Fin n → ZMod n) : avg (-ξ) = star (avg ξ) := by
  change _ = (starRingEnd ℂ) (coeff ξ / (n.factorial : ℂ))
  rw [map_div₀]
  simp only [map_natCast, avg, coeff, map_sum]
  exact congrArg (fun z : ℂ ↦ z / n.factorial) (sum_congr rfl fun π _ ↦ (phase_conj ξ π).symm)

lemma norm_avg_shift (ξ : Fin n → ZMod n) (a : ZMod n) :
    ‖avg (ξ + fun _ ↦ a)‖ = ‖avg ξ‖ := by
  let u : ℂ := ∏ x : ZMod n, ZMod.stdAddChar (a * x)
  have hu : ‖u‖ = 1 := by simp [u, norm_prod, AddChar.norm_apply]
  have hp (π : Fin n ≃ ZMod n) : phase (fun _ ↦ a) π = u :=
    π.prod_comp (fun x ↦ ZMod.stdAddChar (a * x))
  have h : avg (ξ + fun _ ↦ a) = avg ξ * u := by
    simp only [avg, coeff, phase_add, hp, ← sum_mul]
    ring
  rw [h, norm_mul, hu, mul_one]

lemma avg_reindex (ξ : Fin n → ZMod n) (s : Equiv.Perm (Fin n)) :
    avg (ξ ∘ s) = avg ξ := by
  unfold avg coeff
  congr 1
  let t := Equiv.equivCongr s (Equiv.refl (ZMod n))
  rw [← t.sum_comp (fun π : Fin n ≃ ZMod n ↦ phase ξ π)]
  refine sum_congr rfl fun π _ ↦ ?_
  unfold phase
  simpa [t, Function.comp_def] using
    (Equiv.prod_comp s (fun k ↦ ZMod.stdAddChar (ξ k * π (s.symm k))))

noncomputable def supp {ι : Type*} [Fintype ι] (ξ : ι → ZMod n) : Finset ι :=
  univ.filter fun i ↦ ξ i ≠ 0

omit [NeZero n] in
@[simp] lemma mem_supp {ι : Type*} [Fintype ι] {ξ : ι → ZMod n} {i : ι} :
    i ∈ supp ξ ↔ ξ i ≠ 0 := by simp [supp]

noncomputable def atom {ι : Type*} (i : ι) (a : ZMod n) (k : ι) : ZMod n :=
  if k = i then a else 0

noncomputable def merge {ι : Type*} (ξ : ι → ZMod n) (j i : ι) : ι → ZMod n :=
  ξ - atom j (ξ j) + atom i (ξ j)

lemma phase_atom {ι : Type*} [Fintype ι] (i : ι) (a : ZMod n) (x : ι → ZMod n) :
    phase (atom i a) x = ZMod.stdAddChar (a * x i) := by
  unfold phase
  rw [prod_eq_single i (by intro j _ hj; simp [atom, hj]) (by simp)]
  simp [atom]

omit [NeZero n] in
lemma merge_of_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (ξ : ι → ZMod n) (j i : ι)
    (hi : i ∉ (supp ξ).erase j) : merge ξ j i = ξ ∘ Equiv.swap j i := by
  by_cases h : i = j
  · subst i
    simp [merge, Equiv.swap_self]
  have hz : ξ i = 0 := by simpa [Finset.mem_erase, h] using hi
  funext k
  by_cases hj : k = j
  · subst k
    simp [merge, atom, hz, Ne.symm h]
  by_cases hk : k = i
  · subst k
    simp [merge, atom, hz, h]
  simp [merge, atom, Equiv.swap_apply_def, hj, hk]

-- Eberhard, Manners and Mrazović, arXiv:1510.05987, Section 6.
-- A swap of two coordinates leaves the average unchanged. Summing over all
-- possible destinations of the last frequency gives zero by orthogonality.
lemma merge_recursion (ξ : Fin n → ZMod n) {j : Fin n} (hj : j ∈ supp ξ) :
    ((n + 1 - (supp ξ).card : ℕ) : ℂ) * avg ξ =
      -∑ i ∈ (supp ξ).erase j, avg (merge ξ j i) := by
  have hphase (π : Fin n ≃ ZMod n) : ∑ i, phase (merge ξ j i) π = 0 := by
    simp only [merge, phase_add, phase_atom, ← mul_sum]
    rw [π.sum_comp fun t ↦ ZMod.stdAddChar (ξ j * t)]
    simp [mul_comm (ξ j), orthogonal, mem_supp.mp hj]
  have hsum : ∑ i, avg (merge ξ j i) = 0 := by
    simp only [avg, coeff, ← sum_div]
    rw [sum_comm]
    simp [hphase]
  have hout (i : Fin n) (hi : i ∈ ((supp ξ).erase j)ᶜ) :
      avg (merge ξ j i) = avg ξ :=
    (congrArg avg (merge_of_not_mem ξ j i (mem_compl.mp hi))).trans (avg_reindex ξ _)
  rw [← sum_add_sum_compl ((supp ξ).erase j)] at hsum
  simp only [sum_congr rfl hout, sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin,
    card_erase_of_mem hj] at hsum
  have hcard : n - ((supp ξ).card - 1) = n + 1 - (supp ξ).card := by
    have := card_pos.mpr ⟨j, hj⟩
    omega
  rw [hcard] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

section Sparse

omit [NeZero n] in
lemma supp_merge {ι : Type*} [Fintype ι] [DecidableEq ι] (ξ : ι → ZMod n) {i j : ι}
    (hi : i ∈ (supp ξ).erase j) :
    supp (merge ξ j i) =
      if ξ i + ξ j = 0 then ((supp ξ).erase j).erase i else (supp ξ).erase j := by
  obtain ⟨hij, hi⟩ := mem_erase.mp hi
  ext k
  by_cases h : ξ i + ξ j = 0 <;> simp only [h, if_true, if_false]
  all_goals
    by_cases hj : k = j
    · subst k
      simp [merge, atom, hij.symm]
    by_cases hk : k = i
    · subst k
      simp [merge, atom, hij, hi, h]
    simp [merge, atom, hj, hk]

omit [NeZero n] in
lemma neg_ne_of_odd (hn : Odd n) {a : ZMod n} (ha : a ≠ 0) : -a ≠ a := by
  intro he
  have hunit : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hn.coprime_two_right.symm
  apply ha (hunit.mul_left_cancel (b := a) (c := 0) ?_)
  rw [mul_zero, two_mul, ← neg_eq_iff_add_eq_zero]
  exact he

omit [NeZero n] in
lemma count_opposite_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (ξ : ι → ZMod n) {j : ι}
    (hj : ξ j ≠ 0) (hnj : -ξ j ≠ ξ j) :
    ((supp ξ).erase j).filter (fun i ↦ ξ i + ξ j = 0) =
      univ.filter (fun i ↦ ξ i = -ξ j) := by
  ext i
  simp only [mem_filter, mem_erase, mem_univ, true_and,
    ← eq_neg_iff_add_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun he ↦ hnj (he ▸ h.symm),
    by rw [mem_supp, h]; exact neg_ne_zero.mpr hj⟩, h⟩⟩

omit [NeZero n] in
lemma some_few_opposites (hn : Odd n) (ξ : Fin n → ZMod n) (h : (supp ξ).Nonempty) :
    ∃ j ∈ supp ξ, 2 * #(((supp ξ).erase j).filter fun i ↦ ξ i + ξ j = 0) ≤ #(supp ξ) := by
  obtain ⟨j, hj⟩ := h
  let t : Finset (Fin n) := univ.filter (fun i ↦ ξ i = -ξ j)
  let u : Finset (Fin n) := univ.filter (fun i ↦ ξ i = ξ j)
  have hj0 := mem_supp.mp hj
  have hjneg := neg_ne_of_odd hn hj0
  have hjcount : (((supp ξ).erase j).filter fun i ↦ ξ i + ξ j = 0) = t :=
    count_opposite_eq ξ hj0 hjneg
  by_cases hsmall : 2 * #t ≤ #(supp ξ)
  · exact ⟨j, hj, hjcount ▸ hsmall⟩
  have hpos : t.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hpos
  have hi' : ξ i = -ξ j := (mem_filter.mp hi).2
  have hi0 : ξ i ≠ 0 := by rw [hi']; exact neg_ne_zero.mpr hj0
  have hicount : (((supp ξ).erase i).filter fun k ↦ ξ k + ξ i = 0) = u := by
    rw [count_opposite_eq ξ hi0 (neg_ne_of_odd hn hi0), hi', neg_neg]
  have hdisj : Disjoint t u := disjoint_left.mpr fun k hk hk' ↦
    hjneg (((mem_filter.mp hk).2).symm.trans ((mem_filter.mp hk').2))
  have hs : t ∪ u ⊆ supp ξ := by
    intro k hk
    rw [mem_supp]
    rcases mem_union.mp hk with hk | hk
    · rw [(mem_filter.mp hk).2]; exact neg_ne_zero.mpr hj0
    · rw [(mem_filter.mp hk).2]; exact hj0
  have hcs := card_le_card hs
  rw [card_union_of_disjoint hdisj] at hcs
  exact ⟨i, mem_supp.mpr hi0, by rw [hicount]; omega⟩

lemma avg_single (ξ : Fin n → ZMod n) (hm : #(supp ξ) = 1) : avg ξ = 0 := by
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < #(supp ξ) by omega)
  have ht : (supp ξ).erase j = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hj, hm])
  have h := merge_recursion ξ hj
  rw [ht, sum_empty, neg_zero, hm, Nat.add_sub_cancel] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast NeZero.ne n)

lemma avg_sparse_bound_step (hn : Odd n) (ξ : Fin n → ZMod n) {m : ℕ}
    (hm : #(supp ξ) = m + 2) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (low₁ : ∀ η : Fin n → ZMod n, #(supp η) = m + 1 → ‖avg η‖ ≤ A)
    (low₂ : ∀ η : Fin n → ZMod n, #(supp η) = m → ‖avg η‖ ≤ B) :
    ((n + 1 - (m + 2) : ℕ) : ℝ) * ‖avg ξ‖ ≤ (m + 1 : ℕ) * A + ((m + 2 : ℕ) : ℝ) / 2 * B := by
  obtain ⟨j, hj, hcount⟩ := some_few_opposites hn ξ (card_pos.mp (by omega))
  let s := (supp ξ).erase j
  let z := s.filter (fun i ↦ ξ i + ξ j = 0)
  have hs : #s = m + 1 := by simp [s, card_erase_of_mem hj, hm]
  have hc : (2 : ℝ) * #z ≤ (m + 2 : ℕ) := by
    exact_mod_cast (show 2 * #z ≤ m + 2 by simpa [z, s, hm] using hcount)
  have hd (i : Fin n) (hi : i ∈ s) :
      ‖avg (merge ξ j i)‖ ≤ A + if ξ i + ξ j = 0 then B else 0 := by
    have hη := supp_merge ξ hi
    split_ifs with he
    · rw [if_pos he] at hη
      have hηc := congrArg card hη
      rw [card_erase_of_mem hi, hs] at hηc
      exact (low₂ _ hηc).trans (le_add_of_nonneg_left hA)
    · rw [if_neg he] at hη
      simpa using low₁ _ ((congrArg card hη).trans hs)
  have hRec := congrArg norm (merge_recursion ξ hj)
  rw [norm_mul, norm_neg, Complex.norm_natCast, hm] at hRec
  rw [hRec]
  calc
    _ ≤ ∑ i ∈ s, ‖avg (merge ξ j i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (A + if ξ i + ξ j = 0 then B else 0) := sum_le_sum hd
    _ = (m + 1 : ℕ) * A + (#z : ℝ) * B := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, hs]
      simp [z, nsmul_eq_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (show (#z : ℝ) ≤ _ by linarith) hB) _

end Sparse

section SquareMass

open Polynomial

noncomputable def squarePoly (n : ℕ) [NeZero n] : ℂ[X] :=
  ∑ ξ : Fin n → ZMod n, C (↑(‖avg ξ‖ ^ 2) : ℂ) * X ^ (supp ξ).card

noncomputable def squareMass (n : ℕ) [NeZero n] (m : ℕ) : ℝ :=
  ∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ (supp ξ).card = m), ‖avg ξ‖ ^ 2

lemma squarePoly_coeff (m : ℕ) :
    (squarePoly n).coeff m = (squareMass n m : ℂ) := by
  simp only [squarePoly, squareMass, sum_filter, Complex.ofReal_sum, finsetSum_coeff,
    coeff_C_mul, coeff_X_pow]
  refine sum_congr rfl fun ξ _ ↦ ?_
  by_cases h : #(supp ξ) = m
  · simp [h]
  · simp [h, Ne.symm h]

lemma avg_sq_expand (ξ : Fin n → ZMod n) :
    (↑(‖avg ξ‖ ^ 2) : ℂ) =
      ((n.factorial : ℂ)⁻¹)^2 * ∑ π : Fin n ≃ ZMod n, ∑ τ : Fin n ≃ ZMod n,
        phase ξ (fun i ↦ π i - τ i) := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  change avg ξ * star (avg ξ) = _
  rw [← avg_neg]
  have h : (∑ π : Fin n ≃ ZMod n, ∑ τ : Fin n ≃ ZMod n,
        phase ξ (fun i ↦ π i - τ i)) = coeff ξ * coeff (-ξ) := by
    simp only [coeff]
    rw [sum_mul]
    refine sum_congr rfl fun π _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun τ _ ↦ phase_sub_right ξ π τ
  rw [h]
  unfold avg
  ring

omit [NeZero n] in
lemma support_monomial (ξ : Fin n → ZMod n) :
    (∏ i, if ξ i = 0 then (1 : ℂ[X]) else X) = X ^ (supp ξ).card := by
  rw [supp, ← prod_const, prod_filter]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases h : ξ i = 0 <;> simp [h]

lemma weighted_orthogonal (x y : Fin n → ZMod n) :
    (∑ ξ : Fin n → ZMod n, C (phase ξ (x - y)) * X ^ (supp ξ).card) =
      ∏ i, ((1 - X : ℂ[X]) + if x i = y i then C (n : ℂ) * X else 0) := by
  simp only [← support_monomial, phase, Pi.sub_apply, map_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : ZMod n) ↦
    C (ZMod.stdAddChar (a * (x i - y i))) * (if a = 0 then 1 else X))]
  refine prod_congr rfl fun i _ ↦ ?_
  let f : ZMod n → ℂ[X] := fun a ↦ C (ZMod.stdAddChar (a * (x i - y i))) * X
  have h :
      (∑ a : ZMod n, C (ZMod.stdAddChar (a * (x i - y i))) * (if a = 0 then 1 else X)) =
        1 - X + ∑ a, f a := by
    rw [← sum_erase_add univ _ (mem_univ (0 : ZMod n)),
      ← sum_erase_add univ f (mem_univ (0 : ZMod n))]
    have hs :
        (∑ a ∈ univ.erase (0 : ZMod n),
          C (ZMod.stdAddChar (a * (x i - y i))) * (if a = 0 then 1 else X)) =
          ∑ a ∈ univ.erase 0, f a := by
      refine sum_congr rfl fun a ha ↦ ?_
      simp [f, (mem_erase.mp ha).1]
    have hf0 : f 0 = X := by simp [f]
    rw [hs, hf0]
    simp only [zero_mul, AddChar.map_zero_eq_one, map_one, one_mul, if_true, eq_self]
    ring
  rw [h]
  simp only [f, ← sum_mul, ← map_sum, orthogonal, sub_eq_zero]
  split_ifs <;> simp

lemma sum_agree {R : Type*} [Semiring R] (σ : Fin n ≃ ZMod n) (s : Finset (Fin n)) (z : R) :
    (∑ π : Fin n ≃ ZMod n, if ∀ i ∈ s, π i = σ i then z else 0) =
      ((n - s.card).factorial : R) * z := by
  let e := Equiv.equivCongr (Equiv.refl (Fin n)) σ
  rw [← e.sum_comp (fun π : Fin n ≃ ZMod n ↦ if ∀ i ∈ s, π i = σ i then z else 0)]
  have h (π : Equiv.Perm (Fin n)) :
      (∀ i ∈ s, e π i = σ i) ↔ π ∈ permsOfFinset sᶜ := by
    rw [mem_perms_of_finset_iff]
    have he (i : Fin n) : e π i = σ (π i) := rfl
    simp only [he, σ.injective.eq_iff, mem_compl]
    exact ⟨fun h i hi hs ↦ hi (h i hs), fun h i hi ↦ not_not.mp fun he ↦ h he hi⟩
  simp only [h, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul, card_perms_of_finset, card_compl, Fintype.card_fin]

noncomputable def squareTerm (n k : ℕ) : ℂ[X] :=
  C ((n : ℂ)^k / (k.factorial : ℂ)) * X^k * (1-X)^(n-k)

-- The fixed-point expansion is the finite version of sparseval
-- (Eberhard, Manners and Mrazović, arXiv:1510.05987, Section 5).
lemma fixed_subset_poly (σ : Fin n ≃ ZMod n) :
    (∑ π : Fin n ≃ ZMod n, ∏ i,
       ((1 - X : ℂ[X]) + if π i = σ i then C (n : ℂ) * X else 0)) =
        C (n.factorial : ℂ) * ∑ k ∈ range (n + 1), squareTerm n k := by
  let Y : ℂ[X] := 1 - X
  let Z : ℂ[X] := C (n : ℂ) * X
  have hprod (π : Fin n ≃ ZMod n) (s : Finset (Fin n)) :
      (∏ i ∈ s, if π i = σ i then Z else 0) =
        if ∀ i ∈ s, π i = σ i then Z^s.card else 0 := by
    split_ifs with h
    · exact (prod_congr rfl fun i hi ↦ if_pos (h i hi)).trans (prod_const Z)
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      exact prod_eq_zero hi (if_neg hne)
  have h₁ :
      (∑ π : Fin n ≃ ZMod n, ∏ i, ((1 - X : ℂ[X]) + if π i = σ i then C (n : ℂ) * X else 0)) =
      ∑ s ∈ (univ : Finset (Fin n)).powerset,
        C (((n - s.card).factorial : ℂ)) * Z^s.card * Y^(n-s.card) := by
    change (∑ π : Fin n ≃ ZMod n, ∏ i, (Y + if π i = σ i then Z else 0)) = _
    simp_rw [add_comm Y, Finset.prod_add, hprod, prod_const,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← sum_mul, sum_agree]
    simp
  rw [h₁, mul_sum]
  rw [← sum_fiberwise_of_maps_to
      (s := (univ : Finset (Fin n)).powerset) (t := range (n + 1)) (g := card)
      (fun s _ ↦ mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ s)))]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hs :
      ((univ : Finset (Fin n)).powerset.filter fun s ↦ s.card = k) =
        (univ : Finset (Fin n)).powersetCard k := by
    ext s
    simp
  rw [hs]
  calc
    _ = (n.choose k : ℂ[X]) * (C ((n-k).factorial : ℂ) * Z^k * Y^(n-k)) := by
      have hcard (s : Finset (Fin n)) (hs : s ∈ (univ : Finset (Fin n)).powersetCard k) :
          s.card = k := (mem_powersetCard.mp hs).2
      calc
        _ = ∑ _s ∈ (univ : Finset (Fin n)).powersetCard k,
            C ((n-k).factorial : ℂ) * Z^k * Y^(n-k) :=
          sum_congr rfl fun s hs ↦ by rw [hcard s hs]
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
    _ = _ := by
      have hf : (n.choose k : ℂ) * ((n-k).factorial : ℂ) =
          (n.factorial : ℂ) / (k.factorial : ℂ) := by
        apply (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero k)).mpr
        exact_mod_cast (show n.choose k * (n-k).factorial * k.factorial = n.factorial from
          by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.choose_mul_factorial_mul_factorial hkn)
      rw [← Polynomial.C_eq_natCast]
      simp only [squareTerm, Z, Y, mul_pow, ← map_pow]
      calc
        _ = C ((n.choose k : ℂ) * ((n-k).factorial : ℂ) * (n : ℂ)^k) *
            X^k * (1-X)^(n-k) := by simp only [map_mul]; ring
        _ = _ := by
          rw [hf, show (n.factorial : ℂ) / (k.factorial : ℂ) * (n : ℂ)^k =
            (n.factorial : ℂ) * ((n : ℂ)^k / (k.factorial : ℂ)) by ring, map_mul]
          ring

lemma squarePoly_eq :
    squarePoly n = ∑ k ∈ range (n + 1), squareTerm n k := by
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  let A : ℂ[X] := C (((n.factorial : ℂ)⁻¹)^2)
  calc
    squarePoly n = ∑ ξ : Fin n → ZMod n, A * ∑ τ : Fin n ≃ ZMod n,
        ∑ π : Fin n ≃ ZMod n, C (phase ξ (fun i ↦ π i - τ i)) * X ^ (supp ξ).card := by
      unfold squarePoly
      refine sum_congr rfl fun ξ _ ↦ ?_
      simp only [avg_sq_expand, map_mul, map_sum, mul_assoc, sum_mul]
      rw [sum_comm]
    _ = A * ∑ τ : Fin n ≃ ZMod n, ∑ π : Fin n ≃ ZMod n,
        ∑ ξ : Fin n → ZMod n, C (phase ξ (fun i ↦ π i - τ i)) * X ^ (supp ξ).card := by
      rw [← mul_sum, sum_comm]
      congr 1
      refine sum_congr rfl fun τ _ ↦ ?_
      rw [sum_comm]
    _ = _ := by
      simp only [← Pi.sub_def, weighted_orthogonal, fixed_subset_poly, sum_const,
        nsmul_eq_mul, card_univ, card_bij, ← C_eq_natCast, ← mul_assoc, ← map_mul, A]
      rw [show ((n.factorial : ℂ)⁻¹)^2 * (n.factorial : ℂ) * (n.factorial : ℂ) = 1 by
        field_simp, map_one, one_mul]

lemma derivative_one_sub_pow (r : ℕ) :
    (1 - X : ℂ[X]) * derivative ((1 - X : ℂ[X])^r) =
      -C (r : ℂ) * (1 - X : ℂ[X])^r := by
  cases r with
  | zero => simp
  | succ r =>
    rw [derivative_pow_succ, derivative_sub, derivative_one, derivative_X, zero_sub]
    simp only [Nat.cast_succ]
    rw [pow_succ (1-X : ℂ[X]) r]
    ring

lemma squareTerm_deriv_succ {n k : ℕ} (hk : k + 1 ≤ n) :
    (1 - X : ℂ[X])^2 * derivative (squareTerm n (k+1)) =
      C (n : ℂ) * squareTerm n k - C (n : ℂ) * (1-X) * squareTerm n (k+1) := by
  let r := n - (k+1)
  let A := C ((n : ℂ)^(k+1) / ((k+1).factorial : ℂ))
  let B := C ((n : ℂ)^k / (k.factorial : ℂ))
  let N := C (n : ℂ)
  let Y : ℂ[X] := 1 - X
  have hC : A * C (↑(k+1 : ℕ) : ℂ) = N * B := by
    dsimp [A, N, B]
    rw [← map_mul, ← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp
  have hN : N = C (↑(k+1 : ℕ) : ℂ) + C (r : ℂ) := by
    rw [← map_add, ← Nat.cast_add]
    exact congrArg (fun j : ℕ ↦ C (j : ℂ)) (by dsimp [r]; omega)
  have hr : n - k = r + 1 := by dsimp [r]; omega
  change Y^2 * derivative (A * X^(k+1) * Y^r) =
    N * (B * X^k * Y^(n-k)) - N * Y * (A * X^(k+1) * Y^r)
  rw [hr, derivative_mul, show derivative (A * X^(k+1)) = A *
      derivative (X^(k+1) : ℂ[X]) by exact derivative_C_mul _ _, derivative_X_pow_succ]
  calc
    _ = A * C (↑(k+1 : ℕ) : ℂ) * X^k * Y^r * Y^2 +
        A * X^(k+1) * Y * (Y * derivative (Y^r)) := by
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by
      rw [show Y * derivative (Y^r) = -C (r : ℂ) * Y^r from derivative_one_sub_pow r,
        pow_succ Y r]
      simp only [pow_succ X k]
      dsimp only [Y]
      linear_combination ((X : ℂ[X])^k * (1-X)^r * (1-X)) * hC +
        ((X : ℂ[X])^k * (1-X)^r * (1-X) * A * X) * hN

lemma squarePartial_diff (n l : ℕ) (hl : l ≤ n) :
    (1-X : ℂ[X])^2 * derivative (∑ k ∈ range (l+1), squareTerm n k) =
      C (n : ℂ) * X * (∑ k ∈ range (l+1), squareTerm n k) -
        C (n : ℂ) * squareTerm n l := by
  induction l with
  | zero =>
    simp only [sum_range_succ, sum_range_zero, zero_add, squareTerm, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, map_one, mul_one, one_mul, Nat.sub_zero]
    calc
      _ = (1-X) * ((1-X) * derivative ((1-X : ℂ[X])^n)) := by ring
      _ = _ := by rw [derivative_one_sub_pow]; ring
  | succ l ih =>
    rw [sum_range_succ, derivative_add, mul_add, ih (Nat.le_of_succ_le hl),
      squareTerm_deriv_succ hl]
    ring

lemma squarePoly_diff :
    (1-X : ℂ[X])^2 * derivative (squarePoly n) =
      C (n : ℂ) * X * (squarePoly n) -
        C ((n : ℂ) * ((n : ℂ)^n / (n.factorial : ℂ))) * X^n := by
  rw [squarePoly_eq, squarePartial_diff n n le_rfl, squareTerm, Nat.sub_self,
    pow_zero, mul_one, ← mul_assoc, ← map_mul]

lemma squareMass_recurrence {m : ℕ} (hm : m+2 ≤ n) :
    ((m : ℝ)+2) * squareMass n (m+2) =
      (2*((m : ℝ)+1)) * squareMass n (m+1) + ((n : ℝ)-m) * squareMass n m := by
  let F := squarePoly n
  have h := squarePoly_diff (n := n)
  change _ = C (n : ℂ) * X * F - _ at h
  rw [show (1-X : ℂ[X])^2 * derivative F =
    derivative F - C (2 : ℂ) * (X * derivative F) + X * (X * derivative F) by
      norm_num [map_ofNat]; ring, mul_assoc (C (n : ℂ))] at h
  have h' := congrArg (fun p : ℂ[X] ↦ p.coeff (m+1)) h
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, coeff_X_pow,
    if_neg (show m+1 ≠ n by omega), mul_zero, sub_zero, squarePoly_coeff, F] at h'
  have hx : ((X : ℂ[X]) * derivative F).coeff m = (squareMass n m : ℂ) * (m : ℂ) := by
    cases m with
    | zero => simp
    | succ m =>
      rw [coeff_X_mul, coeff_derivative, squarePoly_coeff, Nat.cast_succ]
  rw [hx] at h'
  have h'' := congrArg Complex.re h'
  norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
    Nat.cast_add] at h''
  linarith

lemma squareMass_zero : squareMass n 0 = 1 := by
  have hs : univ.filter (fun ξ : Fin n → ZMod n ↦ (supp ξ).card = 0) = {0} := by
    ext ξ
    simp only [mem_filter, mem_univ, true_and, mem_singleton, card_eq_zero]
    constructor
    · intro h
      funext i
      by_contra hi
      have hi' : i ∈ supp ξ := mem_supp.mpr hi
      simp [h] at hi'
    · intro h
      subst ξ
      ext i
      simp
  rw [squareMass, hs, sum_singleton, avg_zero]
  simp

lemma squareMass_one : squareMass n 1 = 0 := by
  unfold squareMass
  apply sum_eq_zero
  intro ξ hξ
  simp [avg_single ξ (mem_filter.mp hξ).2]

end SquareMass

section SparseDecay

noncomputable def binRoot (n m : ℕ) : ℝ := √(n.choose m : ℝ)

lemma binRoot_sq (n m : ℕ) : binRoot n m ^ 2 = n.choose m :=
  Real.sq_sqrt (by positivity)

lemma binRoot_pos {n m : ℕ} (hm : m ≤ n) : 0 < binRoot n m :=
  Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hm)

lemma binRoot_succ {n k : ℕ} (hk : k ≤ n) :
    ((k : ℝ)+1) * binRoot n (k+1)^2 = ((n : ℝ)-k) * binRoot n k^2 := by
  rw [binRoot_sq, binRoot_sq]
  have h := congrArg (fun t : ℕ ↦ (t : ℝ)) (Nat.choose_succ_right_eq n k)
  push_cast [Nat.cast_sub hk] at h
  simpa only [mul_comm] using h

lemma sparse_ratios {k N a b c : ℝ} (hk : 0 ≤ k) (hN : 4096*(k+2) ≤ N + k)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : (k+1)*b^2 = N*a^2) (h₂ : (k+2)*c^2 = (N-1)*b^2) :
    32*b ≤ c ∧ N*a ≤ (k+2)*c ∧
      (k+1)*c ≤ ((N-1)*b)/32 ∧ (k+2)/2*c ≤ (23/32)*((N-1)*a) := by
  have hN1 : 0 < N-1 := by linarith
  have hK1 : 0 < k+1 := by positivity
  have hK2 : 0 < k+2 := by positivity
  have h32 : 32*b ≤ c := by
    apply le_of_sq_le_sq _ hc.le
    apply le_of_mul_le_mul_left _ hK2
    calc
      (k+2)*(32*b)^2 = (1024*(k+2))*b^2 := by ring
      _ ≤ (N-1)*b^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg b)
      _ = (k+2)*c^2 := h₂.symm
  have hp : (k+1)*((k+2)*c^2) = (N-1)*(N*a^2) := by
    rw [h₂, mul_left_comm, h₁]
  refine ⟨h32, ?_, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ hK1
    calc
      (k+1)*(N*a)^2 = (N*(k+1))*(N*a^2) := by ring
      _ ≤ ((k+2)*(N-1))*(N*a^2) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hN,hk]) (mul_nonneg (by linarith) (sq_nonneg a))
      _ = (k+1)*((k+2)*c)^2 := by linear_combination -(k+2)*hp
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
    apply le_of_mul_le_mul_right _ hb
    calc
      ((k+1)*c*32)*b = (k+1)*c*(32*b) := by ring
      _ ≤ (k+1)*c*c := mul_le_mul_of_nonneg_left h32 (by positivity)
      _ ≤ (k+2)*c^2 := by simpa [pow_two, mul_assoc] using
        mul_le_mul_of_nonneg_right (show k+1 ≤ k+2 by linarith) (sq_nonneg c)
      _ = (N-1)*b*b := by rw [h₂]; ring
  · have hR : (k+2)*N/4 ≤ (23/32)^2*((k+1)*(N-1)) := calc
      _ ≤ (2*(k+1))*N/4 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by norm_num)
      _ ≤ (2*(k+1))*((33/32)*(N-1))/4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by norm_num)
      _ ≤ _ := by nlinarith only [mul_nonneg hK1.le hN1.le]
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ hK1
    calc
      (k+1)*((k+2)/2*c)^2 = ((k+2)*N/4)*((N-1)*a^2) := by
        linear_combination ((k+2)/4)*hp
      _ ≤ (23/32)^2*((k+1)*(N-1))*((N-1)*a^2) :=
        mul_le_mul_of_nonneg_right hR (by positivity)
      _ = (k+1)*((23/32)*((N-1)*a))^2 := by ring

lemma sparse_avg_bound (hn : Odd n) (m : ℕ) (hm : 4096*m ≤ n)
    (ξ : Fin n → ZMod n) (hξ : #(supp ξ) = m) :
    ‖avg ξ‖ ≤ (7/8 : ℝ)^m / binRoot n m := by
  induction m using Nat.twoStepInduction generalizing ξ with
  | zero =>
    simpa [binRoot] using avg_norm_le_one ξ
  | one =>
    rw [avg_single ξ hξ, norm_zero]
    exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
  | more m ih₀ ih₁ =>
    let k : ℝ := m
    let N : ℝ := (n : ℝ) - k
    let a := binRoot n m
    let b := binRoot n (m+1)
    let c := binRoot n (m+2)
    have hmn : m+2 ≤ n := by omega
    have ha : 0 < a := binRoot_pos (by omega)
    have hb : 0 < b := binRoot_pos (by omega)
    have hc : 0 < c := binRoot_pos hmn
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hN : 4096*(k+2) ≤ N + k := by
      dsimp [N,k]
      rw [sub_add_cancel]
      exact_mod_cast hm
    have hN1 : 0 < N-1 := by linarith
    have h₁ : (k+1)*b^2 = N*a^2 := binRoot_succ (by omega)
    have h₂ : (k+2)*c^2 = (N-1)*b^2 := by
      simpa [k,N,b,c,Nat.cast_add,sub_sub,one_add_one_eq_two,add_assoc] using (binRoot_succ (n:=n) (k:=m+1) (by omega))
    obtain ⟨_, _, r₁, r₂⟩ := sparse_ratios hk hN ha hb hc h₁ h₂
    let q : ℝ := 7 / 8
    have hq : 0 ≤ q := by norm_num [q]
    have hD := avg_sparse_bound_step hn ξ hξ (A := q^(m+1)/b) (B := q^m/a)
      (by positivity) (by positivity) (fun η he ↦ ih₁ (by omega) η he)
      (fun η he ↦ ih₀ (by omega) η he)
    have hcst : (((n+1-(m+2) : ℕ) : ℝ)) = N-1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]
      simp [N,k]
      ring
    rw [hcst, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hD
    change ‖avg ξ‖ ≤ q^(m+2)/c
    apply (le_div_iff₀ hc).mpr
    apply le_of_mul_le_mul_left _ hN1
    calc
      (N-1)*(‖avg ξ‖*c) = c*((N-1)*‖avg ξ‖) := by ring
      _ ≤ c*((k+1)*(q^(m+1)/b)+(k+2)/2*(q^m/a)) :=
        mul_le_mul_of_nonneg_left hD hc.le
      _ = ((k+1)*c)*(q^(m+1)/b)+((k+2)/2*c)*(q^m/a) := by ring
      _ ≤ (((N-1)*b)/32)*(q^(m+1)/b)+((23/32)*((N-1)*a))*(q^m/a) :=
        add_le_add (mul_le_mul_of_nonneg_right r₁ (by positivity))
          (mul_le_mul_of_nonneg_right r₂ (by positivity))
      _ = (N-1)*(q^(m+1)/32 + (23/32)*q^m) := by field_simp
      _ ≤ (N-1)*q^(m+2) := by
        apply mul_le_mul_of_nonneg_left _ hN1.le
        rw [pow_succ q (m+1), pow_succ q m]
        norm_num [q]
        nlinarith only [pow_nonneg hq m]

lemma sparse_square_bound (m : ℕ) (hm : 4096*m ≤ n) :
    squareMass n m ≤ (9/8 : ℝ)^m * binRoot n m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [squareMass_zero, binRoot]
  | one => rw [squareMass_one]; exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  | more m ih₀ ih₁ =>
    let k : ℝ := m
    let N : ℝ := (n : ℝ) - k
    let a := binRoot n m
    let b := binRoot n (m+1)
    let c := binRoot n (m+2)
    have hmn : m+2 ≤ n := by omega
    have ha : 0 < a := binRoot_pos (by omega)
    have hb : 0 < b := binRoot_pos (by omega)
    have hc : 0 < c := binRoot_pos hmn
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hN : 4096*(k+2) ≤ N + k := by
      dsimp [N,k]
      rw [sub_add_cancel]
      exact_mod_cast hm
    have hN0 : 0 ≤ N := by linarith
    have hK2 : 0 < k+2 := by positivity
    have h₁ : (k+1)*b^2 = N*a^2 := binRoot_succ (by omega)
    have h₂ : (k+2)*c^2 = (N-1)*b^2 := by
      simpa [k,N,b,c,Nat.cast_add,sub_sub,one_add_one_eq_two,add_assoc] using (binRoot_succ (n:=n) (k:=m+1) (by omega))
    obtain ⟨r₁, r₂, _, _⟩ := sparse_ratios hk hN ha hb hc h₁ h₂
    let q : ℝ := 9 / 8
    have hq : 0 ≤ q := by norm_num [q]
    change squareMass n (m+2) ≤ q^(m+2)*c
    apply le_of_mul_le_mul_left _ hK2
    calc
      (k+2)*squareMass n (m+2) =
          2*(k+1)*squareMass n (m+1)+N*squareMass n m := squareMass_recurrence hmn
      _ ≤ 2*(k+1)*(q^(m+1)*b)+N*(q^m*a) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih₁ (by omega)) (by positivity))
          (mul_le_mul_of_nonneg_left (ih₀ (by omega)) hN0)
      _ ≤ ((k+2)*c)*(q^(m+1)/16+q^m) := by
        have hb' : 2*(k+1)*b ≤ (k+2)*c/16 := by
          calc
            _ ≤ 2*(k+2)*b := mul_le_mul_of_nonneg_right (by linarith) hb.le
            _ = (k+2)/16*(32*b) := by ring
            _ ≤ (k+2)/16*c := mul_le_mul_of_nonneg_left r₁ (by positivity)
            _ = _ := by ring
        nlinarith only [mul_le_mul_of_nonneg_right hb' (pow_nonneg hq (m+1)),
          mul_le_mul_of_nonneg_right r₂ (pow_nonneg hq m)]
      _ ≤ (k+2)*(q^(m+2)*c) := by
        rw [show (k+2)*(q^(m+2)*c) = ((k+2)*c)*q^(m+2) by ring]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [pow_succ q (m+1), pow_succ q m]
        norm_num [q]
        nlinarith only [pow_nonneg hq m]

lemma sparse_cube_bound (hn : Odd n) {m : ℕ} (hm : 4096*m ≤ n) :
    (∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ (supp ξ).card = m), ‖avg ξ‖ ^ 3) ≤
      (63/64 : ℝ)^m := by
  have hB : 0 < binRoot n m := binRoot_pos (by omega)
  have hq : 0 ≤ (7/8 : ℝ)^m / binRoot n m := by positivity
  calc
    _ ≤ ∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ (supp ξ).card = m),
        ((7/8 : ℝ)^m / binRoot n m) * ‖avg ξ‖^2 := by
      refine sum_le_sum fun ξ hξ ↦ ?_
      simpa [pow_succ, mul_comm] using mul_le_mul_of_nonneg_right
        (sparse_avg_bound hn m hm ξ (mem_filter.mp hξ).2) (sq_nonneg ‖avg ξ‖)
    _ = ((7/8 : ℝ)^m / binRoot n m) * squareMass n m := by rw [squareMass, mul_sum]
    _ ≤ ((7/8 : ℝ)^m / binRoot n m) * ((9/8 : ℝ)^m * binRoot n m) :=
      mul_le_mul_of_nonneg_left (sparse_square_bound m hm) hq
    _ = (63/64 : ℝ)^m := by rw [show (63/64 : ℝ) = (7/8)*(9/8) by norm_num, mul_pow]; field_simp

end SparseDecay

section Profiles

variable {ι κ β : Type*} [Fintype ι] [Fintype κ] [Fintype β]

noncomputable def profile (g : ι → β) (b : β) : ℕ :=
  #(univ.filter fun i ↦ g i = b)

omit [Fintype β] in
lemma profile_card (g : ι → β) (b : β) [Fintype {i // g i = b}] :
    profile g b = Fintype.card {i // g i = b} := (Fintype.card_subtype _).symm

lemma sum_profile (g : ι → β) : (∑ b, profile g b) = Fintype.card ι := by
  exact (card_eq_sum_card_fiberwise (f:=g) (s:=univ) (t:=univ) (by simp)).symm

omit [Fintype β] in
lemma profile_le (g : ι → β) (b : β) : profile g b ≤ Fintype.card ι := card_le_univ _

omit [Fintype β] in
lemma profile_reindex (g : ι → β) (e : κ ≃ ι) : profile (g ∘ e) = profile g := by
  funext b
  rw [profile_card, profile_card]
  exact Fintype.card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl)

lemma prod_profile {R : Type*} [CommMonoid R] (g : ι → β) (z : β → R) :
    (∏ i, z (g i)) = ∏ b, z b ^ profile g b := by
  rw [← Finset.prod_fiberwise' univ g z]
  simp [profile, prod_const]

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq β]

noncomputable def profileClass (ι : Type*) [Fintype ι] (a : β → ℕ) : Finset (ι → β) :=
  univ.filter fun v ↦ profile v = a

omit [DecidableEq ι] [DecidableEq β] in
@[simp] lemma mem_profileClass {a : β → ℕ} {v : ι → β} :
    v ∈ profileClass ι a ↔ profile v = a := by simp [profileClass]

-- A bijection preserving the colors is a product of bijections on fibers.
def fiberBijections (v : ι → β) (w : κ → β) :
    {e : ι ≃ κ // ∀ i, w (e i) = v i} ≃ (∀ b : β, {i // v i = b} ≃ {j // w j = b}) where
  toFun e b :=
    { toFun := fun i ↦ ⟨e.1 i, (e.2 i).trans i.2⟩
      invFun := fun j ↦ ⟨e.1.symm j, by rw [← e.2, e.1.apply_symm_apply]; exact j.2⟩
      left_inv := fun i ↦ Subtype.ext (e.1.symm_apply_apply i)
      right_inv := fun j ↦ Subtype.ext (e.1.apply_symm_apply j) }
  invFun s :=
    ⟨(Equiv.sigmaFiberEquiv v).symm.trans
        ((Equiv.sigmaCongrRight s).trans (Equiv.sigmaFiberEquiv w)),
      fun i ↦ (s (v i) ⟨i, rfl⟩).2⟩
  left_inv e := Subtype.ext (Equiv.ext fun i ↦ rfl)
  right_inv s := by
    funext b
    apply Equiv.ext
    intro i
    obtain ⟨i, rfl⟩ := i
    rfl

noncomputable def profileEquiv (v : ι → β) (w : κ → β) (h : profile v = profile w) :
    {e : ι ≃ κ // ∀ i, w (e i) = v i} :=
  (fiberBijections v w).symm fun b ↦ Fintype.equivOfCardEq (by
    rw [← profile_card v b, ← profile_card w b, h])

lemma avg_eq_of_profile_eq {v w : Fin n → ZMod n} (h : profile v = profile w) :
    avg v = avg w := by
  let e := profileEquiv v w h
  have he : w ∘ e.1 = v := funext e.2
  rw [← he, avg_reindex]

lemma card_push_fiber (v : ι → β) (w : κ → β) (h : profile w = profile v) :
    #{e : ι ≃ κ | v ∘ e.symm = w} = ∏ b, (profile v b).factorial := by
  let E : {e : ι ≃ κ // v ∘ e.symm = w} ≃ {e : ι ≃ κ // ∀ i, w (e i) = v i} :=
    Equiv.subtypeEquivRight fun e ↦ ⟨fun hw i ↦ by simpa using (congrFun hw (e i)).symm,
      fun he ↦ by funext j; simpa using (he (e.symm j)).symm⟩
  rw [← Fintype.card_subtype, Fintype.card_congr E, Fintype.card_congr (fiberBijections v w),
    Fintype.card_pi]
  exact prod_congr rfl fun b _ ↦ by
    let g := Fintype.equivOfCardEq
      (show Fintype.card {i // v i = b} = Fintype.card {j // w j = b} by
        rw [← profile_card v b, ← profile_card w b, h])
    rw [Fintype.card_equiv g, ← profile_card v b]

lemma sum_push_profile {R : Type*} [Semiring R] (v : ι → β) (f : (κ → β) → R) :
    (∑ e : ι ≃ κ, f (v ∘ e.symm)) =
      ((∏ b, (profile v b).factorial : ℕ) : R) * ∑ w ∈ profileClass κ (profile v), f w := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun e : ι ≃ κ ↦ v ∘ e.symm)
    (t := profileClass κ (profile v)) (fun e _ ↦ mem_profileClass.mpr (profile_reindex v e.symm)),
    mul_sum]
  refine sum_congr rfl fun w hw ↦ ?_
  calc
    _ = ∑ e ∈ univ.filter (fun e : ι ≃ κ ↦ v ∘ e.symm = w), f w :=
      sum_congr rfl fun e he ↦ congrArg f (mem_filter.mp he).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_push_fiber v w (mem_profileClass.mp hw)]

lemma profileClass_factorial (v : ι → β) (e : ι ≃ κ) :
    (∏ b, (profile v b).factorial) * #(profileClass κ (profile v)) = (Fintype.card ι).factorial := by
  simpa [Fintype.card_equiv e] using (sum_push_profile v (fun _ : κ → β ↦ (1 : ℕ))).symm

noncomputable def profiles (ι β : Type*) [Fintype ι] [Fintype β] [DecidableEq ι] : Finset (β → ℕ) :=
  (univ : Finset (ι → β)).image profile

omit [DecidableEq β] in
lemma sum_by_profile {R : Type*} [AddCommMonoid R] (f : (ι → β) → R) :
    (∑ v, f v) = ∑ a ∈ profiles ι β, ∑ v ∈ profileClass ι a, f v := by
  symm
  calc
    _ = ∑ a ∈ profiles ι β, ∑ v ∈ (univ : Finset (ι → β)).filter (fun v ↦ profile v = a), f v := by
      refine sum_congr rfl fun a _ ↦ sum_congr ?_ (fun _ _ ↦ rfl)
      ext v
      simp
    _ = _ := sum_fiberwise_of_maps_to (g := profile)
      (fun v _ ↦ mem_image_of_mem profile (mem_univ v)) f

lemma sum_coeff_profile (ξ : Fin n → ZMod n) :
    (∑ v ∈ profileClass (ZMod n) (profile ξ), phase v id) =
      (#(profileClass (ZMod n) (profile ξ)) : ℂ) * avg ξ := by
  have h : coeff ξ = ((∏ b, (profile ξ b).factorial : ℕ) : ℂ) *
      ∑ v ∈ profileClass (ZMod n) (profile ξ), phase v id := by
    rw [← sum_push_profile ξ (fun v : ZMod n → ZMod n ↦ phase v id)]
    unfold coeff
    refine sum_congr rfl fun e _ ↦ ?_
    change (∏ i, ZMod.stdAddChar (ξ i * e i)) =
      ∏ x : ZMod n, ZMod.stdAddChar (ξ (e.symm x) * x)
    calc
      _ = ∏ i, ZMod.stdAddChar (ξ (e.symm (e i)) * e i) :=
        prod_congr rfl fun i _ ↦ by rw [e.symm_apply_apply]
      _ = _ := e.prod_comp (fun x ↦ ZMod.stdAddChar (ξ (e.symm x) * x))
  let D : ℕ := ∏ b, (profile ξ b).factorial
  let O := #(profileClass (ZMod n) (profile ξ))
  have hN : D * O = n.factorial := by
    simpa only [Fintype.card_fin] using profileClass_factorial ξ (ZMod.finEquiv n)
  have hN' : (D : ℂ) * (O : ℂ) = (n.factorial : ℂ) := by exact_mod_cast hN
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  change _ = (O : ℂ) * (coeff ξ / (n.factorial : ℂ))
  rw [h]
  change _ = (O : ℂ) * ((D : ℂ) * _ / (n.factorial : ℂ))
  rw [mul_div_assoc, ← mul_assoc, mul_comm (O : ℂ), hN']
  field_simp

end Profiles

section Torus

noncomputable def fourierLinear (z : ZMod n → ℂ) (x : ZMod n) : ℂ :=
  ∑ b, z b * ZMod.stdAddChar (b*x)

lemma cast_norm_sq (z : ℂ) : (↑(‖z‖^2) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.sq_norm, Complex.mul_conj]

lemma char_pair (a b x : ZMod n) :
    ZMod.stdAddChar (a*x) * (starRingEnd ℂ) (ZMod.stdAddChar (b*x)) =
      ZMod.stdAddChar ((a-b)*x) := by
  have h : (starRingEnd ℂ) (ZMod.stdAddChar (b*x)) = ZMod.stdAddChar (-(b*x)) := by
    change star _ = _
    simpa only [neg_neg] using char_conj (-(b*x))
  rw [h, ← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma fourierLinear_parseval (z : ZMod n → ℂ) :
    (∑ x, ‖fourierLinear z x‖^2) = (n : ℝ) * ∑ b, ‖z b‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast, cast_norm_sq]
  calc
    _ = ∑ x : ZMod n, ∑ a : ZMod n, ∑ b : ZMod n,
        (z a * (starRingEnd ℂ) (z b)) * ZMod.stdAddChar ((a-b)*x) := by
      refine sum_congr rfl fun x _ ↦ ?_
      rw [fourierLinear, map_sum, sum_mul]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [map_mul (starRingEnd ℂ) (z b), ← char_pair]
      ring
    _ = ∑ a : ZMod n, ∑ b : ZMod n, ∑ x : ZMod n,
        (z a * (starRingEnd ℂ) (z b)) * ZMod.stdAddChar ((a-b)*x) := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ ↦ sum_comm
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      simp_rw [← mul_sum, mul_comm (_ - _), orthogonal, sub_eq_zero]
      rw [sum_eq_single a]
      · simp [mul_comm]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

lemma fourierLinear_product_bound (z : ZMod n → ℂ) (hz : ∑ b, ‖z b‖^2 = 1) :
    ‖∏ x, fourierLinear z x‖ ≤ 1 := by
  have hn : (0:ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hmean := Real.geom_mean_le_arith_mean (univ : Finset (ZMod n))
    (fun _ ↦ (1:ℝ)) (fun x ↦ ‖fourierLinear z x‖^2)
    (by simp) (by simpa [ZMod.card] using hn) (by intros; positivity)
  have h : (∏ x, ‖fourierLinear z x‖^2) ^ (n:ℝ)⁻¹ ≤ 1 := by
    simpa [ZMod.card, fourierLinear_parseval, hz, hn.ne'] using hmean
  have hm := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h hn.le
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hn.ne', Real.rpow_one,
    Real.one_rpow] at hm
  rw [norm_prod]
  apply le_of_sq_le_sq _ zero_le_one
  rwa [← prod_pow, one_pow]

lemma sum_phase_right {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ZMod p) :
    (∑ t : ι → ZMod p, phase a t) = if a = 0 then (p:ℂ)^(Fintype.card ι) else 0 := by
  unfold phase
  rw [← Fintype.prod_sum (fun i (x : ZMod p) ↦ ZMod.stdAddChar (a i*x))]
  simp_rw [mul_comm (a _), orthogonal]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h'
      exact h (funext h')
    exact prod_eq_zero (mem_univ i) (if_neg hi)

noncomputable def profileProbability (n : ℕ) (a : ZMod n → ℕ) [NeZero n] : ℝ :=
  ∏ b, ((a b : ℝ)/n) ^ a b

lemma profileProbability_pos (a : ZMod n → ℕ) : 0 < profileProbability n a := by
  unfold profileProbability
  apply prod_pos
  intro b _
  by_cases h : a b = 0
  · simp [h]
  · apply pow_pos
    exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero h)
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))

lemma cardProfile_fin_zmod (a : ZMod n → ℕ) :
    #(profileClass (Fin n) a) = #(profileClass (ZMod n) a) := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  apply Fintype.card_congr
  apply (Equiv.arrowCongr (ZMod.finEquiv n) (Equiv.refl (ZMod n))).subtypeEquiv
  intro v
  simp only [mem_profileClass]
  change profile v = a ↔ profile (v ∘ (ZMod.finEquiv n).toEquiv.symm) = a
  rw [profile_reindex]


-- A finite roots-of-unity replacement for the coefficient extraction
-- in Eberhard, Manners and Mrazović, arXiv:1510.05987, Section 4.
lemma norm_avg_profile (ξ : Fin n → ZMod n) :
    (#(profileClass (Fin n) (profile ξ)) : ℝ) * ‖avg ξ‖ *
      √(profileProbability n (profile ξ)) ≤ 1 := by
  let a := profile ξ
  let r : ZMod n → ℝ := fun b ↦ √((a b : ℝ)/n)
  let q := n + 1
  have : NeZero q := ⟨Nat.succ_ne_zero n⟩
  let w : (ZMod n → ZMod q) → ZMod n → ℂ :=
    fun t b ↦ (r b : ℂ) * ZMod.stdAddChar (t b)
  let A : ZMod n → ZMod q := fun b ↦ (a b : ZMod q)
  let R : (ZMod n → ℕ) → ℂ := fun d ↦ ∏ b, (r b : ℂ)^d b
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hw (t : ZMod n → ZMod q) : ∑ b, ‖w t b‖^2 = 1 := by
    have hr (b : ZMod n) : (r b)^2 = (a b : ℝ)/n := Real.sq_sqrt (by positivity)
    have hnonneg (b : ZMod n) : 0 ≤ r b := Real.sqrt_nonneg _
    simp only [w, norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hnonneg _), hr]
    rw [← sum_div, ← Nat.cast_sum]
    have ha : ∑ b, a b = n := by simpa only [Fintype.card_fin] using sum_profile ξ
    rw [ha, div_self hn]
  have hprod (t : ZMod n → ZMod q) :
      (∏ x, fourierLinear (w t) x) =
        ∑ v : ZMod n → ZMod n, R (profile v) * phase (fun b ↦ (profile v b : ZMod q)) t *
          phase v id := by
    simp only [fourierLinear, Fintype.prod_sum, phase, id_eq, w]
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [prod_mul_distrib]
    rw [prod_profile v (fun b ↦ (r b : ℂ)),
      prod_profile v (fun b ↦ ZMod.stdAddChar (t b))]
    simp [R, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have htest (v : ZMod n → ZMod n) :
      ((fun b ↦ (profile v b : ZMod q)) - A) = 0 ↔ profile v = a := by
    rw [sub_eq_zero]
    constructor
    · intro h
      funext b
      have hb := congrFun h b
      change (profile v b : ZMod q) = (a b : ZMod q) at hb
      have h₁ : profile v b < q := by
        exact Nat.lt_succ_of_le (by simpa [ZMod.card] using profile_le v b)
      have h₂ : a b < q := Nat.lt_succ_of_le (by simpa [a] using profile_le ξ b)
      simpa only [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] using congrArg ZMod.val hb
    · intro h
      rw [h]
  have hsum :
      (∑ t : ZMod n → ZMod q, (∏ x, fourierLinear (w t) x) * phase (-A) t) =
        (q:ℂ)^n * R a * (#(profileClass (ZMod n) a) : ℂ) * avg ξ := by
    simp_rw [hprod, sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ v : ZMod n → ZMod n, (R (profile v) * phase v id) *
          ∑ t : ZMod n → ZMod q, phase ((fun b ↦ (profile v b : ZMod q)) - A) t := by
        refine sum_congr rfl fun v _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun t _ ↦ ?_
        rw [sub_eq_add_neg, phase_add]
        ring
      _ = (q:ℂ)^n * R a * ∑ v ∈ profileClass (ZMod n) a, phase v id := by
        rw [mul_sum, profileClass, sum_filter]
        refine sum_congr (by ext v; simp) fun v _ ↦ ?_
        rw [sum_phase_right (p := q) ((fun b ↦ (profile v b : ZMod q)) - A)]
        simp only [htest v, ZMod.card]
        split_ifs with h
        · rw [h]; ring
        · simp
      _ = _ := by
        rw [sum_coeff_profile]
        ring
  have hr : ‖R a‖ = √(profileProbability n a) := by
    have hsq : ‖R a‖^2 = profileProbability n a := by
      simp only [R, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), r, profileProbability, ← prod_pow]
      refine prod_congr rfl fun b _ ↦ ?_
      rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (by positivity)]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hbound :
      ‖∑ t : ZMod n → ZMod q, (∏ x, fourierLinear (w t) x) * phase (-A) t‖ ≤ (q:ℝ)^n :=
    calc
      _ ≤ ∑ t : ZMod n → ZMod q, ‖(∏ x, fourierLinear (w t) x) * phase (-A) t‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : ZMod n → ZMod q, (1:ℝ) := by
        refine sum_le_sum fun t _ ↦ ?_
        simpa only [norm_mul, norm_phase, mul_one] using fourierLinear_product_bound (w t) (hw t)
      _ = _ := by simp [ZMod.card]
  rw [hsum, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast, hr] at hbound
  rw [cardProfile_fin_zmod]
  apply le_of_mul_le_mul_left _ (show 0 < (q : ℝ)^n by positivity)
  nlinarith only [hbound]

end Torus

section ProfileWeights

lemma geom_bound {t : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) (N : ℕ) :
    (∑ k ∈ range N, t^k) ≤ (1-t)⁻¹ := by
  simpa only [Nat.Ico_zero_eq_range, pow_zero, one_div] using
    (geom_sum_Ico_le_of_lt_one (m := 0) (n := N) ht ht₁)

noncomputable def profileSupp (a : ZMod n → ℕ) : Finset (ZMod n) :=
  univ.filter fun b ↦ a b ≠ 0

@[simp] lemma mem_profileSupp {a : ZMod n → ℕ} {b : ZMod n} :
    b ∈ profileSupp a ↔ a b ≠ 0 := by simp [profileSupp]

lemma profile_data {a : ZMod n → ℕ} (ha : a ∈ profiles (Fin n) (ZMod n)) :
    (∑ b, a b) = n ∧ ∀ b, a b ≤ n := by
  obtain ⟨v, _, rfl⟩ := mem_image.mp ha
  constructor
  · simpa only [Fintype.card_fin] using sum_profile v
  · intro b
    simpa only [Fintype.card_fin] using profile_le v b

lemma sum_weights_le_product (T : Finset (ZMod n → ℕ))
    (hT : ∀ a ∈ T, ∀ b, a b ≤ n) (f : ZMod n → ℕ → ℝ)
    (hf : ∀ b k, 0 ≤ f b k) :
    (∑ a ∈ T, ∏ b, f b (a b)) ≤ ∏ b, ∑ k ∈ range (n+1), f b k := by
  rw [Finset.prod_univ_sum]
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact Fintype.mem_piFinset.mpr fun b ↦ mem_range.mpr (Nat.lt_succ_of_le (hT a ha b))
  · intros
    exact prod_nonneg fun b _ ↦ hf b _

lemma card_supported_profiles (S : Finset (ZMod n)) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    (#((profiles (Fin n) (ZMod n)).filter (fun a ↦ profileSupp a ⊆ S)) : ℝ) * t^n
       ≤ ((1-t)⁻¹)^S.card := by
  let T := (profiles (Fin n) (ZMod n)).filter (fun a ↦ profileSupp a ⊆ S)
  let f : ZMod n → ℕ → ℝ := fun b k ↦ if b ∈ S ∨ k = 0 then t^k else 0
  have hT (a : ZMod n → ℕ) (ha : a ∈ T) (b : ZMod n) : a b ≤ n :=
    (profile_data (mem_filter.mp ha).1).2 b
  have hsum : (∑ a ∈ T, ∏ b, f b (a b)) = (#T : ℝ) * t^n := by
    calc
      _ = ∑ _a ∈ T, t^n := by
        refine sum_congr rfl fun a ha ↦ ?_
        have hsup := (mem_filter.mp ha).2
        have hmass := (profile_data (mem_filter.mp ha).1).1
        calc
          _ = ∏ b, t^(a b) := by
            refine prod_congr rfl fun b _ ↦ ?_
            by_cases h : a b = 0
            · simp [f, h]
            · simp [f, hsup (mem_profileSupp.mpr h)]
          _ = _ := by rw [prod_pow_eq_pow_sum, hmass]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hGeom := geom_bound ht.le ht₁ (n+1)
  have hprod :
      (∏ b : ZMod n, ∑ k ∈ range (n+1), f b k) ≤
        ∏ b : ZMod n, if b ∈ S then (1-t)⁻¹ else 1 := by
    apply prod_le_prod (fun b _ ↦ sum_nonneg fun k _ ↦ by
      by_cases h : b ∈ S ∨ k = 0 <;> simp [f,h, ht.le, pow_nonneg])
    intro b _
    by_cases h : b ∈ S
    · simpa only [f, h, true_or, if_true] using hGeom
    · rw [sum_eq_single 0]
      · simp [f,h]
      · intro k _ hk
        simp [f,h,hk]
      · simp
  calc
    (#T : ℝ) * t^n ≤ _ := hsum.symm.le.trans (sum_weights_le_product T hT f
      (fun b k ↦ by by_cases h : b ∈ S ∨ k = 0 <;> simp [f,h, ht.le, pow_nonneg]))
    _ ≤ _ := hprod
    _ = _ := by rw [← prod_filter, filter_univ_mem, prod_const]

lemma sum_profile_powers {t d : ℝ} (ht : 0 < t) (ht₁ : t < 1) (hd : 0 ≤ d) :
    t^n * (∑ a ∈ profiles (Fin n) (ZMod n), d^(profileSupp a).card) ≤ (1+d/(1-t))^n := by
  let f : ZMod n → ℕ → ℝ := fun _ k ↦ t^k * if k = 0 then 1 else d
  have hF (a : ZMod n → ℕ) (ha : a ∈ profiles (Fin n) (ZMod n)) :
      t^n * d^(profileSupp a).card = ∏ b, f b (a b) := by
    have h1 : t^n = ∏ b : ZMod n, t^(a b) := by rw [prod_pow_eq_pow_sum, (profile_data ha).1]
    have h2 : d^(profileSupp a).card = ∏ b : ZMod n, if a b = 0 then 1 else d := by
      rw [profileSupp, ← prod_const, prod_filter]
      refine prod_congr rfl fun b _ ↦ ?_
      by_cases h : a b=0 <;> simp [h]
    rw [h1,h2,prod_mul_distrib]
  rw [mul_sum, sum_congr rfl hF]
  have hGeom := geom_bound ht.le ht₁ (n+1)
  have hpos (b : ZMod n) (k : ℕ) : 0 ≤ f b k := by
    apply mul_nonneg (pow_nonneg ht.le _)
    split_ifs <;> positivity
  have hinner (b : ZMod n) : (∑ k ∈ range (n+1), f b k) ≤ 1+d/(1-t) := calc
    _ ≤ ∑ k ∈ range (n+1), ((if k = 0 then 1 else 0) + t^k*d) := by
      refine sum_le_sum fun k _ ↦ ?_
      by_cases h : k = 0 <;> simp [f,h,hd]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_filter]
      have h0 : (range (n+1)).filter (fun k ↦ k = 0) = {0} := by ext k; aesop
      rw [h0, sum_singleton, div_eq_mul_inv, mul_comm d]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hGeom hd) _
  calc
    _ ≤ ∏ b : ZMod n, ∑ k ∈ range (n+1), f b k :=
      sum_weights_le_product _ (fun a ha ↦ (profile_data ha).2) f hpos
    _ ≤ ∏ _ : ZMod n, (1+d/(1-t)) :=
      prod_le_prod (fun b _ ↦ sum_nonneg fun k _ ↦ hpos b k) (fun b _ ↦ hinner b)
    _ = _ := by simp [ZMod.card]

lemma factorial_mode (a b : ℕ) :
    (a:ℝ)^b / (b.factorial : ℝ) ≤ (a:ℝ)^a / (a.factorial : ℝ) := by
  let f : ℕ → ℝ := fun k ↦ (a:ℝ)^k / (k.factorial : ℝ)
  have hpos (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  have hstep (k : ℕ) : f (k+1) = f k * ((a:ℝ)/(↑k+1)) := by
    dsimp [f]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    field_simp
  change f b ≤ f a
  rcases le_total b a with h | h
  · have hmono : ∀ j, b ≤ j → j ≤ a → f b ≤ f j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ ↦ le_rfl
      | succ j hj ih =>
        intro hja
        refine (ih (by omega)).trans ?_
        rw [hstep]
        apply le_mul_of_one_le_right (hpos j)
        apply (one_le_div (by positivity : (0:ℝ) < ↑j+1)).mpr
        exact_mod_cast hja
    exact hmono a h le_rfl
  · have hanti : ∀ j, a ≤ j → f j ≤ f a := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        refine le_trans ?_ ih
        rw [hstep]
        apply mul_le_of_le_one_right (hpos j)
        apply (div_le_one (by positivity : (0:ℝ) < ↑j+1)).mpr
        exact_mod_cast (show a ≤ j+1 by omega)
    exact hanti b h

noncomputable def profileMass (p : ZMod n → ℝ) (b : ZMod n → ℕ) : ℝ :=
  (#(profileClass (Fin n) b) : ℝ) * ∏ r, p r ^ b r

lemma profileMass_sum (p : ZMod n → ℝ) (hp : ∑ b, p b = 1) :
    (∑ b ∈ profiles (Fin n) (ZMod n), profileMass p b) = 1 := by
  have hprod (v : Fin n → ZMod n) := prod_profile v p
  have h : (∑ v : Fin n → ZMod n, ∏ i, p (v i)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) b ↦ p b)]
    simp [hp]
  rw [← h, sum_by_profile]
  refine sum_congr rfl fun b _ ↦ ?_
  unfold profileMass
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun v hv ↦ by rw [hprod, mem_profileClass.mp hv]

lemma profileMass_factorial (a b : ZMod n → ℕ) (hb : b ∈ profiles (Fin n) (ZMod n)) :
    profileMass (fun r ↦ (a r : ℝ)/n) b =
      ((n.factorial : ℝ)/(n:ℝ)^n) * ∏ r, (a r : ℝ)^b r / ((b r).factorial : ℝ) := by
  have hmass := (profile_data hb).1
  have hO : (∏ r, ((b r).factorial : ℝ)) * (#(profileClass (Fin n) b) : ℝ) = n.factorial := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp hb
    exact_mod_cast (show (∏ r, (profile v r).factorial) * #(profileClass (Fin n) (profile v)) =
      n.factorial by simpa only [Fintype.card_fin] using profileClass_factorial v (Equiv.refl _))
  have hf : (∏ r, ((b r).factorial : ℝ)) ≠ 0 := by positivity
  have hO' := (eq_div_iff hf).mpr (show _ = _ from (mul_comm _ _).trans hO)
  unfold profileMass
  rw [hO']
  simp only [div_pow, prod_div_distrib, prod_pow_eq_pow_sum, hmass]
  ring

lemma profile_mass_mode (a b : ZMod n → ℕ) (ha : a ∈ profiles (Fin n) (ZMod n))
    (hb : b ∈ profiles (Fin n) (ZMod n)) :
    profileMass (fun r ↦ (a r : ℝ)/n) b ≤ profileMass (fun r ↦ (a r : ℝ)/n) a := by
  rw [profileMass_factorial _ _ hb, profileMass_factorial _ _ ha]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact prod_le_prod (fun _ _ ↦ by positivity) (fun r _ ↦ factorial_mode (a r) (b r))

lemma profileProbability_lower (a : ZMod n → ℕ) (ha : a ∈ profiles (Fin n) (ZMod n))
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    t^n * (1-t)^(profileSupp a).card ≤
      (#(profileClass (Fin n) a) : ℝ) * profileProbability n a := by
  let S := profileSupp a
  let T := (profiles (Fin n) (ZMod n)).filter (fun b ↦ profileSupp b ⊆ S)
  let p : ZMod n → ℝ := fun b ↦ (a b : ℝ)/n
  let E := profileMass p a
  have hE : 0 ≤ E := mul_nonneg (by positivity) (profileProbability_pos a).le
  have hp : ∑ b, p b = 1 := by
    dsimp [p]
    rw [← sum_div, ← Nat.cast_sum, (profile_data ha).1, div_self]
    exact_mod_cast NeZero.ne n
  have hT : (∑ b ∈ T, profileMass p b) = 1 := by
    rw [← profileMass_sum p hp]
    dsimp [T]
    rw [sum_filter]
    refine sum_congr rfl fun b hb ↦ ?_
    split_ifs with h
    · rfl
    · have hx : ∃ r ∈ profileSupp b, r ∉ S := by
        by_contra! hx
        exact h hx
      obtain ⟨r, hrb, hra⟩ := hx
      have h₁ : b r ≠ 0 := mem_profileSupp.mp hrb
      have h₂ : a r = 0 := by simpa only [S, mem_profileSupp, not_not] using hra
      have h₃ : p r ^ b r = 0 := by simp [p,h₂, zero_pow h₁]
      have hz : (∏ b', p b' ^ b b') = 0 := prod_eq_zero (mem_univ r) h₃
      simp [profileMass, hz]
  have hC : 1 ≤ (#T : ℝ) * E := by
    rw [← hT, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun b hb ↦ profile_mass_mode a b ha (mem_filter.mp hb).1
  change t^n*(1-t)^S.card ≤ E
  have hN : (1-t : ℝ) ≠ 0 := by linarith
  calc
    t^n*(1-t)^S.card ≤ (((#T : ℝ) * E)*t^n)*(1-t)^S.card := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
        (pow_nonneg ht.le n)) (pow_nonneg (by linarith : 0 ≤ 1-t) S.card)
      simpa only [one_mul] using hh
    _ = E*((#T : ℝ)*t^n)*(1-t)^S.card := by ring
    _ ≤ E*((1-t)⁻¹)^S.card*(1-t)^S.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (card_supported_profiles S ht ht₁) hE)
        (pow_nonneg (by linarith) _)
    _ = E := by rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hN), mul_one]

end ProfileWeights

end OMA.Green97Minor

namespace OMA.Green97Minor

open Finset Filter
open scoped BigOperators Classical Topology

variable {n : ℕ} [NeZero n]

def dense {β : Type*} (n : ℕ) (a : β → ℕ) : Prop :=
  ∀ b, 4096 * a b ≤ 4095 * n

-- A positive count bounded away from n has uniformly small individual weight.
lemma fraction_pow_small {r d : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (hd : 0 < d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ∀ a : ℕ, 0 < a →
      (a : ℝ)/n ≤ r → ((a : ℝ)/n)^a ≤ d := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁) d hd
  obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ)/d)
  refine ⟨N, fun n hn hn₀ a ha har ↦ ?_⟩
  have hpos : 0 ≤ (a : ℝ)/n := by positivity
  by_cases h : K ≤ a
  · have h' := hK a h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr _)] at h'
    exact (pow_le_pow_left₀ hpos har _).trans h'.le
  · have haK : (a : ℝ) ≤ K := by exact_mod_cast (show a ≤ K by omega)
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hKn := (div_lt_iff₀ hd).mp (hN.trans_le hNn)
    calc
      ((a : ℝ)/n)^a ≤ (a : ℝ)/n := by
        simpa only [pow_one] using pow_le_pow_of_le_one hpos (har.trans hr₁.le) ha
      _ ≤ d := (div_le_iff₀ hn').mpr (by linarith only [hKn, haK])

lemma dense_fraction {a : ZMod n → ℕ} (h : dense n a) (b : ZMod n) :
    (a b : ℝ)/n ≤ 4095/4096 := by
  have hb : (4096 : ℝ) * a b ≤ 4095 * n := by exact_mod_cast h b
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))).2
  linarith only [hb]

lemma dense_probability_bounds {a : ZMod n → ℕ} (ha : a ∈ profiles (Fin n) (ZMod n))
    (h : dense n a) {s d : ℝ} (hs : 0 ≤ s) (hs' : (4095/4096 : ℝ) ≤ s^4)
    (hd : 0 ≤ d) (hsmall : ∀ k : ℕ, 0 < k → (k : ℝ)/n ≤ 4095/4096 →
      ((k : ℝ)/n)^k ≤ d^4) :
    √(profileProbability n a) ≤ s^n * d^(profileSupp a).card := by
  let P := profileProbability n a
  let k := (profileSupp a).card
  have hP : 0 ≤ P := (profileProbability_pos a).le
  have h₁ : P ≤ (s^4)^n := by
    rw [← (profile_data ha).1, ← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun b _ ↦ by positivity)
      (fun b _ ↦ pow_le_pow_left₀ (by positivity) ((dense_fraction h b).trans hs') _)
  have h₂ : P ≤ (d^4)^k := by
    rw [show P = ∏ b ∈ profileSupp a, ((a b : ℝ)/n)^(a b) by
      unfold P profileProbability profileSupp
      rw [prod_filter]
      exact prod_congr rfl fun b _ ↦ by by_cases hb : a b = 0 <;> simp [hb]]
    rw [← prod_const]
    exact prod_le_prod (fun b _ ↦ by positivity)
      (fun b hb ↦ hsmall _ (Nat.pos_of_ne_zero (mem_profileSupp.mp hb)) (dense_fraction h b))
  have hsq : P^2 ≤ ((s^n * d^k)^2)^2 := by
    calc
      P^2 ≤ (s^4)^n * (d^4)^k := by
        rw [pow_two]
        exact mul_le_mul h₁ h₂ hP (by positivity)
      _ = ((s^n*d^k)^2)^2 := by
        rw [← pow_mul, ← pow_mul, mul_comm 4 n, mul_comm 4 k, pow_mul, pow_mul, ← mul_pow]
        ring
  have hsz : 0 ≤ s^n * d^k := by positivity
  apply (Real.sqrt_le_iff).mpr ⟨hsz, ?_⟩
  exact (pow_le_pow_iff_left₀ hP (sq_nonneg _) (by decide : 2 ≠ 0)).mp hsq

-- Coefficient extraction and the probability of the multinomial mode give
-- complementary bounds for the cubic mass of a whole profile class.
lemma cube_profile_scaled (ξ : Fin n → ZMod n)
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    (∑ v ∈ profileClass (Fin n) (profile ξ), ‖avg v‖^3) *
      (t^n * (1-t)^(profileSupp (profile ξ)).card)^2
      ≤ √(profileProbability n (profile ξ)) := by
  let a := profile ξ
  let c := (#(profileClass (Fin n) a) : ℝ)
  let A := ‖avg ξ‖
  let R := √(profileProbability n a)
  let w := t^n * (1-t)^(profileSupp a).card
  have hA : 0 ≤ A := norm_nonneg _
  have hR : 0 < R := Real.sqrt_pos.2 (profileProbability_pos a)
  have hw : 0 ≤ w := mul_nonneg (pow_nonneg ht.le _) (pow_nonneg (sub_nonneg.mpr ht₁.le) _)
  have he : c*A*R ≤ 1 := norm_avg_profile ξ
  have hwc : w ≤ c*R^2 := by
    rw [show R^2 = profileProbability n a from Real.sq_sqrt (profileProbability_pos a).le]
    have ha : a ∈ profiles (Fin n) (ZMod n) := mem_image_of_mem profile (mem_univ ξ)
    exact profileProbability_lower a ha ht ht₁
  have hwa : w*A ≤ R := calc
    _ ≤ (c*R^2)*A := mul_le_mul_of_nonneg_right hwc hA
    _ = R*(c*A*R) := by ring
    _ ≤ R := by simpa using mul_le_mul_of_nonneg_left he hR.le
  have hsum : (∑ v ∈ profileClass (Fin n) a, ‖avg v‖^3) = c*A^3 := by
    change _ = (#(profileClass (Fin n) a) : ℝ) * A ^ 3
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl (fun v hv ↦ by rw [avg_eq_of_profile_eq (mem_profileClass.mp hv)])
  change (∑ v ∈ profileClass (Fin n) a, ‖avg v‖^3)*w^2 ≤ R
  rw [hsum]
  apply le_of_mul_le_mul_right _ hR
  calc
    _ = (c*A*R)*(w*A)^2 := by ring
    _ ≤ 1*R^2 :=
      mul_le_mul he (pow_le_pow_left₀ (mul_nonneg hw hA) hwa _) (sq_nonneg _) zero_le_one
    _ = R*R := by ring

lemma cube_dense_profile_scaled {a : ZMod n → ℕ} (ha : a ∈ profiles (Fin n) (ZMod n))
    {t s d : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (hp : √(profileProbability n a) ≤ s^n * d^(profileSupp a).card) :
    (t^n)^2 * (∑ v ∈ profileClass (Fin n) a, ‖avg v‖^3) ≤
      s^n * (d/(1-t)^2)^(profileSupp a).card := by
  let k := (profileSupp a).card
  have ht' : 0 < 1-t := sub_pos.mpr ht₁
  obtain ⟨ξ, _, rfl⟩ := mem_image.mp ha
  have h := (cube_profile_scaled ξ ht ht₁).trans hp
  change (t^n)^2 * (∑ v ∈ profileClass (Fin n) (profile ξ), ‖avg v‖^3) ≤
    s^n * (d/(1-t)^2)^k
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (pow_pos ht' k))
  rw [show s^n * (d/(1-t)^2)^k * ((1-t)^k)^2 = s^n*d^k by
    rw [div_pow, ← pow_mul, mul_comm 2 k, pow_mul,
      mul_assoc, div_mul_cancel₀ _ (by positivity)]]
  rw [mul_pow] at h
  convert h using 1
  ring

lemma cube_dense_sum_bound {t s d : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (hs : 0 ≤ s) (hs' : (4095/4096 : ℝ) ≤ s^4) (hd : 0 ≤ d)
    (hsmall : ∀ k : ℕ, 0 < k → (k : ℝ)/n ≤ 4095/4096 → ((k : ℝ)/n)^k ≤ d^4) :
    (∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ dense n (profile ξ)), ‖avg ξ‖^3)
      ≤ (s * (1+(d/(1-t)^2)/(1-t))/t^3)^n := by
  let S := profiles (Fin n) (ZMod n)
  let F := fun a : ZMod n → ℕ ↦ ∑ v ∈ profileClass (Fin n) a, ‖avg v‖^3
  let u := d/(1-t)^2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have heq :
      (∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ dense n (profile ξ)), ‖avg ξ‖^3)
        = ∑ a ∈ S.filter (dense n), F a := by
    rw [sum_filter, sum_by_profile, sum_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases h : dense n a
    · rw [if_pos h]
      exact sum_congr rfl fun v hv ↦ by rw [mem_profileClass.mp hv, if_pos h]
    · rw [if_neg h]
      exact sum_eq_zero fun v hv ↦ by rw [mem_profileClass.mp hv, if_neg h]
  rw [heq]
  have hb : (t^n)^2 * (∑ a ∈ S.filter (dense n), F a) ≤ s^n * ∑ a ∈ S, u^(profileSupp a).card := by
    rw [mul_sum, mul_sum]
    calc
      _ ≤ ∑ a ∈ S.filter (dense n), s^n * u^(profileSupp a).card := by
        refine sum_le_sum fun a ha ↦ ?_
        have h := mem_filter.mp ha
        exact cube_dense_profile_scaled h.1 ht ht₁ (dense_probability_bounds h.1 h.2 hs hs' hd hsmall)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos (pow_pos ht 3) n)
  calc
    _ = t^n * ((t^n)^2 * ∑ a ∈ S.filter (dense n), F a) := by
      rw [← pow_mul, mul_comm 3 n, pow_mul]
      ring
    _ ≤ t^n * (s^n * ∑ a ∈ S, u^(profileSupp a).card) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg ht.le _)
    _ = s^n * (t^n * ∑ a ∈ S, u^(profileSupp a).card) := by ring
    _ ≤ s^n * (1+u/(1-t))^n :=
      mul_le_mul_of_nonneg_left (sum_profile_powers ht ht₁ hu) (pow_nonneg hs _)
    _ = _ := by rw [div_pow, mul_pow, mul_div_cancel₀ _ (by positivity)]

lemma dense_cube_decay :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ [NeZero n],
      (∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ dense n (profile ξ)), ‖avg ξ‖^3) ≤ b^n := by
  let s : ℝ := 65535/65536
  let t : ℝ := 1048575/1048576
  let d := (1-t)^4
  let b := s * (1+(d/(1-t)^2)/(1-t))/t^3
  have hd : 0 < d := by norm_num [d,t]
  obtain ⟨N,hN⟩ := fraction_pow_small (r := 4095/4096) (d := d^4)
    (by norm_num) (by norm_num) (pow_pos hd _)
  refine ⟨b, by norm_num [b,s,t,d], by norm_num [b,s,t,d], N, ?_⟩
  intro n hn inst
  exact cube_dense_sum_bound (by norm_num [t]) (by norm_num [t]) (by norm_num [s])
    (by norm_num [s]) hd.le (hN n hn (Nat.pos_of_ne_zero (NeZero.ne n)))

end OMA.Green97Minor

namespace OMA.Green97Minor

open Finset
open scoped BigOperators Classical

variable {n : ℕ} [NeZero n]

def near (M : ℕ) (ξ : Fin n → ZMod n) : Prop :=
  ∃ a : ZMod n, #(univ.filter (fun i ↦ ξ i ≠ a)) ≤ 2*M

omit [NeZero n] in
lemma supp_shift (ξ : Fin n → ZMod n) (a : ZMod n) :
    supp (ξ - fun _ ↦ a) = univ.filter (fun i ↦ ξ i ≠ a) := by
  ext i
  simp [sub_eq_zero]

omit [NeZero n] in
lemma card_supp_shift_add (ξ : Fin n → ZMod n) (a : ZMod n) :
    #(supp (ξ - fun _ ↦ a)) + profile ξ a = n := by
  have h₁ : profile ξ a = #((univ : Finset (Fin n)).filter (fun i ↦ ξ i = a)) := by
    unfold profile
    apply congrArg card
    ext i
    simp only [mem_filter]
  have h₂ : supp (ξ - fun _ ↦ a) =
      (univ : Finset (Fin n)).filter (fun i ↦ ¬ ξ i = a) := by
    ext i
    simp [sub_eq_zero]
  rw [h₁, h₂, add_comm]
  simpa only [card_univ, Fintype.card_fin] using
    card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i ↦ ξ i = a)

lemma norm_avg_shift_sub (ξ : Fin n → ZMod n) (a : ZMod n) :
    ‖avg (ξ - fun _ ↦ a)‖ = ‖avg ξ‖ := by
  rw [sub_eq_add_neg]
  exact norm_avg_shift ξ (-a)

def sparse (M : ℕ) (ξ : Fin n → ZMod n) : Prop :=
  M ≤ #(supp ξ) ∧ 4096 * #(supp ξ) ≤ n

lemma sparse_sum_bound (hn : Odd n) (M : ℕ) :
    (∑ ξ ∈ univ.filter (sparse (n := n) M), ‖avg ξ‖^3) ≤
      (63/64 : ℝ)^M/(1-63/64) := by
  let R := (range (n+1)).filter (fun m ↦ M ≤ m ∧ 4096*m ≤ n)
  have hR : univ.filter (sparse (n := n) M) =
      univ.filter (fun ξ : Fin n → ZMod n ↦ #(supp ξ) ∈ R) := by
    refine filter_congr fun ξ _ ↦ ?_
    have hcard : #(supp ξ) < n+1 :=
      Nat.lt_succ_of_le (by simpa using card_le_univ (s := supp ξ))
    simp [sparse, R, hcard]
  rw [hR, ← sum_fiberwise_eq_sum_filter univ R (fun ξ ↦ #(supp ξ)) (fun ξ ↦ ‖avg ξ‖^3)]
  calc
    _ ≤ ∑ m ∈ R, (63/64 : ℝ)^m :=
      sum_le_sum fun m hm ↦ sparse_cube_bound hn (mem_filter.mp hm).2.2
    _ ≤ ∑ m ∈ Ico M (n+1), (63/64 : ℝ)^m := by
      refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by positivity)
      exact mem_Ico.mpr ⟨(mem_filter.mp hm).2.1, mem_range.mp (mem_filter.mp hm).1⟩
    _ ≤ _ := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)

-- Every frequency outside the cutoff is dense or a shift of a sparse
-- frequency. The normalized estimate absorbs the number of shifts.
lemma minor_cube_split (hn : Odd n) (M : ℕ) :
    (∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ ¬ near M ξ), ‖avg ξ‖^3) ≤
      (n : ℝ) * ((63/64 : ℝ)^M/(1-63/64)) +
      ∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ dense n (profile ξ)), ‖avg ξ‖^3 := by
  let W := fun ξ : Fin n → ZMod n ↦ ‖avg ξ‖^3
  let F := fun ξ : Fin n → ZMod n ↦ if sparse M ξ then W ξ else 0
  let G := fun ξ : Fin n → ZMod n ↦ if dense n (profile ξ) then W ξ else 0
  have hF (ξ : Fin n → ZMod n) : 0 ≤ F ξ := by
    unfold F W
    split_ifs <;> positivity
  have hG (ξ : Fin n → ZMod n) : 0 ≤ G ξ := by
    unfold G W
    split_ifs <;> positivity
  have hcover (ξ : Fin n → ZMod n) :
      (if ¬ near M ξ then W ξ else 0) ≤ (∑ a : ZMod n, F (ξ - fun _ ↦ a)) + G ξ := by
    have hS : 0 ≤ ∑ a : ZMod n, F (ξ - fun _ ↦ a) := sum_nonneg fun _ _ ↦ hF _
    by_cases hnear : near M ξ
    · simp only [hnear, not_true_eq_false, if_false]
      exact add_nonneg hS (hG ξ)
    rw [if_pos hnear]
    by_cases h : dense n (profile ξ)
    · simp only [G, if_pos h]
      exact le_add_of_nonneg_left hS
    · unfold dense at h
      push Not at h
      obtain ⟨a, ha⟩ := h
      have hnclose : ¬ #(supp (ξ - fun _ ↦ a)) ≤ 2*M := by
        intro hh
        exact hnear ⟨a, by simpa only [supp_shift] using hh⟩
      have hsum := card_supp_shift_add ξ a
      have hs : sparse M (ξ - fun _ ↦ a) := by
        unfold sparse
        omega
      have hsingle : F (ξ - fun _ ↦ a) ≤ ∑ b : ZMod n, F (ξ - fun _ ↦ b) :=
        single_le_sum (f := fun b : ZMod n ↦ F (ξ - fun _ ↦ b)) (fun _ _ ↦ hF _) (mem_univ a)
      rw [show F (ξ - fun _ ↦ a) = W ξ by
        dsimp only [F,W]
        rw [if_pos hs, norm_avg_shift_sub]] at hsingle
      exact hsingle.trans (le_add_of_nonneg_right (hG ξ))
  have hreindex (a : ZMod n) :
      (∑ ξ : Fin n → ZMod n, F (ξ - fun _ ↦ a)) = ∑ ξ ∈ univ.filter (sparse M), W ξ := by
    rw [sum_filter]
    exact (Equiv.subRight (fun (_ : Fin n) ↦ a)).sum_comp F
  change (∑ ξ ∈ univ.filter (fun ξ ↦ ¬ near M ξ), W ξ) ≤ _
  rw [sum_filter]
  calc
    _ ≤ ∑ ξ : Fin n → ZMod n, ((∑ a : ZMod n, F (ξ - fun _ ↦ a)) + G ξ) :=
      sum_le_sum fun ξ _ ↦ hcover ξ
    _ = (n:ℝ) * (∑ ξ ∈ univ.filter (sparse M), W ξ) + ∑ ξ : Fin n → ZMod n, G ξ := by
      rw [sum_add_distrib, sum_comm]
      simp_rw [hreindex, sum_const, nsmul_eq_mul, card_univ, ZMod.card]
    _ ≤ _ := by
      rw [show (∑ ξ : Fin n → ZMod n, G ξ) =
        ∑ ξ ∈ univ.filter (fun ξ ↦ dense n (profile ξ)), W ξ from (sum_filter _ _).symm]
      exact add_le_add (mul_le_mul_of_nonneg_left (sparse_sum_bound hn M) (Nat.cast_nonneg _)) le_rfl

lemma abs_coeff_weight_le (ξ : Fin n → ZMod n) :
    |(coeff ξ ^ 2 * coeff (-ξ)).re / (n.factorial : ℝ)^3| ≤ ‖avg ξ‖^3 := by
  have he : (avg ξ ^ 2 * avg (-ξ)).re = (coeff ξ ^ 2 * coeff (-ξ)).re / (n.factorial : ℝ)^3 := by
    unfold avg
    rw [div_pow, div_mul_div_comm, ← pow_succ, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      Complex.div_ofReal_re]
  rw [← he]
  calc
    _ ≤ ‖avg ξ ^ 2 * avg (-ξ)‖ := Complex.abs_re_le_norm _
    _ = ‖avg ξ‖ ^3 := by rw [norm_mul, norm_pow, avg_neg, norm_star, ← pow_succ]

lemma minor_real_bound (hn : Odd n) (M : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hd : (∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ dense n (profile ξ)), ‖avg ξ‖^3) ≤ B) :
    |(∑ ξ : Fin n → ZMod n, if ∃ a : ZMod n, #(univ.filter fun i ↦ ξ i ≠ a) ≤ 2*M then 0 else
        (coeff ξ ^ 2 * coeff (-ξ)).re / (n.factorial : ℝ)^3) / (n:ℝ)|
      ≤ (63/64 : ℝ)^M/(1-63/64) + B := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [abs_div, abs_of_pos hnR]
  apply (div_le_iff₀ hnR).mpr
  calc
    _ ≤ ∑ ξ : Fin n → ZMod n, |if ∃ a : ZMod n, #(univ.filter fun i ↦ ξ i ≠ a) ≤ 2*M then 0 else
        (coeff ξ ^ 2 * coeff (-ξ)).re / (n.factorial : ℝ)^3| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ ¬ near M ξ), ‖avg ξ‖^3 := by
      rw [sum_filter]
      refine sum_le_sum fun ξ _ ↦ ?_
      by_cases h : near M ξ
      · have ha : ∃ a : ZMod n, #(univ.filter fun i ↦ ξ i ≠ a) ≤ 2*M := h
        simp only [if_pos ha, abs_zero, if_neg (not_not_intro h), le_refl]
      · have ha : ¬ ∃ a : ZMod n, #(univ.filter fun i ↦ ξ i ≠ a) ≤ 2*M := h
        rw [if_neg ha, if_pos h]
        exact abs_coeff_weight_le ξ
    _ ≤ (n:ℝ) * ((63/64 : ℝ)^M/(1-63/64)) +
        ∑ ξ ∈ univ.filter (fun ξ : Fin n → ZMod n ↦ dense n (profile ξ)), ‖avg ξ‖^3 :=
      minor_cube_split hn M
    _ ≤ (n:ℝ) * ((63/64 : ℝ)^M/(1-63/64)) + B := add_le_add le_rfl hd
    _ ≤ _ := by
      have hBn := mul_le_mul_of_nonneg_left hn₁ hB
      linarith only [hBn]

end OMA.Green97Minor

open Filter OMA.Green97Minor
open scoped BigOperators Topology

-- The minor-arc split follows Eberhard, Manners and Mrazović,
-- arXiv:1510.05987, Section 7, with both parts bounded in absolute value.
theorem OMA.solution : OMA.R_LatinSquare_growthRateZn_R1_H1_R2.H2 := by
  unfold OMA.R_LatinSquare_growthRateZn_R1_H1_R2.H2
  dsimp only
  intro ε hε
  obtain ⟨b, hb₀, hb₁, N, hN⟩ := dense_cube_decay
  have hsparse := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (63/64 : ℝ))
    (by norm_num) (by norm_num)).div_const (1-63/64 : ℝ)
  rw [zero_div] at hsparse
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hsparse (ε/2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hb₀ hb₁) (ε/2) (half_pos hε)
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have hodd : ∀ᶠ n : ℕ in atTop ⊓ principal {n : ℕ | Odd n}, Odd n :=
    (eventually_principal.mpr (fun _ h ↦ h)).filter_mono inf_le_right
  have hlarge : ∀ᶠ n in atTop ⊓ principal {n : ℕ | Odd n}, max (max N N₁) 1 ≤ n :=
    (eventually_ge_atTop _).filter_mono inf_le_left
  filter_upwards [hodd, hlarge] with n hn hnlarge
  have hn₀ : n ≠ 0 := by omega
  rw [dif_neg hn₀]
  let _ : NeZero n := ⟨hn₀⟩
  have hB : 0 ≤ b^n := pow_nonneg hb₀ _
  have hD := minor_real_bound hn M hB (hN n (by omega))
  have hS := hM₀ M hM
  have hT := hN₁ n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hB] at hT
  exact hD.trans_lt (by linarith only [hS, hT])
