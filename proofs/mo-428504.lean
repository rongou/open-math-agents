import OMAStatements.S_mo_428504
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

open OMA.S_mo_428504

namespace OMA.P_mo_428504
open Finset MvPolynomial

noncomputable def poly {n : ℕ} (L : List (Exponent n)) : MvPolynomial (Edge n) ℚ :=
  (L.map fun a => monomial a (1 : ℚ)).sum

lemma poly_nil {n : ℕ} : poly ([] : List (Exponent n)) = 0 := by simp [poly]

lemma poly_cons {n : ℕ} (a : Exponent n) (L : List (Exponent n)) :
    poly (a :: L) = monomial a 1 + poly L := by simp [poly]

lemma poly_append {n : ℕ} (L M : List (Exponent n)) : poly (L ++ M) = poly L + poly M := by
  simp [poly]

lemma coeff_poly {n : ℕ} (L : List (Exponent n)) (z : Exponent n) :
    coeff z (poly L) = (L.count z : ℚ) := by
  induction L with
  | nil => simp [poly_nil]
  | cons a L ih =>
    rw [poly_cons, coeff_add, ih, coeff_monomial, List.count_cons]
    by_cases h : a = z <;> simp [h]
    ring

lemma poly_map_add {n : ℕ} (a : Exponent n) (L : List (Exponent n)) :
    poly (L.map (a + ·)) = monomial a 1 * poly L := by
  induction L with
  | nil => simp [poly_nil]
  | cons b L ih =>
    rw [List.map_cons, poly_cons, poly_cons, ih, mul_add, monomial_mul, mul_one]

lemma poly_combine {n : ℕ} (l r : List (Exponent n)) :
    poly (combine l r) = poly l * poly r := by
  induction l with
  | nil => simp [combine, poly_nil]
  | cons u l ih =>
    have : combine (u :: l) r = r.map (u + ·) ++ combine l r := by simp [combine]
    rw [this, poly_append, poly_map_add, ih, poly_cons, add_mul]

lemma poly_productRows {n : ℕ} (Ls : List (List (Exponent n))) :
    poly (productRows Ls) = (Ls.map poly).prod := by
  induction Ls with
  | nil =>
    simp [productRows, poly]
  | cons l Ls ih => rw [productRows, poly_combine, ih, List.map_cons, List.prod_cons]

noncomputable def P {n : ℕ} (U : VertexSet n) : MvPolynomial (Edge n) ℚ := poly (matchingRows U)

noncomputable def G {n : ℕ} (S : Finset (VertexSet n)) : MvPolynomial (Edge n) ℚ :=
  ∏ U ∈ insert Finset.univ S, P U

noncomputable def I {n : ℕ} (S : Finset (VertexSet n)) : Ideal (MvPolynomial (Edge n) ℚ) :=
  Ideal.span (Set.range fun U : Bad S => P U.val)

lemma poly_positiveRows {n : ℕ} (S : Finset (VertexSet n)) (k : ℕ) :
    poly (positiveRows S k) = G S ^ k := by
  rw [positiveRows, poly_productRows, List.map_replicate, List.prod_replicate,
    poly_productRows, List.map_map]
  congr 1
  rw [G]
  exact Finset.prod_map_toList _ _

lemma coeff_term {n : ℕ} (c : Exponent n →₀ ℚ) (L : List (Exponent n)) (z : Exponent n) :
    (c.sum fun a q => q * ((L.map (a + ·)).count z : ℚ)) =
      coeff z ((c.sum fun a q => monomial a q) * poly L) := by
  rw [Finsupp.sum_mul, Finsupp.sum, Finsupp.sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← coeff_poly, poly_map_add,
    show (monomial a (c a) : MvPolynomial (Edge n) ℚ) = C (c a) * monomial a 1 by
      rw [C_mul_monomial, mul_one], mul_assoc, coeff_C_mul]

lemma trade_iff {n : ℕ} (S : Finset (VertexSet n)) (k : ℕ) :
    trade S k ↔ G S ^ k ∈ I S := by
  rw [I, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun U => (c U).sum fun a q => monomial a q, ?_⟩
    ext z
    rw [← poly_positiveRows, coeff_poly, hc, coeff_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [coeff_term]
    rfl
  · rintro ⟨f, hf⟩
    refine ⟨fun U => AddMonoidAlgebra.coeff (f U), fun z => ?_⟩
    rw [← coeff_poly, poly_positiveRows, ← hf, coeff_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    have h := AddMonoidAlgebra.sum_coeff_single (f U)
    have e : (fun a q => (monomial a q : MvPolynomial (Edge n) ℚ)) = AddMonoidAlgebra.single := by
      funext a q
      exact (single_eq_monomial a q).symm
    have hfu : ((AddMonoidAlgebra.coeff (f U)).sum fun a q =>
        (monomial a q : MvPolynomial (Edge n) ℚ)) = f U := by
      rw [e]
      exact h
    rw [coeff_term, hfu, P]

lemma aeval_poly {n : ℕ} (w : Edge n → ℂ) (L : List (Exponent n)) :
    aeval w (poly L) = (L.map fun a => aeval w (monomial a (1 : ℚ))).sum := by
  induction L with
  | nil => simp [poly_nil]
  | cons a L ih => rw [poly_cons, map_add, ih, List.map_cons, List.sum_cons]

lemma aeval_P {n : ℕ} (w : Edge n → ℂ) (U : VertexSet n) : aeval w (P U) = weight w U := by
  rw [P, aeval_poly, matchingRows, List.map_map, weight]
  rw [← Finset.sum_map_toList]
  congr 1
  apply List.map_congr_left
  intro M _
  simp only [Function.comp_apply, matchingExponent]
  rw [monomial_sum_one, map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← X, aeval_X]

lemma aeval_G {n : ℕ} (w : Edge n → ℂ) (S : Finset (VertexSet n)) :
    aeval w (G S) = ∏ U ∈ insert Finset.univ S, weight w U := by
  rw [G, map_prod]
  exact Finset.prod_congr rfl fun U _ => aeval_P w U

lemma realizes_iff {n : ℕ} (S : Finset (VertexSet n)) :
    realizes S ↔ S ⊆ admissible n ∧
      ∃ w ∈ zeroLocus ℂ (I S), aeval w (G S) ≠ 0 := by
  constructor
  · rintro ⟨w, hw, hS⟩
    refine ⟨fun U hU => by rw [hS] at hU; exact (Finset.mem_filter.1 hU).1, w, ?_, ?_⟩
    · intro p hp
      have : I S ≤ RingHom.ker (aeval w : MvPolynomial (Edge n) ℚ →ₐ[ℚ] ℂ).toRingHom := by
        rw [I, Ideal.span_le]
        rintro _ ⟨U, rfl⟩
        have hU := U.2
        rw [Finset.mem_sdiff] at hU
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, aeval_P]
        by_contra h
        have hmem : (U : VertexSet n) ∈ (admissible n).filter (fun U => weight w U ≠ 0) :=
          Finset.mem_filter.2 ⟨hU.1, h⟩
        rw [← hS] at hmem
        exact hU.2 hmem
      exact this hp
    · rw [aeval_G, Finset.prod_ne_zero_iff]
      intro U hU
      rcases Finset.mem_insert.1 hU with rfl | hU
      · exact hw
      · rw [hS] at hU; exact (Finset.mem_filter.1 hU).2
  · rintro ⟨hsub, w, hw, hG⟩
    rw [aeval_G, Finset.prod_ne_zero_iff] at hG
    refine ⟨w, hG _ (Finset.mem_insert_self _ _), ?_⟩
    ext U
    rw [Finset.mem_filter]
    constructor
    · intro hU
      exact ⟨hsub hU, hG U (Finset.mem_insert_of_mem hU)⟩
    · rintro ⟨hA, hne⟩
      by_contra hU
      apply hne
      rw [← aeval_P]
      apply hw
      rw [I]
      exact Ideal.subset_span ⟨⟨U, Finset.mem_sdiff.2 ⟨hA, hU⟩⟩, rfl⟩

lemma part1 {n : ℕ} (S : Finset (VertexSet n)) :
    realizes S ↔ S ⊆ admissible n ∧ ∀ k : ℕ, ¬ G S ^ k ∈ I S := by
  rw [realizes_iff]
  constructor
  · rintro ⟨hsub, w, hw, hG⟩
    refine ⟨hsub, fun k hk => ?_⟩
    have := hw _ hk
    rw [map_pow] at this
    exact pow_ne_zero k hG this
  · rintro ⟨hsub, hk⟩
    refine ⟨hsub, ?_⟩
    have hnot : G S ∉ vanishingIdeal ℚ (zeroLocus ℂ (I S)) := by
      rw [vanishingIdeal_zeroLocus_eq_radical]
      rintro ⟨k, hk'⟩
      exact hk k hk'
    rw [mem_vanishingIdeal_iff] at hnot
    push Not at hnot
    exact hnot

end OMA.P_mo_428504

open OMA.P_mo_428504 in
theorem OMA.solution : type_of% @OMA.S_mo_428504.main := by
  classical
  have h1 : ∀ (n : ℕ) (S : Finset (VertexSet n)),
      realizes S ↔ S ⊆ admissible n ∧ ∀ k : ℕ, ¬trade S k := by
    intro n S
    rw [part1]
    simp only [trade_iff]
  refine ⟨h1, fun n => ?_⟩
  let kf : Finset (VertexSet n) → ℕ := fun S =>
    if h : ∃ k, G S ^ k ∈ I S then h.choose else 0
  refine ⟨∑ S, kf S, fun S => ?_⟩
  rw [h1]
  constructor
  · rintro ⟨hsub, hk⟩
    exact ⟨hsub, hk _⟩
  · rintro ⟨hsub, hB⟩
    refine ⟨hsub, fun k hk => hB ?_⟩
    rw [trade_iff] at hk ⊢
    have h : ∃ k, G S ^ k ∈ I S := ⟨k, hk⟩
    have hle : kf S ≤ ∑ S, kf S :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ S)
    have hkf : kf S = h.choose := dif_pos h
    rw [hkf] at hle
    exact Ideal.pow_mem_of_pow_mem (I S) h.choose_spec hle
