import OMAStatements.S_mo_504074
import Mathlib.Tactic

open OMA.S_mo_504074

namespace OMA.P_mo_504074

lemma idealEq :
    (Ideal.span (Set.range (fun i => MvPolynomial.map (Int.castRingHom (ZMod 64)) ((fun _ => MvPolynomial.X 0 ^ 6 : Fin 1 → MvPolynomial (Fin 1) ℤ) i))) : Ideal (MvPolynomial (Fin 1) (ZMod 64))) = Ideal.span {(MvPolynomial.X 0 ^ 6 : MvPolynomial (Fin 1) (ZMod 64))} := by
  simp [Set.range_const]

lemma hne' :
    (MvPolynomial.C 32 * MvPolynomial.X 0 ^ 5 : MvPolynomial (Fin 1) (ZMod 64)) ∉ (Ideal.span (Set.range (fun i => MvPolynomial.map (Int.castRingHom (ZMod 64)) ((fun _ => MvPolynomial.X 0 ^ 6 : Fin 1 → MvPolynomial (Fin 1) ℤ) i))) : Ideal (MvPolynomial (Fin 1) (ZMod 64))) := by
  rw [idealEq, Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have h := congrArg (MvPolynomial.coeff (Finsupp.single 0 5)) hq
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, if_pos rfl,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', if_neg] at h
  · exact absurd h (by decide)
  · intro hle
    have h0 := hle 0
    simp at h0

lemma core {K : Type} [CommRing K] (x : K) (h64 : (64 : K) = 0) (hx6 : x ^ 6 = 0)
    (hne : (32 : K) * x ^ 5 ≠ 0) :
    ∃ S' : Finset K, (∀ g ∈ S', g ^ 2 = 0) ∧ S'.prod id ≠ 0 ∧
      2 * (1 + 1) < S'.card + (1 + 1) := by
  classical
  have hprod : (8 : K) * (x ^ 3 * (8 + 4 * x ^ 2 + 3 * x ^ 4)) = 32 * x ^ 5 := by
    linear_combination (x ^ 3) * h64 + (24 * x) * hx6
  have h12 : (8 : K) ≠ x ^ 3 := by
    intro h
    apply hne
    rw [← hprod]
    linear_combination (8 + 4 * x ^ 2 + 3 * x ^ 4) * h64
      - (8 * (8 + 4 * x ^ 2 + 3 * x ^ 4)) * h
  have h13 : (8 : K) ≠ 8 + 4 * x ^ 2 + 3 * x ^ 4 := by
    intro h
    apply hne
    rw [← hprod]
    linear_combination (x ^ 3) * h64 - (8 * x ^ 3) * h
  have h23 : x ^ 3 ≠ 8 + 4 * x ^ 2 + 3 * x ^ 4 := by
    intro h
    apply hne
    rw [← hprod]
    linear_combination (8 : K) * hx6 - (8 * x ^ 3) * h
  have hn2 : x ^ 3 ∉ ({8 + 4 * x ^ 2 + 3 * x ^ 4} : Finset K) :=
    fun hm => h23 (Finset.mem_singleton.mp hm)
  have hn1 : (8 : K) ∉ ({x ^ 3, 8 + 4 * x ^ 2 + 3 * x ^ 4} : Finset K) := by
    intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact h12 h
    · exact h13 (Finset.mem_singleton.mp h)
  refine ⟨{8, x ^ 3, 8 + 4 * x ^ 2 + 3 * x ^ 4}, ?_, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with h | hg
    · rw [h]
      linear_combination h64
    · rcases Finset.mem_insert.mp hg with h | hg
      · rw [h]
        linear_combination hx6
      · rw [Finset.mem_singleton.mp hg]
        linear_combination (1 + x ^ 2 + x ^ 4) * h64 + (24 + 9 * x ^ 2) * hx6
  · rw [Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_singleton]
    show (8 : K) * (x ^ 3 * (8 + 4 * x ^ 2 + 3 * x ^ 4)) ≠ 0
    rw [hprod]
    exact hne
  · rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_singleton]
    norm_num

lemma final :
    ∃ S' : Finset (PolyQuot 64 1 1 (fun _ => MvPolynomial.X 0 ^ 6 : Fin 1 → MvPolynomial (Fin 1) ℤ)), (∀ g ∈ S', g ^ 2 = 0) ∧ S'.prod id ≠ 0 ∧
      2 * (1 + 1) < S'.card + (1 + 1) := by
  have h64 : (64 : MvPolynomial (Fin 1) (ZMod 64) ⧸ (Ideal.span (Set.range (fun i => MvPolynomial.map (Int.castRingHom (ZMod 64)) ((fun _ => MvPolynomial.X 0 ^ 6 : Fin 1 → MvPolynomial (Fin 1) ℤ) i))) : Ideal (MvPolynomial (Fin 1) (ZMod 64)))) = 0 := by
    have h2 : ((Ideal.Quotient.mk (Ideal.span (Set.range (fun i => MvPolynomial.map (Int.castRingHom (ZMod 64)) ((fun _ => MvPolynomial.X 0 ^ 6 : Fin 1 → MvPolynomial (Fin 1) ℤ) i))) : Ideal (MvPolynomial (Fin 1) (ZMod 64)))).comp MvPolynomial.C) ((64 : ℕ) : ZMod 64)
        = ((64 : ℕ) : MvPolynomial (Fin 1) (ZMod 64) ⧸ (Ideal.span (Set.range (fun i => MvPolynomial.map (Int.castRingHom (ZMod 64)) ((fun _ => MvPolynomial.X 0 ^ 6 : Fin 1 → MvPolynomial (Fin 1) ℤ) i))) : Ideal (MvPolynomial (Fin 1) (ZMod 64)))) := map_natCast _ 64
    rw [ZMod.natCast_self 64, map_zero] at h2
    exact_mod_cast h2.symm
  have hx6 : (Ideal.Quotient.mk (Ideal.span (Set.range (fun i => MvPolynomial.map (Int.castRingHom (ZMod 64)) ((fun _ => MvPolynomial.X 0 ^ 6 : Fin 1 → MvPolynomial (Fin 1) ℤ) i))) : Ideal (MvPolynomial (Fin 1) (ZMod 64))) (MvPolynomial.X 0)) ^ 6 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, by simp⟩)
  have hne : (32 : MvPolynomial (Fin 1) (ZMod 64) ⧸ (Ideal.span (Set.range (fun i => MvPolynomial.map (Int.castRingHom (ZMod 64)) ((fun _ => MvPolynomial.X 0 ^ 6 : Fin 1 → MvPolynomial (Fin 1) ℤ) i))) : Ideal (MvPolynomial (Fin 1) (ZMod 64))))
      * (Ideal.Quotient.mk (Ideal.span (Set.range (fun i => MvPolynomial.map (Int.castRingHom (ZMod 64)) ((fun _ => MvPolynomial.X 0 ^ 6 : Fin 1 → MvPolynomial (Fin 1) ℤ) i))) : Ideal (MvPolynomial (Fin 1) (ZMod 64))) (MvPolynomial.X 0)) ^ 5 ≠ 0 := by
    intro h
    apply hne'
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
    have h32 : Ideal.Quotient.mk (Ideal.span (Set.range (fun i => MvPolynomial.map (Int.castRingHom (ZMod 64)) ((fun _ => MvPolynomial.X 0 ^ 6 : Fin 1 → MvPolynomial (Fin 1) ℤ) i))) : Ideal (MvPolynomial (Fin 1) (ZMod 64))) (MvPolynomial.C 32) = 32 :=
      map_ofNat ((Ideal.Quotient.mk (Ideal.span (Set.range (fun i => MvPolynomial.map (Int.castRingHom (ZMod 64)) ((fun _ => MvPolynomial.X 0 ^ 6 : Fin 1 → MvPolynomial (Fin 1) ℤ) i))) : Ideal (MvPolynomial (Fin 1) (ZMod 64)))).comp MvPolynomial.C) 32
    rw [h32]
    exact h
  exact core (Ideal.Quotient.mk (Ideal.span (Set.range (fun i => MvPolynomial.map (Int.castRingHom (ZMod 64)) ((fun _ => MvPolynomial.X 0 ^ 6 : Fin 1 → MvPolynomial (Fin 1) ℤ) i))) : Ideal (MvPolynomial (Fin 1) (ZMod 64))) (MvPolynomial.X 0)) h64 hx6 hne

end OMA.P_mo_504074

theorem OMA.solution : type_of% @OMA.S_mo_504074.main := by
  obtain ⟨S', h1, h2, h3⟩ := OMA.P_mo_504074.final
  exact ⟨64, 1, 2, 1, (fun _ => MvPolynomial.X 0 ^ 6 : Fin 1 → MvPolynomial (Fin 1) ℤ), S', by norm_num, le_refl _, le_refl _, le_refl _,
    h1, h2, h3⟩
