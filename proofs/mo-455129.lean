import OMAStatements.S_mo_455129
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic

open OMA.S_mo_455129
open MvPolynomial

namespace OMA.P_mo_455129

lemma memXPow {k σ : Type} [CommRing k] (i : σ) (m : ℕ) (p : MvPolynomial σ k) :
    p ∈ (Ideal.span {X i}) ^ m ↔ ∀ d ∈ p.support, m ≤ d i := by
  classical
  rw [Ideal.span_singleton_pow, X_pow_eq_monomial]
  have h : ({monomial (Finsupp.single i m) (1 : k)} : Set (MvPolynomial σ k)) =
      (fun d => monomial d (1 : k)) '' {Finsupp.single i m} := by simp
  rw [h, mem_ideal_span_monomial_image]
  simp [Finsupp.single_le_iff]

noncomputable def ex (b : Bool) (d : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (if b then d 0 else 2 * d 0) +
  Finsupp.single 1 (if b then d 0 + 2 * d 1 else 2 * d 1)

lemma ex_inj (b : Bool) : Function.Injective (ex b) := by
  intro d e h
  have h0 := DFunLike.congr_fun h (0 : Fin 2)
  have h1 := DFunLike.congr_fun h (1 : Fin 2)
  cases b <;> simp [ex, Finsupp.single_apply] at h0 h1
  all_goals
    ext i
    fin_cases i
    · change d 0 = e 0; omega
    · change d 1 = e 1; omega

noncomputable def j {k : Type} [CommRing k] (b : Bool) : Fin 2 → MvPolynomial (Fin 2) k :=
  if b then ![X 0 * X 1, X 1 ^ 2] else ![X 0 ^ 2, X 1 ^ 2]

noncomputable def f (k : Type) [CommRing k] (b : Bool) :
    MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k := (aeval (j b)).toRingHom

lemma f_monomial {k : Type} [CommRing k] (b : Bool) (d : Fin 2 →₀ ℕ) (r : k) :
    f k b (monomial d r) = monomial (ex b d) r := by
  change aeval (j b) (monomial d r) = _
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, algebraMap_eq]
  cases b <;> simp only [j, Bool.false_eq_true, if_false, if_true, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_pow, ← pow_mul, pow_one, ex]
  · simp [X_pow_eq_monomial, C_mul_monomial, Nat.mul_comm]
  · rw [mul_assoc (X (R := k) (0 : Fin 2) ^ d 0), ← pow_add]
    simp [X_pow_eq_monomial, C_mul_monomial, Nat.mul_comm]

lemma f_coeff_sum {k : Type} [CommRing k] (b : Bool) (p : MvPolynomial (Fin 2) k)
    (e : Fin 2 →₀ ℕ) :
    coeff e (f k b p) = ∑ d ∈ p.support, if ex b d = e then coeff d p else 0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp [coeff_sum, f_monomial, coeff_monomial, eq_comm]

lemma f_coeff {k : Type} [CommRing k] (b : Bool) (p : MvPolynomial (Fin 2) k)
    (d : Fin 2 →₀ ℕ) : coeff (ex b d) (f k b p) = coeff d p := by
  classical
  rw [f_coeff_sum]
  simp [(ex_inj b).eq_iff, Finset.sum_ite_eq', mem_support_iff]
  exact Eq.symm

lemma f_support {k : Type} [CommRing k] (b : Bool) (p : MvPolynomial (Fin 2) k) :
    (f k b p).support = p.support.image (ex b) := by
  classical
  ext e
  simp only [Finset.mem_image]
  constructor
  · intro h
    by_contra hn
    rw [mem_support_iff, f_coeff_sum] at h
    exact h (Finset.sum_eq_zero fun d hd => if_neg fun he => hn ⟨d, hd, he⟩)
  · rintro ⟨d, hd, rfl⟩
    simpa [mem_support_iff, f_coeff] using hd

lemma f_inj {k : Type} [CommRing k] (b : Bool) : Function.Injective (f k b) := by
  intro p q h
  ext d
  simpa only [f_coeff] using congrArg (coeff (ex b d)) h

lemma f_mem {k : Type} [CommRing k] (b : Bool) (m : ℕ) (p : MvPolynomial (Fin 2) k) :
    p ∈ Ideal.comap (f k b) ((Ideal.span {X 0}) ^ m) ↔
    ∀ d ∈ p.support, m ≤ ex b d 0 := by
  classical
  rw [Ideal.mem_comap, memXPow, f_support]
  simp

lemma f_first {k : Type} [CommRing k] (b : Bool) :
    Ideal.comap (f k b) (Ideal.span {X 0}) = Ideal.span {X 0} := by
  ext p
  rw [← pow_one (Ideal.span {X (R := k) (0 : Fin 2)}), f_mem, memXPow]
  cases b <;> simp [ex, Finsupp.single_apply, Nat.one_le_iff_ne_zero]

end OMA.P_mo_455129

open OMA.P_mo_455129

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_455129.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R S _ _ f J
    refine ⟨?_, Ideal.le_comap_pow f⟩
    intro I h
    simpa using h 1 le_rfl
  · intro R S _ _ f J
    dsimp only
    constructor
    · intro h m
      rw [← h (m+1) (by omega)]
      exact inf_eq_right.mpr (Ideal.pow_le_pow_right (Nat.le_succ m))
    · intro h
      have he : ∀ m : ℕ, (Ideal.comap f J) ^ m = Ideal.comap f (J ^ m) := by
        intro m
        induction m with
        | zero => simp [Ideal.one_eq_top]
        | succ m ih =>
          rw [← h m, ih]
          exact inf_eq_right.mpr (Ideal.comap_mono (Ideal.pow_le_pow_right (Nat.le_succ m)))
      exact fun m _ => he m
  · intro k _ _ _ r n hn J
    dsimp only
    let F : MvPolynomial (Fin r) k →+* MvPolynomial (Fin n) k := (aeval J).toRingHom
    let x : MvPolynomial (Fin n) k := X ⟨0, hn⟩
    rintro ⟨I, hI⟩
    change ∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap F ((Ideal.span {x}) ^ m) at hI
    have hi : I = Ideal.comap F (Ideal.span {x}) := by simpa using hI 1 le_rfl
    have hx : (Ideal.span {x}) ≠ ⊤ := by
      intro he
      have hm : (1 : MvPolynomial (Fin n) k) ∈ (Ideal.span {x}) ^ 1 := by simp [he, Ideal.one_eq_top]
      change (1 : MvPolynomial (Fin n) k) ∈ (Ideal.span {X (⟨0, hn⟩ : Fin n)}) ^ 1 at hm
      rw [memXPow] at hm
      simpa [support_one] using hm
    have hproper : I ≠ ⊤ := hi ▸ Ideal.comap_ne_top F hx
    change Function.Injective F
    apply (injective_iff_map_eq_zero F).mpr
    intro p hp
    have hm : p ∈ ⨅ m : ℕ, I ^ m := by
      rw [Ideal.mem_iInf]
      intro m
      by_cases hz : m = 0
      · simp [hz, Ideal.one_eq_top]
      · rw [hI m (by omega)]
        rw [Ideal.mem_comap]
        simp [hp]
    rwa [Ideal.iInf_pow_eq_bot_of_isDomain I hproper, Ideal.mem_bot] at hm
  · intro R S _ _ f hf a
    dsimp only
    constructor
    · constructor
      · intro h m s hp
        obtain ⟨p, hp⟩ := hp
        refine ⟨p, ?_, hp⟩
        by_cases hm : m = 0
        · simp [hm, Ideal.one_eq_top]
        · rw [h m (by omega), Ideal.mem_comap, hp, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          exact ⟨s, rfl⟩
      · intro h m hm
        refine le_antisymm (Ideal.le_comap_pow f m) ?_
        intro p hp
        rw [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hp
        obtain ⟨s, hs⟩ := hp
        obtain ⟨q, hq, hqeq⟩ := h m s ⟨p, hs⟩
        exact hf (hs.trans hqeq.symm) ▸ hq
    · intro h s
      constructor
      · rintro ⟨m, p, hp⟩
        refine ⟨m, p, ?_, hp⟩
        by_cases hm : m = 0
        · simp [hm, Ideal.one_eq_top]
        · rw [h m (by omega), Ideal.mem_comap, hp, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          exact ⟨s, rfl⟩
      · rintro ⟨m, p, _, hp⟩
        exact ⟨m, p, hp⟩
  · intro k _ _
    change ((∀ i, (j (k := k) false i).IsHomogeneous 2) ∧ Function.Injective (f k false) ∧ _) ∧
      ((∀ i, (j (k := k) true i).IsHomogeneous 2) ∧ Function.Injective (f k true) ∧
       (∀ m : ℕ, 1 ≤ m → (Ideal.comap (f k true) (Ideal.span {X 0})) ^ m =
        Ideal.comap (f k true) ((Ideal.span {X 0}) ^ m)) ∧
       X 1 ∉ Set.range (f k true) ∧ X 0 * X 1 ∈ Set.range (f k true))
    refine ⟨⟨?_, f_inj false, ?_⟩, ⟨?_, f_inj true, ?_, ?_, ?_⟩⟩
    · intro i
      fin_cases i <;> simpa [j] using isHomogeneous_X_pow (R := k) _ 2
    · rintro ⟨I, hI⟩
      change ∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap (f k false) ((Ideal.span {X 0}) ^ m) at hI
      have he : I = Ideal.span {X (R := k) (0 : Fin 2)} := by
        simpa [f_first] using hI 1 le_rfl
      have hx : X (R := k) (0 : Fin 2) ∈ Ideal.comap (f k false) ((Ideal.span {X 0}) ^ 2) := by
        rw [f_mem]
        simp [support_X, ex, Finsupp.single_apply]
      rw [← hI 2 (by omega), he, memXPow] at hx
      simpa [support_X] using hx
    · intro i
      fin_cases i
      · simpa [j] using (isHomogeneous_X k (0 : Fin 2)).mul (isHomogeneous_X k (1 : Fin 2))
      · simpa [j] using isHomogeneous_X_pow (R := k) (1 : Fin 2) 2
    · intro m _
      rw [f_first]
      ext p
      rw [memXPow, f_mem]
      simp [ex, Finsupp.single_apply]
    · rintro ⟨p, hp⟩
      have h : Finsupp.single (1 : Fin 2) 1 ∈ (f k true p).support := by simp [hp, support_X]
      rw [f_support, Finset.mem_image] at h
      obtain ⟨d, _, hd⟩ := h
      have h0 := DFunLike.congr_fun hd (0 : Fin 2)
      have h1 := DFunLike.congr_fun hd (1 : Fin 2)
      simp [ex, Finsupp.single_apply] at h0 h1
      omega
    · exact ⟨X 0, by simp [f, j]⟩
