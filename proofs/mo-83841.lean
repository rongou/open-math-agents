import OMAStatements.S_mo_83841
import Mathlib

-- Problem: mo-83841
-- Upstream: https://mathoverflow.net/questions/83841
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_83841

open OMA.S_mo_83841

lemma vec_ext {x y : W} (h : ∀ n, coeffVec x n = coeffVec y n) : x = y := by
  funext i
  apply HahnSeries.ext
  funext n
  exact congrFun (h n) i

lemma coeff_add (x y : W) (n : ℤ) :
    coeffVec (x + y) n = coeffVec x n + coeffVec y n := by
  funext i
  exact HahnSeries.coeff_add

lemma coeff_sub (x y : W) (n : ℤ) :
    coeffVec (x - y) n = coeffVec x n - coeffVec y n := by
  funext i
  exact HahnSeries.coeff_sub

lemma coeff_mono (m n : ℤ) (u : V) :
    coeffVec (monomial m u) n = if n = m then u else 0 := by
  by_cases h : n = m
  · rw [if_pos h, h]
    funext i
    exact HahnSeries.coeff_single_same m (u i)
  · rw [if_neg h]
    funext i
    exact HahnSeries.coeff_single_of_ne (r := u i) h

lemma coeff_shift (m n : ℤ) (x : W) :
    coeffVec (shift m x) n = coeffVec x (n - m) := by
  funext i
  change (HahnSeries.single m (1 : ℂ) * x i).coeff n = _
  rw [HahnSeries.coeff_single_mul, one_mul]
  rfl

lemma coeff_act (A : Mat) (x : W) (n : ℤ) :
    coeffVec (act A x) n = A.mulVec (coeffVec x n) := by
  funext i
  simp only [coeffVec, act, Matrix.mulVec, dotProduct, Matrix.map_apply,
    HahnSeries.coeff_sum, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

lemma coeff_loop (A : Mat) (x : W) (n : ℤ) :
    coeffVec (loop A x) n = coeffVec x n + A.mulVec (coeffVec x (n + 1)) := by
  rw [loop, coeff_add, coeff_shift, coeff_act, sub_neg_eq_add]

lemma shift_comp (a b : ℤ) (x : W) : shift a (shift b x) = shift (a + b) x := by
  apply vec_ext
  intro n
  simp only [coeff_shift]
  congr 1
  omega

lemma shift_zero (x : W) : shift 0 x = x := by
  apply vec_ext
  intro n
  simp only [coeff_shift, sub_zero]

lemma standard_range :
    standardLattice = Set.range (fun y : Fin 2 → PowerSeries ℂ => fun i => (y i : K)) := by
  classical
  ext x
  constructor
  · intro hx
    refine ⟨fun i => PowerSeries.mk fun n => (x i).coeff n, ?_⟩
    funext i
    apply HahnSeries.ext
    funext n
    cases n with
    | ofNat n =>
      change ((PowerSeries.mk (fun m => (x i).coeff m) : PowerSeries ℂ) : K).coeff
        (n : ℤ) = _
      rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]
      rfl
    | negSucc n =>
      have hz := congrFun (hx (Int.negSucc n) (Int.negSucc_lt_zero n)) i
      change ((PowerSeries.mk (fun m => (x i).coeff m) : PowerSeries ℂ) : K).coeff
        (Int.negSucc n) = _
      rw [show (x i).coeff (Int.negSucc n) = 0 from hz]
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨m, hm⟩
      change (m : ℤ) = Int.negSucc n at hm
      omega
  · rintro ⟨y, rfl⟩ n hn
    funext i
    change ((y i : K).coeff n) = 0
    apply HahnSeries.embDomain_of_notMem_range
    rintro ⟨m, hm⟩
    change (m : ℤ) = n at hm
    omega

lemma shift_to_standard (x : W) (hx : x ∈ baseLattice) : shift 1 x ∈ standardLattice := by
  intro n hn
  rw [coeff_shift]
  exact hx _ (by omega)

lemma base_range :
    baseLattice = Set.range
      (fun y : Fin 2 → PowerSeries ℂ => shift (-1) (fun i => (y i : K))) := by
  ext x
  constructor
  · intro hx
    have hs := shift_to_standard x hx
    rw [standard_range] at hs
    obtain ⟨y, hy⟩ := hs
    refine ⟨y, ?_⟩
    change shift (-1) (fun i => (y i : K)) = x
    change (fun i => (y i : K)) = shift 1 x at hy
    rw [hy, shift_comp]
    exact shift_zero x
  · rintro ⟨y, rfl⟩ n hn
    have hs : (fun i => (y i : K)) ∈ standardLattice := by
      rw [standard_range]
      exact ⟨y, rfl⟩
    change coeffVec (shift (-1) (fun i => (y i : K))) n = 0
    rw [coeff_shift]
    exact hs _ (by omega)

lemma quotient_coeff (x : W) (hx : x ∈ baseLattice) (u : V) :
    x - monomial (-1) u ∈ standardLattice ↔ coeffVec x (-1) = u := by
  constructor
  · intro h
    have hh := h (-1) (by omega)
    rw [coeff_sub, coeff_mono, if_pos rfl, sub_eq_zero] at hh
    exact hh
  · intro h n hn
    rw [coeff_sub, coeff_mono]
    by_cases he : n = -1
    · subst n
      simp only [if_true, h, sub_self]
    · rw [if_neg he, sub_zero]
      exact hx _ (by omega)

lemma mono_base (u : V) :
    monomial (-1) u ∈ baseLattice ∧ coeffVec (monomial (-1) u) (-1) = u := by
  constructor
  · intro n hn
    rw [coeff_mono, if_neg (by omega)]
  · rw [coeff_mono, if_pos rfl]

lemma nil_square (A : Mat) (hA : IsNilpotent A) : A * A = 0 := by
  have hc := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA).eq_zero
  have hcp : A.charpoly = Polynomial.X ^ 2 := by
    simpa only [sub_eq_zero, Fintype.card_fin] using hc
  have h := Matrix.aeval_self_charpoly A
  rw [hcp, map_pow, Polynomial.aeval_X, pow_two] at h
  exact h

lemma square_vec (A : Mat) (hA : A * A = 0) (u : V) :
    A.mulVec (A.mulVec u) = 0 := by
  rw [Matrix.mulVec_mulVec, hA, Matrix.zero_mulVec]

lemma loop_matrix (A : Mat) (x : W) :
    loop A x =
      ((1 : Matrix (Fin 2) (Fin 2) K) +
        (HahnSeries.single (-1) 1 : K) • (A.map (HahnSeries.C : ℂ →+* K))).mulVec x := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rfl

lemma loop_inverse (A : Mat) (hA : A * A = 0) (x : W) :
    loop (-A) (loop A x) = x := by
  apply vec_ext
  intro n
  simp only [coeff_loop, Matrix.neg_mulVec, Matrix.mulVec_add, square_vec A hA,
    neg_zero, add_zero, add_neg_cancel_right]

lemma graph_coeff (A : Mat) (x : W) :
    x ∈ graphLattice A ↔
      (∀ n : ℤ, n < -2 → coeffVec x n = 0) ∧
        coeffVec x (-2) = A.mulVec (coeffVec x (-1)) := by
  constructor
  · rintro ⟨u, w, hw, rfl⟩
    constructor
    · intro n hn
      simp only [coeff_add, coeff_mono, if_neg (show n ≠ -1 by omega),
        if_neg (show n ≠ -2 by omega), hw n (by omega), add_zero]
    · have h₁ : coeffVec (w + monomial (-1) u + monomial (-2) (A.mulVec u)) (-1) = u := by
        simp only [coeff_add, coeff_mono, if_true, if_neg (show (-1 : ℤ) ≠ -2 by omega),
          hw (-1) (by omega), zero_add, add_zero]
      rw [h₁]
      simp only [coeff_add, coeff_mono, if_true, if_neg (show (-2 : ℤ) ≠ -1 by omega),
        hw (-2) (by omega), add_zero, zero_add]
  · rintro ⟨hl, he⟩
    let u := coeffVec x (-1)
    let w := x - monomial (-1) u - monomial (-2) (A.mulVec u)
    refine ⟨u, w, ?_, ?_⟩
    · intro n hn
      change coeffVec (x - monomial (-1) u - monomial (-2) (A.mulVec u)) n = 0
      rw [coeff_sub, coeff_sub, coeff_mono, coeff_mono]
      rcases (show n = -1 ∨ n = -2 ∨ n < -2 by omega) with h | h | h
      · subst n
        simp only [if_true, if_neg (show (-1 : ℤ) ≠ -2 by omega), u, sub_self]
      · subst n
        simp only [if_neg (show (-2 : ℤ) ≠ -1 by omega), if_true, u, he, sub_zero, sub_self]
      · simp only [if_neg (show n ≠ -1 by omega), if_neg (show n ≠ -2 by omega),
          hl n h, sub_zero]
    · dsimp only [w]
      abel

lemma graph_image (A : Mat) (hA : A * A = 0) :
    graphLattice A = loop A '' baseLattice := by
  ext x
  rw [graph_coeff]
  constructor
  · rintro ⟨hl, he⟩
    refine ⟨loop (-A) x, ?_, ?_⟩
    · intro n hn
      rw [coeff_loop, Matrix.neg_mulVec]
      rcases (show n = -2 ∨ n < -2 by omega) with h | h
      · subst n
        have hindex : (-2 : ℤ) + 1 = -1 := by omega
        rw [hindex, he, add_neg_cancel]
      · rw [hl n h, zero_add]
        rcases (show n = -3 ∨ n < -3 by omega) with hn₃ | hn₃
        · subst n
          have hindex : (-3 : ℤ) + 1 = -2 := by omega
          rw [hindex, he, square_vec A hA, neg_zero]
        · rw [hl (n + 1) (by omega), Matrix.mulVec_zero, neg_zero]
    · simpa only [neg_neg] using loop_inverse (-A) (by simpa only [neg_mul_neg] using hA) x
  · rintro ⟨y, hy, rfl⟩
    constructor
    · intro n hn
      rw [coeff_loop, hy n (by omega), hy (n + 1) (by omega), Matrix.mulVec_zero, add_zero]
    · simp only [coeff_loop, Matrix.mulVec_add, square_vec A hA, add_zero]
      rw [hy (-2) (by omega), zero_add]
      congr 2

lemma graph_shift (A : Mat) (hA : A * A = 0) (x : W) (hx : x ∈ graphLattice A) :
    shift 1 x ∈ graphLattice A ∧
      coeffVec (shift 1 x) (-1) = A.mulVec (coeffVec x (-1)) := by
  obtain ⟨hl, he⟩ := (graph_coeff A x).mp hx
  have h₁ : coeffVec (shift 1 x) (-1) = A.mulVec (coeffVec x (-1)) := by
    rw [coeff_shift, show (-1 : ℤ) - 1 = -2 by omega]
    exact he
  refine ⟨(graph_coeff A (shift 1 x)).mpr ⟨?_, ?_⟩, h₁⟩
  · intro n hn
    rw [coeff_shift]
    exact hl _ (by omega)
  · rw [h₁, square_vec A hA, coeff_shift]
    exact hl _ (by omega)

lemma graph_terms (A : Mat) (hA : A * A = 0) (u : V) :
    graphTerm A 0 u = monomial (-2) (A.mulVec u) ∧
      ∀ k : ℕ, graphTerm A (k + 1) u = 0 := by
  constructor
  · simp [graphTerm]
  · intro k
    unfold graphTerm
    rw [pow_succ', ← Matrix.mul_assoc, hA, zero_mul, Matrix.zero_mulVec]
    funext i
    exact HahnSeries.single_eq_zero

lemma ambient_act_coeff (A : Mat) (hA : A * A = 0) (x : W) (k : ℕ) (n : ℤ) :
    coeffVec (act A (ambientPower A x k)) n = coeffVec (act A x) (n - (k : ℤ)) := by
  induction k generalizing n with
  | zero => simp [ambientPower]
  | succ k ih =>
    rw [ambientPower, coeff_act, coeff_add, coeff_shift, Matrix.mulVec_add,
      coeff_act, square_vec A hA, add_zero, ← coeff_act, ih]
    congr 1
    omega

lemma ambient_terms (A : Mat) (hA : A * A = 0) (k : ℕ) (x : W) :
    ambientTerm A k x = shift (-1) (act A x) := by
  apply vec_ext
  intro n
  rw [ambientTerm, coeff_shift, ambient_act_coeff A hA, coeff_shift]
  congr 1
  omega

lemma ambient_nonsummable (A : Mat) (hA : A * A = 0) (u : V) (i : Fin 2)
    (hi : A.mulVec u i ≠ 0) :
    ¬ Summable (fun k : ℕ => (ambientTerm A k (monomial 0 u) i).coeff (-1)) := by
  have ht (k : ℕ) : (ambientTerm A k (monomial 0 u) i).coeff (-1) = A.mulVec u i := by
    change coeffVec (ambientTerm A k (monomial 0 u)) (-1) i = _
    rw [ambient_terms A hA, coeff_shift, coeff_act, coeff_mono, if_pos (by omega)]
  simpa only [ht, summable_const_iff] using hi

end OMA.Aux_mo_83841

theorem OMA.solution : type_of% @OMA.S_mo_83841.main := by
  open OMA.S_mo_83841 OMA.Aux_mo_83841 in
  refine ⟨standard_range, base_range, quotient_coeff, mono_base, shift_to_standard, ?_, ?_⟩
  · intro u
    rw [quotientT, coeff_shift, coeff_mono, if_neg (by omega)]
  · intro A h
    have hs := nil_square A h
    refine ⟨graph_image A hs, loop_matrix A, ?_, graph_coeff A, graph_shift A hs,
      graph_terms A hs, ambient_terms A hs, ambient_nonsummable A hs⟩
    intro x
    refine ⟨loop_inverse A hs x, ?_⟩
    simpa only [neg_neg] using loop_inverse (-A) (by simpa only [neg_mul_neg] using hs) x
