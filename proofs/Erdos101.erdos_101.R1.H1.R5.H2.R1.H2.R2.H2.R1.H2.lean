import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R5.H2.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R5.H2.R1.H2.R2.H2.R1
-- Credit: @MatEE404
-- H2 := if a fraction a of the k-tuples (k = 3(d+1)) of points of T give linearly dependent rows
-- (x^e f(x)^t), then some nonzero (Q, R, P) of degree <= d vanishes, as Q f^2 + R f + P, on a/k of T.
-- Proof: suppose every such combination vanishes on fewer than (a/k)|T| points. A dependent tuple
-- has a row i in the span of the other k - 1 rows; that span is proper, so a nonzero functional,
-- i.e. a nonzero (Q, R, P), kills it. For fixed other entries the i-th entry then has fewer than
-- (a/k)|T| choices, so at most k * |T|^(k-1) * (a/k)|T| = a|T|^k tuples are dependent: contradiction.

namespace OMA.E101P

open Polynomial

def row (d : ℕ) (f : ℝ → ℝ) (x : ℝ) : Fin (d + 1) × Fin 3 → ℝ :=
  fun j => x ^ j.1.val * f x ^ j.2.val

lemma polys (d : ℕ) (f : ℝ → ℝ) (φ : (Fin (d + 1) × Fin 3 → ℝ) →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) :
    ∃ Q R P : Polynomial ℝ, (Q ≠ 0 ∨ R ≠ 0 ∨ P ≠ 0) ∧ Q.natDegree ≤ d ∧ R.natDegree ≤ d ∧
      P.natDegree ≤ d ∧
      ∀ x, Q.eval x * (f x) ^ 2 + R.eval x * f x + P.eval x = φ (row d f x) := by
  classical
  let c : Fin (d + 1) × Fin 3 → ℝ := fun j => φ (fun i => if j = i then 1 else 0)
  let pol : Fin 3 → Polynomial ℝ := fun t => ∑ e : Fin (d + 1), C (c (e, t)) * X ^ (e : ℕ)
  have hcoeff : ∀ t (e : Fin (d + 1)), (pol t).coeff e = c (e, t) := by
    intro t e
    simp only [pol, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  have hdeg : ∀ t, (pol t).natDegree ≤ d := by
    intro t
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro e _
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp e.2)
  have heval : ∀ t x, (pol t).eval x = ∑ e : Fin (d + 1), c (e, t) * x ^ (e : ℕ) := by
    intro t x
    simp [pol, Polynomial.eval_finset_sum]
  refine ⟨pol 2, pol 1, pol 0, ?_, hdeg 2, hdeg 1, hdeg 0, ?_⟩
  · by_contra hall
    simp only [not_or, not_not] at hall
    apply hφ
    apply LinearMap.ext
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ φ v, LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    rintro ⟨e, t⟩ _
    have hc : c (e, t) = 0 := by
      rw [← hcoeff t e]
      fin_cases t <;> simp [hall.1, hall.2.1, hall.2.2]
    change v (e, t) • c (e, t) = 0
    rw [hc, smul_zero]
  · intro x
    rw [LinearMap.pi_apply_eq_sum_univ φ, heval, heval, heval, Fintype.sum_prod_type]
    simp only [row, smul_eq_mul]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [Fin.sum_univ_three]
    change c (e, 2) * x ^ (e : ℕ) * f x ^ 2 + c (e, 1) * x ^ (e : ℕ) * f x + c (e, 0) * x ^ (e : ℕ) =
      x ^ (e : ℕ) * f x ^ (0 : ℕ) * c (e, 0) + x ^ (e : ℕ) * f x ^ (1 : ℕ) * c (e, 1) +
        x ^ (e : ℕ) * f x ^ (2 : ℕ) * c (e, 2)
    ring

lemma image_eq {k : ℕ} {α : Type} (g : α → (Fin (d + 1) × Fin 3 → ℝ)) (u : Fin k → α) (i : Fin k) :
    (g ∘ u) '' (Set.univ \ {i}) = Set.range (fun j : {j // j ≠ i} => g (u j)) := by
  ext v
  simp only [Set.mem_image, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and,
    Set.mem_range, Function.comp_apply, Subtype.exists]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩

end OMA.E101P

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  intro d a ha T f hbad
  dsimp only at hbad
  by_contra H
  simp only [not_exists, not_and, not_le] at H
  set k := 3 * (d + 1) with hk
  set n := T.card with hn
  have hkpos : 0 < k := by omega
  have hfac : (0 : ℝ) < a / (k : ℕ) := by positivity
  -- zero sets of nonzero functionals are small
  have hsmall : ∀ φ : (Fin (d + 1) × Fin 3 → ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 →
      ((T.filter (fun x => φ (OMA.E101P.row d f x) = 0)).card : ℝ) < a / (k : ℕ) * n := by
    intro φ hφ
    obtain ⟨Q, R, P, hne, hQ, hR, hP, hev⟩ := OMA.E101P.polys d f φ hφ
    have := H Q R P hne hQ hR hP
    have heq : T.filter (fun x => φ (OMA.E101P.row d f x) = 0) =
        T.filter (fun x => Q.eval x * (f x) ^ 2 + R.eval x * f x + P.eval x = 0) := by
      apply Finset.filter_congr
      intro x _
      rw [hev x]
    rw [heq]
    exact this
  have hnpos : 0 < n := by
    have := H 1 0 0 (Or.inl one_ne_zero) (by simp) (by simp) (by simp)
    have h0 : (0 : ℝ) < a / (k : ℕ) * n := lt_of_le_of_lt (Nat.cast_nonneg _) this
    by_contra hz
    have : n = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at h0
    exact lt_irrefl _ h0
  obtain ⟨x0, hx0⟩ := Finset.card_pos.1 hnpos
  let rowT : T → (Fin (d + 1) × Fin 3 → ℝ) := fun x => OMA.E101P.row d f x
  let Bi : Fin k → Finset (Fin k → T) := fun i =>
    Finset.univ.filter (fun u => rowT (u i) ∈
      Submodule.span ℝ (Set.range (fun j : {j // j ≠ i} => rowT (u j))))
  have hsub : (Finset.univ.filter (fun u : Fin k → T => ¬ LinearIndependent ℝ (fun i : Fin k =>
      fun j : Fin (d + 1) × Fin 3 => (u i : ℝ) ^ j.1.val * f (u i) ^ j.2.val))) ⊆
      Finset.univ.biUnion Bi := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [linearIndependent_iff_notMem_span] at hu
    push_neg at hu
    obtain ⟨i, hi⟩ := hu
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨i, ?_⟩
    simp only [Bi, Finset.mem_filter, Finset.mem_univ, true_and]
    have := OMA.E101P.image_eq rowT u i
    rw [← this]
    exact hi
  -- the fibres
  let W (i : Fin k) := {j // j ≠ i} → T
  have hWcard : ∀ i : Fin k, (n : ℝ) * Fintype.card (W i) = (n : ℝ) ^ k := by
    intro i
    have h1 := Fintype.card_congr (Equiv.piSplitAt i (fun _ => T))
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h1
    exact_mod_cast h1.symm
  have hBi : ∀ i : Fin k, ((Bi i).card : ℝ) < Fintype.card (W i) * (a / (k : ℕ) * n) := by
    intro i
    have hS : ∀ w : W i, ((Finset.univ.filter (fun x : T => rowT x ∈
        Submodule.span ℝ (Set.range (fun j => rowT (w j))))).card : ℝ) < a / (k : ℕ) * n := by
      intro w
      have hlt : Submodule.span ℝ (Set.range (fun j => rowT (w j))) < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        have h1 := finrank_range_le_card (R := ℝ) (fun j => rowT (w j))
        rw [Set.finrank, htop, finrank_top, Module.finrank_fintype_fun_eq_card,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_compl,
          Fintype.card_fin, Fintype.card_unique] at h1
        omega
      obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
      refine lt_of_le_of_lt ?_ (hsmall φ hφ)
      apply Nat.cast_le.2
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
        simp only [Finset.coe_filter, Set.mem_setOf_eq]
        exact ⟨x.2, LinearMap.mem_ker.1 (hker hx)⟩
      · intro x _ y _ h
        exact Subtype.ext h
    have hcard : (Bi i).card = ∑ w : W i, (Finset.univ.filter (fun x : T => rowT x ∈
        Submodule.span ℝ (Set.range (fun j => rowT (w j))))).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun u _ => ⟨fun j => u j, u i⟩)
      · intro u hu
        simp only [Bi, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact hu
      · intro u₁ _ u₂ _ h
        have h' := Sigma.mk.inj_iff.1 h
        funext j
        by_cases hj : j = i
        · subst hj
          exact eq_of_heq h'.2
        · exact congrFun h'.1 ⟨j, hj⟩
      · rintro ⟨w, x⟩ hwx
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hwx
        refine ⟨(Equiv.piSplitAt i (fun _ => T)).symm (x, w), ?_, ?_⟩
        · simp only [Bi, Finset.mem_filter, Finset.mem_univ, true_and]
          have e1 : ((Equiv.piSplitAt i (fun _ => T)).symm (x, w)) i = x := by
            simp [Equiv.piSplitAt]
          have e2 : (fun j : {j // j ≠ i} => ((Equiv.piSplitAt i (fun _ => T)).symm (x, w)) j) = w := by
            funext j
            simp [Equiv.piSplitAt, j.2]
          have e3 : ∀ j : {j // j ≠ i}, ((Equiv.piSplitAt i (fun _ => T)).symm (x, w)) j = w j :=
            fun j => by simp [Equiv.piSplitAt, j.2]
          simp only [e1, e3]
          exact hwx
        · have e1 : ((Equiv.piSplitAt i (fun _ => T)).symm (x, w)) i = x := by
            simp [Equiv.piSplitAt]
          have e2 : (fun j : {j // j ≠ i} => ((Equiv.piSplitAt i (fun _ => T)).symm (x, w)) j) = w := by
            funext j
            simp [Equiv.piSplitAt, j.2]
          rw [e1, e2]
    rw [hcard]
    push_cast
    haveI : Nonempty (W i) := ⟨fun _ => ⟨x0, hx0⟩⟩
    calc ∑ w : W i, ((Finset.univ.filter (fun x : T => rowT x ∈
          Submodule.span ℝ (Set.range (fun j => rowT (w j))))).card : ℝ)
        < ∑ _w : W i, a / (k : ℕ) * n := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          (fun w _ => hS w)
      _ = Fintype.card (W i) * (a / (k : ℕ) * n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htot := Finset.card_le_card hsub
  have hU := Finset.card_biUnion_le (s := Finset.univ) (t := Bi)
  have hlt : (∑ i : Fin k, ((Bi i).card : ℝ)) < ∑ _i : Fin k, a * (n : ℝ) ^ k / k := by
    haveI : NeZero k := ⟨by omega⟩
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    have h1 := hBi i
    have h2 := hWcard i
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hkpos
    calc ((Bi i).card : ℝ) < Fintype.card (W i) * (a / (k : ℕ) * n) := h1
      _ = a * ((n : ℝ) * Fintype.card (W i)) / k := by push_cast; field_simp
      _ = a * (n : ℝ) ^ k / k := by rw [h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
  rw [mul_div_cancel₀ _ hk0] at hlt
  have hcast : ((Finset.univ.biUnion Bi).card : ℝ) ≤ ∑ i : Fin k, ((Bi i).card : ℝ) := by
    exact_mod_cast hU
  have hcast2 := (Nat.cast_le (α := ℝ)).2 htot
  linarith
