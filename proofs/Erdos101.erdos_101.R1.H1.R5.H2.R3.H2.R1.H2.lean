import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R5.H2.R3.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R5.H2.R3.H2.R1
-- Credit: @MatEE404
-- H2 := if eta |S|^K of the K-tuples (K = (d+1)^2) of points of A have dependent monomial rows
-- (x^a y^b, a, b <= d), then a nonzero polynomial of degree <= 2d vanishes on (eta/K)|S| points of A.
-- Proof: suppose every such polynomial vanishes on fewer than (eta/K)|S| points of A. A dependent
-- tuple has a row in the span of the other K - 1 rows; that span is proper, so a nonzero functional
-- kills it, and a functional on the rows is a polynomial of degree <= 2d. For fixed other entries
-- the remaining entry has fewer than (eta/K)|S| choices, so fewer than K |A|^(K-1) (eta/K)|S|
-- <= eta |S|^K tuples are dependent: contradiction.

namespace OMA.E101G

open MvPolynomial

noncomputable def mono {d : ℕ} (e : Fin (d + 1) × Fin (d + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e.1.val + Finsupp.single 1 e.2.val

lemma mono_apply0 {d : ℕ} (e : Fin (d + 1) × Fin (d + 1)) : mono e 0 = e.1.val := by
  simp [mono]

lemma mono_apply1 {d : ℕ} (e : Fin (d + 1) × Fin (d + 1)) : mono e 1 = e.2.val := by
  simp [mono]

lemma mono_inj {d : ℕ} : Function.Injective (mono (d := d)) := by
  intro e e' h
  have h0 := congrArg (fun s => s 0) h
  have h1 := congrArg (fun s => s 1) h
  simp only [mono_apply0, mono_apply1] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

lemma poly_of_fun (d : ℕ) (ψ : (Fin (d + 1) × Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ) (hψ : ψ ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2 * d ∧ ∀ x : Fin 2 → ℝ,
      eval x F = ψ (fun k => (x 0) ^ k.1.val * (x 1) ^ k.2.val) := by
  classical
  let c : Fin (d + 1) × Fin (d + 1) → ℝ := fun e => ψ (fun j => if e = j then 1 else 0)
  let F : MvPolynomial (Fin 2) ℝ := ∑ e, monomial (mono e) (c e)
  have hco : ∀ e, F.coeff (mono e) = c e := by
    intro e
    simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (mono_inj h)
    · simp
  refine ⟨F, ?_, ?_, ?_⟩
  · intro h0
    apply hψ
    apply LinearMap.ext
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ ψ v, LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro e _
    have : c e = 0 := by rw [← hco e, h0, MvPolynomial.coeff_zero]
    change v e • c e = 0
    rw [this, smul_zero]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun e _ => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, mono_apply0, mono_apply1]
    have h1 := e.1.2
    have h2 := e.2.2
    show e.1.val + e.2.val ≤ 2 * d
    omega
  · intro x
    rw [LinearMap.pi_apply_eq_sum_univ ψ, map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [MvPolynomial.eval_monomial, smul_eq_mul, mul_comm,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mono_apply0, mono_apply1]

end OMA.E101G

open EuclideanGeometry

open MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H2_R1.H2 := by
  classical
  intro d η hη
  set K := (d + 1) ^ 2 with hK
  have hKpos : 0 < K := by positivity
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hcardI : Fintype.card (Fin (d + 1) × Fin (d + 1)) = K := by
    rw [Fintype.card_prod, Fintype.card_fin, hK, sq]
  refine ⟨η / K, by positivity, ?_⟩
  intro S A hAS hbad
  by_contra H
  simp only [not_exists, not_and, not_le] at H
  set n := S.card with hn
  have hAn : A.card ≤ n := Finset.card_le_card hAS
  let rowT : A → (Fin (d + 1) × Fin (d + 1) → ℝ) := fun x k =>
    ((x : ℝ²) 0) ^ k.1.val * ((x : ℝ²) 1) ^ k.2.val
  have hsmall : ∀ ψ : (Fin (d + 1) × Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ, ψ ≠ 0 →
      ((Finset.univ.filter (fun x : A => ψ (rowT x) = 0)).card : ℝ) < η / K * n := by
    intro ψ hψ
    obtain ⟨F, hF0, hFd, hev⟩ := OMA.E101G.poly_of_fun d ψ hψ
    have := H F hF0 hFd
    refine lt_of_le_of_lt ?_ this
    apply Nat.cast_le.2
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      refine ⟨x.2, ?_⟩
      rw [hev]
      exact hx
    · intro x _ y _ h
      exact Subtype.ext h
  have hnpos : 0 < n := by
    have := H 1 one_ne_zero (by simp)
    have h0 : (0 : ℝ) < η / K * n := lt_of_le_of_lt (Nat.cast_nonneg _) this
    by_contra hz
    have : n = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at h0
    exact lt_irrefl _ h0
  have hAne : A.Nonempty := by
    by_contra hA
    rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    haveI : IsEmpty (↥(∅ : Finset ℝ²)) := ⟨fun x => Finset.notMem_empty _ x.2⟩
    haveI : Nonempty (Fin (d + 1) × Fin (d + 1)) := ⟨(0, 0)⟩
    have h0 : (Finset.univ : Finset ((Fin (d + 1) × Fin (d + 1)) → (∅ : Finset ℝ²))) = ∅ := by
      rw [Finset.univ_eq_empty_iff]
      infer_instance
    rw [h0, Finset.filter_empty, Finset.card_empty, Nat.cast_zero] at hbad
    have : (0 : ℝ) < η * (n : ℝ) ^ K := by positivity
    linarith
  obtain ⟨x0, hx0⟩ := hAne
  let Bi : (Fin (d + 1) × Fin (d + 1)) → Finset ((Fin (d + 1) × Fin (d + 1)) → A) := fun i =>
    Finset.univ.filter (fun u => rowT (u i) ∈
      Submodule.span ℝ (Set.range (fun j : {j // j ≠ i} => rowT (u j))))
  have hsub : ((Finset.univ : Finset ((Fin (d + 1) × Fin (d + 1)) → A)).filter (fun t =>
        ¬ LinearIndependent ℝ (fun j (k : (Fin (d + 1) × Fin (d + 1))) =>
          ((t j : ℝ²) 0) ^ k.1.val * ((t j : ℝ²) 1) ^ k.2.val))) ⊆ Finset.univ.biUnion Bi := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [linearIndependent_iff_notMem_span] at hu
    push_neg at hu
    obtain ⟨i, hi⟩ := hu
    have himg : (fun j (k : (Fin (d + 1) × Fin (d + 1))) =>
          ((u j : ℝ²) 0) ^ k.1.val * ((u j : ℝ²) 1) ^ k.2.val) '' (Set.univ \ {i}) =
        Set.range (fun j : {j // j ≠ i} => rowT (u j)) := by
      ext v
      simp only [Set.mem_image, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and,
        Set.mem_range, Subtype.exists]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
    rw [himg] at hi
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, by simp only [Bi, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi⟩
  let W (i : Fin (d + 1) × Fin (d + 1)) := {j // j ≠ i} → A
  have hBi : ∀ i, ((Bi i).card : ℝ) < Fintype.card (W i) * (η / K * n) := by
    intro i
    have hS : ∀ w : W i, ((Finset.univ.filter (fun x : A => rowT x ∈
        Submodule.span ℝ (Set.range (fun j => rowT (w j))))).card : ℝ) < η / K * n := by
      intro w
      have hlt : Submodule.span ℝ (Set.range (fun j => rowT (w j))) < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        have h1 := finrank_range_le_card (R := ℝ) (fun j => rowT (w j))
        rw [Set.finrank, htop, finrank_top, Module.finrank_fintype_fun_eq_card, hcardI,
          Fintype.card_subtype_compl, hcardI, Fintype.card_unique] at h1
        omega
      obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
      refine lt_of_le_of_lt ?_ (hsmall φ hφ)
      apply Nat.cast_le.2
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact LinearMap.mem_ker.1 (hker hx)
    have hcard : (Bi i).card = ∑ w : W i, (Finset.univ.filter (fun x : A => rowT x ∈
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
        have e1 : ((Equiv.piSplitAt i (fun _ => A)).symm (x, w)) i = x := by
          simp [Equiv.piSplitAt]
        have e3 : ∀ j : {j // j ≠ i}, ((Equiv.piSplitAt i (fun _ => A)).symm (x, w)) j = w j :=
          fun j => by simp [Equiv.piSplitAt, j.2]
        refine ⟨(Equiv.piSplitAt i (fun _ => A)).symm (x, w), ?_, ?_⟩
        · simp only [Bi, Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [e1, e3]
          exact hwx
        · simp only [e1, e3]
    rw [hcard]
    push_cast
    haveI : Nonempty (W i) := ⟨fun _ => ⟨x0, hx0⟩⟩
    calc ∑ w : W i, ((Finset.univ.filter (fun x : A => rowT x ∈
          Submodule.span ℝ (Set.range (fun j => rowT (w j))))).card : ℝ)
        < ∑ _w : W i, η / K * n := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          (fun w _ => hS w)
      _ = Fintype.card (W i) * (η / K * n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hW : ∀ i, (Fintype.card (W i) : ℝ) * n ≤ (n : ℝ) ^ K := by
    intro i
    have hc : Fintype.card (W i) = A.card ^ (K - 1) := by
      simp only [W, Fintype.card_fun, Fintype.card_subtype_compl, hcardI, Fintype.card_unique,
        Fintype.card_coe]
    rw [hc]
    push_cast
    have h1 : (A.card : ℝ) ^ (K - 1) ≤ (n : ℝ) ^ (K - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hAn) _
    calc (A.card : ℝ) ^ (K - 1) * n ≤ (n : ℝ) ^ (K - 1) * n :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = (n : ℝ) ^ K := by rw [← pow_succ, Nat.sub_add_cancel hKpos]
  have htot := Finset.card_le_card hsub
  have hU := Finset.card_biUnion_le (s := Finset.univ) (t := Bi)
  have hlt : (∑ i, ((Bi i).card : ℝ)) < ∑ _i : Fin (d + 1) × Fin (d + 1), η * (n : ℝ) ^ K / K := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    calc ((Bi i).card : ℝ) < Fintype.card (W i) * (η / K * n) := hBi i
      _ = η / K * (Fintype.card (W i) * n) := by ring
      _ ≤ η / K * (n : ℝ) ^ K := mul_le_mul_of_nonneg_left (hW i) (by positivity)
      _ = η * (n : ℝ) ^ K / K := by ring
  rw [Finset.sum_const, Finset.card_univ, hcardI, nsmul_eq_mul] at hlt
  rw [mul_div_cancel₀ _ hKr.ne'] at hlt
  have hcast : ((Finset.univ.biUnion Bi).card : ℝ) ≤ ∑ i, ((Bi i).card : ℝ) := by
    exact_mod_cast hU
  have hcast2 := (Nat.cast_le (α := ℝ)).2 htot
  linarith
