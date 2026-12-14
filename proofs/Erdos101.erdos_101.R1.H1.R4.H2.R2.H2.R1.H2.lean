import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R4.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R4.H2.R2.H2.R1
-- Credit: @MatEE404
-- H2 := if eps n^k of the k-samples (k = (d+1)(d+2)/2) of A lie, as points (f t, t), on a common
-- nonzero curve of degree <= d, then one nonzero curve of degree <= d contains (eps/k) n of them.
-- Proof: a polynomial of degree <= d is a functional on the monomial rows (x^a y^b, a+b <= d), and
-- there are at most k such monomials. Suppose every nonzero curve contains fewer than (eps/k) n of
-- the points. A bad sample has its rows in a proper subspace, so some row lies in the span of the
-- others, which is proper; a nonzero functional on that span is a nonzero curve, so for fixed other
-- entries there are fewer than (eps/k) n choices, and fewer than k n^(k-1) (eps/k) n = eps n^k bad
-- samples in all: contradiction.

namespace OMA.E101M

open MvPolynomial

abbrev Ix (d : ℕ) := {e : Fin (d + 1) × Fin (d + 1) // e.1.val + e.2.val ≤ d}

noncomputable def mono {d : ℕ} (e : Ix d) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e.1.1.val + Finsupp.single 1 e.1.2.val

lemma mono_apply0 {d : ℕ} (e : Ix d) : mono e 0 = e.1.1.val := by
  simp [mono]

lemma mono_apply1 {d : ℕ} (e : Ix d) : mono e 1 = e.1.2.val := by
  simp [mono]

lemma mono_inj {d : ℕ} : Function.Injective (mono (d := d)) := by
  intro e e' h
  have h0 := congrArg (fun s => s 0) h
  have h1 := congrArg (fun s => s 1) h
  simp only [mono_apply0, mono_apply1] at h0 h1
  apply Subtype.ext
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

noncomputable def row (d : ℕ) (x : Fin 2 → ℝ) : Ix d → ℝ := fun e => (mono e).prod fun i k => x i ^ k

lemma supp_mem {d : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hF : F.totalDegree ≤ d) (σ : Fin 2 →₀ ℕ)
    (hσ : σ ∈ F.support) : ∃ e : Ix d, mono e = σ := by
  have h := le_totalDegree hσ
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  refine ⟨⟨(⟨σ 0, by omega⟩, ⟨σ 1, by omega⟩), by simp only; omega⟩, ?_⟩
  ext j
  fin_cases j
  · simp [mono]
  · simp [mono]

lemma fun_of_poly (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (hF : F.totalDegree ≤ d) :
    ∃ φ : (Ix d → ℝ) →ₗ[ℝ] ℝ, (F ≠ 0 → φ ≠ 0) ∧ ∀ x, eval x F = φ (row d x) := by
  classical
  let φ : (Ix d → ℝ) →ₗ[ℝ] ℝ := ∑ e : Ix d, F.coeff (mono e) • (LinearMap.proj e : (Ix d → ℝ) →ₗ[ℝ] ℝ)
  have hφ : ∀ v, φ v = ∑ e : Ix d, F.coeff (mono e) * v e := by
    intro v
    simp [φ]
  refine ⟨φ, ?_, ?_⟩
  · intro hne h0
    obtain ⟨σ, hσ⟩ := MvPolynomial.ne_zero_iff.1 hne
    obtain ⟨e, rfl⟩ := supp_mem F hF σ (MvPolynomial.mem_support_iff.2 hσ)
    have := congrArg (fun f => f (fun e' => if e' = e then (1 : ℝ) else 0)) h0
    simp only [hφ, LinearMap.zero_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact hσ this
  · intro x
    rw [hφ, MvPolynomial.eval_eq]
    have himg : F.support ⊆ Finset.univ.image (mono (d := d)) := by
      intro σ hσ
      obtain ⟨e, he⟩ := supp_mem F hF σ hσ
      exact Finset.mem_image.2 ⟨e, Finset.mem_univ _, he⟩
    rw [Finset.sum_subset himg (fun σ _ hσ => by
      rw [MvPolynomial.notMem_support_iff.1 hσ, zero_mul])]
    rw [Finset.sum_image (fun a _ b _ h => mono_inj h)]
    rfl

lemma poly_of_fun (d : ℕ) (ψ : (Ix d → ℝ) →ₗ[ℝ] ℝ) (hψ : ψ ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧ ∀ x, eval x F = ψ (row d x) := by
  classical
  let c : Ix d → ℝ := fun e => ψ (fun j => if e = j then 1 else 0)
  let F : MvPolynomial (Fin 2) ℝ := ∑ e : Ix d, monomial (mono e) (c e)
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
    exact e.2
  · intro x
    rw [LinearMap.pi_apply_eq_sum_univ ψ, map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [MvPolynomial.eval_monomial, smul_eq_mul, mul_comm]
    rfl

lemma card_Ix (d : ℕ) : Fintype.card (Ix d) ≤ (d + 1) * (d + 2) / 2 := by
  have hsum : ∀ m : ℕ, (∑ s ∈ Finset.range (m + 1), (s + 1)) * 2 = (m + 1) * (m + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have hle : Fintype.card (Ix d) ≤ ∑ s ∈ Finset.range (d + 1), (s + 1) := by
    calc Fintype.card (Ix d) = (Finset.univ : Finset (Ix d)).card := Finset.card_univ.symm
      _ ≤ ((Finset.range (d + 1)).biUnion Finset.HasAntidiagonal.antidiagonal).card := by
          apply Finset.card_le_card_of_injOn (fun e : Ix d => (e.1.1.val, e.1.2.val))
          · intro e _
            simp only [Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio,
              Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal, exists_prop]
            exact ⟨e.1.1.val + e.1.2.val, by have := e.2; omega, rfl⟩
          · intro e _ e' _ h
            simp only [Prod.mk.injEq] at h
            exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      _ ≤ ∑ s ∈ Finset.range (d + 1), (Finset.HasAntidiagonal.antidiagonal s).card := Finset.card_biUnion_le
      _ = ∑ s ∈ Finset.range (d + 1), (s + 1) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.Nat.card_antidiagonal]
  have h2 := hsum d
  calc Fintype.card (Ix d) ≤ ∑ s ∈ Finset.range (d + 1), (s + 1) := hle
    _ = (d + 1) * (d + 2) / 2 := by rw [← h2, Nat.mul_div_cancel _ (by norm_num)]

end OMA.E101M

open MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H2_R1.H2 := by
  classical
  intro d ε hε
  set K := (d + 1) * (d + 2) / 2 with hK
  have hKpos : 0 < K := by
    rw [hK]
    apply Nat.div_pos _ (by norm_num)
    nlinarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  refine ⟨ε / K, by positivity, ?_⟩
  intro n A f hAn
  dsimp only
  intro hbad
  by_contra H
  simp only [not_exists, not_and, not_le] at H
  let rw' : ℝ → (OMA.E101M.Ix d → ℝ) := fun t => OMA.E101M.row d ![f t, t]
  have hsmall : ∀ ψ : (OMA.E101M.Ix d → ℝ) →ₗ[ℝ] ℝ, ψ ≠ 0 →
      ((A.filter (fun t => ψ (rw' t) = 0)).card : ℝ) < ε / K * n := by
    intro ψ hψ
    obtain ⟨F, hF0, hFd, hev⟩ := OMA.E101M.poly_of_fun d ψ hψ
    have := H F hF0 hFd
    have heq : A.filter (fun t => ψ (rw' t) = 0) = A.filter (fun t => eval ![f t, t] F = 0) := by
      apply Finset.filter_congr
      intro x _
      rw [hev]
    rw [heq]
    exact this
  have hnpos : 0 < n := by
    have := H 1 one_ne_zero (by simp)
    have h0 : (0 : ℝ) < ε / K * n := lt_of_le_of_lt (Nat.cast_nonneg _) this
    by_contra hz
    have : n = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at h0
    exact lt_irrefl _ h0
  have hAne : A.Nonempty := by
    by_contra hT
    rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    have h0 : (Fintype.piFinset (fun _ : Fin K => (∅ : Finset ℝ))) = ∅ := by
      haveI : NeZero K := ⟨hKpos.ne'⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      rw [Fintype.mem_piFinset] at ht
      exact Finset.notMem_empty _ (ht 0)
    rw [h0, Finset.filter_empty, Finset.card_empty, Nat.cast_zero] at hbad
    have : (0 : ℝ) < ε * (n : ℝ) ^ K := by positivity
    linarith
  obtain ⟨x0, hx0⟩ := hAne
  let Bi : Fin K → Finset (Fin K → ℝ) := fun i =>
    (Fintype.piFinset (fun _ : Fin K => A)).filter (fun t =>
      rw' (t i) ∈ Submodule.span ℝ (Set.range (fun j : {j // j ≠ i} => rw' (t j))) ∧
      Submodule.span ℝ (Set.range (fun j : {j // j ≠ i} => rw' (t j))) ≠ ⊤)
  have hsub : ((Fintype.piFinset (fun _ : Fin K => A)).filter
      (fun u => ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ i, eval ![f (u i), u i] F = 0)) ⊆ Finset.univ.biUnion Bi := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨htT, F, hF0, hFd, hFz⟩ := ht
    obtain ⟨φ, hφ0, hφ⟩ := OMA.E101M.fun_of_poly d F hFd
    have hφne := hφ0 hF0
    have hall : Submodule.span ℝ (Set.range (fun i => rw' (t i))) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro v ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← hφ]
      exact hFz i
    have hne : Submodule.span ℝ (Set.range (fun i => rw' (t i))) ≠ ⊤ := by
      intro htop
      rw [htop, top_le_iff, LinearMap.ker_eq_top] at hall
      exact hφne hall
    have hnli : ¬ LinearIndependent ℝ (fun i => rw' (t i)) := by
      intro hli
      have h1 := linearIndependent_iff_card_eq_finrank_span.1 hli
      have h2 := Submodule.finrank_lt hne
      rw [Module.finrank_fintype_fun_eq_card] at h2
      have h3 := OMA.E101M.card_Ix d
      rw [Fintype.card_fin] at h1
      change K = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i => rw' (t i)))) at h1
      omega
    rw [linearIndependent_iff_notMem_span] at hnli
    push_neg at hnli
    obtain ⟨i, hi⟩ := hnli
    have himg : (fun i => rw' (t i)) '' (Set.univ \ {i}) =
        Set.range (fun j : {j // j ≠ i} => rw' (t j)) := by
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
    refine ⟨i, ?_⟩
    simp only [Bi, Finset.mem_filter]
    refine ⟨htT, hi, ?_⟩
    intro htop
    apply hne
    rw [eq_top_iff, ← htop]
    apply Submodule.span_mono
    rintro v ⟨j, rfl⟩
    exact ⟨j, rfl⟩
  have hBi : ∀ i : Fin K, ((Bi i).card : ℝ) < (A.card : ℝ) ^ (K - 1) * (ε / K * n) := by
    intro i
    let PW := Fintype.piFinset (fun _ : {j // j ≠ i} => A)
    let Z : ({j // j ≠ i} → ℝ) → Finset ℝ := fun w => A.filter (fun x =>
      rw' x ∈ Submodule.span ℝ (Set.range (fun j => rw' (w j))) ∧
      Submodule.span ℝ (Set.range (fun j => rw' (w j))) ≠ ⊤)
    have hS : ∀ w, ((Z w).card : ℝ) < ε / K * n := by
      intro w
      by_cases htop : Submodule.span ℝ (Set.range (fun j => rw' (w j))) = ⊤
      · have : Z w = ∅ := by
          apply Finset.filter_false_of_mem
          intro x _ h
          exact h.2 htop
        rw [this, Finset.card_empty, Nat.cast_zero]
        positivity
      · obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 htop)
        refine lt_of_le_of_lt ?_ (hsmall φ hφ)
        apply Nat.cast_le.2
        apply Finset.card_le_card
        intro x hx
        simp only [Z, Finset.mem_filter] at hx
        simp only [Finset.mem_filter]
        exact ⟨hx.1, LinearMap.mem_ker.1 (hker hx.2.1)⟩
    have hcard : (Bi i).card = ∑ w ∈ PW, (Z w).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun u _ => ⟨fun j => u j, u i⟩)
      · intro u hu
        simp only [Bi, Finset.mem_filter, Fintype.mem_piFinset] at hu
        simp only [Finset.mem_sigma, PW, Z, Fintype.mem_piFinset, Finset.mem_filter]
        exact ⟨fun j => hu.1 j, hu.1 i, hu.2⟩
      · intro u₁ _ u₂ _ h
        have h' := Sigma.mk.inj_iff.1 h
        funext j
        by_cases hj : j = i
        · subst hj
          exact eq_of_heq h'.2
        · exact congrFun h'.1 ⟨j, hj⟩
      · rintro ⟨w, x⟩ hwx
        simp only [Finset.mem_sigma, PW, Z, Fintype.mem_piFinset, Finset.mem_filter] at hwx
        have e1 : ((Equiv.piSplitAt i (fun _ => ℝ)).symm (x, w)) i = x := by
          simp [Equiv.piSplitAt]
        have e3 : ∀ j : {j // j ≠ i}, ((Equiv.piSplitAt i (fun _ => ℝ)).symm (x, w)) j = w j :=
          fun j => by simp [Equiv.piSplitAt, j.2]
        refine ⟨(Equiv.piSplitAt i (fun _ => ℝ)).symm (x, w), ?_, ?_⟩
        · simp only [Bi, Finset.mem_filter, Fintype.mem_piFinset, e1, e3]
          refine ⟨?_, hwx.2.2⟩
          intro j
          by_cases hj : j = i
          · subst hj
            rw [e1]
            exact hwx.2.1
          · rw [e3 ⟨j, hj⟩]
            exact hwx.1 ⟨j, hj⟩
        · simp only [e1, e3]
    have hPW : PW.card = A.card ^ (K - 1) := by
      simp only [PW, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hPWne : PW.Nonempty := ⟨fun _ => x0, Fintype.mem_piFinset.2 fun _ => hx0⟩
    rw [hcard]
    push_cast
    calc ∑ w ∈ PW, ((Z w).card : ℝ) < ∑ _w ∈ PW, ε / K * n :=
          Finset.sum_lt_sum_of_nonempty hPWne (fun w _ => hS w)
      _ = (A.card : ℝ) ^ (K - 1) * (ε / K * n) := by
        rw [Finset.sum_const, nsmul_eq_mul, hPW]
        push_cast
        ring
  have htot := Finset.card_le_card hsub
  have hU := Finset.card_biUnion_le (s := Finset.univ) (t := Bi)
  have hpow : (A.card : ℝ) ^ (K - 1) * n ≤ (n : ℝ) ^ K := by
    have h1 : (A.card : ℝ) ^ (K - 1) ≤ (n : ℝ) ^ (K - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hAn) _
    calc (A.card : ℝ) ^ (K - 1) * n ≤ (n : ℝ) ^ (K - 1) * n :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = (n : ℝ) ^ K := by rw [← pow_succ, Nat.sub_add_cancel hKpos]
  have hlt : (∑ i : Fin K, ((Bi i).card : ℝ)) < ∑ _i : Fin K, ε * (n : ℝ) ^ K / K := by
    haveI : NeZero K := ⟨hKpos.ne'⟩
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    calc ((Bi i).card : ℝ) < (A.card : ℝ) ^ (K - 1) * (ε / K * n) := hBi i
      _ = ε / K * ((A.card : ℝ) ^ (K - 1) * n) := by ring
      _ ≤ ε / K * (n : ℝ) ^ K := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ε * (n : ℝ) ^ K / K := by ring
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  rw [mul_div_cancel₀ _ hKr.ne'] at hlt
  have hcast : ((Finset.univ.biUnion Bi).card : ℝ) ≤ ∑ i : Fin K, ((Bi i).card : ℝ) := by
    exact_mod_cast hU
  have hcast2 := (Nat.cast_le (α := ℝ)).2 htot
  linarith
