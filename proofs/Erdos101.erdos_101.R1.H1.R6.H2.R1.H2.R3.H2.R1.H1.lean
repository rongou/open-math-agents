import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R3_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R6.H2.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R6.H2.R1.H2.R3.H2.R1
-- Credit: @MatEE404
-- H1 := if q|T|^k of the k-tuples of T (k = (e+1)(e+2)/2) lie on a common nonzero curve of degree
-- <= e, then one nonzero curve of degree <= e contains q/((e+1)(e+2)) |T| points of T.
-- Proof: a polynomial of degree <= e is a functional on the monomial rows (x^a y^b, a+b <= e), and
-- there are at most k such monomials. Suppose every nonzero curve contains fewer than b|T| points,
-- b = q/((e+1)(e+2)). A bad tuple has its rows in a proper subspace, so some row lies in the span of
-- the others, which is proper; a nonzero functional on it is a nonzero curve, so for fixed other
-- entries there are fewer than b|T| choices, and fewer than k |T|^(k-1) b|T| <= q|T|^k bad tuples
-- in all: contradiction.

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

open EuclideanGeometry

open MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R3_H2_R1.H1 := by
  classical
  intro e q hq T hT hbad
  by_contra H
  simp only [not_exists, not_and, not_le] at H
  set K := (e + 1) * (e + 2) / 2 with hK
  set n := T.card with hn
  set b : ℝ := q / ((e + 1) * (e + 2) : ℕ) with hbdef
  have hKpos : 0 < K := by
    rw [hK]
    apply Nat.div_pos _ (by norm_num)
    nlinarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hMpos : (0 : ℝ) < ((e + 1) * (e + 2) : ℕ) := by positivity
  have hb : 0 < b := by positivity
  have hKb : (K : ℝ) * b ≤ q := by
    have hKM : (K : ℝ) ≤ ((e + 1) * (e + 2) : ℕ) := by
      exact_mod_cast Nat.div_le_self _ _
    rw [hbdef, mul_div_assoc', div_le_iff₀ hMpos]
    nlinarith
  let rowT : T → (OMA.E101M.Ix e → ℝ) := fun x => OMA.E101M.row e (fun j => (x : ℝ²) j)
  have hsmall : ∀ ψ : (OMA.E101M.Ix e → ℝ) →ₗ[ℝ] ℝ, ψ ≠ 0 →
      ((Finset.univ.filter (fun x : T => ψ (rowT x) = 0)).card : ℝ) < b * n := by
    intro ψ hψ
    obtain ⟨F, hF0, hFd, hev⟩ := OMA.E101M.poly_of_fun e ψ hψ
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
  have hnpos : 0 < n := Finset.card_pos.2 hT
  obtain ⟨x0, hx0⟩ := hT
  let Bi : Fin K → Finset (Fin K → T) := fun i =>
    Finset.univ.filter (fun u => rowT (u i) ∈
      Submodule.span ℝ (Set.range (fun j : {j // j ≠ i} => rowT (u j))) ∧
      Submodule.span ℝ (Set.range (fun j : {j // j ≠ i} => rowT (u j))) ≠ ⊤)
  have hsub : ((Finset.univ : Finset (Fin K → T)).filter
      (fun x => ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ e ∧
        ∀ i, eval (fun j => (x i).val j) F = 0)) ⊆ Finset.univ.biUnion Bi := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨_, F, hF0, hFd, hFz⟩ := ht
    obtain ⟨φ, hφ0, hφ⟩ := OMA.E101M.fun_of_poly e F hFd
    have hφne := hφ0 hF0
    have hall : Submodule.span ℝ (Set.range (fun i => rowT (t i))) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro v ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← hφ]
      exact hFz i
    have hne : Submodule.span ℝ (Set.range (fun i => rowT (t i))) ≠ ⊤ := by
      intro htop
      rw [htop, top_le_iff, LinearMap.ker_eq_top] at hall
      exact hφne hall
    have hnli : ¬ LinearIndependent ℝ (fun i => rowT (t i)) := by
      intro hli
      have h1 := linearIndependent_iff_card_eq_finrank_span.1 hli
      have h2 := Submodule.finrank_lt hne
      rw [Module.finrank_fintype_fun_eq_card] at h2
      have h3 := OMA.E101M.card_Ix e
      rw [Fintype.card_fin] at h1
      change K = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i => rowT (t i)))) at h1
      omega
    rw [linearIndependent_iff_notMem_span] at hnli
    push_neg at hnli
    obtain ⟨i, hi⟩ := hnli
    have himg : (fun i => rowT (t i)) '' (Set.univ \ {i}) =
        Set.range (fun j : {j // j ≠ i} => rowT (t j)) := by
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
    simp only [Bi, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hi, ?_⟩
    intro htop
    apply hne
    rw [eq_top_iff, ← htop]
    apply Submodule.span_mono
    rintro v ⟨j, rfl⟩
    exact ⟨j, rfl⟩
  let W (i : Fin K) := {j // j ≠ i} → T
  have hBi : ∀ i, ((Bi i).card : ℝ) < Fintype.card (W i) * (b * n) := by
    intro i
    let Z : W i → Finset T := fun w => Finset.univ.filter (fun x : T =>
      rowT x ∈ Submodule.span ℝ (Set.range (fun j => rowT (w j))) ∧
      Submodule.span ℝ (Set.range (fun j => rowT (w j))) ≠ ⊤)
    have hS : ∀ w : W i, ((Z w).card : ℝ) < b * n := by
      intro w
      by_cases htop : Submodule.span ℝ (Set.range (fun j => rowT (w j))) = ⊤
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
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact LinearMap.mem_ker.1 (hker hx.1)
    have hcard : (Bi i).card = ∑ w : W i, (Z w).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun u _ => ⟨fun j => u j, u i⟩)
      · intro u hu
        simp only [Bi, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_sigma, Finset.mem_univ, Z, Finset.mem_filter, true_and]
        exact hu
      · intro u₁ _ u₂ _ h
        have h' := Sigma.mk.inj_iff.1 h
        funext j
        by_cases hj : j = i
        · subst hj
          exact eq_of_heq h'.2
        · exact congrFun h'.1 ⟨j, hj⟩
      · rintro ⟨w, x⟩ hwx
        simp only [Finset.mem_sigma, Finset.mem_univ, Z, Finset.mem_filter, true_and] at hwx
        have e1 : ((Equiv.piSplitAt i (fun _ => T)).symm (x, w)) i = x := by
          simp [Equiv.piSplitAt]
        have e3 : ∀ j : {j // j ≠ i}, ((Equiv.piSplitAt i (fun _ => T)).symm (x, w)) j = w j :=
          fun j => by simp [Equiv.piSplitAt, j.2]
        refine ⟨(Equiv.piSplitAt i (fun _ => T)).symm (x, w), ?_, ?_⟩
        · simp only [Bi, Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [e1, e3]
          exact hwx
        · simp only [e1, e3]
    rw [hcard]
    push_cast
    haveI : Nonempty (W i) := ⟨fun _ => ⟨x0, hx0⟩⟩
    calc ∑ w : W i, ((Z w).card : ℝ) < ∑ _w : W i, b * n :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun w _ => hS w)
      _ = Fintype.card (W i) * (b * n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hW : ∀ i, (Fintype.card (W i) : ℝ) * n = (n : ℝ) ^ K := by
    intro i
    have hc : Fintype.card (W i) = n ^ (K - 1) := by
      simp only [W, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_unique, Fintype.card_coe, hn]
    rw [hc]
    push_cast
    rw [← pow_succ, Nat.sub_add_cancel hKpos]
  have htot := Finset.card_le_card hsub
  have hU := Finset.card_biUnion_le (s := Finset.univ) (t := Bi)
  have hlt : (∑ i : Fin K, ((Bi i).card : ℝ)) < ∑ _i : Fin K, b * (n : ℝ) ^ K := by
    haveI : NeZero K := ⟨hKpos.ne'⟩
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    calc ((Bi i).card : ℝ) < Fintype.card (W i) * (b * n) := hBi i
      _ = b * (Fintype.card (W i) * n) := by ring
      _ = b * (n : ℝ) ^ K := by rw [hW i]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hfin : (K : ℝ) * (b * (n : ℝ) ^ K) ≤ q * (n : ℝ) ^ K := by
    have := mul_le_mul_of_nonneg_right hKb (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ K)
    linarith
  have hcast : ((Finset.univ.biUnion Bi).card : ℝ) ≤ ∑ i : Fin K, ((Bi i).card : ℝ) := by
    exact_mod_cast hU
  have hcast2 := (Nat.cast_le (α := ℝ)).2 htot
  linarith
