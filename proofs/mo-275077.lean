import OMAStatements.S_mo_275077
import Mathlib

namespace OMA.P275077

open Polynomial

theorem fac (n : ℕ) (hn : 1 ≤ n) : ∀ q : ℂ[X], q.natDegree ≤ n →
    ∃ u : Fin n → ℂ[X], (∀ i, (u i).natDegree ≤ 1) ∧ (∏ i, u i = q) ∧
      (q.natDegree = n → ∀ i, (u i).natDegree = 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro q hq
    refine ⟨fun _ => q, fun _ => hq, by simp, fun h _ => h⟩
  | succ m hm ih =>
    intro q hq
    by_cases h0 : q.natDegree = 0
    · refine ⟨Fin.cons q (fun _ => 1), ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [h0]
        · simp
      · simp [Fin.prod_univ_succ]
      · intro h; omega
    · have hdeg : q.degree ≠ 0 := by
        rw [degree_eq_natDegree (by rintro rfl; simp at h0)]
        exact_mod_cast h0
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root q hdeg
      have hq' : (X - C a) * (q /ₘ (X - C a)) = q := (mul_divByMonic_eq_iff_isRoot).2 ha
      have hd : (q /ₘ (X - C a)).natDegree = q.natDegree - 1 := by
        rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]
      obtain ⟨u, hu1, hu2, hu3⟩ := ih (q /ₘ (X - C a)) (by omega)
      refine ⟨Fin.cons (X - C a) u, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa using hu1 j
      · rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hu2, hq']
      · intro h i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa using hu3 (by omega) j

noncomputable def diag : ℂ →+* ℂ × ℂ := RingHom.prod (RingHom.id ℂ) (RingHom.id ℂ)

noncomputable def pair (u v : ℂ[X]) : (ℂ × ℂ)[X] :=
  C ((1 : ℂ), (0 : ℂ)) * u.map diag + C ((0 : ℂ), (1 : ℂ)) * v.map diag

theorem coeff_pair (u v : ℂ[X]) (k : ℕ) : (pair u v).coeff k = (u.coeff k, v.coeff k) := by
  simp [pair, coeff_map, diag]

theorem pair_mul (u v u' v' : ℂ[X]) : pair u v * pair u' v' = pair (u * u') (v * v') := by
  have h11 : C ((1 : ℂ), (0 : ℂ)) * C ((1 : ℂ), (0 : ℂ)) = C ((1 : ℂ), (0 : ℂ)) := by
    rw [← C_mul]; simp
  have h22 : C ((0 : ℂ), (1 : ℂ)) * C ((0 : ℂ), (1 : ℂ)) = C ((0 : ℂ), (1 : ℂ)) := by
    rw [← C_mul]; simp
  have h12 : C ((1 : ℂ), (0 : ℂ)) * C ((0 : ℂ), (1 : ℂ)) = 0 := by
    rw [← C_mul]; simp
  simp only [pair, Polynomial.map_mul]
  linear_combination (u.map diag * u'.map diag) * h11 + (v.map diag * v'.map diag) * h22 +
    (u.map diag * v'.map diag + v.map diag * u'.map diag) * h12

theorem pair_one : pair 1 1 = 1 := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_pair, coeff_one, coeff_one]
  split_ifs <;> rfl

theorem prod_pair {ι : Type} (s : Finset ι) (u v : ι → ℂ[X]) :
    ∏ i ∈ s, pair (u i) (v i) = pair (∏ i ∈ s, u i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Finset.prod_insert ha, ih, pair_mul]

theorem natDegree_pair (u v : ℂ[X]) (hu : u.natDegree ≤ 1) (hv : v.natDegree ≤ 1)
    (h : u.natDegree = 1 ∨ v.natDegree = 1) : (pair u v).natDegree = 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_pair, coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl
  · rw [coeff_pair]
    intro h0
    rcases h with h | h
    · have hne : u ≠ 0 := by rintro rfl; simp at h
      have := leadingCoeff_ne_zero.2 hne
      rw [leadingCoeff, h] at this
      exact this (congrArg Prod.fst h0)
    · have hne : v ≠ 0 := by rintro rfl; simp at h
      have := leadingCoeff_ne_zero.2 hne
      rw [leadingCoeff, h] at this
      exact this (congrArg Prod.snd h0)

theorem algClosed_C : OMA.S_mo_275077.IsAlgClosedRing ℂ := by
  intro p hp
  obtain ⟨u, -, hu2, hu3⟩ := fac p.natDegree hp p le_rfl
  refine ⟨List.ofFn u, ?_, by rw [List.prod_ofFn, hu2]⟩
  intro q hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
  exact hu3 rfl i

theorem algClosed_CC : OMA.S_mo_275077.IsAlgClosedRing (ℂ × ℂ) := by
  intro p hp
  set n := p.natDegree
  have h1 : (p.map (RingHom.fst ℂ ℂ)).natDegree ≤ n := natDegree_map_le
  have h2 : (p.map (RingHom.snd ℂ ℂ)).natDegree ≤ n := natDegree_map_le
  obtain ⟨u, hu1, hu2, hu3⟩ := fac n hp _ h1
  obtain ⟨v, hv1, hv2, hv3⟩ := fac n hp _ h2
  have hlead : p.coeff n ≠ 0 := by
    have : p ≠ 0 := by rintro h; simp [n, h] at hp
    exact leadingCoeff_ne_zero.2 this
  have hor : (p.map (RingHom.fst ℂ ℂ)).natDegree = n ∨
      (p.map (RingHom.snd ℂ ℂ)).natDegree = n := by
    by_contra hc
    push Not at hc
    apply hlead
    refine Prod.ext ?_ ?_
    · have := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne h1 hc.1)
      simpa [coeff_map] using this
    · have := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne h2 hc.2)
      simpa [coeff_map] using this
  refine ⟨List.ofFn (fun i => pair (u i) (v i)), ?_, ?_⟩
  · intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    refine natDegree_pair _ _ (hu1 i) (hv1 i) ?_
    rcases hor with h | h
    · exact Or.inl (hu3 h i)
    · exact Or.inr (hv3 h i)
  · rw [List.prod_ofFn, prod_pair, hu2, hv2]
    refine Polynomial.ext fun k => ?_
    rw [coeff_pair]
    refine Prod.ext ?_ ?_ <;> simp [coeff_map]

theorem rightEval_id (p : ℂ[X]) (a : ℂ) :
    OMA.S_mo_275077.rightEval (RingHom.id ℂ) p a = p.eval a := by
  rw [OMA.S_mo_275077.rightEval, eval_eq_sum]
  rfl

theorem rightEval_diag (p : ℂ[X]) (a b : ℂ) :
    OMA.S_mo_275077.rightEval diag p (a, b) = (p.eval a, p.eval b) := by
  rw [OMA.S_mo_275077.rightEval, eval_eq_sum, eval_eq_sum, Polynomial.sum, Polynomial.sum,
    Polynomial.sum]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; rfl
  · rw [Prod.snd_sum]; rfl

theorem closure_id : OMA.S_mo_275077.IsRightAlgClosure (RingHom.id ℂ) := by
  refine ⟨inferInstance, algClosed_C, fun a => ⟨X - C a, X_sub_C_ne_zero a, ?_⟩⟩
  rw [rightEval_id]; simp

theorem closure_diag : OMA.S_mo_275077.IsRightAlgClosure diag := by
  refine ⟨inferInstance, algClosed_CC, fun ab => ⟨(X - C ab.1) * (X - C ab.2),
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), ?_⟩⟩
  obtain ⟨a, b⟩ := ab
  rw [rightEval_diag]
  simp

theorem no_iso (e : ℂ ≃+* ℂ × ℂ) : False := by
  have h : e.symm ((1 : ℂ), (0 : ℂ)) * e.symm ((0 : ℂ), (1 : ℂ)) = 0 := by
    rw [← map_mul]; simp
  rcases mul_eq_zero.1 h with h | h
  · have := congrArg e h; simp at this
  · have := congrArg e h; simp at this

end OMA.P275077

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275077.main) := by
  intro h
  obtain ⟨e, -⟩ := (@h ℂ _).2 ℂ (ℂ × ℂ) (RingHom.id ℂ) OMA.P275077.diag
    OMA.P275077.closure_id OMA.P275077.closure_diag
  exact OMA.P275077.no_iso e
