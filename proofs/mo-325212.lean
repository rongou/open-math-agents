import OMAStatements.S_mo_325212

open OMA.S_mo_325212
open MvPolynomial
open scoped BigOperators

namespace OMA.P_mo_325212

def shape (t : ℕ) : Nat.Partition (t + 3) where
  parts := {t + 2, 1}
  parts_pos := by simp
  parts_sum := by simp

lemma rows (t : ℕ) : (shape t).parts.sort (· ≥ ·) = [t+2, 1] := by
  change ((t+2) ::ₘ ({1} : Multiset ℕ)).sort (· ≥ ·) = _
  rw [Multiset.sort_cons]
  · simp
  · simp

noncomputable def idx (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i = 0 then a else b)

@[simp] lemma idx_zero (a b : ℕ) : idx a b 0 = a := by simp [idx]
@[simp] lemma idx_one (a b : ℕ) : idx a b 1 = b := by simp [idx]

lemma idx_le (a b c d : ℕ) : idx a b ≤ idx c d ↔ a ≤ c ∧ b ≤ d := by
  change (∀ i, idx a b i ≤ idx c d i) ↔ _
  rw [Fin.forall_fin_two]
  simp

lemma idx_sub (a b c d : ℕ) : idx a b - idx c d = idx (a-c) (b-d) := by
  ext i
  fin_cases i <;> simp

lemma coefficient (a b n : ℕ) :
    coeff (idx a b) ((X 0 + X 1 : MvPolynomial (Fin 2) ℂ)^n) =
      if a+b=n then (n.choose a : ℂ) else 0 := by
  rw [MvPolynomial.coeff_add_pow]
  simp [Finset.mem_antidiagonal]

lemma mon (a b : ℕ) :
    (X 0 : MvPolynomial (Fin 2) ℂ)^a * X 1^b = monomial (idx a b) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul]
  norm_num
  congr 1
  ext i
  fin_cases i <;> simp [Finsupp.single_apply]

lemma shifted (a b c d n : ℕ) :
    coeff (idx a b) (((X 0 + X 1 : MvPolynomial (Fin 2) ℂ)^n) * (X 0^c * X 1^d)) =
      if c ≤ a ∧ d ≤ b then
        if a-c+(b-d)=n then (n.choose (a-c) : ℂ) else 0
      else 0 := by
  rw [mon, coeff_mul_monomial']
  simp [idx_le, idx_sub, coefficient]

lemma char_form_aux {m : ℕ} (s : Nat.Partition m) (cyc : Multiset ℕ) (a b : ℕ)
    (hk : s.parts.card = 2) (ha : rowLength s 0 + 1 = a) (hb : rowLength s 1 = b) :
    character s cyc =
      coeff (idx a b)
        ((X 0 - X 1 : MvPolynomial (Fin 2) ℂ) *
          (cyc.map fun r => X 0^r + X 1^r).prod) := by
  classical
  let f : ℕ → ℂ := fun k =>
    coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin k => rowLength s i + (k-1-i.val)))
      ((∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), ((X i : MvPolynomial (Fin k) ℂ) - X j)) *
        (cyc.map fun r => ∑ i : Fin k, (X i : MvPolynomial (Fin k) ℂ)^r).prod)
  change f s.parts.card = _
  rw [hk]
  dsimp only [f]
  rw [Fin.prod_univ_two]
  have h0 : (Finset.univ.filter (fun j : Fin 2 => 0 < j)) = {1} := by decide
  have h1 : (Finset.univ.filter (fun j : Fin 2 => 1 < j)) = ∅ := by decide
  rw [h0,h1]
  simp only [Finset.prod_singleton, Finset.prod_empty, mul_one, Fin.sum_univ_two]
  congr 1
  ext i
  fin_cases i
  · change rowLength s 0 + 1 = a
    exact ha
  · change rowLength s 1 + 0 = b
    simpa using hb

lemma char_form (t : ℕ) (cyc : Multiset ℕ) :
    character (shape t) cyc =
      coeff (idx (t+3) 1)
        ((X 0 - X 1 : MvPolynomial (Fin 2) ℂ) *
          (cyc.map fun r => X 0^r + X 1^r).prod) := by
  apply char_form_aux
  · rfl
  · simp [rowLength, rows]
  · simp [rowLength, rows]

lemma char_id (t : ℕ) :
    character (shape t) (Multiset.replicate (t+3) 1) = (t : ℂ)+2 := by
  rw [char_form]
  simp only [Multiset.map_replicate, pow_one, Multiset.prod_replicate]
  have hh : (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) * (X 0 + X 1)^(t+3) =
    (X 0 + X 1)^(t+3)*(X 0^1*X 1^0) -
    (X 0 + X 1)^(t+3)*(X 0^0*X 1^1) := by ring
  rw [hh, coeff_sub, shifted, shifted]
  simp [Nat.choose_succ_self_right, Nat.choose_self]

lemma char_swap (t : ℕ) :
    character (shape t) ({2} + Multiset.replicate (t+1) 1) = (t : ℂ) := by
  rw [char_form]
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.prod_add, Multiset.prod_singleton,
    Multiset.map_replicate, pow_one, Multiset.prod_replicate]
  have hh : (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) * ((X 0^2+X 1^2)*(X 0+X 1)^(t+1)) =
    (X 0+X 1)^(t+1)*(X 0^3*X 1^0) -
    (X 0+X 1)^(t+1)*(X 0^2*X 1^1) +
    (X 0+X 1)^(t+1)*(X 0^1*X 1^2) -
    (X 0+X 1)^(t+1)*(X 0^0*X 1^3) := by ring
  rw [hh, coeff_sub, coeff_add, coeff_sub, shifted, shifted, shifted, shifted]
  simp [Nat.choose_succ_self_right, Nat.choose_self]

end OMA.P_mo_325212

open OMA.P_mo_325212

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325212.main) := by
  intro h
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hs : σ.cycleType = {2} := Equiv.Perm.isSwap_iff_cycleType.mp ⟨0, 1, by decide, rfl⟩
  have hc : σ.support.card = 2 := by
    rw [← σ.sum_cycleType, hs]
    rfl
  obtain ⟨d,p,hd,hsy,hr,he⟩ := h 2 σ
  let q : Polynomial ℂ := eval₂ Polynomial.C (fun i : Fin 2 =>
    if i = 0 then Polynomial.X else Polynomial.C (-1)) (p 2)
  have heval (t : ℕ) : q.eval (t+1 : ℂ) = (t : ℂ)/((t : ℂ)+2) := by
    have hh := he (t+3) (by omega) (shape t) 2 (by rfl)
    rw [char_id, extendedCycleType, hs, hc] at hh
    have ht : t+3-2=t+1 := by omega
    rw [ht, char_swap] at hh
    unfold q
    change Polynomial.evalRingHom (t+1 : ℂ) (eval₂ Polynomial.C _ _) = _
    rw [eval₂_comp_left]
    rw [show (Polynomial.evalRingHom (t+1 : ℂ)).comp Polynomial.C = RingHom.id ℂ by ext a; simp]
    rw [eval₂_id]
    have hfun : (Polynomial.evalRingHom (t+1 : ℂ) ∘ (fun i : Fin 2 =>
        if i = 0 then Polynomial.X else Polynomial.C (-1))) =
        (fun i : Fin 2 => (rowLength (shape t) i : ℂ) - ((i.val : ℂ)+1)) := by
      funext i
      fin_cases i <;> norm_num [Function.comp_def, Polynomial.coe_evalRingHom, rowLength, rows] <;> ring
    rw [hfun]
    exact hh
  let f : Polynomial ℂ := q * (Polynomial.X + 1) - (Polynomial.X - 1)
  have hzero (t : ℕ) : f.eval (t+1 : ℂ) = 0 := by
    simp [f, heval]
    have hn : (t : ℂ) + 2 ≠ 0 := by exact_mod_cast (show t+2 ≠ 0 by omega)
    field_simp
    ring
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero f
      (ι := Fin (f.natDegree+1)) (f := fun i => (i.val : ℂ)+1)
    · intro i j hij
      apply Fin.ext
      exact_mod_cast (add_right_cancel hij)
    · intro i
      exact hzero i.val
    · simp
  have hbad := congrArg (Polynomial.eval (-1 : ℂ)) hf
  norm_num [f] at hbad
