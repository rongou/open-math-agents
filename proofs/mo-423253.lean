import OMAStatements.S_mo_423253
import Mathlib.Data.Sym.Card

namespace OMA.Helper
open Polynomial OMA.S_mo_423253

lemma H_ss (m : ℕ) : hermitePoly (m+2) = X * hermitePoly (m+1) - C ((m+1:ℕ):ℝ) * hermitePoly m := by
  rw [hermitePoly]

lemma H_deriv : ∀ m, derivative (hermitePoly (m+1)) = C ((m+1:ℕ):ℝ) * hermitePoly m
  | 0 => by simp [hermitePoly]
  | 1 => by
    rw [H_ss]; simp only [map_natCast]; simp [hermitePoly]; ring
  | m+2 => by
    have e : hermitePoly (m+1+1) = X * hermitePoly (m+1) - C ((m+1:ℕ):ℝ) * hermitePoly m := H_ss m
    rw [H_ss (m+1), derivative_sub, derivative_mul, derivative_C_mul, H_deriv (m+1), H_deriv m,
      derivative_X]
    simp only [map_natCast] at e ⊢
    push_cast at e ⊢
    linear_combination (-(m:ℝ[X]) - 2) * e

lemma H_eig : ∀ m : ℕ, derivative (derivative (hermitePoly m)) - X * derivative (hermitePoly m)
    = -C (m:ℝ) * hermitePoly m
  | 0 => by simp [hermitePoly]
  | 1 => by simp [hermitePoly]
  | m+2 => by
    have e := H_ss m
    rw [H_deriv (m+1), derivative_C_mul, H_deriv m]
    simp only [map_natCast] at e ⊢
    push_cast at e ⊢
    linear_combination ((m:ℝ[X]) + 2) * e

lemma H_monic : ∀ m : ℕ, (hermitePoly m).Monic ∧ (hermitePoly m).natDegree = m
  | 0 => by simp [hermitePoly]
  | 1 => by simp [hermitePoly]
  | m+2 => by
    obtain ⟨h1, d1⟩ := H_monic (m+1)
    obtain ⟨h0, d0⟩ := H_monic m
    have hX : (X * hermitePoly (m+1)).Monic := monic_X.mul h1
    have hdX : (X * hermitePoly (m+1)).natDegree = m + 2 := by
      rw [Monic.natDegree_mul monic_X h1, d1, natDegree_X]; ring
    have hlt : (C ((m+1:ℕ):ℝ) * hermitePoly m).natDegree < (X * hermitePoly (m+1)).natDegree := by
      have := natDegree_C_mul_le ((m+1:ℕ):ℝ) (hermitePoly m)
      omega
    rw [H_ss]
    refine ⟨hX.sub_of_left (degree_lt_degree hlt), ?_⟩
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hdX]

lemma scaled_eig (α : ℝ) (hα : 0 < α) (m : ℕ) :
    wittenLaplacian1D α (scaledHermitePoly α m) = -C (α * (m : ℝ)) * scaledHermitePoly α m := by
  set s := Real.sqrt α
  have hs2 : C s * C s = C α := by rw [← C_mul, Real.mul_self_sqrt hα.le]
  have hid := congrArg (fun p => p.comp (C s * X)) (H_eig m)
  simp only [sub_comp, mul_comp, X_comp, neg_comp, C_comp] at hid
  unfold wittenLaplacian1D scaledHermitePoly
  simp only [derivative_comp, derivative_mul, derivative_C, derivative_X, zero_mul, mul_one,
    zero_add, C_mul]
  linear_combination C α * hid + ((derivative (derivative (hermitePoly m))).comp (C s * X)) * hs2

lemma scaled_deg (α : ℝ) (hα : 0 < α) (m : ℕ) :
    scaledHermitePoly α m ≠ 0 ∧ (scaledHermitePoly α m).natDegree = m := by
  have hs : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hq : (C (Real.sqrt α) * X).natDegree = 1 := natDegree_C_mul_X _ hs
  obtain ⟨hm, hd⟩ := H_monic m
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg leadingCoeff h
    rw [scaledHermitePoly, leadingCoeff_comp (by rw [hq]; norm_num), hm.leadingCoeff,
      leadingCoeff_C_mul_X] at this
    simp at this
    exact hs this.1
  · rw [scaledHermitePoly, natDegree_comp, hq, hd, mul_one]

lemma tensor (α : ℝ) (hα : 0 < α) (n : ℕ) (m : Fin n → ℕ) (x : Fin n → ℝ) :
    ∑ i : Fin n,
          Polynomial.eval (x i) (wittenLaplacian1D α (scaledHermitePoly α (m i))) *
            ∏ j ∈ Finset.univ.erase i, Polynomial.eval (x j) (scaledHermitePoly α (m j)) =
          -(α * ∑ i : Fin n, (m i : ℝ)) *
            ∏ i : Fin n, Polynomial.eval (x i) (scaledHermitePoly α (m i)) := by
  have key : ∀ i, Polynomial.eval (x i) (wittenLaplacian1D α (scaledHermitePoly α (m i))) *
      ∏ j ∈ Finset.univ.erase i, Polynomial.eval (x j) (scaledHermitePoly α (m j)) =
      -(α * (m i : ℝ)) * ∏ j, Polynomial.eval (x j) (scaledHermitePoly α (m j)) := by
    intro i
    rw [scaled_eig α hα, eval_mul, eval_neg, eval_C, mul_assoc,
      Finset.mul_prod_erase _ (fun j => Polynomial.eval (x j) (scaledHermitePoly α (m j)))
        (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl (fun i _ => key i), ← Finset.sum_mul, Finset.mul_sum,
    Finset.sum_neg_distrib]

lemma count_card (n M : ℕ) : Fintype.card { m : Fin n → Fin (M + 1) // ∑ i : Fin n, (m i : ℕ) ≤ M }
    = Nat.choose (M + n) n := by
  have hsum : ∀ s : Sym (Fin (n+1)) M, ∑ j : Fin (n+1), s.val.count j = M := by
    intro s
    rw [Multiset.sum_count_eq_card (by simp)]
    exact s.2
  let f : Sym (Fin (n+1)) M → { m : Fin n → Fin (M + 1) // ∑ i : Fin n, (m i : ℕ) ≤ M } := fun s =>
    ⟨fun i => ⟨s.val.count i.succ, by
      have h := hsum s
      rw [Fin.sum_univ_succ] at h
      have := Finset.single_le_sum (f := fun i : Fin n => s.val.count i.succ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega⟩, by
      have h := hsum s
      rw [Fin.sum_univ_succ] at h
      show ∑ i : Fin n, s.val.count i.succ ≤ M
      omega⟩
  have hf : Function.Bijective f := by
    constructor
    · intro s t hst
      have h1 : ∀ i : Fin n, s.val.count i.succ = t.val.count i.succ := fun i => by
        exact congrArg (fun z => (z.val i : ℕ)) hst
      have h0 : s.val.count 0 = t.val.count 0 := by
        have hs := hsum s
        have ht := hsum t
        rw [Fin.sum_univ_succ] at hs ht
        rw [Finset.sum_congr rfl (fun i _ => h1 i)] at hs
        omega
      apply Sym.ext
      rw [Multiset.ext]
      intro j
      exact Fin.cases h0 h1 j
    · intro m
      let c : Fin (n+1) → ℕ := Fin.cons (M - ∑ i, (m.val i : ℕ)) (fun i => (m.val i : ℕ))
      let s : Multiset (Fin (n+1)) := ∑ j, c j • {j}
      have hc : ∀ j, s.count j = c j := by
        intro j
        simp [s, Multiset.count_sum', Multiset.count_singleton]
      have hcard : Multiset.card s = M := by
        rw [← Multiset.sum_count_eq_card (s := Finset.univ) (by simp)]
        simp only [hc, c, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        have := m.2
        omega
      refine ⟨⟨s, hcard⟩, ?_⟩
      apply Subtype.ext
      funext i
      apply Fin.ext
      show s.count i.succ = _
      rw [hc]
      simp [c]
  rw [← Fintype.card_of_bijective hf, Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  have : n + 1 + M - 1 = M + n := by omega
  rw [this, Nat.choose_symm_add]

lemma ev_le {n : ℕ} (hn : 1 ≤ n) (k M : ℕ) :
    gaussianEigenvalue n k ≤ M ↔ k < Nat.choose (M + n) n := by
  have hne : k ∈ { m : ℕ | k < Nat.choose (m + n) n } := by
    show k < Nat.choose (k + n) n
    rw [← Nat.choose_symm_add]
    have h1 : Nat.choose (k+1) k ≤ Nat.choose (k + n) k := Nat.choose_le_choose k (by omega)
    rw [Nat.choose_succ_self_right] at h1
    omega
  constructor
  · intro h
    have hm : gaussianEigenvalue n k ∈ { m : ℕ | k < Nat.choose (m + n) n } := Nat.sInf_mem ⟨k, hne⟩
    exact lt_of_lt_of_le hm (Nat.choose_le_choose n (by omega))
  · intro h
    exact Nat.sInf_le h

lemma ev_nat {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (gaussianEigenvalue n k) ^ n ≤ Nat.factorial n * k ∧
        Nat.factorial n * k < (gaussianEigenvalue n k + n) ^ n := by
  set m := gaussianEigenvalue n k with hmdef
  have hk : k < Nat.choose (m + n) n := (ev_le hn k m).1 le_rfl
  constructor
  · rcases Nat.eq_zero_or_eq_succ_pred m with h | h
    · rw [h, zero_pow (by omega)]; exact Nat.zero_le _
    · have h2 : ¬ (gaussianEigenvalue n k ≤ m - 1) := by omega
      rw [ev_le hn] at h2
      have h3 := Nat.ascFactorial_eq_factorial_mul_choose (m-1) n
      have h4 := Nat.pow_succ_le_ascFactorial (m-1+1) n
      have h5 : Nat.factorial n * Nat.choose (m - 1 + n) n ≤ Nat.factorial n * k :=
        Nat.mul_le_mul_left _ (by omega)
      have h6 : m - 1 + 1 = m := by omega
      rw [h6] at h3 h4
      omega
  · have h3 := Nat.ascFactorial_eq_factorial_mul_choose m n
    have h4 := Nat.ascFactorial_le_pow_add m n
    have h5 : Nat.factorial n * k < Nat.factorial n * Nat.choose (m + n) n :=
      Nat.mul_lt_mul_of_pos_left hk (Nat.factorial_pos n)
    omega

lemma ev_real {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (gaussianEigenvalue n k : ℝ) ≤
          ((Nat.factorial n : ℝ) * (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) ∧
        ((Nat.factorial n : ℝ) * (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) <
          (gaussianEigenvalue n k : ℝ) + (n : ℝ) := by
  obtain ⟨h1, h2⟩ := ev_nat hn k
  have hn0 : n ≠ 0 := by omega
  have hpos : (0:ℝ) < 1 / (n:ℝ) := by positivity
  rw [one_div] at hpos ⊢
  constructor
  · have h1' : ((gaussianEigenvalue n k : ℝ)) ^ n ≤ (Nat.factorial n : ℝ) * (k : ℝ) := by
      exact_mod_cast h1
    calc (gaussianEigenvalue n k : ℝ) = (((gaussianEigenvalue n k : ℝ)) ^ n) ^ ((n:ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) hn0).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1' hpos.le
  · have h2' : (Nat.factorial n : ℝ) * (k : ℝ) < ((gaussianEigenvalue n k : ℝ) + n) ^ n := by
      exact_mod_cast h2
    calc ((Nat.factorial n : ℝ) * (k : ℝ)) ^ ((n:ℝ)⁻¹)
        < (((gaussianEigenvalue n k : ℝ) + n) ^ n) ^ ((n:ℝ)⁻¹) :=
          Real.rpow_lt_rpow (by positivity) h2' hpos
      _ = _ := Real.pow_rpow_inv_natCast (by positivity) hn0

lemma ev_one {n : ℕ} (hn : 1 ≤ n) : gaussianEigenvalue n 1 = 1 := by
  have a := (ev_le hn 1 1).2 (by
    rw [add_comm, Nat.choose_succ_self_right]; omega)
  have b : ¬ gaussianEigenvalue n 1 ≤ 0 := by rw [ev_le hn]; simp
  omega

lemma gap (α lam : ℝ) (p : Polynomial ℝ) (hα : 0 < α) (hd : 1 ≤ p.natDegree)
    (h : wittenLaplacian1D α p = -Polynomial.C lam * p) :
    lam = α * (p.natDegree : ℝ) ∧ α ≤ lam := by
  have hp0 : p ≠ 0 := by intro h0; simp [h0] at hd
  have hc := congrArg (fun q => coeff q (p.natDegree)) h
  have hlc : coeff p p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  obtain ⟨d', hd'⟩ : ∃ d', p.natDegree = d'+1 := ⟨p.natDegree - 1, by omega⟩
  rw [hd'] at hlc hc
  simp only [wittenLaplacian1D, coeff_sub, mul_assoc, coeff_C_mul, neg_mul, coeff_neg,
    coeff_X_mul, coeff_derivative] at hc
  have hz : coeff p (d'+1+1+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hz] at hc
  have h2 : (lam - α * ((d':ℝ)+1)) * coeff p (d'+1) = 0 := by linear_combination hc
  have h3 : lam = α * ((d':ℝ)+1) := by
    have := (mul_eq_zero.mp h2).resolve_right hlc
    linarith
  rw [hd']
  push_cast
  refine ⟨h3, ?_⟩
  have : (0:ℝ) ≤ d' := Nat.cast_nonneg d'
  nlinarith

end OMA.Helper

open Polynomial OMA.S_mo_423253 OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_423253.main := by
  refine ⟨fun α hα => ⟨fun m => ⟨(scaled_deg α hα m).1, (scaled_deg α hα m).2, scaled_eig α hα m⟩,
    tensor α hα⟩, fun n hn => ⟨count_card n, ?_, ev_one hn, ev_le hn,
    fun k => ⟨(ev_nat hn k).1, (ev_nat hn k).2, (ev_real hn k).1, (ev_real hn k).2⟩⟩,
    fun n hn => ⟨?_, ?_⟩, ?_, fun α lam p hα hd h => gap α lam p hα hd h⟩
  · exact Nat.le_zero.mp ((ev_le hn 0 0).2 (by simp))
  · intro c k B hc hk
    have h1 : ¬ gaussianEigenvalue n k ≤ 0 := by rw [ev_le hn]; simp; omega
    have h2 : (1:ℝ) ≤ gaussianEigenvalue n k := by exact_mod_cast (by omega : 1 ≤ gaussianEigenvalue n k)
    refine ⟨max c (B+1), le_max_left _ _, ?_⟩
    have h3 : B + 1 ≤ max c (B+1) := le_max_right _ _
    have h4 : c ≤ max c (B+1) := le_max_left _ _
    nlinarith
  · intro α k hα
    rw [ev_one hn, Nat.cast_one, mul_one]
    exact mul_le_mul_of_nonneg_left (ev_real hn k).1 hα.le
  · intro α p
    simp only [wittenLaplacian1D, derivative_sub, derivative_mul, derivative_C, derivative_X]
    ring
