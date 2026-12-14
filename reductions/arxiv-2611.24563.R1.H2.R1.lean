import OMAReductions.R_arxiv_2611_24563_R1
import Mathlib

open scoped BigOperators
open Polynomial
open OMA.S_arxiv_2611_24563 (chernAtOne schurCoefficient)
open OMA.R_arxiv_2611_24563_R1 (schurCoefficient_zero schurCoefficient_zero_zero
  schurCoefficient_succ_zero_zero schurCoefficient_succ_zero_succ)

namespace OMA.R_arxiv_2611_24563_R1_H2_R1

/-- Real-rootedness of the binomial-factorial transform for `j = 1` and `k ≥ 6`. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    ∀ F : Polynomial ℚ,
      (∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient k 1 d : ℚ) =
        ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (k : ℚ))) →
      (∑ s ∈ Finset.range (k + 1),
        Polynomial.C (((k.choose s * s.factorial : ℕ) : ℝ) * (F.coeff s : ℝ)) *
          Polynomial.X ^ (k - s)).Splits

/-- Real-rootedness of the binomial-factorial transform for `2 ≤ j`, `2j ≤ k`, and `k ≥ 6`. -/
def H2 : Prop :=
  ∀ k j : ℕ, 6 ≤ k → 2 ≤ j → 2 * j ≤ k →
    ∀ F : Polynomial ℚ,
      (∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) =
        ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (k : ℚ))) →
      (∑ s ∈ Finset.range (k + 1),
        Polynomial.C (((k.choose s * s.factorial : ℕ) : ℝ) * (F.coeff s : ℝ)) *
          Polynomial.X ^ (k - s)).Splits

/-! ### Part 1: Newton's inequalities from real-rootedness via Rolle's theorem -/

lemma splits_derivative_real (p : Polynomial ℝ) (hp : p.Splits) :
    p.derivative.Splits := by
  by_cases hdeg : p.natDegree ≤ 1
  · exact Polynomial.Splits.of_natDegree_le_one (by rw [Polynomial.natDegree_derivative]; omega)
  · have hp_ne : p ≠ 0 := by
      intro h0
      simp [h0] at hdeg
    have hpd_ne : p.derivative ≠ 0 := by
      intro h0
      have hnd := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_derivative, Polynomial.natDegree_zero] at hnd
      omega
    have hcards : p.roots.card = p.natDegree := Polynomial.splits_iff_card_roots.mp hp
    set S : Finset ℝ := p.roots.toFinset
    set m : ℕ := S.card
    have hsum_mult : ∑ x ∈ S, p.rootMultiplicity x = p.natDegree := by
      rw [← hcards]
      have h1 : p.roots.card = ∑ x ∈ S, Multiset.count x p.roots := by
        simpa [S] using (Multiset.toFinset_sum_count_eq p.roots).symm
      rw [h1]
      refine Finset.sum_congr rfl fun x _ => (Polynomial.count_roots p).symm
    have hpos_mult : ∀ x ∈ S, 1 ≤ p.rootMultiplicity x := by
      intro x hx
      have hmem : x ∈ p.roots := Multiset.mem_toFinset.mp hx
      have hc : 0 < Multiset.count x p.roots := Multiset.count_pos.mpr hmem
      rw [Polynomial.count_roots] at hc
      omega
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hSempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hSempty, Finset.sum_empty] at hsum_mult
      omega
    have hsum_S : p.natDegree - m ≤ ∑ x ∈ S, p.derivative.rootMultiplicity x := by
      have hsub : ∑ x ∈ S, (p.rootMultiplicity x - 1) + m = p.natDegree := by
        have : ∑ x ∈ S, (p.rootMultiplicity x - 1 + 1) = p.natDegree := by
          rw [← hsum_mult]
          refine Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (hpos_mult x hx)
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at this
        exact this
      have hle : ∑ x ∈ S, (p.rootMultiplicity x - 1) ≤ ∑ x ∈ S, p.derivative.rootMultiplicity x :=
        Finset.sum_le_sum fun x _ =>
          Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity p x
      omega
    set e : Fin m ↪o ℝ := S.orderEmbOfFin rfl
    have he_mem : ∀ i : Fin m, e i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
    have he_root : ∀ i : Fin m, p.eval (e i) = 0 := fun i =>
      (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp (he_mem i))
    have hrolle : ∀ i : Fin (m - 1),
        ∃ c : ℝ, e ⟨i.val, by omega⟩ < c ∧ c < e ⟨i.val + 1, by omega⟩ ∧
          p.derivative.eval c = 0 := by
      intro i
      have hlt : e ⟨i.val, by omega⟩ < e ⟨i.val + 1, by omega⟩ :=
        e.strictMono (show (⟨i.val, by omega⟩ : Fin m) < ⟨i.val + 1, by omega⟩ by
          simp [Fin.lt_def])
      have hcont : ContinuousOn (fun x => p.eval x)
          (Set.Icc (e ⟨i.val, by omega⟩) (e ⟨i.val + 1, by omega⟩)) :=
        p.continuous.continuousOn
      have heq : p.eval (e ⟨i.val, by omega⟩) = p.eval (e ⟨i.val + 1, by omega⟩) := by
        rw [he_root, he_root]
      obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hlt hcont heq
      refine ⟨c, hc.1, hc.2, ?_⟩
      rw [← (p.hasDerivAt c).deriv]
      exact hderiv
    choose c hc_lo hc_hi hc_root using hrolle
    have hc_strictMono : StrictMono c := by
      intro i j hij
      have h1 : c i < e ⟨i.val + 1, by omega⟩ := hc_hi i
      have h2 : e ⟨i.val + 1, by omega⟩ ≤ e ⟨j.val, by omega⟩ :=
        e.monotone (show (⟨i.val + 1, by omega⟩ : Fin m) ≤ ⟨j.val, by omega⟩ by
          simp [Fin.le_def]; omega)
      have h3 : e ⟨j.val, by omega⟩ < c j := hc_lo j
      linarith
    set T : Finset ℝ := Finset.univ.image c
    have hT_card : T.card = m - 1 := by
      rw [Finset.card_image_of_injective _ hc_strictMono.injective, Finset.card_univ, Fintype.card_fin]
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      rw [Finset.mem_image] at hxT
      obtain ⟨i, _, rfl⟩ := hxT
      have hrange : c i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin S rfl]
        exact hxS
      obtain ⟨j, hj⟩ := hrange
      have hlo : (⟨i.val, by omega⟩ : Fin m) < j := by
        by_contra hnot
        have hle : j ≤ ⟨i.val, by omega⟩ := le_of_not_gt hnot
        have : e j ≤ e ⟨i.val, by omega⟩ := e.monotone hle
        linarith [hc_lo i]
      have hhi : j < (⟨i.val + 1, by omega⟩ : Fin m) := by
        by_contra hnot
        have hle : (⟨i.val + 1, by omega⟩ : Fin m) ≤ j := le_of_not_gt hnot
        have : e ⟨i.val + 1, by omega⟩ ≤ e j := e.monotone hle
        linarith [hc_hi i]
      simp only [Fin.lt_def] at hlo hhi
      omega
    have hsum_T : m - 1 ≤ ∑ y ∈ T, p.derivative.rootMultiplicity y := by
      calc m - 1 = ∑ _y ∈ T, (1 : ℕ) := by simp [hT_card]
        _ ≤ ∑ y ∈ T, p.derivative.rootMultiplicity y := by
          refine Finset.sum_le_sum fun y hy => ?_
          rw [Finset.mem_image] at hy
          obtain ⟨i, _, rfl⟩ := hy
          have hmem : c i ∈ p.derivative.roots :=
            (Polynomial.mem_roots hpd_ne).mpr (hc_root i)
          have hpos : 0 < Multiset.count (c i) p.derivative.roots :=
            Multiset.count_pos.mpr hmem
          rw [Polynomial.count_roots] at hpos
          omega
    have htot : p.derivative.natDegree ≤ p.derivative.roots.card := by
      have hsub_fin : S ∪ T ⊆ p.derivative.roots.toFinset ∪ (S ∪ T) := Finset.subset_union_right
      have hcard_eq : p.derivative.roots.card =
          ∑ x ∈ p.derivative.roots.toFinset, p.derivative.rootMultiplicity x := by
        have h1 : p.derivative.roots.card =
            ∑ x ∈ p.derivative.roots.toFinset, Multiset.count x p.derivative.roots :=
          (Multiset.toFinset_sum_count_eq p.derivative.roots).symm
        rw [h1]
        exact Finset.sum_congr rfl fun x _ => Polynomial.count_roots p.derivative
      have hle_sum : ∑ x ∈ S ∪ T, p.derivative.rootMultiplicity x ≤
          ∑ x ∈ p.derivative.roots.toFinset, p.derivative.rootMultiplicity x := by
        have heq1 : ∑ x ∈ p.derivative.roots.toFinset ∪ (S ∪ T), p.derivative.rootMultiplicity x =
            ∑ x ∈ p.derivative.roots.toFinset, p.derivative.rootMultiplicity x := by
          symm
          refine Finset.sum_subset Finset.subset_union_left fun x _ hnot => ?_
          rw [← Polynomial.count_roots]
          exact Multiset.count_eq_zero.mpr fun hmem => hnot (Multiset.mem_toFinset.mpr hmem)
        rw [← heq1]
        exact Finset.sum_le_sum_of_subset hsub_fin
      rw [hcard_eq, Polynomial.natDegree_derivative]
      have hunion := Finset.sum_union hdisj (f := fun x => p.derivative.rootMultiplicity x)
      omega
    exact Polynomial.splits_iff_card_roots.mpr (le_antisymm (Polynomial.card_roots' p.derivative) htot)

private lemma splits_iterate_derivative_real (n : ℕ) (p : Polynomial ℝ) (hp : p.Splits) :
    (Polynomial.derivative^[n] p).Splits := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (splits_derivative_real p hp)

private noncomputable def revN (n : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.C (p.coeff (n - i)) * Polynomial.X ^ i

private lemma revN_coeff (n : ℕ) (p : Polynomial ℝ) (i : ℕ) :
    (revN n p).coeff i = if i ≤ n then p.coeff (n - i) else 0 := by
  unfold revN
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [Ne.symm hbi]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    simp [show i ≠ b by omega]

private lemma revN_X_sub_C_mul (n : ℕ) (a : ℝ) (p : Polynomial ℝ) (hdeg : p.natDegree ≤ n) :
    revN (n + 1) ((Polynomial.X - Polynomial.C a) * p) =
      (1 - Polynomial.C a * Polynomial.X) * revN n p := by
  ext i
  rw [revN_coeff]
  have hrhs : ((1 - Polynomial.C a * Polynomial.X) * revN n p).coeff i =
      (revN n p).coeff i - a * (if i = 0 then 0 else (revN n p).coeff (i - 1)) := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
    congr 1
    rcases i with _ | i
    · simp
    · simp [Polynomial.coeff_X_mul]
  rw [hrhs, revN_coeff]
  have hmul : ∀ m : ℕ, ((Polynomial.X - Polynomial.C a) * p).coeff m =
      (if m = 0 then 0 else p.coeff (m - 1)) - a * p.coeff m := by
    intro m
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    congr 1
    rcases m with _ | m
    · simp
    · simp [Polynomial.coeff_X_mul]
  by_cases hi : i ≤ n + 1
  · simp only [hi, ↓reduceIte]
    rw [hmul]
    rcases i with _ | i
    · simp only [Nat.sub_zero, Nat.zero_le, ↓reduceIte, mul_zero, sub_zero]
      have hzero : p.coeff (n + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hzero]
    · have hsub1 : n + 1 - (i + 1) = n - i := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, revN_coeff]
      by_cases hin : i + 1 ≤ n
      · have hi_le : i ≤ n := by omega
        have hnz : n - i ≠ 0 := by omega
        have hsub2 : n - i - 1 = n - (i + 1) := by omega
        simp only [hin, hi_le, hsub1, hnz, hsub2, ↓reduceIte]
      · have hi_le : i ≤ n := by omega
        have hsub0 : n - i = 0 := by omega
        simp only [hin, hi_le, hsub1, hsub0, ↓reduceIte]
  · have hin : ¬ (i ≤ n) := by omega
    have hiz : i ≠ 0 := by omega
    have hi1 : ¬ (i - 1 ≤ n) := by omega
    simp only [hi, hin, hiz, revN_coeff, hi1, ↓reduceIte, mul_zero, sub_zero]

private lemma revN_C_mul (n : ℕ) (a : ℝ) (p : Polynomial ℝ) :
    revN n (Polynomial.C a * p) = Polynomial.C a * revN n p := by
  ext i
  rw [revN_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, revN_coeff]
  split_ifs <;> ring

private lemma revN_C (n : ℕ) (a : ℝ) :
    revN n (Polynomial.C a) = Polynomial.C a * Polynomial.X ^ n := by
  ext i
  rw [revN_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hi : i = n
  · subst hi; simp
  · by_cases hle : i ≤ n
    · have hnz : n - i ≠ 0 := by omega
      simp [hle, hi, Polynomial.coeff_C, hnz]
    · simp [hle, hi]

private lemma splits_revN (n : ℕ) (p : Polynomial ℝ) (hp : p.Splits) (hdeg : p.natDegree ≤ n) :
    (revN n p).Splits := by
  by_cases hp0 : p = 0
  · subst hp0
    have h0 : revN n 0 = 0 := by ext i; simp [revN_coeff]
    rw [h0]
    exact Polynomial.Splits.zero
  · have hprod := hp.eq_prod_roots
    have hcard : p.roots.card = p.natDegree := Polynomial.splits_iff_card_roots.mp hp
    have haux : ∀ (S : Multiset ℝ) (m : ℕ), S.card ≤ m →
        (revN m ((S.map fun a => Polynomial.X - Polynomial.C a).prod)).Splits := by
      intro S
      induction S using Multiset.induction_on with
      | empty =>
        intro m _
        have h1 : revN m (1 : Polynomial ℝ) = Polynomial.X ^ m := by
          simpa using revN_C m 1
        simp only [Multiset.map_zero, Multiset.prod_zero, h1]
        exact Polynomial.Splits.X.pow m
      | @cons a T ih =>
        intro m hm
        have hcardT : T.card ≤ m - 1 := by simp at hm; omega
        have hm1 : m = (m - 1) + 1 := by simp at hm; omega
        set q : Polynomial ℝ := (T.map fun b => Polynomial.X - Polynomial.C b).prod
        have hqdeg : q.natDegree ≤ m - 1 := by
          have hmon : q.Monic :=
            Polynomial.monic_multiset_prod_of_monic _ _ fun b _ => Polynomial.monic_X_sub_C b
          have hdeg_eq : q.natDegree = T.card := by
            simp [q, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
          omega
        rw [hm1, Multiset.map_cons, Multiset.prod_cons, revN_X_sub_C_mul (m - 1) a q hqdeg]
        refine Polynomial.Splits.mul ?_ (ih (m - 1) hcardT)
        exact Polynomial.Splits.of_natDegree_le_one (by
          calc (1 - Polynomial.C a * Polynomial.X).natDegree
              ≤ max (1 : Polynomial ℝ).natDegree (Polynomial.C a * Polynomial.X).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ ≤ 1 := by
                simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
                exact (Polynomial.natDegree_C_mul_le a Polynomial.X).trans (by simp))
    rw [hprod, revN_C_mul]
    exact (Polynomial.Splits.C _).mul (haux p.roots n (by omega))

private lemma splits_quad_disc (p : Polynomial ℝ) (hp : p.Splits) (hdeg : p.natDegree ≤ 2) :
    4 * p.coeff 0 * p.coeff 2 ≤ (p.coeff 1) ^ 2 := by
  by_cases hc2 : p.coeff 2 = 0
  · rw [hc2, mul_zero]; exact sq_nonneg _
  · have hdeg2 : p.natDegree = 2 := le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hc2)
    have hcard : p.roots.card = 2 := by rw [Polynomial.splits_iff_card_roots.mp hp, hdeg2]
    obtain ⟨r₁, hr₁⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < p.roots.card)
    set s := p.roots.erase r₁
    have hs : p.roots = r₁ ::ₘ s := (Multiset.cons_erase hr₁).symm
    have hcard_s : s.card = 1 := by rw [hs, Multiset.card_cons] at hcard; omega
    obtain ⟨r₂, hr₂⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s.card)
    set t := s.erase r₂
    have ht : s = r₂ ::ₘ t := (Multiset.cons_erase hr₂).symm
    have ht0 : t = 0 := Multiset.card_eq_zero.mp (by rw [ht, Multiset.card_cons] at hcard_s; omega)
    have hroots : p.roots = {r₁, r₂} := by
      rw [hs, ht, ht0]
      rfl
    have hprod : p = Polynomial.C p.leadingCoeff *
        ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) := by
      have h := hp.eq_prod_roots
      rw [hroots] at h
      simpa using h
    set a := p.leadingCoeff
    have h0 : p.coeff 0 = a * r₁ * r₂ := by
      conv_lhs => rw [hprod]
      simp [Polynomial.coeff_mul]
      ring
    have h1 : p.coeff 1 = -a * (r₁ + r₂) := by
      conv_lhs => rw [hprod]
      simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      ring
    have h2 : p.coeff 2 = a := by
      conv_lhs => rw [hprod]
      simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Polynomial.coeff_X]
    rw [h0, h1, h2]
    nlinarith [sq_nonneg (a * (r₁ - r₂))]

private lemma coeff_iterate_derivative_real (d m : ℕ) (p : Polynomial ℝ) :
    (Polynomial.derivative^[d] p).coeff m =
      (((m + d).factorial / m.factorial : ℕ) : ℝ) * p.coeff (m + d) := by
  induction d generalizing m with
  | zero => simp [Nat.div_self (Nat.factorial_pos m)]
  | succ d ih =>
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (m + 1)]
    have h1 : (m + 1 + d).factorial / (m + 1).factorial * (m + 1) =
        (m + (d + 1)).factorial / m.factorial := by
      have hdiv1 : (m + 1).factorial ∣ (m + 1 + d).factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have hdiv2 : m.factorial ∣ (m + (d + 1)).factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have hpos : 0 < m.factorial * (m + 1) := by positivity
      have hmul : (m + 1 + d).factorial / (m + 1).factorial * (m + 1) * m.factorial =
          (m + (d + 1)).factorial / m.factorial * m.factorial := by
        rw [Nat.div_mul_cancel hdiv2]
        have hfac : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
        calc (m + 1 + d).factorial / (m + 1).factorial * (m + 1) * m.factorial
            = (m + 1 + d).factorial / (m + 1).factorial * (m + 1).factorial := by
                rw [hfac, mul_assoc]
          _ = (m + 1 + d).factorial := Nat.div_mul_cancel hdiv1
          _ = (m + (d + 1)).factorial := by congr 1; omega
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) hmul
    have hidx : m + 1 + d = m + (d + 1) := by omega
    rw [hidx]
    calc (((m + (d + 1)).factorial / (m + 1).factorial : ℕ) : ℝ) * p.coeff (m + (d + 1)) *
          ((m : ℝ) + 1)
        = ((((m + (d + 1)).factorial / (m + 1).factorial * (m + 1) : ℕ) : ℝ)) *
            p.coeff (m + (d + 1)) := by push_cast; ring
      _ = (((m + (d + 1)).factorial / m.factorial : ℕ) : ℝ) * p.coeff (m + (d + 1)) := by
          rw [show m + (d + 1) = m + 1 + d by omega, h1, show m + (d + 1) = m + 1 + d by omega]

private lemma choose_mul_fact_eq_div (k s : ℕ) (hs : s ≤ k) :
    k.choose s * s.factorial = k.factorial / (k - s).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial hs
  have hpos : 0 < (k - s).factorial := Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_right hpos (by
    rw [Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))]
    linarith)

private lemma newton_ineq_of_splits (k : ℕ) (F : Polynomial ℚ)
    (hsplit : (∑ s ∈ Finset.range (k + 1),
      Polynomial.C (((k.choose s * s.factorial : ℕ) : ℝ) * (F.coeff s : ℝ)) *
        Polynomial.X ^ (k - s)).Splits)
    (r : ℕ) (hr : r + 2 ≤ k) :
    ((r + 2 : ℕ) : ℚ) * F.coeff r * F.coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * (F.coeff (r + 1)) ^ 2 := by
  set Q : Polynomial ℝ := ∑ s ∈ Finset.range (k + 1),
    Polynomial.C (((k.choose s * s.factorial : ℕ) : ℝ) * (F.coeff s : ℝ)) *
      Polynomial.X ^ (k - s)
  have hQ_coeff : ∀ m : ℕ, Q.coeff m =
      if m ≤ k then (((k.factorial / m.factorial : ℕ) : ℝ) * (F.coeff (k - m) : ℝ)) else 0 := by
    intro m
    dsimp [Q]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    split_ifs with hm
    · rw [Finset.sum_eq_single (k - m)]
      · have hsub : k - (k - m) = m := by omega
        rw [hsub, if_pos rfl, choose_mul_fact_eq_div k (k - m) (by omega), hsub]
      · intro s hs hne
        rw [Finset.mem_range] at hs
        have : m ≠ k - s := by omega
        simp [this]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finset.mem_range] at hs
      have : m ≠ k - s := by omega
      simp [this]
  set d₁ : ℕ := k - (r + 2)
  set P₁ : Polynomial ℝ := Polynomial.derivative^[d₁] Q
  have hP₁_splits : P₁.Splits := splits_iterate_derivative_real d₁ Q hsplit
  have hP₁_coeff : ∀ m : ℕ, P₁.coeff m =
      if m ≤ r + 2 then
        (((k.factorial / m.factorial : ℕ) : ℝ) * (F.coeff (r + 2 - m) : ℝ))
      else 0 := by
    intro m
    dsimp [P₁]
    rw [coeff_iterate_derivative_real d₁ m Q, hQ_coeff (m + d₁)]
    by_cases hm : m ≤ r + 2
    · have hmd : m + d₁ ≤ k := by omega
      have hsub : k - (m + d₁) = r + 2 - m := by omega
      simp only [hm, hmd, hsub, ↓reduceIte]
      have hfac : (m + d₁).factorial / m.factorial * (k.factorial / (m + d₁).factorial) =
          k.factorial / m.factorial := by
        have h1 : m.factorial ∣ (m + d₁).factorial := Nat.factorial_dvd_factorial (by omega)
        have h2 : (m + d₁).factorial ∣ k.factorial := Nat.factorial_dvd_factorial (by omega)
        have h3 : m.factorial ∣ k.factorial := Nat.factorial_dvd_factorial (by omega)
        apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m)
        apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m + d₁))
        calc (m + d₁).factorial / m.factorial * (k.factorial / (m + d₁).factorial) *
              m.factorial * (m + d₁).factorial
            = ((m + d₁).factorial / m.factorial * m.factorial) *
              (k.factorial / (m + d₁).factorial * (m + d₁).factorial) := by ring
          _ = (m + d₁).factorial * k.factorial := by
              rw [Nat.div_mul_cancel h1, Nat.div_mul_cancel h2]
          _ = (k.factorial / m.factorial * m.factorial) * (m + d₁).factorial := by
              rw [Nat.div_mul_cancel h3]; ring
      rw [← mul_assoc]
      congr 1
      exact_mod_cast hfac
    · have hmd : ¬ (m + d₁ ≤ k) := by omega
      simp [hm, hmd]
  have hP₁_deg : P₁.natDegree ≤ r + 2 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      rw [hP₁_coeff m]; simp [show ¬ (m ≤ r + 2) by omega]
  set P₂ : Polynomial ℝ := revN (r + 2) P₁
  have hP₂_splits : P₂.Splits := splits_revN (r + 2) P₁ hP₁_splits hP₁_deg
  have hP₂_coeff : ∀ s : ℕ, P₂.coeff s =
      if s ≤ r + 2 then
        (((k.factorial / (r + 2 - s).factorial : ℕ) : ℝ) * (F.coeff s : ℝ))
      else 0 := by
    intro s
    dsimp [P₂]
    rw [revN_coeff (r + 2) P₁ s]
    by_cases hs : s ≤ r + 2
    · simp only [hs, ↓reduceIte]
      rw [hP₁_coeff (r + 2 - s)]
      have hsub1 : r + 2 - s ≤ r + 2 := by omega
      have hsub2 : r + 2 - (r + 2 - s) = s := by omega
      simp [hsub1, hsub2]
    · simp [hs]
  set P₃ : Polynomial ℝ := Polynomial.derivative^[r] P₂
  have hP₃_splits : P₃.Splits := splits_iterate_derivative_real r P₂ hP₂_splits
  have hP₃_deg : P₃.natDegree ≤ 2 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      dsimp [P₃]
      rw [coeff_iterate_derivative_real r m P₂, hP₂_coeff (m + r)]
      simp [show ¬ (m + r ≤ r + 2) by omega]
  have hdisc := splits_quad_disc P₃ hP₃_splits hP₃_deg
  have hc0 : P₃.coeff 0 = ((r.factorial : ℝ) * ((k.factorial / 2 : ℕ) : ℝ)) * (F.coeff r : ℝ) := by
    dsimp [P₃]
    rw [coeff_iterate_derivative_real r 0 P₂, hP₂_coeff (0 + r)]
    simp only [zero_add, show r ≤ r + 2 by omega, ↓reduceIte, Nat.factorial_zero, Nat.div_one,
      show r + 2 - r = 2 by omega, Nat.factorial_two]
    ring
  have hc1 : P₃.coeff 1 = (((r + 1).factorial : ℝ) * (k.factorial : ℝ)) * (F.coeff (r + 1) : ℝ) := by
    dsimp [P₃]
    rw [coeff_iterate_derivative_real r 1 P₂, hP₂_coeff (1 + r)]
    simp only [show 1 + r = r + 1 by omega, show r + 1 ≤ r + 2 by omega, ↓reduceIte,
      Nat.factorial_one, Nat.div_one, show r + 2 - (r + 1) = 1 by omega]
    ring
  have hc2 : P₃.coeff 2 =
      ((((r + 2).factorial / 2 : ℕ) : ℝ) * (k.factorial : ℝ)) * (F.coeff (r + 2) : ℝ) := by
    dsimp [P₃]
    rw [coeff_iterate_derivative_real r 2 P₂, hP₂_coeff (2 + r)]
    simp only [show 2 + r = r + 2 by omega, le_refl, ↓reduceIte, Nat.sub_self,
      Nat.factorial_zero, Nat.div_one, Nat.factorial_two]
    ring
  have hdiv2_k : 2 * (k.factorial / 2) = k.factorial := by
    have h2 : 2 ∣ k.factorial := by
      simpa [Nat.factorial_two] using Nat.factorial_dvd_factorial (show 2 ≤ k by omega)
    exact Nat.mul_div_cancel' h2
  have hdiv2_r : 2 * ((r + 2).factorial / 2) = (r + 2).factorial := by
    have h2 : 2 ∣ (r + 2).factorial := by
      simpa [Nat.factorial_two] using Nat.factorial_dvd_factorial (show 2 ≤ r + 2 by omega)
    exact Nat.mul_div_cancel' h2
  have hdiv2_kR : (2 : ℝ) * ((k.factorial / 2 : ℕ) : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast hdiv2_k
  have hdiv2_rR : (2 : ℝ) * (((r + 2).factorial / 2 : ℕ) : ℝ) = ((r + 2).factorial : ℝ) := by
    exact_mod_cast hdiv2_r
  have hscale_pos : (0 : ℝ) < ((k.factorial : ℝ) ^ 2 * (r.factorial : ℝ) * ((r + 1).factorial : ℝ)) := by
    positivity
  have hineqR : ((r + 2 : ℕ) : ℝ) * (F.coeff r : ℝ) * (F.coeff (r + 2) : ℝ) ≤
      ((r + 1 : ℕ) : ℝ) * ((F.coeff (r + 1) : ℝ)) ^ 2 := by
    rw [hc0, hc1, hc2] at hdisc
    have hfac1 : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ r
    have hfac2 : ((r + 2).factorial : ℝ) = ((r + 2 : ℕ) : ℝ) * ((r + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (r + 1)
    have hlhs : 4 * (((r.factorial : ℝ) * ((k.factorial / 2 : ℕ) : ℝ)) * (F.coeff r : ℝ)) *
        (((((r + 2).factorial / 2 : ℕ) : ℝ) * (k.factorial : ℝ)) * (F.coeff (r + 2) : ℝ)) =
        ((k.factorial : ℝ) ^ 2 * (r.factorial : ℝ) * ((r + 1).factorial : ℝ)) *
          (((r + 2 : ℕ) : ℝ) * (F.coeff r : ℝ) * (F.coeff (r + 2) : ℝ)) := by
      calc 4 * (((r.factorial : ℝ) * ((k.factorial / 2 : ℕ) : ℝ)) * (F.coeff r : ℝ)) *
            (((((r + 2).factorial / 2 : ℕ) : ℝ) * (k.factorial : ℝ)) * (F.coeff (r + 2) : ℝ))
          = (2 * ((k.factorial / 2 : ℕ) : ℝ)) * (2 * (((r + 2).factorial / 2 : ℕ) : ℝ)) *
              (r.factorial : ℝ) * (k.factorial : ℝ) * (F.coeff r : ℝ) * (F.coeff (r + 2) : ℝ) := by
              ring
        _ = (k.factorial : ℝ) * ((r + 2).factorial : ℝ) *
              (r.factorial : ℝ) * (k.factorial : ℝ) * (F.coeff r : ℝ) * (F.coeff (r + 2) : ℝ) := by
              rw [hdiv2_kR, hdiv2_rR]
        _ = ((k.factorial : ℝ) ^ 2 * (r.factorial : ℝ) * ((r + 1).factorial : ℝ)) *
              (((r + 2 : ℕ) : ℝ) * (F.coeff r : ℝ) * (F.coeff (r + 2) : ℝ)) := by
              rw [hfac2]; ring
    have hrhs : ((((r + 1).factorial : ℝ) * (k.factorial : ℝ)) * (F.coeff (r + 1) : ℝ)) ^ 2 =
        ((k.factorial : ℝ) ^ 2 * (r.factorial : ℝ) * ((r + 1).factorial : ℝ)) *
          (((r + 1 : ℕ) : ℝ) * ((F.coeff (r + 1) : ℝ)) ^ 2) := by
      rw [sq, mul_mul_mul_comm, hfac1]
      ring
    rw [hlhs, hrhs] at hdisc
    exact le_of_mul_le_mul_left hdisc hscale_pos
  exact_mod_cast hineqR

/-! ### Part 2: General Stirling-binomial expansion of `chernAtOne` and `schurCoefficient` -/

private lemma card_superset_powersetCard {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (S : Finset α) (hSk : S.card ≤ k) :
    ((Finset.univ : Finset α).powersetCard k |>.filter (fun I => S ⊆ I)).card =
      (Fintype.card α - S.card).choose (k - S.card) := by
  have hbij : ((Finset.univ : Finset α).powersetCard k |>.filter (fun I => S ⊆ I)).card =
      ((Finset.univ \ S).powersetCard (k - S.card)).card := by
    symm
    refine Finset.card_bij (fun T _ => S ∪ T) ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro x hxS hxT
        have := hT.1 hxT
        simp [hxS] at this
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hT.2]
      omega
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_powersetCard] at hT₁ hT₂
      have hd1 : Disjoint S T₁ := Finset.disjoint_left.mpr fun x hxS hx => by
        have := hT₁.1 hx; simp [hxS] at this
      have hd2 : Disjoint S T₂ := Finset.disjoint_left.mpr fun x hxS hx => by
        have := hT₂.1 hx; simp [hxS] at this
      have h1 : (S ∪ T₁) \ S = T₁ := Finset.union_sdiff_cancel_left hd1
      have h2 : (S ∪ T₂) \ S = T₂ := Finset.union_sdiff_cancel_left hd2
      rw [← h1, ← h2, heq]
    · intro I hI
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
      refine ⟨I \ S, ?_, Finset.union_sdiff_of_subset hI.2⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨Finset.mem_univ _, hx.2⟩
      · rw [Finset.card_sdiff_of_subset hI.2, hI.1.2]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ]

private lemma chernAtOne_eq_stirling_sum (k d : ℕ) :
    chernAtOne k d =
      ∑ m ∈ Finset.range (k + 1),
        Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
          schurCoefficient m 0 d) *
          Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m := by
  classical
  unfold chernAtOne
  have hterm : ∀ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
      (∏ i ∈ I, (Polynomial.C (i.val : ℤ) + Polynomial.C ((d - i.val : ℕ) : ℤ) * Polynomial.X)) =
        ∑ m ∈ Finset.range (k + 1),
          ∑ S ∈ I.powersetCard m,
            Polynomial.C ((d : ℤ) ^ (k - m) * ∏ i ∈ S, (i.val : ℤ)) *
              Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m := by
    intro I hI
    rw [Finset.mem_powersetCard] at hI
    have hrewrite :
        (∏ i ∈ I, (Polynomial.C (i.val : ℤ) + Polynomial.C ((d - i.val : ℕ) : ℤ) * Polynomial.X)) =
        ∏ i ∈ I, (Polynomial.C (i.val : ℤ) * (1 - Polynomial.X) + Polynomial.C (d : ℤ) * Polynomial.X) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hle : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
      have hsub : ((d - i.val : ℕ) : ℤ) = (d : ℤ) - (i.val : ℤ) := Int.ofNat_sub hle
      rw [hsub, map_sub]
      ring
    rw [hrewrite, Finset.prod_add]
    have hpow : I.powerset = (Finset.range (k + 1)).biUnion (fun m => I.powersetCard m) := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · intro hSI
        exact ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_card hSI).trans_eq hI.2), hSI, rfl⟩
      · rintro ⟨_, _, hSI, _⟩; exact hSI
    have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) (fun m => I.powersetCard m) := by
      intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    rw [hpow, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_powersetCard] at hS
    have hcard_sdiff : (I \ S).card = k - m := by
      rw [Finset.card_sdiff_of_subset hS.1, hI.2, hS.2]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.prod_const, hS.2, hcard_sdiff, ← map_prod, ← map_pow, map_mul]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hswap :
      (∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
        ∑ S ∈ I.powersetCard m,
          Polynomial.C ((d : ℤ) ^ (k - m) * ∏ i ∈ S, (i.val : ℤ)) *
            Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m) =
      ∑ S ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard m,
        ∑ _I ∈ ((Finset.univ : Finset (Fin (d + 1))).powersetCard k).filter (fun I => S ⊆ I),
          Polynomial.C ((d : ℤ) ^ (k - m) * ∏ i ∈ S, (i.val : ℤ)) *
            Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m := by
    have h1 : ∀ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
        (∑ S ∈ I.powersetCard m,
          Polynomial.C ((d : ℤ) ^ (k - m) * ∏ i ∈ S, (i.val : ℤ)) *
            Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m) =
        ∑ S ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard m,
          if S ⊆ I then
            Polynomial.C ((d : ℤ) ^ (k - m) * ∏ i ∈ S, (i.val : ℤ)) *
              Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m
          else 0 := by
      intro I _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext S
      simp [Finset.mem_powersetCard, Finset.mem_filter, and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_filter]
  rw [hswap]
  have hcount : ∀ S ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard m,
      (∑ _I ∈ ((Finset.univ : Finset (Fin (d + 1))).powersetCard k).filter (fun I => S ⊆ I),
        Polynomial.C ((d : ℤ) ^ (k - m) * ∏ i ∈ S, (i.val : ℤ)) *
          Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m) =
      Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m)) *
        Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m *
          Polynomial.C (∏ i ∈ S, (i.val : ℤ)) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.sum_const, card_superset_powersetCard k S (by omega), hS.2, Fintype.card_fin,
      nsmul_eq_mul]
    have hC : (((d + 1 - m).choose (k - m) : ℕ) : Polynomial ℤ) =
        Polynomial.C (((d + 1 - m).choose (k - m) : ℤ)) := by
      simp
    rw [hC, map_mul, map_mul]
    ring
  rw [Finset.sum_congr rfl hcount, ← Finset.mul_sum, ← map_sum, ← schurCoefficient_zero m d]
  simp only [map_mul]
  ring

private lemma coeff_one_sub_X_pow_zero (n : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Polynomial.mul_coeff_zero, ih]
    simp

private lemma coeff_one_sub_X_pow_one (n : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff 1 = -(n : ℤ) := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      coeff_one_sub_X_pow_zero, ih]
    push_cast
    ring

private lemma coeff_one_sub_X_pow_two (n : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff 2 = (n.choose 2 : ℤ) := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      coeff_one_sub_X_pow_one, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    ring

private lemma schurCoefficient_eq_coeff_one_sub_X (k j d : ℕ) (hj : 1 ≤ j) :
    schurCoefficient k j d = ((1 - Polynomial.X) * chernAtOne k d).coeff j := by
  unfold schurCoefficient
  have hj0 : j ≠ 0 := by omega
  simp only [hj0, ↓reduceIte, sub_mul, one_mul, Polynomial.coeff_sub]
  congr 1
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  simp [Polynomial.coeff_X_mul]

private lemma schurCoefficient_zero_eq_zero_of_lt (m d : ℕ) (h : d + 1 < m) :
    schurCoefficient m 0 d = 0 := by
  rw [schurCoefficient_zero]
  have hemp : ((Finset.univ : Finset (Fin (d + 1))).powersetCard m) = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simp [h]
  simp [hemp]

private lemma schurCoefficient_one_formula (k d : ℕ) (hk : 1 ≤ k) :
    (schurCoefficient k 1 d : ℚ) =
      ((d : ℚ) + 2 - (k : ℚ)) * (d : ℚ) * (schurCoefficient (k - 1) 0 d : ℚ) -
        ((k : ℚ) + 1) * (schurCoefficient k 0 d : ℚ) := by
  have hint : schurCoefficient k 1 d =
      ((d + 2 - k : ℕ) : ℤ) * (d : ℤ) * schurCoefficient (k - 1) 0 d -
        ((k + 1 : ℕ) : ℤ) * schurCoefficient k 0 d := by
    rw [schurCoefficient_eq_coeff_one_sub_X k 1 d (le_refl 1), chernAtOne_eq_stirling_sum,
      Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hsplit : ∀ m ∈ Finset.range (k + 1),
        ((1 - Polynomial.X) *
          (Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
            schurCoefficient m 0 d) * Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m)).coeff 1 =
        if m = k - 1 then
          ((d + 2 - k : ℕ) : ℤ) * (d : ℤ) * schurCoefficient (k - 1) 0 d
        else if m = k then
          -((k + 1 : ℕ) : ℤ) * schurCoefficient k 0 d
        else 0 := by
      intro m hm
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hrearr :
          (1 - Polynomial.X) *
            (Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
              schurCoefficient m 0 d) * Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m) =
          Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
            schurCoefficient m 0 d) * (Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ (m + 1)) := by
        rw [pow_succ]; ring
      rw [hrearr, Polynomial.coeff_C_mul]
      by_cases hm1 : m = k - 1
      · subst hm1
        have hksub : k - (k - 1) = 1 := by omega
        have hdsub : d + 1 - (k - 1) = d + 2 - k := by omega
        have hkm : k - 1 + 1 = k := by omega
        simp only [↓reduceIte, hksub, hdsub, hkm, pow_one, Nat.choose_one_right,
          Polynomial.coeff_X_mul, coeff_one_sub_X_pow_zero, mul_one]
      · by_cases hmk' : m = k
        · subst hmk'
          simp only [hm1, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, Nat.choose_zero_right,
            Nat.cast_one, coeff_one_sub_X_pow_one]
          ring
        · have hge2 : 2 ≤ k - m := by omega
          simp only [hm1, hmk', ↓reduceIte]
          rw [Polynomial.coeff_X_pow_mul']
          simp [show ¬ (k - m ≤ 1) by omega]
    rw [Finset.sum_congr rfl hsplit]
    have hsum : (∑ m ∈ Finset.range (k + 1),
        if m = k - 1 then
          ((d + 2 - k : ℕ) : ℤ) * (d : ℤ) * schurCoefficient (k - 1) 0 d
        else if m = k then
          -((k + 1 : ℕ) : ℤ) * schurCoefficient k 0 d
        else 0) =
        ((d + 2 - k : ℕ) : ℤ) * (d : ℤ) * schurCoefficient (k - 1) 0 d +
          (-((k + 1 : ℕ) : ℤ) * schurCoefficient k 0 d) := by
      rw [Finset.sum_range_succ, Finset.sum_eq_single (k - 1)]
      · simp [show k ≠ k - 1 by omega]
      · intro b hb hne
        rw [Finset.mem_range] at hb
        simp [hne, show b ≠ k by omega]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    rw [hsum]; ring
  have hq : (schurCoefficient k 1 d : ℚ) =
      (((d + 2 - k : ℕ) : ℚ) * (d : ℚ) * (schurCoefficient (k - 1) 0 d : ℚ) -
        ((k + 1 : ℕ) : ℚ) * (schurCoefficient k 0 d : ℚ)) := by
    exact_mod_cast hint
  rw [hq]
  by_cases hdk : k ≤ d + 2
  · have hcast : ((d + 2 - k : ℕ) : ℚ) = (d : ℚ) + 2 - (k : ℚ) := by
      have : ((d + 2 - k : ℕ) : ℚ) + (k : ℚ) = (d : ℚ) + 2 := by
        exact_mod_cast Nat.sub_add_cancel hdk
      linarith
    rw [hcast]; push_cast; ring
  · have hzero : schurCoefficient (k - 1) 0 d = 0 :=
      schurCoefficient_zero_eq_zero_of_lt (k - 1) d (by omega)
    rw [hzero]; push_cast; ring

private lemma schurCoefficient_two_formula (k d : ℕ) (hk : 2 ≤ k) :
    (schurCoefficient k 2 d : ℚ) =
      ((d : ℚ) + 3 - (k : ℚ)) * ((d : ℚ) + 2 - (k : ℚ)) / 2 * (d : ℚ) ^ 2 *
        (schurCoefficient (k - 2) 0 d : ℚ) -
      (k : ℚ) * ((d : ℚ) + 2 - (k : ℚ)) * (d : ℚ) * (schurCoefficient (k - 1) 0 d : ℚ) +
      ((k : ℚ) + 1) * (k : ℚ) / 2 * (schurCoefficient k 0 d : ℚ) := by
  have hint : schurCoefficient k 2 d =
      (((d + 3 - k).choose 2 : ℕ) : ℤ) * (d : ℤ) ^ 2 * schurCoefficient (k - 2) 0 d -
        (k : ℤ) * ((d + 2 - k : ℕ) : ℤ) * (d : ℤ) * schurCoefficient (k - 1) 0 d +
        (((k + 1).choose 2 : ℕ) : ℤ) * schurCoefficient k 0 d := by
    rw [schurCoefficient_eq_coeff_one_sub_X k 2 d (by omega), chernAtOne_eq_stirling_sum,
      Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hsplit : ∀ m ∈ Finset.range (k + 1),
        ((1 - Polynomial.X) *
          (Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
            schurCoefficient m 0 d) * Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m)).coeff 2 =
        if m = k - 2 then
          (((d + 3 - k).choose 2 : ℕ) : ℤ) * (d : ℤ) ^ 2 * schurCoefficient (k - 2) 0 d
        else if m = k - 1 then
          -(k : ℤ) * ((d + 2 - k : ℕ) : ℤ) * (d : ℤ) * schurCoefficient (k - 1) 0 d
        else if m = k then
          (((k + 1).choose 2 : ℕ) : ℤ) * schurCoefficient k 0 d
        else 0 := by
      intro m hm
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hrearr :
          (1 - Polynomial.X) *
            (Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
              schurCoefficient m 0 d) * Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m) =
          Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
            schurCoefficient m 0 d) * (Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ (m + 1)) := by
        rw [pow_succ]; ring
      rw [hrearr, Polynomial.coeff_C_mul]
      by_cases hm2 : m = k - 2
      · subst hm2
        have hksub : k - (k - 2) = 2 := by omega
        have hdsub : d + 1 - (k - 2) = d + 3 - k := by omega
        simp only [↓reduceIte, hksub, hdsub]
        rw [Polynomial.coeff_X_pow_mul']
        simp [coeff_one_sub_X_pow_zero]
      · by_cases hm1 : m = k - 1
        · subst hm1
          have hksub : k - (k - 1) = 1 := by omega
          have hdsub : d + 1 - (k - 1) = d + 2 - k := by omega
          have hkm : k - 1 + 1 = k := by omega
          simp only [hm2, ↓reduceIte, hksub, hdsub, hkm, pow_one, Nat.choose_one_right,
            Polynomial.coeff_X_mul, coeff_one_sub_X_pow_one]
          ring
        · by_cases hmk' : m = k
          · subst hmk'
            simp only [hm2, hm1, ↓reduceIte, Nat.sub_self, pow_zero, one_mul,
              Nat.choose_zero_right, Nat.cast_one, coeff_one_sub_X_pow_two]
            ring
          · have hge3 : 3 ≤ k - m := by omega
            simp only [hm2, hm1, hmk', ↓reduceIte]
            rw [Polynomial.coeff_X_pow_mul']
            simp [show ¬ (k - m ≤ 2) by omega]
    rw [Finset.sum_congr rfl hsplit]
    have hsum : (∑ m ∈ Finset.range (k + 1),
        if m = k - 2 then
          (((d + 3 - k).choose 2 : ℕ) : ℤ) * (d : ℤ) ^ 2 * schurCoefficient (k - 2) 0 d
        else if m = k - 1 then
          -(k : ℤ) * ((d + 2 - k : ℕ) : ℤ) * (d : ℤ) * schurCoefficient (k - 1) 0 d
        else if m = k then
          (((k + 1).choose 2 : ℕ) : ℤ) * schurCoefficient k 0 d
        else 0) =
        (((d + 3 - k).choose 2 : ℕ) : ℤ) * (d : ℤ) ^ 2 * schurCoefficient (k - 2) 0 d +
          (-(k : ℤ) * ((d + 2 - k : ℕ) : ℤ) * (d : ℤ) * schurCoefficient (k - 1) 0 d) +
          (((k + 1).choose 2 : ℕ) : ℤ) * schurCoefficient k 0 d := by
      have hsplit_sum : Finset.range (k + 1) =
          insert k (insert (k - 1) (Finset.range (k - 1))) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hsplit_sum, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
        Finset.sum_eq_single (k - 2)]
      · simp [show k ≠ k - 2 by omega, show k ≠ k - 1 by omega, show k - 1 ≠ k - 2 by omega]
        ring
      · intro b hb hne
        rw [Finset.mem_range] at hb
        simp [hne, show b ≠ k - 1 by omega, show b ≠ k by omega]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    rw [hsum]; ring
  have hq : (schurCoefficient k 2 d : ℚ) =
      (((d + 3 - k).choose 2 : ℕ) : ℚ) * (d : ℚ) ^ 2 * (schurCoefficient (k - 2) 0 d : ℚ) -
        (k : ℚ) * ((d + 2 - k : ℕ) : ℚ) * (d : ℚ) * (schurCoefficient (k - 1) 0 d : ℚ) +
        (((k + 1).choose 2 : ℕ) : ℚ) * (schurCoefficient k 0 d : ℚ) := by
    exact_mod_cast hint
  rw [hq]
  have hchoose2Q : ∀ n : ℕ, ((n.choose 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    intro n
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    rcases n with _ | n
    · simp
    · have h2Q : (2 : ℚ) * ((Nat.choose (n + 1) 2 : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) * (n : ℚ) := by
        exact_mod_cast h2
      push_cast at h2Q ⊢
      linarith
  have hck : (((k + 1).choose 2 : ℕ) : ℚ) = ((k : ℚ) + 1) * (k : ℚ) / 2 := by
    rw [hchoose2Q]; push_cast; ring
  rw [hck]
  have ht1 : (((d + 3 - k).choose 2 : ℕ) : ℚ) * (d : ℚ) ^ 2 * (schurCoefficient (k - 2) 0 d : ℚ) =
      ((d : ℚ) + 3 - (k : ℚ)) * ((d : ℚ) + 2 - (k : ℚ)) / 2 * (d : ℚ) ^ 2 *
        (schurCoefficient (k - 2) 0 d : ℚ) := by
    by_cases hdk : k ≤ d + 3
    · rw [hchoose2Q]
      have hcast : ((d + 3 - k : ℕ) : ℚ) = (d : ℚ) + 3 - (k : ℚ) := by
        have : ((d + 3 - k : ℕ) : ℚ) + (k : ℚ) = (d : ℚ) + 3 := by
          exact_mod_cast Nat.sub_add_cancel hdk
        linarith
      rw [hcast]; ring
    · have hz : schurCoefficient (k - 2) 0 d = 0 :=
        schurCoefficient_zero_eq_zero_of_lt (k - 2) d (by omega)
      simp [hz]
  have ht2 : (k : ℚ) * ((d + 2 - k : ℕ) : ℚ) * (d : ℚ) * (schurCoefficient (k - 1) 0 d : ℚ) =
      (k : ℚ) * ((d : ℚ) + 2 - (k : ℚ)) * (d : ℚ) * (schurCoefficient (k - 1) 0 d : ℚ) := by
    by_cases hdk : k ≤ d + 2
    · have hcast : ((d + 2 - k : ℕ) : ℚ) = (d : ℚ) + 2 - (k : ℚ) := by
        have : ((d + 2 - k : ℕ) : ℚ) + (k : ℚ) = (d : ℚ) + 2 := by
          exact_mod_cast Nat.sub_add_cancel hdk
        linarith
      rw [hcast]
    · have hz : schurCoefficient (k - 1) 0 d = 0 :=
        schurCoefficient_zero_eq_zero_of_lt (k - 1) d (by omega)
      simp [hz]
  rw [ht1, ht2]

/-! ### Part 3: Unconditional closure of all small degrees `k ≤ 5` -/

private lemma schur0_1 (d : ℕ) :
    (schurCoefficient 1 0 d : ℚ) = (d : ℚ) * ((d : ℚ) + 1) / 2 := by
  induction d with
  | zero => simp [schurCoefficient_succ_zero_zero]
  | succ d ih =>
    have h := schurCoefficient_succ_zero_succ 0 d
    have hq : (schurCoefficient 1 0 (d + 1) : ℚ) =
        (schurCoefficient 1 0 d : ℚ) + ((d + 1 : ℕ) : ℚ) * (schurCoefficient 0 0 d : ℚ) := by
      exact_mod_cast h
    rw [hq, ih, schurCoefficient_zero_zero]; push_cast; ring

private lemma schur0_2 (d : ℕ) :
    (schurCoefficient 2 0 d : ℚ) =
      (d : ℚ) * ((d : ℚ) - 1) * ((d : ℚ) + 1) * (3 * (d : ℚ) + 2) / 24 := by
  induction d with
  | zero => simp [schurCoefficient_succ_zero_zero]
  | succ d ih =>
    have hq : (schurCoefficient 2 0 (d + 1) : ℚ) =
        (schurCoefficient 2 0 d : ℚ) + ((d + 1 : ℕ) : ℚ) * (schurCoefficient 1 0 d : ℚ) := by
      exact_mod_cast schurCoefficient_succ_zero_succ 1 d
    rw [hq, ih, schur0_1]; push_cast; ring

private lemma schur0_3 (d : ℕ) :
    (schurCoefficient 3 0 d : ℚ) =
      (d : ℚ) ^ 2 * ((d : ℚ) - 2) * ((d : ℚ) - 1) * ((d : ℚ) + 1) ^ 2 / 48 := by
  induction d with
  | zero => simp [schurCoefficient_succ_zero_zero]
  | succ d ih =>
    have hq : (schurCoefficient 3 0 (d + 1) : ℚ) =
        (schurCoefficient 3 0 d : ℚ) + ((d + 1 : ℕ) : ℚ) * (schurCoefficient 2 0 d : ℚ) := by
      exact_mod_cast schurCoefficient_succ_zero_succ 2 d
    rw [hq, ih, schur0_2]; push_cast; ring

private lemma schur0_4 (d : ℕ) :
    (schurCoefficient 4 0 d : ℚ) =
      (d : ℚ) * ((d : ℚ) - 3) * ((d : ℚ) - 2) * ((d : ℚ) - 1) * ((d : ℚ) + 1) *
        (15 * (d : ℚ) ^ 3 + 15 * (d : ℚ) ^ 2 - 10 * (d : ℚ) - 8) / 5760 := by
  induction d with
  | zero => simp [schurCoefficient_succ_zero_zero]
  | succ d ih =>
    have hq : (schurCoefficient 4 0 (d + 1) : ℚ) =
        (schurCoefficient 4 0 d : ℚ) + ((d + 1 : ℕ) : ℚ) * (schurCoefficient 3 0 d : ℚ) := by
      exact_mod_cast schurCoefficient_succ_zero_succ 3 d
    rw [hq, ih, schur0_3]; push_cast; ring

private lemma schur0_5 (d : ℕ) :
    (schurCoefficient 5 0 d : ℚ) =
      (d : ℚ) ^ 2 * ((d : ℚ) - 4) * ((d : ℚ) - 3) * ((d : ℚ) - 2) * ((d : ℚ) - 1) *
        ((d : ℚ) + 1) ^ 2 * (3 * (d : ℚ) ^ 2 - (d : ℚ) - 6) / 11520 := by
  induction d with
  | zero => simp [schurCoefficient_succ_zero_zero]
  | succ d ih =>
    have hq : (schurCoefficient 5 0 (d + 1) : ℚ) =
        (schurCoefficient 5 0 d : ℚ) + ((d + 1 : ℕ) : ℚ) * (schurCoefficient 4 0 d : ℚ) := by
      exact_mod_cast schurCoefficient_succ_zero_succ 4 d
    rw [hq, ih, schur0_4]; push_cast; ring

private lemma poly_eq_of_eval_nat (F G : Polynomial ℚ)
    (h : ∀ u : ℕ, F.eval (u : ℚ) = G.eval (u : ℚ)) : F = G := by
  by_contra hne
  have hdiff : F - G ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (Finset.range ((F - G).natDegree + 1)).image (fun u : ℕ => (u : ℚ)) ⊆
      (F - G).roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, _, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h u, sub_self]
  have hcard1 : ((Finset.range ((F - G).natDegree + 1)).image (fun u : ℕ => (u : ℚ))).card =
      (F - G).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard2 : (F - G).roots.toFinset.card ≤ (F - G).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (F - G))
  have hle := Finset.card_le_card hsub
  omega

private lemma poly_unique_from_schur (k j : ℕ) (hk : 1 ≤ k) (F G : Polynomial ℚ)
    (hF : ∀ d : ℕ, (schurCoefficient k j d : ℚ) =
      ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        F.eval ((d : ℚ) + 1 - (k : ℚ)))
    (hG : ∀ d : ℕ, (schurCoefficient k j d : ℚ) =
      ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        G.eval ((d : ℚ) + 1 - (k : ℚ))) :
    F = G := by
  refine poly_eq_of_eval_nat F G fun u => ?_
  have hEq := (hF (u + k - 1)).symm.trans (hG (u + k - 1))
  have harg : ((u + k - 1 : ℕ) : ℚ) + 1 - (k : ℚ) = (u : ℚ) := by
    have : ((u + k - 1 : ℕ) : ℚ) + 1 = (u : ℚ) + (k : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (show 1 ≤ u + k by omega)
    linarith
  have hprod_ne : ((Finset.range k).prod (fun i => (((u + k - 1 : ℕ) : ℚ) + 1 - (i : ℚ)))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    have : ((u + k - 1 : ℕ) : ℚ) + 1 = (u : ℚ) + (k : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (show 1 ≤ u + k by omega)
    have hik : (i : ℚ) < (k : ℚ) := by exact_mod_cast hi
    have hu0 : (0 : ℚ) ≤ (u : ℚ) := Nat.cast_nonneg u
    linarith
  rw [harg] at hEq
  exact mul_left_cancel₀ hprod_ne hEq

private lemma case_k2_j1 (F : Polynomial ℚ)
    (hF : ∀ d : ℕ, (schurCoefficient 2 1 d : ℚ) =
      ((Finset.range 2).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        F.eval ((d : ℚ) + 1 - (2 : ℚ)))
    (r : ℕ) (hr : r + 2 ≤ 2) :
    ((r + 2 : ℕ) : ℚ) * F.coeff r * F.coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * (F.coeff (r + 1)) ^ 2 := by
  set G : Polynomial ℚ :=
    Polynomial.C (1 / 2) + Polynomial.C (3 / 8) * Polynomial.X +
      Polynomial.C (1 / 8) * Polynomial.X ^ 2
  have hG : ∀ d : ℕ, (schurCoefficient 2 1 d : ℚ) =
      ((Finset.range 2).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        G.eval ((d : ℚ) + 1 - (2 : ℚ)) := by
    intro d
    rw [schurCoefficient_one_formula 2 d (by omega), schur0_1, schur0_2]
    simp [G, Finset.prod_range_succ]
    ring
  have heq : F = G := poly_unique_from_schur 2 1 (by omega) F G hF hG
  subst heq
  have hr0 : r = 0 := by omega
  subst hr0
  norm_num [G]

private lemma case_k3_j1 (F : Polynomial ℚ)
    (hF : ∀ d : ℕ, (schurCoefficient 3 1 d : ℚ) =
      ((Finset.range 3).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        F.eval ((d : ℚ) + 1 - (3 : ℚ)))
    (r : ℕ) (hr : r + 2 ≤ 3) :
    ((r + 2 : ℕ) : ℚ) * F.coeff r * F.coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * (F.coeff (r + 1)) ^ 2 := by
  set G : Polynomial ℚ :=
    Polynomial.C (2 / 3) + Polynomial.C (3 / 4) * Polynomial.X +
      Polynomial.C (7 / 24) * Polynomial.X ^ 2 + Polynomial.C (1 / 24) * Polynomial.X ^ 3
  have hG : ∀ d : ℕ, (schurCoefficient 3 1 d : ℚ) =
      ((Finset.range 3).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        G.eval ((d : ℚ) + 1 - (3 : ℚ)) := by
    intro d
    rw [schurCoefficient_one_formula 3 d (by omega), schur0_2, schur0_3]
    simp [G, Finset.prod_range_succ]
    ring
  have heq : F = G := poly_unique_from_schur 3 1 (by omega) F G hF hG
  subst heq
  have hr' : r ≤ 1 := by omega
  interval_cases r <;> norm_num [G]

private lemma case_k4_j1 (F : Polynomial ℚ)
    (hF : ∀ d : ℕ, (schurCoefficient 4 1 d : ℚ) =
      ((Finset.range 4).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        F.eval ((d : ℚ) + 1 - (4 : ℚ)))
    (r : ℕ) (hr : r + 2 ≤ 4) :
    ((r + 2 : ℕ) : ℚ) * F.coeff r * F.coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * (F.coeff (r + 1)) ^ 2 := by
  set G : Polynomial ℚ :=
    Polynomial.C (3 / 4) + Polynomial.C (577 / 576) * Polynomial.X +
      Polynomial.C (547 / 1152) * Polynomial.X ^ 2 + Polynomial.C (19 / 192) * Polynomial.X ^ 3 +
      Polynomial.C (1 / 128) * Polynomial.X ^ 4
  have hG : ∀ d : ℕ, (schurCoefficient 4 1 d : ℚ) =
      ((Finset.range 4).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        G.eval ((d : ℚ) + 1 - (4 : ℚ)) := by
    intro d
    rw [schurCoefficient_one_formula 4 d (by omega), schur0_3, schur0_4]
    simp [G, Finset.prod_range_succ]
    ring
  have heq : F = G := poly_unique_from_schur 4 1 (by omega) F G hF hG
  subst heq
  have hr' : r ≤ 2 := by omega
  interval_cases r <;> norm_num [G]

private lemma case_k4_j2 (F : Polynomial ℚ)
    (hF : ∀ d : ℕ, (schurCoefficient 4 2 d : ℚ) =
      ((Finset.range 4).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        F.eval ((d : ℚ) + 1 - (4 : ℚ)))
    (r : ℕ) (hr : r + 2 ≤ 4) :
    ((r + 2 : ℕ) : ℚ) * F.coeff r * F.coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * (F.coeff (r + 1)) ^ 2 := by
  set G : Polynomial ℚ :=
    Polynomial.C (9 / 8) + Polynomial.C (305 / 288) * Polynomial.X +
      Polynomial.C (233 / 576) * Polynomial.X ^ 2 + Polynomial.C (7 / 96) * Polynomial.X ^ 3 +
      Polynomial.C (1 / 192) * Polynomial.X ^ 4
  have hG : ∀ d : ℕ, (schurCoefficient 4 2 d : ℚ) =
      ((Finset.range 4).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        G.eval ((d : ℚ) + 1 - (4 : ℚ)) := by
    intro d
    rw [schurCoefficient_two_formula 4 d (by omega), schur0_2, schur0_3, schur0_4]
    simp [G, Finset.prod_range_succ]
    ring
  have heq : F = G := poly_unique_from_schur 4 2 (by omega) F G hF hG
  subst heq
  have hr' : r ≤ 2 := by omega
  interval_cases r <;> norm_num [G]

private lemma case_k5_j1 (F : Polynomial ℚ)
    (hF : ∀ d : ℕ, (schurCoefficient 5 1 d : ℚ) =
      ((Finset.range 5).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        F.eval ((d : ℚ) + 1 - (5 : ℚ)))
    (r : ℕ) (hr : r + 2 ≤ 5) :
    ((r + 2 : ℕ) : ℚ) * F.coeff r * F.coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * (F.coeff (r + 1)) ^ 2 := by
  set G : Polynomial ℚ :=
    Polynomial.C (4 / 5) + Polynomial.C (85 / 72) * Polynomial.X +
      Polynomial.C (919 / 1440) * Polynomial.X ^ 2 + Polynomial.C (95 / 576) * Polynomial.X ^ 3 +
      Polynomial.C (1 / 48) * Polynomial.X ^ 4 + Polynomial.C (1 / 960) * Polynomial.X ^ 5
  have hG : ∀ d : ℕ, (schurCoefficient 5 1 d : ℚ) =
      ((Finset.range 5).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        G.eval ((d : ℚ) + 1 - (5 : ℚ)) := by
    intro d
    rw [schurCoefficient_one_formula 5 d (by omega), schur0_4, schur0_5]
    simp [G, Finset.prod_range_succ]
    ring
  have heq : F = G := poly_unique_from_schur 5 1 (by omega) F G hF hG
  subst heq
  have hr' : r ≤ 3 := by omega
  interval_cases r <;> norm_num [G]

private lemma case_k5_j2 (F : Polynomial ℚ)
    (hF : ∀ d : ℕ, (schurCoefficient 5 2 d : ℚ) =
      ((Finset.range 5).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        F.eval ((d : ℚ) + 1 - (5 : ℚ)))
    (r : ℕ) (hr : r + 2 ≤ 5) :
    ((r + 2 : ℕ) : ℚ) * F.coeff r * F.coeff (r + 2) ≤
      ((r + 1 : ℕ) : ℚ) * (F.coeff (r + 1)) ^ 2 := by
  set G : Polynomial ℚ :=
    Polynomial.C (8 / 3) + Polynomial.C (799 / 288) * Polynomial.X +
      Polynomial.C (1361 / 1152) * Polynomial.X ^ 2 + Polynomial.C (593 / 2304) * Polynomial.X ^ 3 +
      Polynomial.C (11 / 384) * Polynomial.X ^ 4 + Polynomial.C (1 / 768) * Polynomial.X ^ 5
  have hG : ∀ d : ℕ, (schurCoefficient 5 2 d : ℚ) =
      ((Finset.range 5).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        G.eval ((d : ℚ) + 1 - (5 : ℚ)) := by
    intro d
    rw [schurCoefficient_two_formula 5 d (by omega), schur0_3, schur0_4, schur0_5]
    simp [G, Finset.prod_range_succ]
    ring
  have heq : F = G := poly_unique_from_schur 5 2 (by omega) F G hF hG
  subst heq
  have hr' : r ≤ 3 := by omega
  interval_cases r <;> norm_num [G]

theorem main : H1 → H2 → OMA.R_arxiv_2611_24563_R1.H2 := by
  intro h1 h2 k j hj h2jk F hF r hr
  by_cases hk6 : 6 ≤ k
  · by_cases hj1 : j = 1
    · subst hj1
      exact newton_ineq_of_splits k F (h1 k hk6 F hF) r hr
    · exact newton_ineq_of_splits k F (h2 k j hk6 (by omega) h2jk F hF) r hr
  · have hk2 : 2 ≤ k := by omega
    have hk5 : k ≤ 5 := by omega
    interval_cases k
    · have hj1 : j = 1 := by omega
      subst hj1
      exact case_k2_j1 F hF r hr
    · have hj1 : j = 1 := by omega
      subst hj1
      exact case_k3_j1 F hF r hr
    · have hj2 : j ≤ 2 := by omega
      interval_cases j
      · exact case_k4_j1 F hF r hr
      · exact case_k4_j2 F hF r hr
    · have hj2 : j ≤ 2 := by omega
      interval_cases j
      · exact case_k5_j1 F hF r hr
      · exact case_k5_j2 F hF r hr

end OMA.R_arxiv_2611_24563_R1_H2_R1
