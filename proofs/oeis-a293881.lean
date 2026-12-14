import OMAStatements.S_oeis_a293881

namespace OEISA293881

open OMA.S_oeis_a293881
open scoped BigOperators Classical
open Finset

/-! ### Double factorials and perfect matchings -/

private def doubleFact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * doubleFact n

private lemma doubleFact_pos (n : ℕ) : 0 < doubleFact n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (by omega) ih

private lemma doubleFact_mul_pow_factorial (n : ℕ) :
    doubleFact n * (2 ^ n * n.factorial) = (2 * n).factorial := by
  induction n with
  | zero => simp [doubleFact]
  | succ n ih =>
    have h1 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, doubleFact, pow_succ, Nat.factorial_succ]
    calc (2 * n + 1) * doubleFact n * (2 ^ n * 2 * ((n + 1) * n.factorial))
        = (2 * n + 2) * (2 * n + 1) * (doubleFact n * (2 ^ n * n.factorial)) := by ring
      _ = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by rw [ih]
      _ = (2 * n + 1 + 1) * ((2 * n + 1) * (2 * n).factorial) := by ring

private lemma doubleFact_eq_prod_mul (n r : ℕ) (hr : r ≤ n) :
    doubleFact n = (∏ j ∈ range r, (2 * n - 1 - 2 * j)) * doubleFact (n - r) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    have h1 : 1 ≤ n := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hrm : r ≤ m := by omega
    rw [prod_range_succ', doubleFact]
    have hsub : m + 1 - (r + 1) = m - r := by omega
    rw [hsub]
    have hfirst : 2 * (m + 1) - 1 - 2 * 0 = 2 * m + 1 := by omega
    rw [hfirst]
    have hprod : ∏ j ∈ range r, (2 * (m + 1) - 1 - 2 * (j + 1)) =
        ∏ j ∈ range r, (2 * m - 1 - 2 * j) := by
      refine prod_congr rfl fun j _ => ?_
      omega
    rw [hprod, ih m hrm]
    ring

private noncomputable def Matchings (α : Type*) [Fintype α] [DecidableEq α] : Finset (α → α) :=
  Finset.univ.filter (fun f => ∀ x, f (f x) = x ∧ f x ≠ x)

private lemma mem_matchings {α : Type*} [Fintype α] [DecidableEq α] {f : α → α} :
    f ∈ Matchings α ↔ ∀ x, f (f x) = x ∧ f x ≠ x := by
  simp [Matchings]

private lemma card_matchings_of_card {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (hcard : Fintype.card α = 2 * n) : (Matchings α).card = doubleFact n := by
  induction n generalizing α with
  | zero =>
    have : IsEmpty α := Fintype.card_eq_zero_iff.1 hcard
    have hsub : Matchings α = Finset.univ := by
      ext f
      simp only [mem_matchings, mem_univ, iff_true]
      intro x
      exact isEmptyElim x
    rw [hsub, card_univ, Fintype.card_fun, Fintype.card_eq_zero]
    simp [doubleFact]
  | succ n ih =>
    have hpos : 0 < Fintype.card α := by omega
    have hne_a : Nonempty α := Fintype.card_pos_iff.1 hpos
    obtain ⟨x₀⟩ := hne_a
    let others : Finset α := Finset.univ.erase x₀
    have hothers_card : others.card = 2 * n + 1 := by
      rw [card_erase_of_mem (mem_univ x₀), card_univ, hcard]
      omega
    have hpart : (Matchings α).card =
        ∑ y ∈ others, ((Matchings α).filter (fun f => f x₀ = y)).card := by
      rw [← card_biUnion]
      · congr 1
        ext f
        simp only [mem_biUnion, mem_filter, others, mem_erase, mem_univ,
          and_true]
        constructor
        · intro hf
          have hfx := (mem_matchings.1 hf) x₀
          exact ⟨f x₀, hfx.2, hf, rfl⟩
        · rintro ⟨_, _, hf, _⟩
          exact hf
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [disjoint_left]
        intro f hf1 hf2
        exact hne ((mem_filter.1 hf1).2.symm.trans (mem_filter.1 hf2).2)
    rw [hpart, doubleFact]
    have hfiber : ∀ y ∈ others,
        ((Matchings α).filter (fun f => f x₀ = y)).card = doubleFact n := by
      intro y hy
      have hyx : y ≠ x₀ := (mem_erase.1 hy).1
      let Rest := {z : α // z ≠ x₀ ∧ z ≠ y}
      have hRest_card : Fintype.card Rest = 2 * n := by
        have h1 : Fintype.card Rest = ((Finset.univ.erase x₀).erase y).card := by
          rw [Fintype.card_subtype]
          congr 1
          ext z
          simp [and_comm]
        rw [h1, card_erase_of_mem hy, hothers_card]
        omega
      rw [← ih hRest_card]
      refine card_bij
        (fun f hf => fun z : Rest =>
          ⟨f z.1, by
            have hfM := mem_matchings.1 (mem_filter.1 hf).1
            have hfx := (mem_filter.1 hf).2
            constructor
            · intro h
              have h1 : z.1 = f x₀ := (hfM z.1).1.symm.trans (congrArg f h)
              exact z.2.2 (h1.trans hfx)
            · intro h
              have h1 : z.1 = f y := (hfM z.1).1.symm.trans (congrArg f h)
              have h2 : f y = x₀ := by rw [← hfx, (hfM x₀).1]
              exact z.2.1 (h1.trans h2)⟩)
        ?_ ?_ ?_
      · intro f hf
        have hfM := mem_matchings.1 (mem_filter.1 hf).1
        refine mem_matchings.2 fun z => ?_
        exact ⟨Subtype.ext (hfM z.1).1, fun h => (hfM z.1).2 (congrArg Subtype.val h)⟩
      · intro f₁ hf₁ f₂ hf₂ heq
        have h1M := mem_matchings.1 (mem_filter.1 hf₁).1
        have h2M := mem_matchings.1 (mem_filter.1 hf₂).1
        have h1x := (mem_filter.1 hf₁).2
        have h2x := (mem_filter.1 hf₂).2
        funext z
        by_cases hz1 : z = x₀
        · rw [hz1, h1x, h2x]
        · by_cases hz2 : z = y
          · have h1y : f₁ y = x₀ := by rw [← h1x, (h1M x₀).1]
            have h2y : f₂ y = x₀ := by rw [← h2x, (h2M x₀).1]
            rw [hz2, h1y, h2y]
          · exact congrArg Subtype.val (congrFun heq ⟨z, hz1, hz2⟩)
      · intro g hg
        have hgM := mem_matchings.1 hg
        let f : α → α := fun z =>
          if hz1 : z = x₀ then y
          else if hz2 : z = y then x₀
          else (g ⟨z, hz1, hz2⟩).1
        refine ⟨f, ?_, ?_⟩
        · refine mem_filter.2 ⟨mem_matchings.2 fun z => ?_, ?_⟩
          · dsimp only [f]
            by_cases hz1 : z = x₀
            · subst hz1
              simp only [↓reduceDIte, hyx, true_and]
              exact hyx
            · by_cases hz2 : z = y
              · subst hz2
                simp only [hyx, ↓reduceDIte, true_and]
                exact hyx.symm
              · simp only [hz1, hz2, ↓reduceDIte]
                have hgz := (g ⟨z, hz1, hz2⟩).2
                simp only [hgz.1, hgz.2, ↓reduceDIte]
                exact ⟨congrArg Subtype.val (hgM ⟨z, hz1, hz2⟩).1,
                       fun h => (hgM ⟨z, hz1, hz2⟩).2 (Subtype.ext h)⟩
          · simp [f]
        · funext z
          apply Subtype.ext
          simp [f, z.2.1, z.2.2]
    rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, hothers_card]

/-! ### Stirling asymptotic for `doubleFact n` -/

private noncomputable def asymBase (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) + 1 / 2) * (n : ℝ) ^ n / Real.exp (n : ℝ)

private lemma asymBase_pos (n : ℕ) (hn : 1 ≤ n) : 0 < asymBase n := by
  unfold asymBase
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

private lemma doubleFact_div_asymBase_eq_stirling (n : ℕ) (hn : 1 ≤ n) :
    (doubleFact n : ℝ) / asymBase n = Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hnR.ne'
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 h2pos).ne'
  have hsqrtn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hnR).ne'
  have hexp_ne : Real.exp (n : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  have hexp1_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2pow_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hnpow_ne : (n : ℝ) ^ n ≠ 0 := pow_ne_zero n hn_ne
  have hfac : ((2 * n).factorial : ℝ) = (doubleFact n : ℝ) * (2 : ℝ) ^ n * (n.factorial : ℝ) := by
    have := doubleFact_mul_pow_factorial n
    exact_mod_cast (by linarith : (2 * n).factorial = doubleFact n * 2 ^ n * n.factorial)
  have h2rpow : (2 : ℝ) ^ ((n : ℝ) + 1 / 2) = (2 : ℝ) ^ n * Real.sqrt 2 := by
    rw [Real.rpow_add h2pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hsqrt4n : Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
    have h4 : (2 : ℝ) * ((2 * n : ℕ) : ℝ) = 2 ^ 2 * (n : ℝ) := by push_cast; ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsqrt2n : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) (n : ℝ)
  have hpow_exp : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  have hpow_exp2 : (Real.exp 1) ^ (2 * n) = (Real.exp (n : ℝ)) ^ 2 := by
    rw [pow_mul', hpow_exp]
  have hpow2n : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
      (2 : ℝ) ^ n * (2 : ℝ) ^ n * ((n : ℝ) ^ n * (n : ℝ) ^ n) / (Real.exp (n : ℝ)) ^ 2 := by
    rw [div_pow, hpow_exp2]
    congr 1
    push_cast
    rw [mul_pow, pow_mul', pow_mul']
    ring
  have hpown : ((n : ℝ) / Real.exp 1) ^ n = (n : ℝ) ^ n / Real.exp (n : ℝ) := by
    rw [div_pow, hpow_exp]
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq, asymBase, h2rpow, hfac, hsqrt4n, hsqrt2n,
      hpow2n, hpown]
  field_simp [hsqrt2_ne, hsqrtn_ne, hexp_ne, hfac_ne, h2pow_ne, hnpow_ne]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma tendsto_doubleFact_div_asymBase :
    Filter.Tendsto (fun n : ℕ => (doubleFact n : ℝ) / asymBase n) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun n : ℕ => Stirling.stirlingSeq (2 * n)) Filter.atTop
      (nhds (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      (Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩)
  have h2 : Filter.Tendsto Stirling.stirlingSeq Filter.atTop (nhds (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hdiv : Filter.Tendsto (fun n : ℕ => Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n)
      Filter.atTop (nhds 1) := by
    rw [← div_self hpi]
    exact h1.div h2 hpi
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (doubleFact_div_asymBase_eq_stirling n hn).symm

/-! ### Elementary Bonferroni inequalities -/

private lemma alt_choose_sum (c R : ℕ) (hc : 1 ≤ c) :
    ∑ r ∈ range (R + 1), (-1 : ℝ) ^ r * (Nat.choose c r : ℝ) =
      (-1 : ℝ) ^ R * (Nat.choose (c - 1) R : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  rw [Nat.succ_sub_one]
  induction R with
  | zero => simp only [zero_add, sum_range_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  | succ R ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

private lemma bonferroni_upper {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U : Finset α) (E : Finset ι) (has : α → ι → Prop) [DecidableRel has] (m : ℕ) :
    ((U.filter (fun x => ∀ e ∈ E, ¬ has x e)).card : ℝ) ≤
      ∑ r ∈ range (2 * m + 1), (-1 : ℝ) ^ r *
        ((∑ T ∈ E.powersetCard r, (U.filter (fun x => ∀ e ∈ T, has x e)).card : ℕ) : ℝ) := by
  have hdouble : ∀ r : ℕ,
      (∑ T ∈ E.powersetCard r, (U.filter (fun x => ∀ e ∈ T, has x e)).card : ℕ) =
      ∑ x ∈ U, (E.filter (fun e => has x e)).card.choose r := by
    intro r
    calc ∑ T ∈ E.powersetCard r, (U.filter (fun x => ∀ e ∈ T, has x e)).card
        = ∑ T ∈ E.powersetCard r, ∑ x ∈ U, if ∀ e ∈ T, has x e then 1 else 0 := by
          simp_rw [card_filter]
      _ = ∑ x ∈ U, ∑ T ∈ E.powersetCard r, if ∀ e ∈ T, has x e then 1 else 0 := sum_comm
      _ = ∑ x ∈ U, ((E.powersetCard r).filter (fun T => ∀ e ∈ T, has x e)).card := by
          simp_rw [card_filter]
      _ = ∑ x ∈ U, (E.filter (fun e => has x e)).card.choose r := by
          refine sum_congr rfl fun x _ => ?_
          rw [← card_powersetCard]
          congr 1
          ext T
          simp only [mem_filter, mem_powersetCard]
          constructor
          · rintro ⟨⟨hTE, hcard⟩, hhas⟩
            exact ⟨fun e he => mem_filter.2 ⟨hTE he, hhas e he⟩, hcard⟩
          · rintro ⟨hsub, hcard⟩
            exact ⟨⟨fun e he => (mem_filter.1 (hsub he)).1, hcard⟩,
                   fun e he => (mem_filter.1 (hsub he)).2⟩
  have hrhs :
      ∑ r ∈ range (2 * m + 1), (-1 : ℝ) ^ r *
        ((∑ T ∈ E.powersetCard r, (U.filter (fun x => ∀ e ∈ T, has x e)).card : ℕ) : ℝ) =
      ∑ x ∈ U, ∑ r ∈ range (2 * m + 1),
        (-1 : ℝ) ^ r * ((E.filter (fun e => has x e)).card.choose r : ℝ) := by
    simp_rw [hdouble, Nat.cast_sum, mul_sum]
    exact sum_comm
  rw [hrhs, card_filter, Nat.cast_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases h0 : (E.filter (fun e => has x e)).card = 0
  · have hall : ∀ e ∈ E, ¬ has x e := by
      intro e he hxe
      have hmem : e ∈ E.filter (fun e => has x e) := mem_filter.2 ⟨he, hxe⟩
      have hpos : 0 < (E.filter (fun e => has x e)).card := card_pos.2 ⟨e, hmem⟩
      omega
    rw [if_pos hall, h0, sum_range_succ']
    simp
  · have hnot : ¬ ∀ e ∈ E, ¬ has x e := by
      intro hall
      apply h0
      rw [card_eq_zero, filter_eq_empty_iff]
      exact hall
    rw [if_neg hnot, alt_choose_sum _ _ (Nat.pos_of_ne_zero h0)]
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_mul, Nat.cast_zero]
    exact Nat.cast_nonneg _

private lemma bonferroni_lower {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U : Finset α) (E : Finset ι) (has : α → ι → Prop) [DecidableRel has] (m : ℕ) :
    ∑ r ∈ range (2 * m + 2), (-1 : ℝ) ^ r *
        ((∑ T ∈ E.powersetCard r, (U.filter (fun x => ∀ e ∈ T, has x e)).card : ℕ) : ℝ) ≤
      ((U.filter (fun x => ∀ e ∈ E, ¬ has x e)).card : ℝ) := by
  have hdouble : ∀ r : ℕ,
      (∑ T ∈ E.powersetCard r, (U.filter (fun x => ∀ e ∈ T, has x e)).card : ℕ) =
      ∑ x ∈ U, (E.filter (fun e => has x e)).card.choose r := by
    intro r
    calc ∑ T ∈ E.powersetCard r, (U.filter (fun x => ∀ e ∈ T, has x e)).card
        = ∑ T ∈ E.powersetCard r, ∑ x ∈ U, if ∀ e ∈ T, has x e then 1 else 0 := by
          simp_rw [card_filter]
      _ = ∑ x ∈ U, ∑ T ∈ E.powersetCard r, if ∀ e ∈ T, has x e then 1 else 0 := sum_comm
      _ = ∑ x ∈ U, ((E.powersetCard r).filter (fun T => ∀ e ∈ T, has x e)).card := by
          simp_rw [card_filter]
      _ = ∑ x ∈ U, (E.filter (fun e => has x e)).card.choose r := by
          refine sum_congr rfl fun x _ => ?_
          rw [← card_powersetCard]
          congr 1
          ext T
          simp only [mem_filter, mem_powersetCard]
          constructor
          · rintro ⟨⟨hTE, hcard⟩, hhas⟩
            exact ⟨fun e he => mem_filter.2 ⟨hTE he, hhas e he⟩, hcard⟩
          · rintro ⟨hsub, hcard⟩
            exact ⟨⟨fun e he => (mem_filter.1 (hsub he)).1, hcard⟩,
                   fun e he => (mem_filter.1 (hsub he)).2⟩
  have hlhs :
      ∑ r ∈ range (2 * m + 2), (-1 : ℝ) ^ r *
        ((∑ T ∈ E.powersetCard r, (U.filter (fun x => ∀ e ∈ T, has x e)).card : ℕ) : ℝ) =
      ∑ x ∈ U, ∑ r ∈ range (2 * m + 2),
        (-1 : ℝ) ^ r * ((E.filter (fun e => has x e)).card.choose r : ℝ) := by
    simp_rw [hdouble, Nat.cast_sum, mul_sum]
    exact sum_comm
  rw [hlhs, card_filter, Nat.cast_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases h0 : (E.filter (fun e => has x e)).card = 0
  · have hall : ∀ e ∈ E, ¬ has x e := by
      intro e he hxe
      have hmem : e ∈ E.filter (fun e => has x e) := mem_filter.2 ⟨he, hxe⟩
      have hpos : 0 < (E.filter (fun e => has x e)).card := card_pos.2 ⟨e, hmem⟩
      omega
    rw [if_pos hall, h0, sum_range_succ']
    simp
  · have hnot : ¬ ∀ e ∈ E, ¬ has x e := by
      intro hall
      apply h0
      rw [card_eq_zero, filter_eq_empty_iff]
      exact hall
    rw [if_neg hnot, alt_choose_sum _ _ (Nat.pos_of_ne_zero h0)]
    have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow]
    have hnn : (0 : ℝ) ≤ (((E.filter (fun e => has x e)).card - 1).choose (2 * m + 1) : ℝ) :=
      Nat.cast_nonneg _
    linarith

/-! ### Short chords, disjoint chord tuples, and factorial moment convergence -/

private def shortPairs (n k : ℕ) : Finset (Fin (2 * n) × Fin (2 * n)) :=
  Finset.univ.filter (fun p => p.1.1 < p.2.1 ∧ p.2.1 - p.1.1 < k)

private noncomputable def avoidShort (n k : ℕ) : ℕ :=
  ((Matchings (Fin (2 * n))).filter (fun f => ∀ p ∈ shortPairs n k, f p.1 ≠ p.2)).card

private lemma avoidShort_eq_card_ge (n k : ℕ) :
    avoidShort n k =
      ((Matchings (Fin (2 * n))).filter (fun f => ∀ i : Fin (2 * n), k ≤ Nat.dist (f i : ℕ) (i : ℕ))).card := by
  unfold avoidShort
  congr 1
  ext f
  simp only [mem_filter]
  refine and_congr_right fun hf => ?_
  have hfM := mem_matchings.1 hf
  constructor
  · intro h i
    by_contra hlt
    push Not at hlt
    have hne : (f i : ℕ) ≠ (i : ℕ) := fun heq => (hfM i).2 (Fin.ext heq)
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have hp : (f i, i) ∈ shortPairs n k := by
        refine mem_filter.2 ⟨mem_univ _, h1, ?_⟩
        have hd : Nat.dist (f i : ℕ) (i : ℕ) = (i : ℕ) - (f i : ℕ) :=
          Nat.dist_eq_sub_of_le h1.le
        dsimp only; omega
      exact h (f i, i) hp (hfM i).1
    · have hp : (i, f i) ∈ shortPairs n k := by
        refine mem_filter.2 ⟨mem_univ _, h2, ?_⟩
        have hd : Nat.dist (f i : ℕ) (i : ℕ) = (f i : ℕ) - (i : ℕ) := by
          rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h2.le]
        dsimp only; omega
      exact h (i, f i) hp rfl
  · intro h p hp hfp
    have hp' := (mem_filter.1 hp).2
    have hdist := h p.1
    rw [hfp, Nat.dist_comm, Nat.dist_eq_sub_of_le hp'.1.le] at hdist
    omega

private lemma avoidShort_eq_T_add_succ (n k : ℕ) :
    avoidShort n k = T n k + avoidShort n (k + 1) := by
  rw [avoidShort_eq_card_ge n k, avoidShort_eq_card_ge n (k + 1)]
  let A := (Matchings (Fin (2 * n))).filter (fun f => ∀ i : Fin (2 * n), k ≤ Nat.dist (f i : ℕ) (i : ℕ))
  let B := (Matchings (Fin (2 * n))).filter (fun f => ∀ i : Fin (2 * n), k + 1 ≤ Nat.dist (f i : ℕ) (i : ℕ))
  have hsub : B ⊆ A := by
    intro f hf
    rcases mem_filter.1 hf with ⟨hfM, hge⟩
    exact mem_filter.2 ⟨hfM, fun i => le_trans (Nat.le_succ k) (hge i)⟩
  have hdiff : A \ B = Finset.univ.filter (fun f : Fin (2 * n) → Fin (2 * n) =>
      (∀ i, f (f i) = i ∧ f i ≠ i) ∧
        (∀ i, k ≤ Nat.dist (f i : ℕ) (i : ℕ)) ∧ ∃ i, Nat.dist (f i : ℕ) (i : ℕ) = k) := by
    ext f
    simp only [A, B, mem_sdiff, mem_filter, mem_matchings, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hfM, hge⟩, hnot⟩
      refine ⟨hfM, hge, ?_⟩
      by_contra hne
      push Not at hne
      exact hnot ⟨hfM, fun i => by specialize hge i; specialize hne i; omega⟩
    · rintro ⟨hfM, hge, i, hi⟩
      refine ⟨⟨hfM, hge⟩, fun h => ?_⟩
      have := h.2 i
      omega
  have hcard := card_sdiff_add_card_eq_card hsub
  rw [hdiff] at hcard
  exact hcard.symm

private def pairDisj {n : ℕ} (p q : Fin (2 * n) × Fin (2 * n)) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

private def DisjSet {n : ℕ} (T : Finset (Fin (2 * n) × Fin (2 * n))) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, p ≠ q → pairDisj p q

private lemma card_matchings_containing {n k r : ℕ} (T : Finset (Fin (2 * n) × Fin (2 * n)))
    (hT : T ∈ (shortPairs n k).powersetCard r) :
    ((Matchings (Fin (2 * n))).filter (fun f => ∀ p ∈ T, f p.1 = p.2)).card =
      if DisjSet T then doubleFact (n - r) else 0 := by
  have hTsub : T ⊆ shortPairs n k := (mem_powersetCard.1 hT).1
  have hTcard : T.card = r := (mem_powersetCard.1 hT).2
  have hlt : ∀ p ∈ T, p.1 ≠ p.2 := fun p hp =>
    ne_of_lt (Fin.lt_def.2 (mem_filter.1 (hTsub hp)).2.1)
  split_ifs with hdisj
  · let V : Finset (Fin (2 * n)) := T.biUnion (fun p => {p.1, p.2})
    have hVcard : V.card = 2 * r := by
      rw [card_biUnion]
      · have h2 : ∀ p ∈ T, ({p.1, p.2} : Finset (Fin (2 * n))).card = 2 := fun p hp =>
          card_pair (hlt p hp)
        rw [sum_congr rfl h2, sum_const, smul_eq_mul, hTcard, mul_comm]
      · intro p hp q hq hpq
        have hd := hdisj p hp q hq hpq
        simp only [disjoint_left, mem_insert, mem_singleton]
        rintro x (rfl | rfl) (h1 | h2)
        · exact hd.1 h1
        · exact hd.2.1 h2
        · exact hd.2.2.1 h1
        · exact hd.2.2.2 h2
    let Rest := {x : Fin (2 * n) // x ∉ V}
    have hVle : 2 * r ≤ 2 * n := by
      have := card_le_univ V
      rw [Fintype.card_fin, hVcard] at this
      exact this
    have hRest_card : Fintype.card Rest = 2 * (n - r) := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hVcard]
      omega
    rw [← card_matchings_of_card (n - r) hRest_card]
    have hV_match : ∀ f ∈ (Matchings (Fin (2 * n))).filter (fun f => ∀ p ∈ T, f p.1 = p.2),
        ∀ x : Fin (2 * n), x ∈ V ↔ f x ∈ V := by
      intro f hf x
      have hfM := mem_matchings.1 (mem_filter.1 hf).1
      have hfT := (mem_filter.1 hf).2
      have hfwd : ∀ y, y ∈ V → f y ∈ V := by
        intro y hy
        rcases mem_biUnion.1 hy with ⟨p, hpT, hyp⟩
        simp only [mem_insert, mem_singleton] at hyp
        refine mem_biUnion.2 ⟨p, hpT, ?_⟩
        rcases hyp with rfl | rfl
        · rw [hfT p hpT]; simp
        · rw [← hfT p hpT, (hfM p.1).1]; simp
      exact ⟨hfwd x, fun h => by simpa [(hfM x).1] using hfwd (f x) h⟩
    refine card_bij
      (fun f hf => fun z : Rest => ⟨f z.1, fun h => z.2 ((hV_match f hf z.1).2 h)⟩)
      ?_ ?_ ?_
    · intro f hf
      have hfM := mem_matchings.1 (mem_filter.1 hf).1
      refine mem_matchings.2 fun z => ?_
      exact ⟨Subtype.ext (hfM z.1).1, fun h => (hfM z.1).2 (congrArg Subtype.val h)⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      have h1M := mem_matchings.1 (mem_filter.1 hf₁).1
      have h2M := mem_matchings.1 (mem_filter.1 hf₂).1
      have h1T := (mem_filter.1 hf₁).2
      have h2T := (mem_filter.1 hf₂).2
      funext x
      by_cases hx : x ∈ V
      · rcases mem_biUnion.1 hx with ⟨p, hpT, hxp⟩
        simp only [mem_insert, mem_singleton] at hxp
        rcases hxp with rfl | rfl
        · rw [h1T p hpT, h2T p hpT]
        · have h1p : f₁ p.2 = p.1 := by rw [← h1T p hpT, (h1M p.1).1]
          have h2p : f₂ p.2 = p.1 := by rw [← h2T p hpT, (h2M p.1).1]
          rw [h1p, h2p]
      · exact congrArg Subtype.val (congrFun heq ⟨x, hx⟩)
    · intro g hg
      have hgM := mem_matchings.1 hg
      let f : Fin (2 * n) → Fin (2 * n) := fun x =>
        if hx : x ∈ V then
          let p := Classical.choose (mem_biUnion.1 hx)
          if x = p.1 then p.2 else p.1
        else (g ⟨x, hx⟩).1
      have hf_on_p : ∀ p ∈ T, f p.1 = p.2 ∧ f p.2 = p.1 := by
        intro p hpT
        have hp1 : p.1 ∈ V := mem_biUnion.2 ⟨p, hpT, by simp⟩
        have hp2 : p.2 ∈ V := mem_biUnion.2 ⟨p, hpT, by simp⟩
        have huniq : ∀ x (hx : x ∈ V), ∀ q ∈ T, x ∈ ({q.1, q.2} : Finset _) →
            Classical.choose (mem_biUnion.1 hx) = q := by
          intro x hx q hq hxq
          set r := Classical.choose (mem_biUnion.1 hx)
          have hch : r ∈ T ∧ x ∈ ({r.1, r.2} : Finset _) := Classical.choose_spec (mem_biUnion.1 hx)
          by_contra hne
          have hd := hdisj r hch.1 q hq hne
          have h1 := hch.2
          simp only [mem_insert, mem_singleton] at h1 hxq
          rcases h1 with h1 | h1 <;> rcases hxq with h2 | h2
          · exact hd.1 (h1.symm.trans h2)
          · exact hd.2.1 (h1.symm.trans h2)
          · exact hd.2.2.1 (h1.symm.trans h2)
          · exact hd.2.2.2 (h1.symm.trans h2)
        constructor
        · simp only [f, hp1, ↓reduceDIte, huniq p.1 hp1 p hpT (by simp), ↓reduceIte]
        · simp only [f, hp2, ↓reduceDIte, huniq p.2 hp2 p hpT (by simp),
            (hlt p hpT).symm, ↓reduceIte]
      refine ⟨f, ?_, ?_⟩
      · refine mem_filter.2 ⟨mem_matchings.2 fun x => ?_,
          fun p hp => (hf_on_p p hp).1⟩
        by_cases hx : x ∈ V
        · rcases mem_biUnion.1 hx with ⟨p, hpT, hxp⟩
          simp only [mem_insert, mem_singleton] at hxp
          rcases hxp with rfl | rfl
          · rw [(hf_on_p p hpT).1, (hf_on_p p hpT).2]
            exact ⟨rfl, (hlt p hpT).symm⟩
          · rw [(hf_on_p p hpT).2, (hf_on_p p hpT).1]
            exact ⟨rfl, hlt p hpT⟩
        · have hfx : f x = (g ⟨x, hx⟩).1 := by simp [f, hx]
          have hgx : (g ⟨x, hx⟩).1 ∉ V := (g ⟨x, hx⟩).2
          rw [hfx]
          have hff : f (g ⟨x, hx⟩).1 = (g (g ⟨x, hx⟩)).1 := by simp [f, hgx]
          rw [hff]
          exact ⟨congrArg Subtype.val (hgM ⟨x, hx⟩).1,
                 fun h => (hgM ⟨x, hx⟩).2 (Subtype.ext h)⟩
      · funext z
        apply Subtype.ext
        simp [f, z.2]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro f hfM hfT
    apply hdisj
    intro p hp q hq hpq
    have hf := mem_matchings.1 hfM
    have hfp := hfT p hp
    have hfq := hfT q hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have h2 : p.2 = q.2 := by rw [← hfp, h, hfq]
      exact hpq (Prod.ext h h2)
    · intro h
      have h1 : f p.1 = q.1 := by rw [h, ← hfq, (hf q.1).1]
      have hltp := (mem_filter.1 (hTsub hp)).2.1
      have hltq := (mem_filter.1 (hTsub hq)).2.1
      have : p.1.1 = q.2.1 := congrArg Fin.val h
      have : p.2.1 = q.1.1 := congrArg Fin.val (hfp.symm.trans h1)
      omega
    · intro h
      have h1 : f q.1 = p.1 := by rw [← h, ← hfp, (hf p.1).1]
      have hltp := (mem_filter.1 (hTsub hp)).2.1
      have hltq := (mem_filter.1 (hTsub hq)).2.1
      have : p.2.1 = q.1.1 := congrArg Fin.val h
      have : q.2.1 = p.1.1 := congrArg Fin.val (hfq.symm.trans h1)
      omega
    · intro h
      have h1 : p.1 = q.1 := by rw [← (hf p.1).1, hfp, h, ← hfq, (hf q.1).1]
      exact hpq (Prod.ext h1 h)

private noncomputable def DisjSets (n k r : ℕ) : Finset (Finset (Fin (2 * n) × Fin (2 * n))) :=
  ((shortPairs n k).powersetCard r).filter DisjSet

private noncomputable def OrdDisj (n k r : ℕ) : Finset (Fin r → Fin (2 * n) × Fin (2 * n)) :=
  Finset.univ.filter (fun t =>
    (∀ i, t i ∈ shortPairs n k) ∧ ∀ i j, i ≠ j → pairDisj (t i) (t j))

private lemma card_ordDisj_eq (n k r : ℕ) :
    (OrdDisj n k r).card = r.factorial * (DisjSets n k r).card := by
  have hpart : (OrdDisj n k r).card =
      ∑ T ∈ DisjSets n k r, ((OrdDisj n k r).filter (fun t => Finset.univ.image t = T)).card := by
    rw [← card_biUnion]
    · congr 1
      ext t
      simp only [mem_biUnion, mem_filter]
      constructor
      · intro ht
        have ht' := (mem_filter.1 ht).2
        have hinj : Function.Injective t := by
          intro i j hij
          by_contra hne
          have hd := ht'.2 i j hne
          exact hd.1 (congrArg Prod.fst hij)
        refine ⟨Finset.univ.image t, ?_, ht, rfl⟩
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
        · intro p hp
          rcases mem_image.1 hp with ⟨i, _, rfl⟩
          exact ht'.1 i
        · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
        · intro p hp q hq hpq
          rcases mem_image.1 hp with ⟨i, _, rfl⟩
          rcases mem_image.1 hq with ⟨j, _, rfl⟩
          exact ht'.2 i j (fun h => hpq (congrArg t h))
      · rintro ⟨_, _, ht, _⟩
        exact ht
    · intro T₁ _ T₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro t ht1 ht2
      exact hne ((mem_filter.1 ht1).2.symm.trans (mem_filter.1 ht2).2)
  rw [hpart]
  have hfiber : ∀ T ∈ DisjSets n k r,
      ((OrdDisj n k r).filter (fun t => Finset.univ.image t = T)).card = r.factorial := by
    intro T hT
    have hTsub : T ⊆ shortPairs n k := (mem_powersetCard.1 (mem_filter.1 hT).1).1
    have hTcard : T.card = r := (mem_powersetCard.1 (mem_filter.1 hT).1).2
    have hTdisj : DisjSet T := (mem_filter.1 hT).2
    have heq : Fintype.card T = Fintype.card (Fin r) := by
      rw [Fintype.card_coe, Fintype.card_fin, hTcard]
    let e : Fin r ≃ T := (Fintype.equivOfCardEq heq).symm
    have hperm : r.factorial = (Finset.univ : Finset (Equiv.Perm (Fin r))).card := by
      rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hperm]
    refine card_bij (fun t ht => ?_) ?_ ?_ ?_
    · refine Equiv.ofBijective (fun i => e.symm ⟨t i, by
        have himg := (mem_filter.1 ht).2
        rw [← himg]
        exact mem_image_of_mem t (mem_univ i)⟩) ?_
      have hinj : Function.Injective t := by
        have ht' := (mem_filter.1 (mem_filter.1 ht).1).2
        intro i j hij
        by_contra hne
        exact (ht'.2 i j hne).1 (congrArg Prod.fst hij)
      have hinj' : Function.Injective (fun i => e.symm ⟨t i, by
          have himg := (mem_filter.1 ht).2
          rw [← himg]
          exact mem_image_of_mem t (mem_univ i)⟩) := by
        intro i j h
        exact hinj (congrArg Subtype.val (e.symm.injective h))
      exact ⟨hinj', Finite.injective_iff_surjective.1 hinj'⟩
    · intro _ _; exact mem_univ _
    · intro t₁ _ t₂ _ heq'
      funext i
      have h1 := congrArg (fun σ : Equiv.Perm (Fin r) => σ i) heq'
      change e.symm ⟨t₁ i, _⟩ = e.symm ⟨t₂ i, _⟩ at h1
      exact congrArg Subtype.val (e.symm.injective h1)
    · intro σ _
      let t : Fin r → Fin (2 * n) × Fin (2 * n) := fun i => (e (σ i)).1
      refine ⟨t, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩, ?_⟩
      · intro i; exact hTsub (e (σ i)).2
      · intro i j hij
        refine hTdisj _ (e (σ i)).2 _ (e (σ j)).2 ?_
        intro h
        exact hij (σ.injective (e.injective (Subtype.ext h)))
      · ext p
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (e (σ i)).2
        · intro hp
          refine ⟨σ.symm (e.symm ⟨p, hp⟩), ?_⟩
          simp [t]
      · ext i
        simp [t]
  rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm]

private lemma shortPairs_one_eq_empty (n : ℕ) : shortPairs n 1 = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  have h := (mem_filter.1 hp).2
  omega

private lemma card_shortPairs_le (n k : ℕ) (hk : 1 ≤ k) :
    (shortPairs n k).card ≤ (k - 1) * (2 * n) := by
  by_cases hk1 : k = 1
  · subst hk1; simp [shortPairs_one_eq_empty]
  have hk2 : 2 ≤ k := by omega
  let f : Fin (2 * n) × Fin (2 * n) → Fin (2 * n) × Fin (k - 1) :=
    fun p => (p.1, ⟨if h : p.2.1 - p.1.1 - 1 < k - 1 then p.2.1 - p.1.1 - 1 else 0, by
      split_ifs with h
      · exact h
      · omega⟩)
  have hinj : Set.InjOn f (shortPairs n k : Set _) := by
    intro p hp q hq heq
    have hp' := (mem_filter.1 hp).2
    have hq' := (mem_filter.1 hq).2
    have h1 : p.1 = q.1 := by simpa [f] using congrArg Prod.fst heq
    have h2 := congrArg (fun x => (x.2 : ℕ)) heq
    dsimp only [f] at h2
    have hdp : p.2.1 - p.1.1 - 1 < k - 1 := by omega
    have hdq : q.2.1 - q.1.1 - 1 < k - 1 := by omega
    simp only [hdp, hdq, ↓reduceDIte] at h2
    have h1val : p.1.1 = q.1.1 := congrArg Fin.val h1
    exact Prod.ext h1 (Fin.ext (by omega))
  have hle := card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj
  simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using hle

private lemma card_shortPairs_ge (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ 2 * n) :
    (k - 1) * (2 * n - k) ≤ (shortPairs n k).card := by
  let g : Fin (2 * n - k) × Fin (k - 1) → Fin (2 * n) × Fin (2 * n) :=
    fun x => (⟨x.1.1, by omega⟩, ⟨x.1.1 + x.2.1 + 1, by omega⟩)
  have hmem : ∀ x ∈ (Finset.univ : Finset (Fin (2 * n - k) × Fin (k - 1))), g x ∈ shortPairs n k := by
    intro x _
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩ <;> dsimp only [g] <;> omega
  have hinj : Set.InjOn g ((Finset.univ : Finset (Fin (2 * n - k) × Fin (k - 1))) : Set _) := by
    intro x _ y _ heq
    have h1 : x.1.1 = y.1.1 := congrArg (fun p => p.1.1) heq
    have h2 : x.1.1 + x.2.1 + 1 = y.1.1 + y.2.1 + 1 := congrArg (fun p => p.2.1) heq
    exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
  have hle := card_le_card_of_injOn g hmem hinj
  simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using hle

private lemma card_shortPairs_touching_le (n k : ℕ) (hk : 1 ≤ k) (w : Fin (2 * n)) :
    ((shortPairs n k).filter (fun p => p.1 = w ∨ p.2 = w)).card ≤ 2 * (k - 1) := by
  by_cases hk1 : k = 1
  · subst hk1; simp [shortPairs_one_eq_empty]
  have hk2 : 2 ≤ k := by omega
  have hunion : (shortPairs n k).filter (fun p => p.1 = w ∨ p.2 = w) =
      (shortPairs n k).filter (fun p => p.1 = w) ∪ (shortPairs n k).filter (fun p => p.2 = w) := by
    ext p; simp [and_or_left]
  rw [hunion]
  refine le_trans (card_union_le _ _) ?_
  have h1 : ((shortPairs n k).filter (fun p => p.1 = w)).card ≤ k - 1 := by
    let f : Fin (2 * n) × Fin (2 * n) → Fin (k - 1) :=
      fun p => ⟨if h : p.2.1 - w.1 - 1 < k - 1 then p.2.1 - w.1 - 1 else 0, by
        split_ifs with h <;> omega⟩
    have hinj : Set.InjOn f ((shortPairs n k).filter (fun p => p.1 = w) : Set _) := by
      intro p hp q hq heq
      have hp1 := (mem_filter.1 hp).2
      have hq1 := (mem_filter.1 hq).2
      have hp' := (mem_filter.1 (mem_filter.1 hp).1).2
      have hq' := (mem_filter.1 (mem_filter.1 hq).1).2
      have hdp : p.2.1 - w.1 - 1 < k - 1 := by rw [← hp1]; omega
      have hdq : q.2.1 - w.1 - 1 < k - 1 := by rw [← hq1]; omega
      have hv := congrArg Fin.val heq
      simp only [f, hdp, hdq, ↓reduceDIte] at hv
      have hp1v : p.1.1 = w.1 := congrArg Fin.val hp1
      have hq1v : q.1.1 = w.1 := congrArg Fin.val hq1
      exact Prod.ext (hp1.trans hq1.symm) (Fin.ext (by omega))
    simpa [Fintype.card_fin] using card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj
  have h2 : ((shortPairs n k).filter (fun p => p.2 = w)).card ≤ k - 1 := by
    let f : Fin (2 * n) × Fin (2 * n) → Fin (k - 1) :=
      fun p => ⟨if h : w.1 - p.1.1 - 1 < k - 1 then w.1 - p.1.1 - 1 else 0, by
        split_ifs with h <;> omega⟩
    have hinj : Set.InjOn f ((shortPairs n k).filter (fun p => p.2 = w) : Set _) := by
      intro p hp q hq heq
      have hp2 := (mem_filter.1 hp).2
      have hq2 := (mem_filter.1 hq).2
      have hp' := (mem_filter.1 (mem_filter.1 hp).1).2
      have hq' := (mem_filter.1 (mem_filter.1 hq).1).2
      have hdp : w.1 - p.1.1 - 1 < k - 1 := by rw [← hp2]; omega
      have hdq : w.1 - q.1.1 - 1 < k - 1 := by rw [← hq2]; omega
      have hv := congrArg Fin.val heq
      simp only [f, hdp, hdq, ↓reduceDIte] at hv
      have hp2v : p.2.1 = w.1 := congrArg Fin.val hp2
      have hq2v : q.2.1 = w.1 := congrArg Fin.val hq2
      exact Prod.ext (Fin.ext (by omega)) (hp2.trans hq2.symm)
    simpa [Fintype.card_fin] using card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj
  omega

private lemma card_ordDisj_le (n k r : ℕ) (hk : 1 ≤ k) :
    (OrdDisj n k r).card ≤ ((k - 1) * (2 * n)) ^ r := by
  have h1 : (OrdDisj n k r).card ≤ (shortPairs n k).card ^ r := by
    have hsub : OrdDisj n k r ⊆ Fintype.piFinset (fun _ : Fin r => shortPairs n k) := by
      intro t ht
      rw [Fintype.mem_piFinset]
      exact (mem_filter.1 ht).2.1
    calc (OrdDisj n k r).card
        ≤ (Fintype.piFinset (fun _ : Fin r => shortPairs n k)).card := card_le_card hsub
      _ = ∏ _ : Fin r, (shortPairs n k).card := Fintype.card_piFinset _
      _ = (shortPairs n k).card ^ r := by simp
  exact le_trans h1 (Nat.pow_le_pow_left (card_shortPairs_le n k hk) r)

private lemma card_ordDisj_ge (n k r : ℕ) (hk : 1 ≤ k) (hn : k + 4 * r ≤ 2 * n) :
    ((k - 1) * (2 * n - k - 4 * r)) ^ r ≤ (OrdDisj n k r).card := by
  induction r with
  | zero =>
    simp only [pow_zero]
    refine card_pos.2 ⟨Fin.elim0, mem_filter.2 ⟨mem_univ _, fun i => i.elim0,
      fun i => i.elim0⟩⟩
  | succ r ih =>
    have ihr : ((k - 1) * (2 * n - k - 4 * r)) ^ r ≤ (OrdDisj n k r).card := ih (by omega)
    have hstep_base : ((k - 1) * (2 * n - k - 4 * (r + 1))) ^ r ≤ (OrdDisj n k r).card :=
      le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) r) ihr
    let extOf (t : Fin r → Fin (2 * n) × Fin (2 * n)) : Finset (Fin (2 * n) × Fin (2 * n)) :=
      (shortPairs n k).filter (fun p => ∀ i : Fin r, pairDisj p (t i))
    have hbij : (OrdDisj n k (r + 1)).card = ∑ t ∈ OrdDisj n k r, (extOf t).card := by
      rw [← card_sigma]
      refine card_bij
        (fun s _ => ⟨fun i : Fin r => s i.castSucc, s (Fin.last r)⟩)
        ?_ ?_ ?_
      · intro s hs
        have hs' := (mem_filter.1 hs).2
        refine mem_sigma.2 ⟨?_, ?_⟩
        · refine mem_filter.2 ⟨mem_univ _, fun i => hs'.1 i.castSucc,
            fun i j hij => hs'.2 i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective r h))⟩
        · refine mem_filter.2 ⟨hs'.1 (Fin.last r), fun i =>
            hs'.2 (Fin.last r) i.castSucc (Fin.castSucc_lt_last i).ne'⟩
      · intro s₁ _ s₂ _ heq
        have h1 : (fun i : Fin r => s₁ i.castSucc) = (fun i : Fin r => s₂ i.castSucc) :=
          congrArg Sigma.fst heq
        have h2 : s₁ (Fin.last r) = s₂ (Fin.last r) := by
          have := congrArg Sigma.snd heq
          simpa using this
        funext i
        refine Fin.lastCases h2 (fun j => congrFun h1 j) i
      · rintro ⟨t, p⟩ htp
        rcases mem_sigma.1 htp with ⟨ht, hp⟩
        have ht' := (mem_filter.1 ht).2
        have hp' := (mem_filter.1 hp).2
        let s : Fin (r + 1) → Fin (2 * n) × Fin (2 * n) := Fin.snoc t p
        refine ⟨s, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa [s] using (mem_filter.1 hp).1
          · simpa [s] using ht'.1 j
        · intro i j hij
          refine Fin.lastCases ?_ (fun i' => ?_) i hij
          · intro hj
            refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j hj
            simpa [s] using hp' j'
          · intro hij'
            refine Fin.lastCases ?_ (fun j' hj' => ?_) j hij'
            · intro _
              have hd := hp' i'
              simpa [s, pairDisj] using ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩
            · simpa [s] using ht'.2 i' j' (fun h => hj' (congrArg Fin.castSucc h))
        · refine Sigma.ext ?_ (heq_of_eq ?_)
          · funext j; simp [s]
          · simp [s]
    have hext_ge : ∀ t ∈ OrdDisj n k r, (k - 1) * (2 * n - k - 4 * (r + 1)) ≤ (extOf t).card := by
      intro t _
      let W : Finset (Fin (2 * n)) := Finset.univ.biUnion (fun i : Fin r => {(t i).1, (t i).2})
      have hWcard : W.card ≤ 2 * r := by
        calc W.card ≤ ∑ i : Fin r, ({(t i).1, (t i).2} : Finset _).card := card_biUnion_le
          _ ≤ ∑ _i : Fin r, 2 := sum_le_sum fun i _ => card_le_two
          _ = 2 * r := by simp [mul_comm]
      let bad := W.biUnion (fun w => (shortPairs n k).filter (fun p => p.1 = w ∨ p.2 = w))
      have hbad_le : bad.card ≤ 4 * r * (k - 1) := by
        calc bad.card ≤ ∑ w ∈ W, ((shortPairs n k).filter (fun p => p.1 = w ∨ p.2 = w)).card :=
              card_biUnion_le
          _ ≤ ∑ _w ∈ W, 2 * (k - 1) :=
              sum_le_sum fun w _ => card_shortPairs_touching_le n k hk w
          _ = W.card * (2 * (k - 1)) := by simp
          _ ≤ (2 * r) * (2 * (k - 1)) := Nat.mul_le_mul_right _ hWcard
          _ = 4 * r * (k - 1) := by ring
      have hsub : shortPairs n k \ bad ⊆ extOf t := by
        intro p hp
        rcases mem_sdiff.1 hp with ⟨hpE, hpnb⟩
        refine mem_filter.2 ⟨hpE, fun i => ?_⟩
        have hnot1 : p.1 ≠ (t i).1 ∧ p.2 ≠ (t i).1 := by
          have hw : (t i).1 ∈ W := mem_biUnion.2 ⟨i, mem_univ i, by simp⟩
          constructor <;> intro h <;> exact hpnb (mem_biUnion.2
            ⟨(t i).1, hw, mem_filter.2 ⟨hpE, by simp [h]⟩⟩)
        have hnot2 : p.1 ≠ (t i).2 ∧ p.2 ≠ (t i).2 := by
          have hw : (t i).2 ∈ W := mem_biUnion.2 ⟨i, mem_univ i, by simp⟩
          constructor <;> intro h <;> exact hpnb (mem_biUnion.2
            ⟨(t i).2, hw, mem_filter.2 ⟨hpE, by simp [h]⟩⟩)
        exact ⟨hnot1.1, hnot2.1, hnot1.2, hnot2.2⟩
      have hdiff := le_card_sdiff bad (shortPairs n k)
      have hEge := card_shortPairs_ge n k hk (by omega)
      have hle_ext : (shortPairs n k \ bad).card ≤ (extOf t).card := card_le_card hsub
      have hcalc : (k - 1) * (2 * n - k - 4 * (r + 1)) + 4 * r * (k - 1) ≤ (k - 1) * (2 * n - k) := by
        have hmul : (k - 1) * (2 * n - k - 4 * (r + 1)) + (k - 1) * (4 * r) =
            (k - 1) * ((2 * n - k - 4 * (r + 1)) + 4 * r) := by rw [← Nat.mul_add]
        have hle' : (2 * n - k - 4 * (r + 1)) + 4 * r ≤ 2 * n - k := by omega
        calc (k - 1) * (2 * n - k - 4 * (r + 1)) + 4 * r * (k - 1)
            = (k - 1) * (2 * n - k - 4 * (r + 1)) + (k - 1) * (4 * r) := by ring
          _ = (k - 1) * ((2 * n - k - 4 * (r + 1)) + 4 * r) := hmul
          _ ≤ (k - 1) * (2 * n - k) := Nat.mul_le_mul_left _ hle'
      omega
    rw [hbij]
    calc ((k - 1) * (2 * n - k - 4 * (r + 1))) ^ (r + 1)
        = ((k - 1) * (2 * n - k - 4 * (r + 1))) ^ r * ((k - 1) * (2 * n - k - 4 * (r + 1))) := pow_succ _ _
      _ ≤ (OrdDisj n k r).card * ((k - 1) * (2 * n - k - 4 * (r + 1))) := Nat.mul_le_mul_right _ hstep_base
      _ = ∑ _t ∈ OrdDisj n k r, (k - 1) * (2 * n - k - 4 * (r + 1)) := by simp
      _ ≤ ∑ t ∈ OrdDisj n k r, (extOf t).card := sum_le_sum hext_ge

private noncomputable def momSum (n k r : ℕ) : ℕ :=
  ∑ T ∈ (shortPairs n k).powersetCard r,
    ((Matchings (Fin (2 * n))).filter (fun f => ∀ p ∈ T, f p.1 = p.2)).card

private lemma momSum_eq (n k r : ℕ) :
    momSum n k r = (DisjSets n k r).card * doubleFact (n - r) := by
  unfold momSum DisjSets
  rw [sum_congr rfl fun T hT => card_matchings_containing T hT]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]

private lemma tendsto_momSum_div_doubleFact (k r : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ => (momSum n k r : ℝ) / (doubleFact n : ℝ))
      Filter.atTop (nhds (((k - 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ))) := by
  let lo : ℕ → ℝ := fun n =>
    ((((k - 1 : ℕ) : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 4 * (r : ℝ)) / (2 * (n : ℝ))) ^ r) / (r.factorial : ℝ)
  let hi : ℕ → ℝ := fun n =>
    ((((k - 1 : ℕ) : ℝ) * (2 * (n : ℝ)) / (2 * (n : ℝ) - 2 * (r : ℝ))) ^ r) / (r.factorial : ℝ)
  have hlo_t : Filter.Tendsto lo Filter.atTop (nhds (((k - 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ))) := by
    have hfrac : Filter.Tendsto
        (fun n : ℕ => (2 * (n : ℝ) - (k : ℝ) - 4 * (r : ℝ)) / (2 * (n : ℝ)))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ => 1 - ((k : ℝ) + 4 * (r : ℝ)) / (2 * (n : ℝ)))
          Filter.atTop (nhds (1 - 0)) := by
        refine tendsto_const_nhds.sub ?_
        have : Filter.Tendsto (fun n : ℕ => (2 : ℝ) * (n : ℝ)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop this
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn0]
      ring
    have hmul : Filter.Tendsto
        (fun n : ℕ => ((k - 1 : ℕ) : ℝ) * ((2 * (n : ℝ) - (k : ℝ) - 4 * (r : ℝ)) / (2 * (n : ℝ))))
        Filter.atTop (nhds (((k - 1 : ℕ) : ℝ) * 1)) :=
      tendsto_const_nhds.mul hfrac
    rw [mul_one] at hmul
    simpa [lo, mul_div_assoc] using (hmul.pow r).div_const (r.factorial : ℝ)
  have hhi_t : Filter.Tendsto hi Filter.atTop (nhds (((k - 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ))) := by
    have hfrac : Filter.Tendsto
        (fun n : ℕ => (2 * (n : ℝ)) / (2 * (n : ℝ) - 2 * (r : ℝ)))
        Filter.atTop (nhds 1) := by
      have hinv : Filter.Tendsto (fun n : ℕ => 1 - (r : ℝ) / (n : ℝ))
          Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hinv
      have h1 : Filter.Tendsto (fun n : ℕ => (1 - (r : ℝ) / (n : ℝ))⁻¹) Filter.atTop (nhds 1⁻¹) :=
        hinv.inv₀ one_ne_zero
      rw [inv_one] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (r + 1)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hnr : 2 * (n : ℝ) - 2 * (r : ℝ) ≠ 0 := by
        have : (r : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : r < n)
        linarith
      field_simp [hn0, hnr]
    have hmul : Filter.Tendsto
        (fun n : ℕ => ((k - 1 : ℕ) : ℝ) * ((2 * (n : ℝ)) / (2 * (n : ℝ) - 2 * (r : ℝ))))
        Filter.atTop (nhds (((k - 1 : ℕ) : ℝ) * 1)) :=
      tendsto_const_nhds.mul hfrac
    rw [mul_one] at hmul
    simpa [hi, mul_div_assoc] using (hmul.pow r).div_const (r.factorial : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (k + 2 * r + 1)] with n hn
    have hrfac : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hdfn : (0 : ℝ) < (doubleFact n : ℝ) := by exact_mod_cast doubleFact_pos n
    have hprod_le : (∏ j ∈ range r, (2 * n - 1 - 2 * j)) ≤ (2 * n) ^ r := by
      calc ∏ j ∈ range r, (2 * n - 1 - 2 * j)
          ≤ ∏ _j ∈ range r, (2 * n) := prod_le_prod' fun j _ => by omega
        _ = (2 * n) ^ r := by simp
    have hord_ge := card_ordDisj_ge n k r hk (by omega)
    have hcast_ge : ((((k - 1 : ℕ) : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 4 * (r : ℝ))) ^ r) ≤
        (r.factorial : ℝ) * ((DisjSets n k r).card : ℝ) := by
      have h1 : (((k - 1) * (2 * n - k - 4 * r)) ^ r : ℕ) ≤
          r.factorial * (DisjSets n k r).card := by
        rw [← card_ordDisj_eq]; exact hord_ge
      have h1R : ((((k - 1) * (2 * n - k - 4 * r)) ^ r : ℕ) : ℝ) ≤
          ((r.factorial * (DisjSets n k r).card : ℕ) : ℝ) := by exact_mod_cast h1
      have hsub1 : ((2 * n - k - 4 * r : ℕ) : ℝ) = 2 * (n : ℝ) - (k : ℝ) - 4 * (r : ℝ) := by
        have hle1 : k ≤ 2 * n := by omega
        have hle2 : 4 * r ≤ 2 * n - k := by omega
        rw [Nat.cast_sub hle2, Nat.cast_sub hle1]
        push_cast; ring
      simpa [Nat.cast_pow, Nat.cast_mul, hsub1] using h1R
    have hdfn_eq : (doubleFact n : ℝ) =
        ((∏ j ∈ range r, (2 * n - 1 - 2 * j) : ℕ) : ℝ) * (doubleFact (n - r) : ℝ) := by
      exact_mod_cast doubleFact_eq_prod_mul n r (by omega)
    have hprod_pos : (0 : ℝ) < ((∏ j ∈ range r, (2 * n - 1 - 2 * j) : ℕ) : ℝ) := by
      have : 0 < ∏ j ∈ range r, (2 * n - 1 - 2 * j) :=
        prod_pos fun j hj => by rw [mem_range] at hj; omega
      exact_mod_cast this
    have hprod_leR : ((∏ j ∈ range r, (2 * n - 1 - 2 * j) : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ r := by
      have : ((∏ j ∈ range r, (2 * n - 1 - 2 * j) : ℕ) : ℝ) ≤ (((2 * n) ^ r : ℕ) : ℝ) := by
        exact_mod_cast hprod_le
      simpa [Nat.cast_pow, Nat.cast_mul] using this
    have h2n_pos : (0 : ℝ) < (2 * (n : ℝ)) ^ r := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    rw [momSum_eq, Nat.cast_mul, hdfn_eq, mul_div_mul_right _ _ (by exact_mod_cast (doubleFact_pos (n - r)).ne')]
    dsimp only [lo]
    rw [div_pow, div_div, div_le_div_iff₀ (mul_pos h2n_pos hrfac) hprod_pos]
    have hnn : 0 ≤ (((k - 1 : ℕ) : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 4 * (r : ℝ))) ^ r := by
      have h1 : (0 : ℝ) ≤ 2 * (n : ℝ) - (k : ℝ) - 4 * (r : ℝ) := by
        have : k + 4 * r ≤ 2 * n := by omega
        have : (k : ℝ) + 4 * (r : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast this
        linarith
      positivity
    calc (((k - 1 : ℕ) : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 4 * (r : ℝ))) ^ r *
          ((∏ j ∈ range r, (2 * n - 1 - 2 * j) : ℕ) : ℝ)
        ≤ (((k - 1 : ℕ) : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 4 * (r : ℝ))) ^ r * (2 * (n : ℝ)) ^ r :=
          mul_le_mul_of_nonneg_left hprod_leR hnn
      _ ≤ (r.factorial : ℝ) * ((DisjSets n k r).card : ℝ) * (2 * (n : ℝ)) ^ r :=
          mul_le_mul_of_nonneg_right hcast_ge h2n_pos.le
      _ = ((DisjSets n k r).card : ℝ) * ((2 * (n : ℝ)) ^ r * (r.factorial : ℝ)) := by ring
  · filter_upwards [Filter.eventually_ge_atTop (k + 2 * r + 1)] with n hn
    have hrfac : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hprod_ge : (2 * n - 2 * r) ^ r ≤ ∏ j ∈ range r, (2 * n - 1 - 2 * j) := by
      calc (2 * n - 2 * r) ^ r = ∏ _j ∈ range r, (2 * n - 2 * r) := by simp
        _ ≤ ∏ j ∈ range r, (2 * n - 1 - 2 * j) :=
            prod_le_prod' fun j hj => by rw [mem_range] at hj; omega
    have hord_le := card_ordDisj_le n k r hk
    have hcast_le : (r.factorial : ℝ) * ((DisjSets n k r).card : ℝ) ≤
        (((k - 1 : ℕ) : ℝ) * (2 * (n : ℝ))) ^ r := by
      have h1 : r.factorial * (DisjSets n k r).card ≤ ((k - 1) * (2 * n)) ^ r := by
        rw [← card_ordDisj_eq]; exact hord_le
      have h1R : ((r.factorial * (DisjSets n k r).card : ℕ) : ℝ) ≤
          ((((k - 1) * (2 * n)) ^ r : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [Nat.cast_pow, Nat.cast_mul] using h1R
    have hdfn_eq : (doubleFact n : ℝ) =
        ((∏ j ∈ range r, (2 * n - 1 - 2 * j) : ℕ) : ℝ) * (doubleFact (n - r) : ℝ) := by
      exact_mod_cast doubleFact_eq_prod_mul n r (by omega)
    have hprod_pos : (0 : ℝ) < ((∏ j ∈ range r, (2 * n - 1 - 2 * j) : ℕ) : ℝ) := by
      have : 0 < ∏ j ∈ range r, (2 * n - 1 - 2 * j) :=
        prod_pos fun j hj => by rw [mem_range] at hj; omega
      exact_mod_cast this
    have hprod_geR : (2 * (n : ℝ) - 2 * (r : ℝ)) ^ r ≤
        ((∏ j ∈ range r, (2 * n - 1 - 2 * j) : ℕ) : ℝ) := by
      have hsub : ((2 * n - 2 * r : ℕ) : ℝ) = 2 * (n : ℝ) - 2 * (r : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have : (((2 * n - 2 * r) ^ r : ℕ) : ℝ) ≤ ((∏ j ∈ range r, (2 * n - 1 - 2 * j) : ℕ) : ℝ) := by
        exact_mod_cast hprod_ge
      simpa [Nat.cast_pow, hsub] using this
    have hden_pos : (0 : ℝ) < (2 * (n : ℝ) - 2 * (r : ℝ)) ^ r := by
      have : (r : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : r < n)
      exact pow_pos (by linarith) r
    rw [momSum_eq, Nat.cast_mul, hdfn_eq, mul_div_mul_right _ _ (by exact_mod_cast (doubleFact_pos (n - r)).ne')]
    dsimp only [hi]
    rw [div_pow, div_div, div_le_div_iff₀ hprod_pos (mul_pos hden_pos hrfac)]
    calc ((DisjSets n k r).card : ℝ) * ((2 * (n : ℝ) - 2 * (r : ℝ)) ^ r * (r.factorial : ℝ))
        = (r.factorial : ℝ) * ((DisjSets n k r).card : ℝ) * (2 * (n : ℝ) - 2 * (r : ℝ)) ^ r := by ring
      _ ≤ (((k - 1 : ℕ) : ℝ) * (2 * (n : ℝ))) ^ r * (2 * (n : ℝ) - 2 * (r : ℝ)) ^ r :=
          mul_le_mul_of_nonneg_right hcast_le hden_pos.le
      _ ≤ (((k - 1 : ℕ) : ℝ) * (2 * (n : ℝ))) ^ r *
          ((∏ j ∈ range r, (2 * n - 1 - 2 * j) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_geR (by positivity)

private lemma tendsto_avoidShort_div_doubleFact (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ => (avoidShort n k : ℝ) / (doubleFact n : ℝ))
      Filter.atTop (nhds (Real.exp (-((k - 1 : ℕ) : ℝ)))) := by
  have hsum : HasSum (fun r : ℕ => (-((k - 1 : ℕ) : ℝ)) ^ r / (r.factorial : ℝ))
      (Real.exp (-((k - 1 : ℕ) : ℝ))) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_div_hasSum_exp (-((k - 1 : ℕ) : ℝ))
  have ht_exp : Filter.Tendsto
      (fun R : ℕ => ∑ r ∈ range R, (-1 : ℝ) ^ r * (((k - 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ)))
      Filter.atTop (nhds (Real.exp (-((k - 1 : ℕ) : ℝ)))) := by
    have h1 := hsum.tendsto_sum_nat
    refine h1.congr fun R => sum_congr rfl fun r _ => ?_
    rw [show (-((k - 1 : ℕ) : ℝ)) = (-1 : ℝ) * ((k - 1 : ℕ) : ℝ) by ring, mul_pow, mul_div_assoc]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht_exp' := (Metric.tendsto_atTop.1 ht_exp) (ε / 2) (half_pos hε)
  rcases ht_exp' with ⟨M, hM⟩
  have hM_hi : dist (∑ r ∈ range (2 * M + 1),
      (-1 : ℝ) ^ r * (((k - 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ)))
      (Real.exp (-((k - 1 : ℕ) : ℝ))) < ε / 2 := hM (2 * M + 1) (by omega)
  have hM_lo : dist (∑ r ∈ range (2 * M + 2),
      (-1 : ℝ) ^ r * (((k - 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ)))
      (Real.exp (-((k - 1 : ℕ) : ℝ))) < ε / 2 := hM (2 * M + 2) (by omega)
  have hS_hi : Filter.Tendsto
      (fun n : ℕ => ∑ r ∈ range (2 * M + 1),
        (-1 : ℝ) ^ r * ((momSum n k r : ℝ) / (doubleFact n : ℝ)))
      Filter.atTop
      (nhds (∑ r ∈ range (2 * M + 1),
        (-1 : ℝ) ^ r * (((k - 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ)))) :=
    tendsto_finsetSum _ fun r _ => tendsto_const_nhds.mul (tendsto_momSum_div_doubleFact k r hk)
  have hS_lo : Filter.Tendsto
      (fun n : ℕ => ∑ r ∈ range (2 * M + 2),
        (-1 : ℝ) ^ r * ((momSum n k r : ℝ) / (doubleFact n : ℝ)))
      Filter.atTop
      (nhds (∑ r ∈ range (2 * M + 2),
        (-1 : ℝ) ^ r * (((k - 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ)))) :=
    tendsto_finsetSum _ fun r _ => tendsto_const_nhds.mul (tendsto_momSum_div_doubleFact k r hk)
  rcases (Metric.tendsto_atTop.1 hS_hi) (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases (Metric.tendsto_atTop.1 hS_lo) (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hdfn_pos : (0 : ℝ) < (doubleFact n : ℝ) := by exact_mod_cast doubleFact_pos n
  have hup : (avoidShort n k : ℝ) / (doubleFact n : ℝ) ≤
      ∑ r ∈ range (2 * M + 1),
        (-1 : ℝ) ^ r * ((momSum n k r : ℝ) / (doubleFact n : ℝ)) := by
    have hb := bonferroni_upper (Matchings (Fin (2 * n))) (shortPairs n k) (fun f p => f p.1 = p.2) M
    have hdiv := div_le_div_of_nonneg_right hb hdfn_pos.le
    rw [sum_div] at hdiv
    simpa [avoidShort, momSum, mul_div_assoc] using hdiv
  have hlo : ∑ r ∈ range (2 * M + 2),
        (-1 : ℝ) ^ r * ((momSum n k r : ℝ) / (doubleFact n : ℝ)) ≤
      (avoidShort n k : ℝ) / (doubleFact n : ℝ) := by
    have hb := bonferroni_lower (Matchings (Fin (2 * n))) (shortPairs n k) (fun f p => f p.1 = p.2) M
    have hdiv := div_le_div_of_nonneg_right hb hdfn_pos.le
    rw [sum_div] at hdiv
    simpa [avoidShort, momSum, mul_div_assoc] using hdiv
  have hd1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have hd2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, abs_lt] at hM_hi hM_lo hd1 hd2 ⊢
  constructor <;> linarith

private theorem main_proof :
    ∀ k : ℕ, 1 ≤ k →
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (T n k : ℝ))
        (fun n : ℕ => (Real.exp (-(k : ℝ) + 1) - Real.exp (-(k : ℝ))) *
          (2 : ℝ) ^ ((n : ℝ) + 1 / 2) * (n : ℝ) ^ n / Real.exp (n : ℝ)) := by
  intro k hk
  have h1 := tendsto_avoidShort_div_doubleFact k hk
  have h2 := tendsto_avoidShort_div_doubleFact (k + 1) (by omega)
  have hcast1 : -((k - 1 : ℕ) : ℝ) = -(k : ℝ) + 1 := by
    rw [Nat.cast_sub hk]; push_cast; ring
  have hcast2 : -((k + 1 - 1 : ℕ) : ℝ) = -(k : ℝ) := by simp
  rw [hcast1] at h1
  rw [hcast2] at h2
  have hsub : Filter.Tendsto (fun n : ℕ => (T n k : ℝ) / (doubleFact n : ℝ))
      Filter.atTop (nhds (Real.exp (-(k : ℝ) + 1) - Real.exp (-(k : ℝ)))) := by
    refine (h1.sub h2).congr fun n => ?_
    have heq : (avoidShort n k : ℝ) = (T n k : ℝ) + (avoidShort n (k + 1) : ℝ) := by
      exact_mod_cast avoidShort_eq_T_add_succ n k
    rw [heq, add_div, add_sub_cancel_right]
  have hprod : Filter.Tendsto (fun n : ℕ => (T n k : ℝ) / asymBase n)
      Filter.atTop (nhds (Real.exp (-(k : ℝ) + 1) - Real.exp (-(k : ℝ)))) := by
    have hm := hsub.mul tendsto_doubleFact_div_asymBase
    rw [mul_one] at hm
    refine hm.congr fun n => ?_
    have hdfn : (doubleFact n : ℝ) ≠ 0 := by exact_mod_cast (doubleFact_pos n).ne'
    field_simp [hdfn]
  set c : ℝ := Real.exp (-(k : ℝ) + 1) - Real.exp (-(k : ℝ))
  have hc_pos : 0 < c := sub_pos.2 (Real.exp_strictMono (by linarith))
  have hdiv : Filter.Tendsto
      (fun n : ℕ => (T n k : ℝ) / (c * (2 : ℝ) ^ ((n : ℝ) + 1 / 2) * (n : ℝ) ^ n / Real.exp (n : ℝ)))
      Filter.atTop (nhds 1) := by
    have h0 := hprod.div_const c
    rw [div_self hc_pos.ne'] at h0
    refine h0.congr fun n => ?_
    unfold asymBase
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hexp_ne : Real.exp (n : ℝ) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hc_ne, hexp_ne]
  exact Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hbase := asymBase_pos n hn
    have hrew : c * (2 : ℝ) ^ ((n : ℝ) + 1 / 2) * (n : ℝ) ^ n / Real.exp (n : ℝ) =
        c * asymBase n := by unfold asymBase; ring
    rw [hrew]
    exact (mul_pos hc_pos hbase).ne') |>.2 hdiv

end OEISA293881

theorem OMA.solution : type_of% @OMA.S_oeis_a293881.main :=
  OEISA293881.main_proof
