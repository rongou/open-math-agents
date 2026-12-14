import OMAStatements.S_arxiv_2509_06150
import Mathlib

/-!
Disproof of Question 8.10(ii) of arXiv:2509.06150 (Baldur Sigurdsson).

Counterexample for `n = 2` (three complex variables `z_0, z_1, z_2`):
  `f(z_0, z_1, z_2) = z_0^3 + z_1^2 + z_2^2`
  `f'(z_0, z_1, z_2) = z_0^3`.

Then:
- `n = 2` is even (and `f` is also non-Morse at `0`);
- `f` is Newton nondegenerate with an isolated singularity at `0`, Newton diagram
  `Gamma(f) = { u in R_{>= 0}^3 | u_0/3 + u_1/2 + u_2/2 = 1 }`, and Newton number
  `nu(Gamma_-(f)) = 6*2 - 2*(3 + 3 + 2) + (3 + 2 + 2) - 1 = 2`;
- `f'` is nonzero, vanishes at `0`, is Newton nondegenerate with
  `Gamma(f') = {(3, 0, 0)} subset Gamma(f)`, and has Newton number
  `nu(Gamma_-(f')) = 0 - 0 + 3 - 1 = 2 = nu(Gamma_-(f))`;
- yet `f'` does not have an isolated singularity at `0`, since every point `(0, y, 0)`
  is a critical point of `f'`.
-/

namespace OMA.P_arxiv_2509_06150

open scoped BigOperators Classical
open MeasureTheory OMA.S_arxiv_2509_06150

private def e0 : Fin 3 → ℕ := ![3, 0, 0]
private def e1 : Fin 3 → ℕ := ![0, 2, 0]
private def e2 : Fin 3 → ℕ := ![0, 0, 2]

private lemma e0_0 : e0 0 = 3 := rfl
private lemma e0_1 : e0 1 = 0 := rfl
private lemma e0_2 : e0 2 = 0 := rfl
private lemma e1_0 : e1 0 = 0 := rfl
private lemma e1_1 : e1 1 = 2 := rfl
private lemma e1_2 : e1 2 = 0 := rfl
private lemma e2_0 : e2 0 = 0 := rfl
private lemma e2_1 : e2 1 = 0 := rfl
private lemma e2_2 : e2 2 = 2 := rfl

private def p0 : Fin 3 → ℝ := ![3, 0, 0]
private lemma p0_0 : p0 0 = 3 := rfl
private lemma p0_1 : p0 1 = 0 := rfl
private lemma p0_2 : p0 2 = 0 := rfl

private lemma e0_ne_e1 : e0 ≠ e1 := by
  intro h; have := congrFun h 0; simp [e0_0, e1_0] at this

private lemma e0_ne_e2 : e0 ≠ e2 := by
  intro h; have := congrFun h 0; simp [e0_0, e2_0] at this

private lemma e1_ne_e2 : e1 ≠ e2 := by
  intro h; have := congrFun h 1; simp [e1_1, e2_1] at this

private def fEx : ConvPowerSeries 2 where
  coeff α := if α = e0 ∨ α = e1 ∨ α = e2 then 1 else 0
  fn z := z 0 ^ 3 + z 1 ^ 2 + z 2 ^ 2
  radius := 1
  radius_pos := zero_lt_one
  hasSum_on z _ := by
    have hfin : ∀ α : Fin 3 → ℕ, α ∉ ({e0, e1, e2} : Finset (Fin 3 → ℕ)) →
        (if α = e0 ∨ α = e1 ∨ α = e2 then (1 : ℂ) else 0) * ∏ i : Fin 3, z i ^ α i = 0 := by
      intro α hα
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
      simp [hα.1, hα.2.1, hα.2.2]
    have hs : HasSum
        (fun α : Fin 3 → ℕ =>
          (if α = e0 ∨ α = e1 ∨ α = e2 then (1 : ℂ) else 0) * ∏ i : Fin 3, z i ^ α i)
        (∑ α ∈ ({e0, e1, e2} : Finset (Fin 3 → ℕ)),
          (if α = e0 ∨ α = e1 ∨ α = e2 then (1 : ℂ) else 0) * ∏ i : Fin 3, z i ^ α i) :=
      hasSum_sum_of_ne_finset_zero hfin
    convert hs using 1
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [true_or, or_true, ↓reduceIte, one_mul, Fin.prod_univ_three,
        e0_0, e0_1, e0_2, e1_0, e1_1, e1_2, e2_0, e2_1, e2_2, pow_zero, mul_one, one_mul]
      ring
    · simp [e1_ne_e2]
    · simp [e0_ne_e1, e0_ne_e2]

private def fEx' : ConvPowerSeries 2 where
  coeff α := if α = e0 then 1 else 0
  fn z := z 0 ^ 3
  radius := 1
  radius_pos := zero_lt_one
  hasSum_on z _ := by
    have hfin : ∀ α : Fin 3 → ℕ, α ∉ ({e0} : Finset (Fin 3 → ℕ)) →
        (if α = e0 then (1 : ℂ) else 0) * ∏ i : Fin 3, z i ^ α i = 0 := by
      intro α hα
      simp only [Finset.mem_singleton] at hα
      simp [hα]
    have hs : HasSum
        (fun α : Fin 3 → ℕ =>
          (if α = e0 then (1 : ℂ) else 0) * ∏ i : Fin 3, z i ^ α i)
        (∑ α ∈ ({e0} : Finset (Fin 3 → ℕ)),
          (if α = e0 then (1 : ℂ) else 0) * ∏ i : Fin 3, z i ^ α i) :=
      hasSum_sum_of_ne_finset_zero hfin
    convert hs using 1
    simp [Fin.prod_univ_three, e0_0, e0_1, e0_2]

private lemma supp_fEx : supp fEx = {e0, e1, e2} := by
  ext α
  simp only [supp, fEx, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs with h
  · simp [h]
  · simp [h]

private lemma supp_fEx' : supp fEx' = {e0} := by
  ext α
  simp only [supp, fEx', Set.mem_setOf_eq, Set.mem_singleton_iff]
  split_ifs with h
  · simp [h]
  · simp [h]

private def P_f : Set (Fin 3 → ℝ) :=
  { u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ 1 ≤ u 0 / 3 + u 1 / 2 + u 2 / 2 }

private lemma isClosed_P_f : IsClosed P_f := by
  have h0 : IsClosed { u : Fin 3 → ℝ | 0 ≤ u 0 } :=
    isClosed_le continuous_const (continuous_apply 0)
  have h1 : IsClosed { u : Fin 3 → ℝ | 0 ≤ u 1 } :=
    isClosed_le continuous_const (continuous_apply 1)
  have h2 : IsClosed { u : Fin 3 → ℝ | 0 ≤ u 2 } :=
    isClosed_le continuous_const (continuous_apply 2)
  have h3 : IsClosed { u : Fin 3 → ℝ | 1 ≤ u 0 / 3 + u 1 / 2 + u 2 / 2 } :=
    isClosed_le continuous_const
      ((((continuous_apply 0).div_const 3).add ((continuous_apply 1).div_const 2)).add
        ((continuous_apply 2).div_const 2))
  exact h0.inter (h1.inter (h2.inter h3))

private lemma convex_P_f : Convex ℝ P_f := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.1, hy.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.2.1, hy.2.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.2.2.1, hy.2.2.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.2.2.2, hy.2.2.2]

private lemma newtonPolyhedron_fEx : newtonPolyhedron fEx = P_f := by
  apply Set.Subset.antisymm
  · unfold newtonPolyhedron
    apply isClosed_P_f.closure_subset_iff.mpr
    apply convexHull_min _ convex_P_f
    rintro u hu
    simp only [Set.mem_iUnion, supp_fEx, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_setOf_eq] at hu
    rcases hu with ⟨α, rfl | rfl | rfl, hα⟩
    · have h0 := hα 0; have h1 := hα 1; have h2 := hα 2
      simp only [e0_0, e0_1, e0_2, Nat.cast_ofNat, Nat.cast_zero] at h0 h1 h2
      exact ⟨by linarith, h1, h2, by linarith⟩
    · have h0 := hα 0; have h1 := hα 1; have h2 := hα 2
      simp only [e1_0, e1_1, e1_2, Nat.cast_ofNat, Nat.cast_zero] at h0 h1 h2
      exact ⟨h0, by linarith, h2, by linarith⟩
    · have h0 := hα 0; have h1 := hα 1; have h2 := hα 2
      simp only [e2_0, e2_1, e2_2, Nat.cast_ofNat, Nat.cast_zero] at h0 h1 h2
      exact ⟨h0, h1, by linarith, by linarith⟩
  · intro u hu
    apply subset_closure
    set s : ℝ := u 0 / 3 + u 1 / 2 + u 2 / 2
    have hs : 1 ≤ s := hu.2.2.2
    have hs_pos : 0 < s := by linarith
    set d : Fin 3 → ℝ := fun i => u i - u i / s
    have hd : ∀ i, 0 ≤ d i := by
      intro i
      have hui : 0 ≤ u i := by fin_cases i <;> [exact hu.1; exact hu.2.1; exact hu.2.2.1]
      dsimp [d]
      have hdiv : u i / s ≤ u i := div_le_self hui hs
      linarith
    let p : Fin 3 → (Fin 3 → ℝ) := ![
      fun i => (e0 i : ℝ) + d i,
      fun i => (e1 i : ℝ) + d i,
      fun i => (e2 i : ℝ) + d i]
    let w : Fin 3 → ℝ := ![u 0 / 3 / s, u 1 / 2 / s, u 2 / 2 / s]
    have hw0 : w 0 = u 0 / 3 / s := rfl
    have hw1 : w 1 = u 1 / 2 / s := rfl
    have hw2 : w 2 = u 2 / 2 / s := rfl
    have hp0 : ∀ i, p 0 i = (e0 i : ℝ) + d i := fun _ => rfl
    have hp1 : ∀ i, p 1 i = (e1 i : ℝ) + d i := fun _ => rfl
    have hp2 : ∀ i, p 2 i = (e2 i : ℝ) + d i := fun _ => rfl
    have hw_nn : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w j := by
      intro j _
      fin_cases j
      · exact div_nonneg (div_nonneg hu.1 (by norm_num)) hs_pos.le
      · exact div_nonneg (div_nonneg hu.2.1 (by norm_num)) hs_pos.le
      · exact div_nonneg (div_nonneg hu.2.2.1 (by norm_num)) hs_pos.le
    have hw_sum : ∑ j : Fin 3, w j = 1 := by
      rw [Fin.sum_univ_three, hw0, hw1, hw2]
      have : u 0 / 3 / s + u 1 / 2 / s + u 2 / 2 / s = s / s := by
        dsimp [s]; ring
      rw [this, div_self hs_pos.ne']
    have hp_mem : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        p j ∈ ⋃ α ∈ supp fEx, { x : Fin 3 → ℝ | ∀ i, (α i : ℝ) ≤ x i } := by
      intro j _
      simp only [Set.mem_iUnion, supp_fEx, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_setOf_eq]
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
      rcases hj with rfl | rfl | rfl
      · exact ⟨e0, Or.inl rfl, fun i => by rw [hp0]; linarith [hd i]⟩
      · exact ⟨e1, Or.inr (Or.inl rfl), fun i => by rw [hp1]; linarith [hd i]⟩
      · exact ⟨e2, Or.inr (Or.inr rfl), fun i => by rw [hp2]; linarith [hd i]⟩
    have hcomb : (Finset.univ : Finset (Fin 3)).centerMass w p = u := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_three, hw0, hw1, hw2, hp0, hp1, hp2]
      have hws : u 0 / 3 / s + u 1 / 2 / s + u 2 / 2 / s = 1 := by
        simpa [Fin.sum_univ_three, hw0, hw1, hw2] using hw_sum
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
      rcases hi with rfl | rfl | rfl
      · simp only [e0_0, e1_0, e2_0, Nat.cast_ofNat, Nat.cast_zero, zero_add, d]
        calc u 0 / 3 / s * (3 + (u 0 - u 0 / s)) + u 1 / 2 / s * (u 0 - u 0 / s) +
              u 2 / 2 / s * (u 0 - u 0 / s)
            = u 0 / s + (u 0 / 3 / s + u 1 / 2 / s + u 2 / 2 / s) * (u 0 - u 0 / s) := by ring
          _ = u 0 / s + 1 * (u 0 - u 0 / s) := by rw [hws]
          _ = u 0 := by ring
      · simp only [e0_1, e1_1, e2_1, Nat.cast_ofNat, Nat.cast_zero, zero_add, d]
        calc u 0 / 3 / s * (u 1 - u 1 / s) + u 1 / 2 / s * (2 + (u 1 - u 1 / s)) +
              u 2 / 2 / s * (u 1 - u 1 / s)
            = u 1 / s + (u 0 / 3 / s + u 1 / 2 / s + u 2 / 2 / s) * (u 1 - u 1 / s) := by ring
          _ = u 1 / s + 1 * (u 1 - u 1 / s) := by rw [hws]
          _ = u 1 := by ring
      · simp only [e0_2, e1_2, e2_2, Nat.cast_ofNat, Nat.cast_zero, zero_add, d]
        calc u 0 / 3 / s * (u 2 - u 2 / s) + u 1 / 2 / s * (u 2 - u 2 / s) +
              u 2 / 2 / s * (2 + (u 2 - u 2 / s))
            = u 2 / s + (u 0 / 3 / s + u 1 / 2 / s + u 2 / 2 / s) * (u 2 - u 2 / s) := by ring
          _ = u 2 / s + 1 * (u 2 - u 2 / s) := by rw [hws]
          _ = u 2 := by ring
    rw [← hcomb]
    exact Finset.centerMass_mem_convexHull _ hw_nn (by linarith) hp_mem

private def G_f : Set (Fin 3 → ℝ) :=
  { u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ u 0 / 3 + u 1 / 2 + u 2 / 2 = 1 }

private lemma evalWeight_smul {n : ℕ} (v : Fin (n + 1) → ENNReal) {c : ℝ} (hc : 0 ≤ c)
    (u : Fin (n + 1) → ℝ) :
    evalWeight v (c • u) = ENNReal.ofReal c * evalWeight v u := by
  simp only [evalWeight, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul hc]
  ring

private lemma newtonDiagram_fEx : newtonDiagram fEx = G_f := by
  apply Set.Subset.antisymm
  · rintro u hu
    simp only [newtonDiagram, Set.mem_iUnion] at hu
    rcases hu with ⟨v, hv_pos, hu_poly, hinf_ne, heq⟩
    rw [newtonPolyhedron_fEx] at hu_poly
    refine ⟨hu_poly.1, hu_poly.2.1, hu_poly.2.2.1, ?_⟩
    set s : ℝ := u 0 / 3 + u 1 / 2 + u 2 / 2
    have hs : 1 ≤ s := hu_poly.2.2.2
    by_contra hne
    have hs_gt : 1 < s := lt_of_le_of_ne hs (Ne.symm hne)
    have hs_pos : 0 < s := by linarith
    set u' : Fin 3 → ℝ := (1 / s) • u
    have hu'_poly : u' ∈ newtonPolyhedron fEx := by
      rw [newtonPolyhedron_fEx]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact mul_nonneg (by positivity) hu_poly.1
      · exact mul_nonneg (by positivity) hu_poly.2.1
      · exact mul_nonneg (by positivity) hu_poly.2.2.1
      · simp only [u', Pi.smul_apply, smul_eq_mul]
        have : 1 / s * u 0 / 3 + 1 / s * u 1 / 2 + 1 / s * u 2 / 2 = s / s := by
          dsimp [s]; ring
        rw [this, div_self hs_pos.ne']
    have hle : weightInf fEx v ≤ evalWeight v u' :=
      iInf₂_le u' hu'_poly
    rw [evalWeight_smul v (by positivity) u, heq] at hle
    have hval_pos : 0 < weightInf fEx v := by
      rw [← heq]
      have hex : ∃ i : Fin 3, 0 < u i := by
        by_contra hall
        push_neg at hall
        have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
        dsimp [s] at hs_gt; linarith
      rcases hex with ⟨i, hi⟩
      have hterm : 0 < v i * ENNReal.ofReal (u i) :=
        ENNReal.mul_pos (hv_pos i).ne' (ENNReal.ofReal_pos.mpr hi).ne'
      unfold evalWeight
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun j : Fin 3 => v j * ENNReal.ofReal (u j))
          (fun _ _ => bot_le) (Finset.mem_univ i))
    have hc_lt : ENNReal.ofReal (1 / s) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by rw [div_lt_one hs_pos]; exact hs_gt)
    have hlt : ENNReal.ofReal (1 / s) * weightInf fEx v < 1 * weightInf fEx v :=
      ENNReal.mul_lt_mul_left hval_pos.ne' hinf_ne hc_lt
    rw [one_mul] at hlt
    exact not_lt_of_ge hle hlt
  · intro u hu
    simp only [newtonDiagram, Set.mem_iUnion]
    let v : Fin 3 → ENNReal := ![2, 3, 3]
    have hv0 : v 0 = 2 := rfl
    have hv1 : v 1 = 3 := rfl
    have hv2 : v 2 = 3 := rfl
    have hv_pos : ∀ i, 0 < v i := by
      intro i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
      rcases hi with rfl | rfl | rfl
      · rw [hv0]; norm_num
      · rw [hv1]; norm_num
      · rw [hv2]; norm_num
    have eval_eq : ∀ x ∈ P_f, evalWeight v x = ENNReal.ofReal (2 * x 0 + 3 * x 1 + 3 * x 2) := by
      intro x hx
      unfold evalWeight
      rw [Fin.sum_univ_three, hv0, hv1, hv2]
      have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
      have h3 : (3 : ENNReal) = ENNReal.ofReal 3 := by norm_num
      rw [h2, h3, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by linarith [hx.1]) (by linarith [hx.2.1]),
        ← ENNReal.ofReal_add (by linarith [hx.1, hx.2.1]) (by linarith [hx.2.2.1])]
    have hu_P : u ∈ newtonPolyhedron fEx := by
      rw [newtonPolyhedron_fEx]; exact ⟨hu.1, hu.2.1, hu.2.2.1, le_of_eq hu.2.2.2.symm⟩
    have hinf_eq : weightInf fEx v = ENNReal.ofReal 6 := by
      apply le_antisymm
      · calc weightInf fEx v ≤ evalWeight v u := iInf₂_le u hu_P
          _ = ENNReal.ofReal (2 * u 0 + 3 * u 1 + 3 * u 2) :=
            eval_eq u (by rwa [← newtonPolyhedron_fEx])
          _ = ENNReal.ofReal 6 := by congr 1; linarith [hu.2.2.2]
      · refine le_iInf₂ fun x hx => ?_
        rw [newtonPolyhedron_fEx] at hx
        rw [eval_eq x hx]
        exact ENNReal.ofReal_le_ofReal (by linarith [hx.2.2.2])
    refine ⟨v, hv_pos, hu_P, ?_, ?_⟩
    · rw [hinf_eq]; exact ENNReal.ofReal_ne_top
    · rw [hinf_eq, eval_eq u ⟨hu.1, hu.2.1, hu.2.2.1, le_of_eq hu.2.2.2.symm⟩]
      congr 1; linarith [hu.2.2.2]

private def U_f : Set (Fin 3 → ℝ) :=
  { x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 / 3 + x 1 / 2 + x 2 / 2 ≤ 1 }

private lemma underDiagram_fEx : underDiagram fEx = U_f := by
  ext x
  simp only [underDiagram, newtonDiagram_fEx, Set.mem_setOf_eq, G_f, U_f]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, u, ⟨hu0, hu1, hu2, hus⟩, rfl⟩
    refine ⟨mul_nonneg ht0 hu0, mul_nonneg ht0 hu1, mul_nonneg ht0 hu2, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have : t * u 0 / 3 + t * u 1 / 2 + t * u 2 / 2 = t * (u 0 / 3 + u 1 / 2 + u 2 / 2) := by ring
    rw [this, hus, mul_one]; exact ht1
  · rintro ⟨hx0, hx1, hx2, hxs⟩
    set s : ℝ := x 0 / 3 + x 1 / 2 + x 2 / 2
    by_cases hs0 : s = 0
    · have h0 : x 0 = 0 := by dsimp [s] at hs0; linarith
      have h1 : x 1 = 0 := by dsimp [s] at hs0; linarith
      have h2 : x 2 = 0 := by dsimp [s] at hs0; linarith
      refine ⟨0, ⟨le_refl 0, zero_le_one⟩, p0, ?_, ?_⟩
      · simp only [p0_0, p0_1, p0_2]; norm_num
      · ext i; fin_cases i <;> simp [h0, h1, h2]
    · have hs_pos : 0 < s := lt_of_le_of_ne (by dsimp [s]; linarith) (Ne.symm hs0)
      refine ⟨s, ⟨hs_pos.le, hxs⟩, (1 / s) • x, ?_, ?_⟩
      · refine ⟨mul_nonneg (by positivity) hx0, mul_nonneg (by positivity) hx1,
          mul_nonneg (by positivity) hx2, ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul]
        have : 1 / s * x 0 / 3 + 1 / s * x 1 / 2 + 1 / s * x 2 / 2 = s / s := by dsimp [s]; ring
        rw [this, div_self hs_pos.ne']
      · ext i
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [hs_pos.ne']

private lemma newtonPolyhedron_fEx' :
    newtonPolyhedron fEx' = { u : Fin 3 → ℝ | 3 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 } := by
  set Q : Set (Fin 3 → ℝ) := { u : Fin 3 → ℝ | 3 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 }
  have hQ_eq : (⋃ α ∈ supp fEx', { u : Fin 3 → ℝ | ∀ i, (α i : ℝ) ≤ u i }) = Q := by
    ext u
    simp only [Set.mem_iUnion, supp_fEx', Set.mem_singleton_iff, exists_prop, exists_eq_left,
      Set.mem_setOf_eq, Q]
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [e0_0, e0_1, e0_2, Nat.cast_ofNat, Nat.cast_zero] at h0 h1 h2
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · simpa [e0_0] using h0
      · simpa [e0_1] using h1
      · simpa [e0_2] using h2
  have hQ_closed : IsClosed Q := by
    have h0 : IsClosed { u : Fin 3 → ℝ | 3 ≤ u 0 } :=
      isClosed_le continuous_const (continuous_apply 0)
    have h1 : IsClosed { u : Fin 3 → ℝ | 0 ≤ u 1 } :=
      isClosed_le continuous_const (continuous_apply 1)
    have h2 : IsClosed { u : Fin 3 → ℝ | 0 ≤ u 2 } :=
      isClosed_le continuous_const (continuous_apply 2)
    exact h0.inter (h1.inter h2)
  have hQ_convex : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.1, hy.1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2.1, hy.2.1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2.2, hy.2.2]
  unfold newtonPolyhedron
  rw [hQ_eq, hQ_convex.convexHull_eq, hQ_closed.closure_eq]

private lemma newtonDiagram_fEx' : newtonDiagram fEx' = {p0} := by
  apply Set.Subset.antisymm
  · rintro u hu
    simp only [newtonDiagram, Set.mem_iUnion] at hu
    rcases hu with ⟨v, hv_pos, hu_poly, hinf_ne, heq⟩
    rw [newtonPolyhedron_fEx'] at hu_poly
    have hp0 : p0 ∈ newtonPolyhedron fEx' := by
      rw [newtonPolyhedron_fEx']; simp only [Set.mem_setOf_eq, p0_0, p0_1, p0_2]; norm_num
    have hv0_ne : v 0 ≠ ⊤ := by
      intro hv0
      have htop : evalWeight v u = ⊤ := by
        unfold evalWeight
        rw [Fin.sum_univ_three, hv0]
        have h3 : ENNReal.ofReal (u 0) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (by linarith [hu_poly.1])).ne'
        rw [ENNReal.top_mul h3, top_add, top_add]
      exact hinf_ne (heq.symm.trans htop)
    have hinf_le : weightInf fEx' v ≤ 3 * v 0 := by
      calc weightInf fEx' v ≤ evalWeight v p0 := iInf₂_le _ hp0
        _ = 3 * v 0 := by
          unfold evalWeight
          rw [Fin.sum_univ_three]
          simp only [p0_0, p0_1, p0_2, ENNReal.ofReal_zero, mul_zero, add_zero]
          have : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
          rw [this, mul_comm]
    have hsum_le : v 0 * ENNReal.ofReal (u 0) + v 1 * ENNReal.ofReal (u 1) +
        v 2 * ENNReal.ofReal (u 2) ≤ 3 * v 0 := by
      have h1 : evalWeight v u ≤ 3 * v 0 := heq.trans_le hinf_le
      unfold evalWeight at h1
      rwa [Fin.sum_univ_three] at h1
    have h0_ge : 3 * v 0 ≤ v 0 * ENNReal.ofReal (u 0) := by
      have : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
      rw [mul_comm, ← this]
      gcongr
      exact hu_poly.1
    have h0_eq : v 0 * ENNReal.ofReal (u 0) = 3 * v 0 :=
      le_antisymm (le_trans (le_trans le_self_add le_self_add) hsum_le) h0_ge
    have hu0 : u 0 = 3 := by
      have h3 : (3 : ENNReal) * v 0 = v 0 * ENNReal.ofReal 3 := by
        have : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
        rw [this, mul_comm]
      rw [h3] at h0_eq
      have hcancel := (ENNReal.mul_right_inj (hv_pos 0).ne' hv0_ne).mp h0_eq
      exact (ENNReal.ofReal_eq_ofReal_iff (by linarith [hu_poly.1]) (by norm_num)).mp hcancel
    have h12_zero : v 1 * ENNReal.ofReal (u 1) + v 2 * ENNReal.ofReal (u 2) = 0 := by
      have h3v_ne : (3 : ENNReal) * v 0 ≠ ⊤ :=
        ENNReal.mul_ne_top (by norm_num) hv0_ne
      rw [h0_eq, add_assoc] at hsum_le
      have hsum_le' : 3 * v 0 + (v 1 * ENNReal.ofReal (u 1) + v 2 * ENNReal.ofReal (u 2)) ≤
          3 * v 0 + 0 := by simpa using hsum_le
      have := (ENNReal.add_le_add_iff_left h3v_ne).mp hsum_le'
      exact le_antisymm this zero_le
    have hu1 : u 1 = 0 := by
      have h1 : v 1 * ENNReal.ofReal (u 1) = 0 :=
        le_antisymm (le_trans le_self_add h12_zero.le) zero_le
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h (hv_pos 1).ne'
      · exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) hu_poly.2.1
    have hu2 : u 2 = 0 := by
      have h2 : v 2 * ENNReal.ofReal (u 2) = 0 :=
        le_antisymm (le_trans le_add_self h12_zero.le) zero_le
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h (hv_pos 2).ne'
      · exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) hu_poly.2.2
    simp only [Set.mem_singleton_iff]
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl
    · rw [hu0, p0_0]
    · rw [hu1, p0_1]
    · rw [hu2, p0_2]
  · intro u hu
    rw [Set.mem_singleton_iff] at hu; subst hu
    simp only [newtonDiagram, Set.mem_iUnion]
    let v : Fin 3 → ENNReal := fun _ => 1
    have hp : p0 ∈ newtonPolyhedron fEx' := by
      rw [newtonPolyhedron_fEx']; simp only [Set.mem_setOf_eq, p0_0, p0_1, p0_2]; norm_num
    have hev_p0 : evalWeight v p0 = 3 := by
      unfold evalWeight
      rw [Fin.sum_univ_three]
      simp [v, p0_0, p0_1, p0_2]
    have hinf : weightInf fEx' v = 3 := by
      apply le_antisymm
      · calc weightInf fEx' v ≤ evalWeight v p0 := iInf₂_le _ hp
          _ = 3 := hev_p0
      · refine le_iInf₂ fun x hx => ?_
        rw [newtonPolyhedron_fEx'] at hx
        calc (3 : ENNReal) = ENNReal.ofReal 3 := by norm_num
          _ ≤ ENNReal.ofReal (x 0) := ENNReal.ofReal_le_ofReal hx.1
          _ ≤ evalWeight v x := by
            unfold evalWeight
            rw [Fin.sum_univ_three]
            simp only [v, one_mul]
            exact le_trans le_self_add le_self_add
    refine ⟨v, fun _ => zero_lt_one, hp, ?_, ?_⟩
    · rw [hinf]; exact ENNReal.coe_ne_top
    · rw [hinf, hev_p0]

private lemma underDiagram_fEx' :
    underDiagram fEx' = { x : Fin 3 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 3 ∧ x 1 = 0 ∧ x 2 = 0 } := by
  ext x
  simp only [underDiagram, newtonDiagram_fEx', Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, u, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, p0_0]; linarith
    · simp only [Pi.smul_apply, smul_eq_mul, p0_0]; linarith
    · simp only [Pi.smul_apply, smul_eq_mul, p0_1, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, p0_2, mul_zero]
  · rintro ⟨h0, h3, h1, h2⟩
    refine ⟨x 0 / 3, ⟨by linarith, by linarith⟩, p0, rfl, ?_⟩
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl
    · simp only [Pi.smul_apply, smul_eq_mul, p0_0]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, p0_1, mul_zero, h1]
    · simp only [Pi.smul_apply, smul_eq_mul, p0_2, mul_zero, h2]

private lemma isNewtonNondegenerate_fEx : IsNewtonNondegenerate fEx := by
  intro v hv_pos ⟨u, hu⟩ z hz
  have hu_diag : u ∈ G_f := by
    rw [← newtonDiagram_fEx]
    exact Set.mem_iUnion₂.mpr ⟨v, hv_pos, hu⟩
  have hv_mem : (fun j => (e0 j : ℝ)) ∈ compactFace fEx v ∨
      (fun j => (e1 j : ℝ)) ∈ compactFace fEx v ∨
      (fun j => (e2 j : ℝ)) ∈ compactFace fEx v := by
    have h0P : (fun j => (e0 j : ℝ)) ∈ newtonPolyhedron fEx := by
      rw [newtonPolyhedron_fEx]
      simp only [P_f, Set.mem_setOf_eq, e0_0, e0_1, e0_2, Nat.cast_ofNat, Nat.cast_zero]
      norm_num
    have h1P : (fun j => (e1 j : ℝ)) ∈ newtonPolyhedron fEx := by
      rw [newtonPolyhedron_fEx]
      simp only [P_f, Set.mem_setOf_eq, e1_0, e1_1, e1_2, Nat.cast_ofNat, Nat.cast_zero]
      norm_num
    have h2P : (fun j => (e2 j : ℝ)) ∈ newtonPolyhedron fEx := by
      rw [newtonPolyhedron_fEx]
      simp only [P_f, Set.mem_setOf_eq, e2_0, e2_1, e2_2, Nat.cast_ofNat, Nat.cast_zero]
      norm_num
    have hle0 : weightInf fEx v ≤ evalWeight v (fun j => (e0 j : ℝ)) := iInf₂_le _ h0P
    have hle1 : weightInf fEx v ≤ evalWeight v (fun j => (e1 j : ℝ)) := iInf₂_le _ h1P
    have hle2 : weightInf fEx v ≤ evalWeight v (fun j => (e2 j : ℝ)) := iInf₂_le _ h2P
    by_contra hnone
    push_neg at hnone
    have hlt0 : weightInf fEx v < evalWeight v (fun j => (e0 j : ℝ)) :=
      lt_of_le_of_ne hle0 fun h => hnone.1 ⟨h0P, hu.2.1, h.symm⟩
    have hlt1 : weightInf fEx v < evalWeight v (fun j => (e1 j : ℝ)) :=
      lt_of_le_of_ne hle1 fun h => hnone.2.1 ⟨h1P, hu.2.1, h.symm⟩
    have hlt2 : weightInf fEx v < evalWeight v (fun j => (e2 j : ℝ)) :=
      lt_of_le_of_ne hle2 fun h => hnone.2.2 ⟨h2P, hu.2.1, h.symm⟩
    have heval0 : evalWeight v (fun j => (e0 j : ℝ)) = ENNReal.ofReal 3 * v 0 := by
      unfold evalWeight; rw [Fin.sum_univ_three]
      simp [e0_0, e0_1, e0_2, mul_comm]
    have heval1 : evalWeight v (fun j => (e1 j : ℝ)) = ENNReal.ofReal 2 * v 1 := by
      unfold evalWeight; rw [Fin.sum_univ_three]
      simp [e1_0, e1_1, e1_2, mul_comm]
    have heval2 : evalWeight v (fun j => (e2 j : ℝ)) = ENNReal.ofReal 2 * v 2 := by
      unfold evalWeight; rw [Fin.sum_univ_three]
      simp [e2_0, e2_1, e2_2, mul_comm]
    have hu_sum : evalWeight v u =
        ENNReal.ofReal (u 0 / 3) * evalWeight v (fun j => (e0 j : ℝ)) +
        ENNReal.ofReal (u 1 / 2) * evalWeight v (fun j => (e1 j : ℝ)) +
        ENNReal.ofReal (u 2 / 2) * evalWeight v (fun j => (e2 j : ℝ)) := by
      rw [heval0, heval1, heval2]
      unfold evalWeight
      rw [Fin.sum_univ_three]
      have h0 : ENNReal.ofReal (u 0 / 3) * (ENNReal.ofReal 3 * v 0) = v 0 * ENNReal.ofReal (u 0) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith [hu_diag.1]),
          show u 0 / 3 * 3 = u 0 by ring, mul_comm]
      have h1 : ENNReal.ofReal (u 1 / 2) * (ENNReal.ofReal 2 * v 1) = v 1 * ENNReal.ofReal (u 1) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith [hu_diag.2.1]),
          show u 1 / 2 * 2 = u 1 by ring, mul_comm]
      have h2 : ENNReal.ofReal (u 2 / 2) * (ENNReal.ofReal 2 * v 2) = v 2 * ENNReal.ofReal (u 2) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith [hu_diag.2.2.1]),
          show u 2 / 2 * 2 = u 2 by ring, mul_comm]
      rw [h0, h1, h2]
    have hcoeff_sum : ENNReal.ofReal (u 0 / 3) + ENNReal.ofReal (u 1 / 2) +
        ENNReal.ofReal (u 2 / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith [hu_diag.1]) (by linarith [hu_diag.2.1]),
        ← ENNReal.ofReal_add (by linarith [hu_diag.1, hu_diag.2.1]) (by linarith [hu_diag.2.2.1]),
        hu_diag.2.2.2, ENNReal.ofReal_one]
    have hgt : weightInf fEx v < evalWeight v u := by
      rw [hu_sum]
      have hw_sum : weightInf fEx v =
          ENNReal.ofReal (u 0 / 3) * weightInf fEx v +
          ENNReal.ofReal (u 1 / 2) * weightInf fEx v +
          ENNReal.ofReal (u 2 / 2) * weightInf fEx v := by
        rw [← add_mul, ← add_mul, hcoeff_sum, one_mul]
      rw [hw_sum]
      have hpos : 0 < u 0 / 3 ∨ 0 < u 1 / 2 ∨ 0 < u 2 / 2 := by
        by_contra hall; push_neg at hall; linarith [hu_diag.2.2.2]
      have ha0 : ENNReal.ofReal (u 0 / 3) * weightInf fEx v ≤
          ENNReal.ofReal (u 0 / 3) * evalWeight v (fun j => (e0 j : ℝ)) := by gcongr
      have ha1 : ENNReal.ofReal (u 1 / 2) * weightInf fEx v ≤
          ENNReal.ofReal (u 1 / 2) * evalWeight v (fun j => (e1 j : ℝ)) := by gcongr
      have ha2 : ENNReal.ofReal (u 2 / 2) * weightInf fEx v ≤
          ENNReal.ofReal (u 2 / 2) * evalWeight v (fun j => (e2 j : ℝ)) := by gcongr
      have hne0 : ENNReal.ofReal (u 0 / 3) * weightInf fEx v ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.2.1
      have hne1 : ENNReal.ofReal (u 1 / 2) * weightInf fEx v ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.2.1
      have hne2 : ENNReal.ofReal (u 2 / 2) * weightInf fEx v ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.2.1
      rcases hpos with hp | hp | hp
      · have hs0 : ENNReal.ofReal (u 0 / 3) * weightInf fEx v <
            ENNReal.ofReal (u 0 / 3) * evalWeight v (fun j => (e0 j : ℝ)) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hlt0
        exact ENNReal.add_lt_add_of_lt_of_le hne2
          (ENNReal.add_lt_add_of_lt_of_le hne1 hs0 ha1) ha2
      · have hs1 : ENNReal.ofReal (u 1 / 2) * weightInf fEx v <
            ENNReal.ofReal (u 1 / 2) * evalWeight v (fun j => (e1 j : ℝ)) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hlt1
        exact ENNReal.add_lt_add_of_lt_of_le hne2
          (ENNReal.add_lt_add_of_le_of_lt hne0 ha0 hs1) ha2
      · have hs2 : ENNReal.ofReal (u 2 / 2) * weightInf fEx v <
            ENNReal.ofReal (u 2 / 2) * evalWeight v (fun j => (e2 j : ℝ)) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hlt2
        exact ENNReal.add_lt_add_of_le_of_lt (ENNReal.add_ne_top.mpr ⟨hne0, hne1⟩)
          (add_le_add ha0 ha1) hs2
    exact hgt.ne' hu.2.2
  rcases hv_mem with h0 | h1 | h2
  · refine ⟨0, ?_⟩
    have hts : facePartial fEx v 0 z = 3 * z 0 ^ 2 := by
      unfold facePartial
      rw [tsum_eq_single e0]
      · rw [if_pos h0, Fin.prod_univ_three]
        simp [fEx, e0_0, e0_1, e0_2]
      · intro α hα
        by_cases hα1 : α = e1
        · subst hα1; simp [e1_0]
        · by_cases hα2 : α = e2
          · subst hα2; simp [e2_0]
          · simp [fEx, hα, hα1, hα2]
    rw [hts]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (hz 0))
  · refine ⟨1, ?_⟩
    have hts : facePartial fEx v 1 z = 2 * z 1 := by
      unfold facePartial
      rw [tsum_eq_single e1]
      · rw [if_pos h1, Fin.prod_univ_three]
        simp [fEx, e1_0, e1_1, e1_2]
      · intro α hα
        by_cases hα0 : α = e0
        · subst hα0; simp [e0_1]
        · by_cases hα2 : α = e2
          · subst hα2; simp [e2_1]
          · simp [fEx, hα0, hα, hα2]
    rw [hts]
    exact mul_ne_zero (by norm_num) (hz 1)
  · refine ⟨2, ?_⟩
    have hts : facePartial fEx v 2 z = 2 * z 2 := by
      unfold facePartial
      rw [tsum_eq_single e2]
      · rw [if_pos h2, Fin.prod_univ_three]
        simp [fEx, e2_0, e2_1, e2_2]
      · intro α hα
        by_cases hα0 : α = e0
        · subst hα0; simp [e0_2]
        · by_cases hα1 : α = e1
          · subst hα1; simp [e1_2]
          · simp [fEx, hα0, hα1, hα]
    rw [hts]
    exact mul_ne_zero (by norm_num) (hz 2)

private lemma isNewtonNondegenerate_fEx' : IsNewtonNondegenerate fEx' := by
  intro v hv_pos ⟨u, hu⟩ z hz
  have hu_eq : u = p0 := by
    have : u ∈ newtonDiagram fEx' := Set.mem_iUnion₂.mpr ⟨v, hv_pos, hu⟩
    rw [newtonDiagram_fEx', Set.mem_singleton_iff] at this
    exact this
  have h0 : (fun j => (e0 j : ℝ)) ∈ compactFace fEx' v := by
    convert hu using 1
    rw [hu_eq]; ext i; fin_cases i
    · simp [e0_0, p0_0]
    · simp [e0_1, p0_1]
    · simp [e0_2, p0_2]
  refine ⟨0, ?_⟩
  have hts : facePartial fEx' v 0 z = 3 * z 0 ^ 2 := by
    unfold facePartial
    rw [tsum_eq_single e0]
    · rw [if_pos h0, Fin.prod_univ_three]
      simp [fEx', e0_0, e0_1, e0_2]
    · intro α hα; simp [fEx', hα]
  rw [hts]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (hz 0))

private lemma hasFDerivAt_coord_sq (i : Fin 3) (z : Fin 3 → ℂ) :
    HasFDerivAt (fun w : Fin 3 → ℂ => w i ^ 2)
      ((2 * z i) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) z := by
  have hp : HasFDerivAt (fun w : Fin 3 → ℂ => w i)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt
  have hmul := hp.mul hp
  have hfn : (fun w : Fin 3 → ℂ => w i ^ 2) = (fun w : Fin 3 → ℂ => w i * w i) := by
    funext w; ring
  rw [hfn]
  refine hmul.congr_fderiv ?_
  ext v; simp; ring

private lemma hasFDerivAt_coord_cube (i : Fin 3) (z : Fin 3 → ℂ) :
    HasFDerivAt (fun w : Fin 3 → ℂ => w i ^ 3)
      ((3 * z i ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) z := by
  have hp : HasFDerivAt (fun w : Fin 3 → ℂ => w i)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt
  have hmul := (hasFDerivAt_coord_sq i z).mul hp
  have hfn : (fun w : Fin 3 → ℂ => w i ^ 3) = (fun w : Fin 3 → ℂ => w i ^ 2 * w i) := by
    funext w; ring
  rw [hfn]
  refine hmul.congr_fderiv ?_
  ext v; simp; ring

private lemma hasFDerivAt_fEx (z : Fin 3 → ℂ) :
    HasFDerivAt fEx.fn
      ((3 * z 0 ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (0 : Fin 3) +
       (2 * z 1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (1 : Fin 3) +
       (2 * z 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (2 : Fin 3)) z :=
  ((hasFDerivAt_coord_cube 0 z).add (hasFDerivAt_coord_sq 1 z)).add (hasFDerivAt_coord_sq 2 z)

private lemma hasIsolatedSingularity_fEx : HasIsolatedSingularityAtZero fEx := by
  refine ⟨by simp [fEx], ?_, 1, zero_lt_one, ?_⟩
  · rw [(hasFDerivAt_fEx 0).fderiv]
    ext h; simp
  · intro z _ hne hfd
    rw [(hasFDerivAt_fEx z).fderiv] at hfd
    apply hne
    ext i
    have hi := congrArg (fun L => L (Pi.single i 1)) hfd
    fin_cases i
    · simp [Pi.single_eq_same, Pi.single_eq_of_ne] at hi
      exact hi
    · simp [Pi.single_eq_same, Pi.single_eq_of_ne] at hi
      exact hi
    · simp [Pi.single_eq_same, Pi.single_eq_of_ne] at hi
      exact hi

private lemma hasFDerivAt_fEx' (z : Fin 3 → ℂ) :
    HasFDerivAt fEx'.fn
      ((3 * z 0 ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (0 : Fin 3)) z :=
  hasFDerivAt_coord_cube 0 z

private lemma not_hasIsolatedSingularity_fEx' : ¬ HasIsolatedSingularityAtZero fEx' := by
  rintro ⟨_, _, r, hr, huniq⟩
  let z : Fin 3 → ℂ := ![0, ((r / 2 : ℝ) : ℂ), 0]
  have hz0 : z 0 = 0 := rfl
  have hz1 : z 1 = ((r / 2 : ℝ) : ℂ) := rfl
  have hz2 : z 2 = 0 := rfl
  have hnorm : ∀ i, ‖z i‖ < r := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl
    · simpa [hz0] using hr
    · rw [hz1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    · simpa [hz2] using hr
  have hne : z ≠ 0 := by
    intro h
    have h1 : z 1 = 0 := congrFun h 1
    rw [hz1, Complex.ofReal_eq_zero] at h1
    linarith
  have hfd : fderiv ℂ fEx'.fn z = 0 := by
    rw [(hasFDerivAt_fEx' z).fderiv, hz0]
    ext v; simp
  exact huniq z hnorm hne hfd

-- Volume computations for the 8 coordinate subspaces of R^3.

private lemma vol_empty (S : Set (Fin 3 → ℝ)) (h0 : (0 : Fin 3 → ℝ) ∈ S) :
    (volume (coordEmbed (∅ : Finset (Fin 3)) ⁻¹' S)).toReal = 1 := by
  have hpre : coordEmbed (∅ : Finset (Fin 3)) ⁻¹' S = Set.univ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    convert h0
    ext i; simp [coordEmbed]
  rw [hpre]
  have huniv : (Set.univ : Set (↥(∅ : Finset (Fin 3)) → ℝ)) =
      Set.univ.pi (fun _ : ↥(∅ : Finset (Fin 3)) => Set.univ) := by
    ext y; simp
  have : (volume (Set.univ : Set (↥(∅ : Finset (Fin 3)) → ℝ))) = 1 := by
    rw [huniv, MeasureTheory.volume_pi_pi]
    simp
  rw [this]; simp

private lemma vol_singleton (a : Fin 3) {L : ℝ} (hL : 0 ≤ L) (S : Set (Fin 3 → ℝ))
    (hS : ∀ y : ({a} : Finset (Fin 3)) → ℝ,
      coordEmbed {a} y ∈ S ↔ y ⟨a, Finset.mem_singleton_self a⟩ ∈ Set.Icc 0 L) :
    (volume (coordEmbed ({a} : Finset (Fin 3)) ⁻¹' S)).toReal = L := by
  have hpre : coordEmbed ({a} : Finset (Fin 3)) ⁻¹' S =
      Set.univ.pi (fun _ : ↥({a} : Finset (Fin 3)) => Set.Icc (0 : ℝ) L) := by
    ext y
    simp only [Set.mem_preimage, hS, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h ⟨j, hj⟩
      have hja : j = a := Finset.mem_singleton.mp hj
      subst hja; exact h
    · intro h; exact h ⟨a, Finset.mem_singleton_self a⟩
  rw [hpre, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc, ENNReal.toReal_ofReal hL]

private lemma vol_zero_of_eq_zero {J : Finset (Fin 3)} {i0 : Fin 3} (hi0 : i0 ∈ J)
    (S : Set (Fin 3 → ℝ)) (hS : ∀ y, coordEmbed J y ∈ S → y ⟨i0, hi0⟩ = 0) :
    (volume (coordEmbed J ⁻¹' S)).toReal = 0 := by
  have hsub : coordEmbed J ⁻¹' S ⊆
      Set.univ.pi (fun j : ↥J => if j = ⟨i0, hi0⟩ then ({0} : Set ℝ) else Set.univ) := by
    intro y hy j _
    by_cases hj : j = ⟨i0, hi0⟩
    · subst hj; simpa using hS y hy
    · simp [hj]
  have hvol0 : volume (Set.univ.pi (fun j : ↥J =>
      if j = ⟨i0, hi0⟩ then ({0} : Set ℝ) else Set.univ)) = 0 := by
    rw [MeasureTheory.volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨i0, hi0⟩) (by simp)
  have h0 : volume (coordEmbed J ⁻¹' S) = 0 :=
    measure_mono_null hsub hvol0
  rw [h0]; simp

private lemma vol_triangle_2d {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume { p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 / a + p.2 / b ≤ 1 } =
      ENNReal.ofReal (a * b / 2) := by
  set T : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 / a + p.2 / b ≤ 1 }
  have hmeas : MeasurableSet T := by
    have h1 : MeasurableSet { p : ℝ × ℝ | 0 ≤ p.1 } :=
      measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet { p : ℝ × ℝ | 0 ≤ p.2 } :=
      measurableSet_le measurable_const measurable_snd
    have h3 : MeasurableSet { p : ℝ × ℝ | p.1 / a + p.2 / b ≤ 1 } :=
      measurableSet_le ((measurable_fst.div_const a).add (measurable_snd.div_const b)) measurable_const
    exact h1.inter (h2.inter h3)
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
      if x ∈ Set.Icc (0 : ℝ) a then ENNReal.ofReal (b * (1 - x / a)) else 0 := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) a
    · rw [if_pos hx]
      have hset : Prod.mk x ⁻¹' T = Set.Icc (0 : ℝ) (b * (1 - x / a)) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_setOf_eq, T, Set.mem_Icc]
        constructor
        · rintro ⟨_, hy0, hxy⟩
          refine ⟨hy0, ?_⟩
          have : y / b ≤ 1 - x / a := by linarith
          rwa [div_le_iff₀ hb, mul_comm] at this
        · rintro ⟨hy0, hyu⟩
          refine ⟨hx.1, hy0, ?_⟩
          have : y / b ≤ 1 - x / a := by rwa [div_le_iff₀ hb, mul_comm]
          linarith
      rw [hset, Real.volume_Icc, sub_zero]
    · rw [if_neg hx]
      have hemp : Prod.mk x ⁻¹' T = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_setOf_eq, T, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx0, hy0, hxy⟩
        apply hx
        refine ⟨hx0, ?_⟩
        have h1 : x / a ≤ 1 := by
          have : 0 ≤ y / b := div_nonneg hy0 hb.le
          linarith
        rwa [div_le_one ha] at h1
      rw [hemp, measure_empty]
  simp_rw [hslice]
  have hint : ∫⁻ x : ℝ, (if x ∈ Set.Icc (0 : ℝ) a then ENNReal.ofReal (b * (1 - x / a)) else 0) =
      ∫⁻ x in Set.Icc (0 : ℝ) a, ENNReal.ofReal (b * (1 - x / a)) := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) a <;> simp [hx]
  rw [hint, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.le]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt (fun t => b * (t - t ^ 2 / (2 * a))) (b * (1 - x / a)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => t - t ^ 2 / (2 * a)) (1 - x / a) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * a)) (x / a) x := by
          have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (1 * x + x * 1) x := by
            have hfn : (fun t : ℝ => t ^ 2) = (fun t : ℝ => t * t) := by funext t; ring
            rw [hfn]
            exact (hasDerivAt_id x).mul (hasDerivAt_id x)
          have hdiv := hsq.div_const (2 * a)
          have heq : (1 * x + x * 1) / (2 * a) = x / a := by field_simp [ha.ne']; ring
          rwa [heq] at hdiv
        exact (hasDerivAt_id x).sub hp
      exact h1.const_mul b
    have hint' : IntervalIntegrable (fun t => b * (1 - t / a)) volume 0 a :=
      (continuous_const.mul (continuous_const.sub (continuous_id.div_const a))).intervalIntegrable 0 a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint']
    field_simp [ha.ne']; ring
  · exact ((continuous_const.mul (continuous_const.sub (continuous_id.div_const a))).continuousOn).integrableOn_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun x hx =>
      mul_nonneg hb.le (sub_nonneg.mpr ((div_le_one ha).mpr hx.2)))

private lemma vol_pair_U_f {i j : Fin 3} (hij : i ≠ j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hchar : ∀ y : ({i, j} : Finset (Fin 3)) → ℝ,
      coordEmbed {i, j} y ∈ U_f ↔
        0 ≤ y ⟨i, Finset.mem_insert_self i {j}⟩ ∧
        0 ≤ y ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ ∧
        y ⟨i, Finset.mem_insert_self i {j}⟩ / a +
        y ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ / b ≤ 1) :
    (volume (coordEmbed ({i, j} : Finset (Fin 3)) ⁻¹' U_f)).toReal = a * b / 2 := by
  let e : (↥({i, j} : Finset (Fin 3)) → ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun y => (y ⟨i, Finset.mem_insert_self i {j}⟩,
        y ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
      invFun := fun p k => if k.1 = i then p.1 else p.2
      left_inv := by
        intro y; ext ⟨k, hk⟩
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · simp
        · have hkj : k = j := Finset.mem_singleton.mp hk'
          subst hkj; simp [hij.symm]
      right_inv := by
        intro ⟨x, y⟩; ext <;> simp [hij.symm]
      measurable_toFun := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      measurable_invFun := by
        refine measurable_pi_lambda _ fun ⟨k, hk⟩ => ?_
        by_cases hki : k = i
        · simp [hki, measurable_fst]
        · simp [hki, measurable_snd] }
  have hmp : MeasurePreserving e volume volume := by
    have h1 := MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
    let σ : Fin 2 ≃ ↥({i, j} : Finset (Fin 3)) :=
      { toFun := ![⟨i, Finset.mem_insert_self i {j}⟩,
                   ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩]
        invFun := fun k => if k.1 = i then 0 else 1
        left_inv := by intro k; fin_cases k <;> simp [hij.symm]
        right_inv := by
          intro ⟨k, hk⟩
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · simp
          · have hkj : k = j := Finset.mem_singleton.mp hk'
            subst hkj; simp [hij.symm] }
    have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm) volume volume :=
      MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
    have hcomp : (e : (↥({i, j} : Finset (Fin 3)) → ℝ) → ℝ × ℝ) =
        (MeasurableEquiv.piFinTwo (fun _ => ℝ)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm) := by
      ext y <;> simp [e, σ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hcomp]
    exact h1.comp h2
  have hpre : coordEmbed ({i, j} : Finset (Fin 3)) ⁻¹' U_f =
      e ⁻¹' { p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 / a + p.2 / b ≤ 1 } := by
    ext y; simpa [e] using hchar y
  rw [hpre, hmp.measure_preimage (by
    have h1 : MeasurableSet { p : ℝ × ℝ | 0 ≤ p.1 } :=
      measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet { p : ℝ × ℝ | 0 ≤ p.2 } :=
      measurableSet_le measurable_const measurable_snd
    have h3 : MeasurableSet { p : ℝ × ℝ | p.1 / a + p.2 / b ≤ 1 } :=
      measurableSet_le ((measurable_fst.div_const a).add (measurable_snd.div_const b)) measurable_const
    exact (h1.inter (h2.inter h3)).nullMeasurableSet), vol_triangle_2d ha hb,
    ENNReal.toReal_ofReal (by positivity)]

private lemma vol_simplex_3d :
    volume { p : ℝ × (ℝ × ℝ) |
      0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 / 3 + p.2.1 / 2 + p.2.2 / 2 ≤ 1 } =
      ENNReal.ofReal 2 := by
  set S3 : Set (ℝ × (ℝ × ℝ)) :=
    { p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 / 3 + p.2.1 / 2 + p.2.2 / 2 ≤ 1 }
  have hmeas : MeasurableSet S3 := by
    have h1 : MeasurableSet { p : ℝ × (ℝ × ℝ) | 0 ≤ p.1 } :=
      measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet { p : ℝ × (ℝ × ℝ) | 0 ≤ p.2.1 } :=
      measurableSet_le measurable_const (measurable_fst.comp measurable_snd)
    have h3 : MeasurableSet { p : ℝ × (ℝ × ℝ) | 0 ≤ p.2.2 } :=
      measurableSet_le measurable_const (measurable_snd.comp measurable_snd)
    have h4 : MeasurableSet { p : ℝ × (ℝ × ℝ) | p.1 / 3 + p.2.1 / 2 + p.2.2 / 2 ≤ 1 } :=
      measurableSet_le
        (((measurable_fst.div_const 3).add ((measurable_fst.comp measurable_snd).div_const 2)).add
          ((measurable_snd.comp measurable_snd).div_const 2))
        measurable_const
    exact h1.inter (h2.inter (h3.inter h4))
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S3) =
      if x ∈ Set.Icc (0 : ℝ) 3 then ENNReal.ofReal (2 * (1 - x / 3) ^ 2) else 0 := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 3
    · rw [if_pos hx]
      by_cases hx3 : x = 3
      · subst hx3
        have hsub : Prod.mk (3 : ℝ) ⁻¹' S3 ⊆ {(0, 0)} := by
          rintro ⟨y, z⟩ ⟨_, hy, hz, hsum⟩
          have hy0 : y = 0 := by linarith
          have hz0 : z = 0 := by linarith
          simp [hy0, hz0]
        have h0 : volume (Prod.mk (3 : ℝ) ⁻¹' S3) = 0 :=
          measure_mono_null hsub (by simp)
        rw [h0]; norm_num
      · have hpos : 0 < 1 - x / 3 := by
          have : x < 3 := lt_of_le_of_ne hx.2 hx3
          linarith
        have hset : Prod.mk x ⁻¹' S3 =
            { q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
              q.1 / (2 * (1 - x / 3)) + q.2 / (2 * (1 - x / 3)) ≤ 1 } := by
          ext ⟨y, z⟩
          simp only [Set.mem_preimage, Set.mem_setOf_eq, S3]
          have hdiv_eq : y / (2 * (1 - x / 3)) + z / (2 * (1 - x / 3)) =
              (y / 2 + z / 2) / (1 - x / 3) := by
            field_simp [hpos.ne']
          constructor
          · rintro ⟨_, hy, hz, hsum⟩
            refine ⟨hy, hz, ?_⟩
            rw [hdiv_eq, div_le_one hpos]
            linarith
          · rintro ⟨hy, hz, hsum⟩
            refine ⟨hx.1, hy, hz, ?_⟩
            rw [hdiv_eq, div_le_one hpos] at hsum
            linarith
        rw [hset, vol_triangle_2d (by positivity) (by positivity)]
        congr 1; ring
    · rw [if_neg hx]
      have hemp : Prod.mk x ⁻¹' S3 = ∅ := by
        ext ⟨y, z⟩
        simp only [Set.mem_preimage, Set.mem_setOf_eq, S3, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx0, hy0, hz0, hsum⟩
        exact hx ⟨hx0, by linarith⟩
      rw [hemp, measure_empty]
  simp_rw [hslice]
  have hint : ∫⁻ x : ℝ, (if x ∈ Set.Icc (0 : ℝ) 3 then ENNReal.ofReal (2 * (1 - x / 3) ^ 2) else 0) =
      ∫⁻ x in Set.Icc (0 : ℝ) 3, ENNReal.ofReal (2 * (1 - x / 3) ^ 2) := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 3 <;> simp [hx]
  rw [hint, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 3,
        HasDerivAt (fun t => -2 * (1 - t / 3) ^ 3) (2 * (1 - x / 3) ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t / 3) (0 - 1 / 3) x :=
        (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const (3 : ℝ))
      have h2 := ((h1.mul h1).mul h1).const_mul (-2 : ℝ)
      have hfn : (fun t : ℝ => -2 * (1 - t / 3) ^ 3) =
          (fun t : ℝ => -2 * ((1 - t / 3) * (1 - t / 3) * (1 - t / 3))) := by
        funext t; ring
      have hdeq : -2 * (((0 - 1 / 3) * (1 - x / 3) + (1 - x / 3) * (0 - 1 / 3)) * (1 - x / 3) +
          (1 - x / 3) * (1 - x / 3) * (0 - 1 / 3)) = 2 * (1 - x / 3) ^ 2 := by ring
      rw [hfn, ← hdeq]
      exact h2
    have hint' : IntervalIntegrable (fun t : ℝ => 2 * (1 - t / 3) ^ 2) volume 0 3 :=
      (continuous_const.mul ((continuous_const.sub (continuous_id.div_const 3)).pow 2)).intervalIntegrable 0 3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint']
    norm_num
  · exact ((continuous_const.mul ((continuous_const.sub (continuous_id.div_const 3)).pow 2)).continuousOn).integrableOn_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun x _ => by positivity)

private lemma vol_univ_U_f :
    (volume (coordEmbed (Finset.univ : Finset (Fin 3)) ⁻¹' U_f)).toReal = 2 := by
  let τ : ↥(Finset.univ : Finset (Fin 3)) ≃ Fin 3 :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  let e1 : (↥(Finset.univ : Finset (Fin 3)) → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) τ
  let e2 : (Fin 3 → ℝ) ≃ᵐ (ℝ × (Fin 2 → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e3 : (ℝ × (Fin 2 → ℝ)) ≃ᵐ (ℝ × (ℝ × ℝ)) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))
  let e : (↥(Finset.univ : Finset (Fin 3)) → ℝ) ≃ᵐ (ℝ × (ℝ × ℝ)) :=
    e1.trans (e2.trans e3)
  have hmp1 : MeasurePreserving e1 volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) τ
  have hmp2 : MeasurePreserving e2 volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hmp3 : MeasurePreserving e3 volume volume :=
    (MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))
  have hmp : MeasurePreserving e volume volume := hmp3.comp (hmp2.comp hmp1)
  have he1_eval : ∀ y (i : Fin 3), e1 y i = y ⟨i, Finset.mem_univ i⟩ := fun y i =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 => ℝ) τ y ⟨i, Finset.mem_univ i⟩
  have he_val : ∀ y, e y =
      (y ⟨0, Finset.mem_univ 0⟩, (y ⟨1, Finset.mem_univ 1⟩, y ⟨2, Finset.mem_univ 2⟩)) := by
    intro y
    change (e1 y 0, (Fin.tail (e1 y) 0, Fin.tail (e1 y) 1)) = _
    simp [Fin.tail, he1_eval]
  have hpre : coordEmbed (Finset.univ : Finset (Fin 3)) ⁻¹' U_f =
      e ⁻¹' { p : ℝ × (ℝ × ℝ) |
        0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 / 3 + p.2.1 / 2 + p.2.2 / 2 ≤ 1 } := by
    ext y
    simp only [Set.mem_preimage, Set.mem_setOf_eq, he_val, coordEmbed, U_f, Finset.mem_univ, ↓reduceDIte]
  rw [hpre, hmp.measure_preimage (by
    have h1 : MeasurableSet { p : ℝ × (ℝ × ℝ) | 0 ≤ p.1 } :=
      measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet { p : ℝ × (ℝ × ℝ) | 0 ≤ p.2.1 } :=
      measurableSet_le measurable_const (measurable_fst.comp measurable_snd)
    have h3 : MeasurableSet { p : ℝ × (ℝ × ℝ) | 0 ≤ p.2.2 } :=
      measurableSet_le measurable_const (measurable_snd.comp measurable_snd)
    have h4 : MeasurableSet { p : ℝ × (ℝ × ℝ) | p.1 / 3 + p.2.1 / 2 + p.2.2 / 2 ≤ 1 } :=
      measurableSet_le
        (((measurable_fst.div_const 3).add ((measurable_fst.comp measurable_snd).div_const 2)).add
          ((measurable_snd.comp measurable_snd).div_const 2))
        measurable_const
    exact (h1.inter (h2.inter (h3.inter h4))).nullMeasurableSet), vol_simplex_3d,
    ENNReal.toReal_ofReal (by norm_num)]

private lemma finset_fin3_univ :
    (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, Finset.univ} := by
  decide

private lemma newtonNumber_fEx : newtonNumber (underDiagram fEx) = 2 := by
  rw [underDiagram_fEx]
  unfold newtonNumber
  rw [finset_fin3_univ]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have h00 : (volume (coordEmbed (∅ : Finset (Fin 3)) ⁻¹' U_f)).toReal = 1 :=
    vol_empty U_f (by norm_num [U_f])
  have h10 : (volume (coordEmbed ({0} : Finset (Fin 3)) ⁻¹' U_f)).toReal = 3 := by
    apply vol_singleton 0 (by norm_num) U_f
    intro y; simp [coordEmbed, U_f]; intro _; constructor <;> intro h <;> linarith
  have h11 : (volume (coordEmbed ({1} : Finset (Fin 3)) ⁻¹' U_f)).toReal = 2 := by
    apply vol_singleton 1 (by norm_num) U_f
    intro y; simp [coordEmbed, U_f]; intro _; constructor <;> intro h <;> linarith
  have h12 : (volume (coordEmbed ({2} : Finset (Fin 3)) ⁻¹' U_f)).toReal = 2 := by
    apply vol_singleton 2 (by norm_num) U_f
    intro y; simp [coordEmbed, U_f]; intro _; constructor <;> intro h <;> linarith
  have h201 : (volume (coordEmbed ({0, 1} : Finset (Fin 3)) ⁻¹' U_f)).toReal = 3 := by
    have := vol_pair_U_f (i := 0) (j := 1) (by decide) (a := 3) (b := 2) (by norm_num) (by norm_num)
      (by intro y; simp [coordEmbed, U_f])
    linarith
  have h202 : (volume (coordEmbed ({0, 2} : Finset (Fin 3)) ⁻¹' U_f)).toReal = 3 := by
    have := vol_pair_U_f (i := 0) (j := 2) (by decide) (a := 3) (b := 2) (by norm_num) (by norm_num)
      (by intro y; simp [coordEmbed, U_f])
    linarith
  have h212 : (volume (coordEmbed ({1, 2} : Finset (Fin 3)) ⁻¹' U_f)).toReal = 2 := by
    have := vol_pair_U_f (i := 1) (j := 2) (by decide) (a := 2) (b := 2) (by norm_num) (by norm_num)
      (by intro y; simp [coordEmbed, U_f])
    linarith
  have h3 : (volume (coordEmbed (Finset.univ : Finset (Fin 3)) ⁻¹' U_f)).toReal = 2 :=
    vol_univ_U_f
  have hc01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hc02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  rw [h00, h10, h11, h12, h201, h202, h212, h3, hc01, hc02, hc12]
  norm_num [Nat.factorial]

private lemma newtonNumber_fEx' : newtonNumber (underDiagram fEx') = 2 := by
  rw [underDiagram_fEx']
  set S' : Set (Fin 3 → ℝ) := { x : Fin 3 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 3 ∧ x 1 = 0 ∧ x 2 = 0 }
  unfold newtonNumber
  rw [finset_fin3_univ]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have h00 : (volume (coordEmbed (∅ : Finset (Fin 3)) ⁻¹' S')).toReal = 1 :=
    vol_empty S' (by norm_num [S'])
  have h10 : (volume (coordEmbed ({0} : Finset (Fin 3)) ⁻¹' S')).toReal = 3 := by
    apply vol_singleton 0 (by norm_num) S'
    intro y; simp [coordEmbed, S']
  have h11 : (volume (coordEmbed ({1} : Finset (Fin 3)) ⁻¹' S')).toReal = 0 :=
    vol_zero_of_eq_zero (i0 := 1) (by decide) S' (fun y hy => by simpa [coordEmbed, S'] using hy.2.2.1)
  have h12 : (volume (coordEmbed ({2} : Finset (Fin 3)) ⁻¹' S')).toReal = 0 :=
    vol_zero_of_eq_zero (i0 := 2) (by decide) S' (fun y hy => by simpa [coordEmbed, S'] using hy.2.2.2)
  have h201 : (volume (coordEmbed ({0, 1} : Finset (Fin 3)) ⁻¹' S')).toReal = 0 :=
    vol_zero_of_eq_zero (i0 := 1) (by decide) S' (fun y hy => by simpa [coordEmbed, S'] using hy.2.2.1)
  have h202 : (volume (coordEmbed ({0, 2} : Finset (Fin 3)) ⁻¹' S')).toReal = 0 :=
    vol_zero_of_eq_zero (i0 := 2) (by decide) S' (fun y hy => by simpa [coordEmbed, S'] using hy.2.2.2)
  have h212 : (volume (coordEmbed ({1, 2} : Finset (Fin 3)) ⁻¹' S')).toReal = 0 :=
    vol_zero_of_eq_zero (i0 := 1) (by decide) S' (fun y hy => by simpa [coordEmbed, S'] using hy.2.2.1)
  have h3 : (volume (coordEmbed (Finset.univ : Finset (Fin 3)) ⁻¹' S')).toReal = 0 :=
    vol_zero_of_eq_zero (i0 := 1) (by decide) S' (fun y hy => by simpa [coordEmbed, S'] using hy.2.2.1)
  rw [h00, h10, h11, h12, h201, h202, h212, h3]
  norm_num [Nat.factorial]

end OMA.P_arxiv_2509_06150

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_06150.main) := by
  intro hmain
  have h := hmain 2 OMA.P_arxiv_2509_06150.fEx OMA.P_arxiv_2509_06150.fEx'
    (Or.inl ⟨1, rfl⟩)
    ⟨OMA.P_arxiv_2509_06150.e0, by simp [OMA.S_arxiv_2509_06150.supp, OMA.P_arxiv_2509_06150.fEx]⟩
    OMA.P_arxiv_2509_06150.isNewtonNondegenerate_fEx
    OMA.P_arxiv_2509_06150.hasIsolatedSingularity_fEx
    ⟨OMA.P_arxiv_2509_06150.e0, by simp [OMA.S_arxiv_2509_06150.supp, OMA.P_arxiv_2509_06150.fEx']⟩
    (by simp [OMA.P_arxiv_2509_06150.fEx'])
    OMA.P_arxiv_2509_06150.isNewtonNondegenerate_fEx'
    (by
      rw [OMA.P_arxiv_2509_06150.newtonDiagram_fEx', OMA.P_arxiv_2509_06150.newtonDiagram_fEx]
      intro u hu
      rw [Set.mem_singleton_iff] at hu; subst hu
      simp only [OMA.P_arxiv_2509_06150.G_f, Set.mem_setOf_eq,
        OMA.P_arxiv_2509_06150.p0_0, OMA.P_arxiv_2509_06150.p0_1, OMA.P_arxiv_2509_06150.p0_2]
      norm_num)
    (by rw [OMA.P_arxiv_2509_06150.newtonNumber_fEx, OMA.P_arxiv_2509_06150.newtonNumber_fEx'])
  exact OMA.P_arxiv_2509_06150.not_hasIsolatedSingularity_fEx' h
