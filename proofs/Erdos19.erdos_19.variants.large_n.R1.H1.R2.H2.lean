import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2

import Mathlib

/-! Copyright (c) 2026 The Lean-Proofs Authors and the lean-proofs contributors.
The matching and coloring results below are adapted from https://github.com/plby/lean-proofs,
ErdosProblems/Erdos19 and ErdosProblems/Erdos76, Apache-2.0. The final incidence argument applies these results to a pairwise balanced design. -/

section
open MeasureTheory ProbabilityTheory

namespace KnownDesign

noncomputable section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

lemma integral_uniform_fintype (f : Ω → ℝ) :
    letI : MeasurableSpace Ω := ⊤
    ∫ x, f x ∂(PMF.uniformOfFintype Ω).toMeasure =
      (∑ x, f x) / Fintype.card Ω := by
  let : MeasurableSpace Ω := ⊤
  rw [integral_fintype Integrable.of_finite]
  have hx (x : Ω) :
      (PMF.uniformOfFintype Ω).toMeasure.real {x} =
        (1 : ℝ) / Fintype.card Ω := by
    rw [Measure.real_def, PMF.toMeasure_uniformOfFintype_apply]
    · simp
    · exact MeasurableSpace.measurableSet_top
  simp_rw [hx]
  simp only [smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

lemma finite_hoeffding_mgf (f : Ω → ℝ) {a b t : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc a b) :
    (∑ x, Real.exp (t * (f x - (∑ y, f y) / Fintype.card Ω))) /
        Fintype.card Ω ≤
      Real.exp (((‖b - a‖₊ : ℝ) / 2) ^ 2 * t ^ 2 / 2) := by
  let : MeasurableSpace Ω := ⊤
  let μ := (PMF.uniformOfFintype Ω).toMeasure
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := μ)
    (X := f) measurable_from_top.aemeasurable
    (ae_of_all μ hf)
  have hmgf := hsub.mgf_le t
  rw [mgf, integral_uniform_fintype] at hmgf
  rw [integral_uniform_fintype] at hmgf
  simpa [μ] using hmgf

noncomputable def finiteAverage {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card A

lemma finiteAverage_finSucc {K : Type*} [Fintype K] [Nonempty K]
    (n : ℕ) (f : (Fin (n + 1) → K) → ℝ) :
    finiteAverage f = finiteAverage (fun a : K ↦
      finiteAverage (fun tail : Fin n → K ↦
        f ((Fin.succFunEquiv K n).symm (tail, a)))) := by
  classical
  unfold finiteAverage
  have hsum :
      (∑ x : Fin (n + 1) → K, f x) =
        ∑ a : K, ∑ tail : Fin n → K,
          f ((Fin.succFunEquiv K n).symm (tail, a)) := by
    calc
      (∑ x : Fin (n + 1) → K, f x) =
          ∑ p : (Fin n → K) × K,
            f ((Fin.succFunEquiv K n).symm p) := by
        exact ((Fin.succFunEquiv K n).symm.sum_comp f).symm
      _ = ∑ tail : Fin n → K, ∑ a : K,
          f ((Fin.succFunEquiv K n).symm (tail, a)) :=
        Fintype.sum_prod_type _
      _ = ∑ a : K, ∑ tail : Fin n → K,
          f ((Fin.succFunEquiv K n).symm (tail, a)) := by
        rw [Finset.sum_comm]
  rw [hsum]
  simp only [Fintype.card_fun, Fintype.card_fin, pow_succ,
    Nat.cast_pow, Nat.cast_mul]
  have hK : (Fintype.card K : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  field_simp [hK]
  rw [← Finset.sum_div]
  field_simp [hK]

lemma succFunEquiv_symm_eq_lastCases {K : Type*} (n : ℕ)
    (tail : Fin n → K) (a : K) :
    (Fin.succFunEquiv K n).symm (tail, a) = Fin.lastCases a tail := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.lastCases_last]
    change Fin.append tail (fun _ : Fin 1 ↦ a) (Fin.last n) = a
    rw [show Fin.last n = Fin.natAdd n (0 : Fin 1) by ext; simp]
    exact Fin.append_right tail (fun _ : Fin 1 ↦ a) 0
  · rw [Fin.lastCases_castSucc]
    change Fin.append tail (fun _ : Fin 1 ↦ a) (Fin.castAdd 1 j) = tail j
    exact Fin.append_left tail (fun _ : Fin 1 ↦ a) j

def RealCoordinateLipschitzFin {K : Type*} {n : ℕ}
    (f : (Fin n → K) → ℝ) (c : ℝ) : Prop :=
  ∀ x y i, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c

lemma abs_finiteAverage_sub_le {A : Type*} [Fintype A] [Nonempty A]
    {f g : A → ℝ} {c : ℝ} (h : ∀ x, |f x - g x| ≤ c) :
    |finiteAverage f - finiteAverage g| ≤ c := by
  classical
  let x0 : A := Classical.choice (inferInstance : Nonempty A)
  have hc : 0 ≤ c := (abs_nonneg (f x0 - g x0)).trans (h x0)
  unfold finiteAverage
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div]
  have hcard : |(Fintype.card A : ℝ)| = Fintype.card A := by
    rw [abs_of_nonneg]
    positivity
  rw [hcard]
  have hsum : abs (∑ x : A, (f x - g x)) ≤ ∑ _x : A, c := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _hx ↦ h x)
  have hcardpos : (0 : ℝ) < Fintype.card A := by
    exact_mod_cast Fintype.card_pos
  calc
    abs (∑ x : A, (f x - g x)) / Fintype.card A ≤
        (∑ _x : A, c) / Fintype.card A :=
      div_le_div_of_nonneg_right hsum hcardpos.le
    _ = c := by
      simp [hcardpos.ne']

lemma RealCoordinateLipschitzFin.section
    {K : Type*} {n : ℕ} {f : (Fin (n + 1) → K) → ℝ} {c : ℝ}
    (h : RealCoordinateLipschitzFin f c) (a : K) :
    RealCoordinateLipschitzFin
      (fun tail : Fin n → K ↦ f (Fin.lastCases a tail)) c := by
  intro x y i hxy
  apply h (Fin.lastCases a x) (Fin.lastCases a y) i.castSucc
  intro j hj
  revert hj
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · intro _hj
    simp
  · intro hj
    rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    apply hxy k
    intro hki
    subst k
    exact hj rfl

lemma RealCoordinateLipschitzFin.sectionAverage_abs_sub_le
    {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    {f : (Fin (n + 1) → K) → ℝ} {c : ℝ}
    (h : RealCoordinateLipschitzFin f c) (a b : K) :
    |finiteAverage (fun tail : Fin n → K ↦ f (Fin.lastCases a tail)) -
      finiteAverage (fun tail : Fin n → K ↦ f (Fin.lastCases b tail))| ≤ c := by
  apply abs_finiteAverage_sub_le
  intro tail
  apply h (Fin.lastCases a tail) (Fin.lastCases b tail) (Fin.last n)
  intro j hj
  revert hj
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · intro hj
    exact (hj rfl).elim
  · intro _hj
    simp

lemma finiteAverage_neg {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℝ) :
    finiteAverage (fun x ↦ -f x) = -finiteAverage f := by
  classical
  unfold finiteAverage
  rw [Finset.sum_neg_distrib]
  ring

lemma finiteAverage_const_mul {A : Type*} [Fintype A] [Nonempty A]
    (a : ℝ) (f : A → ℝ) :
    finiteAverage (fun x ↦ a * f x) = a * finiteAverage f := by
  classical
  unfold finiteAverage
  rw [← Finset.mul_sum]
  ring

lemma finite_boundedDifferences_mgf
    {K : Type*} [Fintype K] [Nonempty K]
    (n : ℕ) (f : (Fin n → K) → ℝ) {c t : ℝ}
    (hc : 0 ≤ c) (hLip : RealCoordinateLipschitzFin f c) :
    finiteAverage (fun x ↦ Real.exp (t * (finiteAverage f - f x))) ≤
      Real.exp (n * c ^ 2 * t ^ 2 / 2) := by
  induction n with
  | zero =>
      have hfun : ∀ x y : Fin 0 → K, x = y := fun x y ↦ Subsingleton.elim _ _
      let x0 : Fin 0 → K := Fin.elim0
      simp [hfun _ x0, finiteAverage]
  | succ n ih =>
      classical
      let sect : K → (Fin n → K) → ℝ := fun a tail ↦
        f (Fin.lastCases a tail)
      let m : K → ℝ := fun a ↦ finiteAverage (sect a)
      have havg : finiteAverage f = finiteAverage m := by
        rw [finiteAverage_finSucc n f]
        apply congrArg finiteAverage
        funext a
        apply congrArg finiteAverage
        funext tail
        rw [succFunEquiv_symm_eq_lastCases]
      have hsection (a : K) : RealCoordinateLipschitzFin (sect a) c := by
        exact hLip.section a
      have hinner (a : K) :
          finiteAverage (fun tail : Fin n → K ↦
            Real.exp (t * (m a - sect a tail))) ≤
            Real.exp (n * c ^ 2 * t ^ 2 / 2) := by
        exact ih (sect a) (hsection a)
      let a0 : K := Classical.choice (inferInstance : Nonempty K)
      have hmabs (a : K) : |m a - m a0| ≤ c := by
        exact hLip.sectionAverage_abs_sub_le a a0
      have hmrange (a : K) :
          -m a ∈ Set.Icc (-m a0 - c) (-m a0 + c) := by
        have habs := (abs_le.mp (hmabs a))
        constructor <;> linarith
      have hHoeff := finite_hoeffding_mgf (fun a : K ↦ -m a)
        (t := t) hmrange
      have hcenter (a : K) :
          -m a - (∑ y : K, -m y) / Fintype.card K =
            finiteAverage f - m a := by
        rw [show (∑ y : K, -m y) / Fintype.card K = -finiteAverage m by
          simpa [finiteAverage] using finiteAverage_neg m]
        rw [havg]
        ring
      have hHoeff' :
          finiteAverage (fun a : K ↦
            Real.exp (t * (finiteAverage f - m a))) ≤
            Real.exp (c ^ 2 * t ^ 2 / 2) := by
        simp_rw [hcenter] at hHoeff
        have hnorm : (‖(-m a0 + c) - (-m a0 - c)‖₊ : ℝ) = 2 * c := by
          rw [show (-m a0 + c) - (-m a0 - c) = 2 * c by ring]
          simp [hc]
        calc
          finiteAverage (fun a : K ↦
              Real.exp (t * (finiteAverage f - m a))) ≤
              Real.exp (((‖(-m a0 + c) - (-m a0 - c)‖₊ : ℝ) / 2) ^ 2 *
                t ^ 2 / 2) := hHoeff
          _ = Real.exp (c ^ 2 * t ^ 2 / 2) := by
            rw [hnorm]
            ring_nf
      rw [finiteAverage_finSucc n
        (fun x ↦ Real.exp (t * (finiteAverage f - f x)))]
      simp_rw [succFunEquiv_symm_eq_lastCases]
      change finiteAverage (fun a : K ↦ finiteAverage (fun tail : Fin n → K ↦
        Real.exp (t * (finiteAverage f - sect a tail)))) ≤ _
      have hfactor (a : K) :
          finiteAverage (fun tail : Fin n → K ↦
            Real.exp (t * (finiteAverage f - sect a tail))) =
            Real.exp (t * (finiteAverage f - m a)) *
              finiteAverage (fun tail : Fin n → K ↦
                Real.exp (t * (m a - sect a tail))) := by
        rw [← finiteAverage_const_mul]
        apply congrArg finiteAverage
        funext tail
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [hfactor]
      calc
        finiteAverage (fun a : K ↦
            Real.exp (t * (finiteAverage f - m a)) *
              finiteAverage (fun tail : Fin n → K ↦
                Real.exp (t * (m a - sect a tail)))) ≤
            finiteAverage (fun a : K ↦
              Real.exp (t * (finiteAverage f - m a)) *
                Real.exp (n * c ^ 2 * t ^ 2 / 2)) := by
          unfold finiteAverage
          apply div_le_div_of_nonneg_right
          · apply Finset.sum_le_sum
            intro a _ha
            exact mul_le_mul_of_nonneg_left (hinner a) (Real.exp_pos _).le
          · positivity
        _ = Real.exp (n * c ^ 2 * t ^ 2 / 2) *
            finiteAverage (fun a : K ↦
              Real.exp (t * (finiteAverage f - m a))) := by
          unfold finiteAverage
          rw [← Finset.sum_mul]
          ring
        _ ≤ Real.exp (n * c ^ 2 * t ^ 2 / 2) *
            Real.exp (c ^ 2 * t ^ 2 / 2) := by
          exact mul_le_mul_of_nonneg_left hHoeff' (Real.exp_pos _).le
        _ = Real.exp ((↑(n + 1) : ℝ) * c ^ 2 * t ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

def finiteLowerTail {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (f : (Fin n → K) → ℝ) (ε : ℝ) : Finset (Fin n → K) :=
  Finset.univ.filter fun x ↦ ε ≤ finiteAverage f - f x

lemma finite_boundedDifferences_lowerTail
    {K : Type*} [Fintype K] [Nonempty K]
    (n : ℕ) (f : (Fin n → K) → ℝ) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 ≤ ε)
    (hn : 0 < n) (hLip : RealCoordinateLipschitzFin f c) :
    ((finiteLowerTail f ε).card : ℝ) / Fintype.card (Fin n → K) ≤
      Real.exp (-ε ^ 2 / (2 * n * c ^ 2)) := by
  classical
  let q : ℝ := Fintype.card (Fin n → K)
  let u : ℝ := ε / (n * c ^ 2)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) * c ^ 2 := mul_pos hnR (sq_pos_of_pos hc)
  have hu : 0 ≤ u := div_nonneg hε hden.le
  have hterm (x : Fin n → K) (hx : x ∈ finiteLowerTail f ε) :
      Real.exp (u * ε) ≤ Real.exp (u * (finiteAverage f - f x)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hu
    exact (Finset.mem_filter.mp hx).2
  have hsubset : finiteLowerTail f ε ⊆ Finset.univ := Finset.subset_univ _
  have hsum :
      (finiteLowerTail f ε).card * Real.exp (u * ε) ≤
        ∑ x : Fin n → K, Real.exp (u * (finiteAverage f - f x)) := by
    calc
      (finiteLowerTail f ε).card * Real.exp (u * ε) =
          ∑ _x ∈ finiteLowerTail f ε, Real.exp (u * ε) := by simp
      _ ≤ ∑ x ∈ finiteLowerTail f ε,
          Real.exp (u * (finiteAverage f - f x)) := by
        apply Finset.sum_le_sum
        intro x hx
        exact hterm x hx
      _ ≤ ∑ x : Fin n → K,
          Real.exp (u * (finiteAverage f - f x)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
        intro x _hx _hnot
        exact (Real.exp_pos _).le
  have hmgf := finite_boundedDifferences_mgf n f (t := u) hc.le hLip
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos
  have hprobMul :
      (((finiteLowerTail f ε).card : ℝ) / q) * Real.exp (u * ε) ≤
        Real.exp (n * c ^ 2 * u ^ 2 / 2) := by
    calc
      (((finiteLowerTail f ε).card : ℝ) / q) * Real.exp (u * ε) =
          ((finiteLowerTail f ε).card * Real.exp (u * ε)) / q := by ring
      _ ≤ (∑ x : Fin n → K,
          Real.exp (u * (finiteAverage f - f x))) / q :=
        div_le_div_of_nonneg_right hsum hq.le
      _ ≤ Real.exp (n * c ^ 2 * u ^ 2 / 2) := by
        simpa [q, finiteAverage] using hmgf
  calc
    ((finiteLowerTail f ε).card : ℝ) / Fintype.card (Fin n → K) =
        (((finiteLowerTail f ε).card : ℝ) / q) := rfl
    _ ≤ Real.exp (n * c ^ 2 * u ^ 2 / 2) / Real.exp (u * ε) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr hprobMul
    _ = Real.exp (-ε ^ 2 / (2 * n * c ^ 2)) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [u]
      field_simp
      ring

end

end KnownDesign
end

section
namespace KnownDesign
open scoped ENat
universe u v
lemma exists_injective_mem_of_card_le {I A : Type*} [Fintype I] [Finite A]
    (S : I → Finset A) (hcard : ∀ i, Fintype.card I ≤ (S i).card) :
    ∃ f : I → A, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  let := Fintype.ofFinite A
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective S).mp
  intro T
  by_cases hT : T.Nonempty
  · obtain ⟨i, hi⟩ := hT
    calc
      T.card ≤ Fintype.card I := Finset.card_le_univ T
      _ ≤ (S i).card := hcard i
      _ ≤ (T.biUnion S).card :=
        Finset.card_le_card (Finset.subset_biUnion_of_mem S hi)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]
lemma exists_avoiding_of_sum_ncard_lt_card {Ω I : Type*}
    [Fintype Ω] [Fintype I] (bad : I → Set Ω)
    (hbad : (∑ i : I, (bad i).ncard) < Fintype.card Ω) :
    ∃ ω : Ω, ∀ i, ω ∉ bad i := by
  by_contra hnone
  push Not at hnone
  have hunion : (⋃ i, bad i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    obtain ⟨i, hi⟩ := hnone ω
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hcover : Fintype.card Ω ≤ ∑ i : I, (bad i).ncard := by
    calc
      Fintype.card Ω = (Set.univ : Set Ω).ncard := by simp
      _ = (⋃ i, bad i).ncard := by rw [hunion]
      _ ≤ ∑ i : I, (bad i).ncard := Set.ncard_iUnion_le_of_fintype bad
  omega
lemma card_fun_restrict_eq {A K : Type*} [Fintype A] [Fintype K]
    (S : Finset A) (g : S → K) :
    Nat.card {f : A → K // ∀ x : S, f x.1 = g x} =
      Fintype.card K ^ (Fintype.card A - S.card) := by
  classical
  let B := {x : A // x ∉ S}
  let cylinderEquiv : {f : A → K // ∀ x : S, f x.1 = g x} ≃ (B → K) := {
    toFun f x := f.1 x.1
    invFun h :=
      ⟨fun x ↦ if hx : x ∈ S then g ⟨x, hx⟩ else h ⟨x, hx⟩, by
        intro x
        simp [x.2]⟩
    left_inv f := by
      apply Subtype.ext
      funext x
      by_cases hx : x ∈ S
      · simpa [hx] using (f.2 ⟨x, hx⟩).symm
      · simp [hx]
    right_inv h := by
      funext x
      simp [x.2]
  }
  have hB : Fintype.card B = Fintype.card A - S.card := by
    dsimp only [B]
    rw [Fintype.card_subtype_compl (fun x : A ↦ x ∈ S)]
    have hmem : Fintype.card {x : A // x ∈ S} = S.card := by
      simp
    rw [hmem]
  calc
    Nat.card {f : A → K // ∀ x : S, f x.1 = g x} = Nat.card (B → K) :=
      Nat.card_congr cylinderEquiv
    _ = Fintype.card K ^ Fintype.card B := by
      simp [Nat.card_eq_fintype_card]
    _ = Fintype.card K ^ (Fintype.card A - S.card) := by rw [hB]
lemma card_eventFinset_eq_mul_of_restriction
    {A K : Type*} [Fintype A] [Fintype K]
    (S : Finset A) (P : (S → K) → Prop) (E : Set (A → K))
    (hE : ∀ f, f ∈ E ↔ P (fun x : S ↦ f x.1)) :
    E.ncard =
      Set.ncard {g : S → K | P g} *
        Fintype.card K ^ (Fintype.card A - S.card) := by
  classical
  let : Fintype (A → K) := Fintype.ofFinite _
  let : Fintype (S → K) := Fintype.ofFinite _
  let L := {g : S → K // P g}
  let Fiber (g : L) := {f : A → K // ∀ x : S, f x.1 = g.1 x}
  let equiv : E ≃ Σ g : L, Fiber g := {
    toFun f := by
      let g : S → K := fun x ↦ f.1 x.1
      exact ⟨⟨g, (hE f.1).mp f.2⟩, ⟨f.1, fun _x ↦ rfl⟩⟩
    invFun z := ⟨z.2.1, (hE z.2.1).mpr (by
      have hrest : (fun x : S ↦ z.2.1 x.1) = z.1.1 := by
        funext x
        exact z.2.2 x
      rw [hrest]
      exact z.1.2)⟩
    left_inv f := by rfl
    right_inv z := by
      rcases z with ⟨⟨g, hg⟩, ⟨f, hf⟩⟩
      have hgf : (fun x : S ↦ f x.1) = g := by
        funext x
        exact hf x
      subst g
      rfl
  }
  have hfiber (g : L) :
      Fintype.card (Fiber g) =
        Fintype.card K ^ (Fintype.card A - S.card) := by
    rw [← Nat.card_eq_fintype_card]
    exact card_fun_restrict_eq S g.1
  have hlocal : Fintype.card L = Set.ncard {g : S → K | P g} :=
    Set.fintypeCard_eq_ncard _
  calc
    E.ncard = Fintype.card E := (Set.fintypeCard_eq_ncard E).symm
    _ = Fintype.card (Σ g : L, Fiber g) := Fintype.card_congr equiv
    _ = ∑ g : L, Fintype.card (Fiber g) := Fintype.card_sigma
    _ = ∑ _g : L,
        Fintype.card K ^ (Fintype.card A - S.card) := by
      apply Finset.sum_congr rfl
      intro g _hg
      exact hfiber g
    _ = Set.ncard {g : S → K | P g} *
        Fintype.card K ^ (Fintype.card A - S.card) := by
      simp [hlocal]
lemma eventRatio_eq_of_restriction
    {A K : Type*} [Finite A] [Finite K] [Nonempty K]
    (S : Finset A) [Fintype (A → K)] [Fintype (S → K)]
    (P : (S → K) → Prop) (E : Set (A → K))
    (hE : ∀ f, f ∈ E ↔ P (fun x : S ↦ f x.1)) :
    (E.ncard : ℝ) / Fintype.card (A → K) =
      (Set.ncard {g : S → K | P g} : ℝ) /
        Fintype.card (S → K) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite K
  have hcard := card_eventFinset_eq_mul_of_restriction S P E hE
  have hS : S.card ≤ Fintype.card A := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  have hpow :
      Fintype.card K ^ S.card *
          Fintype.card K ^ (Fintype.card A - S.card) =
        Fintype.card K ^ Fintype.card A := by
    rw [← pow_add]
    congr 1
    omega
  have hcardFull :
      Fintype.card (A → K) = Fintype.card K ^ Fintype.card A := by
    calc
      Fintype.card (A → K) = Nat.card (A → K) :=
        (Nat.card_eq_fintype_card :
          Nat.card (A → K) = Fintype.card (A → K)).symm
      _ = Nat.card K ^ Nat.card A := Nat.card_fun
      _ = Fintype.card K ^ Fintype.card A := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcardLocal :
      Fintype.card (S → K) = Fintype.card K ^ S.card := by
    calc
      Fintype.card (S → K) = Nat.card (S → K) :=
        (Nat.card_eq_fintype_card :
          Nat.card (S → K) = Fintype.card (S → K)).symm
      _ = Nat.card K ^ Nat.card S := Nat.card_fun
      _ = Fintype.card K ^ S.card := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_coe S ▸ rfl
  have hK : (Fintype.card K : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  rw [hcard, hcardFull, hcardLocal]
  push_cast
  have hpowReal :
      (Fintype.card K : ℝ) ^ S.card *
          (Fintype.card K : ℝ) ^ (Fintype.card A - S.card) =
        (Fintype.card K : ℝ) ^ Fintype.card A := by
    exact_mod_cast hpow
  rw [← hpowReal]
  field_simp [hK]
lemma ncard_setOf_comp_equiv
    {A B : Type*} [Finite A] [Finite B]
    (e : A ≃ B) (P : B → Prop) :
    Set.ncard {a : A | P (e a)} = Set.ncard {b : B | P b} := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let restrictedEquiv : {a : A // P (e a)} ≃ {b : B // P b} := {
    toFun a := ⟨e a.1, a.2⟩
    invFun b := ⟨e.symm b.1, by simpa using b.2⟩
    left_inv a := by ext; simp
    right_inv b := by ext; simp
  }
  calc
    Set.ncard {a : A | P (e a)} = Fintype.card {a : A // P (e a)} :=
      (Set.fintypeCard_eq_ncard _).symm
    _ = Fintype.card {b : B // P b} := Fintype.card_congr restrictedEquiv
    _ = Set.ncard {b : B | P b} := Set.fintypeCard_eq_ncard _
lemma finiteAverage_comp_equiv
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) (f : B → ℝ) :
    finiteAverage (fun a ↦ f (e a)) = finiteAverage f := by
  unfold finiteAverage
  rw [e.sum_comp, Fintype.card_congr e]
lemma matching_verts_ncard_generic {V : Type*} [Finite V]
    {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite V
  let _ : Fintype M.verts := Fintype.ofFinite M.verts
  let _ : Fintype M.edgeSet := Fintype.ofFinite M.edgeSet
  have hfiber (y : M.edgeSet) :
      ((Finset.univ : Finset M.verts).filter (fun x ↦ hM.toEdge x = y)).card = 2 := by
    rcases y with ⟨⟨u, v⟩, huv⟩
    have hadj : M.Adj u v := SimpleGraph.Subgraph.mem_edgeSet.mp huv
    have hpre := hM.toEdge_preimage_singleton hadj
    have hfilter :
        (Finset.univ : Finset M.verts).filter
            (fun x ↦ hM.toEdge x = ⟨s(u, v), huv⟩) =
          {⟨u, hadj.fst_mem⟩, ⟨v, hadj.snd_mem⟩} := by
      ext w
      have hw := Set.ext_iff.mp hpre w
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_insert_iff] using hw
    rw [hfilter]
    simp [Subtype.ext_iff, hadj.ne]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset M.verts))
    (t := (Finset.univ : Finset M.edgeSet))
    (f := hM.toEdge) (fun _ _ ↦ Finset.mem_univ _)
  calc
    M.verts.ncard = Fintype.card M.verts := (Set.fintypeCard_eq_ncard _).symm
    _ = (Finset.univ : Finset M.verts).card := by simp
    _ = ∑ y ∈ (Finset.univ : Finset M.edgeSet),
        ((Finset.univ : Finset M.verts).filter (fun x ↦ hM.toEdge x = y)).card := hsum
    _ = ∑ _y ∈ (Finset.univ : Finset M.edgeSet), 2 := by
      apply Finset.sum_congr rfl
      intro y _
      exact hfiber y
    _ = 2 * Fintype.card M.edgeSet := by simp [Nat.mul_comm]
    _ = 2 * M.edgeSet.ncard := by rw [Set.fintypeCard_eq_ncard]
lemma maximum_matching_unmatched_pairwise_not_adj {V : Type*} [Finite V]
    {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (hmax : ∀ N : G.Subgraph, N.IsMatching →
      N.edgeSet.ncard ≤ M.edgeSet.ncard) :
    M.vertsᶜ.Pairwise fun v w ↦ ¬ G.Adj v w := by
  classical
  let := Fintype.ofFinite V
  intro v hv w hw hvw hadj
  let P := G.subgraphOfAdj hadj
  have hP : P.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj hadj
  have hsupports : Disjoint M.support P.support := by
    rw [hM.support_eq_verts, show P.support = {v, w} by
      simp [P]]
    rw [Set.disjoint_left]
    intro x hxM hxpair
    rcases hxpair with (rfl | rfl)
    · exact hv hxM
    · exact hw hxM
  let N := M ⊔ P
  have hN : N.IsMatching := hM.sup hP hsupports
  have hnew : s(v, w) ∉ M.edgeSet := by
    intro hedge
    have hMadj : M.Adj v w := SimpleGraph.Subgraph.mem_edgeSet.mp hedge
    exact hv (M.edge_vert hMadj)
  have hNcard : N.edgeSet.ncard = M.edgeSet.ncard + 1 := by
    rw [show N.edgeSet = M.edgeSet ∪ P.edgeSet from
      SimpleGraph.Subgraph.edgeSet_sup]
    rw [show P.edgeSet = {s(v, w)} by
      simp [P]]
    rw [Set.union_singleton, Set.ncard_insert_of_notMem hnew]
  have := hmax N hN
  omega
def AgreeAwayFrom {A K : Type*} (f g : A → K) (x : A) : Prop :=
  ∀ y, y ≠ x → f y = g y
lemma AgreeAwayFrom.symm {A K : Type*} {f g : A → K} {x : A}
    (h : AgreeAwayFrom f g x) : AgreeAwayFrom g f x := by
  intro y hy
  exact (h y hy).symm
namespace Configuration
variable {n : ℕ} {V : Type u} [Fintype V]
end Configuration
structure IndexedHypergraph (X : Type u) (E : Type*) where
  edge : E → Set X
namespace IndexedHypergraph
variable {X : Type u} {E : Type*}
def IsLinear (H : IndexedHypergraph X E) : Prop :=
  ∀ ⦃e f : E⦄, e ≠ f → (H.edge e ∩ H.edge f).Subsingleton
structure EdgeColoring (H : IndexedHypergraph X E) (κ : Type*) where
  color : E → κ
  valid : ∀ ⦃e f : E⦄, e ≠ f → (H.edge e ∩ H.edge f).Nonempty → color e ≠ color f
instance {H : IndexedHypergraph X E} {κ : Type*} : CoeFun (H.EdgeColoring κ) fun _ ↦ E → κ :=
  ⟨EdgeColoring.color⟩
def EdgeColorable (H : IndexedHypergraph X E) (k : ℕ) : Prop :=
  Nonempty (H.EdgeColoring (Fin k))
def neighborSet (H : IndexedHypergraph X E) (e : E) : Set E :=
  {f | e ≠ f ∧ (H.edge e ∩ H.edge f).Nonempty}
end IndexedHypergraph
abbrev SetHypergraph (X : Type u) := Set (Set X)
namespace SetHypergraph
variable {X : Type u}
noncomputable instance instFintypeEdges [Fintype X] (H : SetHypergraph X) : Fintype H :=
  Fintype.ofFinite H
structure EdgeColoring (H : SetHypergraph X) (κ : Type*) where
  color : H → κ
  valid : ∀ ⦃e f : H⦄, e ≠ f → (e.1 ∩ f.1).Nonempty → color e ≠ color f
instance {H : SetHypergraph X} {κ : Type*} : CoeFun (H.EdgeColoring κ) fun _ ↦ H → κ :=
  ⟨EdgeColoring.color⟩
def IsLinear (H : SetHypergraph X) : Prop :=
  H.Pairwise fun e f ↦ (e ∩ f).Subsingleton
def incidentEdges (H : SetHypergraph X) (x : X) : Set H :=
  {e | x ∈ e.1}
noncomputable instance instFintypeIncidentEdges [Fintype X]
    (H : SetHypergraph X) (x : X) : Fintype (H.incidentEdges x) :=
  Fintype.ofFinite (H.incidentEdges x)
def neighborEdges (H : SetHypergraph X) (e : H) : Set H :=
  {f | e ≠ f ∧ (e.1 ∩ f.1).Nonempty}
noncomputable instance instFintypeNeighborEdges [Fintype X]
    (H : SetHypergraph X) (e : H) : Fintype (H.neighborEdges e) :=
  Fintype.ofFinite (H.neighborEdges e)
def commonNeighborEdges (H : SetHypergraph X) (e f : H) : Set H :=
  H.neighborEdges e ∩ H.neighborEdges f
def IsUseful (H : SetHypergraph X) (n : ℕ) (e f : H) : Prop :=
  e ≠ f ∧ (e.1 ∩ f.1).Nonempty ∧ (H.commonNeighborEdges e f).ncard ≤ n - 2
lemma IsUseful.symm {H : SetHypergraph X} {n : ℕ} {e f : H}
    (h : H.IsUseful n e f) : H.IsUseful n f e := by
  refine ⟨h.1.symm, ?_, ?_⟩
  · simpa [Set.inter_comm] using h.2.1
  · simpa [commonNeighborEdges, Set.inter_comm] using h.2.2
def EdgeColorable (H : SetHypergraph X) (k : ℕ) : Prop :=
  Nonempty (H.EdgeColoring (Fin k))
lemma EdgeColorable.mono {H : SetHypergraph X} {k l : ℕ}
    (hcolor : H.EdgeColorable k) (hkl : k ≤ l) : H.EdgeColorable l := by
  obtain ⟨c⟩ := hcolor
  refine ⟨{ color := fun e ↦ Fin.castLE hkl (c e), valid := ?_ }⟩
  intro e f hef hinter hsame
  exact c.valid hef hinter (Fin.castLE_injective hkl hsame)
def IsMatching (H : SetHypergraph X) (M : Set H) : Prop :=
  M.Pairwise fun (e f : H) ↦ Disjoint e.1 f.1
def OrderedPairsInSet (s : Set X) :=
  {p : X × X // p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2}
noncomputable instance instFintypeOrderedPairsInSet [Fintype X] (s : Set X) :
    Fintype (OrderedPairsInSet s) := by
  letI : Finite (OrderedPairsInSet s) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite (OrderedPairsInSet s)
end SetHypergraph
namespace IndexedHypergraph
variable {X : Type u} {E : Type*}
end IndexedHypergraph
namespace Configuration
variable {n : ℕ} {V : Type u} [Fintype V]
end Configuration
end KnownDesign
end

section
namespace KnownDesign.SetHypergraph

universe u
variable {X : Type u}

def EdgeColoring.restrict {H J : SetHypergraph X} {K : Type*}
    (c : J.EdgeColoring K) (hHJ : H ⊆ J) : H.EdgeColoring K where
  color e := c ⟨e.1, hHJ e.2⟩
  valid := by
    intro e f hef hinter hsame
    apply c.valid (e := ⟨e.1, hHJ e.2⟩) (f := ⟨f.1, hHJ f.2⟩)
      (fun h ↦ hef (Subtype.ext (congrArg (fun z : J ↦ z.1) h))) hinter
    exact hsame

lemma EdgeColorable.of_subset {H J : SetHypergraph X} {k : ℕ}
    (hcolor : J.EdgeColorable k) (hHJ : H ⊆ J) : H.EdgeColorable k := by
  obtain ⟨c⟩ := hcolor
  exact ⟨c.restrict hHJ⟩

def twoGraph (H : SetHypergraph X) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ({x, y} : Set X) ∈ H
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, by simpa only [Set.pair_comm] using h.2⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

@[simp]
lemma twoGraph_adj (H : SetHypergraph X) (x y : X) :
    H.twoGraph.Adj x y ↔ x ≠ y ∧ ({x, y} : Set X) ∈ H := Iff.rfl

lemma eq_pair_of_ncard_eq_two [Finite X] {e : Set X} {x y : X}
    (he : e.ncard = 2) (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) :
    e = {x, y} := by
  classical
  let := Fintype.ofFinite X
  have hsub : ({x, y} : Set X) ⊆ e := by
    intro z hz
    rcases hz with (rfl | rfl)
    · exact hx
    · exact hy
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [he, Set.ncard_pair hxy])).symm

end KnownDesign.SetHypergraph
end

section
namespace KnownDesign

open _root_.SimpleGraph

variable {V : Type*}

noncomputable def pairCode (e : Set V) (he : e.ncard = 2) : Sym2 V :=
  Classical.choose (show ∃ q : Sym2 V, (q : Set V) = e from by
    obtain ⟨x, y, _, hxy⟩ := Set.ncard_eq_two.mp he
    exact ⟨s(x, y), by simpa only [Sym2.coe_mk] using hxy.symm⟩)

theorem coe_pairCode (e : Set V) (he : e.ncard = 2) :
    (pairCode e he : Set V) = e := by
  unfold pairCode
  exact Classical.choose_spec (p := fun q : Sym2 V ↦ (q : Set V) = e) _

theorem pairCode_eq_pair {e : Set V} (he : e.ncard = 2) (x y : V)
    (hxy : e = {x, y}) : pairCode e he = s(x, y) := by
  apply SetLike.coe_injective
  rw [coe_pairCode, hxy, Sym2.coe_mk]

theorem exists_pair_at [Finite V] {e : Set V} (he : e.ncard = 2) {x : V} (hx : x ∈ e) :
    ∃ y, x ≠ y ∧ e = {x, y} := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨y, hy, hyx⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < e.ncard) x
  exact ⟨y, hyx.symm, SetHypergraph.eq_pair_of_ncard_eq_two he hyx.symm hx hy⟩

namespace SetHypergraph

theorem pairCode_mem_twoGraph (H : SetHypergraph V) (e : H) (he : e.1.ncard = 2) :
    pairCode e.1 he ∈ H.twoGraph.edgeSet := by
  obtain ⟨x, y, hxy, hexy⟩ := Set.ncard_eq_two.mp he
  rw [pairCode_eq_pair he x y hexy]
  have hadj : H.twoGraph.Adj x y := ⟨hxy, hexy ▸ e.2⟩
  simpa only [mem_edgeSet] using hadj

noncomputable def pairLabel {K : Type*} (H : SetHypergraph V)
    (c : H.twoGraph.EdgeLabeling K) (e : H) (he : e.1.ncard = 2) : K :=
  c ⟨pairCode e.1 he, H.pairCode_mem_twoGraph e he⟩

theorem pairLabel_eq_get {K : Type*} (H : SetHypergraph V)
    (c : H.twoGraph.EdgeLabeling K) (e : H) (he : e.1.ncard = 2)
    (x y : V) (hxy : H.twoGraph.Adj x y) (hexy : e.1 = {x, y}) :
    H.pairLabel c e he = c.get x y hxy := by
  unfold pairLabel EdgeLabeling.get
  congr 1
  exact Subtype.ext (pairCode_eq_pair he x y hexy)

theorem edgeColoring_of_large_part_and_pairLabeling [Finite V] {I K : Type*}
    (H J : SetHypergraph V)
    (hrest : ∀ e : H, e.1 ∉ J → e.1.ncard = 2)
    (large : J.EdgeColoring I) (pairs : H.twoGraph.EdgeLabeling (I ⊕ K))
    (hpairs : ∀ x y z (hxy : H.twoGraph.Adj x y) (hxz : H.twoGraph.Adj x z),
      pairs.get x y hxy = pairs.get x z hxz → y = z)
    (havoid : ∀ e : J, ∀ x ∈ e.1, ∀ y (hxy : H.twoGraph.Adj x y),
      pairs.get x y hxy ≠ Sum.inl (large.color e)) :
    Nonempty (H.EdgeColoring (I ⊕ K)) := by
  classical
  let := Fintype.ofFinite V
  let color : H → I ⊕ K := fun e ↦ if h : e.1 ∈ J then
    Sum.inl (large.color ⟨e.1, h⟩) else H.pairLabel pairs e (hrest e h)
  refine ⟨⟨color, ?_⟩⟩
  intro e f hef hinter hsame
  obtain ⟨x, hxe, hxf⟩ := hinter
  by_cases heJ : e.1 ∈ J <;> by_cases hfJ : f.1 ∈ J
  · have heq : large.color ⟨e.1, heJ⟩ = large.color ⟨f.1, hfJ⟩ := by
      simpa only [color, dif_pos heJ, dif_pos hfJ, Sum.inl.injEq] using hsame
    exact large.valid (fun h ↦ hef (Subtype.ext (congrArg (fun e : J ↦ e.1) h)))
      ⟨x, hxe, hxf⟩ heq
  · obtain ⟨y, hxy, hfxy⟩ := exists_pair_at (hrest f hfJ) hxf
    have hpair : H.twoGraph.Adj x y := ⟨hxy, hfxy ▸ f.2⟩
    have heq : pairs.get x y hpair = Sum.inl (large.color ⟨e.1, heJ⟩) := by
      have h := hsame.symm
      simpa only [color, dif_pos heJ, dif_neg hfJ,
        H.pairLabel_eq_get pairs f (hrest f hfJ) x y hpair hfxy] using h
    exact havoid ⟨e.1, heJ⟩ x hxe y hpair heq
  · obtain ⟨y, hxy, hexy⟩ := exists_pair_at (hrest e heJ) hxe
    have hpair : H.twoGraph.Adj x y := ⟨hxy, hexy ▸ e.2⟩
    have heq : pairs.get x y hpair = Sum.inl (large.color ⟨f.1, hfJ⟩) := by
      simpa only [color, dif_neg heJ, dif_pos hfJ,
        H.pairLabel_eq_get pairs e (hrest e heJ) x y hpair hexy] using hsame
    exact havoid ⟨f.1, hfJ⟩ x hxf y hpair heq
  · obtain ⟨y, hxy, hexy⟩ := exists_pair_at (hrest e heJ) hxe
    obtain ⟨z, hxz, hfxz⟩ := exists_pair_at (hrest f hfJ) hxf
    have hpairE : H.twoGraph.Adj x y := ⟨hxy, hexy ▸ e.2⟩
    have hpairF : H.twoGraph.Adj x z := ⟨hxz, hfxz ▸ f.2⟩
    have heq : pairs.get x y hpairE = pairs.get x z hpairF := by
      simpa only [color, dif_neg heJ, dif_neg hfJ,
        H.pairLabel_eq_get pairs e (hrest e heJ) x y hpairE hexy,
        H.pairLabel_eq_get pairs f (hrest f hfJ) x z hpairF hfxz] using hsame
    have hyz := hpairs x y z hpairE hpairF heq
    apply hef
    apply Subtype.ext
    rw [hexy, hfxz, hyz]

end SetHypergraph
end KnownDesign
end

section
namespace KnownDesign

open _root_.SimpleGraph

lemma exists_matching_maximizing {V : Type*} [Finite V]
    (G : SimpleGraph V) (score : G.Subgraph → ℕ) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      ∀ N : G.Subgraph, N.IsMatching → score N ≤ score M := by
  classical
  let := Fintype.ofFinite V
  let matchings : Finset G.Subgraph := Finset.univ.filter Subgraph.IsMatching
  have hbottom : (⊥ : G.Subgraph).IsMatching := by
    intro v hv
    simp at hv
  have hnonempty : matchings.Nonempty := by
    exact ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbottom⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image matchings score hnonempty
  exact ⟨M, (Finset.mem_filter.mp hM).2,
    fun N hN ↦ hmax N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)⟩

lemma matching_delete_endpoints {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) {a b : V} (hab : M.Adj a b) :
    (M.deleteVerts {a, b}).IsMatching := by
  intro x hx
  change x ∈ M.verts ∧ x ∉ ({a, b} : Set V) at hx
  obtain ⟨y, hxy, huniq⟩ := hM hx.1
  have hy : y ∉ ({a, b} : Set V) := by
    intro hy
    rcases hy with (rfl | rfl)
    · have hxb : x = b := hM.eq_of_adj_right hxy hab.symm
      exact hx.2 (by simp [hxb])
    · have hxa : x = a := hM.eq_of_adj_right hxy hab
      exact hx.2 (by simp [hxa])
  refine ⟨y, ?_, ?_⟩
  · exact Subgraph.deleteVerts_adj.mpr ⟨hx.1, hx.2, hxy.snd_mem, hy, hxy⟩
  · intro z hz
    exact huniq z (Subgraph.deleteVerts_adj.mp hz).2.2.2.2

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}

omit [DecidableEq V] in
theorem matching_spanning_degree_le_one (M : G.Subgraph) (hM : M.IsMatching) (v : V) :
    M.spanningCoe.degree v ≤ 1 := by
  classical
  rw [_root_.SimpleGraph.degree]
  apply card_le_one.mpr
  intro x hx y hy
  exact hM.eq_of_adj_left
    (by simpa only [mem_neighborFinset, Subgraph.spanningCoe_adj] using hx)
    (by simpa only [mem_neighborFinset, Subgraph.spanningCoe_adj] using hy)

theorem matching_cut_card_le (M : G.Subgraph) (hM : M.IsMatching)
    (A B : Finset V) (hAB : Disjoint A B) :
    (M.spanningCoe.between (A : Set V) (B : Set V)).edgeFinset.card ≤ A.card := by
  classical
  let C := M.spanningCoe.between (A : Set V) (B : Set V)
  have hC : C.IsBipartiteWith (A : Set V) (B : Set V) :=
    M.spanningCoe.between_isBipartiteWith (Finset.disjoint_coe.mpr hAB)
  calc
    C.edgeFinset.card = ∑ v ∈ A, C.degree v :=
      (C.isBipartiteWith_sum_degrees_eq_card_edges hC).symm
    _ ≤ ∑ _v ∈ A, 1 := by
      apply sum_le_sum
      intro v _
      exact (C.degree_le_of_le between_le).trans (matching_spanning_degree_le_one M hM v)
    _ = A.card := by simp

theorem degree_le_delete_matching_add_one (R : _root_.SimpleGraph V)
    (M : G.Subgraph) (hM : M.IsMatching) (v : V) :
    R.degree v ≤ (R.deleteEdges M.edgeSet).degree v + 1 := by
  classical
  let Q := R.deleteEdges M.edgeSet
  have hsub : R.neighborFinset v ⊆ Q.neighborFinset v ∪ M.spanningCoe.neighborFinset v := by
    intro w hw
    have hr : R.Adj v w := by simpa only [mem_neighborFinset] using hw
    by_cases hm : M.Adj v w
    · apply mem_union_right
      simpa only [mem_neighborFinset, Subgraph.spanningCoe_adj] using hm
    · apply mem_union_left
      have hq : Q.Adj v w := deleteEdges_adj.mpr ⟨hr, fun h ↦ hm (Subgraph.mem_edgeSet.mp h)⟩
      simpa only [mem_neighborFinset] using hq
  have hb : R.degree v ≤ Q.degree v + M.spanningCoe.degree v := by
    have h := (card_le_card hsub).trans (card_union_le _ _)
    simpa only [card_neighborFinset_eq_degree] using h
  exact hb.trans (Nat.add_le_add_left (matching_spanning_degree_le_one M hM v) _)

theorem delete_matching_has_cross_edge (R : _root_.SimpleGraph V)
    (M : G.Subgraph) (hM : M.IsMatching) (A B : Finset V) (hAB : Disjoint A B)
    (hcut : A.card < (R.between (A : Set V) (B : Set V)).edgeFinset.card) :
    ∃ x ∈ A, ∃ y ∈ B, (R.deleteEdges M.edgeSet).Adj x y := by
  classical
  by_contra hnone
  push Not at hnone
  have hle : R.between (A : Set V) (B : Set V) ≤
      M.spanningCoe.between (A : Set V) (B : Set V) := by
    intro x y hxy
    refine ⟨?_, hxy.2⟩
    by_contra hnot
    have hq : (R.deleteEdges M.edgeSet).Adj x y :=
      deleteEdges_adj.mpr ⟨hxy.1, fun h ↦ hnot (Subgraph.mem_edgeSet.mp h)⟩
    rcases hxy.2 with h | h
    · exact hnone x h.1 y h.2 hq
    · exact hnone y h.2 x h.1 hq.symm
  have hcard := card_le_card (edgeFinset_mono hle)
  have hsmall := matching_cut_card_le M hM A B hAB
  omega

end KnownDesign
end

section
namespace KnownDesign

open _root_.SimpleGraph

open scoped Classical

variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem neighbor_ncard_sup_of_disjoint [Finite V] (G H : _root_.SimpleGraph V)
    (hdis : Disjoint G H) (v : V) :
    ((G ⊔ H).neighborSet v).ncard = (G.neighborSet v).ncard + (H.neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite V
  rw [neighborSet_sup]
  exact Set.ncard_union_eq (disjoint_neighborSet.mpr hdis v)

omit [Fintype V] in
theorem base_reservoir_used_degree_identity [Finite V] (G R U : _root_.SimpleGraph V)
    (hRG : R ≤ G) (hUG : U ≤ G) (v : V) :
    ((G \ (R ⊔ U)).neighborSet v).ncard + (R.neighborSet v).ncard +
        (U.neighborSet v).ncard =
      (G.neighborSet v).ncard + ((R ⊓ U).neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite V
  rw [neighborSet_sdiff, neighborSet_sup, neighborSet_inf]
  have hsub : R.neighborSet v ∪ U.neighborSet v ⊆ G.neighborSet v := by
    intro w hw
    exact hw.elim (fun h ↦ hRG h) (fun h ↦ hUG h)
  have hcard := Set.ncard_union_add_ncard_inter (R.neighborSet v) (U.neighborSet v)
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_sdiff hsub]
  omega

omit [Fintype V] in
theorem matching_neighbor_ncard [Finite V] (G : _root_.SimpleGraph V) (M : G.Subgraph)
    (hM : M.IsMatching) (v : V) :
    (M.spanningCoe.neighborSet v).ncard = if v ∈ M.verts then 1 else 0 := by
  classical
  let := Fintype.ofFinite V
  by_cases hv : v ∈ M.verts
  · rw [if_pos hv]
    have hsmall : (M.spanningCoe.neighborSet v).ncard ≤ 1 := by
      apply Set.ncard_le_one_iff_subsingleton.mpr
      intro x hx y hy
      exact hM.eq_of_adj_left hx hy
    obtain ⟨w, hw, _⟩ := hM hv
    have hpos : 0 < (M.spanningCoe.neighborSet v).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw⟩
    omega
  · rw [if_neg hv]
    have hempty : M.spanningCoe.neighborSet v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hv (show M.Adj v w from hw).fst_mem
    rw [hempty, Set.ncard_empty]

omit [Fintype V] in
theorem reservoir_load_sup_matching [Finite V] (U R : _root_.SimpleGraph V)
    {G : _root_.SimpleGraph V} (M : G.Subgraph) (hdis : Disjoint U M.spanningCoe) (v : V) :
    (((U ⊔ M.spanningCoe) ⊓ R).neighborSet v).ncard =
      ((U ⊓ R).neighborSet v).ncard + ((M.spanningCoe ⊓ R).neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite V
  rw [inf_sup_right]
  exact neighbor_ncard_sup_of_disjoint _ _ (hdis.mono inf_le_left inf_le_left) v

omit [Fintype V] in
theorem matching_reservoir_increment_le_one [Finite V] (R : _root_.SimpleGraph V)
    {G : _root_.SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching) (v : V) :
    ((M.spanningCoe ⊓ R).neighborSet v).ncard ≤ 1 := by
  classical
  let := Fintype.ofFinite V
  have hsub : (M.spanningCoe ⊓ R).neighborSet v ⊆ M.spanningCoe.neighborSet v :=
    fun _ h ↦ h.1
  apply (Set.ncard_le_ncard hsub).trans
  rw [matching_neighbor_ncard G M hM]
  split_ifs <;> omega

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]

omit [Fintype V] in
theorem matching_family_degree [Finite V] (G : _root_.SimpleGraph V) (M : I → G.Subgraph)
    (hM : ∀ i, (M i).IsMatching)
    (hdis : Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe)) (v : V) :
    ((⨆ i, (M i).spanningCoe).neighborSet v).ncard =
      ∑ i : I, if v ∈ (M i).verts then 1 else 0 := by
  classical
  let := Fintype.ofFinite V
  rw [neighborSet_iSup, Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _) (fun i j hij ↦
    disjoint_neighborSet.mpr (hdis hij) v)]
  simp only [finsum_eq_sum_of_fintype, matching_neighbor_ncard G _ (hM _)]

omit [Fintype V] in
theorem matching_family_degree_add_absences [Finite V] (G : _root_.SimpleGraph V) (M : I →
  G.Subgraph)
    (hM : ∀ i, (M i).IsMatching)
    (hdis : Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe)) (v : V) :
    ((⨆ i, (M i).spanningCoe).neighborSet v).ncard +
      (∑ i : I, if v ∈ (M i).verts then 0 else 1) = Fintype.card I := by
  classical
  let := Fintype.ofFinite V
  rw [matching_family_degree G M hM hdis v, ← sum_add_distrib]
  have hper : ∀ i : I, (if v ∈ (M i).verts then 1 else 0) +
      (if v ∈ (M i).verts then 0 else 1) = 1 := by
    intro i
    split_ifs <;> rfl
  simp only [hper, sum_const, card_univ, smul_eq_mul, mul_one]

omit [Fintype V] in
theorem residual_degree_bound_after_matching_family [Finite V] (G : _root_.SimpleGraph V)
    (M : I → G.Subgraph) (hM : ∀ i, (M i).IsMatching)
    (hdis : Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe)) (D : ℕ)
    (hbudget : ∀ v, (G.neighborSet v).ncard +
      (∑ i : I, if v ∈ (M i).verts then 0 else 1) ≤ D + Fintype.card I) :
    ∀ v, ((G \ ⨆ i, (M i).spanningCoe).neighborSet v).ncard ≤ D := by
  classical
  let := Fintype.ofFinite V
  intro v
  have hU : (⨆ i, (M i).spanningCoe) ≤ G :=
    iSup_le (fun i _ _ h ↦ (show (M i).Adj _ _ from h).adj_sub)
  have hsub : (⨆ i, (M i).spanningCoe).neighborSet v ⊆ G.neighborSet v := fun _ h ↦ hU h
  have heq := Set.ncard_sdiff_add_ncard_of_subset hsub
  have hcovered := matching_family_degree_add_absences G M hM hdis v
  have hb := hbudget v
  rw [neighborSet_sdiff]
  omega

end KnownDesign
end

section
open Finset

namespace KnownDesign
namespace Vizing

noncomputable section

open scoped Classical

universe u

variable {V : Type u} [Fintype V]

abbrev PartialColoring (V : Type u) (K : Type*) := Sym2 V → Option K

def IsProper (G : SimpleGraph V) {K : Type*} (C : PartialColoring V K) : Prop :=
  ∀ ⦃u v w : V⦄ ⦃a : K⦄, G.Adj u v → G.Adj u w →
    C s(u, v) = some a → C s(u, w) = some a → v = w

def Missing (G : SimpleGraph V) {K : Type*} (C : PartialColoring V K)
    (v : V) (a : K) : Prop :=
  ∀ w, G.Adj v w → C s(v, w) ≠ some a

def coloredEdges (G : SimpleGraph V) {K : Type*} (C : PartialColoring V K) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ (C e).isSome

@[simp] lemma mem_coloredEdges (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K) (e : Sym2 V) :
    e ∈ coloredEdges G C ↔ e ∈ G.edgeSet ∧ (C e).isSome := by
  simp [coloredEdges]

omit [Fintype V] in
lemma missing_iff_not_exists (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K) (v : V) (a : K) :
    Missing G C v a ↔ ¬ ∃ w, G.Adj v w ∧ C s(v, w) = some a := by
  simp only [Missing, not_exists, not_and]

lemma exists_missing (G : SimpleGraph V) (D : ℕ)
    (hdegree : ∀ v, G.degree v ≤ D)
    {C : PartialColoring V (Fin (D + 1))} (u : V) :
    ∃ a : Fin (D + 1), Missing G C u a := by
  by_contra h
  simp only [not_exists] at h
  have hpresent : ∀ a : Fin (D + 1),
      ∃ w, G.Adj u w ∧ C s(u, w) = some a := by
    intro a
    exact Classical.not_not.mp ((missing_iff_not_exists G C u a).not.mp (h a))
  choose f hf using hpresent
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    by_contra habval
    have hab' : a ≠ b := by
      intro heq
      exact habval (congrArg Fin.val heq)
    have hsame : C s(u, f a) = some b := by simpa [hab] using (hf b).2
    have habsome : (some a : Option (Fin (D + 1))) = some b :=
      (hf a).2.symm.trans hsame
    exact hab' (Option.some.inj habsome)
  have hcard : D + 1 ≤ G.degree u := by
    let F : Fin (D + 1) → G.neighborFinset u := fun a ↦
      ⟨f a, (G.mem_neighborFinset u (f a)).2 (hf a).1⟩
    have hFinj : Function.Injective F := fun a b heq ↦ by
      apply hfinj
      exact congrArg Subtype.val heq
    have := Fintype.card_le_of_injective F hFinj
    simpa only [Fintype.card_fin, Fintype.card_coe, SimpleGraph.degree] using this
  exact (Nat.not_succ_le_self D) (by
    simpa only [Nat.succ_eq_add_one] using hcard.trans (hdegree u))

def bichromGraph (G : SimpleGraph V) {K : Type*} (C : PartialColoring V K)
    (a b : K) : SimpleGraph V :=
  SimpleGraph.fromRel fun v w ↦
    G.Adj v w ∧ (C s(v, w) = some a ∨ C s(v, w) = some b)

omit [Fintype V] in
@[simp] lemma bichromGraph_adj (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K) (a b : K) (v w : V) :
    (bichromGraph G C a b).Adj v w ↔
      G.Adj v w ∧ (C s(v, w) = some a ∨ C s(v, w) = some b) := by
  simp only [bichromGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (h | h)⟩
    · exact h
    · exact ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩
  · intro h
    exact ⟨h.1.ne, Or.inl h⟩

lemma bichromGraph_degree_le_two (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K) (hC : IsProper G C) (a b : K) (v : V) :
    (bichromGraph G C a b).degree v ≤ 2 := by
  let f : (bichromGraph G C a b).neighborFinset v → Fin 2 := fun w ↦
    if C s(v, w.1) = some a then 0 else 1
  have hf : Function.Injective f := by
    intro w z hwz
    apply Subtype.ext
    have hw := (bichromGraph_adj G C a b v w.1).1
      ((bichromGraph G C a b).mem_neighborFinset v w.1 |>.1 w.2)
    have hz := (bichromGraph_adj G C a b v z.1).1
      ((bichromGraph G C a b).mem_neighborFinset v z.1 |>.1 z.2)
    by_cases hwa : C s(v, w.1) = some a
    · have hza : C s(v, z.1) = some a := by
        by_contra hn
        have hw0 : f w = 0 := by simp [f, hwa]
        have hz1 : f z = 1 := by simp [f, hn]
        omega
      exact hC hw.1 hz.1 hwa hza
    · have hwb : C s(v, w.1) = some b := hw.2.resolve_left hwa
      have hza : ¬ C s(v, z.1) = some a := by
        by_contra hz'
        have hw1 : f w = 1 := by simp [f, hwa]
        have hz0 : f z = 0 := by simp [f, hz']
        omega
      have hzb : C s(v, z.1) = some b := hz.2.resolve_left hza
      exact hC hw.1 hz.1 hwb hzb
  simpa only [SimpleGraph.degree, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective f hf

lemma bichromGraph_degree_le_one_of_missing (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K) (hC : IsProper G C) {a b : K} {v : V}
    (ha : Missing G C v a) :
    (bichromGraph G C a b).degree v ≤ 1 := by
  by_contra hdeg
  have htwo : 2 ≤ (bichromGraph G C a b).degree v := by omega
  obtain ⟨w, hw, z, hz, hwz⟩ :=
    Finset.one_lt_card.1 (by simpa only [SimpleGraph.degree, Nat.lt_iff_add_one_le] using htwo)
  have hwB := (bichromGraph_adj G C a b v w).1
    ((bichromGraph G C a b).mem_neighborFinset v w |>.1 hw)
  have hzB := (bichromGraph_adj G C a b v z).1
    ((bichromGraph G C a b).mem_neighborFinset v z |>.1 hz)
  have hwc : C s(v, w) = some b := hwB.2.resolve_left (ha w hwB.1)
  have hzc : C s(v, z) = some b := hzB.2.resolve_left (ha z hzB.1)
  exact hwz (hC hwB.1 hzB.1 hwc hzc)

lemma not_three_endpoints {H : SimpleGraph V} (hconn : H.Connected)
    (hmax : ∀ v, H.degree v ≤ 2) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : H.degree x ≤ 1) (hy : H.degree y ≤ 1) (hz : H.degree z ≤ 1) : False := by
  let S : Finset V := {x, y, z}
  have hScard : S.card = 3 := by simp [S, hxy, hxz, hyz]
  have hpoint : ∀ v ∈ (univ : Finset V),
      H.degree v + (if v ∈ S then 1 else 0) ≤ 2 := by
    intro v _
    by_cases hv : v ∈ S
    · simp only [S, mem_insert, mem_singleton] at hv
      rcases hv with (rfl | rfl | rfl)
      · rw [if_pos (by simp [S])]
        omega
      · rw [if_pos (by simp [S])]
        omega
      · rw [if_pos (by simp [S])]
        omega
    · simp [hv, hmax v]
  have hsum := Finset.sum_le_sum hpoint
  have hindicator : (∑ v : V, if v ∈ S then 1 else 0) = S.card := by simp
  have hconst : (∑ _v : V, 2) = 2 * Fintype.card V := by simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib, hindicator, hconst, hScard] at hsum
  have hupper : (∑ v, H.degree v) + 3 ≤ 2 * Fintype.card V := hsum
  have hlower : Fintype.card V ≤ H.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] using
      hconn.card_vert_le_card_edgeSet_add_one
  have hhandshake := H.sum_degrees_eq_twice_card_edges
  omega

omit [Fintype V] in

lemma bichrom_component_not_three_missing [Finite V] (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K) (hC : IsProper G C) {a b : K}
    (Q : (bichromGraph G C a b).ConnectedComponent)
    {x y z : V} (hxQ : x ∈ Q.supp) (hyQ : y ∈ Q.supp) (hzQ : z ∈ Q.supp)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : Missing G C x a) (hy : Missing G C y b)
    (hz : Missing G C z b) : False := by
  classical
  let := Fintype.ofFinite V
  let B := bichromGraph G C a b
  let xx : Q := ⟨x, hxQ⟩
  let yy : Q := ⟨y, hyQ⟩
  let zz : Q := ⟨z, hzQ⟩
  have hdegree (v : Q) : Q.toSimpleGraph.degree v = B.degree v.1 := by
    letI : DecidablePred (fun u => u ∈ Q.supp) := fun _ => Classical.propDecidable _
    apply B.degree_induce_of_neighborSet_subset
    intro w hw
    exact Q.mem_supp_of_adj_mem_supp v.2 hw
  have hBcomm : bichromGraph G C a b = bichromGraph G C b a := by
    ext v w
    simp only [bichromGraph_adj]
    tauto
  apply not_three_endpoints Q.connected_toSimpleGraph
      (fun v ↦ (hdegree v).trans_le
        (bichromGraph_degree_le_two G C hC a b v.1))
      (x := xx) (y := yy) (z := zz)
      (by simpa [xx, yy] using hxy) (by simpa [xx, zz] using hxz)
      (by simpa [yy, zz] using hyz)
  · rw [hdegree]
    exact bichromGraph_degree_le_one_of_missing G C hC hx
  · rw [hdegree]
    change (bichromGraph G C a b).degree y ≤ 1
    have hd := bichromGraph_degree_le_one_of_missing G C hC (a := b) (b := a) hy
    exact (congrArg (fun H : SimpleGraph V ↦ H.degree y) hBcomm).trans_le hd
  · rw [hdegree]
    change (bichromGraph G C a b).degree z ≤ 1
    have hd := bichromGraph_degree_le_one_of_missing G C hC (a := b) (b := a) hz
    exact (congrArg (fun H : SimpleGraph V ↦ H.degree z) hBcomm).trans_le hd

def Touches (S : Set V) (e : Sym2 V) : Prop := ∃ v, v ∈ S ∧ v ∈ e

omit [Fintype V] in
@[simp] lemma touches_s (S : Set V) (u v : V) :
    Touches S s(u, v) ↔ u ∈ S ∨ v ∈ S := by
  constructor
  · rintro ⟨w, hwS, hw⟩
    rcases Sym2.mem_iff.mp hw with (rfl | rfl)
    · exact Or.inl hwS
    · exact Or.inr hwS
  · rintro (hu | hv)
    · exact ⟨u, hu, Sym2.mem_mk_left u v⟩
    · exact ⟨v, hv, Sym2.mem_mk_right u v⟩

def swapOption {K : Type*} [DecidableEq K] (a b : K) (o : Option K) : Option K :=
  o.map (Equiv.swap a b)

lemma swapOption_injective {K : Type*} [DecidableEq K] (a b : K) :
    Function.Injective (swapOption a b) := by
  exact Option.map_injective (Equiv.swap a b).injective

@[simp] lemma swapOption_none {K : Type*} [DecidableEq K] (a b : K) :
    swapOption a b none = none := rfl

@[simp] lemma swapOption_some_left {K : Type*} [DecidableEq K] (a b : K) :
    swapOption a b (some a) = some b := by simp [swapOption]

@[simp] lemma swapOption_some_right {K : Type*} [DecidableEq K] (a b : K) :
    swapOption a b (some b) = some a := by simp [swapOption]

lemma swapOption_fixed {K : Type*} [DecidableEq K] {a b : K} {o : Option K}
    (ha : o ≠ some a) (hb : o ≠ some b) : swapOption a b o = o := by
  rcases o with (_ | k)
  · rfl
  · simp only [swapOption, Option.map_some, Option.some.injEq]
    exact Equiv.swap_apply_of_ne_of_ne (by simpa using ha) (by simpa using hb)

def kempeSwapOn (G : SimpleGraph V) {K : Type*} [DecidableEq K] (C : PartialColoring V K)
    (a b : K) (Q : (bichromGraph G C a b).ConnectedComponent) :
    PartialColoring V K := fun e ↦
  if Touches Q.supp e then swapOption a b (C e) else C e

omit [Fintype V] in
lemma kempeSwapOn_incident_of_mem [Finite V] (G : SimpleGraph V) {K : Type*} [DecidableEq K]
    (C : PartialColoring V K) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) {v w : V}
    (hv : v ∈ Q.supp) :
    kempeSwapOn G C a b Q s(v, w) = swapOption a b (C s(v, w)) := by
  classical
  let := Fintype.ofFinite V
  simp [kempeSwapOn, hv]

omit [Fintype V] in
lemma kempeSwapOn_incident_of_not_mem [Finite V] (G : SimpleGraph V) {K : Type*}
    [DecidableEq K] (C : PartialColoring V K) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) {v w : V}
    (hv : v ∉ Q.supp) (hvw : G.Adj v w) :
    kempeSwapOn G C a b Q s(v, w) = C s(v, w) := by
  classical
  let := Fintype.ofFinite V
  rw [kempeSwapOn]
  split_ifs with ht
  · rw [touches_s] at ht
    have hw : w ∈ Q.supp := ht.resolve_left hv
    apply swapOption_fixed
    · intro hc
      have hB : (bichromGraph G C a b).Adj w v :=
        (bichromGraph_adj G C a b w v).2
          ⟨hvw.symm, Or.inl (by simpa [Sym2.eq_swap] using hc)⟩
      exact hv (Q.mem_supp_of_adj_mem_supp hw hB)
    · intro hc
      have hB : (bichromGraph G C a b).Adj w v :=
        (bichromGraph_adj G C a b w v).2
          ⟨hvw.symm, Or.inr (by simpa [Sym2.eq_swap] using hc)⟩
      exact hv (Q.mem_supp_of_adj_mem_supp hw hB)
  · rfl

omit [Fintype V] in
lemma kempeSwapOn_proper [Finite V] (G : SimpleGraph V) {K : Type*} [DecidableEq K]
    (C : PartialColoring V K) (hC : IsProper G C) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) :
    IsProper G (kempeSwapOn G C a b Q) := by
  classical
  let := Fintype.ofFinite V
  intro u v w k huv huw hvcolor hwcolor
  by_cases hu : u ∈ Q.supp
  · rw [kempeSwapOn_incident_of_mem G C a b Q hu] at hvcolor hwcolor
    have hold : C s(u, v) = C s(u, w) :=
      swapOption_injective a b (hvcolor.trans hwcolor.symm)
    rcases hval : C s(u, v) with (_ | l)
    · simp [hval] at hvcolor
    · exact hC huv huw hval (hold ▸ hval)
  · rw [kempeSwapOn_incident_of_not_mem G C a b Q hu huv] at hvcolor
    rw [kempeSwapOn_incident_of_not_mem G C a b Q hu huw] at hwcolor
    exact hC huv huw hvcolor hwcolor

lemma coloredEdges_kempeSwapOn (G : SimpleGraph V) {K : Type*} [DecidableEq K]
    (C : PartialColoring V K) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) :
    coloredEdges G (kempeSwapOn G C a b Q) = coloredEdges G C := by
  ext e
  simp only [mem_coloredEdges, and_congr_right_iff]
  intro _
  rw [kempeSwapOn]
  split_ifs
  · rcases C e with (_ | k) <;> simp [swapOption]
  · rfl

omit [Fintype V] in
lemma missing_kempeSwapOn_of_not_mem [Finite V] (G : SimpleGraph V) {K : Type*}
    [DecidableEq K] (C : PartialColoring V K) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) {v : V} {k : K}
    (hv : v ∉ Q.supp) (hk : Missing G C v k) :
    Missing G (kempeSwapOn G C a b Q) v k := by
  classical
  let := Fintype.ofFinite V
  intro w hvw
  rw [kempeSwapOn_incident_of_not_mem G C a b Q hv hvw]
  exact hk w hvw

structure Fan (G : SimpleGraph V) {K : Type*} (C : PartialColoring V K)
    (x y : V) (n : ℕ) where
  vert : Fin (n + 1) → V
  injective : Function.Injective vert
  first : vert 0 = y
  adj : ∀ i, G.Adj x (vert i)
  step : ∀ i : Fin n, ∃ a : K,
    C s(x, vert i.succ) = some a ∧ Missing G C (vert i.castSucc) a

namespace Fan

variable {G : SimpleGraph V} {K : Type*} {C : PartialColoring V K} {x y : V}

def singleton (hxy : G.Adj x y) : Fan G C x y 0 where
  vert _ := y
  injective := fun i j _ ↦ Fin.eq_zero i |>.trans (Fin.eq_zero j).symm
  first := rfl
  adj _ := hxy
  step i := Fin.elim0 i

omit [Fintype V] in
lemma center_ne (F : Fan G C x y n) (i : Fin (n + 1)) : x ≠ F.vert i :=
  (F.adj i).ne

omit [Fintype V] in
lemma edge_injective [Finite V] (F : Fan G C x y n) :
    Function.Injective (fun i ↦ s(x, F.vert i)) := by
  classical
  let := Fintype.ofFinite V
  intro i j hij
  apply F.injective
  rw [Sym2.eq_iff] at hij
  rcases hij with (h | h)
  · exact h.2
  · exact (F.center_ne j h.1).elim

def snoc (F : Fan G C x y n) (z : V) (hz : z ∉ Set.range F.vert)
    (hxz : G.Adj x z) (a : K) (hcolor : C s(x, z) = some a)
    (hmissing : Missing G C (F.vert (Fin.last n)) a) :
    Fan G C x y (n + 1) where
  vert := Fin.lastCases z F.vert
  injective := by
    intro i j
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;>
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · intro _
      rfl
    · intro h
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact (hz ⟨j, h.symm⟩).elim
    · intro h
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact (hz ⟨i, h⟩).elim
    · intro h
      simp only [Fin.lastCases_castSucc] at h
      exact congrArg Fin.castSucc (F.injective h)
  first := by
    change Fin.lastCases z F.vert (Fin.castSucc (0 : Fin (n + 1))) = y
    simpa only [Fin.lastCases_castSucc] using F.first
  adj := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.lastCases_last] using hxz
    · simpa only [Fin.lastCases_castSucc] using F.adj j
  step := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · refine ⟨a, ?_, ?_⟩
      · simpa only [Fin.succ_last, Fin.lastCases_last] using hcolor
      · simpa only [Fin.lastCases_castSucc] using hmissing
    · obtain ⟨b, hb, hmiss⟩ := F.step j
      refine ⟨b, ?_, ?_⟩
      · simpa only [Fin.succ_castSucc, Fin.lastCases_castSucc] using hb
      · simpa only [Fin.lastCases_castSucc] using hmiss

end Fan

omit [Fintype V] in

lemma exists_maximal_fan [Finite V] (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K) {x y : V} (hxy : G.Adj x y) :
    ∃ n, ∃ F : Fan G C x y n,
      ∀ z, G.Adj x z → z ∉ Set.range F.vert →
        ∀ a, C s(x, z) = some a → ¬Missing G C (F.vert (Fin.last n)) a := by
  classical
  let := Fintype.ofFinite V
  let sizes : Finset ℕ := (range (Fintype.card V + 1)).filter fun n ↦
    Nonempty (Fan G C x y n)
  have hsizes : sizes.Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_filter]
    exact ⟨mem_range.2 (Nat.zero_lt_succ _), ⟨Fan.singleton (C := C) hxy⟩⟩
  let n := sizes.max' hsizes
  have hnmem : n ∈ sizes := max'_mem sizes hsizes
  have hnfan : Nonempty (Fan G C x y n) := (mem_filter.1 hnmem).2
  let F := hnfan.some
  refine ⟨n, F, ?_⟩
  intro z hxz hz a hcolor hmissing
  let F' := F.snoc z hz hxz a hcolor hmissing
  have hinjcard : n + 2 ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective F'.vert F'.injective
  have hsuccmem : n + 1 ∈ sizes := by
    rw [mem_filter]
    exact ⟨mem_range.2 (by omega), ⟨F'⟩⟩
  have hle : n + 1 ≤ n := by
    simpa only [n] using le_max' sizes (n + 1) hsuccmem
  omega

end
end Vizing
end KnownDesign
end

section
namespace KnownDesign.Vizing

open Finset

variable {V K : Type*} [Fintype V]

omit [Fintype V] in

theorem proper_of_star_recoloring (G : SimpleGraph V) (C D : PartialColoring V K)
    (hC : IsProper G C) (x : V)
    (houtside : ∀ u v, u ≠ x → v ≠ x → D s(u, v) = C s(u, v))
    (hcenter : ∀ v w a, G.Adj x v → G.Adj x w →
      D s(x, v) = some a → D s(x, w) = some a → v = w)
    (hlocal : ∀ v a, D s(x, v) = some a → C s(x, v) = some a ∨ Missing G C v a) :
    IsProper G D := by
  intro u v w a huv huw hvc hwc
  by_cases hux : u = x
  · subst u
    exact hcenter v w a huv huw hvc hwc
  · by_cases hvx : v = x
    · subst v
      by_cases hwx : w = x
      · exact hwx.symm
      · rw [houtside u w hux hwx] at hwc
        have hxc : D s(x, u) = some a := by simpa only [Sym2.eq_swap] using hvc
        rcases hlocal u a hxc with hold | hmiss
        · apply hC huv huw _ hwc
          simpa only [Sym2.eq_swap] using hold
        · exact (hmiss w huw hwc).elim
    · by_cases hwx : w = x
      · subst w
        rw [houtside u v hux hvx] at hvc
        have hxc : D s(x, u) = some a := by simpa only [Sym2.eq_swap] using hwc
        rcases hlocal u a hxc with hold | hmiss
        · apply hC huv huw hvc
          simpa only [Sym2.eq_swap] using hold
        · exact (hmiss v huv hvc).elim
      · rw [houtside u v hux hvx] at hvc
        rw [houtside u w hux hwx] at hwc
        exact hC huv huw hvc hwc

namespace Fan

variable {G : SimpleGraph V} {C : PartialColoring V K} {x y : V} {n : ℕ}

noncomputable def recolorWith (F : Fan G C x y n) (values : Fin (n + 1) → Option K) :
    PartialColoring V K := Function.extend (fun i ↦ s(x, F.vert i)) values C

omit [Fintype V] in
theorem recolorWith_spoke [Finite V] (F : Fan G C x y n) (values : Fin (n + 1) → Option K)
    (i : Fin (n + 1)) : F.recolorWith values s(x, F.vert i) = values i := by
  classical
  let := Fintype.ofFinite V
  exact F.edge_injective.extend_apply values C i

omit [Fintype V] in
theorem recolorWith_outside (F : Fan G C x y n) (values : Fin (n + 1) → Option K)
    (u v : V) (hux : u ≠ x) (hvx : v ≠ x) :
    F.recolorWith values s(u, v) = C s(u, v) := by
  apply Function.extend_apply'
  rintro ⟨i, hi⟩
  rcases Sym2.eq_iff.mp hi with hi | hi
  · exact hux hi.1.symm
  · exact hvx hi.1.symm

omit [Fintype V] in
theorem recolorWith_nonspoke [Finite V] (F : Fan G C x y n) (values : Fin (n + 1) → Option K)
    (v : V) (hv : v ∉ Set.range F.vert) : F.recolorWith values s(x, v) = C s(x, v) := by
  classical
  let := Fintype.ofFinite V
  apply Function.extend_apply'
  rintro ⟨i, hi⟩
  rcases Sym2.eq_iff.mp hi with hi | hi
  · exact hv ⟨i, hi.2⟩
  · exact F.center_ne i hi.2.symm

omit [Fintype V] in

theorem recolorWith_proper [Finite V] (F : Fan G C x y n) (values : Fin (n + 1) → Option K)
    (hC : IsProper G C)
    (hinj : ∀ i j a, values i = some a → values j = some a → i = j)
    (hmissing : ∀ i a, values i = some a → Missing G C (F.vert i) a)
    (havoid : ∀ i v a, v ∉ Set.range F.vert → G.Adj x v →
      values i = some a → C s(x, v) ≠ some a) : IsProper G (F.recolorWith values) := by
  classical
  let := Fintype.ofFinite V
  apply proper_of_star_recoloring G C (F.recolorWith values) hC x
  · exact F.recolorWith_outside values
  · intro v w a hxv hxw hvc hwc
    by_cases hv : v ∈ Set.range F.vert
    · obtain ⟨i, rfl⟩ := hv
      rw [F.recolorWith_spoke] at hvc
      by_cases hw : w ∈ Set.range F.vert
      · obtain ⟨j, rfl⟩ := hw
        rw [F.recolorWith_spoke] at hwc
        exact congrArg F.vert (hinj i j a hvc hwc)
      · rw [F.recolorWith_nonspoke values w hw] at hwc
        exact (havoid i w a hw hxw hvc hwc).elim
    · rw [F.recolorWith_nonspoke values v hv] at hvc
      by_cases hw : w ∈ Set.range F.vert
      · obtain ⟨j, rfl⟩ := hw
        rw [F.recolorWith_spoke] at hwc
        exact (havoid j v a hv hxv hwc hvc).elim
      · rw [F.recolorWith_nonspoke values w hw] at hwc
        exact hC hxv hxw hvc hwc
  · intro v a hvc
    by_cases hv : v ∈ Set.range F.vert
    · obtain ⟨i, rfl⟩ := hv
      rw [F.recolorWith_spoke] at hvc
      exact Or.inr (hmissing i a hvc)
    · exact Or.inl ((F.recolorWith_nonspoke values v hv).symm.trans hvc)

end Fan

end KnownDesign.Vizing
end

section
namespace KnownDesign.Vizing.Fan

open Finset

variable {V K : Type*} [Fintype V] {G : SimpleGraph V}
  {C : PartialColoring V K} {x y : V} {n : ℕ}

def rotationValues (F : Fan G C x y n) (a : K) : Fin (n + 1) → Option K :=
  Fin.lastCases (some a) (fun i : Fin n ↦ C s(x, F.vert i.succ))

omit [Fintype V] in
@[simp] theorem rotationValues_last (F : Fan G C x y n) (a : K) :
    F.rotationValues a (Fin.last n) = some a := Fin.lastCases_last ..

omit [Fintype V] in
@[simp] theorem rotationValues_castSucc (F : Fan G C x y n) (a : K) (i : Fin n) :
    F.rotationValues a i.castSucc = C s(x, F.vert i.succ) := Fin.lastCases_castSucc ..

omit [Fintype V] in
theorem rotationValues_isSome [Finite V] (F : Fan G C x y n) (a : K) (i : Fin (n + 1)) :
    (F.rotationValues a i).isSome := by
  classical
  let := Fintype.ofFinite V
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · obtain ⟨b, hb, _⟩ := F.step j
    simp [hb]

omit [Fintype V] in
theorem rotation_proper [Finite V] (F : Fan G C x y n) (hC : IsProper G C) (a : K)
    (hax : Missing G C x a) (halast : Missing G C (F.vert (Fin.last n)) a) :
    IsProper G (F.recolorWith (F.rotationValues a)) := by
  classical
  let := Fintype.ofFinite V
  apply F.recolorWith_proper _ hC
  · intro i j b
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;>
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · intro _ _
      rfl
    · intro hi hj
      simp only [rotationValues_last, Option.some.injEq] at hi
      rw [← hi] at hj
      exact (hax (F.vert j.succ) (F.adj j.succ)
        (by simpa only [rotationValues_castSucc] using hj)).elim
    · intro hi hj
      simp only [rotationValues_last, Option.some.injEq] at hj
      rw [← hj] at hi
      exact (hax (F.vert i.succ) (F.adj i.succ)
        (by simpa only [rotationValues_castSucc] using hi)).elim
    · intro hi hj
      simp only [rotationValues_castSucc] at hi hj
      have hverts := hC (F.adj i.succ) (F.adj j.succ) hi hj
      exact congrArg Fin.castSucc (Fin.succ_inj.mp (F.injective hverts))
  · intro i b
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro h
      have hab : a = b := Option.some.inj (by simpa using h)
      exact hab ▸ halast
    · intro h
      obtain ⟨b₀, hb₀, hmissing⟩ := F.step j
      have hb : b₀ = b := Option.some.inj (hb₀.symm.trans
        (by simpa only [rotationValues_castSucc] using h))
      exact hb ▸ hmissing
  · intro i v b hv hxv
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro h hcolor
      have hab : a = b := Option.some.inj (by simpa using h)
      exact hax v hxv (hab ▸ hcolor)
    · intro h hcolor
      have hspoke : C s(x, F.vert j.succ) = some b := by
        simpa only [rotationValues_castSucc] using h
      exact hv ⟨j.succ, hC (F.adj j.succ) hxv hspoke hcolor⟩

theorem recolorWith_increases (F : Fan G C x y n)
    (values : Fin (n + 1) → Option K) (hvalues : ∀ i, (values i).isSome)
    (hzero : C s(x, y) = none) :
    (coloredEdges G C).card < (coloredEdges G (F.recolorWith values)).card := by
  classical
  have hsub : coloredEdges G C ⊆ coloredEdges G (F.recolorWith values) := by
    intro e he
    obtain ⟨heG, heC⟩ := (mem_coloredEdges G C e).mp he
    apply (mem_coloredEdges G (F.recolorWith values) e).mpr
    refine ⟨heG, ?_⟩
    by_cases hspoke : ∃ i, s(x, F.vert i) = e
    · obtain ⟨i, rfl⟩ := hspoke
      rw [F.recolorWith_spoke]
      exact hvalues i
    · have hsame : F.recolorWith values e = C e := Function.extend_apply' values C e hspoke
      simpa only [hsame] using heC
  have hnew : s(x, F.vert 0) ∈ coloredEdges G (F.recolorWith values) := by
    apply (mem_coloredEdges G (F.recolorWith values) _).mpr
    refine ⟨F.adj 0, ?_⟩
    rw [F.recolorWith_spoke]
    exact hvalues 0
  have hold : s(x, F.vert 0) ∉ coloredEdges G C := by
    simp [mem_coloredEdges, F.first, hzero]
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hold (heq.symm ▸ hnew)⟩

theorem exists_rotation_improvement (F : Fan G C x y n) (hC : IsProper G C)
    (hzero : C s(x, y) = none) (a : K) (hax : Missing G C x a)
    (halast : Missing G C (F.vert (Fin.last n)) a) :
    ∃ D : PartialColoring V K, IsProper G D ∧ (coloredEdges G C).card < (coloredEdges G D).card :=
  ⟨F.recolorWith (F.rotationValues a), F.rotation_proper hC a hax halast,
    F.recolorWith_increases _ (F.rotationValues_isSome a) hzero⟩

def initialSegment (F : Fan G C x y n) (j : Fin (n + 1)) : Fan G C x y j.val where
  vert i := F.vert (Fin.castLE (Nat.succ_le_of_lt j.isLt) i)
  injective := by
    intro i k hik
    apply Fin.ext
    exact congrArg (fun t : Fin (n + 1) ↦ t.val) (F.injective hik)
  first := by simpa using F.first
  adj i := F.adj _
  step i := F.step ⟨i.val, i.isLt.trans_le (Nat.le_of_lt_succ j.isLt)⟩

omit [Fintype V] in
@[simp] theorem initialSegment_last (F : Fan G C x y n) (j : Fin (n + 1)) :
    (F.initialSegment j).vert (Fin.last j.val) = F.vert j := by
  apply congrArg F.vert
  exact Fin.ext rfl

end KnownDesign.Vizing.Fan
end

section
namespace KnownDesign.Vizing

variable {V K : Type*} [Fintype V] [DecidableEq K]

omit [Fintype V] in
theorem missing_kempeSwapOn_right_of_mem [Finite V] (G : SimpleGraph V)
    (C : PartialColoring V K) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) {v : V}
    (hv : v ∈ Q.supp) (hb : Missing G C v b) :
    Missing G (kempeSwapOn G C a b Q) v a := by
  classical
  let := Fintype.ofFinite V
  intro w hvw
  rw [kempeSwapOn_incident_of_mem G C a b Q hv]
  intro h
  have hsame : swapOption a b (C s(v, w)) = swapOption a b (some b) := by simpa using h
  exact hb w hvw (swapOption_injective a b hsame)

omit [Fintype V] in
theorem missing_kempeSwapOn_fixed [Finite V] (G : SimpleGraph V)
    (C : PartialColoring V K) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) {v : V} {k : K}
    (hka : k ≠ a) (hkb : k ≠ b) (hk : Missing G C v k) :
    Missing G (kempeSwapOn G C a b Q) v k := by
  classical
  let := Fintype.ofFinite V
  by_cases hv : v ∈ Q.supp
  · intro w hvw
    rw [kempeSwapOn_incident_of_mem G C a b Q hv]
    intro h
    have hfixed : swapOption a b (some k) = some k :=
      swapOption_fixed (by simpa using hka) (by simpa using hkb)
    exact hk w hvw (swapOption_injective a b (h.trans hfixed.symm))
  · exact missing_kempeSwapOn_of_not_mem G C a b Q hv hk

omit [DecidableEq K] [Fintype V] in

theorem exists_component_avoiding_center [Finite V] (G : SimpleGraph V)
    (C : PartialColoring V K) (hC : IsProper G C) (a b : K) (x u v : V)
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (hax : Missing G C x a) (hbu : Missing G C u b) (hbv : Missing G C v b) :
    ∃ Q : (bichromGraph G C a b).ConnectedComponent,
      x ∉ Q.supp ∧ (u ∈ Q.supp ∨ v ∈ Q.supp) := by
  classical
  let := Fintype.ofFinite V
  let B := bichromGraph G C a b
  let Qx := B.connectedComponentMk x
  by_cases hu : u ∈ Qx.supp
  · have hv : v ∉ Qx.supp := fun hv ↦
      bichrom_component_not_three_missing G C hC Qx (by rfl) hu hv hxu hxv huv hax hbu hbv
    refine ⟨B.connectedComponentMk v, ?_, Or.inr (by rfl)⟩
    intro hx
    apply hv
    change B.connectedComponentMk x = B.connectedComponentMk v at hx
    change B.connectedComponentMk v = B.connectedComponentMk x
    exact hx.symm
  · refine ⟨B.connectedComponentMk u, ?_, Or.inl (by rfl)⟩
    intro hx
    apply hu
    change B.connectedComponentMk x = B.connectedComponentMk u at hx
    change B.connectedComponentMk u = B.connectedComponentMk x
    exact hx.symm

namespace Fan

variable {G : SimpleGraph V} {C : PartialColoring V K} {x y : V} {n : ℕ}

def afterKempe (F : Fan G C x y n) (a b : K)
    (Q : (bichromGraph G C a b).ConnectedComponent) (hx : x ∉ Q.supp)
    (hax : Missing G C x a)
    (hbeta : ∀ i : Fin n, C s(x, F.vert i.succ) = some b → F.vert i.castSucc ∉ Q.supp) :
    Fan G (kempeSwapOn G C a b Q) x y n where
  vert := F.vert
  injective := F.injective
  first := F.first
  adj := F.adj
  step i := by
    obtain ⟨k, hk, hmissing⟩ := F.step i
    refine ⟨k, ?_, ?_⟩
    · rw [kempeSwapOn_incident_of_not_mem G C a b Q hx (F.adj i.succ)]
      exact hk
    · have hka : k ≠ a := by
        intro h
        exact hax (F.vert i.succ) (F.adj i.succ) (h ▸ hk)
      by_cases hkb : k = b
      · subst k
        exact missing_kempeSwapOn_of_not_mem G C a b Q (hbeta i hk) hmissing
      · exact missing_kempeSwapOn_fixed G C a b Q hka hkb hmissing

end Fan

end KnownDesign.Vizing
end

section
namespace KnownDesign.Vizing

open Finset

open scoped Classical

variable {V : Type*} [Fintype V]

theorem exists_improvement_of_missing_neighbors (G : SimpleGraph V) {K : Type*}
    (C : PartialColoring V K)
    (hC : IsProper G C) (x y : V) (hxy : G.Adj x y) (hzero : C s(x, y) = none)
    (hxmissing : ∃ a, Missing G C x a)
    (hneighmissing : ∀ v, G.Adj x v → ∃ a, Missing G C v a) :
    ∃ C' : PartialColoring V K, IsProper G C' ∧
      (coloredEdges G C).card < (coloredEdges G C').card := by
  classical
  obtain ⟨a, hax⟩ := hxmissing
  obtain ⟨n, F, hmax⟩ := exists_maximal_fan G C hxy
  obtain ⟨b, hblast⟩ := hneighmissing (F.vert (Fin.last n)) (F.adj _)
  by_cases hbx : Missing G C x b
  · exact F.exists_rotation_improvement hC hzero b hbx hblast
  · obtain ⟨z, hxz, hzb⟩ := Classical.not_not.mp
      ((missing_iff_not_exists G C x b).not.mp hbx)
    have hz : z ∈ Set.range F.vert := by
      by_contra hz
      exact hmax z hxz hz b hzb hblast
    obtain ⟨j, rfl⟩ := hz
    have hj : j ≠ 0 := by
      intro hj
      have hnone : C s(x, F.vert j) = none := by simpa [hj, F.first] using hzero
      rw [hnone] at hzb
      contradiction
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    have hbprev : Missing G C (F.vert k.castSucc) b := by
      obtain ⟨b₀, hb₀, hmissing⟩ := F.step k
      have hb : b₀ = b := Option.some.inj (hb₀.symm.trans hzb)
      exact hb ▸ hmissing
    have hdistinct : F.vert k.castSucc ≠ F.vert (Fin.last n) := by
      intro h
      have hi := F.injective h
      have hval := congrArg (fun i : Fin (n + 1) ↦ i.val) hi
      have hk := k.isLt
      change k.val = n at hval
      omega
    obtain ⟨Q, hxQ, hQ⟩ := exists_component_avoiding_center G C hC a b x
      (F.vert k.castSucc) (F.vert (Fin.last n)) (F.center_ne _) (F.center_ne _)
      hdistinct hax hbprev hblast
    let C₁ := kempeSwapOn G C a b Q
    have hC₁ : IsProper G C₁ := kempeSwapOn_proper G C hC a b Q
    have hax₁ : Missing G C₁ x a := missing_kempeSwapOn_of_not_mem G C a b Q hxQ hax
    have hzero₁ : C₁ s(x, y) = none := by
      change kempeSwapOn G C a b Q s(x, y) = none
      rw [kempeSwapOn_incident_of_not_mem G C a b Q hxQ hxy]
      exact hzero
    by_cases hprevQ : F.vert k.castSucc ∈ Q.supp
    · let P := F.initialSegment k.castSucc
      have hbeta : ∀ i : Fin k.val, C s(x, P.vert i.succ) = some b →
          P.vert i.castSucc ∉ Q.supp := by
        intro i hi
        have hverts := hC (P.adj i.succ) (F.adj k.succ) hi hzb
        have hidx := F.injective hverts
        have hval := congrArg (fun j : Fin (n + 1) ↦ j.val) hidx
        change i.val + 1 = k.val + 1 at hval
        have hiLt := i.isLt
        omega
      let P₁ := P.afterKempe a b Q hxQ hax hbeta
      have hlast : Missing G C₁ (P₁.vert (Fin.last k.val)) a := by
        have h := missing_kempeSwapOn_right_of_mem G C a b Q hprevQ hbprev
        change Missing G (kempeSwapOn G C a b Q)
          ((F.initialSegment k.castSucc).vert (Fin.last k.castSucc.val)) a
        rw [Fan.initialSegment_last]
        exact h
      obtain ⟨C₂, hC₂, himprove⟩ := P₁.exists_rotation_improvement hC₁ hzero₁ a hax₁ hlast
      exact ⟨C₂, hC₂, by simpa only [coloredEdges_kempeSwapOn] using himprove⟩
    · have hlastQ : F.vert (Fin.last n) ∈ Q.supp := hQ.resolve_left hprevQ
      have hbeta : ∀ i : Fin n, C s(x, F.vert i.succ) = some b →
          F.vert i.castSucc ∉ Q.supp := by
        intro i hi
        have heq : i = k := Fin.succ_inj.mp (F.injective
          (hC (F.adj i.succ) (F.adj k.succ) hi hzb))
        simpa only [heq] using hprevQ
      let F₁ := F.afterKempe a b Q hxQ hax hbeta
      have hlast : Missing G C₁ (F₁.vert (Fin.last n)) a :=
        missing_kempeSwapOn_right_of_mem G C a b Q hlastQ hblast
      obtain ⟨C₂, hC₂, himprove⟩ := F₁.exists_rotation_improvement hC₁ hzero₁ a hax₁ hlast
      exact ⟨C₂, hC₂, by simpa only [coloredEdges_kempeSwapOn] using himprove⟩

theorem exists_improvement_of_uncolored (G : SimpleGraph V) (D : ℕ)
    (hdegree : ∀ v, G.degree v ≤ D) (C : PartialColoring V (Fin (D + 1)))
    (hC : IsProper G C) (x y : V) (hxy : G.Adj x y) (hzero : C s(x, y) = none) :
    ∃ C' : PartialColoring V (Fin (D + 1)), IsProper G C' ∧
      (coloredEdges G C).card < (coloredEdges G C').card :=
  exists_improvement_of_missing_neighbors G C hC x y hxy hzero
    (exists_missing G D hdegree x) (fun v _ ↦ exists_missing G D hdegree v)

theorem exists_complete_proper_coloring (G : SimpleGraph V) (D : ℕ)
    (hdegree : ∀ v, G.degree v ≤ D) :
    ∃ C : PartialColoring V (Fin (D + 1)), IsProper G C ∧
      ∀ x y, G.Adj x y → ∃ a, C s(x, y) = some a := by
  classical
  let good : Finset (PartialColoring V (Fin (D + 1))) := univ.filter (IsProper G)
  have hgood : good.Nonempty := by
    refine ⟨fun _ ↦ none, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro u v w a _ _ h _
    contradiction
  obtain ⟨C, hCgood, hmax⟩ := exists_max_image good (fun C ↦ (coloredEdges G C).card) hgood
  have hC : IsProper G C := (mem_filter.mp hCgood).2
  refine ⟨C, hC, ?_⟩
  intro x y hxy
  cases hc : C s(x, y) with
  | none =>
    obtain ⟨C', hC', hmore⟩ := exists_improvement_of_uncolored G D hdegree C hC x y hxy hc
    exact (Nat.not_lt_of_ge (hmax C' (mem_filter.mpr ⟨mem_univ _, hC'⟩)) hmore).elim
  | some a => exact ⟨a, rfl⟩

end KnownDesign.Vizing
end

section
namespace KnownDesign.Vizing

open Finset

open scoped Classical

variable {V : Type*} [Fintype V]

theorem exists_proper_edgeLabeling (G : SimpleGraph V) (D : ℕ)
    (hdegree : ∀ v, G.degree v ≤ D) :
    ∃ c : G.EdgeLabeling (Fin (D + 1)),
      ∀ x y z (hxy : G.Adj x y) (hxz : G.Adj x z),
        c.get x y hxy = c.get x z hxz → y = z := by
  obtain ⟨C, hC, hcomplete⟩ := exists_complete_proper_coloring G D hdegree
  let c : G.EdgeLabeling (Fin (D + 1)) := fun e ↦ (C e.val).getD 0
  refine ⟨c, ?_⟩
  intro x y z hxy hxz hsame
  obtain ⟨a, ha⟩ := hcomplete x y hxy
  obtain ⟨b, hb⟩ := hcomplete x z hxz
  have hab : a = b := by simpa only [c, SimpleGraph.EdgeLabeling.get, ha, hb,
    Option.getD_some] using hsame
  exact hC hxy hxz ha (hab ▸ hb)

theorem exists_matching_color_decomposition (G : SimpleGraph V) (D : ℕ)
    (hdegree : ∀ v, G.degree v ≤ D) :
    ∃ M : Fin (D + 1) → SimpleGraph V,
      (∀ a v, (M a).degree v ≤ 1) ∧
      (Pairwise fun a b ↦ Disjoint (M a) (M b)) ∧ (⨆ a, M a) = G := by
  classical
  obtain ⟨c, hc⟩ := exists_proper_edgeLabeling G D hdegree
  refine ⟨c.labelGraph, ?_, c.pairwise_disjoint_labelGraph, c.iSup_labelGraph⟩
  intro a v
  rw [SimpleGraph.degree]
  apply card_le_one.mpr
  intro x hx y hy
  have hxadj : (c.labelGraph a).Adj v x := by
    simpa only [SimpleGraph.mem_neighborFinset] using hx
  have hyadj : (c.labelGraph a).Adj v y := by
    simpa only [SimpleGraph.mem_neighborFinset] using hy
  obtain ⟨hvx, hcx⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj v x).mp hxadj
  obtain ⟨hvy, hcy⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj v y).mp hyadj
  exact hc v x y hvx hvy (hcx.trans hcy.symm)

end KnownDesign.Vizing
end

section
namespace KnownDesign

open _root_.SimpleGraph

open scoped Classical

variable {V I : Type*} [Fintype V]

omit [Fintype V] in
theorem exists_edgeLabeling_of_matching_cover [Finite V] (G : _root_.SimpleGraph V)
    (F : I → _root_.SimpleGraph V)
    (hdegree : ∀ i v, ((F i).neighborSet v).ncard ≤ 1)
    (hcover : ∀ x y, G.Adj x y → ∃ i, (F i).Adj x y) :
    ∃ c : G.EdgeLabeling I,
      (∀ x y z (hxy : G.Adj x y) (hxz : G.Adj x z),
        c.get x y hxy = c.get x z hxz → y = z) ∧
      (∀ e : G.edgeSet, e.1 ∈ (F (c e)).edgeSet) := by
  classical
  let := Fintype.ofFinite V
  have hex : ∀ e : G.edgeSet, ∃ i, e.1 ∈ (F i).edgeSet := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf x y =>
      obtain ⟨i, hi⟩ := hcover x y (by simpa only [mem_edgeSet] using he)
      exact ⟨i, by simpa only [mem_edgeSet] using hi⟩
  choose c hc using hex
  refine ⟨c, ?_, hc⟩
  intro x y z hxy hxz heq
  have hy : (F (c ⟨s(x, y), hxy⟩)).Adj x y := by
    simpa only [mem_edgeSet] using hc ⟨s(x, y), hxy⟩
  have hz : (F (c ⟨s(x, z), hxz⟩)).Adj x z := by
    simpa only [mem_edgeSet] using hc ⟨s(x, z), hxz⟩
  change c ⟨s(x, y), hxy⟩ = c ⟨s(x, z), hxz⟩ at heq
  rw [← heq] at hz
  exact (Set.ncard_le_one_iff_subsingleton.mp (hdegree _ x)) hy hz

omit [Fintype V] in
theorem exists_edgeLabeling_completing_matchings [Finite V] [Fintype I]
    (G : _root_.SimpleGraph V) (M : I → G.Subgraph)
    (hM : ∀ i, (M i).IsMatching)
    (hdis : Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe)) (D : ℕ)
    (hbudget : ∀ v, (G.neighborSet v).ncard +
      (∑ i : I, if v ∈ (M i).verts then 0 else 1) ≤ D + Fintype.card I) :
    ∃ c : G.EdgeLabeling (I ⊕ Fin (D + 1)),
      (∀ x y z (hxy : G.Adj x y) (hxz : G.Adj x z),
        c.get x y hxy = c.get x z hxz → y = z) ∧
      (∀ (e : G.edgeSet) (i : I), c e = Sum.inl i → e.1 ∈ (M i).edgeSet) := by
  classical
  let := Fintype.ofFinite V
  let U := ⨆ i, (M i).spanningCoe
  let R := G \ U
  let : DecidableRel R.Adj := fun x y ↦ Classical.propDecidable (R.Adj x y)
  have hD : ∀ v, R.degree v ≤ D := by
    intro v
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using
      residual_degree_bound_after_matching_family G M hM hdis D hbudget v
  obtain ⟨P, hPdegree, _, hPunion⟩ := Vizing.exists_matching_color_decomposition R D hD
  let F : I ⊕ Fin (D + 1) → _root_.SimpleGraph V := Sum.elim (fun i ↦ (M i).spanningCoe) P
  have hFdegree : ∀ i v, ((F i).neighborSet v).ncard ≤ 1 := by
    intro i v
    cases i with
    | inl i =>
      change ((M i).spanningCoe.neighborSet v).ncard ≤ 1
      rw [matching_neighbor_ncard G (M i) (hM i)]
      split_ifs <;> omega
    | inr i =>
      change ((P i).neighborSet v).ncard ≤ 1
      simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hPdegree i v
  have hFcover : ∀ x y, G.Adj x y → ∃ i, (F i).Adj x y := by
    intro x y hxy
    by_cases hU : U.Adj x y
    · obtain ⟨i, hi⟩ := iSup_adj.mp hU
      exact ⟨Sum.inl i, hi⟩
    · have hR : R.Adj x y := ⟨hxy, hU⟩
      rw [← hPunion] at hR
      obtain ⟨i, hi⟩ := iSup_adj.mp hR
      exact ⟨Sum.inr i, hi⟩
  obtain ⟨c, hc, hcF⟩ := exists_edgeLabeling_of_matching_cover G F hFdegree hFcover
  refine ⟨c, hc, ?_⟩
  intro e i he
  have h := hcF e
  rw [he] at h
  exact h

end KnownDesign
end

section
namespace KnownDesign

open _root_.SimpleGraph

theorem exists_matching_rotation_with_edge_control {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    {u v w : V} (hu : u ∉ M.verts) (hvw : M.Adj v w) (huv : G.Adj u v) :
    ∃ N : G.Subgraph, N.IsMatching ∧
      N.verts = insert u (M.verts \ {w}) ∧ N.edgeSet.ncard = M.edgeSet.ncard ∧
      N.edgeSet ⊆ M.edgeSet ∪ {s(u, v)} ∧
      (∀ x y, M.Adj x y → x ≠ v → x ≠ w → y ≠ v → y ≠ w → N.Adj x y) := by
  classical
  let := Fintype.ofFinite V
  let R := M.deleteVerts {v, w}
  let P := G.subgraphOfAdj huv
  have hR : R.IsMatching := matching_delete_endpoints M hM hvw
  have hP : P.IsMatching := Subgraph.IsMatching.subgraphOfAdj huv
  have hPv : P.verts = {u, v} := by simp [P]
  have hRP : Disjoint R.support P.support := by
    rw [hR.support_eq_verts, hP.support_eq_verts, hPv, Set.disjoint_left]
    intro x hx hxP
    change x ∈ M.verts ∧ x ∉ ({v, w} : Set V) at hx
    rcases hxP with (rfl | rfl)
    · exact hu hx.1
    · exact hx.2 (Or.inl rfl)
  let N := R ⊔ P
  have hN : N.IsMatching := hR.sup hP hRP
  have hverts : N.verts = insert u (M.verts \ {w}) := by
    ext x
    change (x ∈ M.verts ∧ x ∉ ({v, w} : Set V)) ∨ x ∈ P.verts ↔ _
    rw [hPv]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff, not_or]
    constructor
    · rintro (hx | hx)
      · exact Or.inr ⟨hx.1, hx.2.2⟩
      · rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨hvw.fst_mem, hvw.ne⟩
    · rintro (rfl | hx)
      · exact Or.inr (Or.inl rfl)
      · by_cases hxv : x = v
        · exact Or.inr (Or.inr hxv)
        · exact Or.inl ⟨hx.1, hxv, hx.2⟩
  have hcard : N.verts.ncard = M.verts.ncard := by
    rw [hverts, Set.ncard_insert_of_notMem (fun hx ↦ hu hx.1),
      Set.ncard_sdiff (Set.singleton_subset_iff.mpr hvw.snd_mem), Set.ncard_singleton]
    have hpos := (Set.ncard_pos (Set.toFinite M.verts)).mpr
      (show M.verts.Nonempty from ⟨w, hvw.snd_mem⟩)
    omega
  refine ⟨N, hN, hverts, ?_, ?_, ?_⟩
  · rw [matching_verts_ncard_generic N hN, matching_verts_ncard_generic M hM] at hcard
    omega
  · have hRedge : R.edgeSet ⊆ M.edgeSet :=
      Subgraph.edgeSet_mono (show R ≤ M from Subgraph.deleteVerts_le)
    have hPedge : P.edgeSet = {s(u, v)} := by simp [P]
    change (R ⊔ P).edgeSet ⊆ _
    rw [Subgraph.edgeSet_sup, hPedge]
    exact Set.union_subset_union_left _ hRedge
  · intro x y hxy hxv hxw hyv hyw
    change R.Adj x y ∨ P.Adj x y
    left
    exact Subgraph.deleteVerts_adj.mpr
      ⟨hxy.fst_mem, fun h ↦ h.elim hxv hxw,
        hxy.snd_mem, fun h ↦ h.elim hyv hyw, hxy⟩

theorem exists_matching_rotation {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    {u v w : V} (hu : u ∉ M.verts) (hvw : M.Adj v w) (huv : G.Adj u v) :
    ∃ N : G.Subgraph, N.IsMatching ∧
      N.verts = insert u (M.verts \ {w}) ∧ N.edgeSet.ncard = M.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨N, hN, hNv, hNc, _, _⟩ := exists_matching_rotation_with_edge_control M hM hu hvw huv
  exact ⟨N, hN, hNv, hNc⟩

theorem exists_matching_maximizing_edges_and_coverage {V : Type*} [Finite V]
    (G : _root_.SimpleGraph V) (U : Set V) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      (∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard) ∧
      (∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard = M.edgeSet.ncard →
        (N.verts ∩ U).ncard ≤ (M.verts ∩ U).ncard) := by
  classical
  let := Fintype.ofFinite V
  let score (N : G.Subgraph) :=
    (Fintype.card V + 1) * N.edgeSet.ncard + (N.verts ∩ U).ncard
  obtain ⟨M, hM, hscore⟩ := exists_matching_maximizing G score
  have hcover : (M.verts ∩ U).ncard ≤ Fintype.card V := by
    have hs := Set.ncard_le_ncard (Set.subset_univ (M.verts ∩ U))
    simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using hs
  refine ⟨M, hM, ?_, ?_⟩
  · intro N hN
    have hs := hscore N hN
    dsimp only [score] at hs
    by_contra hlarge
    have hm : M.edgeSet.ncard + 1 ≤ N.edgeSet.ncard := by omega
    have hp := Nat.mul_le_mul_left (Fintype.card V + 1) hm
    nlinarith only [hp, hs, hcover]
  · intro N hN hcard
    have hs := hscore N hN
    dsimp only [score] at hs
    rw [hcard] at hs
    omega

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

variable {V : Type*} [Fintype V]

theorem edge_count_le_palette_mul_maximum_matching (G : _root_.SimpleGraph V)
    (M : G.Subgraph)
    (hMmax : ∀ L : G.Subgraph, L.IsMatching → L.edgeSet.ncard ≤ M.edgeSet.ncard)
    (D : ℕ) (hmax : ∀ v, G.degree v ≤ D) :
    G.edgeSet.ncard ≤ (D + 1) * M.edgeSet.ncard := by
  classical
  obtain ⟨c, hc⟩ := Vizing.exists_proper_edgeLabeling G D hmax
  let L (a : Fin (D + 1)) : G.Subgraph :=
    { verts := (c.labelGraph a).support
      Adj := (c.labelGraph a).Adj
      adj_sub := fun h ↦ c.labelGraph_le h
      edge_vert := fun h ↦ ⟨_, h⟩
      symm := (c.labelGraph a).symm }
  have hL : ∀ a, (L a).IsMatching := by
    intro a v hv
    obtain ⟨w, hvw⟩ := hv
    refine ⟨w, hvw, ?_⟩
    intro z hvz
    obtain ⟨hvwG, hvwc⟩ := (EdgeLabeling.labelGraph_adj v w).mp hvw
    obtain ⟨hvzG, hvzc⟩ := (EdgeLabeling.labelGraph_adj v z).mp hvz
    exact hc v z w hvzG hvwG (hvzc.trans hvwc.symm)
  have hunion : (⋃ a : Fin (D + 1), (L a).edgeSet) = G.edgeSet := by
    ext e
    induction e using Sym2.inductionOn with
    | hf x y =>
      simp only [Set.mem_iUnion, Subgraph.mem_edgeSet, mem_edgeSet]
      change (∃ a, (c.labelGraph a).Adj x y) ↔ G.Adj x y
      constructor
      · rintro ⟨a, ha⟩
        exact c.labelGraph_le ha
      · intro hxy
        exact ⟨c.get x y hxy, (EdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩⟩
  have hedge : G.edgeSet.ncard ≤ (D + 1) * M.edgeSet.ncard := by
    calc
      G.edgeSet.ncard = (⋃ a : Fin (D + 1), (L a).edgeSet).ncard := by rw [hunion]
      _ ≤ ∑ a : Fin (D + 1), (L a).edgeSet.ncard := Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _a : Fin (D + 1), M.edgeSet.ncard :=
        sum_le_sum (fun a _ ↦ hMmax (L a) (hL a))
      _ = (D + 1) * M.edgeSet.ncard := by simp
  exact hedge

end KnownDesign
end

section
namespace KnownDesign

open _root_.SimpleGraph

open scoped Classical

theorem exists_maximum_matching_covering {V : Type*} [Finite V]
    (G : _root_.SimpleGraph V) (U : Set V)
    (hdegree : ∀ u ∈ U, U.ncard ≤ (G.neighborSet u).ncard) :
    ∃ M : G.Subgraph, M.IsMatching ∧ U ⊆ M.verts ∧
      ∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨M, hM, hmax, hcover⟩ := exists_matching_maximizing_edges_and_coverage G U
  refine ⟨M, hM, ?_, hmax⟩
  intro u hu
  by_contra huM
  have hmates : ∀ v : G.neighborSet u, ∃ w, w ∈ U ∧ M.Adj v.1 w := by
    intro v
    have hvM : v.1 ∈ M.verts := by
      by_contra hv
      exact (maximum_matching_unmatched_pairwise_not_adj M hM hmax
        huM hv v.2.ne) v.2
    obtain ⟨w, hvw, _⟩ := hM hvM
    refine ⟨w, ?_, hvw⟩
    by_contra hwU
    obtain ⟨N, hN, hNv, hNc⟩ := exists_matching_rotation M hM huM hvw v.2
    have hsub : insert u (M.verts ∩ U) ⊆ N.verts ∩ U := by
      intro x hx
      rcases hx with rfl | hx
      · exact ⟨by rw [hNv]; exact Or.inl rfl, hu⟩
      · refine ⟨?_, hx.2⟩
        rw [hNv]
        exact Or.inr ⟨hx.1, fun hxw ↦ hwU (hxw ▸ hx.2)⟩
    have hcard := Set.ncard_le_ncard hsub
    rw [Set.ncard_insert_of_notMem (fun hx ↦ huM hx.1)] at hcard
    have hmaxcover := hcover N hN hNc
    omega
  choose mate hmateU hmateAdj using hmates
  let f : G.neighborSet u → (U \ {u} : Set V) := fun v ↦
    ⟨mate v, hmateU v, fun h ↦ huM (h ▸ (hmateAdj v).snd_mem)⟩
  have hinj : Function.Injective f := by
    intro v w h
    have hsame : mate v = mate w := congrArg Subtype.val h
    have hvw : M.Adj v.1 (mate w) := by rw [← hsame]; exact hmateAdj v
    exact Subtype.ext (hM.eq_of_adj_right hvw (hmateAdj w))
  let _ : Fintype (G.neighborSet u) := Fintype.ofFinite _
  let _ : Fintype (U \ {u} : Set V) := Fintype.ofFinite _
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Set.fintypeCard_eq_ncard] at hcard
  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hu), Set.ncard_singleton] at hcard
  have hpos := (Set.ncard_pos (Set.toFinite U)).mpr (show U.Nonempty from ⟨u, hu⟩)
  have hdeg := hdegree u hu
  omega

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

variable {V : Type*} [Fintype V]

theorem maximum_matching_degree_bound_on (G : _root_.SimpleGraph V)
    (M : G.Subgraph) (hM : M.IsMatching)
    (hMmax : ∀ L : G.Subgraph, L.IsMatching → L.edgeSet.ncard ≤ M.edgeSet.ncard)
    (A : Set V) (d D : ℕ) (hmin : ∀ v ∈ A, d ≤ G.degree v)
    (hmax : ∀ v, G.degree v ≤ D) :
    A.ncard * d ≤ (D + 1) * M.verts.ncard := by
  classical
  have hedge := edge_count_le_palette_mul_maximum_matching G M hMmax D hmax
  have hdegree : A.ncard * d ≤ 2 * G.edgeSet.ncard := by
    calc
      A.ncard * d = ∑ _v ∈ A.toFinset, d := by rw [Set.ncard_eq_toFinset_card']; simp
      _ ≤ ∑ v ∈ A.toFinset, G.degree v :=
        sum_le_sum (fun v hv ↦ hmin v (Set.mem_toFinset.mp hv))
      _ ≤ ∑ v : V, G.degree v := sum_le_sum_of_subset (subset_univ _)
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
      _ = 2 * G.edgeSet.ncard := by
        rw [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard]
  rw [matching_verts_ncard_generic M hM]
  nlinarith only [hdegree, Nat.mul_le_mul_left 2 hedge]

theorem maximum_matching_uncovered_bound_on (G : _root_.SimpleGraph V)
    (M : G.Subgraph) (hM : M.IsMatching)
    (hMmax : ∀ L : G.Subgraph, L.IsMatching → L.edgeSet.ncard ≤ M.edgeSet.ncard)
    (A : Set V) (hMA : M.verts ⊆ A) (d D : ℕ)
    (hmin : ∀ v ∈ A, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ D) :
    (A \ M.verts).ncard * (D + 1) ≤ A.ncard * (D + 1 - d) := by
  have hbound := maximum_matching_degree_bound_on G M hM hMmax A d D hmin hmax
  have hsplit : (A \ M.verts).ncard + M.verts.ncard = A.ncard := by
    rw [Set.ncard_sdiff hMA]
    exact Nat.sub_add_cancel (Set.ncard_le_ncard hMA)
  by_cases hdD : d ≤ D + 1
  · have hp := congrArg (fun t ↦ t * (D + 1)) hsplit
    have hq := congrArg (fun t ↦ A.ncard * t) (Nat.sub_add_cancel hdD)
    nlinarith only [hbound, hp, hq]
  · have hA : A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have h := (hmin v hv).trans (hmax v)
      omega
    simp only [hA, Set.empty_sdiff, Set.ncard_empty, zero_mul, le_refl]

theorem exists_near_perfect_matching_on_set_covering (G : _root_.SimpleGraph V)
    (A Z : Set V) (hsupport : G.support ⊆ A)
    (hZ : ∀ z ∈ Z, Z.ncard ≤ (G.neighborSet z).ncard)
    (d D : ℕ) (hmin : ∀ v ∈ A, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ D) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts ⊆ A ∧ Z ⊆ M.verts ∧
      (A \ M.verts).ncard * (D + 1) ≤ A.ncard * (D + 1 - d) := by
  obtain ⟨M, hM, hMZ, hMmax⟩ := exists_maximum_matching_covering G Z hZ
  have hMA : M.verts ⊆ A := by
    intro v hv
    obtain ⟨w, hw, _⟩ := hM hv
    exact hsupport ⟨w, hw.adj_sub⟩
  exact ⟨M, hM, hMA, hMZ, maximum_matching_uncovered_bound_on G M hM hMmax A hMA d D hmin hmax⟩

end KnownDesign
end

section
namespace KnownDesign

open _root_.SimpleGraph

open scoped Classical

variable {V : Type*} {G : _root_.SimpleGraph V}

noncomputable def matchingPartnerFun (M : G.Subgraph) (hM : M.IsMatching) (x : V) : V :=
  if hx : x ∈ M.verts then Classical.choose (hM hx) else x

theorem matchingPartnerFun_adj (M : G.Subgraph) (hM : M.IsMatching)
    {x : V} (hx : x ∈ M.verts) : M.Adj x (matchingPartnerFun M hM x) := by
  rw [matchingPartnerFun, dif_pos hx]
  exact (Classical.choose_spec (hM hx)).1

theorem matchingPartnerFun_of_not_mem (M : G.Subgraph) (hM : M.IsMatching)
    {x : V} (hx : x ∉ M.verts) : matchingPartnerFun M hM x = x := by
  rw [matchingPartnerFun, dif_neg hx]

theorem matchingPartnerFun_involutive (M : G.Subgraph) (hM : M.IsMatching) :
    Function.Involutive (matchingPartnerFun M hM) := by
  intro x
  by_cases hx : x ∈ M.verts
  · have hxy := matchingPartnerFun_adj M hM hx
    have hyz := matchingPartnerFun_adj M hM hxy.snd_mem
    exact hM.eq_of_adj_right hyz.symm hxy
  · rw [matchingPartnerFun_of_not_mem M hM hx, matchingPartnerFun_of_not_mem M hM hx]

noncomputable def matchingPartner (M : G.Subgraph) (hM : M.IsMatching) : V ≃ V :=
  { toFun := matchingPartnerFun M hM
    invFun := matchingPartnerFun M hM
    left_inv := matchingPartnerFun_involutive M hM
    right_inv := matchingPartnerFun_involutive M hM }

@[simp] theorem matchingPartner_apply_apply (M : G.Subgraph) (hM : M.IsMatching) (x : V) :
    matchingPartner M hM (matchingPartner M hM x) = x :=
  matchingPartnerFun_involutive M hM x

theorem matchingPartner_adj (M : G.Subgraph) (hM : M.IsMatching)
    {x : V} (hx : x ∈ M.verts) : M.Adj x (matchingPartner M hM x) :=
  matchingPartnerFun_adj M hM hx

@[simp] theorem matchingPartner_mem_iff (M : G.Subgraph) (hM : M.IsMatching) (x : V) :
    matchingPartner M hM x ∈ M.verts ↔ x ∈ M.verts := by
  constructor
  · intro hx
    have h := (matchingPartner_adj M hM hx).snd_mem
    simpa only [matchingPartner_apply_apply] using h
  · intro hx
    exact (matchingPartner_adj M hM hx).snd_mem

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

theorem exists_matching_partner_neighbor_set {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (R : _root_.SimpleGraph V) (u : V) (Z : Finset V) :
    ∃ X : Finset V,
      R.degree u ≤ X.card + 2 * Z.card + M.vertsᶜ.ncard ∧
      ∀ x ∈ X, M.Adj x (matchingPartner M hM x) ∧
        R.Adj u (matchingPartner M hM x) ∧ x ∉ Z ∧ matchingPartner M hM x ∉ Z := by
  classical
  let p := matchingPartner M hM
  let D := (Z ∪ Z.image p) ∪ M.vertsᶜ.toFinset
  let A := R.neighborFinset u \ D
  let X := A.image p
  have hD : D.card ≤ 2 * Z.card + M.vertsᶜ.ncard := by
    have h₁ := card_union_le (Z ∪ Z.image p) M.vertsᶜ.toFinset
    have h₂ := card_union_le Z (Z.image p)
    have h₃ : (Z.image p).card ≤ Z.card := card_image_le
    have h₄ : M.vertsᶜ.toFinset.card = M.vertsᶜ.ncard :=
      (Set.ncard_eq_toFinset_card' _).symm
    dsimp only [D]
    omega
  have hXcard : X.card = A.card := card_image_of_injective _ p.injective
  have hA : R.degree u ≤ A.card + D.card := by
    have h := card_le_card_sdiff_add_card (s := R.neighborFinset u) (t := D)
    simpa only [card_neighborFinset_eq_degree] using h
  refine ⟨X, by omega, ?_⟩
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨haR, haD⟩ := mem_sdiff.mp ha
  have haZ : a ∉ Z := fun h ↦ haD (mem_union_left _ (mem_union_left _ h))
  have haimage : a ∉ Z.image p := fun h ↦ haD (mem_union_left _ (mem_union_right _ h))
  have haM : a ∈ M.verts := by
    by_contra haM
    exact haD (mem_union_right _ (Set.mem_toFinset.mpr haM))
  have hpaM : p a ∈ M.verts := (matchingPartner_mem_iff M hM a).mpr haM
  have hppa : p (p a) = a := matchingPartner_apply_apply M hM a
  have hpaZ : p a ∉ Z := by
    intro h
    exact haimage (mem_image.mpr ⟨p a, h, hppa⟩)
  refine ⟨matchingPartner_adj M hM hpaM, ?_, hpaZ, ?_⟩
  · change R.Adj u (p (p a))
    rw [hppa]
    simpa only [mem_neighborFinset] using haR
  · change p (p a) ∉ Z
    simpa only [hppa] using haZ

end KnownDesign
end

section
namespace KnownDesign

open _root_.SimpleGraph

theorem exists_matching_augment_five {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (v : Fin 6 → V) (hinj : Function.Injective v)
    (h0 : v 0 ∉ M.verts) (h5 : v 5 ∉ M.verts)
    (h12 : M.Adj (v 1) (v 2)) (h34 : M.Adj (v 3) (v 4))
    (h01 : G.Adj (v 0) (v 1)) (h23 : G.Adj (v 2) (v 3)) (h45 : G.Adj (v 4) (v 5)) :
    ∃ N : G.Subgraph, N.IsMatching ∧
      N.verts = insert (v 0) (insert (v 5) M.verts) ∧
      N.edgeSet.ncard = M.edgeSet.ncard + 1 ∧
      N.edgeSet ⊆ M.edgeSet ∪ {s(v 0, v 1), s(v 2, v 3), s(v 4, v 5)} := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨M₁, hM₁, hM₁v, _, hM₁e, hM₁keep⟩ :=
    exists_matching_rotation_with_edge_control M hM h0 h12 h01
  have h34' : M₁.Adj (v 3) (v 4) := hM₁keep _ _ h34
    (hinj.ne (by decide)) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide))
  have h2 : v 2 ∉ M₁.verts := by
    rw [hM₁v]
    rintro (heq | hmem)
    · exact hinj.ne (by decide : (2 : Fin 6) ≠ 0) heq
    · exact hmem.2 rfl
  have h5' : v 5 ∉ M₁.verts := by
    rw [hM₁v]
    rintro (heq | hmem)
    · exact hinj.ne (by decide : (5 : Fin 6) ≠ 0) heq
    · exact h5 hmem.1
  obtain ⟨M₂, hM₂, hM₂v, _, hM₂e, _⟩ :=
    exists_matching_rotation_with_edge_control M₁ hM₁ h2 h34' h23
  have h4 : v 4 ∉ M₂.verts := by
    rw [hM₂v]
    rintro (heq | hmem)
    · exact hinj.ne (by decide : (4 : Fin 6) ≠ 2) heq
    · exact hmem.2 rfl
  have h5'' : v 5 ∉ M₂.verts := by
    rw [hM₂v]
    rintro (heq | hmem)
    · exact hinj.ne (by decide : (5 : Fin 6) ≠ 2) heq
    · exact h5' hmem.1
  let P := G.subgraphOfAdj h45
  have hP : P.IsMatching := Subgraph.IsMatching.subgraphOfAdj h45
  have hPv : P.verts = {v 4, v 5} := by simp [P]
  have hdis : Disjoint M₂.support P.support := by
    rw [hM₂.support_eq_verts, hP.support_eq_verts, hPv, Set.disjoint_left]
    intro x hx hxp
    rcases hxp with rfl | rfl
    · exact h4 hx
    · exact h5'' hx
  let N := M₂ ⊔ P
  have hN : N.IsMatching := hM₂.sup hP hdis
  have hNv : N.verts = insert (v 0) (insert (v 5) M.verts) := by
    calc
      N.verts = insert (v 5) (insert (v 4) M₂.verts) := by
        ext x
        simp only [N, Subgraph.verts_sup, hPv, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        tauto
      _ = insert (v 5) (insert (v 4) (insert (v 2) (M₁.verts \ {v 4}))) := by rw [hM₂v]
      _ = insert (v 5) (insert (v 2) (insert (v 4) (M₁.verts \ {v 4}))) := by
        rw [Set.insert_comm (v 4) (v 2)]
      _ = insert (v 5) (insert (v 2) M₁.verts) := by
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h34'.snd_mem]
      _ = insert (v 5) (insert (v 2) (insert (v 0) (M.verts \ {v 2}))) := by rw [hM₁v]
      _ = insert (v 5) (insert (v 0) (insert (v 2) (M.verts \ {v 2}))) := by
        rw [Set.insert_comm (v 2) (v 0)]
      _ = insert (v 5) (insert (v 0) M.verts) := by
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h12.snd_mem]
      _ = insert (v 0) (insert (v 5) M.verts) := Set.insert_comm _ _ _
  have hNcard : N.edgeSet.ncard = M.edgeSet.ncard + 1 := by
    have hvcard : N.verts.ncard = M.verts.ncard + 2 := by
      rw [hNv, Set.ncard_insert_of_notMem (by
        rintro (heq | hmem)
        · exact hinj.ne (by decide : (0 : Fin 6) ≠ 5) heq
        · exact h0 hmem), Set.ncard_insert_of_notMem h5]
    rw [matching_verts_ncard_generic N hN, matching_verts_ncard_generic M hM] at hvcard
    omega
  refine ⟨N, hN, hNv, hNcard, ?_⟩
  have hPe : P.edgeSet = {s(v 4, v 5)} := by simp [P]
  intro e he
  change e ∈ (M₂ ⊔ P).edgeSet at he
  rw [Subgraph.edgeSet_sup, hPe] at he
  rcases he with he | he
  · rcases hM₂e he with he | he
    · rcases hM₁e he with he | he
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inr (Or.inr he))

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

theorem exists_reservoir_augmentation {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (R : _root_.SimpleGraph V) (hRG : R ≤ G) (hdis : Disjoint M.edgeSet R.edgeSet)
    (Z : Finset V) (u v : V) (hu : u ∉ M.verts) (hv : v ∉ M.verts)
    (huv : u ≠ v) (huZ : u ∉ Z) (hvZ : v ∉ Z) (q : ℕ)
    (hdu : 2 * q + 2 * Z.card + M.vertsᶜ.ncard ≤ R.degree u)
    (hdv : 2 * q + 2 * Z.card + M.vertsᶜ.ncard ≤ R.degree v)
    (hcut : ∀ A B : Finset V, Disjoint A B → A.card = q → B.card = q →
      ∃ x ∈ A, ∃ y ∈ B, R.Adj x y) :
    ∃ N : G.Subgraph, ∃ T : Finset V, N.IsMatching ∧
      N.verts = insert u (insert v M.verts) ∧ N.edgeSet.ncard = M.edgeSet.ncard + 1 ∧
      (T : Set V) ⊆ N.verts ∧ T.card = 6 ∧ Disjoint T Z ∧
      ∀ e ∈ N.edgeSet \ M.edgeSet, e ∈ R.edgeSet ∧ ∀ x ∈ e, x ∈ T := by
  classical
  obtain ⟨X, hXcard, hX⟩ := exists_matching_partner_neighbor_set M hM R u Z
  obtain ⟨Y, hYcard, hY⟩ := exists_matching_partner_neighbor_set M hM R v Z
  have hXlarge : 2 * q ≤ X.card := by omega
  have hYlarge : 2 * q ≤ Y.card := by omega
  obtain ⟨A, hAX, hAcard⟩ := exists_subset_card_eq (show q ≤ X.card by omega)
  have hYdiff : q ≤ (Y \ A).card := by
    have h := card_le_card_sdiff_add_card (s := Y) (t := A)
    omega
  obtain ⟨B, hBY, hBcard⟩ := exists_subset_card_eq hYdiff
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    exact (mem_sdiff.mp (hBY hxB)).2 hxA
  obtain ⟨x, hxA, y, hyB, hxyR⟩ := hcut A B hAB hAcard hBcard
  obtain ⟨hxp, hux, hxZ, hpxZ⟩ := hX x (hAX hxA)
  obtain ⟨hyp, hvy, hyZ, hpyZ⟩ := hY y (mem_sdiff.mp (hBY hyB)).1
  let p := matchingPartner M hM
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hAB hxA (h ▸ hyB)
  have hnot : ¬M.Adj x y := by
    intro h
    exact Set.disjoint_left.mp hdis (Subgraph.mem_edgeSet.mpr h)
      (by simpa only [mem_edgeSet] using hxyR)
  have hpxx : p x ≠ x := hxp.ne.symm
  have hpyy : p y ≠ y := hyp.ne.symm
  have hpxpy : p x ≠ p y := p.injective.ne hxy
  have hpxy : p x ≠ y := fun h ↦ hnot (h ▸ hxp)
  have hxpy : x ≠ p y := by
    intro h
    apply hnot
    rw [h]
    exact hyp.symm
  have huxne : u ≠ x := fun h ↦ hu (h.symm ▸ hxp.fst_mem)
  have huypne : u ≠ p y := fun h ↦ hu (h.symm ▸ hyp.snd_mem)
  have huyne : u ≠ y := fun h ↦ hu (h.symm ▸ hyp.fst_mem)
  have hupne : u ≠ p x := fun h ↦ hu (h.symm ▸ hxp.snd_mem)
  have hvxne : v ≠ x := fun h ↦ hv (h.symm ▸ hxp.fst_mem)
  have hvypne : v ≠ p y := fun h ↦ hv (h.symm ▸ hyp.snd_mem)
  have hvyne : v ≠ y := fun h ↦ hv (h.symm ▸ hyp.fst_mem)
  have hvpne : v ≠ p x := fun h ↦ hv (h.symm ▸ hxp.snd_mem)
  let path : Fin 6 → V := ![u, p x, x, y, p y, v]
  have hpath : Function.Injective path := by
    have hlist : ([u, p x, x, y, p y, v] : List V).Nodup := by
      simp [hupne, huxne, huyne, huypne, huv, hpxx, hpxy, hpxpy,
        hvpne.symm, hxy, hxpy, hvxne.symm, hpyy.symm, hvyne.symm, hvypne.symm]
    have heq : path = ([u, p x, x, y, p y, v] : List V).get := by
      funext i
      fin_cases i <;> rfl
    rw [heq]
    exact hlist.injective_get
  obtain ⟨N, hN, hNv, hNc, hNe⟩ := exists_matching_augment_five M hM path hpath
    hu hv hxp.symm hyp (hRG hux) (hRG hxyR) (hRG hvy.symm)
  let T := univ.image path
  have hTcard : T.card = 6 := by
    rw [card_image_of_injective _ hpath]
    simp
  have hTdis : Disjoint T Z := by
    apply Finset.disjoint_left.mpr
    intro z hz hzZ
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    fin_cases i <;> simp only [path, ] at hzZ
    · exact huZ hzZ
    · exact hpxZ hzZ
    · exact hxZ hzZ
    · exact hyZ hzZ
    · exact hpyZ hzZ
    · exact hvZ hzZ
  have hTN : (T : Set V) ⊆ N.verts := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    rw [hNv]
    change path i ∈ insert u (insert v M.verts)
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hxp.snd_mem)
    · exact Or.inr (Or.inr hxp.fst_mem)
    · exact Or.inr (Or.inr hyp.fst_mem)
    · exact Or.inr (Or.inr hyp.snd_mem)
    · exact Or.inr (Or.inl rfl)
  refine ⟨N, T, hN, hNv, hNc, hTN, hTcard, hTdis, ?_⟩
  intro e he
  have heNew := (hNe he.1).resolve_left he.2
  have hpair : ∀ i j : Fin 6, R.Adj (path i) (path j) →
      s(path i, path j) ∈ R.edgeSet ∧ ∀ z ∈ s(path i, path j), z ∈ T := by
    intro i j hij
    refine ⟨by simpa only [mem_edgeSet] using hij, ?_⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
    · exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
  rcases heNew with rfl | rfl | rfl
  · exact hpair 0 1 hux
  · exact hpair 2 3 hxyR
  · exact hpair 4 5 hvy.symm

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

theorem exists_matching_on_set_using_reservoir {V : Type*} [Fintype V] [DecidableEq V]
    (G R : _root_.SimpleGraph V) (hRG : R ≤ G) (A : Set V) (heven : Even A.ncard) (q : ℕ)
    (hcut : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
      q < (R.between (X : Set V) (Y : Set V)).edgeFinset.card)
    (M : G.Subgraph) (hM : M.IsMatching) (hMA : M.verts ⊆ A)
    (Z : Finset V) (hZM : (Z : Set V) ⊆ M.verts)
    (hdegree : ∀ v ∈ A,
      2 * q + 2 * Z.card + 7 * (A \ M.verts).ncard + Aᶜ.ncard + 1 ≤ R.degree v) :
    ∃ N : G.Subgraph, ∃ T : Finset V, N.IsMatching ∧ N.verts = A ∧
      T.card ≤ 3 * (A \ M.verts).ncard ∧ Disjoint T Z ∧
      ∀ e ∈ N.edgeSet \ M.edgeSet, e ∈ R.edgeSet ∧ ∀ x ∈ e, x ∈ T := by
  classical
  have aux : ∀ m : ℕ, ∀ M : G.Subgraph, M.IsMatching → M.verts ⊆ A →
      (A \ M.verts).ncard = m → ∀ Z : Finset V, (Z : Set V) ⊆ M.verts →
      (∀ v ∈ A, 2 * q + 2 * Z.card + 7 * m + Aᶜ.ncard + 1 ≤ R.degree v) →
      ∃ N : G.Subgraph, ∃ T : Finset V, N.IsMatching ∧ N.verts = A ∧
        T.card ≤ 3 * m ∧ Disjoint T Z ∧
        ∀ e ∈ N.edgeSet \ M.edgeSet, e ∈ R.edgeSet ∧ ∀ x ∈ e, x ∈ T := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro M hM hMA hm Z hZM hd
      by_cases hm0 : m = 0
      · have hverts : M.verts = A := by
          apply Set.Subset.antisymm hMA
          intro v hv
          by_contra hvM
          have hpos := (Set.ncard_pos (Set.toFinite (A \ M.verts))).mpr ⟨v, hv, hvM⟩
          omega
        refine ⟨M, ∅, hM, hverts, by simp, by simp, ?_⟩
        intro e he
        exact (he.2 he.1).elim
      have htotal : M.verts.ncard + m = A.ncard := by
        rw [← hm, Set.ncard_sdiff hMA]
        have hle := Set.ncard_le_ncard hMA
        omega
      have hcompl : M.vertsᶜ.ncard = m + Aᶜ.ncard := by
        have h₁ := Set.ncard_add_ncard_compl M.verts
        have h₂ := Set.ncard_add_ncard_compl A
        omega
      have hm2 : 2 ≤ m := by
        obtain ⟨a, ha⟩ := heven
        have hverts := matching_verts_ncard_generic M hM
        omega
      obtain ⟨u, huA, hu⟩ := (Set.ncard_pos (Set.toFinite (A \ M.verts))).mp
        (show 0 < (A \ M.verts).ncard by omega)
      obtain ⟨v, hvAv, hvu⟩ := Set.exists_ne_of_one_lt_ncard
        (show 1 < (A \ M.verts).ncard by omega) u
      have hvA := hvAv.1
      have hv := hvAv.2
      let Q := R.deleteEdges M.edgeSet
      let : DecidableRel Q.Adj := fun x y ↦ Classical.propDecidable (Q.Adj x y)
      have hQG : Q ≤ G := (R.deleteEdges_le M.edgeSet).trans hRG
      have hdis : Disjoint M.edgeSet Q.edgeSet := by
        rw [edgeSet_deleteEdges]
        exact Set.disjoint_sdiff_right
      have hdu : 2 * q + 2 * Z.card + M.vertsᶜ.ncard ≤ Q.degree u := by
        have h : R.degree u ≤ Q.degree u + 1 := by
          simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using
            degree_le_delete_matching_add_one R M hM u
        have h' := hd u huA
        omega
      have hdv : 2 * q + 2 * Z.card + M.vertsᶜ.ncard ≤ Q.degree v := by
        have h : R.degree v ≤ Q.degree v + 1 := by
          simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using
            degree_le_delete_matching_add_one R M hM v
        have h' := hd v hvA
        omega
      have hQcut : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
          ∃ x ∈ X, ∃ y ∈ Y, Q.Adj x y := by
        intro X Y hXY hX hY
        apply delete_matching_has_cross_edge R M hM X Y hXY
        rw [hX]
        exact hcut X Y hXY hX hY
      obtain ⟨M₁, T₁, hM₁, hM₁v, _, hT₁M, hT₁card, hT₁Z, hnew₁⟩ :=
        exists_reservoir_augmentation M hM Q hQG hdis Z u v hu hv hvu.symm
          (fun hz ↦ hu (hZM hz)) (fun hz ↦ hv (hZM hz)) q hdu hdv hQcut
      have hM₁A : M₁.verts ⊆ A := by
        rw [hM₁v]
        exact Set.insert_subset huA (Set.insert_subset hvA hMA)
      have hM₁card : M₁.verts.ncard = M.verts.ncard + 2 := by
        rw [hM₁v, Set.ncard_insert_of_notMem (by
          rintro (heq | hmem)
          · exact hvu heq.symm
          · exact hu hmem), Set.ncard_insert_of_notMem hv]
      have hremaining : (A \ M₁.verts).ncard + 2 = m := by
        rw [Set.ncard_sdiff hM₁A]
        have hle := Set.ncard_le_ncard hM₁A
        omega
      have hless : (A \ M₁.verts).ncard < m := by omega
      let Z₁ := Z ∪ T₁
      have hZ₁M : (Z₁ : Set V) ⊆ M₁.verts := by
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · rw [hM₁v]
          exact Or.inr (Or.inr (hZM hx))
        · exact hT₁M hx
      have hZ₁card : Z₁.card ≤ Z.card + 6 := by
        simpa only [hT₁card] using card_union_le Z T₁
      have hd₁ : ∀ v ∈ A,
          2 * q + 2 * Z₁.card + 7 * (A \ M₁.verts).ncard + Aᶜ.ncard + 1 ≤ R.degree v := by
        intro w hwA
        have hw := hd w hwA
        omega
      obtain ⟨N, T₂, hN, hNA, hT₂card, hT₂Z, hnew₂⟩ :=
        ih (A \ M₁.verts).ncard hless M₁ hM₁ hM₁A rfl Z₁ hZ₁M hd₁
      refine ⟨N, T₁ ∪ T₂, hN, hNA, ?_, ?_, ?_⟩
      · have hcard := card_union_le T₁ T₂
        omega
      · apply Finset.disjoint_left.mpr
        intro x hx hxZ
        rcases mem_union.mp hx with hx | hx
        · exact Finset.disjoint_left.mp hT₁Z hx hxZ
        · exact Finset.disjoint_left.mp hT₂Z hx (mem_union_left _ hxZ)
      · intro e he
        by_cases heM₁ : e ∈ M₁.edgeSet
        · obtain ⟨heQ, hsupport⟩ := hnew₁ e ⟨heM₁, he.2⟩
          have heR : e ∈ R.edgeSet := (by rw [edgeSet_deleteEdges] at heQ; exact heQ.1)
          exact ⟨heR, fun x hx ↦ mem_union_left _ (hsupport x hx)⟩
        · obtain ⟨heR, hsupport⟩ := hnew₂ e ⟨he.1, heM₁⟩
          exact ⟨heR, fun x hx ↦ mem_union_right _ (hsupport x hx)⟩
  exact aux _ M hM hMA rfl Z hZM hdegree

end KnownDesign
end

section
namespace KnownDesign

variable {V : Type*} {G H : SimpleGraph V}

def liftSubgraph (hHG : H ≤ G) (M : H.Subgraph) : G.Subgraph where
  verts := M.verts
  Adj := M.Adj
  adj_sub := fun h ↦ hHG h.adj_sub
  edge_vert := M.edge_vert
  symm := M.symm

@[simp] theorem liftSubgraph_verts (hHG : H ≤ G) (M : H.Subgraph) :
    (liftSubgraph hHG M).verts = M.verts := rfl

@[simp] theorem liftSubgraph_adj (hHG : H ≤ G) (M : H.Subgraph) (x y : V) :
    (liftSubgraph hHG M).Adj x y ↔ M.Adj x y := Iff.rfl

@[simp] theorem liftSubgraph_edgeSet (hHG : H ≤ G) (M : H.Subgraph) :
    (liftSubgraph hHG M).edgeSet = M.edgeSet := rfl

@[simp] theorem liftSubgraph_isMatching (hHG : H ≤ G) (M : H.Subgraph) :
    (liftSubgraph hHG M).IsMatching ↔ M.IsMatching := Iff.rfl

@[simp] theorem liftSubgraph_spanningCoe (hHG : H ≤ G) (M : H.Subgraph) :
    (liftSubgraph hHG M).spanningCoe = M.spanningCoe := rfl

end KnownDesign
end

section
namespace KnownDesign

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def totalLoad (load : V → ℕ) : ℕ := ∑ v, load v

def overloadedVertices (K : ℕ) (load : V → ℕ) : Finset V :=
  univ.filter fun v ↦ K * totalLoad load + Fintype.card V ≤ Fintype.card V * load v

def IsLoadBalanced (K : ℕ) (load : V → ℕ) : Prop :=
  ∀ v, Fintype.card V * load v ≤ K * totalLoad load + 2 * Fintype.card V

omit [DecidableEq V] in
theorem overloadedVertices_card_mul_lt (K : ℕ) (load : V → ℕ)
    (hV : 0 < Fintype.card V) :
    K * (overloadedVertices K load).card < Fintype.card V := by
  classical
  let B := overloadedVertices K load
  let n := Fintype.card V
  let S := totalLoad load
  have hsum : B.card * (K * S + n) ≤ n * S := by
    calc
      B.card * (K * S + n) = ∑ _v ∈ B, (K * S + n) := by simp
      _ ≤ ∑ v ∈ B, n * load v := by
        apply sum_le_sum
        intro v hv
        exact (mem_filter.mp hv).2
      _ ≤ ∑ v : V, n * load v := sum_le_sum_of_subset (subset_univ _)
      _ = n * S := by rw [← mul_sum]; rfl
  by_contra hnot
  have hK : n ≤ K * B.card := Nat.le_of_not_gt hnot
  have hprod := Nat.mul_le_mul_right S hK
  have hzero : n * B.card = 0 := by nlinarith only [hsum, hprod]
  have hBzero : B.card = 0 := (Nat.mul_eq_zero.mp hzero).resolve_left (Nat.ne_of_gt hV)
  simp only [hBzero, Nat.mul_zero] at hK
  omega

omit [DecidableEq V] in
theorem totalLoad_mono {load next : V → ℕ} (h : ∀ v, load v ≤ next v) :
    totalLoad load ≤ totalLoad next := by
  classical
  exact sum_le_sum (fun v _ ↦ h v)

omit [DecidableEq V] in
theorem IsLoadBalanced.step {K : ℕ} {load next : V → ℕ}
    (hbal : IsLoadBalanced K load) (hmono : ∀ v, load v ≤ next v)
    (hone : ∀ v, next v ≤ load v + 1)
    (havoid : ∀ v, load v < next v → v ∉ overloadedVertices K load) :
    IsLoadBalanced K next := by
  classical
  have htotal := Nat.mul_le_mul_left K (totalLoad_mono hmono)
  intro v
  by_cases heq : next v = load v
  · rw [heq]
    exact (hbal v).trans (Nat.add_le_add_right htotal _)
  · have hinc : load v < next v := lt_of_le_of_ne (hmono v) (Ne.symm heq)
    have hsmall : Fintype.card V * load v < K * totalLoad load + Fintype.card V := by
      have h := havoid v hinc
      simpa only [overloadedVertices, mem_filter, mem_univ, true_and, not_le] using h
    have hstep := Nat.mul_le_mul_left (Fintype.card V) (hone v)
    nlinarith only [hsmall, hstep, htotal]

omit [DecidableEq V] in
theorem totalLoad_step_le_add_card {load next : V → ℕ} (T : Finset V)
    (hone : ∀ v, next v ≤ load v + 1)
    (hfixed : ∀ v ∉ T, next v = load v) :
    totalLoad next ≤ totalLoad load + T.card := by
  classical
  have hp : ∀ v, next v ≤ load v + if v ∈ T then 1 else 0 := by
    intro v
    by_cases hv : v ∈ T
    · simpa only [hv, ↓reduceIte] using hone v
    · simp only [hv, ↓reduceIte, Nat.add_zero, hfixed v hv, le_refl]
  have hs := sum_le_sum (fun v (_ : v ∈ (univ : Finset V)) ↦ hp v)
  simpa [totalLoad, sum_add_distrib] using hs

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def reservoirLoad (U R : _root_.SimpleGraph V) (v : V) : ℕ :=
  ((U ⊓ R).neighborSet v).ncard

omit [DecidableEq V] [Fintype V] in
theorem reservoir_inter_support_subset {G : _root_.SimpleGraph V}
    (R : _root_.SimpleGraph V) (M N : G.Subgraph) (T : Finset V)
    (hdis : Disjoint M.edgeSet R.edgeSet)
    (hnew : ∀ e ∈ N.edgeSet \ M.edgeSet, ∀ x ∈ e, x ∈ T) :
    (N.spanningCoe ⊓ R).support ⊆ (T : Set V) := by
  classical
  intro v hv
  obtain ⟨w, hvw⟩ := hv
  have heN : s(v, w) ∈ N.edgeSet := Subgraph.mem_edgeSet.mpr hvw.1
  have heR : s(v, w) ∈ R.edgeSet := by simpa only [mem_edgeSet] using hvw.2
  have heM : s(v, w) ∉ M.edgeSet := fun h ↦ Set.disjoint_left.mp hdis h heR
  exact hnew _ ⟨heN, heM⟩ v (by simp)

omit [DecidableEq V] in
theorem reservoirLoad_step {G : _root_.SimpleGraph V}
    (U R : _root_.SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (hdis : Disjoint U M.spanningCoe) (T : Finset V)
    (hsupport : (M.spanningCoe ⊓ R).support ⊆ (T : Set V)) (K : ℕ)
    (hbal : IsLoadBalanced K (reservoirLoad U R))
    (havoid : Disjoint T (overloadedVertices K (reservoirLoad U R))) :
    IsLoadBalanced K (reservoirLoad (U ⊔ M.spanningCoe) R) ∧
      totalLoad (reservoirLoad (U ⊔ M.spanningCoe) R) ≤ totalLoad (reservoirLoad U R) + T.card := by
  classical
  let load := reservoirLoad U R
  let next := reservoirLoad (U ⊔ M.spanningCoe) R
  have heq : ∀ v, next v = load v + ((M.spanningCoe ⊓ R).neighborSet v).ncard :=
    reservoir_load_sup_matching U R M hdis
  have hmono : ∀ v, load v ≤ next v := by
    intro v
    rw [heq]
    exact Nat.le_add_right _ _
  have hone : ∀ v, next v ≤ load v + 1 := by
    intro v
    rw [heq]
    exact Nat.add_le_add_left (matching_reservoir_increment_le_one R M hM v) _
  have hfixed : ∀ v ∉ T, next v = load v := by
    intro v hv
    have hempty : (M.spanningCoe ⊓ R).neighborSet v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hv (hsupport ⟨w, hw⟩)
    rw [heq, hempty, Set.ncard_empty, Nat.add_zero]
  have hnew : ∀ v, load v < next v → v ∉ overloadedVertices K load := by
    intro v hv hvbad
    have hvT : v ∈ T := by
      by_contra hvT
      rw [hfixed v hvT] at hv
      exact (Nat.lt_irrefl _ hv)
    exact Finset.disjoint_left.mp havoid hvT hvbad
  exact ⟨hbal.step hmono hone hnew, totalLoad_step_le_add_card T hone hfixed⟩

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_matching_packing_round
    (G U R Q : _root_.SimpleGraph V) (hRG : R ≤ G)
    (hQ : Q ≤ G \ (R ⊔ U)) (A : Set V) (heven : Even A.ncard)
    (hsupport : Q.support ⊆ A) (B : Finset V) (d D u q : ℕ)
    (hmin : ∀ v ∈ A, d ≤ Q.degree v) (hmax : ∀ v, Q.degree v ≤ D)
    (hB : B.card ≤ d)
    (huncovered : A.ncard * (D + 1 - d) ≤ u * (D + 1))
    (hdegree : ∀ v ∈ A,
      2 * q + 2 * B.card + 7 * u + Aᶜ.ncard + 1 ≤ (R \ U).degree v)
    (hcut : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
      q < ((R \ U).between (X : Set V) (Y : Set V)).edgeFinset.card) :
    ∃ N : G.Subgraph, ∃ T : Finset V,
      N.IsMatching ∧ N.verts = A ∧ Disjoint U N.spanningCoe ∧
      T.card ≤ 3 * u ∧ Disjoint T B ∧
      (N.spanningCoe ⊓ R).support ⊆ (T : Set V) := by
  classical
  let Z := B.filter (· ∈ A)
  have hZcard : Z.card ≤ B.card := card_filter_le _ _
  have hZdegree : ∀ z ∈ (Z : Set V), (Z : Set V).ncard ≤ (Q.neighborSet z).ncard := by
    intro z hz
    have hzA := (mem_filter.mp hz).2
    have hd := (hZcard.trans hB).trans (hmin z hzA)
    simpa only [Set.ncard_coe_finset, ← card_neighborSet_eq_degree,
      Set.fintypeCard_eq_ncard] using hd
  obtain ⟨M, hM, hMA, hZM, hMbound⟩ :=
    exists_near_perfect_matching_on_set_covering Q A Z hsupport hZdegree d D hmin hmax
  have hu : (A \ M.verts).ncard ≤ u := by
    exact Nat.le_of_mul_le_mul_right (hMbound.trans huncovered) (by omega)
  let H := G \ U
  have hQH : Q ≤ H := fun _ _ h ↦ ⟨(hQ h).1, fun hU ↦ (hQ h).2 (Or.inr hU)⟩
  have hRH : R \ U ≤ H := fun _ _ h ↦ ⟨hRG h.1, h.2⟩
  let M₀ := liftSubgraph hQH M
  have hM₀ : M₀.IsMatching := hM
  have hM₀A : M₀.verts ⊆ A := hMA
  have hZM₀ : (Z : Set V) ⊆ M₀.verts := hZM
  have hd : ∀ v ∈ A,
      2 * q + 2 * Z.card + 7 * (A \ M₀.verts).ncard + Aᶜ.ncard + 1 ≤ (R \ U).degree v := by
    intro v hv
    have hdv := hdegree v hv
    change 2 * q + 2 * Z.card + 7 * (A \ M.verts).ncard + Aᶜ.ncard + 1 ≤ _
    omega
  let R₀ := R \ U
  let : DecidableRel R₀.Adj := fun x y ↦ Classical.propDecidable (R₀.Adj x y)
  have hd₀ : ∀ v ∈ A,
      2 * q + 2 * Z.card + 7 * (A \ M₀.verts).ncard + Aᶜ.ncard + 1 ≤ R₀.degree v := by
    intro v hv
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hd v hv
  have hc₀ : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
      q < (R₀.between (X : Set V) (Y : Set V)).edgeFinset.card := by
    intro X Y hXY hX hY
    simpa only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] using hcut X Y hXY hX hY
  obtain ⟨N, T, hN, hNA, hTcard, hTZ, hnew⟩ :=
    exists_matching_on_set_using_reservoir H R₀ hRH A heven q hc₀ M₀ hM₀ hM₀A Z hZM₀ hd₀
  have hdis : Disjoint M₀.edgeSet R.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e heM heR
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hadj : M.Adj x y := Subgraph.mem_edgeSet.mp heM
      have hR : R.Adj x y := by simpa only [mem_edgeSet] using heR
      exact (hQ hadj.adj_sub).2 (Or.inl hR)
  have hsupp : (N.spanningCoe ⊓ R).support ⊆ (T : Set V) :=
    reservoir_inter_support_subset R M₀ N T hdis (fun e he ↦ (hnew e he).2)
  let T₀ := T.filter (· ∈ A)
  have hT₀card : T₀.card ≤ 3 * u :=
    (card_filter_le _ _).trans (hTcard.trans (Nat.mul_le_mul_left 3 hu))
  have hT₀B : Disjoint T₀ B := by
    apply Finset.disjoint_left.mpr
    intro v hv hvB
    have hv' := mem_filter.mp hv
    exact Finset.disjoint_left.mp hTZ hv'.1 (mem_filter.mpr ⟨hvB, hv'.2⟩)
  have hsupp₀ : (N.spanningCoe ⊓ R).support ⊆ (T₀ : Set V) := by
    intro v hv
    have hvA : v ∈ A := by
      obtain ⟨w, hw⟩ := hv
      rw [← hNA]
      exact (show N.Adj v w from hw.1).fst_mem
    exact mem_filter.mpr ⟨hsupp hv, hvA⟩
  have hHG : H ≤ G := fun _ _ h ↦ h.1
  refine ⟨liftSubgraph hHG N, T₀, hN, hNA, ?_, hT₀card, hT₀B, hsupp₀⟩
  apply _root_.SimpleGraph.disjoint_left.mpr
  intro x y hU hNxy
  exact (show H.Adj x y from (show N.Adj x y from hNxy).adj_sub).2 hU

end KnownDesign
end

section
namespace KnownDesign

open _root_.SimpleGraph

variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem between_self_support_subset (G : _root_.SimpleGraph V) (A : Set V) :
    (G.between A A).support ⊆ A := by
  rintro v ⟨w, hw⟩
  exact hw.2.elim And.left And.left

omit [Fintype V] in
theorem neighbor_ncard_between_self_le [Finite V] (G : _root_.SimpleGraph V) (A : Set V) (v : V) :
    ((G.between A A).neighborSet v).ncard ≤ (G.neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite V
  exact Set.ncard_le_ncard (fun _ h ↦ h.1)

omit [Fintype V] in
theorem neighbor_ncard_le_between_self_add_compl [Finite V] (G : _root_.SimpleGraph V)
    (A : Set V) {v : V} (hv : v ∈ A) :
    (G.neighborSet v).ncard ≤ ((G.between A A).neighborSet v).ncard + Aᶜ.ncard := by
  classical
  let := Fintype.ofFinite V
  have hsub : G.neighborSet v ⊆ (G.between A A).neighborSet v ∪ Aᶜ := by
    intro w hw
    by_cases hwA : w ∈ A
    · exact Or.inl ⟨hw, Or.inl ⟨hv, hwA⟩⟩
    · exact Or.inr hwA
  exact (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)

theorem base_degree_bounds (G R U : _root_.SimpleGraph V)
    (hRG : R ≤ G) (hUG : U ≤ G) (a r i L : ℕ) (v : V)
    (hG : Fintype.card V ≤ (G.neighborSet v).ncard + a)
    (hRlo : r ≤ (R.neighborSet v).ncard + a)
    (hRhi : (R.neighborSet v).ncard ≤ r + a)
    (hUlo : i ≤ (U.neighborSet v).ncard + a)
    (hUhi : (U.neighborSet v).ncard ≤ i)
    (hload : ((R ⊓ U).neighborSet v).ncard ≤ L) :
    Fintype.card V ≤ ((G \ (R ⊔ U)).neighborSet v).ncard + r + i + 2 * a ∧
    ((G \ (R ⊔ U)).neighborSet v).ncard + r + i ≤ Fintype.card V + 2 * a + L := by
  have hidentity := base_reservoir_used_degree_identity G R U hRG hUG v
  have hGhi : (G.neighborSet v).ncard ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card (G.neighborSet v)
  omega

theorem active_base_degree_bounds (G R U : _root_.SimpleGraph V)
    (hRG : R ≤ G) (hUG : U ≤ G) (A : Set V) (a r i L : ℕ)
    (hsmall : Aᶜ.ncard ≤ a) (hri : r + i + 3 * a ≤ Fintype.card V)
    (hG : ∀ v, Fintype.card V ≤ (G.neighborSet v).ncard + a)
    (hRlo : ∀ v, r ≤ (R.neighborSet v).ncard + a)
    (hRhi : ∀ v, (R.neighborSet v).ncard ≤ r + a)
    (hUlo : ∀ v, i ≤ (U.neighborSet v).ncard + a)
    (hUhi : ∀ v, (U.neighborSet v).ncard ≤ i)
    (hload : ∀ v, ((R ⊓ U).neighborSet v).ncard ≤ L) :
    (∀ v ∈ A, Fintype.card V - r - i - 3 * a ≤
      (((G \ (R ⊔ U)).between A A).neighborSet v).ncard) ∧
    (∀ v, (((G \ (R ⊔ U)).between A A).neighborSet v).ncard ≤
      Fintype.card V - r - i + 2 * a + L) := by
  constructor
  · intro v hv
    have hb := (base_degree_bounds G R U hRG hUG a r i L v
      (hG v) (hRlo v) (hRhi v) (hUlo v) (hUhi v) (hload v)).1
    have hrestrict := neighbor_ncard_le_between_self_add_compl (G \ (R ⊔ U)) A hv
    omega
  · intro v
    have hb := (base_degree_bounds G R U hRG hUG a r i L v
      (hG v) (hRlo v) (hRhi v) (hUlo v) (hUhi v) (hload v)).2
    have hrestrict := neighbor_ncard_between_self_le (G \ (R ⊔ U)) A v
    omega

theorem active_base_uncovered_bound (A : Set V) (a r i L c : ℕ)
    (hri : r + i + 3 * a ≤ Fintype.card V)
    (hsize : Fintype.card V ≤ c * (Fintype.card V - r - i - 3 * a + 1)) :
    A.ncard * ((Fintype.card V - r - i + 2 * a + L) + 1 -
      (Fintype.card V - r - i - 3 * a)) ≤
    (c * (5 * a + L + 1)) * ((Fintype.card V - r - i + 2 * a + L) + 1) := by
  have hA : A.ncard ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card A
  have hdiff : ((Fintype.card V - r - i + 2 * a + L) + 1 -
      (Fintype.card V - r - i - 3 * a)) = 5 * a + L + 1 := by omega
  rw [hdiff]
  have hsize' : Fintype.card V ≤ c * (Fintype.card V - r - i + 2 * a + L + 1) :=
    hsize.trans (Nat.mul_le_mul_left c (by omega))
  nlinarith only [Nat.mul_le_mul_right (5 * a + L + 1) (hA.trans hsize')]

omit [Fintype V] in
theorem available_reservoir_degree_lower [Finite V] (R U : _root_.SimpleGraph V) (r a L : ℕ)
    (hR : ∀ v, r ≤ (R.neighborSet v).ncard + a)
    (hload : ∀ v, ((R ⊓ U).neighborSet v).ncard ≤ L) :
    ∀ v, r ≤ ((R \ U).neighborSet v).ncard + a + L := by
  classical
  let := Fintype.ofFinite V
  intro v
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (R.neighborSet v) (U.neighborSet v)
  rw [neighborSet_sdiff]
  have hr := hR v
  have hl := hload v
  rw [neighborSet_inf] at hl
  omega

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
theorem cut_edge_ncard_le_of_degree_bound [Finite V] (R : _root_.SimpleGraph V)
    (X Y : Finset V) (hXY : Disjoint X Y) (L : ℕ)
    (hL : ∀ v ∈ X, (R.neighborSet v).ncard ≤ L) :
    (R.between (X : Set V) (Y : Set V)).edgeSet.ncard ≤ X.card * L := by
  classical
  let := Fintype.ofFinite V
  let C := R.between (X : Set V) (Y : Set V)
  have hC : C.IsBipartiteWith (X : Set V) (Y : Set V) :=
    R.between_isBipartiteWith (Finset.disjoint_coe.mpr hXY)
  have hcount : C.edgeFinset.card ≤ X.card * L := by
    rw [← C.isBipartiteWith_sum_degrees_eq_card_edges hC]
    calc
      ∑ v ∈ X, C.degree v ≤ ∑ _v ∈ X, L := by
        apply sum_le_sum
        intro v hv
        have hd := Set.ncard_le_ncard (show C.neighborSet v ⊆ R.neighborSet v from fun _ h ↦ h.1)
        simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hd.trans (hL v hv)
      _ = X.card * L := by simp
  simpa only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] using hcount

omit [DecidableEq V] [Fintype V] in
theorem reservoir_cut_after_loads [Finite V] (R U : _root_.SimpleGraph V)
    (X Y : Finset V) (hXY : Disjoint X Y) (L : ℕ)
    (hL : ∀ v ∈ X, ((R ⊓ U).neighborSet v).ncard ≤ L) :
    (R.between (X : Set V) (Y : Set V)).edgeSet.ncard ≤
      ((R \ U).between (X : Set V) (Y : Set V)).edgeSet.ncard + X.card * L := by
  classical
  let := Fintype.ofFinite V
  have hdecomp : R.between (X : Set V) (Y : Set V) =
      (R \ U).between (X : Set V) (Y : Set V) ⊔
      (R ⊓ U).between (X : Set V) (Y : Set V) := by
    ext x y
    simp only [between_adj, sup_adj, sdiff_adj, inf_adj]
    tauto
  have hcount := cut_edge_ncard_le_of_degree_bound (R ⊓ U) X Y hXY L hL
  calc
    (R.between (X : Set V) (Y : Set V)).edgeSet.ncard =
        (((R \ U).between (X : Set V) (Y : Set V)).edgeSet ∪
          ((R ⊓ U).between (X : Set V) (Y : Set V)).edgeSet).ncard := by
      rw [hdecomp, edgeSet_sup]
    _ ≤ ((R \ U).between (X : Set V) (Y : Set V)).edgeSet.ncard +
        ((R ⊓ U).between (X : Set V) (Y : Set V)).edgeSet.ncard := Set.ncard_union_le _ _
    _ ≤ ((R \ U).between (X : Set V) (Y : Set V)).edgeSet.ncard + X.card * L :=
      Nat.add_le_add_left hcount _

theorem reservoir_cut_survives_loads (R U : _root_.SimpleGraph V) (q L : ℕ)
    (hL : ∀ v, ((R ⊓ U).neighborSet v).ncard ≤ L)
    (hcut : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
      q * (L + 1) < (R.between (X : Set V) (Y : Set V)).edgeSet.ncard) :
    ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
      q < ((R \ U).between (X : Set V) (Y : Set V)).edgeFinset.card := by
  intro X Y hXY hX hY
  have hbound := reservoir_cut_after_loads R U X Y hXY L (fun v _ ↦ hL v)
  have hlarge := hcut X Y hXY hX hY
  rw [hX] at hbound
  have h : q < ((R \ U).between (X : Set V) (Y : Set V)).edgeSet.ncard := by
    nlinarith only [hbound, hlarge]
  simpa only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] using h

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem exists_balanced_matching_packing_round
    (G U R : _root_.SimpleGraph V) (hRG : R ≤ G) (hUG : U ≤ G)
    (A : Set V) (heven : Even A.ncard) (a r i L c q K b : ℕ)
    (hn : 0 < Fintype.card V) (hsmall : Aᶜ.ncard ≤ a)
    (hri : r + i + 3 * a ≤ Fintype.card V)
    (hsize : Fintype.card V ≤ c * (Fintype.card V - r - i - 3 * a + 1))
    (hbad : Fintype.card V ≤ K * (b + 1))
    (hb : b ≤ Fintype.card V - r - i - 3 * a)
    (hmargin : 2 * q + 2 * b + 7 * (c * (5 * a + L + 1)) + 2 * a + L + 1 ≤ r)
    (hG : ∀ v, Fintype.card V ≤ (G.neighborSet v).ncard + a)
    (hRlo : ∀ v, r ≤ (R.neighborSet v).ncard + a)
    (hRhi : ∀ v, (R.neighborSet v).ncard ≤ r + a)
    (hUlo : ∀ v, i ≤ (U.neighborSet v).ncard + a)
    (hUhi : ∀ v, (U.neighborSet v).ncard ≤ i)
    (hload : ∀ v, reservoirLoad U R v ≤ L)
    (hbalanced : IsLoadBalanced K (reservoirLoad U R))
    (hcut : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
      q * (L + 1) < (R.between (X : Set V) (Y : Set V)).edgeSet.ncard) :
    ∃ N : G.Subgraph, N.IsMatching ∧ N.verts = A ∧ Disjoint U N.spanningCoe ∧
      IsLoadBalanced K (reservoirLoad (U ⊔ N.spanningCoe) R) ∧
      totalLoad (reservoirLoad (U ⊔ N.spanningCoe) R) ≤
        totalLoad (reservoirLoad U R) + 3 * (c * (5 * a + L + 1)) := by
  classical
  let Q := (G \ (R ⊔ U)).between A A
  let : DecidableRel Q.Adj := fun x y ↦ Classical.propDecidable (Q.Adj x y)
  let B := overloadedVertices K (reservoirLoad U R)
  have hB : B.card ≤ b := by
    have h := (overloadedVertices_card_mul_lt K (reservoirLoad U R) hn).trans_le hbad
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h)
  have hload' : ∀ v, ((R ⊓ U).neighborSet v).ncard ≤ L := by
    intro v
    simpa only [reservoirLoad, inf_comm] using hload v
  obtain ⟨hmin', hmax'⟩ := active_base_degree_bounds G R U hRG hUG A a r i L
    hsmall hri hG hRlo hRhi hUlo hUhi hload'
  have hmin : ∀ v ∈ A, Fintype.card V - r - i - 3 * a ≤ Q.degree v := by
    intro v hv
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hmin' v hv
  have hmax : ∀ v, Q.degree v ≤ Fintype.card V - r - i + 2 * a + L := by
    intro v
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hmax' v
  have hdegree : ∀ v ∈ A,
      2 * q + 2 * B.card + 7 * (c * (5 * a + L + 1)) + Aᶜ.ncard + 1 ≤ (R \ U).degree v := by
    intro v _
    have hd := available_reservoir_degree_lower R U r a L hRlo hload' v
    have hd' : 2 * q + 2 * B.card + 7 * (c * (5 * a + L + 1)) + Aᶜ.ncard + 1 ≤
        ((R \ U).neighborSet v).ncard := by omega
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hd'
  obtain ⟨N, T, hN, hNA, hNU, hT, hTB, hsupp⟩ := exists_matching_packing_round G U R Q hRG
    between_le A heven (between_self_support_subset _ A) B
    (Fintype.card V - r - i - 3 * a) (Fintype.card V - r - i + 2 * a + L)
    (c * (5 * a + L + 1)) q hmin hmax (hB.trans hb)
    (active_base_uncovered_bound A a r i L c hri hsize) hdegree
    (reservoir_cut_survives_loads R U q L hload' hcut)
  obtain ⟨hbal, htotal⟩ := reservoirLoad_step U R N hN hNU T hsupp K hbalanced hTB
  exact ⟨N, hN, hNA, hNU, hbal, htotal.trans (Nat.add_le_add_left hT _)⟩

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

variable {V : Type*} [Fintype V]

inductive IsMatchingPacking (G : _root_.SimpleGraph V) (A : ℕ → Set V) :
    ℕ → _root_.SimpleGraph V → Prop
  | nil : IsMatchingPacking G A 0 ⊥
  | snoc {i : ℕ} {U : _root_.SimpleGraph V} (previous : IsMatchingPacking G A i U)
      (M : G.Subgraph) (matching : M.IsMatching) (covers : M.verts = A i)
      (disjoint : Disjoint U M.spanningCoe) :
      IsMatchingPacking G A (i + 1) (U ⊔ M.spanningCoe)

namespace IsMatchingPacking

variable {G U : _root_.SimpleGraph V} {A : ℕ → Set V} {i : ℕ}

omit [Fintype V] in
theorem used_le (h : IsMatchingPacking G A i U) : U ≤ G := by
  induction h with
  | nil => exact bot_le
  | snoc _ M _ _ _ ih =>
    exact sup_le ih (fun _ _ hadj ↦ (show M.Adj _ _ from hadj).adj_sub)

omit [Fintype V] in
theorem degree_add_absences [Finite V] (h : IsMatchingPacking G A i U) (v : V) :
    (U.neighborSet v).ncard + ∑ j ∈ range i, (if v ∈ A j then 0 else 1) = i := by
  classical
  let := Fintype.ofFinite V
  induction h with
  | nil => simp
  | @snoc i U previous M matching covers disjoint ih =>
    rw [neighbor_ncard_sup_of_disjoint U M.spanningCoe disjoint,
      matching_neighbor_ncard G M matching, covers, sum_range_succ]
    split_ifs <;> omega

omit [Fintype V] in
theorem degree_bounds [Finite V] (h : IsMatchingPacking G A i U) (m a : ℕ) (him : i ≤ m)
    (habs : ∀ v, ∑ j ∈ range m, (if v ∈ A j then 0 else 1) ≤ a) :
    (∀ v, i ≤ (U.neighborSet v).ncard + a) ∧
    (∀ v, (U.neighborSet v).ncard ≤ i) := by
  classical
  let := Fintype.ofFinite V
  have hbound : ∀ v, ∑ j ∈ range i, (if v ∈ A j then 0 else 1) ≤ a := by
    intro v
    exact (sum_le_sum_of_subset (range_mono him)).trans (habs v)
  constructor
  · intro v
    have heq := h.degree_add_absences v
    have hb := hbound v
    omega
  · intro v
    have heq := h.degree_add_absences v
    omega

omit [Fintype V] in
theorem exists_family_exact (h : IsMatchingPacking G A i U) :
    ∃ M : Fin i → G.Subgraph,
      (∀ j, (M j).IsMatching ∧ (M j).verts = A j ∧ (M j).spanningCoe ≤ U) ∧
      Pairwise (fun j k ↦ Disjoint (M j).spanningCoe (M k).spanningCoe) ∧
      (⨆ j, (M j).spanningCoe) = U := by
  induction h with
  | nil =>
    exact ⟨Fin.elim0, fun j ↦ j.elim0, (fun j ↦ j.elim0), by simp⟩
  | @snoc i U previous N hN hNA hUN ih =>
    obtain ⟨M, hM, hpair, hunion⟩ := ih
    refine ⟨Fin.snoc M N, ?_, ?_, ?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last, Fin.val_last] using ⟨hN, hNA, le_sup_right (a := U)⟩
      | cast j =>
        simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using
          ⟨(hM j).1, (hM j).2.1, (hM j).2.2.trans le_sup_left⟩
    · intro j k hne
      induction j using Fin.lastCases with
      | last =>
        induction k using Fin.lastCases with
        | last => exact (hne rfl).elim
        | cast k =>
          simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
            (hUN.mono_left (hM k).2.2).symm
      | cast j =>
        induction k using Fin.lastCases with
        | last =>
          simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hUN.mono_left (hM j).2.2
        | cast k =>
          simpa only [Fin.snoc_castSucc] using hpair (fun heq ↦ hne (congrArg Fin.castSucc heq))
    · apply le_antisymm
      · apply iSup_le
        intro j
        induction j using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using (le_sup_right (a := U) (b := N.spanningCoe))
        | cast j =>
          simpa only [Fin.snoc_castSucc] using (hM j).2.2.trans (le_sup_left (b := N.spanningCoe))
      · apply sup_le
        · rw [← hunion]
          apply iSup_le
          intro j
          exact (by simpa only [Fin.snoc_castSucc] using
            (le_iSup (fun k ↦ ((Fin.snoc M N : Fin (i + 1) → G.Subgraph) k).spanningCoe)
              j.castSucc))
        · exact (by simpa only [Fin.snoc_last] using
            (le_iSup (fun k ↦ ((Fin.snoc M N : Fin (i + 1) → G.Subgraph) k).spanningCoe)
              (Fin.last i)))

omit [Fintype V] in
theorem exists_family [Finite V] (h : IsMatchingPacking G A i U) :
    ∃ M : Fin i → G.Subgraph,
      (∀ j, (M j).IsMatching ∧ (M j).verts = A j ∧ (M j).spanningCoe ≤ U) ∧
      Pairwise (fun j k ↦ Disjoint (M j).spanningCoe (M k).spanningCoe) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨M, hM, hp, _⟩ := h.exists_family_exact
  exact ⟨M, hM, hp⟩

end IsMatchingPacking

end KnownDesign
end

section
namespace KnownDesign

theorem affine_growth_le_geometric (S : ℕ → ℝ) (x c : ℝ)
    (hx : 0 ≤ x) (hc : 0 ≤ c) (hzero : S 0 = 0) (N : ℕ)
    (hstep : ∀ i < N, S (i + 1) ≤ (1 + x) * S i + c) :
    ∀ i ≤ N, S i ≤ c * i * (1 + x) ^ i := by
  intro i
  induction i with
  | zero => intro _; simp [hzero]
  | succ i ih =>
    intro hi
    have hiN : i < N := by omega
    have hprev := ih (by omega)
    have hone : 1 ≤ (1 + x) ^ (i + 1) := one_le_pow₀ (by linarith)
    calc
      S (i + 1) ≤ (1 + x) * S i + c := hstep i hiN
      _ ≤ (1 + x) * (c * i * (1 + x) ^ i) + c := by
        have hm := mul_le_mul_of_nonneg_left hprev (show 0 ≤ 1 + x by linarith only [hx])
        linarith only [hm]
      _ ≤ (1 + x) * (c * i * (1 + x) ^ i) + c * (1 + x) ^ (i + 1) := by
        have hm := mul_le_mul_of_nonneg_left hone hc
        linarith only [hm]
      _ = c * (i + 1) * (1 + x) ^ (i + 1) := by rw [pow_succ]; ring
      _ = c * (↑(i + 1) : ℝ) * (1 + x) ^ (i + 1) := by push_cast; rfl

theorem affine_growth_le_exponential (S : ℕ → ℝ) (b c : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hzero : S 0 = 0) (N : ℕ) (hN : 0 < N)
    (hstep : ∀ i < N, S (i + 1) ≤ (1 + b / N) * S i + c) :
    ∀ i ≤ N, S i ≤ c * N * Real.exp b := by
  intro i hi
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : 0 ≤ b / N := div_nonneg hb hNR.le
  have hg := affine_growth_le_geometric S (b / N) c hx hc hzero N hstep i hi
  have hpow : (1 + b / N) ^ i ≤ Real.exp ((b / N) * i) := by
    have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + b / N)
      (by simpa only [add_comm] using Real.add_one_le_exp (b / N)) i
    simpa only [← Real.exp_nat_mul, mul_comm] using h
  have hiR : (i : ℝ) ≤ N := by exact_mod_cast hi
  have hexponent : (b / N) * i ≤ b := by
    calc
      (b / N) * i ≤ (b / N) * N := mul_le_mul_of_nonneg_left hiR hx
      _ = b := by field_simp
  calc
    S i ≤ c * i * (1 + b / N) ^ i := hg
    _ ≤ c * i * Real.exp ((b / N) * i) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ c * N * Real.exp b := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hiR hc)
        (Real.exp_le_exp.mpr hexponent) (Real.exp_nonneg _) (by positivity)

end KnownDesign
end

section
namespace KnownDesign

def packingTotalBound (n a c K : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => packingTotalBound n a c K i +
      3 * c * (5 * a + K * packingTotalBound n a c K i / n + 3)

def packingLoadBound (n a c K i : ℕ) : ℕ :=
  K * packingTotalBound n a c K i / n + 2

theorem packingTotalBound_succ (n a c K i : ℕ) :
    packingTotalBound n a c K (i + 1) = packingTotalBound n a c K i +
      3 * (c * (5 * a + packingLoadBound n a c K i + 1)) := by
  simp only [packingTotalBound, packingLoadBound]
  ring

theorem packingTotalBound_monotone (n a c K : ℕ) : Monotone (packingTotalBound n a c K) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [packingTotalBound_succ]
  exact Nat.le_add_right _ _

theorem packingLoadBound_monotone (n a c K : ℕ) : Monotone (packingLoadBound n a c K) := by
  intro i j hij
  exact Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.mul_le_mul_left K (packingTotalBound_monotone n a c K hij))) 2

theorem IsLoadBalanced.le_packingLoadBound {V : Type*} [Fintype V]
    (load : V → ℕ) (a c K i : ℕ) (hn : 0 < Fintype.card V)
    (hbal : IsLoadBalanced K load)
    (htotal : totalLoad load ≤ packingTotalBound (Fintype.card V) a c K i) :
    ∀ v, load v ≤ packingLoadBound (Fintype.card V) a c K i := by
  classical
  intro v
  have h : load v * Fintype.card V ≤
      K * packingTotalBound (Fintype.card V) a c K i + 2 * Fintype.card V := by
    have ht := Nat.mul_le_mul_left K htotal
    have hb := hbal v
    nlinarith only [ht, hb]
  have hd := (Nat.le_div_iff_mul_le hn).mpr h
  simpa only [Nat.add_mul_div_right _ _ hn, packingLoadBound] using hd

theorem packingTotalBound_le_exponential (n a c K : ℕ) (hn : 0 < n) (i : ℕ) (hi : i ≤ n) :
    (packingTotalBound n a c K i : ℝ) ≤
      (3 * c * (5 * a + 3)) * n * Real.exp (3 * c * K) := by
  have hstep : ∀ j < n,
      (packingTotalBound n a c K (j + 1) : ℝ) ≤
        (1 + (3 * c * K : ℝ) / n) * packingTotalBound n a c K j + 3 * c * (5 * a + 3) := by
    intro j _
    have hd : ((K * packingTotalBound n a c K j / n : ℕ) : ℝ) ≤
        (K : ℝ) * packingTotalBound n a c K j / n := by
      simpa only [Nat.cast_mul] using
        (Nat.cast_div_le (m := K * packingTotalBound n a c K j) (n := n) (α := ℝ))
    rw [packingTotalBound]
    push_cast
    calc
      (packingTotalBound n a c K j : ℝ) + 3 * c *
          (5 * a + (K * packingTotalBound n a c K j / n : ℕ) + 3) ≤
        packingTotalBound n a c K j + 3 * c *
          (5 * a + (K : ℝ) * packingTotalBound n a c K j / n + 3) := by
        nlinarith only [mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ 3 * c by positivity)]
      _ = _ := by ring
  exact affine_growth_le_exponential (fun j ↦ (packingTotalBound n a c K j : ℝ))
    (3 * c * K) (3 * c * (5 * a + 3)) (by positivity) (by positivity)
    (by simp [packingTotalBound]) n hn hstep i hi

theorem packingLoadBound_le_exponential (n a c K : ℕ) (hn : 0 < n) (i : ℕ) (hi : i ≤ n) :
    (packingLoadBound n a c K i : ℝ) ≤
      (3 * c * K * (5 * a + 3)) * Real.exp (3 * c * K) + 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : ((K * packingTotalBound n a c K i / n : ℕ) : ℝ) ≤
      (K : ℝ) * packingTotalBound n a c K i / n := by
    simpa only [Nat.cast_mul] using
      (Nat.cast_div_le (m := K * packingTotalBound n a c K i) (n := n) (α := ℝ))
  have ht := packingTotalBound_le_exponential n a c K hn i hi
  have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (show (0 : ℝ) ≤ K by positivity)) hnR.le
  have heq : (K : ℝ) * ((3 * c * (5 * a + 3)) * n * Real.exp (3 * c * K)) / n =
      (3 * c * K * (5 * a + 3)) * Real.exp (3 * c * K) := by
    field_simp
  rw [heq] at hdiv
  dsimp only [packingLoadBound]
  push_cast
  linarith only [hd, hdiv]

theorem eventually_packing_load_small (c K B : ℕ) (hB : 0 < B) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : ℕ, (a : ℝ) ≤ epsilon * n + 2 → ∀ i ≤ n,
        B * a ≤ n ∧ B * packingLoadBound n a c K i ≤ n := by
  let C : ℝ := 3 * c * K * Real.exp (3 * c * K)
  let epsilon : ℝ := 1 / (20 * B * (C + 1))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hepsilon : 0 < epsilon := by dsimp [epsilon]; positivity
  have hε : (20 * B * (C + 1)) * epsilon = 1 := by
    dsimp only [epsilon]
    field_simp
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B * (13 * C + 4))
  refine ⟨epsilon, hepsilon, N, ?_⟩
  intro n hn a ha i hi
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := by nlinarith only [hN, hNn, hC, hBR]
  have hnpos : 0 < n := by exact_mod_cast hnR
  have hnlarge : 4 * B * (13 * C + 4) < (n : ℝ) := hN.trans_le hNn
  have hεn := congrArg (fun x : ℝ ↦ x * n) hε
  have haB := mul_le_mul_of_nonneg_left ha hBR.le
  have hCε : 0 ≤ (B : ℝ) * C * epsilon * n := by positivity
  have hεn0 : 0 ≤ (B : ℝ) * epsilon * n := by positivity
  have hBa : (B : ℝ) * a ≤ n := by
    nlinarith only [haB, hεn, hCε, hnlarge, hBR, mul_nonneg hBR.le hC]
  have hload := packingLoadBound_le_exponential n a c K hnpos i hi
  have hload' : (packingLoadBound n a c K i : ℝ) ≤ C * (5 * a + 3) + 2 := by
    dsimp only [C]
    nlinarith only [hload]
  have hlB := mul_le_mul_of_nonneg_left hload' hBR.le
  have haBC := mul_le_mul_of_nonneg_left ha (mul_nonneg hBR.le hC)
  have hBL : (B : ℝ) * packingLoadBound n a c K i ≤ n := by
    nlinarith only [hlB, haBC, hεn, hεn0, hnlarge, hBR, mul_nonneg hBR.le hC]
  exact ⟨by exact_mod_cast hBa, by exact_mod_cast hBL⟩

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem exists_prescribed_matching_packing
    (G R : _root_.SimpleGraph V) (hRG : R ≤ G)
    (A : ℕ → Set V) (m a r c q K b : ℕ)
    (hn : 0 < Fintype.card V)
    (heven : ∀ i < m, Even (A i).ncard)
    (hsmall : ∀ i < m, (A i)ᶜ.ncard ≤ a)
    (habs : ∀ v, ∑ i ∈ range m, (if v ∈ A i then 0 else 1) ≤ a)
    (hri : r + m + 3 * a ≤ Fintype.card V)
    (hsize : Fintype.card V ≤ c * (Fintype.card V - r - m - 3 * a + 1))
    (hbad : Fintype.card V ≤ K * (b + 1))
    (hb : b ≤ Fintype.card V - r - m - 3 * a)
    (hmargin : 2 * q + 2 * b +
      7 * (c * (5 * a + packingLoadBound (Fintype.card V) a c K m + 1)) +
      2 * a + packingLoadBound (Fintype.card V) a c K m + 1 ≤ r)
    (hG : ∀ v, Fintype.card V ≤ (G.neighborSet v).ncard + a)
    (hRlo : ∀ v, r ≤ (R.neighborSet v).ncard + a)
    (hRhi : ∀ v, (R.neighborSet v).ncard ≤ r + a)
    (hcut : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
      q * (packingLoadBound (Fintype.card V) a c K m + 1) <
        (R.between (X : Set V) (Y : Set V)).edgeSet.ncard) :
    ∃ M : Fin m → G.Subgraph,
      (∀ i, (M i).IsMatching ∧ (M i).verts = A i) ∧
      Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) := by
  classical
  have aux : ∀ i ≤ m, ∃ U : _root_.SimpleGraph V,
      IsMatchingPacking G A i U ∧ IsLoadBalanced K (reservoirLoad U R) ∧
      totalLoad (reservoirLoad U R) ≤ packingTotalBound (Fintype.card V) a c K i := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨⊥, IsMatchingPacking.nil, ?_, ?_⟩
      · intro v
        simp [reservoirLoad]
      · simp [totalLoad, reservoirLoad, packingTotalBound]
    | succ i ih =>
      intro hi
      have him : i < m := by omega
      obtain ⟨U, hpack, hbalanced, htotal⟩ := ih (by omega)
      let L := packingLoadBound (Fintype.card V) a c K i
      have hL : L ≤ packingLoadBound (Fintype.card V) a c K m :=
        packingLoadBound_monotone _ a c K him.le
      have hload : ∀ v, reservoirLoad U R v ≤ L :=
        hbalanced.le_packingLoadBound _ a c K i hn htotal
      obtain ⟨hUlo, hUhi⟩ := hpack.degree_bounds m a him.le habs
      have hri' : r + i + 3 * a ≤ Fintype.card V := by omega
      have hsize' : Fintype.card V ≤ c * (Fintype.card V - r - i - 3 * a + 1) :=
        hsize.trans (Nat.mul_le_mul_left c (by omega))
      have hb' : b ≤ Fintype.card V - r - i - 3 * a := by omega
      have hmargin' : 2 * q + 2 * b + 7 * (c * (5 * a + L + 1)) + 2 * a + L + 1 ≤ r := by
        have hmul := Nat.mul_le_mul_left (7 * c) hL
        nlinarith only [hmargin, hmul, hL]
      have hcut' : ∀ X Y : Finset V, Disjoint X Y → X.card = q → Y.card = q →
          q * (L + 1) < (R.between (X : Set V) (Y : Set V)).edgeSet.ncard := by
        intro X Y hXY hX hY
        exact (Nat.mul_le_mul_left q (Nat.add_le_add_right hL 1)).trans_lt (hcut X Y hXY hX hY)
      obtain ⟨N, hN, hNA, hdis, hbal, hsum⟩ := exists_balanced_matching_packing_round
        G U R hRG hpack.used_le (A i) (heven i him) a r i L c q K b
        hn (hsmall i him) hri' hsize' hbad hb' hmargin' hG hRlo hRhi hUlo hUhi hload hbalanced hcut'
      refine ⟨U ⊔ N.spanningCoe, hpack.snoc N hN hNA hdis, hbal, ?_⟩
      rw [packingTotalBound_succ]
      exact hsum.trans (Nat.add_le_add_right htotal _)
  obtain ⟨U, hpack, _, _⟩ := aux m le_rfl
  obtain ⟨M, hM, hp⟩ := hpack.exists_family
  exact ⟨M, fun i ↦ ⟨(hM i).1, (hM i).2.1⟩, hp⟩

end KnownDesign
end

section
namespace KnownDesign

theorem packing_parameter_margins (n k m a L : ℕ) (hk : 8 ≤ k)
    (hn : 10000 * k * k ≤ n)
    (hm : k * m + 4 * n ≤ k * n)
    (ha : 10000 * k * k * a ≤ n) (hL : 10000 * k * k * L ≤ n) :
    let r := n / k + 1
    let q := n / (100 * k) + 1
    let b := n / (1000 * k * k)
    r + m + 3 * a ≤ n ∧
    n ≤ k * (n - r - m - 3 * a + 1) ∧
    n ≤ (1000 * k * k) * (b + 1) ∧
    b ≤ n - r - m - 3 * a ∧
    2 * q + 2 * b + 7 * (k * (5 * a + L + 1)) + 2 * a + L + 1 ≤ r ∧
    2 * k * (L + 1) ≤ q := by
  dsimp only
  let r := n / k + 1
  let q := n / (100 * k) + 1
  let b := n / (1000 * k * k)
  have hkpos : 0 < k := by omega
  have hk100 : 100 * k ≤ n := by
    have hc : 100 * k ≤ 10000 * k * k := by nlinarith
    exact hc.trans hn
  have hkr : k * r ≤ n + k := by
    have hd := Nat.div_mul_le_self n k
    dsimp only [r]
    nlinarith only [hd]
  have hrk : n ≤ k * r := by
    have hd := Nat.lt_mul_div_succ n hkpos
    exact hd.le
  have hqa : 100 * k * q ≤ n + 100 * k := by
    have hd := Nat.div_mul_le_self n (100 * k)
    dsimp only [q]
    nlinarith only [hd]
  have hqlo : n < 100 * k * q := Nat.lt_mul_div_succ n (by positivity)
  have hba : (1000 * k * k) * b ≤ n := by
    dsimp only [b]
    nlinarith only [Nat.div_mul_le_self n (1000 * k * k)]
  have hbad : n ≤ (1000 * k * k) * (b + 1) :=
    (Nat.lt_mul_div_succ n (by positivity)).le
  have hka : 3 * k * a ≤ n := by
    have hc : 3 * k ≤ 10000 * k * k := by nlinarith
    exact (Nat.mul_le_mul_right a hc).trans ha
  have hkn : k ≤ n := by omega
  have htotal : k * (r + m + 3 * a) + n ≤ k * n := by
    nlinarith only [hkr, hm, hka, hkn]
  have hri : r + m + 3 * a ≤ n := by
    have hm' : k * (r + m + 3 * a) ≤ k * n := by omega
    exact Nat.le_of_mul_le_mul_left hm' hkpos
  have hsub : n - r - m - 3 * a + r + m + 3 * a = n := by omega
  have hsize : n ≤ k * (n - r - m - 3 * a) := by
    have heq := congrArg (fun x ↦ k * x) hsub
    nlinarith only [htotal, heq]
  have hbk : k * b ≤ n := by
    have hc : k ≤ 1000 * k * k := by nlinarith
    exact (Nat.mul_le_mul_right b hc).trans hba
  have hb : b ≤ n - r - m - 3 * a :=
    Nat.le_of_mul_le_mul_left (hbk.trans hsize) hkpos
  have hqsmall : 8 * k * q ≤ n := by nlinarith only [hqa, hk100]
  have hbsmall : 8 * k * b ≤ n := by
    have hc : 8 * k ≤ 1000 * k * k := by nlinarith
    exact (Nat.mul_le_mul_right b hc).trans hba
  have hrepair : 28 * k * k * (5 * a + L + 1) ≤ n := by
    nlinarith only [ha, hL, hn]
  have herror' : 4 * k * k * (2 * a + L + 1) ≤ n := by
    nlinarith only [ha, hL, hn]
  have herror : 4 * k * (2 * a + L + 1) ≤ n := by
    have hc : 4 * k ≤ 4 * k * k := by nlinarith
    exact (Nat.mul_le_mul_right (2 * a + L + 1) hc).trans herror'
  have hmargin : 2 * q + 2 * b + 7 * (k * (5 * a + L + 1)) + 2 * a + L + 1 ≤ r := by
    have hmul : k * (2 * q + 2 * b + 7 * (k * (5 * a + L + 1)) + 2 * a + L + 1) ≤ k * r := by
      nlinarith only [hqsmall, hbsmall, hrepair, herror, hrk]
    exact Nat.le_of_mul_le_mul_left hmul hkpos
  have hcut' : 200 * k * k * (L + 1) ≤ n := by nlinarith only [hL, hn]
  have hcut : 2 * k * (L + 1) ≤ q := by
    have hmul : (100 * k) * (2 * k * (L + 1)) ≤ (100 * k) * q := by
      nlinarith only [hcut', hqlo]
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  exact ⟨hri, hsize.trans (Nat.mul_le_mul_left k (Nat.le_succ _)), hbad, hb, hmargin, hcut⟩

end KnownDesign
end

section
namespace KnownDesign

open Finset

theorem uniform_abs_deviation_cardRatio_le
    {K : Type*} [Fintype K] [Nonempty K]
    (n : ℕ) (hn : 0 < n) (F : (Fin n → K) → ℝ)
    (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t)
    (hLip : RealCoordinateLipschitzFin F c) :
    (({z : Fin n → K | t ≤ |F z - finiteAverage F|} : Set (Fin n → K)).ncard : ℝ) /
        Fintype.card (Fin n → K) ≤ 2 * Real.exp (-t ^ 2 / (2 * n * c ^ 2)) := by
  classical
  let L := finiteLowerTail F t
  let U := finiteLowerTail (fun z ↦ -F z) t
  let p := Real.exp (-t ^ 2 / (2 * n * c ^ 2))
  let q : ℝ := Fintype.card (Fin n → K)
  have hq : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos
  have hneg : RealCoordinateLipschitzFin (fun z ↦ -F z) c := by
    intro x y i hxy
    simpa only [neg_sub_neg, abs_sub_comm] using hLip x y i hxy
  have hL : (L.card : ℝ) ≤ p * q :=
    (div_le_iff₀ hq).mp (finite_boundedDifferences_lowerTail n F hc ht hn hLip)
  have hU : (U.card : ℝ) ≤ p * q :=
    (div_le_iff₀ hq).mp (finite_boundedDifferences_lowerTail n (fun z ↦ -F z) hc ht hn hneg)
  have hsub : {z : Fin n → K | t ≤ |F z - finiteAverage F|} ⊆
      (L : Set (Fin n → K)) ∪ (U : Set (Fin n → K)) := by
    intro z hz
    change t ≤ |F z - finiteAverage F| at hz
    rcases le_abs.mp hz with hz | hz
    · right
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simpa only [finiteAverage_neg, sub_neg_eq_add, sub_eq_add_neg, add_comm, neg_neg] using hz
    · left
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      linarith
  have hcard : ({z : Fin n → K | t ≤ |F z - finiteAverage F|} : Set (Fin n → K)).ncard ≤
      L.card + U.card := by
    exact (Set.ncard_le_ncard hsub).trans (by
      simpa only [Set.ncard_coe_finset] using
        Set.ncard_union_le (L : Set (Fin n → K)) (U : Set (Fin n → K)))
  apply (div_le_iff₀ hq).2
  have hcardR : (({z : Fin n → K | t ≤ |F z - finiteAverage F|} : Set (Fin n → K)).ncard : ℝ) ≤
      L.card + U.card := by exact_mod_cast hcard
  change _ ≤ (2 * p) * q
  linarith

end KnownDesign
end

section
namespace KnownDesign

open Finset

theorem finiteAverage_finset_sum {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
    (S : Finset I) (F : I → Ω → ℝ) :
    finiteAverage (fun z ↦ ∑ i ∈ S, F i z) = ∑ i ∈ S, finiteAverage (F i) := by
  unfold finiteAverage
  rw [sum_comm, sum_div]

theorem finiteAverage_eval_indicator {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    [Nonempty K] [DecidableEq K] (v : V) (a : K) :
    finiteAverage (fun z : V → K ↦ if z v = a then (1 : ℝ) else 0) =
      1 / Fintype.card K := by
  classical
  let E := Equiv.funSplitAt v K
  have h := finiteAverage_comp_equiv E
    (fun p : K × ({w : V // w ≠ v} → K) ↦ if p.1 = a then (1 : ℝ) else 0)
  change finiteAverage (fun z : V → K ↦ if z v = a then (1 : ℝ) else 0) = _ at h
  rw [h]
  have hrest : (Fintype.card ({w : V // w ≠ v} → K) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card ({w : V // w ≠ v} → K) ≠ 0)
  have hinner (x : K) :
      (∑ _z : ({w : V // w ≠ v} → K), if x = a then (1 : ℝ) else 0) =
        if x = a then (Fintype.card ({w : V // w ≠ v} → K) : ℝ) else 0 := by
    by_cases hxa : x = a <;> simp only [hxa, ↓reduceIte, sum_const,
      card_univ, nsmul_eq_mul, mul_one, mul_zero]
  have hsum : (∑ p : K × ({w : V // w ≠ v} → K), if p.1 = a then (1 : ℝ) else 0) =
      (Fintype.card ({w : V // w ≠ v} → K) : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hinner]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  rw [finiteAverage, hsum, Fintype.card_prod, Nat.cast_mul]
  field_simp

def uniformBinCount {V K : Type*} [DecidableEq K]
    (S : Finset V) (a : K) (z : V → K) : ℝ :=
  ∑ v ∈ S, if z v = a then 1 else 0

theorem uniformBinCount_eq_card {V K : Type*} [DecidableEq K]
    (S : Finset V) (a : K) (z : V → K) :
    uniformBinCount S a z = ((S.filter fun v ↦ z v = a).card : ℝ) := by
  simp [uniformBinCount]

theorem finiteAverage_uniformBinCount {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    [Nonempty K] [DecidableEq K] (S : Finset V) (a : K) :
    finiteAverage (uniformBinCount S a) = (S.card : ℝ) / Fintype.card K := by
  change finiteAverage (fun z : V → K ↦ ∑ v ∈ S, if z v = a then (1 : ℝ) else 0) = _
  rw [finiteAverage_finset_sum]
  simp only [finiteAverage_eval_indicator, sum_const, nsmul_eq_mul]
  ring

theorem uniformBinCount_coordinate_bound {V K : Type*} [DecidableEq K]
    (S : Finset V) (a : K) :
    ∀ x y : V → K, ∀ i : V, (∀ j, j ≠ i → x j = y j) →
      |uniformBinCount S a x - uniformBinCount S a y| ≤ 1 := by
  classical
  intro x y i hxy
  by_cases hi : i ∈ S
  · have heq : (∑ j ∈ S.erase i, if x j = a then (1 : ℝ) else 0) =
        ∑ j ∈ S.erase i, if y j = a then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [hxy j (mem_erase.mp hj).1]
    unfold uniformBinCount
    rw [← S.sum_erase_add (fun j ↦ if x j = a then (1 : ℝ) else 0) hi,
      ← S.sum_erase_add (fun j ↦ if y j = a then (1 : ℝ) else 0) hi, heq]
    by_cases hx : x i = a <;> by_cases hy : y i = a <;> simp [hx, hy]
  · have heq : uniformBinCount S a x = uniformBinCount S a y := by
      apply sum_congr rfl
      intro j hj
      rw [hxy j (fun hji ↦ hi (hji ▸ hj))]
    simp only [heq, sub_self, abs_zero]
    norm_num

end KnownDesign
end

section
namespace KnownDesign

open Finset

theorem uniform_abs_deviation_cardRatio_le_fintype
    {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [Nonempty K]
    (hn : 0 < Fintype.card V) (F : (V → K) → ℝ)
    (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t)
    (hLip : ∀ x y : V → K, ∀ i : V, (∀ j, j ≠ i → x j = y j) →
      |F x - F y| ≤ c) :
    (({z : V → K | t ≤ |F z - finiteAverage F|} : Set (V → K)).ncard : ℝ) /
        Fintype.card (V → K) ≤
      2 * Real.exp (-t ^ 2 / (2 * Fintype.card V * c ^ 2)) := by
  classical
  let E := Fintype.equivFin V
  let A : (Fin (Fintype.card V) → K) ≃ (V → K) :=
    Equiv.arrowCongr E.symm (Equiv.refl K)
  have hlocal : RealCoordinateLipschitzFin (fun z ↦ F (A z)) c := by
    intro x y i hxy
    apply hLip (A x) (A y) (E.symm i)
    intro j hji
    change x (E j) = y (E j)
    apply hxy
    intro heq
    apply hji
    apply E.injective
    simpa only [E.apply_symm_apply] using heq
  have htail := uniform_abs_deviation_cardRatio_le (Fintype.card V) hn
    (fun z ↦ F (A z)) c t hc ht hlocal
  rw [finiteAverage_comp_equiv A F] at htail
  have hcard := ncard_setOf_comp_equiv A (fun z ↦ t ≤ |F z - finiteAverage F|)
  rw [hcard, Fintype.card_congr A] at htail
  exact htail

theorem uniformBinCount_restrict {V K : Type*} [Finite V]
    [DecidableEq K] (S : Finset V) (a : K) (z : V → K) :
    uniformBinCount S a z = uniformBinCount (univ : Finset S) a (fun x ↦ z x.1) := by
  classical
  let := Fintype.ofFinite V
  change (∑ v ∈ S, if z v = a then (1 : ℝ) else 0) =
    ∑ v : S, if z v.1 = a then (1 : ℝ) else 0
  exact Finset.sum_subtype S (fun _ ↦ Iff.rfl) _

theorem bin_count_deviation_cardRatio_le
    {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [Nonempty K]
    [DecidableEq K] (S : Finset V) (hS : S.Nonempty) (a : K)
    (t : ℝ) (ht : 0 ≤ t) :
    (({z : V → K | t ≤ |uniformBinCount S a z - (S.card : ℝ) / Fintype.card K|} :
      Set (V → K)).ncard : ℝ) / Fintype.card (V → K) ≤
        2 * Real.exp (-t ^ 2 / (2 * S.card)) := by
  classical
  let P : (S → K) → Prop := fun z ↦
    t ≤ |uniformBinCount univ a z - (S.card : ℝ) / Fintype.card K|
  have hratio := eventRatio_eq_of_restriction S P
    {z : V → K | t ≤ |uniformBinCount S a z - (S.card : ℝ) / Fintype.card K|}
    (fun z ↦ by
      change (t ≤ |uniformBinCount S a z - (S.card : ℝ) / Fintype.card K|) ↔ _
      rw [uniformBinCount_restrict S a z])
  rw [hratio]
  have hn : 0 < Fintype.card S := by simpa only [Fintype.card_coe] using card_pos.mpr hS
  have htail := uniform_abs_deviation_cardRatio_le_fintype hn
    (uniformBinCount (univ : Finset S) a) 1 t (by norm_num) ht
    (uniformBinCount_coordinate_bound _ _)
  simpa only [P, finiteAverage_uniformBinCount, card_univ, Fintype.card_coe,
    one_pow, mul_one] using htail

end KnownDesign
end

section
namespace KnownDesign

open Finset

theorem bin_count_deviation_cardRatio_le_of_card_le
    {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [Nonempty K]
    [DecidableEq K] (S : Finset V) (a : K) (t L : ℝ)
    (ht : 0 < t) (hL : 0 < L) (hsize : (S.card : ℝ) ≤ L) :
    (({z : V → K | t ≤ |uniformBinCount S a z - (S.card : ℝ) / Fintype.card K|} :
      Set (V → K)).ncard : ℝ) / Fintype.card (V → K) ≤
        2 * Real.exp (-t ^ 2 / (2 * L)) := by
  classical
  by_cases hS : S.Nonempty
  · apply (bin_count_deviation_cardRatio_le S hS a t ht.le).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply Real.exp_le_exp.mpr
    have hSpos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hm := mul_le_mul_of_nonneg_left hsize (sq_nonneg t)
    nlinarith only [hm]
  · have hSempty : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    have hbad : {z : V → K | t ≤ |uniformBinCount S a z -
        (S.card : ℝ) / Fintype.card K|} = ∅ := by
      ext z
      simp only [hSempty, uniformBinCount, sum_empty, card_empty, Nat.cast_zero,
        zero_div, sub_self, abs_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false]
      exact not_le.mpr ht
    rw [hbad, Set.ncard_empty, Nat.cast_zero, zero_div]
    positivity

theorem exists_uniform_bin_sample_close
    {V K I : Type*} [Finite V] [Fintype K] [Nonempty K]
    [DecidableEq K] [Fintype I] (S : I → Finset V) (a : K)
    (t L : I → ℝ) (ht : ∀ i, 0 < t i) (hL : ∀ i, 0 < L i)
    (hsize : ∀ i, ((S i).card : ℝ) ≤ L i)
    (hprob : (∑ i, 2 * Real.exp (-(t i) ^ 2 / (2 * L i))) < 1) :
    ∃ z : V → K, ∀ i,
      |uniformBinCount (S i) a z - ((S i).card : ℝ) / Fintype.card K| < t i := by
  classical
  let := Fintype.ofFinite V
  let bad : I → Set (V → K) := fun i ↦
    {z | t i ≤ |uniformBinCount (S i) a z - ((S i).card : ℝ) / Fintype.card K|}
  let q : ℝ := Fintype.card (V → K)
  have hq : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos
  have hbad : ∀ i, ((bad i).ncard : ℝ) ≤
      (2 * Real.exp (-(t i) ^ 2 / (2 * L i))) * q := by
    intro i
    exact (div_le_iff₀ hq).mp
      (bin_count_deviation_cardRatio_le_of_card_le (S i) a (t i) (L i)
        (ht i) (hL i) (hsize i))
  have hsum : (∑ i, ((bad i).ncard : ℝ)) < q := by
    calc
      (∑ i, ((bad i).ncard : ℝ)) ≤
          ∑ i, (2 * Real.exp (-(t i) ^ 2 / (2 * L i))) * q :=
        sum_le_sum (fun i _ ↦ hbad i)
      _ = (∑ i, 2 * Real.exp (-(t i) ^ 2 / (2 * L i))) * q := (sum_mul _ _ _).symm
      _ < q := by simpa only [one_mul] using mul_lt_mul_of_pos_right hprob hq
  have hcount : (∑ i, (bad i).ncard) < Fintype.card (V → K) := by
    dsimp only [q] at hsum
    exact_mod_cast hsum
  obtain ⟨z, hz⟩ := exists_avoiding_of_sum_ncard_lt_card bad hcount
  exact ⟨z, fun i ↦ lt_of_not_ge (hz i)⟩

theorem exists_subset_with_simultaneous_counts
    {V K I : Type*} [Finite V] [DecidableEq V] [Fintype K] [Nonempty K]
    [Fintype I] (U : Finset V) (S : I → Finset V)
    (hSU : ∀ i, S i ⊆ U) (a : K) (t L : I → ℝ)
    (ht : ∀ i, 0 < t i) (hL : ∀ i, 0 < L i)
    (hsize : ∀ i, ((S i).card : ℝ) ≤ L i)
    (hprob : (∑ i, 2 * Real.exp (-(t i) ^ 2 / (2 * L i))) < 1) :
    ∃ R : Finset V, R ⊆ U ∧ ∀ i,
      |((S i ∩ R).card : ℝ) - ((S i).card : ℝ) / Fintype.card K| < t i := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨z, hz⟩ := exists_uniform_bin_sample_close S a t L ht hL hsize hprob
  let R := U.filter fun v ↦ z v = a
  refine ⟨R, filter_subset _ _, ?_⟩
  intro i
  have hinter : S i ∩ R = (S i).filter fun v ↦ z v = a := by
    ext v
    simp only [R, mem_inter, mem_filter]
    constructor
    · exact fun hv ↦ ⟨hv.1, hv.2.2⟩
    · exact fun hv ↦ ⟨hv.1, hSU i hv.1, hv.2⟩
  rw [hinter]
  simpa only [uniformBinCount_eq_card] using hz i

end KnownDesign
end

section
open Filter Finset
open scoped BigOperators Topology

namespace Erdos76
namespace PippengerSpencerParameters

noncomputable section

theorem tendsto_exp_tail_mul_polynomial (c C : ℝ) (r : ℕ) (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ 2 * Real.exp (-c * x) * (C * x ^ r + 1))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ r * Real.exp (-c * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r : ℝ) c hc
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-c * x)) atTop (𝓝 0) := by
    simpa using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ) c hc)
  convert (hpow.const_mul (2 * C)).add (hexp.const_mul 2) using 1
  · ext x
    ring
  · norm_num

theorem exists_exp_tail_mul_polynomial_le_one (c C : ℝ) (r : ℕ) (hc : 0 < c) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      2 * Real.exp (-c * (D : ℝ)) * (C * (D : ℝ) ^ r + 1) ≤ 1 := by
  have hnat :
      Tendsto
        (fun D : ℕ ↦ 2 * Real.exp (-c * (D : ℝ)) * (C * (D : ℝ) ^ r + 1))
        atTop (𝓝 0) :=
    (tendsto_exp_tail_mul_polynomial c C r hc).comp tendsto_natCast_atTop_atTop
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp ((tendsto_order.1 hnat).2 1 zero_lt_one)
  exact ⟨D₀, fun D hD ↦ (hD₀ D hD).le⟩

def batchColors (theta q : ℝ) (s D : ℕ) : ℕ :=
  ∑ i ∈ range s, ⌊theta * q ^ i * (D : ℝ)⌋₊

end
end PippengerSpencerParameters
end Erdos76
end

section
namespace KnownDesign

theorem exists_linear_quadratic_tail_budget (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2 * (n : ℝ) * Real.exp (-c * n) +
        2 * (4 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2) < 1 := by
  obtain ⟨N₀, hN₀⟩ :=
    Erdos76.PippengerSpencerParameters.exists_exp_tail_mul_polynomial_le_one c 2 1 hc
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((2 + c) / c)
  refine ⟨max N₀ (max N₁ 1), ?_⟩
  intro n hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hratio : (2 + c) / c ≤ n := hN₁.trans (by exact_mod_cast
    (le_trans (le_max_left N₁ 1) (le_trans (le_max_right N₀ (max N₁ 1)) hn)))
  have hcn : 2 + c ≤ c * n := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hratio
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have hx := Real.add_one_le_exp (1 : ℝ)
    have he : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [he]
    nlinarith only [hx]
  have h4n : (4 : ℝ) ^ n ≤ Real.exp (2 * n) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h4 n
    simpa only [← Real.exp_nat_mul, mul_comm] using hp
  have hquad : (4 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2) ≤ Real.exp (-c * n) := by
    calc
      (4 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2) ≤
          Real.exp (2 * n) * Real.exp (-c * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right h4n (Real.exp_nonneg _)
      _ = Real.exp (2 * n - c * (n : ℝ) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-c * n) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_left hcn hnR.le]
  calc
    2 * (n : ℝ) * Real.exp (-c * n) +
        2 * (4 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2) ≤
      2 * (n : ℝ) * Real.exp (-c * n) + 2 * Real.exp (-c * n) := by
        linarith
    _ = 2 * Real.exp (-c * n) * ((n : ℝ) + 1) := by ring
    _ < 2 * Real.exp (-c * n) * (2 * (n : ℝ) + 1) := by
      apply mul_lt_mul_of_pos_left (by linarith)
      positivity
    _ ≤ 1 := by simpa only [pow_one] using hN₀ n ((le_max_left _ _).trans hn)

end KnownDesign
end

section
namespace KnownDesign

open Finset

theorem eventually_sample_linear_and_quadratic_families
    (k : ℕ) (hk : 0 < k) (eta : ℝ) (heta : 0 < eta) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V I J : Type*) [Fintype V] [DecidableEq V] [Fintype I] [Fintype J],
      Fintype.card I ≤ n → Fintype.card J ≤ 4 ^ n →
      ∀ U : Finset V, ∀ A : I → Finset V, ∀ B : J → Finset V,
      (∀ i, A i ⊆ U) → (∀ j, B j ⊆ U) →
      (∀ i, (A i).card ≤ n) → (∀ j, (B j).card ≤ n ^ 2) →
      ∃ R : Finset V, R ⊆ U ∧
        (∀ i, |((A i ∩ R).card : ℝ) - (A i).card / k| < eta * n) ∧
        (∀ j, |((B j ∩ R).card : ℝ) - (B j).card / k| < eta * (n : ℝ) ^ 2) := by
  classical
  let c := eta ^ 2 / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_linear_quadratic_tail_budget c hc
  refine ⟨max N₀ 1, ?_⟩
  intro n hn V I J _ _ _ _ hI hJ U A B hAU hBU hA hB
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let S : I ⊕ J → Finset V := Sum.elim A B
  let t : I ⊕ J → ℝ := Sum.elim (fun _ ↦ eta * n) (fun _ ↦ eta * (n : ℝ) ^ 2)
  let L : I ⊕ J → ℝ := Sum.elim (fun _ ↦ n) (fun _ ↦ (n : ℝ) ^ 2)
  have hexp₁ : -(eta * (n : ℝ)) ^ 2 / (2 * n) = -c * n := by
    dsimp only [c]
    field_simp
  have hexp₂ : -(eta * (n : ℝ) ^ 2) ^ 2 / (2 * (n : ℝ) ^ 2) =
      -c * (n : ℝ) ^ 2 := by
    dsimp only [c]
    field_simp
  have hprob : (∑ i : I ⊕ J, 2 * Real.exp (-(t i) ^ 2 / (2 * L i))) < 1 := by
    rw [Fintype.sum_sum_type]
    simp only [t, L, Sum.elim_inl, Sum.elim_inr, hexp₁, hexp₂,
      sum_const, card_univ, nsmul_eq_mul]
    have hIR : (Fintype.card I : ℝ) ≤ n := by exact_mod_cast hI
    have hJR : (Fintype.card J : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast hJ
    calc
      (Fintype.card I : ℝ) * (2 * Real.exp (-c * n)) +
          (Fintype.card J : ℝ) * (2 * Real.exp (-c * (n : ℝ) ^ 2)) ≤
        (n : ℝ) * (2 * Real.exp (-c * n)) +
          (4 : ℝ) ^ n * (2 * Real.exp (-c * (n : ℝ) ^ 2)) := by
        exact add_le_add (mul_le_mul_of_nonneg_right hIR (by positivity))
          (mul_le_mul_of_nonneg_right hJR (by positivity))
      _ = 2 * (n : ℝ) * Real.exp (-c * n) +
          2 * (4 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2) := by ring
      _ < 1 := hN₀ n ((le_max_left _ _).trans hn)
  obtain ⟨R, hRU, hR⟩ := exists_subset_with_simultaneous_counts U S
    (by intro i; cases i with | inl i => exact hAU i | inr j => exact hBU j)
    (⟨0, hk⟩ : Fin k) t L
    (by intro i; cases i <;> dsimp only [t, Sum.elim_inl, Sum.elim_inr] <;> positivity)
    (by intro i; cases i <;> dsimp only [L, Sum.elim_inl, Sum.elim_inr] <;> positivity)
    (by
      intro i
      cases i with
      | inl i =>
        dsimp only [S, L, Sum.elim_inl]
        exact_mod_cast hA i
      | inr j =>
        dsimp only [S, L, Sum.elim_inr]
        exact_mod_cast hB j)
    hprob
  refine ⟨R, hRU, ?_, ?_⟩
  · intro i
    simpa only [S, t, Sum.elim_inl, Fintype.card_fin] using hR (Sum.inl i)
  · intro j
    simpa only [S, t, Sum.elim_inr, Fintype.card_fin] using hR (Sum.inr j)

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

theorem eventually_exists_graph_edge_sample (k : ℕ) (hk : 0 < k)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : _root_.SimpleGraph (Fin n),
      ∃ P : Finset (Sym2 (Fin n)), P ⊆ G.edgeFinset ∧
        (∀ v : Fin n, |((G.incidenceFinset v ∩ P).card : ℝ) - (G.degree v : ℝ) / k| <
          eta * n) ∧
        (∀ A B : Finset (Fin n),
          |(((G.between (A : Set (Fin n)) (B : Set (Fin n))).edgeFinset ∩ P).card : ℝ) -
              (G.between (A : Set (Fin n)) (B : Set (Fin n))).edgeFinset.card / k| <
            eta * (n : ℝ) ^ 2) := by
  classical
  obtain ⟨N, hN⟩ := eventually_sample_linear_and_quadratic_families k hk eta heta
  refine ⟨N, ?_⟩
  intro n hn G
  let I := Fin n
  let J := Finset (Fin n) × Finset (Fin n)
  let A : I → Finset (Sym2 (Fin n)) := fun v ↦ G.incidenceFinset v
  let B : J → Finset (Sym2 (Fin n)) := fun p ↦
    (G.between (p.1 : Set (Fin n)) (p.2 : Set (Fin n))).edgeFinset
  have hI : Fintype.card I ≤ n := by simp only [I, Fintype.card_fin, le_refl]
  have hJ : Fintype.card J ≤ 4 ^ n := by
    simp only [J, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    rw [← mul_pow]
    norm_num
  have hA : ∀ i, A i ⊆ G.edgeFinset := fun i ↦ G.incidenceFinset_subset i
  have hB : ∀ p, B p ⊆ G.edgeFinset := fun p ↦ edgeFinset_mono between_le
  have hAsize : ∀ i, (A i).card ≤ n := by
    intro i
    dsimp only [A]
    rw [card_incidenceFinset_eq_degree]
    simpa only [Fintype.card_fin] using (G.degree_lt_card_verts i).le
  have hBsize : ∀ p, (B p).card ≤ n ^ 2 := by
    intro p
    exact ((G.between (p.1 : Set (Fin n)) (p.2 : Set (Fin
      n))).card_edgeFinset_le_card_choose_two).trans
      (by simpa only [Fintype.card_fin] using Nat.choose_le_pow n 2)
  obtain ⟨P, hP, hPA, hPB⟩ := hN n hn (Sym2 (Fin n)) I J hI hJ
    G.edgeFinset A B hA hB hAsize hBsize
  refine ⟨P, hP, ?_, ?_⟩
  · intro v
    simpa only [A, card_incidenceFinset_eq_degree] using hPA v
  · intro S T
    exact hPB (S, T)

end KnownDesign
end

section
namespace KnownDesign

open Finset
open SimpleGraph

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem between_degree_eq_card_filter (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) {v : V} (hv : v ∈ A) :
    (G.between (A : Set V) (B : Set V)).degree v = (B.filter (G.Adj v)).card := by
  classical
  have hvB : v ∉ B := fun hvB ↦ disjoint_left.mp hAB hv hvB
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [mem_neighborFinset, between_adj, mem_coe, mem_filter, hv, hvB,
    true_and, false_and, or_false, and_comm]

theorem cut_card_add_degree_deficit_ge (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (D : ℝ)
    (hD : ∀ v ∈ A, (Fintype.card V : ℝ) - G.degree v ≤ D) :
    (A.card : ℝ) * B.card ≤
      (G.between (A : Set V) (B : Set V)).edgeFinset.card + A.card * D := by
  classical
  let C := G.between (A : Set V) (B : Set V)
  have hper : ∀ v ∈ A, (B.card : ℝ) ≤ C.degree v + D := by
    intro v hv
    have hpart : (B.filter (G.Adj v)).card +
        (B.filter fun w ↦ ¬G.Adj v w).card = B.card := card_filter_add_card_filter_not _
    have hfull : G.degree v + (univ.filter fun w ↦ ¬G.Adj v w).card = Fintype.card V := by
      have h := @card_filter_add_card_filter_not V univ (G.Adj v) _ _
      simpa only [← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree, card_univ] using h
    have hneg : (B.filter fun w ↦ ¬G.Adj v w).card ≤
        (univ.filter fun w ↦ ¬G.Adj v w).card :=
      card_le_card (filter_subset_filter _ (subset_univ B))
    have hpartR : ((B.filter (G.Adj v)).card : ℝ) +
        (B.filter fun w ↦ ¬G.Adj v w).card = B.card := by exact_mod_cast hpart
    have hfullR : (G.degree v : ℝ) +
        (univ.filter fun w ↦ ¬G.Adj v w).card = Fintype.card V := by exact_mod_cast hfull
    have hnegR : ((B.filter fun w ↦ ¬G.Adj v w).card : ℝ) ≤
        (univ.filter fun w ↦ ¬G.Adj v w).card := by exact_mod_cast hneg
    have hC : C.degree v = (B.filter (G.Adj v)).card :=
      between_degree_eq_card_filter G A B hAB hv
    rw [hC]
    linarith [hD v hv]
  have hsum := sum_le_sum hper
  have hcut : (∑ v ∈ A, C.degree v) = C.edgeFinset.card :=
    C.isBipartiteWith_sum_degrees_eq_card_edges
      (G.between_isBipartiteWith (Finset.disjoint_coe.mpr hAB))
  have hcutR : (∑ v ∈ A, (C.degree v : ℝ)) = C.edgeFinset.card := by exact_mod_cast hcut
  simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, hcutR] using hsum

theorem cut_card_lower_of_min_degree (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (delta : ℝ)
    (hdegree : ∀ v, (1 - delta) * Fintype.card V ≤ (G.degree v : ℝ)) :
    (A.card : ℝ) * B.card ≤
      (G.between (A : Set V) (B : Set V)).edgeFinset.card +
        A.card * (delta * Fintype.card V) := by
  apply cut_card_add_degree_deficit_ge G A B hAB
  intro v _
  linarith [hdegree v]

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

theorem eventually_exists_dense_graph_reservoir (k : ℕ) (hk : 0 < k)
    (alpha epsilon : ℝ) (halpha : 0 < alpha) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : _root_.SimpleGraph (Fin n),
      (∀ v, (1 - delta) * n ≤ (G.degree v : ℝ)) →
      ∃ P : Finset (Sym2 (Fin n)), P ⊆ G.edgeFinset ∧
        (∀ v : Fin n, |((G.incidenceFinset v ∩ P).card : ℝ) - (n : ℝ) / k| <
          epsilon * n) ∧
        (∀ A B : Finset (Fin n), Disjoint A B →
          alpha * n ≤ (A.card : ℝ) → alpha * n ≤ (B.card : ℝ) →
          (A.card : ℝ) * B.card / (2 * k) <
            ((G.between (A : Set (Fin n)) (B : Set (Fin n))).edgeFinset ∩ P).card) := by
  classical
  let delta := min (epsilon / 4) (alpha / 4)
  let eta := min (epsilon / 4) (alpha ^ 2 / (4 * k))
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  have heta : 0 < eta := by dsimp only [eta]; positivity
  obtain ⟨N₀, hN₀⟩ := eventually_exists_graph_edge_sample k hk eta heta
  refine ⟨delta, hdelta, max N₀ 1, ?_⟩
  intro n hn G hdegree
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  obtain ⟨P, hP, hdegrees, hcuts⟩ := hN₀ n ((le_max_left _ _).trans hn) G
  refine ⟨P, hP, ?_, ?_⟩
  · intro v
    have hdle : (G.degree v : ℝ) ≤ n := by
      exact_mod_cast (by simpa only [Fintype.card_fin] using (G.degree_lt_card_verts v).le)
    have hdef : (n : ℝ) - G.degree v ≤ delta * n := by linarith [hdegree v]
    have hdist : |(G.degree v : ℝ) / k - (n : ℝ) / k| ≤ delta * n := by
      rw [← sub_div, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdle) hkR.le)]
      calc
        -(((G.degree v : ℝ) - n) / k) = ((n : ℝ) - G.degree v) / k := by ring
        _ ≤ delta * n / k := div_le_div_of_nonneg_right hdef hkR.le
        _ ≤ delta * n := div_le_self (by positivity) hkOne
    have hslack : eta * n + delta * n ≤ epsilon * n := by
      have hη : eta ≤ epsilon / 4 := min_le_left _ _
      have hδ : delta ≤ epsilon / 4 := min_le_left _ _
      have he := mul_le_mul_of_nonneg_right hη hnR.le
      have hd := mul_le_mul_of_nonneg_right hδ hnR.le
      nlinarith only [he, hd, mul_nonneg hepsilon.le hnR.le]
    exact ((abs_sub_le _ ((G.degree v : ℝ) / k) ((n : ℝ) / k)).trans_lt
      (add_lt_add_of_lt_of_le (hdegrees v) hdist)).trans_le hslack
  · intro A B hAB hA hB
    let a : ℝ := A.card
    let b : ℝ := B.card
    let g : ℝ := (G.between (A : Set (Fin n)) (B : Set (Fin n))).edgeFinset.card
    let p : ℝ := ((G.between (A : Set (Fin n)) (B : Set (Fin n))).edgeFinset ∩ P).card
    have hcut : a * b ≤ g + a * (delta * n) := by
      simpa only [Fintype.card_fin] using cut_card_lower_of_min_degree G A B hAB delta
        (fun v ↦ by simpa only [Fintype.card_fin] using hdegree v)
    have hδ : 4 * delta ≤ alpha := by
      have hd : delta ≤ alpha / 4 := min_le_right _ _
      linarith
    have hδn : 4 * delta * n ≤ b := by
      have hd := mul_le_mul_of_nonneg_right hδ hnR.le
      dsimp only [b]
      nlinarith only [hd, hB]
    have hδa := mul_le_mul_of_nonneg_left hδn (show 0 ≤ a by positivity)
    have hthree : 3 * (a * b) ≤ 4 * g := by
      nlinarith only [hcut, hδa]
    have hη : eta * (4 * k) ≤ alpha ^ 2 :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * k)).mp (min_le_right _ _)
    have hηn := mul_le_mul_of_nonneg_right hη (sq_nonneg (n : ℝ))
    have hab : alpha ^ 2 * (n : ℝ) ^ 2 ≤ a * b := by
      have hm := mul_le_mul hA hB (by positivity : 0 ≤ alpha * n)
        (by positivity : (0 : ℝ) ≤ A.card)
      nlinarith only [hm]
    have herror : 4 * k * eta * (n : ℝ) ^ 2 ≤ a * b := by
      nlinarith only [hηn, hab]
    have hsample : g / k < p + eta * (n : ℝ) ^ 2 := by
      have hlow := (abs_lt.mp (hcuts A B)).1
      change -(eta * (n : ℝ) ^ 2) < p - g / k at hlow
      linarith
    have hsample' : g < (p + eta * (n : ℝ) ^ 2) * k := (div_lt_iff₀ hkR).mp hsample
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * k)).2
    change a * b < p * (2 * k)
    nlinarith only [hthree, herror, hsample']

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

theorem exists_graph_realizing_edge_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) (P : Finset (Sym2 V)) (hP : P ⊆ G.edgeFinset) :
    ∃ R : _root_.SimpleGraph V, R ≤ G ∧
      (∀ v, R.degree v = (G.incidenceFinset v ∩ P).card) ∧
      (∀ X Y : Finset V, (R.between (X : Set V) (Y : Set V)).edgeFinset.card =
        ((G.between (X : Set V) (Y : Set V)).edgeFinset ∩ P).card) := by
  classical
  let R := fromEdgeSet (P : Set (Sym2 V))
  let : DecidableRel R.Adj := fun x y ↦ Classical.propDecidable (R.Adj x y)
  have hRG : R ≤ G := by
    intro x y hxy
    have he := hP hxy.1
    simpa only [mem_edgeFinset, mem_edgeSet] using he
  have hRP : R.edgeFinset = P := by
    ext e
    induction e using Sym2.inductionOn with
    | hf x y =>
      simp only [mem_edgeFinset, mem_edgeSet]
      constructor
      · exact And.left
      · intro h
        have hadj : G.Adj x y := by simpa only [mem_edgeFinset, mem_edgeSet] using hP h
        exact ⟨h, hadj.ne⟩
  refine ⟨R, hRG, ?_, ?_⟩
  · intro v
    rw [← card_incidenceFinset_eq_degree]
    congr 1
    rw [incidenceFinset_eq_filter, incidenceFinset_eq_filter, hRP]
    ext e
    simp only [mem_filter, mem_inter]
    constructor
    · intro h
      exact ⟨⟨hP h.1, h.2⟩, h.1⟩
    · intro h
      exact ⟨h.2, h.1.2⟩
  · intro X Y
    have heq : R.between (X : Set V) (Y : Set V) =
        G.between (X : Set V) (Y : Set V) ⊓ R := by
      ext x y
      constructor
      · intro h
        exact ⟨⟨hRG h.1, h.2⟩, h.1⟩
      · intro h
        exact ⟨h.2, h.1.2⟩
    congr 1
    apply Finset.coe_injective
    simp only [coe_edgeFinset, coe_inter]
    rw [heq, edgeSet_inf]
    have hRPset : R.edgeSet = (P : Set (Sym2 V)) := by rw [← coe_edgeFinset, hRP]
    rw [hRPset]

theorem eventually_exists_reservoir_graph (k : ℕ) (hk : 0 < k)
    (alpha epsilon : ℝ) (halpha : 0 < alpha) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : _root_.SimpleGraph (Fin n),
      (∀ v, (1 - delta) * n ≤ (G.degree v : ℝ)) →
      ∃ R : _root_.SimpleGraph (Fin n), R ≤ G ∧
        (∀ v, |(R.degree v : ℝ) - (n : ℝ) / k| < epsilon * n) ∧
        (∀ X Y : Finset (Fin n), Disjoint X Y →
          alpha * n ≤ (X.card : ℝ) → alpha * n ≤ (Y.card : ℝ) →
          (X.card : ℝ) * Y.card / (2 * k) <
            (R.between (X : Set (Fin n)) (Y : Set (Fin n))).edgeSet.ncard) := by
  obtain ⟨delta, hd, N, hN⟩ :=
    eventually_exists_dense_graph_reservoir k hk alpha epsilon halpha hepsilon
  refine ⟨delta, hd, N, ?_⟩
  intro n hn G hG
  obtain ⟨P, hP, hdegrees, hcuts⟩ := hN n hn G hG
  obtain ⟨R, hRG, hdR, hcR⟩ := exists_graph_realizing_edge_subset G P hP
  refine ⟨R, hRG, ?_, ?_⟩
  · intro v
    rw [hdR]
    exact hdegrees v
  · intro X Y hXY hX hY
    have h := hcuts X Y hXY hX hY
    rw [← hcR] at h
    simpa only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] using h

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

theorem eventually_prescribed_matching_packing (k : ℕ) (hk : 8 ≤ k) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : _root_.SimpleGraph (Fin n),
      (∀ v, (1 - delta) * n ≤ (G.degree v : ℝ)) →
      ∀ m : ℕ, k * m + 4 * n ≤ k * n → ∀ A : ℕ → Set (Fin n),
      (∀ i < m, Even (A i).ncard) →
      (∀ i < m, ((A i)ᶜ.ncard : ℝ) ≤ delta * n) →
      (∀ v, ((∑ i ∈ range m, (if v ∈ A i then 0 else 1) : ℕ) : ℝ) ≤ delta * n) →
      ∃ M : Fin m → G.Subgraph,
        (∀ i, (M i).IsMatching ∧ (M i).verts = A i) ∧
        Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) := by
  classical
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  let K := 1000 * k * k
  let B := 10000 * k * k
  obtain ⟨epsilon, hepsilon, N₁, hN₁⟩ :=
    eventually_packing_load_small k K B (by dsimp [B]; positivity)
  let alpha : ℝ := 1 / (100 * k)
  have halpha : 0 < alpha := by dsimp [alpha]; positivity
  obtain ⟨deltaR, hdeltaR, N₂, hN₂⟩ := eventually_exists_reservoir_graph k hkpos
    alpha (epsilon / 2) halpha (by positivity)
  let delta := min deltaR epsilon
  have hdelta : 0 < delta := lt_min hdeltaR hepsilon
  refine ⟨delta, hdelta, max (max N₁ N₂) B, ?_⟩
  intro n hn G hG m hm A heven hsmall habs
  have hn₁ : N₁ ≤ n := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hn
  have hn₂ : N₂ ≤ n := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hn
  have hnB : B ≤ n := (le_max_right _ _).trans hn
  have hnpos : 0 < n := lt_of_lt_of_le (by dsimp [B]; positivity) hnB
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hmlen : m ≤ n := by
    have hmul : k * m ≤ k * n := by omega
    exact Nat.le_of_mul_le_mul_left hmul hkpos
  have hdeltaE : delta ≤ epsilon := min_le_right _ _
  have hdeltaR' : delta ≤ deltaR := min_le_left _ _
  have hdeltaEn := mul_le_mul_of_nonneg_right hdeltaE hnR.le
  have hdeltaRn := mul_le_mul_of_nonneg_right hdeltaR' hnR.le
  obtain ⟨R, hRG, hdegrees, hcuts⟩ := hN₂ n hn₂ G (fun v ↦ by
    have hv := hG v
    nlinarith only [hv, hdeltaRn])
  let a := ⌈epsilon * n⌉₊ + 1
  let r := n / k + 1
  let q := n / (100 * k) + 1
  let b := n / K
  let L := packingLoadBound n a k K m
  have halo : epsilon * n + 1 ≤ (a : ℝ) := by
    have h := Nat.le_ceil (epsilon * n)
    dsimp only [a]
    push_cast
    linarith only [h]
  have hahi : (a : ℝ) ≤ epsilon * n + 2 := by
    have h := Nat.ceil_lt_add_one (mul_nonneg hepsilon.le hnR.le)
    dsimp only [a]
    push_cast
    linarith only [h]
  obtain ⟨ha, hL⟩ := hN₁ n hn₁ a hahi m hmlen
  obtain ⟨hri, hsize, hbad, hb, hmargin, hcutmargin⟩ :=
    packing_parameter_margins n k m a L hk hnB hm ha hL
  have hrlo : (n : ℝ) / k ≤ r := by
    apply (div_le_iff₀ hkR).mpr
    have h := (Nat.lt_mul_div_succ n hkpos).le
    have h' : (n : ℝ) ≤ (k : ℝ) * r := by exact_mod_cast h
    nlinarith only [h']
  have hrhi : (r : ℝ) ≤ (n : ℝ) / k + 1 := by
    have h : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
    dsimp only [r]
    push_cast
    linarith only [h]
  have hqlo : alpha * n ≤ (q : ℝ) := by
    have h : (n : ℝ) ≤ (100 * k : ℝ) * q := by
      exact_mod_cast (Nat.lt_mul_div_succ n (show 0 < 100 * k by positivity)).le
    have h' : (n : ℝ) / (100 * k) ≤ q := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [h])
    calc
      alpha * n = (n : ℝ) / (100 * k) := by dsimp only [alpha]; ring
      _ ≤ q := h'
  have hsmallNat : ∀ i < m, (A i)ᶜ.ncard ≤ a := by
    intro i hi
    have h := (hsmall i hi).trans hdeltaEn
    have h' : ((A i)ᶜ.ncard : ℝ) ≤ a := by linarith only [h, halo]
    exact_mod_cast h'
  have habsNat : ∀ v, ∑ i ∈ range m, (if v ∈ A i then 0 else 1) ≤ a := by
    intro v
    have h := (habs v).trans hdeltaEn
    have h' : ((∑ i ∈ range m, (if v ∈ A i then 0 else 1) : ℕ) : ℝ) ≤ a := by
      linarith only [h, halo]
    exact_mod_cast h'
  have hGnat : ∀ v, n ≤ (G.neighborSet v).ncard + a := by
    intro v
    have hv := hG v
    have h' : (n : ℝ) ≤ G.degree v + a := by nlinarith only [hv, halo, hdeltaEn]
    have h'' : n ≤ G.degree v + a := by exact_mod_cast h'
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using h''
  have hRlo : ∀ v, r ≤ (R.neighborSet v).ncard + a := by
    intro v
    have hv := (abs_lt.mp (hdegrees v)).1
    have h' : (r : ℝ) ≤ R.degree v + a := by
      nlinarith only [hv, hrhi, halo, mul_nonneg hepsilon.le hnR.le]
    have h'' : r ≤ R.degree v + a := by exact_mod_cast h'
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using h''
  have hRhi : ∀ v, (R.neighborSet v).ncard ≤ r + a := by
    intro v
    have hv := (abs_lt.mp (hdegrees v)).2
    have h' : (R.degree v : ℝ) ≤ r + a := by
      nlinarith only [hv, hrlo, halo, mul_nonneg hepsilon.le hnR.le]
    have h'' : R.degree v ≤ r + a := by exact_mod_cast h'
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using h''
  have hcut : ∀ X Y : Finset (Fin n), Disjoint X Y → X.card = q → Y.card = q →
      q * (L + 1) < (R.between (X : Set (Fin n)) (Y : Set (Fin n))).edgeSet.ncard := by
    intro X Y hXY hX hY
    have h := hcuts X Y hXY (by simpa only [hX] using hqlo) (by simpa only [hY] using hqlo)
    rw [hX, hY] at h
    have hmarginR : (2 * k : ℝ) * (L + 1) ≤ q := by exact_mod_cast hcutmargin
    have hprod := mul_le_mul_of_nonneg_left hmarginR (show (0 : ℝ) ≤ q by positivity)
    have hle : (q : ℝ) * (L + 1) ≤ (q : ℝ) * q / (2 * k) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [hprod]
    exact_mod_cast hle.trans_lt h
  apply exists_prescribed_matching_packing G R hRG A m a r k q K b
    (by simpa only [Fintype.card_fin] using hnpos)
    heven hsmallNat habsNat
    (by simpa only [Fintype.card_fin] using hri)
    (by simpa only [Fintype.card_fin] using hsize)
    (by simpa only [Fintype.card_fin] using hbad)
    (by simpa only [Fintype.card_fin] using hb)
    (by simpa only [Fintype.card_fin] using hmargin)
    (by simpa only [Fintype.card_fin] using hGnat) hRlo hRhi
    (by simpa only [Fintype.card_fin] using hcut)

theorem eventually_prescribed_matching_packing_with_slack (zeta : ℝ) (hzeta : 0 < zeta) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : _root_.SimpleGraph (Fin n),
      (∀ v, (1 - delta) * n ≤ (G.degree v : ℝ)) →
      ∀ m : ℕ, (m : ℝ) ≤ (1 - zeta) * n → ∀ A : ℕ → Set (Fin n),
      (∀ i < m, Even (A i).ncard) →
      (∀ i < m, ((A i)ᶜ.ncard : ℝ) ≤ delta * n) →
      (∀ v, ((∑ i ∈ range m, (if v ∈ A i then 0 else 1) : ℕ) : ℝ) ≤ delta * n) →
      ∃ M : Fin m → G.Subgraph,
        (∀ i, (M i).IsMatching ∧ (M i).verts = A i) ∧
        Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 8 (4 / zeta))
  have hk8 : 8 ≤ k := by
    have h : (8 : ℝ) < k := (le_max_left _ _).trans_lt hk
    have h' : 8 < k := by exact_mod_cast h
    omega
  have hkz : (4 : ℝ) ≤ k * zeta := by
    apply (div_le_iff₀ hzeta).mp
    exact ((le_max_right _ _).trans_lt hk).le
  obtain ⟨delta, hd, N, hN⟩ := eventually_prescribed_matching_packing k hk8
  refine ⟨delta, hd, N, ?_⟩
  intro n hn G hG m hm A heven hsmall habs
  have hm' : k * m + 4 * n ≤ k * n := by
    have h₁ := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ k by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hkz (show (0 : ℝ) ≤ n by positivity)
    have h : (k : ℝ) * m + 4 * n ≤ (k : ℝ) * n := by nlinarith only [h₁, h₂]
    exact_mod_cast h
  exact hN n hn G hG m hm' A heven hsmall habs

theorem eventually_prescribed_matching_packing_fin (zeta : ℝ) (hzeta : 0 < zeta) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : _root_.SimpleGraph (Fin n),
      (∀ v, (1 - delta) * n ≤ (G.degree v : ℝ)) →
      ∀ m : ℕ, (m : ℝ) ≤ (1 - zeta) * n → ∀ A : Fin m → Set (Fin n),
      (∀ i, Even (A i).ncard) →
      (∀ i, ((A i)ᶜ.ncard : ℝ) ≤ delta * n) →
      (∀ v, ((∑ i : Fin m, (if v ∈ A i then 0 else 1) : ℕ) : ℝ) ≤ delta * n) →
      ∃ M : Fin m → G.Subgraph,
        (∀ i, (M i).IsMatching ∧ (M i).verts = A i) ∧
        Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) := by
  obtain ⟨delta, hd, N, hN⟩ := eventually_prescribed_matching_packing_with_slack zeta hzeta
  refine ⟨delta, hd, N, ?_⟩
  intro n hn G hG m hm A heven hsmall habs
  let A' : ℕ → Set (Fin n) := fun i ↦ if hi : i < m then A ⟨i, hi⟩ else ∅
  have hA : ∀ i : Fin m, A' i = A i := fun i ↦ dif_pos i.isLt
  have hsum : ∀ v, (∑ i ∈ range m, (if v ∈ A' i then 0 else 1)) =
      ∑ i : Fin m, (if v ∈ A i then 0 else 1) := by
    intro v
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun i _ ↦ by rw [hA])
  obtain ⟨M, hM, hp⟩ := hN n hn G hG m hm A'
    (fun i hi ↦ by simpa only [A', dif_pos hi] using heven ⟨i, hi⟩)
    (fun i hi ↦ by simpa only [A', dif_pos hi] using hsmall ⟨i, hi⟩)
    (fun v ↦ by rw [hsum]; exact habs v)
  exact ⟨M, fun i ↦ ⟨(hM i).1, (hM i).2.trans (hA i)⟩, hp⟩

end KnownDesign
end

section
namespace KnownDesign

end KnownDesign
end

section
namespace KnownDesign

open Finset

open scoped Classical

theorem exists_even_targets_with_distinct_corrections
    {V I : Type*} [Finite V] [Fintype I] (U : Set V) (C : I → Set V)
    (hCU : ∀ i, C i ⊆ U)
    (hroom : ∀ i, Fintype.card I + (C i).ncard ≤ U.ncard) :
    ∃ A : I → Set V,
      (∀ i, Even (A i).ncard ∧ A i ⊆ (C i)ᶜ ∧ (A i)ᶜ ⊆ U ∧
        (A i)ᶜ.ncard ≤ (C i).ncard + 1) ∧
      (∀ v, (∑ i : I, if v ∈ A i then 0 else 1) ≤
        (∑ i : I, if v ∈ C i then 1 else 0) + if v ∈ U then 1 else 0) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨f, hf, hmem⟩ := exists_injective_mem_of_card_le
    (fun i ↦ (U \ C i).toFinset) (fun i ↦ by
      rw [Set.toFinset_card, Set.fintypeCard_eq_ncard, Set.ncard_sdiff (hCU i)]
      have h := hroom i
      omega)
  have hfU : ∀ i, f i ∈ U := fun i ↦ (Set.mem_toFinset.mp (hmem i)).1
  have hfC : ∀ i, f i ∉ C i := fun i ↦ (Set.mem_toFinset.mp (hmem i)).2
  let A : I → Set V := fun i ↦ if Even (C i)ᶜ.ncard then (C i)ᶜ else (C i)ᶜ \ {f i}
  have hAsub : ∀ i, A i ⊆ (C i)ᶜ := by
    intro i
    dsimp only [A]
    split_ifs
    · exact Set.Subset.rfl
    · exact Set.sdiff_subset
  have hAsup : ∀ i, (C i)ᶜ \ {f i} ⊆ A i := by
    intro i
    dsimp only [A]
    split_ifs
    · exact Set.sdiff_subset
    · exact Set.Subset.rfl
  have hcompl : ∀ i, (A i)ᶜ ⊆ C i ∪ {f i} := by
    intro i v hv
    by_cases hvC : v ∈ C i
    · exact Or.inl hvC
    · right
      by_contra hvf
      exact hv (hAsup i ⟨hvC, hvf⟩)
  refine ⟨A, ?_, ?_⟩
  · intro i
    refine ⟨?_, hAsub i, ?_, ?_⟩
    · dsimp only [A]
      split_ifs with heven
      · exact heven
      · rw [Set.ncard_sdiff_singleton_of_mem (hfC i)]
        rw [Nat.even_iff]
        have h := Nat.not_even_iff.mp heven
        omega
    · intro v hv
      rcases hcompl i hv with hvC | hvf
      · exact hCU i hvC
      · rw [Set.mem_singleton_iff] at hvf
        exact hvf ▸ hfU i
    · exact (Set.ncard_le_ncard (hcompl i)).trans (by
        simpa only [Set.ncard_singleton] using Set.ncard_union_le (C i) {f i})
  · intro v
    have hper : ∀ i : I, (if v ∈ A i then 0 else 1) ≤
        (if v ∈ C i then 1 else 0) + (if v = f i then 1 else 0) := by
      intro i
      by_cases hvA : v ∈ A i
      · simp only [hvA, ↓reduceIte, zero_le]
      · have h := hcompl i hvA
        rcases h with h | h
        · simp only [hvA, h, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
        · have heq : v = f i := h
          rw [if_neg hvA, if_pos heq]
          omega
    have hfiber : (∑ i : I, if v = f i then 1 else 0) ≤ if v ∈ U then 1 else 0 := by
      by_cases hvU : v ∈ U
      · rw [if_pos hvU]
        simp only [sum_boole]
        apply card_le_one.mpr
        intro i hi j hj
        apply hf
        exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
      · rw [if_neg hvU]
        have hn : ∀ i, v ≠ f i := fun i h ↦ hvU (h ▸ hfU i)
        simp only [hn, ↓reduceIte, sum_const_zero, le_refl]
    have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) ↦ hper i)
    rw [sum_add_distrib] at hs
    exact hs.trans (Nat.add_le_add_left hfiber _)

end KnownDesign
end

section
namespace KnownDesign

open Finset
open _root_.SimpleGraph

open scoped Classical

theorem eventually_matching_packing_avoiding (zeta : ℝ) (hzeta : 0 < zeta) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : _root_.SimpleGraph (Fin n),
      (∀ v, (1 - delta) * n ≤ (G.degree v : ℝ)) →
      ∀ m : ℕ, (m : ℝ) ≤ (1 - zeta) * n →
      ∀ U : Set (Fin n), ∀ C : Fin m → Set (Fin n),
      (∀ i, C i ⊆ U) → (∀ i, m + (C i).ncard ≤ U.ncard) →
      (∀ i, ((C i).ncard : ℝ) ≤ delta * n) →
      (∀ v, ((∑ i : Fin m, (if v ∈ C i then 1 else 0) : ℕ) : ℝ) ≤ delta * n) →
      ∃ M : Fin m → G.Subgraph,
        (∀ i, (M i).IsMatching ∧ (M i).verts ⊆ (C i)ᶜ) ∧
        Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe) ∧
        (∀ v, (∑ i : Fin m, if v ∈ (M i).verts then 0 else 1) ≤
          (∑ i : Fin m, if v ∈ C i then 1 else 0) + if v ∈ U then 1 else 0) := by
  classical
  obtain ⟨delta₀, hd₀, N₀, hN₀⟩ := eventually_prescribed_matching_packing_fin zeta hzeta
  let delta := delta₀ / 2
  have hd : 0 < delta := by dsimp [delta]; positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / delta)
  refine ⟨delta, hd, max N₀ N₁, ?_⟩
  intro n hn G hG m hm U C hCU hroom hsmall habs
  have hnR : (0 : ℝ) ≤ n := by positivity
  have hN₁n : (N₁ : ℝ) ≤ n := by exact_mod_cast (le_max_right N₀ N₁).trans hn
  have hunit : 1 ≤ delta * n := by
    have h : 1 / delta ≤ (n : ℝ) := (hN₁.trans_le hN₁n).le
    have h' := (div_le_iff₀ hd).mp h
    nlinarith only [h']
  have hrel : delta₀ * n = delta * n + delta * n := by dsimp only [delta]; ring
  have hG₀ : ∀ v, (1 - delta₀) * n ≤ (G.degree v : ℝ) := by
    intro v
    have hv := hG v
    have hdnonneg := mul_nonneg hd.le hnR
    nlinarith only [hv, hrel, hdnonneg]
  obtain ⟨A, hA, hAcnt⟩ := exists_even_targets_with_distinct_corrections U C hCU
    (fun i ↦ by simpa only [Fintype.card_fin] using hroom i)
  have hsmallA : ∀ i, ((A i)ᶜ.ncard : ℝ) ≤ delta₀ * n := by
    intro i
    have h : ((A i)ᶜ.ncard : ℝ) ≤ (C i).ncard + 1 := by exact_mod_cast (hA i).2.2.2
    have hs := hsmall i
    nlinarith only [h, hs, hunit, hrel]
  have habsA : ∀ v, ((∑ i : Fin m, (if v ∈ A i then 0 else 1) : ℕ) : ℝ) ≤ delta₀ * n := by
    intro v
    have hnat : (∑ i : Fin m, if v ∈ A i then 0 else 1) ≤
        (∑ i : Fin m, if v ∈ C i then 1 else 0) + 1 := by
      have h := hAcnt v
      split_ifs at h <;> omega
    have h : ((∑ i : Fin m, (if v ∈ A i then 0 else 1) : ℕ) : ℝ) ≤
        (∑ i : Fin m, (if v ∈ C i then 1 else 0) : ℕ) + 1 := by exact_mod_cast hnat
    have hv := habs v
    nlinarith only [h, hv, hunit, hrel]
  obtain ⟨M, hM, hdis⟩ := hN₀ n ((le_max_left _ _).trans hn) G hG₀ m hm A
    (fun i ↦ (hA i).1) hsmallA habsA
  refine ⟨M, fun i ↦ ⟨(hM i).1, (hM i).2 ▸ (hA i).2.1⟩, hdis, ?_⟩
  intro v
  simpa only [fun i ↦ (hM i).2] using hAcnt v

end KnownDesign
end

section
namespace KnownDesign.SetHypergraph

open Finset
open _root_.SimpleGraph

open scoped Classical

theorem edgeColorable_of_avoiding_matching_family {V : Type*} [Finite V]
    (H J : SetHypergraph V)
    (hrest : ∀ e : H, e.1 ∉ J → e.1.ncard = 2) (m D : ℕ)
    (large : J.EdgeColoring (Fin m)) (M : Fin m → H.twoGraph.Subgraph)
    (hM : ∀ i, (M i).IsMatching)
    (hdis : Pairwise (fun i j ↦ Disjoint (M i).spanningCoe (M j).spanningCoe))
    (havoid : ∀ e : J, ∀ x ∈ e.1, x ∉ (M (large.color e)).verts)
    (hbudget : ∀ v, (H.twoGraph.neighborSet v).ncard +
      (∑ i : Fin m, if v ∈ (M i).verts then 0 else 1) ≤ D + m) :
    H.EdgeColorable (m + (D + 1)) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨pairs, hpairs, hclasses⟩ := exists_edgeLabeling_completing_matchings
    H.twoGraph M hM hdis D (by simpa only [Fintype.card_fin] using hbudget)
  obtain ⟨color⟩ := H.edgeColoring_of_large_part_and_pairLabeling J hrest large pairs hpairs (by
    intro e x hx y hxy hcolor
    have hclass := hclasses ⟨s(x, y), hxy⟩ (large.color e) hcolor
    have hadj : (M (large.color e)).Adj x y := Subgraph.mem_edgeSet.mp hclass
    exact havoid e x hx hadj.fst_mem)
  refine ⟨⟨fun e ↦ finSumFinEquiv (color.color e), ?_⟩⟩
  intro e f hef hinter heq
  exact color.valid hef hinter (finSumFinEquiv.injective heq)

theorem eventually_extend_coloring_with_sparse_classes (zeta : ℝ) (hzeta : 0 < zeta) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ H J : SetHypergraph (Fin n), J ⊆ H →
      (∀ e : H, e.1 ∉ J → e.1.ncard = 2) →
      (∀ v, (1 - delta) * n ≤ (H.twoGraph.degree v : ℝ)) →
      ∀ m : ℕ, (m : ℝ) ≤ (1 - zeta) * n →
      ∀ large : J.EdgeColoring (Fin m), ∀ U : Set (Fin n), ∀ C : Fin m → Set (Fin n),
      (∀ e : J, e.1 ⊆ C (large.color e)) →
      (∀ i, C i ⊆ U) → (∀ i, m + (C i).ncard ≤ U.ncard) →
      (∀ i, ((C i).ncard : ℝ) ≤ delta * n) →
      (∀ v, ((∑ i : Fin m, (if v ∈ C i then 1 else 0) : ℕ) : ℝ) ≤ delta * n) →
      (∀ v, (H.twoGraph.neighborSet v).ncard +
        (∑ i : Fin m, if v ∈ C i then 1 else 0) + (if v ∈ U then 1 else 0) ≤ n - 1) →
      H.EdgeColorable n := by
  classical
  obtain ⟨delta, hd, N₀, hN₀⟩ := eventually_matching_packing_avoiding zeta hzeta
  refine ⟨delta, hd, max N₀ 1, ?_⟩
  intro n hn H J _ hrest hG m hm large U C hcovered hCU hroom hsmall habs hbudget
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hmn : m < n := by
    have hprod := mul_pos hzeta hnR
    have h : (m : ℝ) < n := by nlinarith only [hm, hprod]
    exact_mod_cast h
  obtain ⟨M, hM, hdis, hcnt⟩ := hN₀ n ((le_max_left _ _).trans hn) H.twoGraph hG
    m hm U C hCU hroom hsmall habs
  have havoid : ∀ e : J, ∀ x ∈ e.1, x ∉ (M (large.color e)).verts := by
    intro e x hx hMx
    exact (hM (large.color e)).2 hMx (hcovered e hx)
  have hbudgetM : ∀ v, (H.twoGraph.neighborSet v).ncard +
      (∑ i : Fin m, if v ∈ (M i).verts then 0 else 1) ≤ (n - m - 1) + m := by
    intro v
    have hb := hbudget v
    have hc := hcnt v
    omega
  have hcolor := H.edgeColorable_of_avoiding_matching_family J hrest m (n - m - 1)
    large M (fun i ↦ (hM i).1) hdis havoid hbudgetM
  have hpalette : m + (n - m - 1 + 1) = n := by omega
  simpa only [hpalette] using hcolor

end KnownDesign.SetHypergraph
end


namespace DegreeTwoDesign

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

def through (S : Finset (Finset V)) (v : V) := S.filter (v ∈ ·)

def meets (S : Finset (Finset V)) (A : Finset V) :=
  (S.erase A).filter (fun B => (A ∩ B).Nonempty)

def support (S : Finset (Finset V)) := S.biUnion id

def coveredAt (S : Finset (Finset V)) (x : V) :=
  (through S x).biUnion (fun A => A.erase x)

def ordinary (S : Finset (Finset V)) (x : V) := (univ.erase x) \ coveredAt S x

variable {S : Finset (Finset V)}

theorem outside_of_card_lt {α : Type*} [DecidableEq α] {A B : Finset α} (h : B.card < A.card) :
    ∃ x ∈ A, x ∉ B := by
  by_contra! hs
  exact (Nat.not_le_of_lt h) (card_le_card hs)

theorem sum_columns (S : Finset (Finset V)) (x : V) :
    (∑ A : S, (if x ∈ A.val then 1 else 0)) = (through S x).card := by
  classical
  rw [through,card_filter, ← sum_attach S (fun A => if x ∈ A then 1 else 0)]
  rfl

theorem through_le_three (hdeg : ∀ A ∈ S, (meets S A).card ≤ 2) (x : V) :
    (through S x).card ≤ 3 := by
  classical
  by_cases h : (through S x).Nonempty
  · obtain ⟨A,hA⟩ := h
    have am := mem_filter.mp hA
    have sub : (through S x).erase A ⊆ meets S A := by
      intro B hB
      obtain ⟨hne, hB⟩ := mem_erase.mp hB
      obtain ⟨hB,hx⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hB⟩, x, mem_inter.mpr ⟨am.2,hx⟩⟩
    have ub := (card_le_card sub).trans (hdeg A am.1)
    rw [card_erase_of_mem hA] at ub
    omega
  · simpa [not_nonempty_iff_eq_empty.mp h]

theorem private_vertices
    (hmin : ∀ A ∈ S, 3 ≤ A.card)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1)
    (hdeg : ∀ A ∈ S, (meets S A).card ≤ 2) :
    ∃ pick : (A : S) → V, (∀ A, pick A ∈ A.val) ∧
      ∀ A B : S, pick A ∈ B.val → A = B := by
  classical
  have exist (A : S) : ∃ v ∈ A.val, ∀ B : S, v ∈ B.val → A = B := by
    let W := (meets S A.val).biUnion fun B => A.val ∩ B
    have hw : W.card ≤ 2 := by
      calc
        W.card ≤ ∑ B ∈ meets S A.val, (A.val ∩ B).card := card_biUnion_le
        _ ≤ ∑ _B ∈ meets S A.val, 1 := by
          apply sum_le_sum
          intro B hB
          obtain ⟨hb, _⟩ := mem_filter.mp hB
          exact hlin _ A.property _ (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm
        _ ≤ 2 := by simpa using hdeg _ A.property
    obtain ⟨v,hA,hW⟩ := outside_of_card_lt (show W.card < A.val.card from by
      have := hmin _ A.property
      omega)
    refine ⟨v,hA,?_⟩
    intro B hB
    by_contra hne
    apply hW
    have ne : B.val ≠ A.val := fun h => hne (Subtype.ext h.symm)
    have mem : B.val ∈ meets S A.val :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨ne,B.property⟩,v,mem_inter.mpr ⟨hA,hB⟩⟩
    exact mem_biUnion.mpr ⟨B.val,mem,mem_inter.mpr ⟨hA,hB⟩⟩
  choose pick hp hg using exist
  exact ⟨pick,hp,hg⟩

theorem ordinary_account (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) (x : V) :
    (ordinary S x).card + ∑ A ∈ through S x, (A.card - 1) = Fintype.card V - 1 := by
  classical
  have hdis : (through S x : Set (Finset V)).PairwiseDisjoint (fun A => A.erase x) := by
    intro A hA B hB hn
    obtain ⟨ha,hx⟩ := mem_filter.mp hA
    obtain ⟨hb,hx'⟩ := mem_filter.mp hB
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    obtain ⟨_,hy'⟩ := mem_erase.mp hy'
    exact hne (card_le_one.mp (hlin _ ha _ hb hn) y (mem_inter.mpr ⟨hy,hy'⟩)
      x (mem_inter.mpr ⟨hx,hx'⟩))
  have he : (coveredAt S x).card = ∑ A ∈ through S x, (A.card - 1) := by
    rw [coveredAt,card_biUnion hdis]
    exact sum_congr rfl (fun A hA => card_erase_of_mem (mem_filter.mp hA).2)
  have sub : coveredAt S x ⊆ univ.erase x := by
    intro y hy
    obtain ⟨A,_,h⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩
  rw [← he, ordinary, card_sdiff_add_card_eq_card sub, card_erase_of_mem (mem_univ x),card_univ]

theorem large_count_bound (hmin : ∀ A ∈ S, 3 ≤ A.card)
    (hdeg : ∀ A ∈ S, (meets S A).card ≤ 2)
    (pick : (A : S) → V) (hp : ∀ A, pick A ∈ A.val)
    (hg : ∀ A B : S, pick A ∈ B.val → A = B) :
    5 * S.card ≤ 3 * Fintype.card V := by
  classical
  have inj : Function.Injective pick := by
    intro A B eq
    apply hg
    rw [eq]
    exact hp B
  let P := univ.image pick
  have cardP : P.card = S.card := by simp [P,card_image_of_injective _ inj]
  have hits (A : S) : A.val ∩ P = {pick A} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hA,hP⟩ := mem_inter.mp hx
      obtain ⟨B,_,rfl⟩ := mem_image.mp hP
      simp [hg B A hA]
    · intro hx
      simp only [mem_singleton] at hx
      subst x
      exact mem_inter.mpr ⟨hp A,mem_image_of_mem _ (mem_univ _)⟩
  have lower (A : S) : 2 ≤ (A.val \ P).card := by
    rw [card_sdiff,inter_comm P A.val,hits,card_singleton]
    have := hmin _ A.property
    omega
  let T := univ \ P
  have key : ∑ A : S, (A.val \ P).card ≤ 3 * T.card := by
    calc
      _ = ∑ A : S, ∑ x ∈ T, (if x ∈ A.val then 1 else 0) := by
        apply sum_congr rfl
        intro A _
        rw [← card_filter]
        congr 1
        ext x
        simp [T,and_comm]
      _ = ∑ x ∈ T, ∑ A : S, (if x ∈ A.val then 1 else 0) := sum_comm
      _ ≤ ∑ _x ∈ T, 3 := by
        apply sum_le_sum
        intro x _
        have hb := through_le_three hdeg x
        rwa [sum_columns]
      _ = _ := by simp [Nat.mul_comm]
  have hl := sum_le_sum (s:=univ) (fun (A : S) _ => lower A)
  simp only [sum_const, card_univ, Fintype.card_coe, smul_eq_mul] at hl
  have ct : T.card + P.card = Fintype.card V := by
    simpa [T] using card_sdiff_add_card_eq_card (subset_univ P)
  omega


theorem room_for_color (hmin : ∀ A ∈ S, 3 ≤ A.card)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1)
    (hm : 2 ≤ S.card) (pick : (A : S) → V)
    (hp : ∀ A, pick A ∈ A.val) (hg : ∀ A B : S, pick A ∈ B.val → A = B)
    (A : S) : S.card + A.val.card ≤ (support S).card := by
  classical
  have inj : Function.Injective pick := fun B C h => hg B C (h.symm ▸ hp C)
  let P := univ.image pick
  have cardP : P.card = S.card := by simp [P,card_image_of_injective _ inj]
  have hA : A.val ⊆ support S := subset_biUnion_of_mem id A.property
  have hP : P ⊆ support S := by
    intro v hv
    obtain ⟨B,_,rfl⟩ := mem_image.mp hv
    exact mem_biUnion.mpr ⟨B.val,B.property,hp B⟩
  have inter (B : S) : B.val ∩ P = {pick B} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hB,hPx⟩ := mem_inter.mp hx
      obtain ⟨C,_,rfl⟩ := mem_image.mp hPx
      simp [hg C B hB]
    · intro hx
      simp only [mem_singleton] at hx
      subst x
      exact mem_inter.mpr ⟨hp B,mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨b,hb,nb⟩ := exists_mem_ne (s:=S) (a:=A.val) (by omega : 1 < S.card)
  let B : S := ⟨b,hb⟩
  have big : 2 ≤ (B.val \ A.val).card := by
    have hi := hlin _ A.property _ hb nb.symm
    have hn := hmin _ hb
    rw [card_sdiff]
    dsimp [B]
    omega
  have cover_le : ((B.val \ A.val) ∩ P).card ≤ 1 := by
    rw [← card_singleton (pick B), ← inter B]
    exact card_le_card (inter_subset_inter_right sdiff_subset)
  obtain ⟨v,hv,nv⟩ := outside_of_card_lt (show ((B.val \ A.val) ∩ P).card <
      (B.val \ A.val).card from by omega)
  have hvB := (mem_sdiff.mp hv).1
  have nvA := (mem_sdiff.mp hv).2
  have nvP : v ∉ P := fun h => nv (mem_inter.mpr ⟨hv,h⟩)
  have sub : insert v (A.val ∪ P) ⊆ support S := by
    apply insert_subset
    · exact mem_biUnion.mpr ⟨B.val,B.property,hvB⟩
    · exact union_subset hA hP
  have bound := card_le_card sub
  rw [card_insert_of_notMem (by simpa only [mem_union, not_or] using And.intro nvA nvP)] at bound
  have iden := card_union_add_card_inter A.val P
  rw [inter,card_singleton,cardP] at iden
  omega

theorem neigh_budget (hmin : ∀ A ∈ S, 3 ≤ A.card)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) (x : V) :
    (ordinary S x).card + (through S x).card + (if x ∈ support S then 1 else 0) ≤
      Fintype.card V - 1 := by
  classical
  have h := ordinary_account hlin x
  have low : ∑ _A ∈ through S x, 2 ≤ ∑ A ∈ through S x, (A.card - 1) := by
    apply sum_le_sum
    intro A hA
    have := hmin _ (mem_filter.mp hA).1
    omega
  simp only [sum_const,smul_eq_mul] at low
  by_cases hx : x ∈ support S
  · obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
    have pos := card_pos.mpr (show (through S x).Nonempty from
      ⟨A,mem_filter.mpr ⟨hA,hxA⟩⟩)
    simp [hx]
    omega
  · simp [hx]
    omega

theorem ordinary_lower (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1)
    (hdeg : ∀ A ∈ S, (meets S A).card ≤ 2)
    (hsize : ∀ A ∈ S, A.card ≤ Nat.sqrt (Fintype.card V)) (x : V) :
    Fintype.card V ≤ (ordinary S x).card + 3 * Nat.sqrt (Fintype.card V) + 1 := by
  classical
  have h := ordinary_account hlin x
  have bound : ∑ A ∈ through S x, (A.card - 1) ≤ ∑ _A ∈ through S x, Nat.sqrt (Fintype.card V) :=
    sum_le_sum fun A hA => (Nat.sub_le _ _).trans (hsize _ (mem_filter.mp hA).1)
  simp only [sum_const,smul_eq_mul] at bound
  have mul := Nat.mul_le_mul_right (Nat.sqrt (Fintype.card V)) (through_le_three hdeg x)
  omega

end DegreeTwoDesign
namespace DegreeTwoDesign

open Filter Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def family (K : Finset (Finset V)) : KnownDesign.SetHypergraph V :=
  {A | A.toFinset ∈ K}

noncomputable def blockEquiv (K : Finset (Finset V)) : family K ≃ K where
  toFun a := ⟨a.val.toFinset,a.property⟩
  invFun a := ⟨(a.val : Set V), by simpa [family] using a.property⟩
  left_inv a := by ext x; simp
  right_inv a := by ext x; simp

theorem intersection_bound {K : Finset (Finset V)}
    (pair : ∀ i j : V, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A)
    (A : Finset V) (hA : A ∈ K) (B : Finset V) (hB : B ∈ K) (ne : A ≠ B) :
    (A ∩ B).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  by_contra xy
  obtain ⟨L,_,uniq⟩ := pair x y xy
  exact ne ((uniq A ⟨hA,(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩).trans
    (uniq B ⟨hB,(mem_inter.mp hx).2,(mem_inter.mp hy).2⟩).symm)

theorem ordinary_neigh {K : Finset (Finset V)}
    (pair : ∀ i j : V, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A)
    (x : V) : (family K).twoGraph.neighborFinset x =
      ordinary (K.filter (fun A => 3 ≤ A.card)) x := by
  classical
  ext y
  rw [SimpleGraph.mem_neighborFinset, KnownDesign.SetHypergraph.twoGraph_adj]
  simp only [family,Set.mem_ofPred_eq,Set.toFinset_insert,Set.toFinset_singleton]
  constructor
  · rintro ⟨hne,hxy⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨mem_erase.mpr ⟨hne.symm,mem_univ _⟩,?_⟩
    intro h
    obtain ⟨B,hB,hy⟩ := mem_biUnion.mp h
    obtain ⟨hB,hxB⟩ := mem_filter.mp hB
    obtain ⟨hB,hbig⟩ := mem_filter.mp hB
    obtain ⟨L,_,uniq⟩ := pair x y hne
    have heq := (uniq B ⟨hB,hxB,(mem_erase.mp hy).2⟩).trans
      (uniq {x,y} ⟨hxy,by simp,by simp⟩).symm
    have hc : B.card ≤ 2 := by rw [heq]; exact Finset.card_le_two
    omega
  · intro h
    obtain ⟨hy,hncov⟩ := Finset.mem_sdiff.mp h
    have hne := (mem_erase.mp hy).1.symm
    obtain ⟨B,⟨hB,hxB,hyB⟩,_⟩ := pair x y hne
    have hsmall : B.card ≤ 2 := by
      by_contra! hb
      apply hncov
      exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem_filter.mpr ⟨hB,hb⟩,hxB⟩,
        mem_erase.mpr ⟨hne.symm,hyB⟩⟩
    have sub : {x,y} ⊆ B := insert_subset hxB (singleton_subset_iff.mpr hyB)
    have eq := eq_of_subset_of_card_le sub (show B.card ≤ ({x,y} : Finset V).card by simpa [hne] using hsmall)
    exact ⟨hne,eq ▸ hB⟩

theorem eventual_root_bound (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 3 * (n.sqrt : ℝ) + 1 ≤ δ * n := by
  obtain ⟨M,hM⟩ := exists_nat_gt (4 / δ)
  filter_upwards [eventually_ge_atTop (max 1 (M * M))] with n hn
  have h1 : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hs : M ≤ n.sqrt := Nat.le_sqrt.mpr ((le_max_right _ _).trans hn)
  have hd : 4 ≤ δ * n.sqrt := le_trans ((div_lt_iff₀ hδ).mp hM).le
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (show (M:ℝ) ≤ n.sqrt by exact_mod_cast hs) hδ.le)
  have hnr : (n.sqrt:ℝ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  have hs1 : (1:ℝ) ≤ n.sqrt := by exact_mod_cast h1
  nlinarith [mul_le_mul_of_nonneg_right hd (show (0:ℝ) ≤ n.sqrt by positivity),
    mul_le_mul_of_nonneg_left hnr hδ.le]

theorem finish
    (extender : ∀ (zeta : ℝ), 0 < zeta →
    ∃ delta : ℝ, 0 < delta ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ H J : KnownDesign.SetHypergraph (Fin n), J ⊆ H →
      (∀ e : H, e.1 ∉ J → e.1.ncard = 2) →
      (∀ v, (1 - delta) * n ≤ (H.twoGraph.degree v : ℝ)) →
      ∀ m : ℕ, (m : ℝ) ≤ (1 - zeta) * n →
      ∀ large : J.EdgeColoring (Fin m), ∀ U : Set (Fin n), ∀ C : Fin m → Set (Fin n),
      (∀ e : J, e.1 ⊆ C (large.color e)) →
      (∀ i, C i ⊆ U) → (∀ i, m + (C i).ncard ≤ U.ncard) →
      (∀ i, ((C i).ncard : ℝ) ≤ delta * n) →
      (∀ v, ((∑ i : Fin m, (if v ∈ C i then 1 else 0) : ℕ) : ℝ) ≤ delta * n) →
      (∀ v, (H.twoGraph.neighborSet v).ncard +
        (∑ i : Fin m, if v ∈ C i then 1 else 0) + (if v ∈ U then 1 else 0) ≤ n - 1) →
      H.EdgeColorable n) :
    ∀ᶠ n : ℕ in atTop, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card ∧ A.card * A.card ≤ n) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    let S := K.filter fun A => 3 ≤ A.card
    (∀ A ∈ S, (meets S A).card ≤ 2) →
    (∃ T ⊆ S, T.Nonempty ∧ ∀ A ∈ T, 2 ≤ (meets T A).card) →
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨δ,hδ,N,extend⟩ := extender (1/4) (by norm_num)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1,eventual_root_bound δ hδ] with n hn hpos hscale
  intro K rank pair S deg cycle
  let H := family K
  let J := family S
  have ssub : S ⊆ K := filter_subset _ _
  have sm : ∀ A ∈ S, 3 ≤ A.card := fun _ h => (mem_filter.mp h).2
  have lin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB =>
    intersection_bound pair A (ssub hA) B (ssub hB)
  have ssq : ∀ A ∈ S, A.card ≤ n.sqrt := fun A hA => Nat.le_sqrt.mpr (rank A (ssub hA)).2
  have mult : 2 ≤ S.card := by
    obtain ⟨T,hT,hne,ht⟩ := cycle
    obtain ⟨A,hA⟩ := hne
    exact (ht A hA).trans ((card_le_card (filter_subset _ _)).trans
      (card_le_card ((erase_subset A T).trans hT)))
  obtain ⟨pick,hp,hg⟩ := private_vertices sm lin deg
  have many := large_count_bound sm deg pick hp hg
  simp only [Fintype.card_fin] at many
  have manyR : (5:ℝ) * S.card ≤ 3 * n := by exact_mod_cast many
  let idx : S ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let label : J ≃ Fin S.card := (blockEquiv S).trans idx
  let large : J.EdgeColoring (Fin S.card) := ⟨label,by intro A B ne hit eq; exact ne (label.injective eq)⟩
  let U : Set (Fin n) := (support S : Set (Fin n))
  let C : Fin S.card → Set (Fin n) := fun i => ((idx.symm i).val : Set (Fin n))
  have count (x : Fin n) (d : ∀ i, Decidable (x ∈ C i)) :
      (∑ i : Fin S.card, @ite ℕ (x ∈ C i) (d i) 1 0) = (through S x).card := by
    rw [← sum_columns S x, ← idx.sum_comp (fun i : Fin S.card => @ite ℕ (x ∈ C i) (d i) 1 0)]
    apply Finset.sum_congr rfl
    intro A hA
    by_cases hx : x ∈ A.val <;> simp [C,hx]
  have ncard (x : Fin n) : (H.twoGraph.neighborSet x).ncard = (ordinary S x).card := by
    have e := ordinary_neigh pair x
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
    exact congrArg Finset.card e
  obtain ⟨chosen⟩ := extend n hn H J (fun _ h => ssub h)
    (by
      intro e h
      have he := rank e.val.toFinset e.property
      have hnS : e.val.toFinset ∉ S := h
      have le : e.val.toFinset.card ≤ 2 := by
        by_contra! hbig
        exact hnS (mem_filter.mpr ⟨e.property,hbig⟩)
      have eq : e.val.toFinset.card = 2 := by omega
      rw [Set.ncard_eq_toFinset_card']
      exact eq)
    (by
      intro x
      have h := ordinary_lower lin deg (by simpa using ssq) x
      simp only [Fintype.card_fin] at h
      have hR : (n:ℝ) ≤ (ordinary S x).card + 3 * (n.sqrt:ℝ) + 1 := by exact_mod_cast h
      change (1-δ)*(n:ℝ) ≤ ((H.twoGraph.neighborFinset x).card:ℝ)
      rw [ordinary_neigh pair x]
      linarith)
    S.card (by linarith) large U C
    (by intro e; simp [large,label,blockEquiv,C])
    (by intro i; exact_mod_cast subset_biUnion_of_mem id (idx.symm i).property)
    (by intro i; change S.card + ((idx.symm i).val : Set (Fin n)).ncard ≤ (support S : Set (Fin n)).ncard
        simpa using room_for_color sm lin mult pick hp hg (idx.symm i))
    (by intro i; have hi : (((idx.symm i).val).card : ℝ) ≤ n.sqrt := by exact_mod_cast ssq _ (idx.symm i).property
        change (((idx.symm i).val : Set (Fin n)).ncard : ℝ) ≤ _
        rw [Set.ncard_coe_finset]
        linarith)
    (by intro x
        calc
          _ = ((through S x).card : ℝ) := by exact_mod_cast count x _
          _ ≤ _ := by
            have t : ((through S x).card : ℝ) ≤ 3 := by exact_mod_cast through_le_three deg x
            have hs : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
            have hsr : (1:ℝ) ≤ n.sqrt := by exact_mod_cast hs
            linarith)
    (by intro x
        calc
          _ = (ordinary S x).card + (through S x).card + (if x ∈ support S then 1 else 0) := by
            rw [ncard]
            congr 1
            · congr 1
              exact count x _
            · by_cases hx : x ∈ support S <;> simp [U,hx]
          _ ≤ _ := by simpa only [Fintype.card_fin] using neigh_budget sm lin x)
  refine ⟨fun a => chosen.color ((blockEquiv K).symm a),?_⟩
  intro A B ne hit
  apply chosen.valid ((blockEquiv K).symm.injective.ne ne)
  obtain ⟨x,hx⟩ := hit
  exact ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩

end DegreeTwoDesign

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2.H2 :=
  DegreeTwoDesign.finish KnownDesign.SetHypergraph.eventually_extend_coloring_with_sparse_classes
