import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2`:
algebraic partition `R = Ib ∪ Jr` inside the Crofton functional `D`, giving
`D (n - N F Rset) - D (N (X^n) (Mb '' Rset) - N (P 1) (Mb '' Rset)) = D B1 + D B2 + D B3`.

Main ingredients:
1. `Mb` is injective on `Rset`, so `Mb '' Rset = (Mb '' Ib) ∪ (Mb '' Jr)` disjointly, and
   `w ∈ Mb '' Rset ↔ w ≠ I / τ ∧ w.im - τ * (w.re ^ 2 + w.im ^ 2) = 0` (`‖w‖ ≤ 1 / τ`).
2. Outside a countable set of angles `θ` (where `sin (n * θ) = 0`), every monic polynomial `Q`
   of degree `n` has `N Q Rset θ h ≤ n` and `N Q (Mb '' Rset) θ h ≤ 2 * n`, with
   `N (X ^ n) Rset θ h = n` for all `h ≠ 0`.
3. Every target set `Ib`, `Jr`, `Rset`, `Mb '' Ib`, `Mb '' Jr`, `Mb '' Rset` is a countable union
   of closed sets in `ℂ`, giving joint `StronglyMeasurable` (hence measurability of `h`-slices and
   of outer `θ`-integrals) via `ℚ × ℚ` disjoint closed-interval coverings and `generalized_tube_lemma`.
4. Uniform compact `h`-support (independent of `θ ∈ U_θ`): for `|h|` large, counts on bounded sets
   vanish while `N Q Rset θ h = N Q Jr θ h = n` by `n - 1` interior angle samples + IVT.
5. Linearity of `D` on `DIntegrable` functions and `ring` finish the decomposition.
-/

namespace CurvH1H2Helpers

open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators

section SetsAndMobius

noncomputable def linePt (θ h x : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)

def Rset : Set ℂ := {w | w.im = 0}

def Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}

def Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}

noncomputable def Mb (τ : ℝ) (w : ℂ) : ℂ := w / (1 - Complex.I * (τ : ℂ) * w)

def U_theta (n : ℕ) : Set ℝ :=
  {θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin ((n : ℝ) * θ) ≠ 0}

lemma continuous_linePt : Continuous (fun p : (ℝ × ℝ) × ℝ => linePt p.1.1 p.1.2 p.2) := by
  dsimp [linePt]
  fun_prop

lemma linePt_norm_ge_abs_h (θ h x : ℝ) : |h| ≤ ‖linePt θ h x‖ := by
  have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have him : |((x : ℂ) + (h : ℂ) * Complex.I).im| = |h| := by simp
  calc |h| = |((x : ℂ) + (h : ℂ) * Complex.I).im| := him.symm
    _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    _ = ‖Complex.exp ((θ : ℂ) * Complex.I)‖ * ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := by rw [hexp, one_mul]
    _ = ‖linePt θ h x‖ := by rw [← norm_mul, linePt]

lemma U_theta_measurableSet (n : ℕ) : MeasurableSet (U_theta n) := by
  have hcont : Continuous (fun θ : ℝ => Real.sin ((n : ℝ) * θ)) := by fun_prop
  exact (isOpen_Ioo.inter ((isClosed_singleton.isOpen_compl).preimage hcont)).measurableSet

lemma ae_mem_U_theta {n : ℕ} (hn : 0 < n) :
    ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∈ U_theta n := by
  let Z : Set ℝ := Set.range (fun k : ℤ => (k : ℝ) * Real.pi / (n : ℝ))
  have hZ : Z.Countable := Set.countable_range _
  have haeZ : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∉ Z :=
    hZ.ae_notMem (volume.restrict (Ioo (0 : ℝ) Real.pi))
  have haeIoo : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∈ Ioo (0 : ℝ) Real.pi :=
    ae_restrict_mem measurableSet_Ioo
  refine (haeIoo.and haeZ).mono fun θ ⟨hθ_ioo, hθ_notZ⟩ => ?_
  refine ⟨hθ_ioo, fun hsin => hθ_notZ ?_⟩
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨k, ?_⟩
  rw [div_eq_iff hn0]
  linarith [hk]

lemma one_sub_I_mul_tau_mul_ne_zero (τ : ℝ) {w : ℂ} (hw : w ∈ Rset) :
    1 - Complex.I * (τ : ℂ) * w ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him : w.im = 0 := hw
  simp [him] at hre

lemma Mb_injOn (τ : ℝ) : Set.InjOn (Mb τ) Rset := by
  intro w₁ hw₁ w₂ hw₂ h
  dsimp [Mb] at h
  rw [div_eq_div_iff (one_sub_I_mul_tau_mul_ne_zero τ hw₁)
    (one_sub_I_mul_tau_mul_ne_zero τ hw₂)] at h
  linear_combination h

lemma Rset_eq_union : Rset = Ib ∪ Jr := by
  ext w
  simp only [Rset, Ib, Jr, mem_setOf_eq, mem_union]
  constructor
  · intro him
    rcases le_or_gt |w.re| 3 with hle | hgt
    · exact Or.inl ⟨him, hle⟩
    · exact Or.inr ⟨him, hgt⟩
  · rintro (⟨him, _⟩ | ⟨him, _⟩) <;> exact him

lemma disjoint_Ib_Jr : Disjoint Ib Jr := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  exact not_lt_of_ge hw1.2 hw2.2

lemma Mb_image_Rset_eq_union (τ : ℝ) : Mb τ '' Rset = Mb τ '' Ib ∪ Mb τ '' Jr := by
  rw [Rset_eq_union, Set.image_union]

lemma disjoint_Mb_Ib_Jr (τ : ℝ) : Disjoint (Mb τ '' Ib) (Mb τ '' Jr) := by
  rw [Set.disjoint_left]
  rintro w ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
  have h1 : w₁ ∈ Rset := hw₁.1
  have h2 : w₂ ∈ Rset := hw₂.1
  have hweq : w₁ = w₂ := Mb_injOn τ h1 h2 heq.symm
  subst hweq
  exact not_lt_of_ge hw₁.2 hw₂.2

lemma mem_Mb_image_Rset_iff {τ : ℝ} (hτ : 0 < τ) (w : ℂ) :
    w ∈ Mb τ '' Rset ↔ w ≠ Complex.I / (τ : ℂ) ∧ w.im - τ * (w.re ^ 2 + w.im ^ 2) = 0 := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz_im : z.im = 0 := hz
    have hden := one_sub_I_mul_tau_mul_ne_zero τ hz
    refine ⟨?_, ?_⟩
    · intro hEq
      dsimp [Mb] at hEq
      rw [div_eq_div_iff hden hτc] at hEq
      have hI : Complex.I = 0 := by
        have hIsq : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
        have hEq' : z * (τ : ℂ) = Complex.I - (Complex.I * Complex.I) * (τ : ℂ) * z := by
          linear_combination hEq
        rw [hIsq] at hEq'
        linear_combination -hEq'
      exact Complex.I_ne_zero hI
    · set r : ℝ := z.re
      have hz_eq : z = (r : ℂ) := Complex.ext rfl hz_im
      set d : ℝ := 1 + τ ^ 2 * r ^ 2
      have hd_pos : 0 < d := by positivity
      have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
      have hmul : (1 - Complex.I * (τ : ℂ) * (r : ℂ)) * (1 + Complex.I * (τ : ℂ) * (r : ℂ)) =
          (d : ℂ) := by
        dsimp [d]
        push_cast
        linear_combination (norm := skip) (-(τ : ℂ) ^ 2 * (r : ℂ) ^ 2) * Complex.I_sq
        ring
      have hwd : Mb τ z * (d : ℂ) = (r : ℂ) + Complex.I * ((τ * r ^ 2 : ℝ) : ℂ) := by
        dsimp [Mb]
        rw [hz_eq]
        have hden' : 1 - Complex.I * (τ : ℂ) * (r : ℂ) ≠ 0 := hz_eq ▸ hden
        calc
          (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ)) * (d : ℂ)
              = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ)) *
                  ((1 - Complex.I * (τ : ℂ) * (r : ℂ)) * (1 + Complex.I * (τ : ℂ) * (r : ℂ))) := by
                rw [hmul]
          _ = (r : ℂ) * (1 + Complex.I * (τ : ℂ) * (r : ℂ)) := by
                rw [← mul_assoc, div_mul_cancel₀ _ hden']
          _ = (r : ℂ) + Complex.I * ((τ * r ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have hre := congrArg Complex.re hwd
      have him := congrArg Complex.im hwd
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.add_re, Complex.I_re, zero_mul, add_zero] at hre
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.add_im, Complex.I_im, one_mul, zero_add] at him
      have hpoly : d ^ 2 * ((Mb τ z).im - τ * ((Mb τ z).re ^ 2 + (Mb τ z).im ^ 2)) = 0 := by
        calc
          d ^ 2 * ((Mb τ z).im - τ * ((Mb τ z).re ^ 2 + (Mb τ z).im ^ 2))
              = d * ((Mb τ z).im * d) - τ * (((Mb τ z).re * d) ^ 2 + ((Mb τ z).im * d) ^ 2) := by
                ring
          _ = d * (τ * r ^ 2) - τ * (r ^ 2 + (τ * r ^ 2) ^ 2) := by rw [hre, him]
          _ = (1 + τ ^ 2 * r ^ 2) * (τ * r ^ 2) - τ * (r ^ 2 + (τ * r ^ 2) ^ 2) := by dsimp [d]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hpoly).resolve_left (pow_ne_zero 2 (hd_ne_zero_of_pos hd_pos))
  · rintro ⟨hne, heq⟩
    have hden : 1 + Complex.I * (τ : ℂ) * w ≠ 0 := by
      intro h0
      apply hne
      have hIτ : Complex.I * (τ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hτc
      apply mul_left_cancel₀ hIτ
      calc
        Complex.I * (τ : ℂ) * w = -1 := by linear_combination h0
        _ = Complex.I * Complex.I := by rw [← Complex.I_sq]; ring
        _ = Complex.I * (τ : ℂ) * (Complex.I / (τ : ℂ)) := by
              rw [mul_assoc, mul_div_cancel₀ _ hτc]
    let den : ℂ := 1 + Complex.I * (τ : ℂ) * w
    let z : ℂ := w / den
    have hns : 0 < Complex.normSq den := Complex.normSq_pos.mpr hden
    have hmul_conj : z * (Complex.normSq den : ℂ) = w * starRingEnd ℂ den := by
      dsimp [z]
      rw [div_mul_eq_mul_div, ← Complex.mul_conj den, mul_comm den _, ← mul_assoc,
        mul_div_cancel_right₀ _ (show den ≠ 0 from hden)]
    have him_eq : z.im * Complex.normSq den = 0 := by
      have h1 := congrArg Complex.im hmul_conj
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero,
        Complex.conj_re, Complex.conj_im, den, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        one_mul, Complex.add_im, Complex.one_im, zero_add] at h1
      nlinarith [heq]
    have hz : z ∈ Rset := by
      dsimp [Rset]
      exact (mul_eq_zero.mp him_eq).resolve_right hns.ne'
    refine ⟨z, hz, ?_⟩
    dsimp [Mb]
    have h1z : 1 - Complex.I * (τ : ℂ) * z ≠ 0 := one_sub_I_mul_tau_mul_ne_zero τ hz
    have hden_eq : 1 - Complex.I * (τ : ℂ) * z = 1 / den := by
      dsimp [z, den]
      have hden' : 1 + Complex.I * (τ : ℂ) * w ≠ 0 := hden
      field_simp [hden']
      ring
    rw [hden_eq, div_div_eq_mul_div, div_one]
    dsimp [z]
    rw [div_mul_cancel₀ _ hden]
where
  hd_ne_zero_of_pos {d : ℝ} (hd : 0 < d) : d ≠ 0 := hd.ne'

lemma norm_le_of_mem_Mb_image_Rset {τ : ℝ} (hτ : 0 < τ) {w : ℂ} (hw : w ∈ Mb τ '' Rset) :
    ‖w‖ ≤ 1 / τ := by
  obtain ⟨_, heq⟩ := (mem_Mb_image_Rset_iff hτ w).mp hw
  have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have him : w.im ≤ ‖w‖ := (le_abs_self w.im).trans (Complex.abs_im_le_norm w)
  have hτn : τ * ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
  · rw [← h0]; positivity
  · rw [le_div_iff₀ hτ]
    nlinarith

lemma Ib_subset_closedBall : Ib ⊆ Metric.closedBall (0 : ℂ) 3 := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw.1]
    ring
  have hle : ‖w‖ ^ 2 ≤ 3 ^ 2 := by
    rw [hsq, ← sq_abs]
    nlinarith [hw.2, abs_nonneg w.re]
  nlinarith [norm_nonneg w]

lemma sigmaClosed_Ib : ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Ib = ⋃ k, K k := by
  refine ⟨fun _ => Ib, fun _ => ?_, (Set.iUnion_const Ib).symm⟩
  exact (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le Complex.continuous_re.abs continuous_const)

lemma sigmaClosed_Rset : ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Rset = ⋃ k, K k :=
  ⟨fun _ => Rset, fun _ => isClosed_eq Complex.continuous_im continuous_const,
    (Set.iUnion_const Rset).symm⟩

lemma sigmaClosed_Jr : ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Jr = ⋃ k, K k := by
  let K : ℕ → Set ℂ := fun k => {w | w.im = 0 ∧ 3 + 1 / ((k : ℝ) + 1) ≤ |w.re|}
  refine ⟨K, fun k => ?_, ?_⟩
  · exact (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re.abs)
  · ext w
    simp only [Jr, K, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨him, hgt⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      exact ⟨k, him, by linarith⟩
    · rintro ⟨k, him, hle⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨him, by linarith⟩

lemma continuousOn_Mb (τ : ℝ) : ContinuousOn (Mb τ) Rset := by
  refine continuousOn_id.div ?_ fun w hw => one_sub_I_mul_tau_mul_ne_zero τ hw
  exact continuousOn_const.sub ((continuousOn_const.mul continuousOn_id))

lemma isCompact_Ib : IsCompact Ib := by
  have heq : Ib = (fun x : ℝ => (x : ℂ)) '' Icc (-3 : ℝ) 3 := by
    ext w
    simp only [Ib, mem_setOf_eq, mem_image, mem_Icc]
    constructor
    · rintro ⟨him, hle⟩
      exact ⟨w.re, abs_le.mp hle, Complex.ext rfl him.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, abs_le.mpr hx⟩
  rw [heq]
  exact isCompact_Icc.image Complex.continuous_ofReal

lemma sigmaClosed_Mb_Ib (τ : ℝ) :
    ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Mb τ '' Ib = ⋃ k, K k := by
  have hsub : Ib ⊆ Rset := fun _ hw => hw.1
  have hcomp : IsCompact (Mb τ '' Ib) :=
    isCompact_Ib.image_of_continuousOn ((continuousOn_Mb τ).mono hsub)
  exact ⟨fun _ => Mb τ '' Ib, fun _ => hcomp.isClosed, (Set.iUnion_const _).symm⟩

lemma sigmaClosed_Mb_Jr (τ : ℝ) :
    ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Mb τ '' Jr = ⋃ k, K k := by
  let Jk : ℕ → Set ℝ := fun k =>
    Icc (3 + 1 / ((k : ℝ) + 1)) ((k : ℝ) + 4) ∪
      Icc (-((k : ℝ) + 4)) (-(3 + 1 / ((k : ℝ) + 1)))
  let K : ℕ → Set ℂ := fun k => Mb τ '' ((fun x : ℝ => (x : ℂ)) '' Jk k)
  refine ⟨K, fun k => ?_, ?_⟩
  · have hcomp_real : IsCompact (Jk k) := isCompact_Icc.union isCompact_Icc
    have hcomp_c : IsCompact ((fun x : ℝ => (x : ℂ)) '' Jk k) :=
      hcomp_real.image Complex.continuous_ofReal
    have hsub : (fun x : ℝ => (x : ℂ)) '' Jk k ⊆ Rset := by
      rintro w ⟨x, _, rfl⟩
      rfl
    exact (hcomp_c.image_of_continuousOn ((continuousOn_Mb τ).mono hsub)).isClosed
  · have hJr_eq : Jr = ⋃ k : ℕ, (fun x : ℝ => (x : ℂ)) '' Jk k := by
      ext w
      simp only [Jr, Jk, mem_setOf_eq, mem_iUnion, mem_image, mem_union, mem_Icc]
      constructor
      · rintro ⟨him, hgt⟩
        obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        obtain ⟨k₂, hk₂⟩ := exists_nat_ge |w.re|
        let k := max k₁ k₂
        have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) := by
          gcongr
          exact_mod_cast le_max_left k₁ k₂
        have h3 : 3 + 1 / ((k : ℝ) + 1) ≤ |w.re| := by linarith
        have h4 : |w.re| ≤ (k : ℝ) + 4 := by
          have : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k₁ k₂
          linarith
        refine ⟨k, w.re, ?_, Complex.ext rfl him.symm⟩
        rcases le_total 0 w.re with hnn | hnp
        · left
          rw [abs_of_nonneg hnn] at h3 h4
          exact ⟨h3, h4⟩
        · right
          rw [abs_of_nonpos hnp] at h3 h4
          exact ⟨by linarith, by linarith⟩
      · rintro ⟨k, x, hx, rfl⟩
        refine ⟨rfl, ?_⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        rcases hx with ⟨hlo, _⟩ | ⟨_, hhi⟩
        · have hx0 : 0 ≤ x := by linarith
          rw [Complex.ofReal_re, abs_of_nonneg hx0]
          linarith
        · have hx0 : x ≤ 0 := by linarith
          rw [Complex.ofReal_re, abs_of_nonpos hx0]
          linarith
    rw [hJr_eq, Set.image_iUnion]

lemma sigmaClosed_Mb_Rset (τ : ℝ) :
    ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Mb τ '' Rset = ⋃ k, K k := by
  obtain ⟨K₁, hK₁, hU₁⟩ := sigmaClosed_Mb_Ib τ
  obtain ⟨K₂, hK₂, hU₂⟩ := sigmaClosed_Mb_Jr τ
  refine ⟨fun k => K₁ k ∪ K₂ k, fun k => (hK₁ k).union (hK₂ k), ?_⟩
  rw [Mb_image_Rset_eq_union, hU₁, hU₂]
  ext w
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨k, Or.inl hk⟩
    · exact ⟨k, Or.inr hk⟩
  · rintro ⟨k, hk | hk⟩
    · exact Or.inl ⟨k, hk⟩
    · exact Or.inr ⟨k, hk⟩

end SetsAndMobius

section SigmaClosedMeasurability

private lemma sum_range_ite_le (k M : ℕ) (hk : k ≤ M) :
    ∑ m ∈ Finset.range M, (if m + 1 ≤ k then (1 : ℝ) else 0) = (k : ℝ) := by
  induction M generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · have h1 : (if M + 1 ≤ M + 1 then (1 : ℝ) else 0) = 1 := if_pos le_rfl
      have h2 : ∑ m ∈ Finset.range M, (if m + 1 ≤ M + 1 then (1 : ℝ) else 0) =
          ∑ m ∈ Finset.range M, (if m + 1 ≤ M then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        have ha : m + 1 ≤ M + 1 := by omega
        have hb : m + 1 ≤ M := by omega
        simp [ha, hb]
      rw [h1, h2, ih M le_rfl]
      push_cast
      ring
    · have hkM : k ≤ M := by omega
      have h1 : (if M + 1 ≤ k then (1 : ℝ) else 0) = 0 := if_neg (by omega)
      rw [h1, add_zero, ih k hkM]

private lemma exists_disjoint_rat_Icc_of_finset (t : Finset ℝ) :
    ∃ F : Finset (ℚ × ℚ), F.card = t.card ∧ (∀ ab ∈ F, ab.1 ≤ ab.2) ∧
      (F : Set (ℚ × ℚ)).PairwiseDisjoint (fun ab => Icc (ab.1 : ℝ) (ab.2 : ℝ)) ∧
      ∀ ab ∈ F, ∃ x ∈ t, x ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) := by
  by_cases hle1 : t.card ≤ 1
  · rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, rfl, by simp, by simp, by simp⟩
    · have hcard1 : t.card = 1 := le_antisymm hle1 (Finset.card_pos.mpr hne)
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_one_lt x)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_one x)
      refine ⟨{(a, b)}, by simp, ?_, by simp, ?_⟩
      · intro ab hab
        rw [Finset.mem_singleton] at hab
        subst hab
        exact_mod_cast (ha2.trans hb1).le
      · intro ab hab
        rw [Finset.mem_singleton] at hab
        subst hab
        exact ⟨x, Finset.mem_singleton_self x, ha2.le, hb1.le⟩
  · have h1lt : 1 < t.card := Nat.lt_of_not_ge hle1
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Finset.one_lt_card.mp h1lt
    let P : Finset (ℝ × ℝ) := t.offDiag
    have hP : P.Nonempty := ⟨(x₀, y₀), Finset.mem_offDiag.mpr ⟨hx₀, hy₀, hxy₀⟩⟩
    let d : ℝ := P.inf' hP (fun p => |p.1 - p.2|)
    have hd_pos : 0 < d := (Finset.lt_inf'_iff hP).mpr fun p hp =>
      abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)
    let δ : ℝ := d / 3
    have hδ_pos : 0 < δ := by positivity
    let aq : ℝ → ℚ := fun x => Classical.choose (exists_rat_btwn (sub_lt_self x hδ_pos))
    let bq : ℝ → ℚ := fun x => Classical.choose (exists_rat_btwn (lt_add_of_pos_right x hδ_pos))
    have haq : ∀ x, x - δ < (aq x : ℝ) ∧ (aq x : ℝ) < x := fun x =>
      Classical.choose_spec (exists_rat_btwn (sub_lt_self x hδ_pos))
    have hbq : ∀ x, x < (bq x : ℝ) ∧ (bq x : ℝ) < x + δ := fun x =>
      Classical.choose_spec (exists_rat_btwn (lt_add_of_pos_right x hδ_pos))
    let iv : ℝ → ℚ × ℚ := fun x => (aq x, bq x)
    have hiv_disj : ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
        Disjoint (Icc ((iv x).1 : ℝ) ((iv x).2 : ℝ)) (Icc ((iv y).1 : ℝ) ((iv y).2 : ℝ)) := by
      intro x hx y hy hxy
      have hd_le : 3 * δ ≤ |x - y| := by
        have hmem : (x, y) ∈ P := Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩
        have hinf := Finset.inf'_le (fun p : ℝ × ℝ => |p.1 - p.2|) hmem
        dsimp [δ, d]
        linarith
      rw [Set.disjoint_left]
      intro z hzx hzy
      have hzx1 : x - δ < z := (haq x).1.trans_le hzx.1
      have hzx2 : z < x + δ := hzx.2.trans_lt (hbq x).2
      have hzy1 : y - δ < z := (haq y).1.trans_le hzy.1
      have hzy2 : z < y + δ := hzy.2.trans_lt (hbq y).2
      have h1 : |x - z| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h2 : |z - y| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      have htri : |x - y| ≤ |x - z| + |z - y| := by
        simpa [sub_add_sub_cancel] using abs_add_le (x - z) (z - y)
      linarith
    have hiv_inj : Set.InjOn iv (t : Set ℝ) := by
      intro x hx y hy heq
      by_contra hne
      have hdisj := hiv_disj x hx y hy hne
      have hx_mem : x ∈ Icc ((iv x).1 : ℝ) ((iv x).2 : ℝ) := ⟨(haq x).2.le, (hbq x).1.le⟩
      have hy_mem : x ∈ Icc ((iv y).1 : ℝ) ((iv y).2 : ℝ) := by rw [← heq]; exact hx_mem
      exact Set.disjoint_left.mp hdisj hx_mem hy_mem
    refine ⟨t.image iv, Finset.card_image_of_injOn hiv_inj, ?_, ?_, ?_⟩
    · intro ab hab
      rw [Finset.mem_image] at hab
      obtain ⟨x, _, rfl⟩ := hab
      exact_mod_cast ((haq x).2.trans (hbq x).1).le
    · intro ab₁ hab₁ ab₂ hab₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hab₁ hab₂
      obtain ⟨x, hx, rfl⟩ := hab₁
      obtain ⟨y, hy, rfl⟩ := hab₂
      have hxy : x ≠ y := fun h => hne (by rw [h])
      exact hiv_disj x hx y hy hxy
    · intro ab hab
      rw [Finset.mem_image] at hab
      obtain ⟨x, hx, rfl⟩ := hab
      exact ⟨x, hx, (haq x).2.le, (hbq x).1.le⟩

open Classical in
lemma stronglyMeasurable_ncard_indicator_of_sigmaClosed
    {U : Set ℝ} (hU : MeasurableSet U)
    {M : ℕ} {g : ℝ × ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry g))
    {S : Set ℂ} (hS : ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ S = ⋃ k, K k)
    (hfin : ∀ θ ∈ U, ∀ h : ℝ, {x : ℝ | g (θ, h) x ∈ S}.Finite)
    (hle : ∀ θ ∈ U, ∀ h : ℝ, {x : ℝ | g (θ, h) x ∈ S}.ncard ≤ M) :
    StronglyMeasurable (fun p : ℝ × ℝ =>
      if p.1 ∈ U then (({x : ℝ | g p x ∈ S}).ncard : ℝ) else 0) := by
  classical
  obtain ⟨K, hK_closed, hS_eq⟩ := hS
  let hitK : ℕ → ℚ → ℚ → Set (ℝ × ℝ) := fun k a b =>
    {p | ∃ x ∈ Icc (a : ℝ) (b : ℝ), g p x ∈ K k}
  have hitK_closed : ∀ k a b, IsClosed (hitK k a b) := by
    intro k a b
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p₀ hp₀
    have hsub : ({p₀} : Set (ℝ × ℝ)) ×ˢ Icc (a : ℝ) (b : ℝ) ⊆
        (Function.uncurry g ⁻¹' K k)ᶜ := by
      rintro ⟨p, x⟩ ⟨hp, hx⟩ hmem
      rw [mem_singleton_iff] at hp
      subst hp
      exact hp₀ ⟨x, hx, hmem⟩
    have hopen : IsOpen (Function.uncurry g ⁻¹' K k)ᶜ :=
      ((hK_closed k).preimage hg).isOpen_compl
    obtain ⟨u, v, huo, _, hpu, hIv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
    refine mem_nhds_iff.mpr ⟨u, ?_, huo, hpu rfl⟩
    intro p hp ⟨x, hx, hgx⟩
    exact huv (Set.mk_mem_prod hp (hIv hx)) hgx
  let hit : ℚ → ℚ → Set (ℝ × ℝ) := fun a b =>
    {p | ∃ x ∈ Icc (a : ℝ) (b : ℝ), g p x ∈ S}
  have hit_meas : ∀ a b, MeasurableSet (hit a b) := by
    intro a b
    have heq : hit a b = ⋃ k : ℕ, hitK k a b := by
      ext p
      simp only [hit, hitK, hS_eq, mem_setOf_eq, mem_iUnion]
      exact ⟨fun ⟨x, hx, k, hxk⟩ => ⟨k, x, hx, hxk⟩, fun ⟨k, x, hx, hxk⟩ => ⟨x, hx, k, hxk⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k => (hitK_closed k a b).measurableSet
  let goodF : ℕ → Finset (ℚ × ℚ) → Prop := fun m F =>
    F.card = m ∧ (∀ ab ∈ F, ab.1 ≤ ab.2) ∧
      (F : Set (ℚ × ℚ)).PairwiseDisjoint (fun ab => Icc (ab.1 : ℝ) (ab.2 : ℝ))
  let B : ℕ → Set (ℝ × ℝ) := fun m =>
    {p | p.1 ∈ U} ∩ ⋃ (F : Finset (ℚ × ℚ)) (_ : goodF m F), ⋂ ab ∈ F, hit ab.1 ab.2
  have hB_meas : ∀ m, MeasurableSet (B m) := by
    intro m
    refine (hU.preimage measurable_fst).inter ?_
    refine MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ => ?_
    exact Finset.measurableSet_biInter F fun ab _ => hit_meas ab.1 ab.2
  have hB_iff : ∀ m, ∀ p : ℝ × ℝ, p.1 ∈ U → 1 ≤ m →
      (p ∈ B m ↔ m ≤ ({x : ℝ | g p x ∈ S}).ncard) := by
    intro m p hpU hm
    let A : Set ℝ := {x : ℝ | g p x ∈ S}
    have hA_fin : A.Finite := hfin p.1 hpU p.2
    constructor
    · intro hpB
      simp only [B, mem_inter_iff, mem_setOf_eq, mem_iUnion, mem_iInter] at hpB
      obtain ⟨_, F, ⟨hcard, _, hdisj⟩, hhit⟩ := hpB
      let ψ : ℚ × ℚ → ℝ := fun ab =>
        if h : p ∈ hit ab.1 ab.2 then Classical.choose h else 0
      have hψ_mem : ∀ ab ∈ (F : Set (ℚ × ℚ)), ψ ab ∈ A := by
        intro ab hab
        have hp_hit : p ∈ hit ab.1 ab.2 := hhit ab hab
        dsimp [ψ]
        rw [dif_pos hp_hit]
        exact (Classical.choose_spec hp_hit).2
      have hψ_inj : Set.InjOn ψ (F : Set (ℚ × ℚ)) := by
        intro ab₁ hab₁ ab₂ hab₂ heq
        by_contra hne
        have hp₁ : p ∈ hit ab₁.1 ab₁.2 := hhit ab₁ hab₁
        have hp₂ : p ∈ hit ab₂.1 ab₂.2 := hhit ab₂ hab₂
        have hx₁ : ψ ab₁ ∈ Icc (ab₁.1 : ℝ) (ab₁.2 : ℝ) := by
          dsimp [ψ]; rw [dif_pos hp₁]; exact (Classical.choose_spec hp₁).1
        have hx₂ : ψ ab₂ ∈ Icc (ab₂.1 : ℝ) (ab₂.2 : ℝ) := by
          dsimp [ψ]; rw [dif_pos hp₂]; exact (Classical.choose_spec hp₂).1
        rw [← heq] at hx₂
        exact Set.disjoint_left.mp (hdisj hab₁ hab₂ hne) hx₁ hx₂
      have hle_nc : (F : Set (ℚ × ℚ)).ncard ≤ A.ncard :=
        Set.ncard_le_ncard_of_injOn ψ hψ_mem hψ_inj hA_fin
      rwa [Set.ncard_coe_finset, hcard] at hle_nc
    · intro hm_le
      have hm_le_card : m ≤ hA_fin.toFinset.card := by
        rwa [← Set.ncard_coe_finset, hA_fin.coe_toFinset]
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hm_le_card
      obtain ⟨F, hF_card, hF_le, hF_disj, hF_hit⟩ := exists_disjoint_rat_Icc_of_finset t
      refine ⟨hpU, mem_iUnion.mpr ⟨F, mem_iUnion.mpr ⟨⟨hF_card.trans ht_card, hF_le, hF_disj⟩, ?_⟩⟩⟩
      refine mem_iInter₂.mpr fun ab hab => ?_
      obtain ⟨x, hxt, hx_Icc⟩ := hF_hit ab hab
      have hxA : x ∈ A := by
        have := ht_sub hxt
        rwa [Set.Finite.mem_toFinset] at this
      exact ⟨x, hx_Icc, hxA⟩
  have heq_sum : (fun p : ℝ × ℝ => if p.1 ∈ U then (({x : ℝ | g p x ∈ S}).ncard : ℝ) else 0) =
      fun p : ℝ × ℝ => ∑ m ∈ Finset.range M, (B (m + 1)).indicator (fun _ => (1 : ℝ)) p := by
    ext p
    by_cases hpU : p.1 ∈ U
    · rw [if_pos hpU]
      have hkM : ({x : ℝ | g p x ∈ S}).ncard ≤ M := hle p.1 hpU p.2
      have hsum : ∑ m ∈ Finset.range M, (B (m + 1)).indicator (fun _ => (1 : ℝ)) p =
          ∑ m ∈ Finset.range M, (if m + 1 ≤ ({x : ℝ | g p x ∈ S}).ncard then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hmem : p ∈ B (m + 1)
        · have hle_m := (hB_iff (m + 1) p hpU (by omega)).mp hmem
          rw [indicator_of_mem hmem, if_pos hle_m]
        · have hnot : ¬ (m + 1 ≤ ({x : ℝ | g p x ∈ S}).ncard) :=
            fun h => hmem ((hB_iff (m + 1) p hpU (by omega)).mpr h)
          rw [indicator_of_notMem hmem, if_neg hnot]
      rw [hsum, sum_range_ite_le _ M hkM]
    · rw [if_neg hpU]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      have hnot : p ∉ B (m + 1) := fun h => hpU h.1
      exact indicator_of_notMem hnot _
  rw [heq_sum]
  refine Finset.stronglyMeasurable_fun_sum _ fun m _ => ?_
  exact (measurable_const.indicator (hB_meas (m + 1))).stronglyMeasurable

end SigmaClosedMeasurability

section PolynomialRootsAndBounds

private lemma re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma im_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

noncomputable def Q_rot (Q : ℂ[X]) (θ h : ℝ) : ℂ[X] :=
  Q.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((h : ℂ) * Complex.I)))

noncomputable def uPoly (q : ℂ[X]) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (q.coeff k).re * X ^ k

noncomputable def vPoly (q : ℂ[X]) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (q.coeff k).im * X ^ k

lemma eval_Q_rot (Q : ℂ[X]) (θ h x : ℝ) :
    (Q_rot Q θ h).eval (x : ℂ) = Q.eval (linePt θ h x) := by
  simp [Q_rot, linePt, Polynomial.eval_comp]

lemma Q_rot_natDegree_and_coeff {Q : ℂ[X]} {n : ℕ} (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n)
    (θ h : ℝ) :
    (Q_rot Q θ h).natDegree = n ∧
      (Q_rot Q θ h).coeff n = Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
  let a : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let b : ℂ := a * ((h : ℂ) * Complex.I)
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hlin_eq : C a * (X + C ((h : ℂ) * Complex.I)) = C a * X + C b := by
    rw [mul_add, ← C_mul]
  have hlin_deg : (C a * (X + C ((h : ℂ) * Complex.I))).natDegree = 1 := by
    rw [hlin_eq, natDegree_linear ha]
  have hlin_lc : (C a * (X + C ((h : ℂ) * Complex.I))).leadingCoeff = a := by
    rw [hlin_eq, leadingCoeff_linear ha]
  have hdeg : (Q_rot Q θ h).natDegree = n := by
    rw [Q_rot, natDegree_comp, hQ_deg, hlin_deg, mul_one]
  refine ⟨hdeg, ?_⟩
  conv_lhs => rw [← hdeg, coeff_natDegree]
  have hlc : (Q_rot Q θ h).leadingCoeff = a ^ n := by
    rw [Q_rot, leadingCoeff_comp (hlin_deg ▸ one_ne_zero), hQ_monic.leadingCoeff, one_mul,
      hlin_lc, hQ_deg]
  rw [hlc]
  dsimp [a]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma uPoly_eval {q : ℂ[X]} {n : ℕ} (hq : q.natDegree = n) (x : ℝ) :
    (uPoly q n).eval x = (q.eval (x : ℂ)).re := by
  have hsum : q = ∑ k ∈ Finset.range (n + 1), C (q.coeff k) * X ^ k := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow, hq]
  conv_rhs => rw [hsum]
  simp only [uPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, re_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpow : ((x : ℂ) ^ k) = ((x ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

lemma vPoly_eval {q : ℂ[X]} {n : ℕ} (hq : q.natDegree = n) (x : ℝ) :
    (vPoly q n).eval x = (q.eval (x : ℂ)).im := by
  have hsum : q = ∑ k ∈ Finset.range (n + 1), C (q.coeff k) * X ^ k := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow, hq]
  conv_rhs => rw [hsum]
  simp only [vPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, im_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpow : ((x : ℂ) ^ k) = ((x ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

lemma uPoly_coeff (q : ℂ[X]) (n k : ℕ) :
    (uPoly q n).coeff k = if k < n + 1 then (q.coeff k).re else 0 := by
  simp [uPoly, finsetSum_coeff]

lemma vPoly_coeff (q : ℂ[X]) (n k : ℕ) :
    (vPoly q n).coeff k = if k < n + 1 then (q.coeff k).im else 0 := by
  simp [vPoly, finsetSum_coeff]

lemma uPoly_natDegree_le (q : ℂ[X]) (n : ℕ) : (uPoly q n).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [uPoly_coeff, if_neg (by omega)]

lemma vPoly_natDegree_le (q : ℂ[X]) (n : ℕ) : (vPoly q n).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [vPoly_coeff, if_neg (by omega)]

private lemma sq_coeff_two_mul {p : ℝ[X]} {n : ℕ} (hdeg : p.natDegree ≤ n) :
    (p ^ 2).coeff (2 * n) = p.coeff n ^ 2 := by
  rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (n, n)]
  · ring
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hlt : n < i ∨ n < j := by
      by_cases hi : n < i
      · exact Or.inl hi
      · refine Or.inr ?_
        by_contra hj
        exact hne (Prod.ext (by omega) (by omega))
    rcases hlt with hi | hj
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hi), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj), mul_zero]
  · intro hmem
    exfalso
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
    omega

lemma N_Rset_finite_and_le {Q : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n) {θ : ℝ} (hθ : θ ∈ U_theta n) (h : ℝ) :
    {x : ℝ | Q.eval (linePt θ h x) ∈ Rset}.Finite ∧
      {x : ℝ | Q.eval (linePt θ h x) ∈ Rset}.ncard ≤ n := by
  obtain ⟨hq_deg, hq_coeff⟩ := Q_rot_natDegree_and_coeff hQ_monic hQ_deg θ h
  let v := vPoly (Q_rot Q θ h) n
  have hv_deg : v.natDegree ≤ n := vPoly_natDegree_le _ _
  have hv_coeff_n : v.coeff n = Real.sin ((n : ℝ) * θ) := by
    rw [vPoly_coeff, if_pos (Nat.lt_succ_self n), hq_coeff, Complex.exp_ofReal_mul_I_im]
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hv_coeff_n
    exact hθ.2 hv_coeff_n.symm
  have hsub : {x : ℝ | Q.eval (linePt θ h x) ∈ Rset} ⊆ (v.roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hv_ne]
    show v.eval x = 0
    rw [vPoly_eval hq_deg x, eval_Q_rot]
    exact hx
  have hfin : {x : ℝ | Q.eval (linePt θ h x) ∈ Rset}.Finite :=
    v.roots.toFinset.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  calc
    {x : ℝ | Q.eval (linePt θ h x) ∈ Rset}.ncard
        ≤ (v.roots.toFinset : Set ℝ).ncard :=
          Set.ncard_le_ncard hsub v.roots.toFinset.finite_toSet
    _ = v.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ v.roots.card := Multiset.toFinset_card_le _
    _ ≤ v.natDegree := Polynomial.card_roots' v
    _ ≤ n := hv_deg

lemma N_Mb_Rset_finite_and_le {τ : ℝ} (hτ : 0 < τ) {Q : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n) (θ h : ℝ) :
    {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}.Finite ∧
      {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}.ncard ≤ 2 * n := by
  obtain ⟨hq_deg, hq_coeff⟩ := Q_rot_natDegree_and_coeff hQ_monic hQ_deg θ h
  let u := uPoly (Q_rot Q θ h) n
  let v := vPoly (Q_rot Q θ h) n
  let P : ℝ[X] := v - C τ * (u ^ 2 + v ^ 2)
  have hu_deg : u.natDegree ≤ n := uPoly_natDegree_le _ _
  have hv_deg : v.natDegree ≤ n := vPoly_natDegree_le _ _
  have hu_coeff_n : u.coeff n = Real.cos ((n : ℝ) * θ) := by
    rw [uPoly_coeff, if_pos (Nat.lt_succ_self n), hq_coeff, Complex.exp_ofReal_mul_I_re]
  have hv_coeff_n : v.coeff n = Real.sin ((n : ℝ) * θ) := by
    rw [vPoly_coeff, if_pos (Nat.lt_succ_self n), hq_coeff, Complex.exp_ofReal_mul_I_im]
  have hv_coeff_2n : v.coeff (2 * n) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hu2_coeff_2n : (u ^ 2).coeff (2 * n) = Real.cos ((n : ℝ) * θ) ^ 2 := by
    rw [sq_coeff_two_mul hu_deg, hu_coeff_n]
  have hv2_coeff_2n : (v ^ 2).coeff (2 * n) = Real.sin ((n : ℝ) * θ) ^ 2 := by
    rw [sq_coeff_two_mul hv_deg, hv_coeff_n]
  have hP_coeff_2n : P.coeff (2 * n) = -τ := by
    simp only [P, coeff_sub, coeff_C_mul, coeff_add]
    rw [hv_coeff_2n, hu2_coeff_2n, hv2_coeff_2n, Real.cos_sq_add_sin_sq]
    ring
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hP_coeff_2n
    linarith
  have hP_deg : P.natDegree ≤ 2 * n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    have hv_k : v.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hu2_deg : (u ^ 2).natDegree ≤ 2 * n := by
      calc
        (u ^ 2).natDegree ≤ 2 * u.natDegree := natDegree_pow_le
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hu_deg
    have hv2_deg : (v ^ 2).natDegree ≤ 2 * n := by
      calc
        (v ^ 2).natDegree ≤ 2 * v.natDegree := natDegree_pow_le
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hv_deg
    have hu2_k : (u ^ 2).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hv2_k : (v ^ 2).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [P, hv_k, hu2_k, hv2_k]
  have hsub : {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset} ⊆ (P.roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    have hmem := (mem_Mb_image_Rset_iff hτ _).mp hx
    show P.eval x = 0
    simp only [P, eval_sub, eval_C, eval_mul, eval_add, eval_pow]
    rw [uPoly_eval hq_deg x, vPoly_eval hq_deg x, eval_Q_rot]
    exact hmem.2
  have hfin : {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}.Finite :=
    P.roots.toFinset.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  calc
    {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}.ncard
        ≤ (P.roots.toFinset : Set ℝ).ncard :=
          Set.ncard_le_ncard hsub P.roots.toFinset.finite_toSet
    _ = P.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 2 * n := hP_deg

lemma N_X_pow_Rset_eq {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ U_theta n) {h : ℝ} (hh : h ≠ 0) :
    ({x : ℝ | ((X ^ n : ℂ[X]).eval (linePt θ h x)) ∈ Rset}).ncard = n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let δ : Fin n → ℝ := fun m => (m : ℝ) * Real.pi / (n : ℝ) - θ
  have hsin_ne : ∀ m : Fin n, Real.sin (δ m) ≠ 0 := by
    intro m hsin
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    have hnt : (n : ℝ) * θ = (((m : ℤ) - k * (n : ℤ) : ℤ) : ℝ) * Real.pi := by
      have hk' : (k : ℝ) * Real.pi * (n : ℝ) = ((m : ℝ) * Real.pi / (n : ℝ) - θ) * (n : ℝ) :=
        congrArg (· * (n : ℝ)) hk
      rw [sub_mul, div_mul_cancel₀ _ hn_ne] at hk'
      push_cast
      linarith
    have hsin0 : Real.sin ((n : ℝ) * θ) = 0 := by
      rw [hnt, Real.sin_int_mul_pi]
    exact hθ.2 hsin0
  let φ : Fin n → ℝ := fun m => h * Real.cos (δ m) / Real.sin (δ m)
  have hline_φ : ∀ m : Fin n,
      linePt θ h (φ m) =
        ((h / Real.sin (δ m) : ℝ) : ℂ) *
          Complex.exp (((m : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I) := by
    intro m
    have hpt : (φ m : ℂ) + (h : ℂ) * Complex.I =
        ((h / Real.sin (δ m) : ℝ) : ℂ) * Complex.exp ((δ m : ℂ) * Complex.I) := by
      have hsinc : (Real.sin (δ m) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hsin_ne m)
      rw [Complex.exp_ofReal_mul_I]
      dsimp [φ]
      push_cast
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      field_simp [hsinc]
    dsimp [linePt]
    rw [hpt, mul_left_comm, ← Complex.exp_add]
    congr 2
    dsimp [δ]
    push_cast
    ring
  have hrange : {x : ℝ | ((X ^ n : ℂ[X]).eval (linePt θ h x)) ∈ Rset} = Set.range φ := by
    ext x
    simp only [mem_setOf_eq, Rset, Polynomial.eval_pow, Polynomial.eval_X, mem_range]
    constructor
    · intro hxim
      let z := linePt θ h x
      have hz_ne : z ≠ 0 := by
        intro h0
        have hle := linePt_norm_ge_abs_h θ h x
        rw [show linePt θ h x = z from rfl, h0, norm_zero] at hle
        exact hh (abs_nonpos_iff.mp hle)
      let u := z / (‖z‖ : ℂ)
      have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
          div_self (norm_ne_zero_iff.mpr hz_ne)]
      have hu_exp : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
        simpa [hu_norm] using Complex.norm_mul_exp_arg_mul_I u
      have hun_im : (u ^ n).im = 0 := by
        have hpow : u ^ n = z ^ n / ((‖z‖ ^ n : ℝ) : ℂ) := by
          dsimp [u]
          rw [div_pow, Complex.ofReal_pow]
        rw [hpow, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_add, hxim, zero_mul]
      have hsin_nu : Real.sin ((n : ℝ) * Complex.arg u) = 0 := by
        have hexp_n : Complex.exp ((((n : ℝ) * Complex.arg u : ℝ) : ℂ) * Complex.I) = u ^ n := by
          have hmul : (((n : ℝ) * Complex.arg u : ℝ) : ℂ) * Complex.I =
              (n : ℂ) * ((Complex.arg u : ℂ) * Complex.I) := by push_cast; ring
          rw [hmul, Complex.exp_nat_mul, hu_exp]
        rw [← Complex.exp_ofReal_mul_I_im ((n : ℝ) * Complex.arg u), hexp_n, hun_im]
      rw [Real.sin_eq_zero_iff] at hsin_nu
      obtain ⟨k, hk⟩ := hsin_nu
      have hn_pos_i : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
      let q : ℤ := k / (n : ℤ)
      let m_nat : ℕ := (k % (n : ℤ)).toNat
      have hm_lt : m_nat < n := by
        have h1 := Int.emod_nonneg k hn_pos_i.ne'
        have h2 := Int.emod_lt_of_pos k hn_pos_i
        omega
      let m : Fin n := ⟨m_nat, hm_lt⟩
      have hm_coe : (m : ℤ) = k % (n : ℤ) := by
        dsimp [m, m_nat]
        exact Int.toNat_of_nonneg (Int.emod_nonneg k hn_pos_i.ne')
      have hk_eq : (k : ℝ) = (q : ℝ) * (n : ℝ) + (m : ℝ) := by
        have hi : k = (k / (n : ℤ)) * (n : ℤ) + k % (n : ℤ) := by
          linarith [Int.mul_ediv_add_emod k (n : ℤ)]
        rw [← hm_coe] at hi
        exact_mod_cast hi
      have harg_eq : Complex.arg u = (m : ℝ) * Real.pi / (n : ℝ) + (q : ℝ) * Real.pi := by
        have h1 : (n : ℝ) * Complex.arg u = ((q : ℝ) * (n : ℝ) + (m : ℝ)) * Real.pi := by
          rw [← hk_eq, hk]
        field_simp [hn_ne] at h1 ⊢
        linarith
      have hu_eq : u = (((-1 : ℝ) ^ q : ℝ) : ℂ) *
          Complex.exp (((m : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I) := by
        rw [← hu_exp, harg_eq]
        have hsplit : (((m : ℝ) * Real.pi / (n : ℝ) + (q : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I =
            (((q : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I +
              ((m : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hsplit, Complex.exp_add, Complex.exp_ofReal_mul_I, Real.cos_int_mul_pi,
          Real.sin_int_mul_pi]
        simp
      let s : ℝ := ‖z‖ * (-1 : ℝ) ^ q
      have hz_eq : z = (s : ℂ) * Complex.exp (((m : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I) := by
        calc
          z = (‖z‖ : ℂ) * u := (mul_div_cancel₀ z hnz).symm
          _ = (‖z‖ : ℂ) * ((((-1 : ℝ) ^ q : ℝ) : ℂ) *
                Complex.exp (((m : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I)) := by rw [hu_eq]
          _ = (s : ℂ) * Complex.exp (((m : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I) := by
                dsimp [s]; push_cast; ring
      have hrot : (x : ℂ) + (h : ℂ) * Complex.I =
          (s : ℂ) * Complex.exp ((δ m : ℂ) * Complex.I) := by
        have hL : (x : ℂ) + (h : ℂ) * Complex.I =
            z * Complex.exp (-(θ : ℂ) * Complex.I) := by
          dsimp [z, linePt]
          rw [mul_right_comm, ← Complex.exp_add]
          simp
        rw [hL, hz_eq, mul_assoc, ← Complex.exp_add]
        congr 2
        dsimp [δ]
        push_cast
        ring
      rw [Complex.exp_ofReal_mul_I] at hrot
      have hre := congrArg Complex.re hrot
      have him := congrArg Complex.im hrot
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.add_im, Complex.mul_im,
        one_mul, zero_add] at hre him
      refine ⟨m, ?_⟩
      have hs : s = h / Real.sin (δ m) := by
        rw [eq_div_iff (hsin_ne m)]
        linarith
      dsimp [φ]
      rw [hre, hs]
      ring
    · rintro ⟨m, rfl⟩
      rw [hline_φ m, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
      have harg : (n : ℂ) * (((m : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I) =
          ((((m : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
        have hn_c : (n : ℂ) ≠ 0 := by exact_mod_cast hn_ne
        push_cast
        field_simp [hn_c]
      rw [harg, Complex.exp_ofReal_mul_I, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      simp only [Rset, Set.mem_setOf_eq, Complex.ofReal_zero, zero_mul, add_zero,
        ← Complex.ofReal_mul, Complex.ofReal_im]
  have hφ_inj : Function.Injective φ := by
    intro m₁ m₂ heq
    have hL : linePt θ h (φ m₁) = linePt θ h (φ m₂) := by rw [heq]
    rw [hline_φ m₁, hline_φ m₂] at hL
    let s₁ : ℝ := h / Real.sin (δ m₁)
    let s₂ : ℝ := h / Real.sin (δ m₂)
    have hs₁ : (s₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hh (hsin_ne m₁))
    have hexp2 : Complex.exp (((m₂ : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      Complex.exp_ne_zero _
    have hratio : Complex.exp ((((m₁ : ℝ) - (m₂ : ℝ)) * Real.pi / (n : ℝ) : ℂ) * Complex.I) =
        ((s₂ / s₁ : ℝ) : ℂ) := by
      have harg : (((m₁ : ℝ) - (m₂ : ℝ)) * Real.pi / (n : ℝ) : ℂ) * Complex.I =
          ((m₁ : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I -
            ((m₂ : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_sub, div_eq_iff hexp2]
      apply mul_left_cancel₀ hs₁
      have hs1_r : s₁ ≠ 0 := div_ne_zero hh (hsin_ne m₁)
      calc
        (s₁ : ℂ) * Complex.exp (((m₁ : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I)
            = (s₂ : ℂ) * Complex.exp (((m₂ : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I) := hL
        _ = ((s₁ * (s₂ / s₁) : ℝ) : ℂ) *
              Complex.exp (((m₂ : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I) := by
            rw [mul_div_cancel₀ _ hs1_r]
        _ = (s₁ : ℂ) * (((s₂ / s₁ : ℝ) : ℂ) *
              Complex.exp (((m₂ : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I)) := by
            push_cast; ring
    have him := congrArg Complex.im hratio
    have hcast : ((((m₁ : ℝ) - (m₂ : ℝ)) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I =
        (((m₁ : ℝ) - (m₂ : ℝ)) * Real.pi / (n : ℝ) : ℂ) * Complex.I := by push_cast; rfl
    rw [← hcast, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at him
    have hlt1 : -Real.pi < ((m₁ : ℝ) - (m₂ : ℝ)) * Real.pi / (n : ℝ) := by
      have hm1 : (0 : ℝ) ≤ (m₁ : ℝ) := Nat.cast_nonneg _
      have hm2 : (m₂ : ℝ) < (n : ℝ) := by exact_mod_cast m₂.isLt
      have hdiff : -(n : ℝ) < (m₁ : ℝ) - (m₂ : ℝ) := by linarith
      calc
        -Real.pi = -(n : ℝ) * Real.pi / (n : ℝ) := by field_simp [hn_ne]
        _ < ((m₁ : ℝ) - (m₂ : ℝ)) * Real.pi / (n : ℝ) := by gcongr
    have hlt2 : ((m₁ : ℝ) - (m₂ : ℝ)) * Real.pi / (n : ℝ) < Real.pi := by
      have hm1 : (m₁ : ℝ) < (n : ℝ) := by exact_mod_cast m₁.isLt
      have hm2 : (0 : ℝ) ≤ (m₂ : ℝ) := Nat.cast_nonneg _
      have hdiff : (m₁ : ℝ) - (m₂ : ℝ) < (n : ℝ) := by linarith
      calc
        ((m₁ : ℝ) - (m₂ : ℝ)) * Real.pi / (n : ℝ) < (n : ℝ) * Real.pi / (n : ℝ) := by gcongr
        _ = Real.pi := by field_simp [hn_ne]
    have hzero := (Real.sin_eq_zero_iff_of_lt_of_lt hlt1 hlt2).mp him
    have hm_eq : (m₁ : ℝ) = (m₂ : ℝ) := by
      have hmul := congrArg (· * (n : ℝ)) hzero
      rw [zero_mul, div_mul_cancel₀ _ hn_ne] at hmul
      have := (mul_eq_zero.mp hmul).resolve_right Real.pi_ne_zero
      linarith
    exact Fin.ext (by exact_mod_cast hm_eq)
  rw [hrange, Set.ncard_range_of_injective hφ_inj, Nat.card_fin]

lemma N_eq_zero_of_subset_closedBall {Q : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n)
    {R : ℝ} (hR : 0 ≤ R) {S : Set ℂ} (hS : S ⊆ Metric.closedBall (0 : ℂ) R)
    {θ h : ℝ} (hh : max 1 (∑ k ∈ Finset.range n, ‖Q.coeff k‖ + R + 1) ≤ |h|) :
    ({x : ℝ | Q.eval (linePt θ h x) ∈ S}).ncard = 0 := by
  set M_Q : ℝ := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  have hempty : {x : ℝ | Q.eval (linePt θ h x) ∈ S} = ∅ := by
    ext x
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    intro hxS
    have hball := hS hxS
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    let z := linePt θ h x
    have hz_ge : max 1 (M_Q + R + 1) ≤ ‖z‖ := hh.trans (linePt_norm_ge_abs_h θ h x)
    have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz_ge
    have hz_gt : M_Q + R < ‖z‖ := by linarith [(le_max_right _ _).trans hz_ge]
    have hsum : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
      have h0 := congrArg (Polynomial.eval z) hQ_monic.as_sum
      simpa [hQ_deg, Polynomial.eval_finsetSum] using h0
    have hle : ‖z‖ ^ n ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ k := by
      calc
        ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow z n).symm
        _ = ‖Q.eval z - ∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := by
              rw [hsum, add_sub_cancel_right]
        _ ≤ ‖Q.eval z‖ + ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := norm_sub_le _ _
        _ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
              gcongr; exact norm_sum_le _ _
        _ = ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ k := by
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [norm_mul, norm_pow]
    have hterm : ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ k ≤ M_Q * ‖z‖ ^ (n - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hkn) (norm_nonneg _)
    have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    have h1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
    have hpos : 0 < ‖z‖ ^ (n - 1) := by positivity
    nlinarith
  rw [hempty, Set.ncard_empty]

private lemma neg_one_zpow_eq_of_even_sub {a b : ℤ} (h : Even (a - b)) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  obtain ⟨t, ht⟩ := h
  have ha : a = b + 2 * t := by omega
  rw [ha, zpow_add₀ (by norm_num), zpow_mul]
  norm_num

lemma N_Rset_eq_of_large_h {Q : ℂ[X]} {n : ℕ} (hn : 6 ≤ n)
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n)
    {θ : ℝ} (hθ : θ ∈ U_theta n)
    {h : ℝ} (hh : max 4 (2 * (∑ k ∈ Finset.range n, ‖Q.coeff k‖) + 2) ≤ |h|) :
    ({x : ℝ | Q.eval (linePt θ h x) ∈ Rset}).ncard = n := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set M_Q : ℝ := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  have hM_nn : 0 ≤ M_Q := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hh_ne : h ≠ 0 := by
    intro h0
    have h4 : 4 ≤ |h| := (le_max_left _ _).trans hh
    rw [h0, abs_zero] at h4
    linarith
  have herr_lt : ∀ x : ℝ, ‖Q.eval (linePt θ h x) / (linePt θ h x) ^ n - 1‖ < 1 / 2 := by
    intro x
    let z := linePt θ h x
    have hz_ge : max 4 (2 * M_Q + 2) ≤ ‖z‖ := hh.trans (linePt_norm_ge_abs_h θ h x)
    have hz4 : 4 ≤ ‖z‖ := (le_max_left _ _).trans hz_ge
    have hz1 : 1 ≤ ‖z‖ := by linarith
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
    have hzn_ne : z ^ n ≠ 0 := pow_ne_zero n hz_ne
    have hsum : Q.eval z - z ^ n = ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
      have h0 := congrArg (Polynomial.eval z) hQ_monic.as_sum
      have h1 : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
        simpa [hQ_deg, Polynomial.eval_finsetSum] using h0
      rw [h1, add_sub_cancel_left]
    have hdiv_eq : Q.eval z / z ^ n - 1 = (Q.eval z - z ^ n) / z ^ n := by
      rw [sub_div, div_self hzn_ne]
    rw [hdiv_eq, norm_div, norm_pow, hsum]
    have hnum : ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ ≤ M_Q * ‖z‖ ^ (n - 1) := by
      calc
        ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖
            ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ k := by
              refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
        _ ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ (n - 1) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hkn) (norm_nonneg _)
        _ = M_Q * ‖z‖ ^ (n - 1) := (Finset.sum_mul _ _ _).symm
    have hzn_eq : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    have hzn1_pos : 0 < ‖z‖ ^ (n - 1) := by positivity
    calc
      ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ / ‖z‖ ^ n
          ≤ (M_Q * ‖z‖ ^ (n - 1)) / (‖z‖ * ‖z‖ ^ (n - 1)) := by
            gcongr
            exact hzn_eq.ge
      _ = M_Q / ‖z‖ := mul_div_mul_right _ _ hzn1_pos.ne'
      _ < 1 / 2 := by
            rw [div_lt_div_iff₀ hz_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [(le_max_right _ _).trans hz_ge]
  let k₀ : ℤ := Int.floor ((n : ℝ) * θ / Real.pi)
  have hk₀_lt1 : (k₀ : ℝ) * Real.pi < (n : ℝ) * θ := by
    have hle := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((n : ℝ) * θ / Real.pi))
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      exact hθ.2 (by rw [← heq, Real.sin_int_mul_pi])
    · exact hlt
  have hk₀_lt2 : (n : ℝ) * θ < ((k₀ : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one ((n : ℝ) * θ / Real.pi))
  have hk₀_sin : 0 < (-1 : ℝ) ^ k₀ * Real.sin ((n : ℝ) * θ) := by
    have hsin_eq : Real.sin ((n : ℝ) * θ) =
        (-1 : ℝ) ^ k₀ * Real.sin ((n : ℝ) * θ - (k₀ : ℝ) * Real.pi) := by
      have h1 := Real.sin_add_int_mul_pi ((n : ℝ) * θ - (k₀ : ℝ) * Real.pi) k₀
      rwa [sub_add_cancel] at h1
    have hsq1 : ((-1 : ℝ) ^ k₀) * ((-1 : ℝ) ^ k₀) = 1 := by
      rw [← zpow_add₀ (by norm_num)]
      have hev : Even (k₀ + k₀) := ⟨k₀, by ring⟩
      have h0 : (-1 : ℝ) ^ (k₀ + k₀) = (-1 : ℝ) ^ (0 : ℤ) :=
        neg_one_zpow_eq_of_even_sub (by simpa using hev)
      simpa using h0
    rw [hsin_eq, ← mul_assoc, hsq1, one_mul]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let m_int : ℕ → ℤ := fun j => if 0 < h then k₀ + (n : ℤ) - (j : ℤ) else k₀ - (n : ℤ) + (j : ℤ)
  let φ_int : ℕ → ℝ := fun j => (m_int j : ℝ) * Real.pi + Real.pi / 2
  let α_int : ℕ → ℝ := fun j => φ_int j / (n : ℝ) - θ
  let x_int : ℕ → ℝ := fun j => h * Real.cos (α_int j) / Real.sin (α_int j)
  have hα_range : ∀ j, 1 ≤ j → j ≤ n - 1 →
      (0 < h → α_int j ∈ Ioo 0 Real.pi) ∧ (h < 0 → α_int j ∈ Ioo (-Real.pi) 0) := by
    intro j hj1 hj2
    constructor
    · intro hpos
      have hm_eq : m_int j = k₀ + (n : ℤ) - (j : ℤ) := if_pos hpos
      have hm1 : (k₀ : ℝ) + 1 ≤ (m_int j : ℝ) := by
        rw [hm_eq]; push_cast
        have : (j : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hj2
        linarith
      have hm2 : (m_int j : ℝ) ≤ (k₀ : ℝ) + (n : ℝ) - 1 := by
        rw [hm_eq]; push_cast
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        linarith
      have hφ1 : (n : ℝ) * θ < φ_int j := by
        dsimp [φ_int]
        nlinarith [Real.pi_pos]
      have hφ2 : φ_int j < (n : ℝ) * θ + (n : ℝ) * Real.pi := by
        dsimp [φ_int]
        nlinarith [Real.pi_pos]
      constructor
      · dsimp [α_int]; rw [sub_pos, lt_div_iff₀ hn_pos]; linarith
      · dsimp [α_int]; rw [sub_lt_iff_lt_add', div_lt_iff₀ hn_pos]; linarith
    · intro hneg
      have hm_eq : m_int j = k₀ - (n : ℤ) + (j : ℤ) := if_neg (not_lt.mpr hneg.le)
      have hm1 : (k₀ : ℝ) - (n : ℝ) + 1 ≤ (m_int j : ℝ) := by
        rw [hm_eq]; push_cast
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        linarith
      have hm2 : (m_int j : ℝ) ≤ (k₀ : ℝ) - 1 := by
        rw [hm_eq]; push_cast
        have : (j : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hj2
        linarith
      have hφ1 : (n : ℝ) * θ - (n : ℝ) * Real.pi < φ_int j := by
        dsimp [φ_int]
        nlinarith [Real.pi_pos]
      have hφ2 : φ_int j < (n : ℝ) * θ := by
        dsimp [φ_int]
        nlinarith [Real.pi_pos]
      constructor
      · dsimp [α_int]; rw [lt_sub_iff_add_lt, lt_div_iff₀ hn_pos]; linarith
      · dsimp [α_int]; rw [sub_neg, div_lt_iff₀ hn_pos]; linarith
  have hsin_α_ne : ∀ j, 1 ≤ j → j ≤ n - 1 → Real.sin (α_int j) ≠ 0 := by
    intro j hj1 hj2
    rcases lt_or_gt_of_ne hh_ne with hneg | hpos
    · have ha := (hα_range j hj1 hj2).2 hneg
      exact (Real.sin_neg_of_neg_of_neg_pi_lt ha.2 ha.1).ne
    · have ha := (hα_range j hj1 hj2).1 hpos
      exact (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
  have hx_mono : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ n - 1 → x_int j₁ < x_int j₂ := by
    intro j₁ j₂ hj₁ hlt hj₂
    have hs1 := hsin_α_ne j₁ hj₁ (hlt.le.trans hj₂)
    have hs2 := hsin_α_ne j₂ (hj₁.trans hlt.le) hj₂
    have hdiff_eq : x_int j₂ - x_int j₁ =
        h * Real.sin (α_int j₁ - α_int j₂) / (Real.sin (α_int j₁) * Real.sin (α_int j₂)) := by
      dsimp [x_int]
      rw [Real.sin_sub (α_int j₁) (α_int j₂)]
      field_simp [hs1, hs2]
      all_goals ring
    rw [← sub_pos, hdiff_eq]
    rcases lt_or_gt_of_ne hh_ne with hneg | hpos
    · have ha1 := (hα_range j₁ hj₁ (hlt.le.trans hj₂)).2 hneg
      have ha2 := (hα_range j₂ (hj₁.trans hlt.le) hj₂).2 hneg
      have hs1_neg : Real.sin (α_int j₁) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt ha1.2 ha1.1
      have hs2_neg : Real.sin (α_int j₂) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt ha2.2 ha2.1
      have hm_lt : (m_int j₁ : ℝ) < (m_int j₂ : ℝ) := by
        simp only [m_int, if_neg (not_lt.mpr hneg.le)]
        push_cast
        have : (j₁ : ℝ) < (j₂ : ℝ) := by exact_mod_cast hlt
        linarith
      have hα_lt : α_int j₁ < α_int j₂ := by
        dsimp [α_int, φ_int]
        have : (m_int j₁ : ℝ) * Real.pi < (m_int j₂ : ℝ) * Real.pi := by
          gcongr
        linarith [(div_lt_div_iff_of_pos_right hn_pos).mpr (by linarith :
          (m_int j₁ : ℝ) * Real.pi + Real.pi / 2 < (m_int j₂ : ℝ) * Real.pi + Real.pi / 2)]
      have hs_diff : Real.sin (α_int j₁ - α_int j₂) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [ha1.1, ha2.2])
      have hnum : 0 < h * Real.sin (α_int j₁ - α_int j₂) := mul_pos_of_neg_of_neg hneg hs_diff
      have hden : 0 < Real.sin (α_int j₁) * Real.sin (α_int j₂) :=
        mul_pos_of_neg_of_neg hs1_neg hs2_neg
      exact div_pos hnum hden
    · have ha1 := (hα_range j₁ hj₁ (hlt.le.trans hj₂)).1 hpos
      have ha2 := (hα_range j₂ (hj₁.trans hlt.le) hj₂).1 hpos
      have hs1_pos : 0 < Real.sin (α_int j₁) := Real.sin_pos_of_pos_of_lt_pi ha1.1 ha1.2
      have hs2_pos : 0 < Real.sin (α_int j₂) := Real.sin_pos_of_pos_of_lt_pi ha2.1 ha2.2
      have hm_lt : (m_int j₂ : ℝ) < (m_int j₁ : ℝ) := by
        simp only [m_int, if_pos hpos]
        push_cast
        have : (j₁ : ℝ) < (j₂ : ℝ) := by exact_mod_cast hlt
        linarith
      have hα_lt : α_int j₂ < α_int j₁ := by
        dsimp [α_int, φ_int]
        have : (m_int j₂ : ℝ) * Real.pi < (m_int j₁ : ℝ) * Real.pi := by
          gcongr
        linarith [(div_lt_div_iff_of_pos_right hn_pos).mpr (by linarith :
          (m_int j₂ : ℝ) * Real.pi + Real.pi / 2 < (m_int j₁ : ℝ) * Real.pi + Real.pi / 2)]
      have hs_diff : 0 < Real.sin (α_int j₁ - α_int j₂) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha1.2, ha2.1])
      have hnum : 0 < h * Real.sin (α_int j₁ - α_int j₂) := mul_pos hpos hs_diff
      have hden : 0 < Real.sin (α_int j₁) * Real.sin (α_int j₂) := mul_pos hs1_pos hs2_pos
      exact div_pos hnum hden
  have hx_sign : ∀ j, 1 ≤ j → j ≤ n - 1 →
      0 < (-1 : ℝ) ^ (k₀ + (n : ℤ) + (j : ℤ)) * (Q.eval (linePt θ h (x_int j))).im := by
    intro j hj1 hj2
    let r : ℝ := h / Real.sin (α_int j)
    have hr_pos : 0 < r := by
      rcases lt_or_gt_of_ne hh_ne with hneg | hpos
      · have ha := (hα_range j hj1 hj2).2 hneg
        exact div_pos_of_neg_of_neg hneg (Real.sin_neg_of_neg_of_neg_pi_lt ha.2 ha.1)
      · have ha := (hα_range j hj1 hj2).1 hpos
        exact div_pos hpos (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2)
    have hpt : linePt θ h (x_int j) =
        (r : ℂ) * Complex.exp (((θ + α_int j : ℝ) : ℂ) * Complex.I) := by
      have h1 : (x_int j : ℂ) + (h : ℂ) * Complex.I =
          (r : ℂ) * Complex.exp ((α_int j : ℂ) * Complex.I) := by
        have hsinc : (Real.sin (α_int j) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (hsin_α_ne j hj1 hj2)
        rw [Complex.exp_ofReal_mul_I]
        dsimp [x_int, r]
        push_cast
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        field_simp [hsinc]
      dsimp [linePt]
      rw [h1, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hz_pow : (linePt θ h (x_int j)) ^ n =
        ((r ^ n : ℝ) : ℂ) * Complex.exp ((φ_int j : ℂ) * Complex.I) := by
      rw [hpt, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
      congr 2
      dsimp [α_int]
      push_cast
      have hn_c : (n : ℂ) ≠ 0 := by exact_mod_cast hn_ne
      field_simp [hn_c]
      ring
    let z := linePt θ h (x_int j)
    let ε : ℂ := Q.eval z / z ^ n - 1
    have hε : ‖ε‖ < 1 / 2 := herr_lt (x_int j)
    have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
    have hrn_ne : ((r ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
    have hzn_ne : z ^ n ≠ 0 := by
      rw [show z = linePt θ h (x_int j) from rfl, hz_pow]
      exact mul_ne_zero hrn_ne (Complex.exp_ne_zero _)
    have hQ_eq : Q.eval z / ((r ^ n : ℝ) : ℂ) =
        Complex.exp ((φ_int j : ℂ) * Complex.I) * (1 + ε) := by
      have hmul : Q.eval z = z ^ n * (1 + ε) := by
        dsimp [ε]
        rw [add_sub_cancel, mul_div_cancel₀ _ hzn_ne]
      rw [hmul, show z = linePt θ h (x_int j) from rfl, hz_pow, mul_assoc,
        mul_div_cancel_left₀ _ hrn_ne]
    have him_div : (Q.eval z).im / r ^ n =
        Real.sin (φ_int j) + (Complex.exp ((φ_int j : ℂ) * Complex.I) * ε).im := by
      have hl : (Q.eval z).im / r ^ n = (Q.eval z / ((r ^ n : ℝ) : ℂ)).im :=
        (Complex.div_ofReal_im _ _).symm
      rw [hl, hQ_eq, mul_add, mul_one, Complex.add_im]
      congr 1
      have hcast : ((φ_int j : ℝ) : ℂ) * Complex.I = (φ_int j : ℂ) * Complex.I := rfl
      rw [← hcast, Complex.exp_ofReal_mul_I_im]
    have hsin_φ : Real.sin (φ_int j) = (-1 : ℝ) ^ (k₀ + (n : ℤ) + (j : ℤ)) := by
      dsimp [φ_int]
      rw [Real.sin_add_pi_div_two, Real.cos_int_mul_pi]
      refine neg_one_zpow_eq_of_even_sub ?_
      rcases le_or_gt h 0 with hle0 | hpos0
      · simp only [m_int, if_neg (not_lt.mpr hle0)]
        exact ⟨-(n : ℤ), by ring⟩
      · simp only [m_int, if_pos hpos0]
        exact ⟨-(j : ℤ), by ring⟩
    have herr_im : |(Complex.exp ((φ_int j : ℂ) * Complex.I) * ε).im| < 1 / 2 := by
      calc
        |(Complex.exp ((φ_int j : ℂ) * Complex.I) * ε).im|
            ≤ ‖Complex.exp ((φ_int j : ℂ) * Complex.I) * ε‖ := Complex.abs_im_le_norm _
        _ = ‖Complex.exp ((φ_int j : ℂ) * Complex.I)‖ * ‖ε‖ := norm_mul _ _
        _ = 1 * ‖ε‖ := by rw [Complex.norm_exp_ofReal_mul_I]
        _ < 1 / 2 := by linarith
    have hdiv_pos : 0 < (-1 : ℝ) ^ (k₀ + (n : ℤ) + (j : ℤ)) * ((Q.eval z).im / r ^ n) := by
      rw [him_div, hsin_φ]
      have hsq1 : (-1 : ℝ) ^ (k₀ + (n : ℤ) + (j : ℤ)) *
          (-1 : ℝ) ^ (k₀ + (n : ℤ) + (j : ℤ)) = 1 := by
        rw [← zpow_add₀ (by norm_num)]
        rw [← two_mul, zpow_mul]
        norm_num
      rw [mul_add, hsq1]
      have habs_m : |(-1 : ℝ) ^ (k₀ + (n : ℤ) + (j : ℤ)) *
          (Complex.exp ((φ_int j : ℂ) * Complex.I) * ε).im| < 1 / 2 := by
        rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
        exact herr_im
      linarith [(neg_le_abs _).trans habs_m.le]
    have hmul_pos := mul_pos hdiv_pos hrn_pos
    simpa [mul_assoc, div_mul_cancel₀ _ hrn_pos.ne'] using hmul_pos
  obtain ⟨hq_deg, hq_coeff⟩ := Q_rot_natDegree_and_coeff hQ_monic hQ_deg θ h
  let v := vPoly (Q_rot Q θ h) n
  have hv_eval : ∀ x : ℝ, v.eval x = (Q.eval (linePt θ h x)).im := fun x => by
    rw [vPoly_eval hq_deg x, eval_Q_rot]
  have hv_coeff_n : v.coeff n = Real.sin ((n : ℝ) * θ) := by
    rw [vPoly_coeff, if_pos (Nat.lt_succ_self n), hq_coeff, Complex.exp_ofReal_mul_I_im]
  let B_v : ℝ := ∑ k ∈ Finset.range n, |v.coeff k|
  have hBv_nn : 0 ≤ B_v := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1_mem : 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hIcc_ne : (Finset.Icc 1 (n - 1)).Nonempty := ⟨1, h1_mem⟩
  let X_max : ℝ := (Finset.Icc 1 (n - 1)).sup' hIcc_ne (fun j => |x_int j|)
  have hX_max_nn : 0 ≤ X_max :=
    (abs_nonneg (x_int 1)).trans (Finset.le_sup' (fun j => |x_int j|) h1_mem)
  let R : ℝ := max 1 (max (X_max + 1) ((B_v + 1) / |Real.sin ((n : ℝ) * θ)| + 1))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRX : X_max < R := by
    linarith [le_max_left (X_max + 1) ((B_v + 1) / |Real.sin ((n : ℝ) * θ)| + 1),
      le_max_right (1 : ℝ) (max (X_max + 1) ((B_v + 1) / |Real.sin ((n : ℝ) * θ)| + 1))]
  have hRB : (B_v + 1) / |Real.sin ((n : ℝ) * θ)| < R := by
    linarith [le_max_right (X_max + 1) ((B_v + 1) / |Real.sin ((n : ℝ) * θ)| + 1),
      le_max_right (1 : ℝ) (max (X_max + 1) ((B_v + 1) / |Real.sin ((n : ℝ) * θ)| + 1))]
  have hsin_abs_pos : 0 < |Real.sin ((n : ℝ) * θ)| := abs_pos.mpr hθ.2
  have hv_tail : ∀ x : ℝ, 1 ≤ |x| →
      |v.eval x - Real.sin ((n : ℝ) * θ) * x ^ n| ≤ B_v * |x| ^ (n - 1) := by
    intro x hx1
    have hv_sum : v.eval x = Real.sin ((n : ℝ) * θ) * x ^ n +
        ∑ k ∈ Finset.range n, v.coeff k * x ^ k := by
      have h0 : v = ∑ k ∈ Finset.range (n + 1), C (v.coeff k) * X ^ k := by
        conv_lhs => dsimp [v, vPoly]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [vPoly_coeff, if_pos (Finset.mem_range.mp hk)]
      have h1 := congrArg (Polynomial.eval x) h0
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_range_succ] at h1
      rw [hv_coeff_n] at h1
      linarith
    rw [hv_sum, add_sub_cancel_left]
    calc
      |∑ k ∈ Finset.range n, v.coeff k * x ^ k|
          ≤ ∑ k ∈ Finset.range n, |v.coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range n, |v.coeff k| * |x| ^ k := by
            refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow]
      _ ≤ ∑ k ∈ Finset.range n, |v.coeff k| * |x| ^ (n - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hkn) (abs_nonneg _)
      _ = B_v * |x| ^ (n - 1) := (Finset.sum_mul _ _ _).symm
  have hRn_eq : R ^ n = R * R ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  have hRn1_pos : 0 < R ^ (n - 1) := by positivity
  have hBv_lt : B_v * R ^ (n - 1) < |Real.sin ((n : ℝ) * θ)| * R ^ n := by
    have hmul : B_v + 1 < |Real.sin ((n : ℝ) * θ)| * R := by
      rwa [div_lt_iff₀ hsin_abs_pos, mul_comm] at hRB
    rw [hRn_eq]
    nlinarith
  have hv_R_pos : 0 < (-1 : ℝ) ^ k₀ * v.eval R := by
    have hR_abs : |R| = R := abs_of_nonneg (by linarith [hR1])
    have htail := hv_tail R (by rw [hR_abs]; exact hR1)
    rw [hR_abs] at htail
    have herr : |v.eval R - Real.sin ((n : ℝ) * θ) * R ^ n| <
        |Real.sin ((n : ℝ) * θ)| * R ^ n := htail.trans_lt hBv_lt
    have hprod_pos : 0 < Real.sin ((n : ℝ) * θ) * v.eval R := by
      have h1 : Real.sin ((n : ℝ) * θ) * v.eval R =
          Real.sin ((n : ℝ) * θ) ^ 2 * R ^ n +
            Real.sin ((n : ℝ) * θ) * (v.eval R - Real.sin ((n : ℝ) * θ) * R ^ n) := by ring
      have h2 : |Real.sin ((n : ℝ) * θ) * (v.eval R - Real.sin ((n : ℝ) * θ) * R ^ n)| <
          Real.sin ((n : ℝ) * θ) ^ 2 * R ^ n := by
        rw [abs_mul]
        calc
          |Real.sin ((n : ℝ) * θ)| * |v.eval R - Real.sin ((n : ℝ) * θ) * R ^ n|
              < |Real.sin ((n : ℝ) * θ)| * (|Real.sin ((n : ℝ) * θ)| * R ^ n) := by gcongr
          _ = Real.sin ((n : ℝ) * θ) ^ 2 * R ^ n := by rw [← mul_assoc, ← sq, sq_abs]
      linarith [neg_lt_of_abs_lt h2]
    have hmul : 0 < ((-1 : ℝ) ^ k₀ * Real.sin ((n : ℝ) * θ)) * (Real.sin ((n : ℝ) * θ) * v.eval R) :=
      mul_pos hk₀_sin hprod_pos
    have hsq_pos : 0 < Real.sin ((n : ℝ) * θ) ^ 2 := sq_pos_of_ne_zero hθ.2
    have hEq : ((-1 : ℝ) * Real.sin ((n : ℝ) * θ)) = 0 ∨ True := Or.inr trivial
    have hEq' : ((-1 : ℝ) ^ k₀ * Real.sin ((n : ℝ) * θ)) * (Real.sin ((n : ℝ) * θ) * v.eval R) =
        ((-1 : ℝ) ^ k₀ * v.eval R) * Real.sin ((n : ℝ) * θ) ^ 2 := by ring
    rw [hEq'] at hmul
    exact (mul_pos_iff_of_pos_right hsq_pos).mp hmul
  have hv_negR_pos : 0 < (-1 : ℝ) ^ (k₀ + (n : ℤ)) * v.eval (-R) := by
    have hR_abs : |R| = R := abs_of_nonneg (by linarith [hR1])
    have htail := hv_tail (-R) (by rw [abs_neg, hR_abs]; exact hR1)
    rw [abs_neg, hR_abs] at htail
    have hnegR : (-R) ^ n = (-1 : ℝ) ^ n * R ^ n := by rw [neg_eq_neg_one_mul, mul_pow]
    rw [hnegR] at htail
    have herr : |v.eval (-R) - (Real.sin ((n : ℝ) * θ) * (-1 : ℝ) ^ n) * R ^ n| <
        |Real.sin ((n : ℝ) * θ) * (-1 : ℝ) ^ n| * R ^ n := by
      have hle' : |v.eval (-R) - (Real.sin ((n : ℝ) * θ) * (-1 : ℝ) ^ n) * R ^ n| ≤
          B_v * R ^ (n - 1) := by
        simpa [mul_assoc] using htail
      have habs_eq : |Real.sin ((n : ℝ) * θ) * (-1 : ℝ) ^ n| = |Real.sin ((n : ℝ) * θ)| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      rw [habs_eq]
      exact hle'.trans_lt hBv_lt
    let a : ℝ := Real.sin ((n : ℝ) * θ) * (-1 : ℝ) ^ n
    have ha_ne : a ≠ 0 := mul_ne_zero hθ.2 (pow_ne_zero n (by norm_num))
    have hprod_pos : 0 < a * v.eval (-R) := by
      have h1 : a * v.eval (-R) = a ^ 2 * R ^ n + a * (v.eval (-R) - a * R ^ n) := by ring
      have h2 : |a * (v.eval (-R) - a * R ^ n)| < a ^ 2 * R ^ n := by
        rw [abs_mul]
        calc
          |a| * |v.eval (-R) - a * R ^ n| < |a| * (|a| * R ^ n) :=
            mul_lt_mul_of_pos_left herr (abs_pos.mpr ha_ne)
          _ = a ^ 2 * R ^ n := by rw [← mul_assoc, ← sq, sq_abs]
      linarith [neg_lt_of_abs_lt h2]
    have hk₀n : 0 < (-1 : ℝ) ^ (k₀ + (n : ℤ)) * a := by
      have h1 : (-1 : ℝ) ^ (k₀ + (n : ℤ)) * a =
          ((-1 : ℝ) ^ k₀ * Real.sin ((n : ℝ) * θ)) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) := by
        dsimp [a]
        rw [zpow_add₀ (by norm_num), zpow_natCast]
        ring
      have h2 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = (1 : ℝ) := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [h1, h2, mul_one]
      exact hk₀_sin
    have hmul := mul_pos hk₀n hprod_pos
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha_ne
    have hEq : ((-1 : ℝ) ^ (k₀ + (n : ℤ)) * a) * (a * v.eval (-R)) =
        ((-1 : ℝ) ^ (k₀ + (n : ℤ)) * v.eval (-R)) * a ^ 2 := by ring
    rw [hEq] at hmul
    exact (mul_pos_iff_of_pos_right ha2).mp hmul
  let pts : Fin (n + 1) → ℝ := fun i =>
    if (i : ℕ) = 0 then -R else if (i : ℕ) = n then R else x_int (i : ℕ)
  have hpts_mono : StrictMono pts := by
    intro i j hij
    have hi_le : (i : ℕ) < n := by omega
    rcases eq_or_lt_of_le (Nat.zero_le (i : ℕ)) with hi0 | hipos
    · have hi0' : (i : ℕ) = 0 := hi0.symm
      have hj0 : (j : ℕ) ≠ 0 := by omega
      dsimp [pts]
      rw [if_pos hi0', if_neg hj0]
      split_ifs with hjn
      · linarith
      · have hj_mem : (j : ℕ) ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hx_le : |x_int (j : ℕ)| ≤ X_max := Finset.le_sup' (fun k => |x_int k|) hj_mem
        linarith [(neg_le_abs (x_int (j : ℕ))).trans hx_le]
    · have hi_ne0 : (i : ℕ) ≠ 0 := hipos.ne'
      have hi_nen : (i : ℕ) ≠ n := hi_le.ne
      have hj_ne0 : (j : ℕ) ≠ 0 := by omega
      dsimp [pts]
      rw [if_neg hi_ne0, if_neg hi_nen, if_neg hj_ne0]
      split_ifs with hjn
      · have hi_mem : (i : ℕ) ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hx_le : |x_int (i : ℕ)| ≤ X_max := Finset.le_sup' (fun k => |x_int k|) hi_mem
        linarith [(le_abs_self (x_int (i : ℕ))).trans hx_le]
      · exact hx_mono (i : ℕ) (j : ℕ) (by omega) hij (by omega)
  have hpts_sign : ∀ i : Fin (n + 1),
      0 < (-1 : ℝ) ^ (k₀ + (n : ℤ) + (i : ℤ)) * v.eval (pts i) := by
    intro i
    rcases eq_or_lt_of_le (Nat.zero_le (i : ℕ)) with hi0 | hipos
    · have hi0' : (i : ℕ) = 0 := hi0.symm
      dsimp [pts]
      rw [if_pos hi0', hi0']
      simpa using hv_negR_pos
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.isLt) with hin | hilt
      · dsimp [pts]
        rw [if_neg hipos.ne', if_pos hin, hin]
        have hpow : (-1 : ℝ) ^ (k₀ + (n : ℤ) + (n : ℤ)) = (-1 : ℝ) ^ k₀ :=
          neg_one_zpow_eq_of_even_sub ⟨(n : ℤ), by ring⟩
        rwa [hpow]
      · dsimp [pts]
        rw [if_neg hipos.ne', if_neg hilt.ne]
        rw [hv_eval]
        exact hx_sign (i : ℕ) (by omega) (by omega)
  have hex_root : ∀ i : Fin n,
      ∃ r ∈ Ioo (pts i.castSucc) (pts i.succ), v.eval r = 0 := by
    intro i
    have hab : pts i.castSucc ≤ pts i.succ := (hpts_mono (Fin.castSucc_lt_succ (i := i))).le
    have hcont : ContinuousOn (fun x => v.eval x) (Icc (pts i.castSucc) (pts i.succ)) :=
      v.continuous.continuousOn
    have hs1 := hpts_sign i.castSucc
    have hs2 := hpts_sign i.succ
    have hneg_pow : (-1 : ℝ) ^ (k₀ + (n : ℤ) + ((i.succ : ℕ) : ℤ)) =
        -((-1 : ℝ) ^ (k₀ + (n : ℤ) + ((i.castSucc : ℕ) : ℤ))) := by
      have hcoe : ((i.succ : ℕ) : ℤ) = ((i.castSucc : ℕ) : ℤ) + 1 := by
        simp [Fin.val_succ, Fin.val_castSucc]
      rw [hcoe, ← add_assoc, zpow_add₀ (by norm_num), zpow_one]
      ring
    rw [hneg_pow, neg_mul, neg_pos] at hs2
    rcases lt_or_gt_of_ne (show (-1 : ℝ) ^ (k₀ + (n : ℤ) + ((i.castSucc : ℕ) : ℤ)) ≠ 0 by
        exact zpow_ne_zero _ (by norm_num)) with hsgn | hsgn
    · have ha : v.eval (pts i.castSucc) < 0 := by nlinarith
      have hb : 0 < v.eval (pts i.succ) := by nlinarith
      exact intermediate_value_Ioo hab hcont ⟨ha, hb⟩
    · have ha : 0 < v.eval (pts i.castSucc) := by nlinarith
      have hb : v.eval (pts i.succ) < 0 := by nlinarith
      exact intermediate_value_Ioo' hab hcont ⟨hb, ha⟩
  let roots_fn : Fin n → ℝ := fun i => Classical.choose (hex_root i)
  have hroots_spec : ∀ i : Fin n,
      roots_fn i ∈ Ioo (pts i.castSucc) (pts i.succ) ∧ v.eval (roots_fn i) = 0 := fun i =>
    Classical.choose_spec (hex_root i)
  have hroots_inj : Function.Injective roots_fn := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : i.succ ≤ j.castSucc :=
        Fin.le_def.mpr (by simp [Fin.val_succ, Fin.val_castSucc]; omega)
      have h1 : roots_fn i < pts i.succ := (hroots_spec i).1.2
      have h2 : pts i.succ ≤ pts j.castSucc := hpts_mono.monotone hle
      have h3 : pts j.castSucc < roots_fn j := (hroots_spec j).1.1
      linarith
    · have hle : j.succ ≤ i.castSucc :=
        Fin.le_def.mpr (by simp [Fin.val_succ, Fin.val_castSucc]; omega)
      have h1 : roots_fn j < pts j.succ := (hroots_spec j).1.2
      have h2 : pts j.succ ≤ pts i.castSucc := hpts_mono.monotone hle
      have h3 : pts i.castSucc < roots_fn i := (hroots_spec i).1.1
      linarith
  have hfin_le := N_Rset_finite_and_le hn1 hQ_monic hQ_deg hθ h
  have hge : n ≤ {x : ℝ | Q.eval (linePt θ h x) ∈ Rset}.ncard := by
    have hmem : ∀ i ∈ (Set.univ : Set (Fin n)),
        roots_fn i ∈ {x : ℝ | Q.eval (linePt θ h x) ∈ Rset} := by
      intro i _
      show (Q.eval (linePt θ h (roots_fn i))).im = 0
      rw [← hv_eval]
      exact (hroots_spec i).2
    have hnc := Set.ncard_le_ncard_of_injOn roots_fn hmem (fun a _ b _ hab => hroots_inj hab)
      hfin_le.1
    simpa [Set.ncard_univ, Nat.card_fin] using hnc
  exact le_antisymm hfin_le.2 hge

end PolynomialRootsAndBounds

section CroftonLinearity

noncomputable def D_fn (g : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h

def DIntegrable (n : ℕ) (g : ℝ → ℝ → ℝ) : Prop :=
  (∀ θ ∈ U_theta n, Integrable (g θ)) ∧
    IntegrableOn (fun θ => ∫ h : ℝ, g θ h) (Ioo (0 : ℝ) Real.pi)

lemma DIntegrable.add {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hf : DIntegrable n f) (hg : DIntegrable n g) :
    DIntegrable n (fun θ h => f θ h + g θ h) := by
  refine ⟨fun θ hθ => (hf.1 θ hθ).add (hg.1 θ hθ), ?_⟩
  have hae : (fun θ => ∫ h : ℝ, f θ h + g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => (∫ h : ℝ, f θ h) + (∫ h : ℝ, g θ h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    exact integral_add (hf.1 θ hθ) (hg.1 θ hθ)
  exact (hf.2.add hg.2).congr_fun_ae hae.symm

lemma DIntegrable.sub {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hf : DIntegrable n f) (hg : DIntegrable n g) :
    DIntegrable n (fun θ h => f θ h - g θ h) := by
  refine ⟨fun θ hθ => (hf.1 θ hθ).sub (hg.1 θ hθ), ?_⟩
  have hae : (fun θ => ∫ h : ℝ, f θ h - g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => (∫ h : ℝ, f θ h) - (∫ h : ℝ, g θ h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    exact integral_sub (hf.1 θ hθ) (hg.1 θ hθ)
  exact (hf.2.sub hg.2).congr_fun_ae hae.symm

lemma D_fn_add {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hf : DIntegrable n f) (hg : DIntegrable n g) :
    D_fn (fun θ h => f θ h + g θ h) = D_fn f + D_fn g := by
  dsimp [D_fn]
  have hae : (fun θ => ∫ h : ℝ, f θ h + g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => (∫ h : ℝ, f θ h) + (∫ h : ℝ, g θ h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    exact integral_add (hf.1 θ hθ) (hg.1 θ hθ)
  rw [integral_congr_ae hae, integral_add hf.2 hg.2]
  ring

lemma D_fn_sub {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hf : DIntegrable n f) (hg : DIntegrable n g) :
    D_fn (fun θ h => f θ h - g θ h) = D_fn f - D_fn g := by
  dsimp [D_fn]
  have hae : (fun θ => ∫ h : ℝ, f θ h - g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => (∫ h : ℝ, f θ h) - (∫ h : ℝ, g θ h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    exact integral_sub (hf.1 θ hθ) (hg.1 θ hθ)
  rw [integral_congr_ae hae, integral_sub hf.2 hg.2]
  ring

lemma D_fn_congr_ae {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hfg : ∀ θ ∈ U_theta n, f θ =ᵐ[volume] g θ) :
    D_fn f = D_fn g := by
  dsimp [D_fn]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_U_theta hn] with θ hθ
  exact integral_congr_ae (hfg θ hθ)

open Classical in
lemma dIntegrable_of_bound_support_meas {n : ℕ} (hn : 0 < n) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) {g : ℝ → ℝ → ℝ}
    (hmeas : StronglyMeasurable (fun p : ℝ × ℝ => if p.1 ∈ U_theta n then g p.1 p.2 else 0))
    (hbdd : ∀ θ ∈ U_theta n, ∀ h : ℝ, ‖g θ h‖ ≤ C)
    (hsupp : ∀ θ ∈ U_theta n, ∀ h : ℝ, H < |h| → g θ h = 0) :
    DIntegrable n g := by
  classical
  let Φ : ℝ × ℝ → ℝ := fun p => if p.1 ∈ U_theta n then g p.1 p.2 else 0
  let bd : ℝ → ℝ := (Icc (-H) H).indicator (fun _ => C)
  have hbd_int : Integrable bd := by
    have hci : IntegrableOn (fun _ : ℝ => C) (Icc (-H) H) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    exact hci.integrable_indicator measurableSet_Icc
  have hslice_int : ∀ θ ∈ U_theta n, Integrable (g θ) := by
    intro θ hθ
    have hsm : StronglyMeasurable (g θ) := by
      have heq : g θ = fun h => Φ (θ, h) := by
        ext h; dsimp [Φ]; rw [if_pos hθ]
      rw [heq]
      exact hmeas.comp_measurable measurable_prodMk_left
    refine hbd_int.mono' hsm.aestronglyMeasurable (Eventually.of_forall fun h => ?_)
    by_cases hmem : h ∈ Icc (-H) H
    · dsimp [bd]
      rw [indicator_of_mem hmem]
      exact hbdd θ hθ h
    · have hgt : H < |h| := by
        by_contra hle
        push Not at hle
        exact hmem (abs_le.mp hle)
      dsimp [bd]
      rw [indicator_of_notMem hmem, hsupp θ hθ h hgt, abs_zero]
  refine ⟨hslice_int, ?_⟩
  have houter_sm : StronglyMeasurable (fun θ => ∫ h : ℝ, Φ (θ, h)) :=
    hmeas.integral_prod_right'
  have houter_ae : (fun θ => ∫ h : ℝ, g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => ∫ h : ℝ, Φ (θ, h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    congr 1
    ext h
    dsimp [Φ]
    rw [if_pos hθ]
  have houter_aesm : AEStronglyMeasurable (fun θ => ∫ h : ℝ, g θ h)
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
    houter_sm.aestronglyMeasurable.congr houter_ae.symm
  let B : ℝ := ∫ h : ℝ, bd h
  have houter_bd : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
      ‖∫ h : ℝ, g θ h‖ ≤ B := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    refine norm_integral_le_of_norm_le hbd_int (Eventually.of_forall fun h => ?_)
    by_cases hmem : h ∈ Icc (-H) H
    · dsimp [bd]
      rw [indicator_of_mem hmem]
      exact hbdd θ hθ h
    · have hgt : H < |h| := by
        by_contra hle
        push Not at hle
        exact hmem (abs_le.mp hle)
      dsimp [bd]
      rw [indicator_of_notMem hmem, hsupp θ hθ h hgt, abs_zero]
  have hIoo_lt : volume (Ioo (0 : ℝ) Real.pi) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  exact ⟨houter_aesm, HasFiniteIntegral.restrict_of_bounded B hIoo_lt houter_bd⟩

lemma solution_aux : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  classical
  intro n hn τ F P hτ _ hFm hFd _ _ _ hflow
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hP1 := hflow 1 ⟨zero_le_one, le_rfl⟩
  have hP1m : (P 1).Monic := hP1.1
  have hP1d : (P 1).natDegree = n := hP1.2.1
  have hXm : (X ^ n : ℂ[X]).Monic := monic_X_pow n
  have hXd : (X ^ n : ℂ[X]).natDegree = n := natDegree_X_pow n
  let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h =>
    (({x : ℝ | Q.eval (linePt θ h x) ∈ S}).ncard : ℝ)
  let M_F : ℝ := ∑ k ∈ Finset.range n, ‖F.coeff k‖
  let M_P1 : ℝ := ∑ k ∈ Finset.range n, ‖(P 1).coeff k‖
  let M_Xn : ℝ := ∑ k ∈ Finset.range n, ‖(X ^ n : ℂ[X]).coeff k‖
  let M_max : ℝ := max M_Xn (max M_F M_P1)
  let R_max : ℝ := max 3 (1 / τ)
  let H_cut : ℝ := max 4 (2 * M_max + 2) + R_max + 1
  have hM_nn : 0 ≤ M_max := by
    have : 0 ≤ M_Xn := Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact this.trans (le_max_left _ _)
  have hR_nn : 0 ≤ R_max := by positivity
  have hH_nn : 0 ≤ H_cut := by positivity
  have hC_nn : (0 : ℝ) ≤ (2 * n : ℕ) := Nat.cast_nonneg _
  have hU_meas : MeasurableSet (U_theta n) := U_theta_measurableSet n
  -- Generic DIntegrable builder for any Q ∈ {X^n, F, P 1} and any S ∈ {Ib, Jr, Rset, Mb '' ...}
  have hN_meas_Rsub : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n →
      ∀ S : Set ℂ, S ⊆ Rset →
      (∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ S = ⋃ k, K k) →
      StronglyMeasurable (fun p : ℝ × ℝ => if p.1 ∈ U_theta n then N Q S p.1 p.2 else 0) := by
    intro Q hQm hQd S hSR hS_closed
    have hcont : Continuous (Function.uncurry fun p : ℝ × ℝ => fun x : ℝ => Q.eval (linePt p.1 p.2 x)) :=
      Q.continuous.comp continuous_linePt
    refine stronglyMeasurable_ncard_indicator_of_sigmaClosed hU_meas (M := 2 * n) hcont hS_closed ?_ ?_
    · intro θ hθ h
      exact (N_Rset_finite_and_le hn1 hQm hQd hθ h).1.subset fun x hx => hSR hx
    · intro θ hθ h
      have hfin := N_Rset_finite_and_le hn1 hQm hQd hθ h
      calc
        {x : ℝ | Q.eval (linePt θ h x) ∈ S}.ncard
            ≤ {x : ℝ | Q.eval (linePt θ h x) ∈ Rset}.ncard :=
              Set.ncard_le_ncard (t := {x : ℝ | Q.eval (linePt θ h x) ∈ Rset})
                (fun _ hx => hSR hx) hfin.1
        _ ≤ n := hfin.2
        _ ≤ 2 * n := Nat.le_mul_of_pos_left n (by norm_num)
  have hN_meas_Mbsub : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n →
      ∀ S : Set ℂ, S ⊆ Mb τ '' Rset →
      (∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ S = ⋃ k, K k) →
      StronglyMeasurable (fun p : ℝ × ℝ => if p.1 ∈ U_theta n then N Q S p.1 p.2 else 0) := by
    intro Q hQm hQd S hSR hS_closed
    have hcont : Continuous (Function.uncurry fun p : ℝ × ℝ => fun x : ℝ => Q.eval (linePt p.1 p.2 x)) :=
      Q.continuous.comp continuous_linePt
    refine stronglyMeasurable_ncard_indicator_of_sigmaClosed hU_meas (M := 2 * n) hcont hS_closed ?_ ?_
    · intro θ _ h
      exact (N_Mb_Rset_finite_and_le hτ hn1 hQm hQd θ h).1.subset fun x hx => hSR hx
    · intro θ _ h
      have hfin := N_Mb_Rset_finite_and_le hτ hn1 hQm hQd θ h
      calc
        {x : ℝ | Q.eval (linePt θ h x) ∈ S}.ncard
            ≤ {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}.ncard :=
              Set.ncard_le_ncard (t := {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset})
                (fun _ hx => hSR hx) hfin.1
        _ ≤ 2 * n := hfin.2
  have hN_bdd_Rsub : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n →
      ∀ S : Set ℂ, S ⊆ Rset → ∀ θ ∈ U_theta n, ∀ h : ℝ, ‖N Q S θ h‖ ≤ (2 * n : ℕ) := by
    intro Q hQm hQd S hSR θ hθ h
    have hfin := N_Rset_finite_and_le hn1 hQm hQd hθ h
    have hle : {x : ℝ | Q.eval (linePt θ h x) ∈ S}.ncard ≤ 2 * n :=
      (Set.ncard_le_ncard (t := {x : ℝ | Q.eval (linePt θ h x) ∈ Rset})
        (fun _ hx => hSR hx) hfin.1).trans (hfin.2.trans (Nat.le_mul_of_pos_left n (by norm_num)))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hle
  have hN_bdd_Mbsub : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n →
      ∀ S : Set ℂ, S ⊆ Mb τ '' Rset → ∀ θ ∈ U_theta n, ∀ h : ℝ,
      ‖N Q S θ h‖ ≤ (2 * n : ℕ) := by
    intro Q hQm hQd S hSR θ _ h
    have hfin := N_Mb_Rset_finite_and_le hτ hn1 hQm hQd θ h
    have hle : {x : ℝ | Q.eval (linePt θ h x) ∈ S}.ncard ≤ 2 * n :=
      (Set.ncard_le_ncard (t := {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset})
        (fun _ hx => hSR hx) hfin.1).trans hfin.2
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hle
  -- Tail vanishing / equality to n for H_cut < |h|
  have h_large_MQ : ∀ (Q : ℂ[X]),
      ∑ k ∈ Finset.range n, ‖Q.coeff k‖ ≤ M_max →
      ∀ h : ℝ, H_cut < |h| →
      max 4 (2 * (∑ k ∈ Finset.range n, ‖Q.coeff k‖) + 2) ≤ |h| ∧
      max 1 (∑ k ∈ Finset.range n, ‖Q.coeff k‖ + 3 + 1) ≤ |h| ∧
      max 1 (∑ k ∈ Finset.range n, ‖Q.coeff k‖ + (1 / τ) + 1) ≤ |h| := by
    intro Q hQM h hh
    have h4 : 4 ≤ |h| := by
      have : 4 ≤ max 4 (2 * M_max + 2) := le_max_left _ _
      linarith
    have h2M : 2 * (∑ k ∈ Finset.range n, ‖Q.coeff k‖) + 2 ≤ |h| := by
      have : 2 * M_max + 2 ≤ max 4 (2 * M_max + 2) := le_max_right _ _
      linarith
    have hR3 : 3 ≤ R_max := le_max_left _ _
    have hRtau : 1 / τ ≤ R_max := le_max_right _ _
    have h1 : 1 ≤ |h| := by linarith
    have hM_le : M_max ≤ max 4 (2 * M_max + 2) :=
      (show M_max ≤ 2 * M_max + 2 by linarith).trans (le_max_right _ _)
    have hH_ge : M_max + R_max + 1 ≤ |h| := by
      dsimp [H_cut] at hh
      linarith
    refine ⟨max_le h4 h2M, max_le h1 (by linarith), max_le h1 (by linarith)⟩
  have hMQ_Xn : ∑ k ∈ Finset.range n, ‖(X ^ n : ℂ[X]).coeff k‖ ≤ M_max := le_max_left _ _
  have hMQ_F : ∑ k ∈ Finset.range n, ‖F.coeff k‖ ≤ M_max :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hMQ_P1 : ∑ k ∈ Finset.range n, ‖(P 1).coeff k‖ ≤ M_max :=
    (le_max_right _ _).trans (le_max_right _ _)
  -- Helper for DIntegrable of N Q S for bounded S ⊆ Ib or S ⊆ Mb '' Rset
  have hDI_Ib : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n →
      ∑ k ∈ Finset.range n, ‖Q.coeff k‖ ≤ M_max →
      DIntegrable n (N Q Ib) := by
    intro Q hQm hQd hQM
    refine dIntegrable_of_bound_support_meas hn0 hC_nn hH_nn
      (hN_meas_Rsub Q hQm hQd Ib (fun _ hw => hw.1) sigmaClosed_Ib)
      (hN_bdd_Rsub Q hQm hQd Ib (fun _ hw => hw.1))
      fun θ _ h hh => ?_
    dsimp [N]
    exact_mod_cast N_eq_zero_of_subset_closedBall hn1 hQm hQd (by norm_num) Ib_subset_closedBall
      (h_large_MQ Q hQM h hh).2.1
  have hDI_Mb : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n →
      ∑ k ∈ Finset.range n, ‖Q.coeff k‖ ≤ M_max →
      ∀ S : Set ℂ, S ⊆ Mb τ '' Rset →
      (∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ S = ⋃ k, K k) →
      DIntegrable n (N Q S) := by
    intro Q hQm hQd hQM S hSR hS_closed
    refine dIntegrable_of_bound_support_meas hn0 hC_nn hH_nn
      (hN_meas_Mbsub Q hQm hQd S hSR hS_closed)
      (hN_bdd_Mbsub Q hQm hQd S hSR)
      fun θ _ h hh => ?_
    have hsub : S ⊆ Metric.closedBall (0 : ℂ) (1 / τ) := fun w hw => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_mem_Mb_image_Rset hτ (hSR hw)
    dsimp [N]
    exact_mod_cast N_eq_zero_of_subset_closedBall hn1 hQm hQd (by positivity) hsub
      (h_large_MQ Q hQM h hh).2.2
  -- Helper for DIntegrable of (fun θ h => (n : ℝ) - N Q S θ h) for S = Rset or S = Jr
  have hDI_sub_Rset : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n →
      ∑ k ∈ Finset.range n, ‖Q.coeff k‖ ≤ M_max →
      DIntegrable n (fun θ h => (n : ℝ) - N Q Rset θ h) := by
    intro Q hQm hQd hQM
    refine dIntegrable_of_bound_support_meas hn0 hC_nn hH_nn ?_ ?_ ?_
    · have hconst : StronglyMeasurable (fun p : ℝ × ℝ => if p.1 ∈ U_theta n then (n : ℝ) else 0) :=
        ((measurable_const.indicator hU_meas).comp measurable_fst).stronglyMeasurable
      have hdiff := hconst.sub (hN_meas_Rsub Q hQm hQd Rset (fun _ hw => hw) sigmaClosed_Rset)
      convert hdiff using 1
      ext p
      by_cases hp : p.1 ∈ U_theta n <;> simp [hp]
    · intro θ hθ h
      have h1 : ‖N Q Rset θ h‖ ≤ (2 * n : ℕ) := hN_bdd_Rsub Q hQm hQd Rset (fun _ hw => hw) θ hθ h
      have h0 : 0 ≤ N Q Rset θ h := Nat.cast_nonneg _
      have hle_n : N Q Rset θ h ≤ n := by
        have hfin := N_Rset_finite_and_le hn1 hQm hQd hθ h
        dsimp [N]
        exact_mod_cast hfin.2
      have habs : |(n : ℝ) - N Q Rset θ h| ≤ (2 * n : ℕ) := by
        rw [abs_le]
        constructor
        · linarith
        · push_cast; linarith
      simpa [Real.norm_eq_abs] using habs
    · intro θ hθ h hh
      have heq := N_Rset_eq_of_large_h hn hQm hQd hθ (h_large_MQ Q hQM h hh).1
      dsimp [N]
      rw [heq, sub_self]
  -- Splitting identity N Q Rset = N Q Ib + N Q Jr for θ ∈ U_theta n
  have hN_split_Rset : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n →
      ∀ θ ∈ U_theta n, ∀ h : ℝ, N Q Rset θ h = N Q Ib θ h + N Q Jr θ h := by
    intro Q hQm hQd θ hθ h
    have hfin := (N_Rset_finite_and_le hn1 hQm hQd hθ h).1
    have hfin_I : {x : ℝ | Q.eval (linePt θ h x) ∈ Ib}.Finite := hfin.subset fun x hx => hx.1
    have hfin_J : {x : ℝ | Q.eval (linePt θ h x) ∈ Jr}.Finite := hfin.subset fun x hx => hx.1
    have hdisj : Disjoint {x : ℝ | Q.eval (linePt θ h x) ∈ Ib}
        {x : ℝ | Q.eval (linePt θ h x) ∈ Jr} := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp disjoint_Ib_Jr hx1 hx2
    have hunion : {x : ℝ | Q.eval (linePt θ h x) ∈ Rset} =
        {x : ℝ | Q.eval (linePt θ h x) ∈ Ib} ∪ {x : ℝ | Q.eval (linePt θ h x) ∈ Jr} := by
      ext x
      simp only [mem_setOf_eq, mem_union]
      rw [Rset_eq_union]
      rfl
    dsimp [N]
    rw [hunion, Set.ncard_union_eq hdisj hfin_I hfin_J, Nat.cast_add]
  have hN_split_Mb : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n →
      ∀ θ h : ℝ, N Q (Mb τ '' Rset) θ h = N Q (Mb τ '' Ib) θ h + N Q (Mb τ '' Jr) θ h := by
    intro Q hQm hQd θ h
    have hfin := (N_Mb_Rset_finite_and_le hτ hn1 hQm hQd θ h).1
    have hfin_I : {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Ib}.Finite :=
      hfin.subset fun x ⟨w, hw, hwe⟩ => ⟨w, hw.1, hwe⟩
    have hfin_J : {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Jr}.Finite :=
      hfin.subset fun x ⟨w, hw, hwe⟩ => ⟨w, hw.1, hwe⟩
    have hdisj : Disjoint {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Ib}
        {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Jr} := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp (disjoint_Mb_Ib_Jr τ) hx1 hx2
    have hunion : {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset} =
        {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Ib} ∪
          {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Jr} := by
      ext x
      simp only [mem_setOf_eq, mem_union]
      rw [Mb_image_Rset_eq_union]
      rfl
    dsimp [N]
    rw [hunion, Set.ncard_union_eq hdisj hfin_I hfin_J, Nat.cast_add]
  -- DIntegrable for (n - N Q Jr) follows from (n - N Q Rset) + N Q Ib!
  have hDI_sub_Jr : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n →
      ∑ k ∈ Finset.range n, ‖Q.coeff k‖ ≤ M_max →
      DIntegrable n (fun θ h => (n : ℝ) - N Q Jr θ h) := by
    intro Q hQm hQd hQM
    have hsum_int := (hDI_sub_Rset Q hQm hQd hQM).add hn0 (hDI_Ib Q hQm hQd hQM)
    refine ⟨fun θ hθ => ?_, ?_⟩
    · have heq : (fun h => (n : ℝ) - N Q Jr θ h) =
          fun h => ((n : ℝ) - N Q Rset θ h) + N Q Ib θ h := by
        ext h
        rw [hN_split_Rset Q hQm hQd θ hθ h]
        ring
      dsimp only
      rw [heq]
      exact hsum_int.1 θ hθ
    · have hae : (fun θ => ∫ h : ℝ, (n : ℝ) - N Q Jr θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
          fun θ => ∫ h : ℝ, ((n : ℝ) - N Q Rset θ h) + N Q Ib θ h := by
        filter_upwards [ae_mem_U_theta hn0] with θ hθ
        congr 1
        ext h
        rw [hN_split_Rset Q hQm hQd θ hθ h]
        ring
      exact hsum_int.2.congr_fun_ae hae.symm
  -- Instantiate DIntegrable for all 12 atomic functions
  have dg1 : DIntegrable n (fun θ h => (n : ℝ) - N F Rset θ h) := hDI_sub_Rset F hFm hFd hMQ_F
  have dg2 : DIntegrable n (N (X ^ n) (Mb τ '' Rset)) :=
    hDI_Mb (X ^ n) hXm hXd hMQ_Xn (Mb τ '' Rset) (fun _ h => h) (sigmaClosed_Mb_Rset τ)
  have dg3 : DIntegrable n (N (P 1) (Mb τ '' Rset)) :=
    hDI_Mb (P 1) hP1m hP1d hMQ_P1 (Mb τ '' Rset) (fun _ h => h) (sigmaClosed_Mb_Rset τ)
  have dg4 : DIntegrable n (N (X ^ n) Ib) := hDI_Ib (X ^ n) hXm hXd hMQ_Xn
  have dg5 : DIntegrable n (N F Ib) := hDI_Ib F hFm hFd hMQ_F
  have dg6 : DIntegrable n (N (X ^ n) (Mb τ '' Ib)) :=
    hDI_Mb (X ^ n) hXm hXd hMQ_Xn (Mb τ '' Ib)
      (fun _ hw => Set.image_mono (fun _ h => h.1) hw) (sigmaClosed_Mb_Ib τ)
  have dg7 : DIntegrable n (N (P 1) (Mb τ '' Ib)) :=
    hDI_Mb (P 1) hP1m hP1d hMQ_P1 (Mb τ '' Ib)
      (fun _ hw => Set.image_mono (fun _ h => h.1) hw) (sigmaClosed_Mb_Ib τ)
  have dg8 : DIntegrable n (N (X ^ n) (Mb τ '' Jr)) :=
    hDI_Mb (X ^ n) hXm hXd hMQ_Xn (Mb τ '' Jr)
      (fun _ hw => Set.image_mono (fun _ h => h.1) hw) (sigmaClosed_Mb_Jr τ)
  have dg9 : DIntegrable n (N (P 1) (Mb τ '' Jr)) :=
    hDI_Mb (P 1) hP1m hP1d hMQ_P1 (Mb τ '' Jr)
      (fun _ hw => Set.image_mono (fun _ h => h.1) hw) (sigmaClosed_Mb_Jr τ)
  have dg10 : DIntegrable n (fun θ h => (n : ℝ) - N F Jr θ h) := hDI_sub_Jr F hFm hFd hMQ_F
  have dg11 : DIntegrable n (fun θ h => (n : ℝ) - N (P 1) Jr θ h) :=
    hDI_sub_Jr (P 1) hP1m hP1d hMQ_P1
  have dg12 : DIntegrable n (fun θ h => (n : ℝ) - N (X ^ n) Jr θ h) :=
    hDI_sub_Jr (X ^ n) hXm hXd hMQ_Xn
  -- Four core identities inside D_fn
  have h_eq1 : D_fn (fun θ h => (n : ℝ) - N F Jr θ h) - D_fn (N F Ib) =
      D_fn (fun θ h => (n : ℝ) - N F Rset θ h) := by
    rw [← D_fn_sub hn0 dg10 dg5]
    refine D_fn_congr_ae hn0 fun θ hθ => Eventually.of_forall fun h => ?_
    dsimp only
    rw [hN_split_Rset F hFm hFd θ hθ h]
    ring
  have h_eq2 : D_fn (N (X ^ n) Ib) = D_fn (fun θ h => (n : ℝ) - N (X ^ n) Jr θ h) := by
    refine D_fn_congr_ae hn0 fun θ hθ => ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with h hh
    have hXn := N_X_pow_Rset_eq hn1 hθ hh
    have hsplit := hN_split_Rset (X ^ n) hXm hXd θ hθ h
    have hXn' : N (X ^ n) Rset θ h = (n : ℝ) := by dsimp [N]; exact_mod_cast hXn
    linarith
  have h_eq3 : D_fn (N (X ^ n) (Mb τ '' Ib)) + D_fn (N (X ^ n) (Mb τ '' Jr)) =
      D_fn (N (X ^ n) (Mb τ '' Rset)) := by
    rw [← D_fn_add hn0 dg6 dg8]
    refine D_fn_congr_ae hn0 fun θ _ => Eventually.of_forall fun h => ?_
    exact (hN_split_Mb (X ^ n) hXm hXd θ h).symm
  have h_eq4 : D_fn (N (P 1) (Mb τ '' Ib)) + D_fn (N (P 1) (Mb τ '' Jr)) =
      D_fn (N (P 1) (Mb τ '' Rset)) := by
    rw [← D_fn_add hn0 dg7 dg9]
    refine D_fn_congr_ae hn0 fun θ _ => Eventually.of_forall fun h => ?_
    exact (hN_split_Mb (P 1) hP1m hP1d θ h).symm
  -- Rewrite target D functionals into D_fn and split by linearity
  change D_fn (fun θ h => (n : ℝ) - N F Rset θ h) -
      D_fn (fun θ h => N (X ^ n) (Mb τ '' Rset) θ h - N (P 1) (Mb τ '' Rset) θ h) =
    D_fn (fun θ h => N (X ^ n) Ib θ h - N F Ib θ h - N (X ^ n) (Mb τ '' Ib) θ h +
      N (P 1) (Mb τ '' Ib) θ h) +
    D_fn (fun θ h => N (P 1) Jr θ h - N F Jr θ h) +
    D_fn (fun θ h => N (X ^ n) Jr θ h - N (P 1) Jr θ h - N (X ^ n) (Mb τ '' Jr) θ h +
      N (P 1) (Mb τ '' Jr) θ h)
  have hLHS : D_fn (fun θ h => N (X ^ n) (Mb τ '' Rset) θ h - N (P 1) (Mb τ '' Rset) θ h) =
      D_fn (N (X ^ n) (Mb τ '' Rset)) - D_fn (N (P 1) (Mb τ '' Rset)) :=
    D_fn_sub hn0 dg2 dg3
  have hB1 : D_fn (fun θ h => N (X ^ n) Ib θ h - N F Ib θ h - N (X ^ n) (Mb τ '' Ib) θ h +
        N (P 1) (Mb τ '' Ib) θ h) =
      D_fn (N (X ^ n) Ib) - D_fn (N F Ib) - D_fn (N (X ^ n) (Mb τ '' Ib)) +
        D_fn (N (P 1) (Mb τ '' Ib)) := by
    rw [D_fn_add hn0 ((dg4.sub hn0 dg5).sub hn0 dg6) dg7,
      D_fn_sub hn0 (dg4.sub hn0 dg5) dg6, D_fn_sub hn0 dg4 dg5]
  have hB2 : D_fn (fun θ h => N (P 1) Jr θ h - N F Jr θ h) =
      D_fn (fun θ h => (n : ℝ) - N F Jr θ h) - D_fn (fun θ h => (n : ℝ) - N (P 1) Jr θ h) := by
    rw [← D_fn_sub hn0 dg10 dg11]
    refine D_fn_congr_ae hn0 fun _ _ => Eventually.of_forall fun _ => by ring
  have hB3 : D_fn (fun θ h => N (X ^ n) Jr θ h - N (P 1) Jr θ h - N (X ^ n) (Mb τ '' Jr) θ h +
        N (P 1) (Mb τ '' Jr) θ h) =
      D_fn (fun θ h => (n : ℝ) - N (P 1) Jr θ h) - D_fn (fun θ h => (n : ℝ) - N (X ^ n) Jr θ h) -
        D_fn (N (X ^ n) (Mb τ '' Jr)) + D_fn (N (P 1) (Mb τ '' Jr)) := by
    have heq_f : D_fn (fun θ h => N (X ^ n) Jr θ h - N (P 1) Jr θ h - N (X ^ n) (Mb τ '' Jr) θ h +
          N (P 1) (Mb τ '' Jr) θ h) =
        D_fn (fun θ h => ((n : ℝ) - N (P 1) Jr θ h) - ((n : ℝ) - N (X ^ n) Jr θ h) -
          N (X ^ n) (Mb τ '' Jr) θ h + N (P 1) (Mb τ '' Jr) θ h) :=
      D_fn_congr_ae hn0 fun _ _ => Eventually.of_forall fun _ => by ring
    rw [heq_f, D_fn_add hn0 ((dg11.sub hn0 dg12).sub hn0 dg8) dg9,
      D_fn_sub hn0 (dg11.sub hn0 dg12) dg8, D_fn_sub hn0 dg11 dg12]
  rw [hLHS, hB1, hB2, hB3]
  linarith [h_eq1, h_eq2, h_eq3, h_eq4]

end CroftonLinearity

end CurvH1H2Helpers

open Polynomial MeasureTheory

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  exact CurvH1H2Helpers.solution_aux
