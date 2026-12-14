import OMAReductions.R_mo_388758_R1

-- Step mo-388758.R1.H2 of reduction mo-388758.R1.
-- The body below is the ACCEPTED root proof proofs/mo-388758.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_388758, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_mo_388758); and ONE `field_simp` in part4's `hreal` is replaced by a simp-free `linear_combination` (under the reduction's `import Mathlib` it hit maxRecDepth; the root itself compiled with only the statement's two Mathlib imports).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

namespace OMA.S_mo_388758

private lemma sum_filter_eq {V α : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid α]
    (E : Finset (Finset V)) (g : Finset V → V → α) :
    ∑ u : V, ∑ e ∈ E.filter (fun e => u ∈ e), g e u =
      ∑ e ∈ E, ∑ u ∈ e, g e u := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext u
  simp

private lemma card_mul_eq_card_mul {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} {k d : ℕ} (hE : IsUniformRegular E k d) :
    E.card * k = Fintype.card V * d := by
  have h := sum_filter_eq E (fun (_ : Finset V) (_ : V) => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  have hL : ∑ u : V, (E.filter (fun e => u ∈ e)).card = Fintype.card V * d := by
    simp [hE.2]
  have hR : ∑ e ∈ E, e.card = E.card * k := by
    calc
      ∑ e ∈ E, e.card = ∑ _e ∈ E, k := Finset.sum_congr rfl fun e he => hE.1 e he
      _ = E.card * k := by simp
  omega

private lemma sum_adjOp {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} {k d : ℕ} (hE : IsUniformRegular E k d) (f : V → ℂ) :
    ∑ u : V, adjOp E f u = (((k - 1 : ℕ) * d : ℕ) : ℂ) * ∑ v : V, f v := by
  unfold adjOp
  rw [sum_filter_eq]
  have hinner : ∀ e ∈ E, ∑ u ∈ e, ∑ v ∈ e.erase u, f v = ((k - 1 : ℕ) : ℂ) * ∑ v ∈ e, f v := by
    intro e he
    have hcard : e.card = k := hE.1 e he
    have h1 : ∑ u ∈ e, ∑ v ∈ e.erase u, f v = ∑ u ∈ e, ((∑ v ∈ e, f v) - f u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have := Finset.add_sum_erase e f hu
      exact eq_sub_of_add_eq' this
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    cases k with
    | zero =>
      have : e = ∅ := Finset.card_eq_zero.mp hcard
      subst this; simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hdeg : ∑ e ∈ E, ∑ v ∈ e, f v = (d : ℂ) * ∑ v : V, f v := by
    rw [← sum_filter_eq]
    have : ∀ v : V, ∑ _e ∈ E.filter (fun e => v ∈ e), f v = (d : ℂ) * f v := by
      intro v
      rw [Finset.sum_const, hE.2 v, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun v _ => this v, ← Finset.mul_sum]
  rw [hdeg, Nat.cast_mul]
  ring

private lemma adjOp_const {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} {k d : ℕ} (hE : IsUniformRegular E k d) (c : ℂ) (u : V) :
    adjOp E (fun _ => c) u = (((k - 1 : ℕ) * d : ℕ) : ℂ) * c := by
  unfold adjOp
  have hinner : ∀ e ∈ E.filter (fun e => u ∈ e), ∑ _v ∈ e.erase u, c = ((k - 1 : ℕ) : ℂ) * c := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.sum_const, Finset.card_erase_of_mem he.2, hE.1 e he.1, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, hE.2 u, nsmul_eq_mul, Nat.cast_mul]
  ring

private lemma adjOp_add {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (f g : V → ℂ) (u : V) :
    adjOp E (fun v => f v + g v) u = adjOp E f u + adjOp E g u := by
  unfold adjOp
  simp_rw [Finset.sum_add_distrib]

private lemma bilinearEdgeForm_eq_sum_adjOp {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (f₁ f₂ : V → ℂ) :
    bilinearEdgeForm E f₁ f₂ = ((1 / 2 : ℝ) : ℂ) * ∑ u : V, f₁ u * adjOp E f₂ u := by
  unfold bilinearEdgeForm adjOp
  congr 1
  symm
  calc
    ∑ u : V, f₁ u * ∑ e ∈ E.filter (fun e => u ∈ e), ∑ v ∈ e.erase u, f₂ v
      = ∑ u : V, ∑ e ∈ E.filter (fun e => u ∈ e), ∑ v ∈ e.erase u, f₁ u * f₂ v := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ e ∈ E, ∑ u ∈ e, ∑ v ∈ e.erase u, f₁ u * f₂ v := sum_filter_eq E _

private lemma probL2Norm_nonneg {V : Type*} [Fintype V] (f : V → ℂ) :
    0 ≤ probL2Norm f :=
  Real.sqrt_nonneg _

private lemma probL2Norm_sq {V : Type*} [Fintype V] (f : V → ℂ) :
    (probL2Norm f) ^ 2 = (∑ v : V, ‖f v‖ ^ 2) / (Fintype.card V : ℝ) := by
  unfold probL2Norm
  exact Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

private lemma probL2Norm_star {V : Type*} [Fintype V] (f : V → ℂ) :
    probL2Norm (fun v => star (f v)) = probL2Norm f := by
  unfold probL2Norm
  congr 2
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private lemma sqrt_sum_sq_eq {V : Type*} [Fintype V] (hV : 0 < Fintype.card V) (f : V → ℂ) :
    Real.sqrt (∑ v : V, ‖f v‖ ^ 2) = Real.sqrt (Fintype.card V : ℝ) * probL2Norm f := by
  unfold probL2Norm
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  rw [← Real.sqrt_mul (le_of_lt hn), mul_div_cancel₀ _ (ne_of_gt hn)]

private lemma norm_sum_mul_le {V : Type*} [Fintype V] (hV : 0 < Fintype.card V) (f g : V → ℂ) :
    ‖∑ u : V, f u * g u‖ ≤ (Fintype.card V : ℝ) * probL2Norm f * probL2Norm g := by
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  calc
    ‖∑ u : V, f u * g u‖ ≤ ∑ u : V, ‖f u * g u‖ := norm_sum_le _ _
    _ = ∑ u : V, ‖f u‖ * ‖g u‖ := Finset.sum_congr rfl fun u _ => norm_mul _ _
    _ ≤ Real.sqrt (∑ u : V, ‖f u‖ ^ 2) * Real.sqrt (∑ u : V, ‖g u‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun u => ‖f u‖) (fun u => ‖g u‖)
    _ = (Real.sqrt (Fintype.card V : ℝ) * probL2Norm f) *
          (Real.sqrt (Fintype.card V : ℝ) * probL2Norm g) := by
      rw [sqrt_sum_sq_eq hV f, sqrt_sum_sq_eq hV g]
    _ = (Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ)) *
          probL2Norm f * probL2Norm g := by ring
    _ = (Fintype.card V : ℝ) * probL2Norm f * probL2Norm g := by rw [Real.mul_self_sqrt hn]

private lemma part1 {V : Type} [Fintype V] [DecidableEq V] (hV : 0 < Fintype.card V)
    (d : ℕ) (E : Finset (Finset V)) (hE : IsUniformRegular E 2 d) (ε : ℝ) :
    ((∀ f₁ f₂ : V → ℂ, (∑ v : V, f₁ v = 0) → (∑ v : V, f₂ v = 0) →
        ‖bilinearEdgeForm E f₁ f₂‖ ≤
          (1 - ε) * ((d : ℝ) / 2) * (Fintype.card V : ℝ) *
            probL2Norm f₁ * probL2Norm f₂) ↔
      (∀ f : V → ℂ, (∑ v : V, f v = 0) →
        probL2Norm (adjOp E f) ≤ (1 - ε) * (d : ℝ) * probL2Norm f)) ∧
    ((∀ f : V → ℂ, (∑ v : V, f v = 0) →
        probL2Norm (adjOp E f) ≤ (1 - ε) * (d : ℝ) * probL2Norm f) →
      ∀ (lam : ℂ) (f : V → ℂ), (∃ v : V, f v ≠ 0) → (∑ v : V, f v = 0) →
        (∀ u : V, adjOp E f u = lam * f u) → ‖lam‖ ≤ (1 - ε) * (d : ℝ)) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  constructor
  · constructor
    · intro hBil f hf
      have hadj0 : ∑ u : V, adjOp E f u = 0 := by
        rw [sum_adjOp hE, hf, mul_zero]
      let f₁ : V → ℂ := fun u => star (adjOp E f u)
      have hf₁ : ∑ u : V, f₁ u = 0 := by
        show ∑ u : V, star (adjOp E f u) = 0
        rw [← star_sum, hadj0, star_zero]
      have hB := hBil f₁ f hf₁ hf
      rw [bilinearEdgeForm_eq_sum_adjOp] at hB
      have hsum : ∑ u : V, f₁ u * adjOp E f u = ((∑ u : V, ‖adjOp E f u‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        show star (adjOp E f u) * adjOp E f u = ((‖adjOp E f u‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsum] at hB
      have hnorm : ‖((1 / 2 : ℝ) : ℂ) * ((∑ u : V, ‖adjOp E f u‖ ^ 2 : ℝ) : ℂ)‖ =
          (1 / 2 : ℝ) * (Fintype.card V : ℝ) * (probL2Norm (adjOp E f)) ^ 2 := by
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg]
        · rw [probL2Norm_sq]; field_simp [ne_of_gt hn]
        · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [hnorm, probL2Norm_star] at hB
      by_cases h0 : probL2Norm (adjOp E f) = 0
      · rw [h0]
        by_cases hf0 : probL2Norm f = 0
        · rw [hf0, mul_zero]
        · have hfpos : 0 < probL2Norm f := lt_of_le_of_ne (probL2Norm_nonneg f) (Ne.symm hf0)
          have hff := hBil f f hf hf
          have hnn : (0 : ℝ) ≤ ‖bilinearEdgeForm E f f‖ := norm_nonneg _
          have hle : (0 : ℝ) ≤ (1 - ε) * ((d : ℝ) / 2) * (Fintype.card V : ℝ) *
              probL2Norm f * probL2Norm f := le_trans hnn hff
          have hfac : 0 < (1 / 2 : ℝ) * (Fintype.card V : ℝ) * probL2Norm f := by positivity
          have hrew : (1 - ε) * ((d : ℝ) / 2) * (Fintype.card V : ℝ) *
              probL2Norm f * probL2Norm f =
              ((1 / 2 : ℝ) * (Fintype.card V : ℝ) * probL2Norm f) *
                ((1 - ε) * (d : ℝ) * probL2Norm f) := by ring
          rw [hrew] at hle
          exact nonneg_of_mul_nonneg_right hle hfac
      · have hpos : 0 < probL2Norm (adjOp E f) :=
          lt_of_le_of_ne (probL2Norm_nonneg _) (Ne.symm h0)
        have hfac : 0 < (1 / 2 : ℝ) * (Fintype.card V : ℝ) * probL2Norm (adjOp E f) := by
          positivity
        have hL : (1 / 2 : ℝ) * (Fintype.card V : ℝ) * (probL2Norm (adjOp E f)) ^ 2 =
            ((1 / 2 : ℝ) * (Fintype.card V : ℝ) * probL2Norm (adjOp E f)) *
              probL2Norm (adjOp E f) := by ring
        have hR : (1 - ε) * ((d : ℝ) / 2) * (Fintype.card V : ℝ) *
              probL2Norm (adjOp E f) * probL2Norm f =
            ((1 / 2 : ℝ) * (Fintype.card V : ℝ) * probL2Norm (adjOp E f)) *
              ((1 - ε) * (d : ℝ) * probL2Norm f) := by ring
        rw [hL, hR] at hB
        exact le_of_mul_le_mul_left hB hfac
    · intro hSpec f₁ f₂ hf₁ hf₂
      rw [bilinearEdgeForm_eq_sum_adjOp, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hcs := norm_sum_mul_le hV f₁ (adjOp E f₂)
      have hsp := hSpec f₂ hf₂
      calc
        (1 / 2 : ℝ) * ‖∑ u : V, f₁ u * adjOp E f₂ u‖
          ≤ (1 / 2 : ℝ) * ((Fintype.card V : ℝ) * probL2Norm f₁ * probL2Norm (adjOp E f₂)) :=
            mul_le_mul_of_nonneg_left hcs (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ((Fintype.card V : ℝ) * probL2Norm f₁ *
              ((1 - ε) * (d : ℝ) * probL2Norm f₂)) := by
            have hnn : 0 ≤ (1 / 2 : ℝ) * ((Fintype.card V : ℝ) * probL2Norm f₁) :=
              mul_nonneg (by norm_num) (mul_nonneg (le_of_lt hn) (probL2Norm_nonneg f₁))
            have h1 : (1 / 2 : ℝ) * ((Fintype.card V : ℝ) * probL2Norm f₁ *
                probL2Norm (adjOp E f₂)) =
                ((1 / 2 : ℝ) * ((Fintype.card V : ℝ) * probL2Norm f₁)) *
                  probL2Norm (adjOp E f₂) := by ring
            have h2 : (1 / 2 : ℝ) * ((Fintype.card V : ℝ) * probL2Norm f₁ *
                ((1 - ε) * (d : ℝ) * probL2Norm f₂)) =
                ((1 / 2 : ℝ) * ((Fintype.card V : ℝ) * probL2Norm f₁)) *
                  ((1 - ε) * (d : ℝ) * probL2Norm f₂) := by ring
            rw [h1, h2]
            exact mul_le_mul_of_nonneg_left hsp hnn
        _ = (1 - ε) * ((d : ℝ) / 2) * (Fintype.card V : ℝ) *
              probL2Norm f₁ * probL2Norm f₂ := by ring
  · intro hSpec lam f ⟨v₀, hv₀⟩ hf heig
    have hsp := hSpec f hf
    have heq : probL2Norm (adjOp E f) = ‖lam‖ * probL2Norm f := by
      unfold probL2Norm
      have hsq : (∑ u : V, ‖adjOp E f u‖ ^ 2) / (Fintype.card V : ℝ) =
          ‖lam‖ ^ 2 * ((∑ u : V, ‖f u‖ ^ 2) / (Fintype.card V : ℝ)) := by
        have hsum : ∑ u : V, ‖adjOp E f u‖ ^ 2 = ‖lam‖ ^ 2 * ∑ u : V, ‖f u‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [heig u, norm_mul, mul_pow]
        rw [hsum, mul_div_assoc]
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rw [heq] at hsp
    have hfpos : 0 < probL2Norm f := by
      unfold probL2Norm
      apply Real.sqrt_pos.mpr
      apply div_pos _ hn
      exact Finset.sum_pos' (fun u _ => sq_nonneg _)
        ⟨v₀, Finset.mem_univ v₀, sq_pos_of_pos (norm_pos_iff.mpr hv₀)⟩
    exact le_of_mul_le_mul_right hsp hfpos

private lemma bernoulli_sub (x : ℝ) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have h2 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg x)]

private lemma abs_prod_le_of_exists {V : Type*} [DecidableEq V]
    (e : Finset V) (g : V → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h1 : ∀ v ∈ e, |g v| ≤ 1) (hw : ∃ w ∈ e, |g w| ≤ c) :
    |∏ v ∈ e, g v| ≤ c := by
  rcases hw with ⟨w, hwe, hwc⟩
  rw [← Finset.mul_prod_erase e g hwe, abs_mul]
  have hprod : |∏ v ∈ e.erase w, g v| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun v _ => abs_nonneg _)
      (fun v hv => h1 v (Finset.mem_of_mem_erase hv))
  calc
    |g w| * |∏ v ∈ e.erase w, g v| ≤ c * 1 :=
      mul_le_mul hwc hprod (abs_nonneg _) hc
    _ = c := mul_one c

private lemma card_univ_sdiff {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V) :
    (Finset.univ \ s).card = Fintype.card V - s.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

private lemma part2 {V : Type} [Fintype V] [DecidableEq V] (k d : ℕ)
    (hk3 : 3 ≤ k) (hd1 : 1 ≤ d)
    (hn1 : 6 * k ^ 2 * d < Fintype.card V)
    (hn2 : 4 * d ^ 2 * k ^ (k - 2) < Fintype.card V)
    (E : Finset (Finset V)) (hE : IsUniformRegular E k d) :
    ∃ f : V → ℂ, (∑ v : V, f v = 0) ∧
      ((d : ℝ) / (k : ℝ)) * (Fintype.card V : ℝ) * (probL2Norm f) ^ k <
        ‖∑ e ∈ E, ∏ v ∈ e, f v‖ := by
  set n : ℕ := Fintype.card V with hn_def
  have hkn : k < n := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hEcard_eq : E.card * k = n * d := card_mul_eq_card_mul hE
  have hEne : E.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.card_empty, zero_mul] at hEcard_eq
    have : 0 < n * d := Nat.mul_pos (by omega) (by omega)
    omega
  rcases hEne with ⟨e₀, he₀⟩
  have he₀_card : e₀.card = k := hE.1 e₀ he₀
  let r : ℝ := (k : ℝ) / (n : ℝ)
  have hr0 : 0 ≤ r := div_nonneg (le_of_lt hk_pos) (le_of_lt hn_pos)
  have hr1 : r ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast le_of_lt hkn)
  let g : V → ℝ := fun v => if v ∈ e₀ then 1 - r else -r
  let f : V → ℂ := fun v => (g v : ℂ)
  refine ⟨f, ?_, ?_⟩
  · -- Orthogonality to constants: ∑ v, f v = 0
    have hsum_g : ∑ v : V, g v = 0 := by
      have hsplit : ∑ v : V, g v =
          (∑ v ∈ e₀, (1 - r)) + ∑ v ∈ Finset.univ \ e₀, (-r) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ e₀), add_comm]
        congr 1
        · exact Finset.sum_congr rfl fun v hv => by simp [g, hv]
        · exact Finset.sum_congr rfl fun v hv => by
            have hnv : v ∉ e₀ := (Finset.mem_sdiff.mp hv).2
            simp [g, hnv]
      rw [hsplit, Finset.sum_const, Finset.sum_const, card_univ_sdiff,
        ← hn_def, he₀_card, nsmul_eq_mul, nsmul_eq_mul,
        Nat.cast_sub (le_of_lt hkn)]
      dsimp only [r]
      field_simp [ne_of_gt hn_pos]
      ring
    show ∑ v : V, (g v : ℂ) = 0
    rw [← Complex.ofReal_sum, hsum_g, Complex.ofReal_zero]
  · -- Step A: RHS of Helfgott's bound < 1/2
    have hnorm_sq : (probL2Norm f) ^ 2 ≤ r := by
      rw [probL2Norm_sq, ← hn_def]
      have hsum_sq : ∑ v : V, ‖f v‖ ^ 2 = (k : ℝ) * (1 - r) ^ 2 + ((n - k : ℕ) : ℝ) * r ^ 2 := by
        have hsplit : ∑ v : V, ‖f v‖ ^ 2 =
            (∑ v ∈ e₀, (1 - r) ^ 2) + ∑ v ∈ Finset.univ \ e₀, r ^ 2 := by
          rw [← Finset.sum_sdiff (Finset.subset_univ e₀), add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun v hv => ?_
            have hfv : f v = ((1 - r : ℝ) : ℂ) := by simp [f, g, hv]
            rw [hfv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          · refine Finset.sum_congr rfl fun v hv => ?_
            have hnv : v ∉ e₀ := (Finset.mem_sdiff.mp hv).2
            have hfv : f v = ((-r : ℝ) : ℂ) := by simp [f, g, hnv]
            rw [hfv, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
        rw [hsplit, Finset.sum_const, Finset.sum_const, card_univ_sdiff,
          ← hn_def, he₀_card, nsmul_eq_mul, nsmul_eq_mul]
      rw [hsum_sq, Nat.cast_sub (le_of_lt hkn)]
      have heq : ((k : ℝ) * (1 - r) ^ 2 + ((n : ℝ) - (k : ℝ)) * r ^ 2) / (n : ℝ) =
          r - r ^ 2 := by
        dsimp only [r]
        field_simp [ne_of_gt hn_pos]
        ring
      rw [heq]
      nlinarith [sq_nonneg r]
    have hrhs_lt : ((d : ℝ) / (k : ℝ)) * (n : ℝ) * (probL2Norm f) ^ k < 1 / 2 := by
      have hnn : 0 ≤ ((d : ℝ) / (k : ℝ)) * (n : ℝ) * (probL2Norm f) ^ k :=
        mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hk_pos)) (le_of_lt hn_pos))
          (pow_nonneg (probL2Norm_nonneg f) k)
      have hsq_lt : (((d : ℝ) / (k : ℝ)) * (n : ℝ) * (probL2Norm f) ^ k) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        have hpow_le : ((probL2Norm f) ^ 2) ^ k ≤ r ^ k :=
          pow_le_pow_left₀ (sq_nonneg _) hnorm_sq k
        have hrew : (((d : ℝ) / (k : ℝ)) * (n : ℝ) * (probL2Norm f) ^ k) ^ 2 =
            ((d : ℝ) ^ 2 / (k : ℝ) ^ 2) * (n : ℝ) ^ 2 * ((probL2Norm f) ^ 2) ^ k := by
          rw [mul_pow, mul_pow, div_pow, ← pow_mul, mul_comm k 2, pow_mul]
        rw [hrew]
        have hstep1 : ((d : ℝ) ^ 2 / (k : ℝ) ^ 2) * (n : ℝ) ^ 2 * ((probL2Norm f) ^ 2) ^ k ≤
            ((d : ℝ) ^ 2 / (k : ℝ) ^ 2) * (n : ℝ) ^ 2 * r ^ k :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
        have hstep2 : ((d : ℝ) ^ 2 / (k : ℝ) ^ 2) * (n : ℝ) ^ 2 * r ^ k =
            (d : ℝ) ^ 2 * (k : ℝ) ^ (k - 2) / (n : ℝ) ^ (k - 2) := by
          have hkpow : (k : ℝ) ^ k = (k : ℝ) ^ (k - 2) * (k : ℝ) ^ 2 := by
            rw [← pow_add, show (k - 2) + 2 = k by omega]
          have hnpow' : (n : ℝ) ^ k = (n : ℝ) ^ (k - 2) * (n : ℝ) ^ 2 := by
            rw [← pow_add, show (k - 2) + 2 = k by omega]
          dsimp only [r]
          rw [div_pow, hkpow, hnpow']
          field_simp [ne_of_gt hk_pos, ne_of_gt hn_pos]
        have hnpow : (n : ℝ) ≤ (n : ℝ) ^ (k - 2) := by
          have h1 : 1 ≤ k - 2 := by omega
          have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
          calc
            (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (n : ℝ) ^ (k - 2) := pow_le_pow_right₀ hn1' h1
        have hstep3 : (d : ℝ) ^ 2 * (k : ℝ) ^ (k - 2) / (n : ℝ) ^ (k - 2) ≤
            (d : ℝ) ^ 2 * (k : ℝ) ^ (k - 2) / (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hn_pos hnpow
        have hstep4 : (d : ℝ) ^ 2 * (k : ℝ) ^ (k - 2) / (n : ℝ) < (1 / 2 : ℝ) ^ 2 := by
          rw [div_lt_iff₀ hn_pos]
          have hn2' : (4 * d ^ 2 * k ^ (k - 2) : ℝ) < (n : ℝ) := by
            exact_mod_cast hn2
          linarith
        linarith
      nlinarith
    -- Step B: 1/2 < ‖∑ e ∈ E, ∏ v ∈ e, f v‖
    have hre_eq : (∑ e ∈ E, ∏ v ∈ e, f v).re = ∑ e ∈ E, ∏ v ∈ e, g v := by
      have hcast : ∑ e ∈ E, ∏ v ∈ e, f v = ((∑ e ∈ E, ∏ v ∈ e, g v : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Complex.ofReal_prod]
      rw [hcast, Complex.ofReal_re]
    have hre_gt : (1 / 2 : ℝ) < ∑ e ∈ E, ∏ v ∈ e, g v := by
      rw [← Finset.add_sum_erase E _ he₀]
      -- Main term e = e₀
      have hmain : 1 - (k : ℝ) * r ≤ ∏ v ∈ e₀, g v := by
        have : ∏ v ∈ e₀, g v = (1 - r) ^ k := by
          calc
            ∏ v ∈ e₀, g v = ∏ _v ∈ e₀, (1 - r) :=
              Finset.prod_congr rfl fun v hv => by simp [g, hv]
            _ = (1 - r) ^ e₀.card := Finset.prod_const _
            _ = (1 - r) ^ k := by rw [he₀_card]
        rw [this]
        exact bernoulli_sub r hr1 k
      -- Split E.erase e₀ into intersecting and disjoint edges
      set Ehit := (E.erase e₀).filter (fun e => ¬ Disjoint e e₀)
      set Edisj := (E.erase e₀).filter (fun e => Disjoint e e₀)
      have hsplitE : ∑ e ∈ E.erase e₀, ∏ v ∈ e, g v =
          (∑ e ∈ Ehit, ∏ v ∈ e, g v) + ∑ e ∈ Edisj, ∏ v ∈ e, g v := by
        rw [← Finset.sum_filter_add_sum_filter_not (E.erase e₀) (fun e => ¬ Disjoint e e₀)]
        congr 2
        ext e
        simp [Edisj]
      have hg_le1 : ∀ v : V, |g v| ≤ 1 := by
        intro v
        dsimp only [g]
        split_ifs
        · rw [abs_of_nonneg (sub_nonneg.mpr hr1)]; linarith
        · rw [abs_neg, abs_of_nonneg hr0]; exact hr1
      -- Bound intersecting edges
      have hhit_bound : |∑ e ∈ Ehit, ∏ v ∈ e, g v| ≤ (k : ℝ) * (d : ℝ) * r := by
        have hterm : ∀ e ∈ Ehit, |∏ v ∈ e, g v| ≤ r := by
          intro e he
          have he' : e ∈ E.erase e₀ := (Finset.mem_filter.mp he).1
          have hne : e ≠ e₀ := (Finset.mem_erase.mp he').1
          have heE : e ∈ E := Finset.mem_of_mem_erase he'
          have hex : ∃ w ∈ e, w ∉ e₀ := by
            by_contra hall
            push Not at hall
            have hsub : e ⊆ e₀ := hall
            have heq : e = e₀ := Finset.eq_of_subset_of_card_le hsub
              (by rw [hE.1 e heE, he₀_card])
            exact hne heq
          rcases hex with ⟨w, hwe, hnw⟩
          exact abs_prod_le_of_exists e g r hr0 (fun v _ => hg_le1 v)
            ⟨w, hwe, by simp [g, hnw, abs_of_nonneg hr0]⟩
        have hcard_hit : Ehit.card ≤ k * d := by
          have hsub : Ehit ⊆ e₀.biUnion (fun v => E.filter (fun e => v ∈ e)) := by
            intro e he
            rw [Finset.mem_filter] at he
            have hnd : ¬ Disjoint e e₀ := he.2
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨v, hve, hve₀⟩
            exact Finset.mem_biUnion.mpr ⟨v, hve₀, Finset.mem_filter.mpr
              ⟨Finset.mem_of_mem_erase he.1, hve⟩⟩
          calc
            Ehit.card ≤ (e₀.biUnion (fun v => E.filter (fun e => v ∈ e))).card :=
              Finset.card_le_card hsub
            _ ≤ ∑ v ∈ e₀, (E.filter (fun e => v ∈ e)).card := Finset.card_biUnion_le
            _ = ∑ _v ∈ e₀, d := Finset.sum_congr rfl fun v _ => hE.2 v
            _ = k * d := by rw [Finset.sum_const, he₀_card, smul_eq_mul]
        calc
          |∑ e ∈ Ehit, ∏ v ∈ e, g v| ≤ ∑ e ∈ Ehit, |∏ v ∈ e, g v| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e ∈ Ehit, r := Finset.sum_le_sum hterm
          _ = (Ehit.card : ℝ) * r := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((k * d : ℕ) : ℝ) * r :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_hit) hr0
          _ = (k : ℝ) * (d : ℝ) * r := by push_cast; ring
      -- Bound disjoint edges
      have hdisj_bound : |∑ e ∈ Edisj, ∏ v ∈ e, g v| ≤ (k : ℝ) * (d : ℝ) * r := by
        have hterm : ∀ e ∈ Edisj, |∏ v ∈ e, g v| ≤ r ^ k := by
          intro e he
          have heE : e ∈ E := Finset.mem_of_mem_erase (Finset.mem_filter.mp he).1
          have hdisj : Disjoint e e₀ := (Finset.mem_filter.mp he).2
          rw [Finset.abs_prod]
          have : ∏ v ∈ e, |g v| = ∏ _v ∈ e, r := by
            refine Finset.prod_congr rfl fun v hv => ?_
            have hnv : v ∉ e₀ := Finset.disjoint_left.mp hdisj hv
            simp [g, hnv, abs_of_nonneg hr0]
          rw [this, Finset.prod_const, hE.1 e heE]
        have hcard_disj : Edisj.card ≤ E.card :=
          Finset.card_le_card (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset _ _))
        have hEcard_real : (E.card : ℝ) = (d : ℝ) * (n : ℝ) / (k : ℝ) := by
          have : (E.card : ℝ) * (k : ℝ) = (n : ℝ) * (d : ℝ) := by exact_mod_cast hEcard_eq
          field_simp [ne_of_gt hk_pos]
          linarith
        have hr_pow : r ^ (k - 1) ≤ r := by
          calc
            r ^ (k - 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1 (by omega)
            _ = r := pow_one r
        calc
          |∑ e ∈ Edisj, ∏ v ∈ e, g v| ≤ ∑ e ∈ Edisj, |∏ v ∈ e, g v| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e ∈ Edisj, r ^ k := Finset.sum_le_sum hterm
          _ = (Edisj.card : ℝ) * r ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (E.card : ℝ) * r ^ k :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_disj) (pow_nonneg hr0 k)
          _ = (d : ℝ) * r ^ (k - 1) := by
            have hrk : r ^ k = r ^ (k - 1) * r := by
              rw [← pow_succ, show (k - 1) + 1 = k by omega]
            rw [hEcard_real, hrk]
            dsimp only [r]
            field_simp [ne_of_gt hk_pos, ne_of_gt hn_pos]
          _ ≤ (d : ℝ) * r := mul_le_mul_of_nonneg_left hr_pow (Nat.cast_nonneg d)
          _ ≤ (k : ℝ) * (d : ℝ) * r := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr0]
      have hhit_lo : -((k : ℝ) * (d : ℝ) * r) ≤ ∑ e ∈ Ehit, ∏ v ∈ e, g v :=
        neg_le_of_abs_le hhit_bound
      have hdisj_lo : -((k : ℝ) * (d : ℝ) * r) ≤ ∑ e ∈ Edisj, ∏ v ∈ e, g v :=
        neg_le_of_abs_le hdisj_bound
      have h3 : (k : ℝ) * r + 2 * ((k : ℝ) * (d : ℝ) * r) < 1 / 2 := by
        have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have hstep : (k : ℝ) * r + 2 * ((k : ℝ) * (d : ℝ) * r) ≤ 3 * (k : ℝ) * (d : ℝ) * r := by
          nlinarith [mul_nonneg (le_of_lt hk_pos) hr0]
        have hstep2 : 3 * (k : ℝ) * (d : ℝ) * r < 1 / 2 := by
          dsimp only [r]
          rw [show 3 * (k : ℝ) * (d : ℝ) * ((k : ℝ) / (n : ℝ)) =
            (3 * (k : ℝ) ^ 2 * (d : ℝ)) / (n : ℝ) by ring]
          rw [div_lt_iff₀ hn_pos]
          have hn1' : (6 * k ^ 2 * d : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          linarith
        linarith
      rw [hsplitE]
      linarith
    have hnorm_gt : (1 / 2 : ℝ) < ‖∑ e ∈ E, ∏ v ∈ e, f v‖ :=
      lt_of_lt_of_le hre_gt (hre_eq ▸ Complex.re_le_norm _)
    exact lt_trans hrhs_lt hnorm_gt

private lemma part3 {V : Type} [Fintype V] [DecidableEq V] (hV : 0 < Fintype.card V)
    (k d : ℕ) (hk : 1 ≤ k) (E : Finset (Finset V)) (hE : IsUniformRegular E k d) :
    (∀ f : V → ℂ,
      ‖∑ e ∈ E, ∏ v ∈ e, f v‖ ≤
        ((d : ℝ) / (k : ℝ)) * (Fintype.card V : ℝ) *
          ((∑ v : V, ‖f v‖ ^ k) / (Fintype.card V : ℝ))) ∧
    (‖∑ e ∈ E, ∏ _v ∈ e, (1 : ℂ)‖ =
      ((d : ℝ) / (k : ℝ)) * (Fintype.card V : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  constructor
  · intro f
    have hamgm : ∀ e ∈ E, ∏ v ∈ e, ‖f v‖ ≤ (1 / (k : ℝ)) * ∑ v ∈ e, ‖f v‖ ^ k := by
      intro e he
      have hcard : e.card = k := hE.1 e he
      have h := Real.geom_mean_le_arith_mean_weighted e
        (fun _ => (1 : ℝ) / (k : ℝ)) (fun v => ‖f v‖ ^ k)
        (fun _ _ => by positivity)
        (by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hk_pos)])
        (fun _ _ => pow_nonneg (norm_nonneg _) k)
      have hL : ∏ v ∈ e, (‖f v‖ ^ k) ^ ((1 : ℝ) / (k : ℝ)) = ∏ v ∈ e, ‖f v‖ := by
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
          mul_one_div_cancel (ne_of_gt hk_pos), Real.rpow_one]
      rw [hL, ← Finset.mul_sum] at h
      exact h
    calc
      ‖∑ e ∈ E, ∏ v ∈ e, f v‖ ≤ ∑ e ∈ E, ‖∏ v ∈ e, f v‖ := norm_sum_le _ _
      _ = ∑ e ∈ E, ∏ v ∈ e, ‖f v‖ := Finset.sum_congr rfl fun e _ => norm_prod _ _
      _ ≤ ∑ e ∈ E, (1 / (k : ℝ)) * ∑ v ∈ e, ‖f v‖ ^ k := Finset.sum_le_sum hamgm
      _ = (1 / (k : ℝ)) * ∑ e ∈ E, ∑ v ∈ e, ‖f v‖ ^ k := by rw [← Finset.mul_sum]
      _ = (1 / (k : ℝ)) * ∑ v : V, ∑ _e ∈ E.filter (fun e => v ∈ e), ‖f v‖ ^ k := by
        rw [sum_filter_eq]
      _ = (1 / (k : ℝ)) * ∑ v : V, (d : ℝ) * ‖f v‖ ^ k := by
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_const, hE.2 v, nsmul_eq_mul]
      _ = ((d : ℝ) / (k : ℝ)) * (Fintype.card V : ℝ) *
            ((∑ v : V, ‖f v‖ ^ k) / (Fintype.card V : ℝ)) := by
        rw [← Finset.mul_sum]
        field_simp [ne_of_gt hk_pos, ne_of_gt hn_pos]
  · have hEcard : (E.card : ℝ) * (k : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
      exact_mod_cast card_mul_eq_card_mul hE
    simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
    field_simp [ne_of_gt hk_pos]
    linarith

private lemma centered_indicator_props {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 0 < Fintype.card V) (S : Finset V) :
    (∑ u : V, ((if u ∈ S then (1 : ℂ) else 0) -
        Complex.ofReal ((S.card : ℝ) / (Fintype.card V : ℝ))) = 0) ∧
    (probL2Norm (fun u : V => (if u ∈ S then (1 : ℂ) else 0) -
        Complex.ofReal ((S.card : ℝ) / (Fintype.card V : ℝ)))) ^ 2 =
      ((S.card : ℝ) / (Fintype.card V : ℝ)) * (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) := by
  set n : ℕ := Fintype.card V with hn_def
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hV
  have hSn : S.card ≤ n := Finset.card_le_univ S
  set p : ℝ := (S.card : ℝ) / (n : ℝ) with hp_def
  let f : V → ℂ := fun u => (if u ∈ S then (1 : ℂ) else 0) - Complex.ofReal p
  change (∑ u : V, f u = 0) ∧ (probL2Norm f) ^ 2 = p * (1 - p)
  constructor
  · have hsum_ind : ∑ u : V, (if u ∈ S then (1 : ℂ) else 0) = (S.card : ℂ) := by
      rw [← Finset.sum_filter]
      have : Finset.univ.filter (fun u => u ∈ S) = S := by ext u; simp
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    dsimp only [f]
    rw [Finset.sum_sub_distrib, hsum_ind, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← hn_def]
    have hnp : (n : ℂ) * (p : ℂ) = (S.card : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      have hreal : (n : ℝ) * p = (S.card : ℝ) := by
        rw [hp_def]; field_simp [ne_of_gt hn_pos]
      rw [hreal, Complex.ofReal_natCast]
    rw [hnp, sub_self]
  · rw [probL2Norm_sq, ← hn_def]
    have hsplit : ∑ u : V, ‖f u‖ ^ 2 =
        (∑ _u ∈ S, (1 - p) ^ 2) + ∑ _u ∈ Finset.univ \ S, p ^ 2 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hfu : f u = ((1 - p : ℝ) : ℂ) := by simp [f, hu]
        rw [hfu, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hnu : u ∉ S := (Finset.mem_sdiff.mp hu).2
        have hfu : f u = ((-p : ℝ) : ℂ) := by simp [f, hnu]
        rw [hfu, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
    rw [hsplit, Finset.sum_const, Finset.sum_const, card_univ_sdiff,
      ← hn_def, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hSn, hp_def]
    field_simp [ne_of_gt hn_pos]
    ring

private lemma part4 {V : Type} [Fintype V] [DecidableEq V] (hV : 0 < Fintype.card V)
    (k d : ℕ) (hk : 2 ≤ k) (E : Finset (Finset V)) (hE : IsUniformRegular E k d) (ε : ℝ)
    (hSpec : ∀ f : V → ℂ, (∑ v : V, f v = 0) →
      probL2Norm (adjOp E f) ≤
        (1 - ε) * ((k - 1 : ℕ) : ℝ) * (d : ℝ) * probL2Norm f) :
    (∀ S T : Finset V,
      |((∑ e ∈ E, ∑ u ∈ e ∩ S, ((e.erase u) ∩ T).card : ℕ) : ℝ) -
        (((k - 1 : ℕ) : ℝ) * (d : ℝ) / (Fintype.card V : ℝ)) *
          (S.card : ℝ) * (T.card : ℝ)| ≤
        (1 - ε) * ((k - 1 : ℕ) : ℝ) * (d : ℝ) *
          Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
            (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) *
            (1 - (T.card : ℝ) / (Fintype.card V : ℝ)))) ∧
    (∀ S : Finset V,
      ε * ((k - 1 : ℕ) : ℝ) * (d : ℝ) * (S.card : ℝ) *
        (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) ≤
        ∑ e ∈ E, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ)) := by
  set n : ℕ := Fintype.card V with hn_def
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hV
  have hEML : ∀ S T : Finset V,
      |((∑ e ∈ E, ∑ u ∈ e ∩ S, ((e.erase u) ∩ T).card : ℕ) : ℝ) -
        (((k - 1 : ℕ) : ℝ) * (d : ℝ) / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ)| ≤
        (1 - ε) * ((k - 1 : ℕ) : ℝ) * (d : ℝ) *
          Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
            (1 - (S.card : ℝ) / (n : ℝ)) * (1 - (T.card : ℝ) / (n : ℝ))) := by
    intro S T
    let indS : V → ℂ := fun u => if u ∈ S then 1 else 0
    let indT : V → ℂ := fun u => if u ∈ T then 1 else 0
    let pS : ℝ := (S.card : ℝ) / (n : ℝ)
    let pT : ℝ := (T.card : ℝ) / (n : ℝ)
    let fS : V → ℂ := fun u => indS u - Complex.ofReal pS
    let fT : V → ℂ := fun u => indT u - Complex.ofReal pT
    have hS_props := centered_indicator_props hV S
    have hT_props := centered_indicator_props hV T
    have hfS0 : ∑ u : V, fS u = 0 := hS_props.1
    have hfT0 : ∑ u : V, fT u = 0 := hT_props.1
    have hcnt : ∑ u : V, indS u * adjOp E indT u =
        ((∑ e ∈ E, ∑ u ∈ e ∩ S, ((e.erase u) ∩ T).card : ℕ) : ℂ) := by
      unfold adjOp
      calc
        ∑ u : V, indS u * ∑ e ∈ E.filter (fun e => u ∈ e), ∑ v ∈ e.erase u, indT v
          = ∑ u : V, ∑ e ∈ E.filter (fun e => u ∈ e), indS u * ∑ v ∈ e.erase u, indT v :=
            Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
        _ = ∑ e ∈ E, ∑ u ∈ e, indS u * ∑ v ∈ e.erase u, indT v := sum_filter_eq E _
        _ = ∑ e ∈ E, ∑ u ∈ e ∩ S, (((e.erase u) ∩ T).card : ℂ) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            have h1 : ∑ u ∈ e, indS u * ∑ v ∈ e.erase u, indT v =
                ∑ u ∈ e.filter (fun u => u ∈ S), ∑ v ∈ e.erase u, indT v := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun u _ => ?_
              dsimp only [indS]
              split_ifs <;> simp
            rw [h1]
            have hfilt : e.filter (fun u => u ∈ S) = e ∩ S := by ext u; simp
            rw [hfilt]
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp only [indT]
            rw [← Finset.sum_filter]
            have hf2 : (e.erase u).filter (fun v => v ∈ T) = (e.erase u) ∩ T := by
              ext v; simp [and_assoc]
            rw [hf2, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ((∑ e ∈ E, ∑ u ∈ e ∩ S, ((e.erase u) ∩ T).card : ℕ) : ℂ) := by
            push_cast; rfl
    set D : ℝ := ((∑ e ∈ E, ∑ u ∈ e ∩ S, ((e.erase u) ∩ T).card : ℕ) : ℝ) -
      (((k - 1 : ℕ) : ℝ) * (d : ℝ) / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ)
    have hdiff : ∑ u : V, fS u * adjOp E fT u = (D : ℂ) := by
      have hindT : indT = fun u => fT u + (pT : ℂ) := by
        ext u; simp [fT]
      have hadjT : ∀ u : V, adjOp E indT u = adjOp E fT u +
          (((k - 1 : ℕ) * d : ℕ) : ℂ) * (pT : ℂ) := by
        intro u
        rw [hindT, adjOp_add, adjOp_const hE]
      have hindS : ∀ u : V, indS u = fS u + (pS : ℂ) := fun u => by simp [fS]
      have hexpand : ∑ u : V, indS u * adjOp E indT u =
          (∑ u : V, fS u * adjOp E fT u) +
          (((k - 1 : ℕ) * d : ℕ) : ℂ) * (pT : ℂ) * (∑ u : V, fS u) +
          (pS : ℂ) * (∑ u : V, adjOp E fT u) +
          (n : ℂ) * ((pS : ℂ) * ((((k - 1 : ℕ) * d : ℕ) : ℂ) * (pT : ℂ))) := by
        have hterm : ∀ u : V, indS u * adjOp E indT u =
            fS u * adjOp E fT u +
            (((k - 1 : ℕ) * d : ℕ) : ℂ) * (pT : ℂ) * fS u +
            (pS : ℂ) * adjOp E fT u +
            (pS : ℂ) * ((((k - 1 : ℕ) * d : ℕ) : ℂ) * (pT : ℂ)) := by
          intro u
          rw [hindS u, hadjT u]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn_def]
        ring
      have hadj_fT0 : ∑ u : V, adjOp E fT u = 0 := by
        rw [sum_adjOp hE, hfT0, mul_zero]
      rw [hfS0, hadj_fT0, mul_zero, mul_zero, add_zero, add_zero, hcnt] at hexpand
      have hmain_term : (n : ℂ) * ((pS : ℂ) * ((((k - 1 : ℕ) * d : ℕ) : ℂ) * (pT : ℂ))) =
          Complex.ofReal ((((k - 1 : ℕ) : ℝ) * (d : ℝ) / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ)) := by
        have hreal : (n : ℝ) * (pS * ((((k - 1 : ℕ) * d : ℕ) : ℝ) * pT)) =
            (((k - 1 : ℕ) : ℝ) * (d : ℝ) / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ) := by
          dsimp only [pS, pT]
          rw [Nat.cast_mul]
          have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
          first
            | linear_combination ((S.card : ℝ) * (T.card : ℝ) * (((k - 1 : ℕ) : ℝ) * (d : ℝ)) * (n : ℝ)⁻¹) * mul_inv_cancel₀ hn0
            | linear_combination ((S.card : ℝ) * (T.card : ℝ) * (((k - 1 : ℕ) : ℝ) * (d : ℝ)) / (n : ℝ)) * div_self hn0
        rw [← hreal, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
          Complex.ofReal_natCast, Complex.ofReal_natCast]
      rw [hmain_term] at hexpand
      dsimp only [D]
      rw [Complex.ofReal_sub, Complex.ofReal_natCast]
      exact eq_sub_of_add_eq hexpand.symm
    have hnorm_eq : |D| = ‖∑ u : V, fS u * adjOp E fT u‖ := by
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    change |D| ≤ _
    rw [hnorm_eq]
    have hcs := norm_sum_mul_le hV fS (adjOp E fT)
    have hsp := hSpec fT hfT0
    have hsqrt_eq : (n : ℝ) * probL2Norm fS * probL2Norm fT =
        Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
          (1 - (S.card : ℝ) / (n : ℝ)) * (1 - (T.card : ℝ) / (n : ℝ))) := by
      have hS_sq : (probL2Norm fS) ^ 2 = pS * (1 - pS) := hS_props.2
      have hT_sq : (probL2Norm fT) ^ 2 = pT * (1 - pT) := hT_props.2
      have hL_nn : 0 ≤ (n : ℝ) * probL2Norm fS * probL2Norm fT :=
        mul_nonneg (mul_nonneg (le_of_lt hn_pos) (probL2Norm_nonneg fS)) (probL2Norm_nonneg fT)
      rw [← Real.sqrt_sq hL_nn]
      congr 1
      rw [mul_pow, mul_pow, hS_sq, hT_sq]
      dsimp only [pS, pT]
      field_simp [ne_of_gt hn_pos]
    calc
      ‖∑ u : V, fS u * adjOp E fT u‖
        ≤ (n : ℝ) * probL2Norm fS * probL2Norm (adjOp E fT) := hcs
      _ ≤ (n : ℝ) * probL2Norm fS *
            ((1 - ε) * ((k - 1 : ℕ) : ℝ) * (d : ℝ) * probL2Norm fT) :=
          mul_le_mul_of_nonneg_left hsp
            (mul_nonneg (le_of_lt hn_pos) (probL2Norm_nonneg fS))
      _ = (1 - ε) * ((k - 1 : ℕ) : ℝ) * (d : ℝ) *
            ((n : ℝ) * probL2Norm fS * probL2Norm fT) := by ring
      _ = (1 - ε) * ((k - 1 : ℕ) : ℝ) * (d : ℝ) *
            Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
              (1 - (S.card : ℝ) / (n : ℝ)) * (1 - (T.card : ℝ) / (n : ℝ))) := by
          rw [hsqrt_eq]
  refine ⟨hEML, ?_⟩
  intro S
  have hSS := (abs_le.mp (hEML S S)).2
  have hsqrt_SS : Real.sqrt ((S.card : ℝ) * (S.card : ℝ) *
      (1 - (S.card : ℝ) / (n : ℝ)) * (1 - (S.card : ℝ) / (n : ℝ))) =
      (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) := by
    have hnn : 0 ≤ (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) := by
      have h1 : (S.card : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hn_pos).mpr (by exact_mod_cast Finset.card_le_univ S)
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1)
    rw [show (S.card : ℝ) * (S.card : ℝ) *
        (1 - (S.card : ℝ) / (n : ℝ)) * (1 - (S.card : ℝ) / (n : ℝ)) =
        ((S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ))) ^ 2 by ring]
    exact Real.sqrt_sq hnn
  rw [hsqrt_SS] at hSS
  have hdegS : ∑ e ∈ E, ((e ∩ S).card : ℝ) = (d : ℝ) * (S.card : ℝ) := by
    have hnat : ∑ e ∈ E, (e ∩ S).card = d * S.card := by
      have h1 := sum_filter_eq E (fun (_ : Finset V) (u : V) => if u ∈ S then (1 : ℕ) else 0)
      have hL : ∑ u : V, ∑ _e ∈ E.filter (fun e => u ∈ e), (if u ∈ S then (1 : ℕ) else 0) =
          d * S.card := by
        have hstep : ∀ u : V,
            ∑ _e ∈ E.filter (fun e => u ∈ e), (if u ∈ S then (1 : ℕ) else 0) =
              if u ∈ S then d else 0 := by
          intro u
          split_ifs
          · simp [hE.2 u]
          · simp
        rw [Finset.sum_congr rfl fun u _ => hstep u, ← Finset.sum_filter]
        have : Finset.univ.filter (fun u => u ∈ S) = S := by ext u; simp
        rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
      have hR : ∑ e ∈ E, ∑ u ∈ e, (if u ∈ S then (1 : ℕ) else 0) = ∑ e ∈ E, (e ∩ S).card := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter]
        have : e.filter (fun u => u ∈ S) = e ∩ S := by ext u; simp
        rw [this, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    exact_mod_cast hnat
  have hcut_eq : ∑ e ∈ E, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ) =
      ((k - 1 : ℕ) : ℝ) * (d : ℝ) * (S.card : ℝ) -
        ((∑ e ∈ E, ∑ u ∈ e ∩ S, ((e.erase u) ∩ S).card : ℕ) : ℝ) := by
    have hper : ∀ e ∈ E, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ) =
        ((k - 1 : ℕ) : ℝ) * ((e ∩ S).card : ℝ) -
          ((∑ u ∈ e ∩ S, ((e.erase u) ∩ S).card : ℕ) : ℝ) := by
      intro e he
      have hcard : e.card = k := hE.1 e he
      have hpart : (e ∩ S).card + (e \ S).card = k := by
        rw [← hcard, Finset.card_inter_add_card_sdiff]
      have hinner : ∑ u ∈ e ∩ S, ((e.erase u) ∩ S).card = (e ∩ S).card * ((e ∩ S).card - 1) := by
        have h1 : ∀ u ∈ e ∩ S, ((e.erase u) ∩ S).card = (e ∩ S).card - 1 := by
          intro u hu
          have heq : (e.erase u) ∩ S = (e ∩ S).erase u := by
            ext v
            simp only [Finset.mem_inter, Finset.mem_erase]
            tauto
          rw [heq, Finset.card_erase_of_mem hu]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
      rw [hinner]
      cases hcs : (e ∩ S).card with
      | zero => simp
      | succ m =>
        have hk' : 1 ≤ k := by omega
        have hm' : m + 1 ≤ k := by omega
        have hsdiff : ((e \ S).card : ℝ) = (k : ℝ) - ((m + 1 : ℕ) : ℝ) := by
          have : (e \ S).card = k - (m + 1) := by omega
          rw [this, Nat.cast_sub hm']
        rw [hsdiff, Nat.add_sub_cancel, Nat.cast_sub hk', Nat.cast_one]
        push_cast
        ring
    rw [Finset.sum_congr rfl hper, Finset.sum_sub_distrib, ← Finset.mul_sum, hdegS]
    push_cast
    ring
  rw [hcut_eq]
  have hrew : ((k - 1 : ℕ) : ℝ) * (d : ℝ) * (S.card : ℝ) -
      (((k - 1 : ℕ) : ℝ) * (d : ℝ) / (n : ℝ)) * (S.card : ℝ) * (S.card : ℝ) -
      (1 - ε) * ((k - 1 : ℕ) : ℝ) * (d : ℝ) *
        ((S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ))) =
      ε * ((k - 1 : ℕ) : ℝ) * (d : ℝ) * (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) := by
    field_simp [ne_of_gt hn_pos]
    ring
  linarith

end OMA.S_mo_388758

open OMA.S_mo_388758 in
theorem oma_root_main_mo_388758 : type_of% @OMA.S_mo_388758.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _ hV d E hE ε
    exact part1 hV d E hE ε
  · intro V _ _ k d hk3 hd1 hn1 hn2 E hE
    exact part2 k d hk3 hd1 hn1 hn2 E hE
  · intro V _ _ hV k d hk E hE
    exact part3 hV k d hk E hE
  · intro V _ _ hV k d hk E hE ε hSpec
    exact part4 hV k d hk E hE ε hSpec

open OMA.S_mo_388758 in
theorem OMA.solution : OMA.R_mo_388758_R1.H2 := by
  intro V _ _ k d hk3 hd1 hn1 E hE e₀ he₀
  set n : ℕ := Fintype.card V with hn_def
  have hkn : k < n := by
    -- (part2 used `nlinarith` here with its extra hypothesis hn2 in context; explicit chain instead)
    have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    have hkd : k ^ 2 ≤ k ^ 2 * d := Nat.le_mul_of_pos_right (k ^ 2) (by omega)
    have h6 : k ^ 2 * d ≤ 6 * k ^ 2 * d := by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left (k ^ 2 * d) (by norm_num)
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hEcard_eq : E.card * k = n * d := card_mul_eq_card_mul hE
  have he₀_card : e₀.card = k := hE.1 e₀ he₀
  let r : ℝ := (k : ℝ) / (n : ℝ)
  have hr0 : 0 ≤ r := div_nonneg (le_of_lt hk_pos) (le_of_lt hn_pos)
  have hr1 : r ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast le_of_lt hkn)
  let g : V → ℝ := fun v => if v ∈ e₀ then 1 - r else -r
  let f : V → ℂ := fun v => (g v : ℂ)
  have hsum0 : ∑ v : V, f v = 0 := by
    have hsum_g : ∑ v : V, g v = 0 := by
      have hsplit : ∑ v : V, g v =
          (∑ v ∈ e₀, (1 - r)) + ∑ v ∈ Finset.univ \ e₀, (-r) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ e₀), add_comm]
        congr 1
        · exact Finset.sum_congr rfl fun v hv => by simp [g, hv]
        · exact Finset.sum_congr rfl fun v hv => by
            have hnv : v ∉ e₀ := (Finset.mem_sdiff.mp hv).2
            simp [g, hnv]
      rw [hsplit, Finset.sum_const, Finset.sum_const, card_univ_sdiff,
        ← hn_def, he₀_card, nsmul_eq_mul, nsmul_eq_mul,
        Nat.cast_sub (le_of_lt hkn)]
      dsimp only [r]
      field_simp [ne_of_gt hn_pos]
      ring
    show ∑ v : V, (g v : ℂ) = 0
    rw [← Complex.ofReal_sum, hsum_g, Complex.ofReal_zero]
  have hnorm_sq : (probL2Norm f) ^ 2 ≤ r := by
    rw [probL2Norm_sq, ← hn_def]
    have hsum_sq : ∑ v : V, ‖f v‖ ^ 2 = (k : ℝ) * (1 - r) ^ 2 + ((n - k : ℕ) : ℝ) * r ^ 2 := by
      have hsplit : ∑ v : V, ‖f v‖ ^ 2 =
          (∑ v ∈ e₀, (1 - r) ^ 2) + ∑ v ∈ Finset.univ \ e₀, r ^ 2 := by
        rw [← Finset.sum_sdiff (Finset.subset_univ e₀), add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun v hv => ?_
          have hfv : f v = ((1 - r : ℝ) : ℂ) := by simp [f, g, hv]
          rw [hfv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · refine Finset.sum_congr rfl fun v hv => ?_
          have hnv : v ∉ e₀ := (Finset.mem_sdiff.mp hv).2
          have hfv : f v = ((-r : ℝ) : ℂ) := by simp [f, g, hnv]
          rw [hfv, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
      rw [hsplit, Finset.sum_const, Finset.sum_const, card_univ_sdiff,
        ← hn_def, he₀_card, nsmul_eq_mul, nsmul_eq_mul]
    rw [hsum_sq, Nat.cast_sub (le_of_lt hkn)]
    have heq : ((k : ℝ) * (1 - r) ^ 2 + ((n : ℝ) - (k : ℝ)) * r ^ 2) / (n : ℝ) =
        r - r ^ 2 := by
      dsimp only [r]
      field_simp [ne_of_gt hn_pos]
      ring
    rw [heq]
    nlinarith [sq_nonneg r]
  -- Step B: 1/2 < ‖∑ e ∈ E, ∏ v ∈ e, f v‖
  have hre_eq : (∑ e ∈ E, ∏ v ∈ e, f v).re = ∑ e ∈ E, ∏ v ∈ e, g v := by
    have hcast : ∑ e ∈ E, ∏ v ∈ e, f v = ((∑ e ∈ E, ∏ v ∈ e, g v : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Complex.ofReal_prod]
    rw [hcast, Complex.ofReal_re]
  have hre_gt : (1 / 2 : ℝ) < ∑ e ∈ E, ∏ v ∈ e, g v := by
    rw [← Finset.add_sum_erase E _ he₀]
    -- Main term e = e₀
    have hmain : 1 - (k : ℝ) * r ≤ ∏ v ∈ e₀, g v := by
      have : ∏ v ∈ e₀, g v = (1 - r) ^ k := by
        calc
          ∏ v ∈ e₀, g v = ∏ _v ∈ e₀, (1 - r) :=
            Finset.prod_congr rfl fun v hv => by simp [g, hv]
          _ = (1 - r) ^ e₀.card := Finset.prod_const _
          _ = (1 - r) ^ k := by rw [he₀_card]
      rw [this]
      exact bernoulli_sub r hr1 k
    -- Split E.erase e₀ into intersecting and disjoint edges
    set Ehit := (E.erase e₀).filter (fun e => ¬ Disjoint e e₀)
    set Edisj := (E.erase e₀).filter (fun e => Disjoint e e₀)
    have hsplitE : ∑ e ∈ E.erase e₀, ∏ v ∈ e, g v =
        (∑ e ∈ Ehit, ∏ v ∈ e, g v) + ∑ e ∈ Edisj, ∏ v ∈ e, g v := by
      rw [← Finset.sum_filter_add_sum_filter_not (E.erase e₀) (fun e => ¬ Disjoint e e₀)]
      congr 2
      ext e
      simp [Edisj]
    have hg_le1 : ∀ v : V, |g v| ≤ 1 := by
      intro v
      dsimp only [g]
      split_ifs
      · rw [abs_of_nonneg (sub_nonneg.mpr hr1)]; linarith
      · rw [abs_neg, abs_of_nonneg hr0]; exact hr1
    -- Bound intersecting edges
    have hhit_bound : |∑ e ∈ Ehit, ∏ v ∈ e, g v| ≤ (k : ℝ) * (d : ℝ) * r := by
      have hterm : ∀ e ∈ Ehit, |∏ v ∈ e, g v| ≤ r := by
        intro e he
        have he' : e ∈ E.erase e₀ := (Finset.mem_filter.mp he).1
        have hne : e ≠ e₀ := (Finset.mem_erase.mp he').1
        have heE : e ∈ E := Finset.mem_of_mem_erase he'
        have hex : ∃ w ∈ e, w ∉ e₀ := by
          by_contra hall
          push Not at hall
          have hsub : e ⊆ e₀ := hall
          have heq : e = e₀ := Finset.eq_of_subset_of_card_le hsub
            (by rw [hE.1 e heE, he₀_card])
          exact hne heq
        rcases hex with ⟨w, hwe, hnw⟩
        exact abs_prod_le_of_exists e g r hr0 (fun v _ => hg_le1 v)
          ⟨w, hwe, by simp [g, hnw, abs_of_nonneg hr0]⟩
      have hcard_hit : Ehit.card ≤ k * d := by
        have hsub : Ehit ⊆ e₀.biUnion (fun v => E.filter (fun e => v ∈ e)) := by
          intro e he
          rw [Finset.mem_filter] at he
          have hnd : ¬ Disjoint e e₀ := he.2
          rw [Finset.not_disjoint_iff] at hnd
          rcases hnd with ⟨v, hve, hve₀⟩
          exact Finset.mem_biUnion.mpr ⟨v, hve₀, Finset.mem_filter.mpr
            ⟨Finset.mem_of_mem_erase he.1, hve⟩⟩
        calc
          Ehit.card ≤ (e₀.biUnion (fun v => E.filter (fun e => v ∈ e))).card :=
            Finset.card_le_card hsub
          _ ≤ ∑ v ∈ e₀, (E.filter (fun e => v ∈ e)).card := Finset.card_biUnion_le
          _ = ∑ _v ∈ e₀, d := Finset.sum_congr rfl fun v _ => hE.2 v
          _ = k * d := by rw [Finset.sum_const, he₀_card, smul_eq_mul]
      calc
        |∑ e ∈ Ehit, ∏ v ∈ e, g v| ≤ ∑ e ∈ Ehit, |∏ v ∈ e, g v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e ∈ Ehit, r := Finset.sum_le_sum hterm
        _ = (Ehit.card : ℝ) * r := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k * d : ℕ) : ℝ) * r :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_hit) hr0
        _ = (k : ℝ) * (d : ℝ) * r := by push_cast; ring
    -- Bound disjoint edges
    have hdisj_bound : |∑ e ∈ Edisj, ∏ v ∈ e, g v| ≤ (k : ℝ) * (d : ℝ) * r := by
      have hterm : ∀ e ∈ Edisj, |∏ v ∈ e, g v| ≤ r ^ k := by
        intro e he
        have heE : e ∈ E := Finset.mem_of_mem_erase (Finset.mem_filter.mp he).1
        have hdisj : Disjoint e e₀ := (Finset.mem_filter.mp he).2
        rw [Finset.abs_prod]
        have : ∏ v ∈ e, |g v| = ∏ _v ∈ e, r := by
          refine Finset.prod_congr rfl fun v hv => ?_
          have hnv : v ∉ e₀ := Finset.disjoint_left.mp hdisj hv
          simp [g, hnv, abs_of_nonneg hr0]
        rw [this, Finset.prod_const, hE.1 e heE]
      have hcard_disj : Edisj.card ≤ E.card :=
        Finset.card_le_card (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset _ _))
      have hEcard_real : (E.card : ℝ) = (d : ℝ) * (n : ℝ) / (k : ℝ) := by
        have : (E.card : ℝ) * (k : ℝ) = (n : ℝ) * (d : ℝ) := by exact_mod_cast hEcard_eq
        field_simp [ne_of_gt hk_pos]
        linarith
      have hr_pow : r ^ (k - 1) ≤ r := by
        calc
          r ^ (k - 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1 (by omega)
          _ = r := pow_one r
      calc
        |∑ e ∈ Edisj, ∏ v ∈ e, g v| ≤ ∑ e ∈ Edisj, |∏ v ∈ e, g v| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e ∈ Edisj, r ^ k := Finset.sum_le_sum hterm
        _ = (Edisj.card : ℝ) * r ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (E.card : ℝ) * r ^ k :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_disj) (pow_nonneg hr0 k)
        _ = (d : ℝ) * r ^ (k - 1) := by
          have hrk : r ^ k = r ^ (k - 1) * r := by
            rw [← pow_succ, show (k - 1) + 1 = k by omega]
          rw [hEcard_real, hrk]
          dsimp only [r]
          field_simp [ne_of_gt hk_pos, ne_of_gt hn_pos]
        _ ≤ (d : ℝ) * r := mul_le_mul_of_nonneg_left hr_pow (Nat.cast_nonneg d)
        _ ≤ (k : ℝ) * (d : ℝ) * r := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr0]
    have hhit_lo : -((k : ℝ) * (d : ℝ) * r) ≤ ∑ e ∈ Ehit, ∏ v ∈ e, g v :=
      neg_le_of_abs_le hhit_bound
    have hdisj_lo : -((k : ℝ) * (d : ℝ) * r) ≤ ∑ e ∈ Edisj, ∏ v ∈ e, g v :=
      neg_le_of_abs_le hdisj_bound
    have h3 : (k : ℝ) * r + 2 * ((k : ℝ) * (d : ℝ) * r) < 1 / 2 := by
      have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hstep : (k : ℝ) * r + 2 * ((k : ℝ) * (d : ℝ) * r) ≤ 3 * (k : ℝ) * (d : ℝ) * r := by
        nlinarith [mul_nonneg (le_of_lt hk_pos) hr0]
      have hstep2 : 3 * (k : ℝ) * (d : ℝ) * r < 1 / 2 := by
        dsimp only [r]
        rw [show 3 * (k : ℝ) * (d : ℝ) * ((k : ℝ) / (n : ℝ)) =
          (3 * (k : ℝ) ^ 2 * (d : ℝ)) / (n : ℝ) by ring]
        rw [div_lt_iff₀ hn_pos]
        have hn1' : (6 * k ^ 2 * d : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        linarith
      linarith
    rw [hsplitE]
    linarith
  have hnorm_gt : (1 / 2 : ℝ) < ‖∑ e ∈ E, ∏ v ∈ e, f v‖ :=
    lt_of_lt_of_le hre_gt (hre_eq ▸ Complex.re_le_norm _)
  intro fH
  have hfH : fH = f := by
    funext v
    by_cases hv : v ∈ e₀
    · simp [fH, f, g, r, hv]
    · simp [fH, f, g, r, hv]
  rw [hfH]
  exact ⟨hsum0, le_trans (le_abs_self _) (Real.abs_le_sqrt hnorm_sq), hnorm_gt⟩
