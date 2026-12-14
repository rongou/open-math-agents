import OMAStatements.S_mo_444826
open Function
open Finset

/-!
The strict monotonicity argument is retained from alireza-karimi,
antigravity and Gemini 4 Neon, PR #52153. The convergence proof formalizes
Fedor Petrov's final-factor argument from CHUAKS's MathOverflow question
444826, with an elementary bound on the limiting product.
-/

namespace OMA_mo_444826

open OMA.S_mo_444826 Filter
open scoped Topology

private noncomputable def factor (t : ℝ) (n k : ℕ) : ℝ :=
  ((n : ℝ) ^ t - ((k : ℝ) ^ t + ((k : ℝ) + 1) ^ t) / 2) / ((n : ℝ) ^ t - (k : ℝ) ^ t)

private lemma A_eq_prod_factor (n : ℕ) (t : ℝ) :
    A n t = ∏ k ∈ range n, factor t n k := rfl

private lemma rpow_lt_rpow_nat {t : ℝ} (ht : 0 < t) {k n : ℕ} (hkn : k < n) :
    (k : ℝ) ^ t < (n : ℝ) ^ t :=
  Real.rpow_lt_rpow (Nat.cast_nonneg k) (Nat.cast_lt.mpr hkn) ht

private lemma factor_pos {t : ℝ} (ht : 0 < t) {n k : ℕ} (hkn : k < n) :
    0 < factor t n k := by
  unfold factor
  have h1 : (k : ℝ) ^ t < (n : ℝ) ^ t := rpow_lt_rpow_nat ht hkn
  have h2 : ((k : ℝ) + 1) ^ t ≤ (n : ℝ) ^ t := by
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    rw [Nat.cast_add, Nat.cast_one] at hk1
    exact Real.rpow_le_rpow (by positivity) hk1 ht.le
  exact div_pos (by linarith) (by linarith)

private lemma factor_le_one {t : ℝ} (ht : 0 < t) {n k : ℕ} (hkn : k < n) :
    factor t n k ≤ 1 := by
  unfold factor
  have h1 : (k : ℝ) ^ t < (n : ℝ) ^ t := rpow_lt_rpow_nat ht hkn
  have h2 : (k : ℝ) ^ t ≤ ((k : ℝ) + 1) ^ t :=
    Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) ht.le
  rw [div_le_one (by linarith)]
  linarith

private lemma factor_last {t : ℝ} (ht : 0 < t) (m : ℕ) :
    factor t (m + 1) m = 1 / 2 := by
  unfold factor
  have hpos : 0 < ((m + 1 : ℕ) : ℝ) ^ t - (m : ℝ) ^ t :=
    sub_pos.mpr (rpow_lt_rpow_nat ht (Nat.lt_succ_self m))
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
  rw [hcast] at hpos ⊢
  field_simp [hpos.ne']
  ring

private lemma factor_zero_lt_one {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    factor t n 0 < 1 := by
  unfold factor
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ t := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) t
  rw [Nat.cast_zero, Real.zero_rpow ht.ne', zero_add, zero_add, Real.one_rpow, sub_zero,
    div_lt_one hn_pos]
  linarith

private lemma A_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < A n t := by
  rw [A_eq_prod_factor]
  exact prod_pos fun k hk => factor_pos ht (mem_range.mp hk)

private lemma factor_eq_half_sum {t : ℝ} (n k : ℕ) :
    factor t n k =
      (((n : ℝ) ^ t - (k : ℝ) ^ t) + ((n : ℝ) ^ t - ((k + 1 : ℕ) : ℝ) ^ t)) /
        (2 * ((n : ℝ) ^ t - (k : ℝ) ^ t)) := by
  unfold factor
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  rw [hcast, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

private lemma factor_eq_one_sub {t : ℝ} (ht : 0 < t) {n k : ℕ} (hkn : k < n) :
    factor t n k =
      1 - (((k : ℝ) + 1) ^ t - (k : ℝ) ^ t) / (2 * ((n : ℝ) ^ t - (k : ℝ) ^ t)) := by
  unfold factor
  have hpos : (n : ℝ) ^ t - (k : ℝ) ^ t ≠ 0 :=
    (sub_pos.mpr (rpow_lt_rpow_nat ht hkn)).ne'
  field_simp [hpos]
  ring

/-! ### Derivative & monotonicity helpers for `x ↦ (x + 1)^p - x^p` -/

private lemma hasDerivAt_rpow_step (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => (u + 1) ^ p - u ^ p)
      (p * ((x + 1) ^ (p - 1) - x ^ (p - 1))) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun u : ℝ => (u + 1) ^ p) (p * (x + 1) ^ (p - 1)) x := by
    have := ((hasDerivAt_id x).add_const (1 : ℝ)).rpow_const (p := p) (Or.inl hx1)
    simpa only [id, one_mul] using this
  have h2 : HasDerivAt (fun u : ℝ => u ^ p) (p * x ^ (p - 1)) x := by
    have := (hasDerivAt_id x).rpow_const (p := p) (Or.inl hx.ne')
    simpa only [id, one_mul] using this
  have hsub : HasDerivAt (fun u : ℝ => (u + 1) ^ p - u ^ p)
      (p * (x + 1) ^ (p - 1) - p * x ^ (p - 1)) x := h1.sub h2
  have heq : p * (x + 1) ^ (p - 1) - p * x ^ (p - 1) =
      p * ((x + 1) ^ (p - 1) - x ^ (p - 1)) := by ring
  rwa [heq] at hsub

private lemma rpow_step_antitone {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    AntitoneOn (fun x : ℝ => (x + 1) ^ t - x ^ t) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact ((continuous_id.add continuous_const).rpow_const fun _ => Or.inr ht0.le).continuousOn.sub
      (continuous_id.rpow_const fun _ => Or.inr ht0.le).continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_rpow_step t hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_rpow_step t hx).deriv]
    have hle : (x + 1) ^ (t - 1) ≤ x ^ (t - 1) :=
      Real.rpow_le_rpow_of_nonpos hx (by linarith [Set.mem_Ioi.mp hx]) (by linarith)
    nlinarith

/-! ### Part 1A: Strict decrease for `0 < t ≤ 1` via exact telescoping bound -/

private lemma prod_div_telescope (H : ℕ → ℝ) :
    ∀ m : ℕ, (∀ k ≤ m, H k ≠ 0) → ∏ k ∈ range m, H k / H (k + 1) = H 0 / H m
  | 0, hH => by simp [div_self (hH 0 le_rfl)]
  | m + 1, hH => by
    rw [prod_range_succ, prod_div_telescope H m (fun k hk => hH k (by omega))]
    have hm : H m ≠ 0 := hH m (Nat.le_succ m)
    have hm1 : H (m + 1) ≠ 0 := hH (m + 1) le_rfl
    field_simp [hm, hm1]

private lemma step_ratio_le_telescope {d h Δ : ℝ} (hd : 0 < d) (hΔ : 0 < Δ) (hΔh : Δ ≤ h) :
    (((d + h + Δ) + (d + Δ)) / (2 * (d + h + Δ))) /
      (((d + h) + d) / (2 * (d + h))) ≤
    ((2 * (d + h) + Δ) / (2 * (d + h) + 2 * Δ)) /
      ((2 * d + Δ) / (2 * d + 2 * Δ)) := by
  have hh : 0 < h := lt_of_lt_of_le hΔ hΔh
  have h1 : 0 < 2 * (d + h + Δ) := by linarith
  have h2 : 0 < 2 * (d + h) := by linarith
  have h3 : 0 < (d + h) + d := by linarith
  have h4 : 0 < 2 * (d + h) + 2 * Δ := by linarith
  have h5 : 0 < 2 * d + 2 * Δ := by linarith
  have h6 : 0 < 2 * d + Δ := by linarith
  rw [← sub_nonneg]
  have hid :
      ((2 * (d + h) + Δ) / (2 * (d + h) + 2 * Δ)) / ((2 * d + Δ) / (2 * d + 2 * Δ)) -
      (((d + h + Δ) + (d + Δ)) / (2 * (d + h + Δ))) / (((d + h) + d) / (2 * (d + h))) =
      Δ * h * (h - Δ) / ((Δ + 2 * d) * (2 * d + h) * (Δ + d + h)) := by
    field_simp [h1.ne', h2.ne', h3.ne', h4.ne', h5.ne', h6.ne']
    ring
  rw [hid]
  exact div_nonneg (mul_nonneg (mul_nonneg hΔ.le hh.le) (sub_nonneg.mpr hΔh))
    (by positivity)

private lemma A_succ_lt_of_le_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) : A (n + 1) t < A n t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let b : ℕ → ℝ := fun k => (k : ℝ) ^ t
  let d : ℕ → ℝ := fun k => b (m + 1) - b k
  let Δ : ℝ := b (m + 2) - b (m + 1)
  have hΔ : 0 < Δ := sub_pos.mpr (rpow_lt_rpow_nat ht0 (Nat.lt_succ_self (m + 1)))
  have hstep : ∀ k ≤ m, Δ ≤ b (k + 1) - b k := by
    intro k hkm
    have hanti := rpow_step_antitone ht0 ht1
      (Set.mem_Ici.mpr (Nat.cast_nonneg k))
      (Set.mem_Ici.mpr (Nat.cast_nonneg (m + 1)))
      (Nat.cast_le.mpr (by omega))
    have h1 : b (k + 1) - b k = ((k : ℝ) + 1) ^ t - (k : ℝ) ^ t := by
      simp [b, Nat.cast_add, Nat.cast_one]
    have h2 : Δ = (((m + 1 : ℕ) : ℝ) + 1) ^ t - ((m + 1 : ℕ) : ℝ) ^ t := by
      simp only [Δ, b]
      have : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this]
    rw [h1, h2]
    exact hanti
  let H : ℕ → ℝ := fun k => (2 * d k + Δ) / (2 * d k + 2 * Δ)
  have hd_pos : ∀ k ≤ m, 0 < d k := fun k hkm =>
    sub_pos.mpr (rpow_lt_rpow_nat ht0 (by omega))
  have hH_pos : ∀ k ≤ m, 0 < H k := fun k hkm => by
    have := hd_pos k hkm
    exact div_pos (by linarith) (by linarith)
  have hratio_eq : A (m + 2) t / A (m + 1) t =
      (∏ k ∈ range m, factor t (m + 2) k / factor t (m + 1) k) * factor t (m + 2) m := by
    rw [A_eq_prod_factor, A_eq_prod_factor]
    have hnum : ∏ k ∈ range (m + 2), factor t (m + 2) k =
        (∏ k ∈ range m, factor t (m + 2) k) * factor t (m + 2) m * (1 / 2) := by
      rw [prod_range_succ, factor_last ht0 (m + 1), prod_range_succ]
    have hden : ∏ k ∈ range (m + 1), factor t (m + 1) k =
        (∏ k ∈ range m, factor t (m + 1) k) * (1 / 2) := by
      rw [prod_range_succ, factor_last ht0 m]
    rw [hnum, hden, prod_div_distrib]
    have hprod_ne : (∏ k ∈ range m, factor t (m + 1) k) ≠ 0 :=
      (prod_pos fun k hk => factor_pos ht0 (by have := mem_range.mp hk; omega)).ne'
    field_simp [hprod_ne]
  have hprod_le : ∏ k ∈ range m, factor t (m + 2) k / factor t (m + 1) k ≤ H 0 / H m := by
    rw [← prod_div_telescope H m (fun k hk => (hH_pos k hk).ne')]
    refine Finset.prod_le_prod (fun k hk => ?_) (fun k hk => ?_)
    · have hkm := mem_range.mp hk
      exact div_nonneg (factor_pos ht0 (by omega)).le (factor_pos ht0 (by omega)).le
    · have hkm := mem_range.mp hk
      have hdk1 : 0 < d (k + 1) := hd_pos (k + 1) (by omega)
      have hhk : Δ ≤ b (k + 1) - b k := hstep k (by omega)
      have htel := step_ratio_le_telescope hdk1 hΔ hhk
      have hdk_eq : d k = d (k + 1) + (b (k + 1) - b k) := by dsimp only [d]; ring
      have hek_eq : b (m + 2) - b k = d (k + 1) + (b (k + 1) - b k) + Δ := by
        dsimp only [d, Δ]; ring
      have hek1_eq : b (m + 2) - b (k + 1) = d (k + 1) + Δ := by
        dsimp only [d, Δ]; ring
      have hf1 : factor t (m + 2) k =
          ((d (k + 1) + (b (k + 1) - b k) + Δ) + (d (k + 1) + Δ)) /
            (2 * (d (k + 1) + (b (k + 1) - b k) + Δ)) := by
        rw [factor_eq_half_sum]
        change (b (m + 2) - b k + (b (m + 2) - b (k + 1))) / (2 * (b (m + 2) - b k)) = _
        rw [hek_eq, hek1_eq]
      have hf2 : factor t (m + 1) k =
          ((d (k + 1) + (b (k + 1) - b k)) + d (k + 1)) /
            (2 * (d (k + 1) + (b (k + 1) - b k))) := by
        rw [factor_eq_half_sum]
        change (d k + d (k + 1)) / (2 * d k) = _
        rw [hdk_eq]
      have hHk : H k = (2 * (d (k + 1) + (b (k + 1) - b k)) + Δ) /
          (2 * (d (k + 1) + (b (k + 1) - b k)) + 2 * Δ) := by
        dsimp only [H]; rw [hdk_eq]
      rw [hf1, hf2, hHk]
      exact htel
  have hextra_le : factor t (m + 2) m ≤ H m := by
    rw [factor_eq_half_sum]
    have h1 : b (m + 2) - b m = d m + Δ := by dsimp only [d, Δ]; ring
    have h2 : b (m + 2) - b (m + 1) = Δ := rfl
    change (b (m + 2) - b m + (b (m + 2) - b (m + 1))) / (2 * (b (m + 2) - b m)) ≤ H m
    rw [h1, h2]
    dsimp only [H]
    have hdm : Δ ≤ d m := hstep m le_rfl
    have hden_pos : 0 < 2 * d m + 2 * Δ := by linarith [hd_pos m le_rfl]
    have : 2 * (d m + Δ) = 2 * d m + 2 * Δ := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  have hH0_lt : H 0 < 1 := by
    dsimp only [H]
    rw [div_lt_one (by linarith [hd_pos 0 (Nat.zero_le m)])]
    linarith
  have hratio_lt : A (m + 2) t / A (m + 1) t < 1 := by
    rw [hratio_eq]
    calc
      (∏ k ∈ range m, factor t (m + 2) k / factor t (m + 1) k) * factor t (m + 2) m
          ≤ (H 0 / H m) * H m :=
            mul_le_mul hprod_le hextra_le
              (factor_pos ht0 (by omega)).le (div_nonneg (hH_pos 0 (Nat.zero_le m)).le (hH_pos m le_rfl).le)
      _ = H 0 := div_mul_cancel₀ _ (hH_pos m le_rfl).ne'
      _ < 1 := hH0_lt
  exact (div_lt_one (A_pos ht0 (m + 1))).mp hratio_lt

/-! ### Part 1B: Strict decrease for `1 ≤ t` via log-concavity of `g(x) = (x+1)^t - x^t` -/

private lemma g_pos {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) : 0 < (x + 1) ^ t - x ^ t :=
  sub_pos.mpr (Real.rpow_lt_rpow hx (by linarith) ht)

private lemma log_deriv_g_antitone {t : ℝ} (ht : 1 ≤ t) :
    AntitoneOn
      (fun x : ℝ => (t * ((x + 1) ^ (t - 1) - x ^ (t - 1))) / ((x + 1) ^ t - x ^ t))
      (Set.Ioi 0) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let g : ℝ → ℝ := fun x => (x + 1) ^ t - x ^ t
  let g' : ℝ → ℝ := fun x => t * ((x + 1) ^ (t - 1) - x ^ (t - 1))
  let g'' : ℝ → ℝ := fun x => t * (t - 1) * ((x + 1) ^ (t - 2) - x ^ (t - 2))
  have hdg : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' x) x :=
    fun x hx => hasDerivAt_rpow_step t hx
  have hdg' : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g' (g'' x) x := by
    intro x hx
    have h1 := (hasDerivAt_rpow_step (t - 1) hx).const_mul t
    have hsub : t - 1 - 1 = t - 2 := by ring
    have heq : t * ((t - 1) * ((x + 1) ^ (t - 1 - 1) - x ^ (t - 1 - 1))) = g'' x := by
      dsimp only [g'']; rw [hsub]; ring
    rwa [heq] at h1
  have hdq : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun u => g' u / g u) ((g'' x * g x - g' x * g' x) / (g x) ^ 2) x := by
    intro x hx
    have hgx : g x ≠ 0 := (g_pos ht0 (le_of_lt hx)).ne'
    exact (hdg' x hx).div (hdg x hx) hgx
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro x hx
    exact (hdq x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hdq x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hdq x hx).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    let s : ℝ := (x + 1) / x
    have hxpos : 0 < x := hx
    have hspos : 0 < s := div_pos (by linarith) hxpos
    have hx1 : x + 1 = s * x := by
      dsimp only [s]; field_simp [hxpos.ne']
    have hrpow_s : ∀ a : ℝ, (x + 1) ^ a = s ^ a * x ^ a := fun a => by
      rw [hx1, Real.mul_rpow hspos.le hxpos.le]
    have hgx_eq : g x = x ^ t * (s ^ t - 1) := by
      dsimp only [g]; rw [hrpow_s t]; ring
    have hg'x_eq : g' x = t * x ^ (t - 1) * (s ^ (t - 1) - 1) := by
      dsimp only [g']; rw [hrpow_s (t - 1)]; ring
    have hg''x_eq : g'' x = t * (t - 1) * x ^ (t - 2) * (s ^ (t - 2) - 1) := by
      dsimp only [g'']; rw [hrpow_s (t - 2)]; ring
    have hxp1 : x ^ (t - 2) * x ^ t = x ^ (2 * t - 2) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    have hxp2 : x ^ (t - 1) * x ^ (t - 1) = x ^ (2 * t - 2) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    have hst : s ^ t = s ^ (t - 2) * s ^ 2 := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add hspos]; congr 1; push_cast; ring
    have hst1 : s ^ (t - 1) = s ^ (t - 2) * s := by
      calc
        s ^ (t - 1) = s ^ ((t - 2) + 1) := by congr 1; ring
        _ = s ^ (t - 2) * s ^ (1 : ℝ) := Real.rpow_add hspos (t - 2) 1
        _ = s ^ (t - 2) * s := by rw [Real.rpow_one]
    have hnum : g'' x * g x - g' x * g' x =
        t * x ^ (2 * t - 2) *
          (-(s ^ (t - 2) * s - 1) ^ 2 - (t - 1) * s ^ (t - 2) * (s - 1) ^ 2) := by
      rw [hg''x_eq, hgx_eq, hg'x_eq]
      calc
        t * (t - 1) * x ^ (t - 2) * (s ^ (t - 2) - 1) * (x ^ t * (s ^ t - 1)) -
            t * x ^ (t - 1) * (s ^ (t - 1) - 1) * (t * x ^ (t - 1) * (s ^ (t - 1) - 1))
            = t * (x ^ (t - 2) * x ^ t) * ((t - 1) * (s ^ (t - 2) - 1) * (s ^ t - 1)) -
              t * (x ^ (t - 1) * x ^ (t - 1)) * (t * (s ^ (t - 1) - 1) ^ 2) := by ring
        _ = t * x ^ (2 * t - 2) *
              ((t - 1) * (s ^ (t - 2) - 1) * (s ^ t - 1) - t * (s ^ (t - 1) - 1) ^ 2) := by
              rw [hxp1, hxp2]; ring
        _ = t * x ^ (2 * t - 2) *
              (-(s ^ (t - 2) * s - 1) ^ 2 - (t - 1) * s ^ (t - 2) * (s - 1) ^ 2) := by
              rw [hst, hst1]; ring
    rw [hnum]
    have hfac1 : 0 ≤ t * x ^ (2 * t - 2) := by positivity
    have hfac2 : -(s ^ (t - 2) * s - 1) ^ 2 - (t - 1) * s ^ (t - 2) * (s - 1) ^ 2 ≤ 0 := by
      have ha : 0 ≤ (s ^ (t - 2) * s - 1) ^ 2 := sq_nonneg _
      have hb : 0 ≤ (t - 1) * s ^ (t - 2) * (s - 1) ^ 2 := by
        have ht1 : 0 ≤ t - 1 := sub_nonneg.mpr ht
        have hsr : 0 ≤ s ^ (t - 2) := Real.rpow_nonneg hspos.le _
        positivity
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hfac1 hfac2

private lemma g_ratio_antitone {t : ℝ} (ht : 1 ≤ t) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (((y + 1) + 1) ^ t - (y + 1) ^ t) / ((y + 1) ^ t - y ^ t) ≤
      (((x + 1) + 1) ^ t - (x + 1) ^ t) / ((x + 1) ^ t - x ^ t) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let g : ℝ → ℝ := fun u => (u + 1) ^ t - u ^ t
  let q : ℝ → ℝ := fun u => (t * ((u + 1) ^ (t - 1) - u ^ (t - 1))) / g u
  let φ : ℝ → ℝ := fun u => Real.log (g (u + 1)) - Real.log (g u)
  have hdφ : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (q (u + 1) - q u) u := by
    intro u hu
    have hu0 : 0 < u := hu
    have hu1 : 0 < u + 1 := by linarith
    have h1 : HasDerivAt (fun w => Real.log (g (w + 1))) (q (u + 1)) u := by
      have hcomp : HasDerivAt (fun w => g (w + 1))
          (t * (((u + 1) + 1) ^ (t - 1) - (u + 1) ^ (t - 1))) u := by
        have h := (hasDerivAt_rpow_step t hu1).comp u ((hasDerivAt_id u).add_const (1 : ℝ))
        rw [mul_one] at h
        exact h
      exact hcomp.log (g_pos ht0 hu1.le).ne'
    have h2 : HasDerivAt (fun w => Real.log (g w)) (q u) u :=
      (hasDerivAt_rpow_step t hu0).log (g_pos ht0 hu0.le).ne'
    exact h1.sub h2
  have hφ_anti : AntitoneOn φ (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · have hg_cont : ContinuousOn g (Set.Ici 0) :=
        ((continuous_id.add continuous_const).rpow_const fun _ => Or.inr ht0.le).continuousOn.sub
          (continuous_id.rpow_const fun _ => Or.inr ht0.le).continuousOn
      have h1 : ContinuousOn (fun u => Real.log (g (u + 1))) (Set.Ici 0) := by
        refine ContinuousOn.log (hg_cont.comp (continuous_id.add continuous_const).continuousOn
          (fun u hu => Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hu]))) ?_
        intro u hu
        exact (g_pos ht0 (by linarith [Set.mem_Ici.mp hu])).ne'
      have h2 : ContinuousOn (fun u => Real.log (g u)) (Set.Ici 0) := by
        refine ContinuousOn.log hg_cont ?_
        intro u hu
        exact (g_pos ht0 (Set.mem_Ici.mp hu)).ne'
      exact h1.sub h2
    · intro u hu
      rw [interior_Ici] at hu
      exact (hdφ u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hdφ u hu).deriv]
      have hu0 : 0 < u := hu
      have hle := log_deriv_g_antitone ht hu (Set.mem_Ioi.mpr (by linarith : 0 < u + 1)) (by linarith)
      linarith
  have hle_φ : φ y ≤ φ x := hφ_anti hx (le_trans hx hxy) hxy
  have hexp : Real.exp (φ y) ≤ Real.exp (φ x) := Real.exp_le_exp.mpr hle_φ
  have hy0 : 0 ≤ y := le_trans hx hxy
  rw [show Real.exp (φ y) = g (y + 1) / g y by
        dsimp only [φ]; rw [Real.exp_sub, Real.exp_log (g_pos ht0 (by linarith)),
          Real.exp_log (g_pos ht0 hy0)],
      show Real.exp (φ x) = g (x + 1) / g x by
        dsimp only [φ]; rw [Real.exp_sub, Real.exp_log (g_pos ht0 (by linarith)),
          Real.exp_log (g_pos ht0 hx)]] at hexp
  exact hexp

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) (k : ℕ) :
    ∀ n : ℕ, k ≤ n → ∑ j ∈ Finset.Ico k n, (f (j + 1) - f j) = f n - f k
  | 0, hk => by
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst this; simp
  | n + 1, hk => by
    by_cases hkn : k ≤ n
    · rw [sum_Ico_succ_top hkn, sum_Ico_sub_succ f k n hkn]
      ring
    · have : k = n + 1 := by omega
      subst this; simp

private lemma A_succ_lt_of_ge_one {t : ℝ} (ht : 1 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    A (n + 1) t < A n t := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hL : A (m + 2) t =
      ((∏ k ∈ range m, factor t (m + 2) (k + 1)) * factor t (m + 2) 0) * (1 / 2) := by
    rw [A_eq_prod_factor, prod_range_succ, factor_last ht0 (m + 1), prod_range_succ']
  have hR : A (m + 1) t = (∏ k ∈ range m, factor t (m + 1) k) * (1 / 2) := by
    rw [A_eq_prod_factor, prod_range_succ, factor_last ht0 m]
  rw [show m + 1 + 1 = m + 2 from rfl, hL, hR]
  have hterm : ∀ k ∈ range m, factor t (m + 2) (k + 1) ≤ factor t (m + 1) k := by
    intro k hk
    have hkm : k < m := mem_range.mp hk
    rw [factor_eq_one_sub ht0 (by omega : k + 1 < m + 2),
        factor_eq_one_sub ht0 (by omega : k < m + 1)]
    have hsum : (∑ j ∈ Finset.Ico k (m + 1), ((((j + 1 : ℕ) : ℝ) + 1) ^ t - ((j + 1 : ℕ) : ℝ) ^ t)) *
        (((k : ℝ) + 1) ^ t - (k : ℝ) ^ t) ≤
        (∑ j ∈ Finset.Ico k (m + 1), (((j : ℝ) + 1) ^ t - (j : ℝ) ^ t)) *
        ((((k + 1 : ℕ) : ℝ) + 1) ^ t - ((k + 1 : ℕ) : ℝ) ^ t) := by
      rw [sum_mul, sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hkj : k ≤ j := (mem_Ico.mp hj).1
      have hrat := g_ratio_antitone ht (Nat.cast_nonneg k) (Nat.cast_le.mpr hkj)
      have hgj : 0 < ((j : ℝ) + 1) ^ t - (j : ℝ) ^ t := g_pos ht0 (Nat.cast_nonneg j)
      have hgk : 0 < ((k : ℝ) + 1) ^ t - (k : ℝ) ^ t := g_pos ht0 (Nat.cast_nonneg k)
      rw [div_le_div_iff₀ hgj hgk] at hrat
      have hcastj : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
      have hcastk : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [hcastj, hcastk]
      linarith
    have hs1 : ∑ j ∈ Finset.Ico k (m + 1),
        ((((j + 1 : ℕ) : ℝ) + 1) ^ t - ((j + 1 : ℕ) : ℝ) ^ t) =
        ((m + 2 : ℕ) : ℝ) ^ t - ((k + 1 : ℕ) : ℝ) ^ t := by
      have := sum_Ico_sub_succ (fun u : ℕ => ((u + 1 : ℕ) : ℝ) ^ t) k (m + 1) (by omega)
      convert this using 2 with j
      have : ((j + 1 + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this]
    have hs2 : ∑ j ∈ Finset.Ico k (m + 1), (((j : ℝ) + 1) ^ t - (j : ℝ) ^ t) =
        ((m + 1 : ℕ) : ℝ) ^ t - (k : ℝ) ^ t := by
      have := sum_Ico_sub_succ (fun u : ℕ => (u : ℝ) ^ t) k (m + 1) (by omega)
      convert this using 2 with j
      have : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [this]
    rw [hs1, hs2] at hsum
    have hden1 : 0 < ((m + 2 : ℕ) : ℝ) ^ t - ((k + 1 : ℕ) : ℝ) ^ t :=
      sub_pos.mpr (rpow_lt_rpow_nat ht0 (by omega))
    have hden2 : 0 < ((m + 1 : ℕ) : ℝ) ^ t - (k : ℝ) ^ t :=
      sub_pos.mpr (rpow_lt_rpow_nat ht0 (by omega))
    have hdiv : (((k : ℝ) + 1) ^ t - (k : ℝ) ^ t) / (2 * (((m + 1 : ℕ) : ℝ) ^ t - (k : ℝ) ^ t)) ≤
        ((((k + 1 : ℕ) : ℝ) + 1) ^ t - ((k + 1 : ℕ) : ℝ) ^ t) /
          (2 * (((m + 2 : ℕ) : ℝ) ^ t - ((k + 1 : ℕ) : ℝ) ^ t)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    linarith
  have hprod_le : ∏ k ∈ range m, factor t (m + 2) (k + 1) ≤
      ∏ k ∈ range m, factor t (m + 1) k :=
    Finset.prod_le_prod (fun k hk => (factor_pos ht0 (by have := mem_range.mp hk; omega)).le)
      hterm
  have hprod_pos : 0 < ∏ k ∈ range m, factor t (m + 1) k :=
    prod_pos fun k hk => factor_pos ht0 (by have := mem_range.mp hk; omega)
  have hf0_lt : factor t (m + 2) 0 < 1 := factor_zero_lt_one ht0 (Nat.succ_pos _)
  have hf0_pos : 0 < factor t (m + 2) 0 := factor_pos ht0 (Nat.succ_pos _)
  have hmul : (∏ k ∈ range m, factor t (m + 2) (k + 1)) * factor t (m + 2) 0 <
      (∏ k ∈ range m, factor t (m + 1) k) * 1 := by
    calc
      (∏ k ∈ range m, factor t (m + 2) (k + 1)) * factor t (m + 2) 0
          ≤ (∏ k ∈ range m, factor t (m + 1) k) * factor t (m + 2) 0 :=
            mul_le_mul_of_nonneg_right hprod_le hf0_pos.le
      _ < (∏ k ∈ range m, factor t (m + 1) k) * 1 :=
            mul_lt_mul_of_pos_left hf0_lt hprod_pos
  linarith

/-! ### Part 2: `A n t → 0` as `n → ∞` for all `t > 0` -/

/-! Each fixed number of final factors has a limit independent of the exponent. -/

private lemma defect_limit (t : ℝ) (j : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - (1 - (j : ℝ) * (n : ℝ)⁻¹) ^ t))
      atTop (𝓝 ((j : ℝ) * t)) := by
  have hd : HasDerivAt (fun x : ℝ => 1 - (j : ℝ) * x) (-(j : ℝ)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (j : ℝ)).const_sub 1
  have h := ((hd.rpow_const (p := t) (Or.inl (by simp))).const_sub 1).tendsto_slope_zero
  simp only [zero_add, mul_zero, sub_zero, Real.one_rpow, sub_self, smul_eq_mul,
    mul_one] at h
  have hN : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_ge_atTop 1).mono fun n hn => by simp; omega⟩
  simpa only [comp_def, inv_inv, neg_mul, mul_neg, neg_neg, mul_comm] using h.comp hN

private noncomputable def limitFactor (j : ℕ) : ℝ :=
  ((j : ℝ) + 1 + j) / (2 * ((j : ℝ) + 1))

private lemma factor_tail_limit {t : ℝ} (ht : 0 < t) (j : ℕ) :
    Tendsto (fun n : ℕ => factor t n (n - (j + 1))) atTop (𝓝 (limitFactor j)) := by
  let D (i n : ℕ) : ℝ := 1 - (1 - (i : ℝ) * (n : ℝ)⁻¹) ^ t
  have h₁ := defect_limit t (j + 1)
  have h₂ := defect_limit t j
  have he := (h₁.add h₂).div (h₁.const_mul 2) (by positivity)
  have hg : (↑(j+1) * t + (j : ℝ) * t) / (2 * (↑(j+1) * t)) = limitFactor j := by
    simp only [Nat.cast_add, Nat.cast_one, limitFactor]
    field_simp
  rw [hg] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (j+1)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have scale (i : ℕ) (hi : i ≤ n) :
      (n : ℝ) ^ t - ((n-i : ℕ) : ℝ) ^ t = (n : ℝ) ^ t * D i n := by
    have hu : 0 ≤ 1 - (i : ℝ) * (n : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, sub_nonneg, div_le_one hn0]
      exact_mod_cast hi
    have hx : (n : ℝ) - i = (n : ℝ) * (1 - (i : ℝ) * (n : ℝ)⁻¹) := by
      field_simp
    rw [Nat.cast_sub hi, hx, Real.mul_rpow hn0.le hu]
    simp only [D, mul_sub, mul_one]
  change ((n : ℝ) * D (j+1) n + n * D j n) / (2 * (n * D (j+1) n)) = _
  rw [factor_eq_half_sum, show n - (j+1) + 1 = n-j by omega,
    scale (j+1) hn, scale j (by omega)]
  simp only [← mul_add, mul_left_comm (2 : ℝ)]
  rw [mul_div_mul_left _ _ hn0.ne', mul_div_mul_left _ _ (Real.rpow_pos_of_pos hn0 _).ne']

private noncomputable def limitProd (m : ℕ) : ℝ := ∏ j ∈ range m, limitFactor j

private lemma limitProd_sq (m : ℕ) : (limitProd m) ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => simp [limitProd]
  | succ m ih =>
    have h : (limitFactor m)^2 ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
      unfold limitFactor
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
      rw [show ((m:ℝ)+1) * (2*((m:ℝ)+1))^2 -
        ((m:ℝ)+1+m)^2 * ((m:ℝ)+2) = 3*m+2 by ring]
      positivity
    rw [limitProd, prod_range_succ, mul_pow, ← limitProd, Nat.cast_succ]
    calc
      _ ≤ (1 / ((m : ℝ)+1)) * (((m : ℝ)+1)/((m : ℝ)+2)) :=
        mul_le_mul ih h (sq_nonneg _) (by positivity)
      _ = _ := by field_simp; ring

private lemma A_tendsto_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => A n t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ((ε ^ 2)⁻¹)
  have hsmall : limitProd m < ε := by
    have hsq := limitProd_sq m
    have hinv : 1 / ((m : ℝ) + 1) < ε ^ 2 := by
      have he : (ε ^ 2)⁻¹ < (m : ℝ) + 1 := by linarith
      exact (one_div_lt (by positivity) (by positivity)).2 (by simpa [one_div] using he)
    nlinarith [hsq.trans_lt hinv]
  have tail : Tendsto (fun n : ℕ => ∏ j ∈ range m, factor t n (n-(j+1)))
      atTop (𝓝 (limitProd m)) :=
    tendsto_finsetProd _ fun j _ => factor_tail_limit ht j
  filter_upwards [tail.eventually_lt_const hsmall, eventually_ge_atTop m] with n hh hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (A_pos ht n)]
  apply lt_of_le_of_lt ?_ hh
  have split : A n t = (∏ k ∈ range (n-m), factor t n k) *
      ∏ j ∈ range m, factor t n (n - (j+1)) := by
    rw [A_eq_prod_factor]
    calc
      _ = (∏ k ∈ range (n-m), factor t n k) *
          ∏ j ∈ range m, factor t n (n-m+j) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn]
        rw [prod_range_add, Nat.sub_add_cancel hn]
      _ = _ := by
        congr 1
        rw [← prod_range_reflect]
        apply prod_congr rfl
        intro j hj
        have := mem_range.mp hj
        congr 1
        omega
  rw [split]
  apply mul_le_of_le_one_left
  · apply prod_nonneg
    intro j hj
    have := mem_range.mp hj
    exact (factor_pos ht (by omega : n-(j+1) < n)).le
  · have hb (j) (hj : j ∈ range (n-m)) : j < n :=
      lt_of_lt_of_le (mem_range.mp hj) (Nat.sub_le _ _)
    exact prod_le_one (fun j hj => (factor_pos ht (hb j hj)).le)
      (fun j hj => factor_le_one ht (hb j hj))

lemma main_proof : ∀ t : ℝ, 0 < t → (∀ n : ℕ, 1 ≤ n → A (n + 1) t < A n t) ∧
    Filter.Tendsto (fun n : ℕ => A n t) atTop (nhds 0) := by
  intro t ht
  refine ⟨fun n hn => ?_, A_tendsto_zero ht⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · exact A_succ_lt_of_le_one ht ht1 hn
  · exact A_succ_lt_of_ge_one ht1.le hn

end OMA_mo_444826

theorem OMA.solution : type_of% @OMA.S_mo_444826.main :=
  OMA_mo_444826.main_proof
