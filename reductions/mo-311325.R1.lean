import OMAStatements.S_mo_311325

/-!
# Reduction of Krenn's monochromatic perfect-matching conjecture (MO 311325)

Credit: @bigdegenenergy

We reduce Krenn's conjecture (`OMA.S_mo_311325.main`, for arbitrary `d ≥ 3` colors and complex
weights) to two complementary 3-color statements separated by whether destructive quantum phase
interference occurs among the edge weights:

* `H1` (provable special case — no phase interference, Krenn–Gu–Soltész / Chandran–Gajjala):
  for every even `n ≥ 6`, no `3`-colored bi-colored graph with nonnegative real weights is
  monochromatic.
* `H2` (open remainder — genuine multi-phase destructive interference in `3` colors):
  for every even `n ≥ 6`, no `3`-colored bi-colored graph whose strictly upper-triangular edge
  weights fail to lie on a single closed ray `{u * r | r ≥ 0}` in `ℂ` is monochromatic.

The combination proof in `main` performs three nontrivial reductions:
1. **Color projection (`d ≥ 3 → d = 3`)**: restricting `w` along `Fin.castLE : Fin 3 → Fin d`
   preserves `IsMonochromatic` whenever `n > 0`.
2. **Matching cardinality & root-of-unity gauge invariance**: every fixed-point-free involution
   `σ ∈ perfectMatchings n` on an even number `n` of vertices has `#(univ.filter (i < σ i)) = n / 2`,
   so scaling upper-triangular weights by `ζ : ℂ` multiplies `colorWeight` by `ζ ^ (n / 2)`.
3. **Global phase elimination**: if all strictly upper-triangular weights of a monochromatic
   `3`-colored graph lie on a single ray `{u * r | r ≥ 0}`, evaluating `colorWeight` on the
   constant-`0` coloring forces `u ≠ 0` and `((‖u‖ : ℂ) / u) ^ (n / 2) = 1`, rotating the graph
   onto nonnegative real weights where `H1` applies.
-/

namespace OMA.R_mo_311325_R1

open Finset

lemma restrict_colors_isMonochromatic {n d : ℕ} (hn : 6 ≤ n) (hd : 3 ≤ d)
    {w : Fin n → Fin n → Fin d → Fin d → ℂ} (hw : OMA.S_mo_311325.IsMonochromatic w) :
    OMA.S_mo_311325.IsMonochromatic
      (fun i j (a b : Fin 3) => w i j (Fin.castLE hd a) (Fin.castLE hd b)) := by
  intro c
  have hcw : OMA.S_mo_311325.colorWeight
      (fun i j (a b : Fin 3) => w i j (Fin.castLE hd a) (Fin.castLE hd b)) c =
      OMA.S_mo_311325.colorWeight w (fun i => Fin.castLE hd (c i)) := rfl
  rw [hcw, hw (fun i => Fin.castLE hd (c i))]
  have hiff : (∃ k : Fin d, ∀ i : Fin n, Fin.castLE hd (c i) = k) ↔
      (∃ k : Fin 3, ∀ i : Fin n, c i = k) := by
    constructor
    · rintro ⟨k, hk⟩
      let i₀ : Fin n := ⟨0, by omega⟩
      refine ⟨c i₀, fun i => ?_⟩
      have h1 : Fin.castLE hd (c i) = Fin.castLE hd (c i₀) := (hk i).trans (hk i₀).symm
      exact (Fin.castLE_injective hd) h1
    · rintro ⟨k, hk⟩
      exact ⟨Fin.castLE hd k, fun i => congrArg (Fin.castLE hd) (hk i)⟩
  by_cases h : ∃ k : Fin 3, ∀ i : Fin n, c i = k
  · rw [if_pos h, if_pos ( hiff.mpr h )]
  · rw [if_neg h, if_neg ( mt hiff.mp h )]

lemma card_upper_pairs_of_mem_perfectMatchings {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ OMA.S_mo_311325.perfectMatchings n) :
    (univ.filter fun i : Fin n => i < σ i).card = n / 2 := by
  rw [OMA.S_mo_311325.perfectMatchings, mem_filter] at hσ
  have hprop := hσ.2
  let Spos := univ.filter fun i : Fin n => i < σ i
  let Sneg := univ.filter fun i : Fin n => σ i < i
  have hdisj : Disjoint Spos Sneg := by
    rw [disjoint_filter]
    intro i _ h1 h2
    exact lt_asymm h1 h2
  have hunion : Spos ∪ Sneg = (univ : Finset (Fin n)) := by
    ext i
    simp only [Spos, Sneg, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hprop i).1.symm
  have hcard_eq : Spos.card = Sneg.card := by
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      simp only [Spos, Sneg, mem_filter, mem_univ, true_and] at hi ⊢
      rw [(hprop i).2]
      exact hi
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      refine ⟨σ j, ?_, (hprop j).2⟩
      simp only [Spos, Sneg, mem_filter, mem_univ, true_and] at hj ⊢
      rw [(hprop j).2]
      exact hj
  have hsum : Spos.card + Sneg.card = n := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  change Spos.card = n / 2
  omega

lemma colorWeight_upper_scale {n d : ℕ}
    (w : Fin n → Fin n → Fin d → Fin d → ℂ) (ζ : ℂ) (c : Fin n → Fin d) :
    OMA.S_mo_311325.colorWeight (fun i j a b => if i < j then ζ * w i j a b else 0) c =
      ζ ^ (n / 2) * OMA.S_mo_311325.colorWeight w c := by
  unfold OMA.S_mo_311325.colorWeight
  rw [mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have hcongr :
      ∏ i ∈ univ.filter (fun i : Fin n => i < σ i),
        (if i < σ i then ζ * w i (σ i) (c i) (c (σ i)) else 0) =
      ∏ i ∈ univ.filter (fun i : Fin n => i < σ i),
        (ζ * w i (σ i) (c i) (c (σ i))) := by
    refine prod_congr rfl fun i hi => ?_
    rw [mem_filter] at hi
    rw [if_pos hi.2]
  rw [hcongr, prod_mul_distrib, prod_const, card_upper_pairs_of_mem_perfectMatchings hσ]

lemma prod_im_zero_re_nonneg {α : Type*} (s : Finset α) (f : α → ℂ)
    (hf : ∀ x ∈ s, (f x).im = 0 ∧ 0 ≤ (f x).re) :
    (∏ x ∈ s, f x).im = 0 ∧ 0 ≤ (∏ x ∈ s, f x).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    have ha' := hf a (mem_insert_self a s)
    have hs' := ih (fun x hx => hf x (mem_insert_of_mem hx))
    constructor
    · simp [Complex.mul_im, ha'.1, hs'.1]
    · simp only [Complex.mul_re, ha'.1, hs'.1, mul_zero, sub_zero]
      exact mul_nonneg ha'.2 hs'.2

lemma sum_im_zero_re_nonneg {α : Type*} (s : Finset α) (f : α → ℂ)
    (hf : ∀ x ∈ s, (f x).im = 0 ∧ 0 ≤ (f x).re) :
    (∑ x ∈ s, f x).im = 0 ∧ 0 ≤ (∑ x ∈ s, f x).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    have ha' := hf a (mem_insert_self a s)
    have hs' := ih (fun x hx => hf x (mem_insert_of_mem hx))
    constructor
    · simp [Complex.add_im, ha'.1, hs'.1]
    · simp only [Complex.add_re]
      exact add_nonneg ha'.2 hs'.2

lemma colorWeight_im_zero_re_nonneg {n d : ℕ}
    {w : Fin n → Fin n → Fin d → Fin d → ℂ}
    (hw : ∀ i j a b, (w i j a b).im = 0 ∧ 0 ≤ (w i j a b).re) (c : Fin n → Fin d) :
    (OMA.S_mo_311325.colorWeight w c).im = 0 ∧ 0 ≤ (OMA.S_mo_311325.colorWeight w c).re := by
  unfold OMA.S_mo_311325.colorWeight
  refine sum_im_zero_re_nonneg _ _ fun σ _ => ?_
  refine prod_im_zero_re_nonneg _ _ fun i _ => hw i (σ i) (c i) (c (σ i))

lemma single_ray_reduces_to_nonneg_real {n : ℕ} (hn6 : 6 ≤ n)
    {w : Fin n → Fin n → Fin 3 → Fin 3 → ℂ} (hw : OMA.S_mo_311325.IsMonochromatic w)
    {u : ℂ} (hu : ∀ i j : Fin n, i < j → ∀ a b : Fin 3, ∃ r : ℝ, 0 ≤ r ∧ w i j a b = u * (r : ℂ)) :
    ∃ w' : Fin n → Fin n → Fin 3 → Fin 3 → ℂ,
      (∀ i j : Fin n, ∀ a b : Fin 3, (w' i j a b).im = 0 ∧ 0 ≤ (w' i j a b).re) ∧
      OMA.S_mo_311325.IsMonochromatic w' := by
  let c₀ : Fin n → Fin 3 := fun _ => 0
  have hc₀_val : OMA.S_mo_311325.colorWeight w c₀ = 1 := by
    rw [hw c₀, if_pos ⟨0, fun _ => rfl⟩]
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hzero : OMA.S_mo_311325.colorWeight w c₀ = 0 := by
      unfold OMA.S_mo_311325.colorWeight
      refine sum_eq_zero fun σ hσ => ?_
      have hcard := card_upper_pairs_of_mem_perfectMatchings hσ
      have hpos : 0 < (univ.filter fun i : Fin n => i < σ i).card := by omega
      obtain ⟨i₀, hi₀⟩ := card_pos.mp hpos
      refine prod_eq_zero hi₀ ?_
      rw [mem_filter] at hi₀
      obtain ⟨r, _, hrw⟩ := hu i₀ (σ i₀) hi₀.2 0 0
      rw [hrw, hu0, zero_mul]
    rw [hzero] at hc₀_val
    exact zero_ne_one hc₀_val
  let ζ : ℂ := (‖u‖ : ℂ) / u
  let w' : Fin n → Fin n → Fin 3 → Fin 3 → ℂ :=
    fun i j a b => if i < j then ζ * w i j a b else 0
  have hw'_nonneg : ∀ i j : Fin n, ∀ a b : Fin 3, (w' i j a b).im = 0 ∧ 0 ≤ (w' i j a b).re := by
    intro i j a b
    dsimp only [w']
    split_ifs with hij
    · obtain ⟨r, hr, hrw⟩ := hu i j hij a b
      have hval : ζ * w i j a b = ((‖u‖ * r : ℝ) : ℂ) := by
        dsimp only [ζ]
        rw [hrw, ← mul_assoc, div_mul_cancel₀ _ hu_ne, Complex.ofReal_mul]
      rw [hval]
      exact ⟨Complex.ofReal_im _, by simpa using mul_nonneg (norm_nonneg u) hr⟩
    · simp
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u),
      div_self (norm_ne_zero_iff.mpr hu_ne)]
  have hcw_c₀ : OMA.S_mo_311325.colorWeight w' c₀ = ζ ^ (n / 2) := by
    rw [colorWeight_upper_scale, hc₀_val, mul_one]
  have hpow_real := colorWeight_im_zero_re_nonneg hw'_nonneg c₀
  rw [hcw_c₀] at hpow_real
  have hpow_eq_re : ((ζ ^ (n / 2)).re : ℂ) = ζ ^ (n / 2) := by
    apply Complex.ext
    · simp
    · simpa using hpow_real.1.symm
  have hpow_norm : ‖ζ ^ (n / 2)‖ = 1 := by
    rw [norm_pow, hζ_norm, one_pow]
  have hre_one : (ζ ^ (n / 2)).re = 1 := by
    have h1 : ‖((ζ ^ (n / 2)).re : ℂ)‖ = 1 := by rw [hpow_eq_re, hpow_norm]
    rw [Complex.norm_real, Real.norm_of_nonneg hpow_real.2] at h1
    exact h1
  have hpow_one : ζ ^ (n / 2) = 1 := by
    rw [← hpow_eq_re, hre_one, Complex.ofReal_one]
  refine ⟨w', hw'_nonneg, fun c => ?_⟩
  rw [colorWeight_upper_scale, hpow_one, one_mul, hw c]

/-- Special case without phase interference: for every even `n ≥ 6`, no `3`-colored bi-colored
graph with nonnegative real weights is monochromatic. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 6 ≤ n →
    ¬ ∃ w : Fin n → Fin n → Fin 3 → Fin 3 → ℂ,
      (∀ i j : Fin n, ∀ a b : Fin 3, (w i j a b).im = 0 ∧ 0 ≤ (w i j a b).re) ∧
      OMA.S_mo_311325.IsMonochromatic w

/-- Complementary open case with multi-phase destructive interference: for every even `n ≥ 6`, no
`3`-colored bi-colored graph whose strictly upper-triangular edge weights fail to lie on a single
closed ray from the origin in `ℂ` is monochromatic. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 6 ≤ n →
    ¬ ∃ w : Fin n → Fin n → Fin 3 → Fin 3 → ℂ,
      (∀ u : ℂ, ∃ i j : Fin n, i < j ∧ ∃ a b : Fin 3,
        ∀ r : ℝ, 0 ≤ r → w i j a b ≠ u * (r : ℂ)) ∧
      OMA.S_mo_311325.IsMonochromatic w

theorem main : H1 → H2 → type_of% @OMA.S_mo_311325.main := by
  intro h1 h2 n d hn_even hn6 hd3 ⟨w, hw⟩
  have hw3 : OMA.S_mo_311325.IsMonochromatic
      (fun i j (a b : Fin 3) => w i j (Fin.castLE hd3 a) (Fin.castLE hd3 b)) :=
    restrict_colors_isMonochromatic hn6 hd3 hw
  let w₃ : Fin n → Fin n → Fin 3 → Fin 3 → ℂ :=
    fun i j a b => w i j (Fin.castLE hd3 a) (Fin.castLE hd3 b)
  by_cases hray : ∃ u : ℂ, ∀ i j : Fin n, i < j → ∀ a b : Fin 3,
      ∃ r : ℝ, 0 ≤ r ∧ w₃ i j a b = u * (r : ℂ)
  · obtain ⟨u, hu⟩ := hray
    exact h1 n hn_even hn6 (single_ray_reduces_to_nonneg_real hn6 hw3 hu)
  · refine h2 n hn_even hn6 ⟨w₃, fun u => ?_, hw3⟩
    by_contra! hu
    exact hray ⟨u, hu⟩

end OMA.R_mo_311325_R1
