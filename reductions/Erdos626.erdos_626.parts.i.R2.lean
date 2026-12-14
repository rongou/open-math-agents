-- Credit: @MBimrose
import FormalConjectures.ErdosProblems.«626»

/-!
# A shifted dyadic criterion for the limit in Erdős 626(i) — reduction R2

The padding-monotonicity, Fekete and interpolation lemmas below are taken verbatim from the merged
reduction `reductions/Erdos626.erdos_626.parts.i.R1.lean` in this repository, and the linear bound
`H2` is the statement of the merged R1.H2 step; the shifted criterion, its Fekete analysis, the
subsequence squeeze and the assembly are new here.

R1 reduces `Erdős 626 (i)` to `H1` (dyadic orders combine additively up to a constant, with the
combined order exactly `2^(i+j)`) plus `H2`. This file proves the same conclusion from the weaker
`H1'`, which allows the combined order to be shifted by a fixed `d` (i.e. a chi-preserving,
girth-additive product with vertex overhead `2^d`, padded to `2^(i+j+d)` by isolated vertices).
`H1` implies `H1'` (`d = 0`), so this is a strictly smaller obligation for a construction.
-/

open SimpleGraph Erdos626 Filter Set
open scoped Topology

namespace OMA.R_Erdos626_erdos_626_parts_i_R2


private lemma unpad_copy {U V W : Type*} {K : SimpleGraph U} {G : SimpleGraph V}
    (f : V ↪ W) (hK : ∀ u, ∃ v, K.Adj u v) (h : K ⊑ G.map f) : K ⊑ G := by
  classical
  let c := h.some
  have hr (x : U) : ∃ y, f y = c x := by
    obtain ⟨z, hz⟩ := hK x
    obtain ⟨a, b, _, ha, _⟩ := (map_adj f G _ _).mp (c.toHom.map_adj hz)
    exact ⟨a, ha⟩
  choose lift hLift using hr
  refine ⟨⟨⟨lift, ?_⟩, ?_⟩⟩
  · intro a b hab
    apply (map_adj_apply (f := f)).mp
    rw [hLift, hLift]
    exact c.toHom.map_adj hab
  · intro a b hab
    change lift a = lift b at hab
    apply c.injective
    exact (hLift a).symm.trans ((congrArg f hab).trans (hLift b))

private lemma unpad_girth {V W : Type*} (G : SimpleGraph V) (f : V ↪ W) :
    G.egirth ≤ (G.map f).egirth := by
  apply le_egirth.mpr
  intro a w hw
  have hl := hw.three_le_length
  have hc := (cycleGraph_isContained_iff (by omega : 2 < w.length)).mpr ⟨a,w,hw,rfl⟩
  have hn : ∀ u, ∃ v, (cycleGraph w.length).Adj u v := by
    generalize w.length = t at hl ⊢
    obtain ⟨d, rfl⟩ : ∃ d, t = d + 2 := ⟨t - 2, by omega⟩
    intro u
    exact ⟨u + 1, cycleGraph_adj.mpr (Or.inr (by abel))⟩
  obtain ⟨b, p, hp, he⟩ := (cycleGraph_isContained_iff (by omega : 2 < w.length)).mp
    (unpad_copy f hn hc)
  rw [← he]
  exact egirth_le_length hp

private lemma bounded_thresholds (k n : ℕ) (hk : 3 ≤ k) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), G.chromaticNumber = k ∧ (m : ℕ∞) < G.egirth} := by
  refine ⟨n, ?_⟩
  rintro m ⟨G,hG,hm⟩
  have hcyc : ¬ G.IsAcyclic := by
    intro hA
    have hc := hA.colorable_two.chromaticNumber_le
    rw [hG] at hc
    have : k ≤ 2 := by exact_mod_cast hc
    omega
  obtain ⟨a,w,hw,he⟩ := exists_egirth_eq_length.mpr hcyc
  have hl := hw.three_le_length
  obtain ⟨c⟩ := (cycleGraph_isContained_iff (by omega : 2 < w.length)).mpr ⟨a,w,hw,rfl⟩
  have hc : w.length ≤ n := by simpa using Fintype.card_le_of_injective _ c.injective
  rw [he] at hm
  have : m < w.length := by exact_mod_cast hm
  omega

private lemma girth_monotone (k : ℕ) (hk : 3 ≤ k) : Monotone (g k) := by
  intro n m hnm
  apply csSup_le_csSup' (bounded_thresholds k m hk)
  rintro t ⟨G,hG,ht⟩
  let f := Fin.castLEEmb hnm
  have : NeZero k := ⟨by omega⟩
  refine ⟨G.map f, le_antisymm ?_ ?_, ht.trans_le (unpad_girth G f)⟩
  · exact ((chromaticNumber_le_iff_colorable.mp hG.le).map f).chromaticNumber_le
  · rw [← hG]
    exact chromaticNumber_mono_of_hom (Embedding.map f G).toHom


/-- The hypothesis of this file, weaker than `H1`: the combined dyadic order may be shifted
by a fixed `d`. A chi-preserving, girth-additive product on `2^(i+j)` vertices padded with
isolated vertices to `2^(i+j+d)` satisfies it (see `h1'_of_product`), while `H1` demands the
product at exactly `2^(i+j)` vertices. -/
def H1 : Prop := ∀ k : ℕ, 4 ≤ k → ∃ d C : ℕ, ∀ i j : ℕ,
    g k (2^i) + g k (2^j) ≤ g k (2^(i+j+d)) + C

/-- A linear upper bound in the dyadic exponent, a weak Moore-type estimate. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → ∃ B : ℝ, ∀ i : ℕ, 0 < i →
    (g k (2^i) : ℝ) ≤ B * i

/-- The shift of `H1` can always be taken positive, by monotonicity of `g` in the number of
vertices. -/
lemma h1'_shift_pos (h : H1) : ∀ k : ℕ, 4 ≤ k → ∃ d C : ℕ, 1 ≤ d ∧ ∀ i j : ℕ,
    g k (2^i) + g k (2^j) ≤ g k (2^(i+j+d)) + C := by
  intro k hk
  obtain ⟨d, C, hC⟩ := h k hk
  refine ⟨d + 1, C, by omega, fun i j => ?_⟩
  exact (hC i j).trans (Nat.add_le_add_right (girth_monotone k (by omega)
    (Nat.pow_le_pow_right (by norm_num) (by omega : i + j + d ≤ i + j + (d + 1)))) C)

/-- **The product-overhead bridge.** A `k`-chromatic graph of girth `> g k (2^i) + g k (2^j)` on
at most `2^(i+j+d)` vertices gives the shifted dyadic defect bound, with `C = 0`. -/
lemma h1'_of_product (k d : ℕ) (hk : 3 ≤ k)
    (hmono : Monotone (g k)) (P : ∀ i j : ℕ, ∃ N : ℕ, N ≤ 2^(i+j+d) ∧
      ∃ G : SimpleGraph (Fin N), G.chromaticNumber = k ∧
        ((g k (2^i) + g k (2^j) : ℕ) : ℕ∞) < G.egirth) :
    ∃ C : ℕ, ∀ i j : ℕ, g k (2^i) + g k (2^j) ≤ g k (2^(i+j+d)) + C := by
  refine ⟨0, fun i j => ?_⟩
  obtain ⟨N, hN, G, hG, hirth⟩ := P i j
  have hle : g k (2^i) + g k (2^j) ≤ g k N := le_csSup (bounded_thresholds k N hk) ⟨G, hG, hirth⟩
  have := hmono hN
  omega

/-- Fekete's lemma for a sequence superadditive up to a constant, with a linear upper bound.
(`u n = C - A n` is subadditive and `u n / n` is bounded below precisely when `A n / n` is
bounded above.) -/
lemma fekete_shifted (A : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hsup : ∀ m n : ℕ, 0 < m → 0 < n → A (m + n) + C ≥ A m + A n)
    (hub : ∃ β : ℝ, ∀ n : ℕ, 0 < n → A n / n ≤ β) :
    ∃ S : ℝ, Tendsto (fun n : ℕ ↦ A n / n) atTop (𝓝 S) := by
  obtain ⟨β, hβ⟩ := hub
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else C - A n
  have hu : Subadditive u := by
    intro m n
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [u]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [u]
    · have h := hsup m n hm hn
      have hmn : m + n ≠ 0 := by omega
      simp only [u, hm.ne', hn.ne', hmn, if_false]
      linarith
  have hb : BddBelow (range (fun n : ℕ ↦ u n / n)) := by
    refine ⟨min 0 (-β), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn0 : n ≠ 0 := hn.ne'
      simp only [u, if_neg hn0]
      apply (min_le_right 0 (-β)).trans
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ hn']
      have hA : A n ≤ β * n := (div_le_iff₀ hn').mp (hβ n hn)
      linarith
  refine ⟨-hu.lim, ?_⟩
  have h := (tendsto_const_div_atTop_nhds_zero_nat C).sub (hu.tendsto_lim hb)
  have h' : Tendsto (fun n : ℕ ↦ C / n - u n / n) atTop (𝓝 (-hu.lim)) := by
    simpa using h
  refine h'.congr' (Eventually.of_forall fun n ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [u]
  · have hn0 : n ≠ 0 := hn.ne'
    simp only [u, if_neg hn0]
    field_simp
    ring


/-- Squeeze a monotone sequence between its values on an arithmetic progression. -/
private lemma dyadic_squeeze (a : ℕ → ℝ) (ha : Monotone a) (d : ℕ) (hd : 1 ≤ d) (S : ℝ)
    (hs : Tendsto (fun n : ℕ ↦ a (d * (n + 1)) / ((n : ℝ) + 1)) atTop (𝓝 S)) :
    Tendsto (fun i : ℕ ↦ a i / i) atTop (𝓝 (S / d)) := by
  have hd0 : 0 < d := hd
  have hdRne : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
    exact ne_of_gt this
  -- ### Index bookkeeping for `n = i / d`
  have key_lo : ∀ i : ℕ, d * (i / d) ≤ i := by
    intro i
    simpa [Nat.mul_comm] using Nat.div_mul_le_self i d
  have key_hi : ∀ i : ℕ, i < d * (i / d + 1) := by
    intro i
    have h : i / d < i / d + 1 := Nat.lt_succ_self _
    have h2 := (Nat.div_lt_iff_lt_mul hd0).mp h
    simpa [Nat.mul_comm] using h2
  have key_hi2 : ∀ i : ℕ, d * (i / d + 1) ≤ i + d := by
    intro i
    calc d * (i / d + 1) = d * (i / d) + d := by ring
      _ ≤ i + d := Nat.add_le_add_right (key_lo i) d
  -- ### `d / i → 0`
  have hdiv : Tendsto (fun i : ℕ => (d : ℝ) / i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  -- ### The two ratio factors tend to `1`
  have hratio_lo : Tendsto (fun i : ℕ => ((d * (i / d) : ℕ) : ℝ) / i) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun i : ℕ => 1 - (d : ℝ) / i) (h := fun _ : ℕ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · simpa using tendsto_const_nhds.sub hdiv
    · exact tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with i hi
      have hiR : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
      have hi0 : (i : ℝ) ≠ 0 := ne_of_gt hiR
      have hx : (i : ℝ) - (d : ℝ) ≤ ((d * (i / d) : ℕ) : ℝ) := by
        have h1 : (i : ℝ) < ((d * (i / d + 1) : ℕ) : ℝ) := by exact_mod_cast key_hi i
        have h2 : ((d * (i / d + 1) : ℕ) : ℝ) = ((d * (i / d) : ℕ) : ℝ) + (d : ℝ) := by
          push_cast
          ring
        linarith
      calc 1 - (d : ℝ) / i = ((i : ℝ) - (d : ℝ)) / i := by rw [sub_div, div_self hi0]
        _ ≤ ((d * (i / d) : ℕ) : ℝ) / i := div_le_div_of_nonneg_right hx (le_of_lt hiR)
    · filter_upwards [eventually_ge_atTop 1] with i hi
      have hiR : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
      exact (div_le_one hiR).mpr (by exact_mod_cast key_lo i)
  have hratio_hi : Tendsto (fun i : ℕ => ((d * (i / d + 1) : ℕ) : ℝ) / i) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℕ => (1 : ℝ)) (h := fun i : ℕ => 1 + (d : ℝ) / i) ?_ ?_ ?_ ?_
    · exact tendsto_const_nhds
    · simpa using tendsto_const_nhds.add hdiv
    · filter_upwards [eventually_ge_atTop 1] with i hi
      have hiR : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
      exact (one_le_div hiR).mpr (by exact_mod_cast Nat.le_of_lt (key_hi i))
    · filter_upwards [eventually_ge_atTop 1] with i hi
      have hiR : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
      have hi0 : (i : ℝ) ≠ 0 := ne_of_gt hiR
      have hx : ((d * (i / d + 1) : ℕ) : ℝ) ≤ (i : ℝ) + (d : ℝ) := by
        exact_mod_cast key_hi2 i
      calc ((d * (i / d + 1) : ℕ) : ℝ) / i ≤ ((i : ℝ) + (d : ℝ)) / i :=
            div_le_div_of_nonneg_right hx (le_of_lt hiR)
        _ = 1 + (d : ℝ) / i := by rw [add_div, div_self hi0]
  -- ### The known subsequence limit, along the index maps `i ↦ i / d` and `i ↦ i / d - 1`
  set c : ℕ → ℝ := fun n : ℕ => a (d * (n + 1)) / ((n : ℝ) + 1) with hc
  have hClow : Tendsto (fun i : ℕ => c (i / d - 1)) atTop (𝓝 S) := by
    refine hs.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro N
    refine ⟨d * (N + 1), fun i hi => ?_⟩
    have h1 : N + 1 ≤ i / d :=
      (Nat.le_div_iff_mul_le hd0).mpr (by simpa [Nat.mul_comm] using hi)
    omega
  have hCup : Tendsto (fun i : ℕ => c (i / d)) atTop (𝓝 S) := by
    refine hs.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro N
    exact ⟨d * N, fun i hi =>
      (Nat.le_div_iff_mul_le hd0).mpr (by simpa [Nat.mul_comm] using hi)⟩
  -- ### Lower bounding sequence, written as a product of convergent factors
  have hL : Tendsto
      (fun i : ℕ => (c (i / d - 1) * (((d * (i / d) : ℕ) : ℝ) / i)) * (d : ℝ)⁻¹)
      atTop (𝓝 (S / d)) := by
    have h := (hClow.mul hratio_lo).mul (tendsto_const_nhds (x := (d : ℝ)⁻¹))
    simpa [div_eq_mul_inv, mul_one, mul_assoc] using h
  -- ### Upper bounding sequence, written as a product of convergent factors
  have hU : Tendsto
      (fun i : ℕ => (c (i / d) * (((d * (i / d + 1) : ℕ) : ℝ) / i)) * (d : ℝ)⁻¹)
      atTop (𝓝 (S / d)) := by
    have h := (hCup.mul hratio_hi).mul (tendsto_const_nhds (x := (d : ℝ)⁻¹))
    simpa [div_eq_mul_inv, mul_one, mul_assoc] using h
  -- ### Identify the bounding sequences with the honest dyadic values
  have hLeq : (fun i : ℕ => a (d * (i / d)) / i) =ᶠ[atTop]
      (fun i : ℕ => (c (i / d - 1) * (((d * (i / d) : ℕ) : ℝ) / i)) * (d : ℝ)⁻¹) := by
    filter_upwards [eventually_ge_atTop d] with i hi
    have hn1 : 1 ≤ i / d := (Nat.le_div_iff_mul_le hd0).mpr (by simpa using hi)
    have hsub : i / d - 1 + 1 = i / d := Nat.sub_add_cancel hn1
    have hcast : ((i / d - 1 : ℕ) : ℝ) + 1 = ((i / d : ℕ) : ℝ) := by
      have h := Nat.cast_sub hn1 (R := ℝ) (m := 1) (n := i / d)
      push_cast at h ⊢
      linarith
    have hi0 : (i : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (le_trans hd hi)
      linarith
    have hn0 : ((i / d : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℕ) < i / d := by omega
      exact_mod_cast ne_of_gt this
    have hden : ((i / d : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    simp only [hc]
    rw [hsub, hcast]
    push_cast
    field_simp
  have hUeq : (fun i : ℕ => a (d * (i / d + 1)) / i) =ᶠ[atTop]
      (fun i : ℕ => (c (i / d) * (((d * (i / d + 1) : ℕ) : ℝ) / i)) * (d : ℝ)⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with i hi
    have hi0 : (i : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
      linarith
    have hden : ((i / d : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    simp only [hc]
    push_cast
    field_simp
  -- ### Squeeze
  have hL' : Tendsto (fun i : ℕ => a (d * (i / d)) / i) atTop (𝓝 (S / d)) :=
    hL.congr' hLeq.symm
  have hU' : Tendsto (fun i : ℕ => a (d * (i / d + 1)) / i) atTop (𝓝 (S / d)) :=
    hU.congr' hUeq.symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL' hU' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with i hi
    have hiR : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Nat.zero_le i)
    exact div_le_div_of_nonneg_right (ha (key_lo i)) hiR
  · filter_upwards [eventually_ge_atTop 1] with i hi
    have hiR : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Nat.zero_le i)
    exact div_le_div_of_nonneg_right (ha (le_of_lt (key_hi i))) hiR

/-- The subsequence limit from Fekete, reindexed: `n = m + 1` and `(m+1) - 1 = m`. -/
lemma dyadic_slope_shifted (k : ℕ) (hk : 4 ≤ k) (h₁ : H1) (h₂ : H2) :
    ∃ S : ℝ, Tendsto (fun i : ℕ ↦ (g k (2^i) : ℝ) / i) atTop (𝓝 S) := by
  obtain ⟨d, C, hd, hC⟩ := h1'_shift_pos h₁ k hk
  obtain ⟨B, hB⟩ := h₂ k hk
  set B' : ℝ := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right B 0
  set b : ℕ → ℝ := fun t => (g k (2^t) : ℝ) with hb
  have hbmono : Monotone b := by
    intro s t hst
    have h := girth_monotone k (by omega : 3 ≤ k) (Nat.pow_le_pow_right (n := 2) (by norm_num) hst)
    simp only [hb]
    exact_mod_cast h
  have hb0 : ∀ t, 0 ≤ b t := fun t => by positivity
  have hsup : ∀ m n : ℕ, 0 < m → 0 < n →
      b (d * (m + n - 1)) + (C : ℝ) ≥ b (d * (m - 1)) + b (d * (n - 1)) := by
    intro m n hm hn
    have h := hC (d * (m - 1)) (d * (n - 1))
    have hidx : d * (m - 1) + d * (n - 1) + d = d * (m + n - 1) := by
      have hmn : m - 1 + (n - 1) + 1 = m + n - 1 := by omega
      rw [← hmn]
      ring
    rw [hidx] at h
    have h1 : (g k (2 ^ (d * (m - 1))) : ℝ) + (g k (2 ^ (d * (n - 1))) : ℝ)
        ≤ (g k (2 ^ (d * (m + n - 1))) : ℝ) + (C : ℝ) := by
      push_cast
      exact_mod_cast h
    simp only [hb]
    push_cast
    linarith
  have hub : ∃ β : ℝ, ∀ n : ℕ, 0 < n → b (d * (n - 1)) / (n : ℝ) ≤ β := by
    refine ⟨max (b 0) (B' * d), fun n hn => ?_⟩
    rcases Nat.lt_or_ge n 2 with h | h
    · have hn1 : n = 1 := by omega
      subst hn1
      simpa using le_max_left (b 0) (B' * d)
    · have hdn : 0 < d * (n - 1) := Nat.mul_pos (by omega : 0 < d) (by omega : 0 < n - 1)
      have h1 := hB (d * (n - 1)) hdn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hcast : ((d * n : ℕ) : ℝ) = (d : ℝ) * (n : ℝ) := by push_cast; ring
      have hle2 : ((d * (n - 1) : ℕ) : ℝ) ≤ ((d * n : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left d (by omega : n - 1 ≤ n)
      have hbd : b (d * (n - 1)) ≤ B' * ((d * n : ℕ) : ℝ) := by
        have hstep : b (d * (n - 1)) ≤ B * ((d * (n - 1) : ℕ) : ℝ) := h1
        have hBle : B * ((d * (n - 1) : ℕ) : ℝ) ≤ B' * ((d * (n - 1) : ℕ) : ℝ) := by
          have h0 : (0 : ℝ) ≤ ((d * (n - 1) : ℕ) : ℝ) := by positivity
          nlinarith [le_max_left B 0]
        have hmono : B' * ((d * (n - 1) : ℕ) : ℝ) ≤ B' * ((d * n : ℕ) : ℝ) := by
          nlinarith [hB'0, hle2]
        linarith
      rw [div_le_iff₀ hn0]
      have hm : B' * (d : ℝ) * (n : ℝ) ≤ max (b 0) (B' * d) * n := by
        have hn0' : (0 : ℝ) ≤ n := le_of_lt hn0
        have hle : B' * d ≤ max (b 0) (B' * d) := le_max_right _ _
        nlinarith
      nlinarith [hbd, hcast, hm]
  obtain ⟨S, hS⟩ := fekete_shifted (fun n => b (d * (n - 1))) (C : ℝ) (by positivity) hsup hub
  -- reindex `n = m + 1`: the subsequence limit is `b (d * m) / (m + 1)`
  have hS1 : Tendsto (fun m : ℕ ↦ b (d * m) / ((m : ℝ) + 1)) atTop (𝓝 S) := by
    have h1 : Tendsto (fun m : ℕ => m + 1) atTop atTop := tendsto_add_atTop_nat 1
    have h2 := hS.comp h1
    have heq : (fun m : ℕ => b (d * ((m + 1) - 1)) / (((m + 1 : ℕ) : ℝ)))
        =ᶠ[atTop] (fun m : ℕ => b (d * m) / ((m : ℝ) + 1)) := by
      filter_upwards with m
      have h : (m + 1) - 1 = m := by omega
      rw [h]
      simp
    exact Tendsto.congr' heq h2
  have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun m : ℕ => 1 + 1 / (m : ℝ)) atTop (𝓝 1) := by
      have hh := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
      simpa using hh
    have heq : (fun m : ℕ => 1 + 1 / (m : ℝ)) =ᶠ[atTop]
        (fun m : ℕ => ((m : ℝ) + 1) / (m : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        linarith
      field_simp
    exact Tendsto.congr' heq h
  have hS2 : Tendsto (fun m : ℕ ↦ b (d * m) / (m : ℝ)) atTop (𝓝 S) := by
    have h := hS1.mul hratio
    have heq : (fun m : ℕ => (b (d * m) / ((m : ℝ) + 1)) * (((m : ℝ) + 1) / (m : ℝ)))
        =ᶠ[atTop] (fun m : ℕ => b (d * m) / (m : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        linarith
      field_simp
    exact Tendsto.congr' heq (by simpa using h)
  have hS3 : Tendsto (fun n : ℕ ↦ b (d * (n + 1)) / ((n : ℝ) + 1)) atTop (𝓝 S) := by
    have h1 : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
    have h2 := hS2.comp h1
    have heq : (fun n : ℕ => b (d * (n + 1)) / (((n + 1 : ℕ) : ℝ)))
        =ᶠ[atTop] (fun n : ℕ => b (d * (n + 1)) / ((n : ℝ) + 1)) := by
      filter_upwards with n
      simp
    exact Tendsto.congr' heq h2
  have hfin := dyadic_squeeze b hbmono d hd S hS3
  exact ⟨S / d, by simpa [hb] using hfin⟩
private lemma interpolate (a : ℕ → ℕ) (ha : Monotone a) (S : ℝ)
    (hs : Tendsto (fun i : ℕ ↦ (a (2^i) : ℝ) / i) atTop (𝓝 S)) :
    Tendsto (fun n : ℕ ↦ (a n : ℝ) / Real.log n) atTop (𝓝 (S * (Real.log 2)⁻¹)) := by
  let d := Nat.log 2
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto d atTop atTop := by
    have h := tendsto_nat_floor_atTop.comp
      ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, ← Nat.cast_ofNat (R := ℝ) (n := 2), Real.natFloor_logb_natCast] using h
  have hscale : Tendsto (fun n : ℕ ↦ (d n : ℝ) / Real.log n) atTop (𝓝 (Real.log 2)⁻¹) := by
    have h := (tendsto_nat_floor_mul_div_atTop (a := (Real.log 2)⁻¹) (by positivity)).comp hlog
    refine h.congr fun n ↦ ?_
    dsimp [Function.comp_def, d]
    rw [mul_comm, ← div_eq_mul_inv, ← Real.logb]
    congr 2
    exact Real.natFloor_logb_natCast 2 n
  have hsucc : Tendsto (fun n ↦ d n + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hd
  have hplus : Tendsto (fun n : ℕ ↦ ((d n + 1 : ℕ) : ℝ) / Real.log n) atTop
      (𝓝 (Real.log 2)⁻¹) := by
    have h := hscale.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog)
    simpa only [add_zero, Nat.cast_add_one, add_div] using h
  have bound (e : ℕ → ℕ) (he : Tendsto e atTop atTop)
      (h : Tendsto (fun n : ℕ ↦ (e n : ℝ) / Real.log n) atTop (𝓝 (Real.log 2)⁻¹)) :
      Tendsto (fun n : ℕ ↦ (a (2^(e n)) : ℝ) / Real.log n) atTop (𝓝 (S * (Real.log 2)⁻¹)) := by
    refine ((hs.comp he).mul h).congr' ?_
    filter_upwards [he.eventually (eventually_ge_atTop 1)] with n hn
    dsimp
    have hn' : (e n : ℝ) ≠ 0 := by exact_mod_cast (by omega : e n ≠ 0)
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (bound d hd hscale) (bound _ hsucc hplus)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    exact_mod_cast ha (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  · filter_upwards [eventually_ge_atTop 2] with n hn
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    exact_mod_cast ha (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le


/-- **The reduction.** The shifted dyadic defect bound `H1` (weaker than R1's unshifted bound, which
is `H1` with `d = 0`; and discharged by the constructive product-overhead hypothesis of
`h1'_of_product`) together with the linear bound `H2` gives the exact target of Erdős 626 (i). -/
theorem main : H1 → H2 → type_of% @Erdos626.erdos_626.parts.i := by
  intro h₁ h₂ k hk
  obtain ⟨S, hs⟩ := dyadic_slope_shifted k hk h₁ h₂
  exact ⟨_, interpolate (g k) (girth_monotone k (by omega)) S hs⟩

end OMA.R_Erdos626_erdos_626_parts_i_R2
