import OMAReductions.R_oeis_a295344_R2

/-!
Proof of `oeis-a295344.R2.H1`: stability of the smallest enclosing disk for a finite set of
lattice sites `S ⊆ ℤ × ℤ`.

If `S` is contained in a disk of squared radius `n² + 1 / (128 (n + 1)⁴)`, then the smallest
enclosing disk of `S` (attained by compactness on a closed box around `(cx, cy)`) has squared
radius `R* ≤ n²`. Indeed, if `n² < R*`, first-order optimality shows the boundary set `T` either
contains an antipodal pair (giving `4 R* ∈ ℤ`, hence `R* ≥ n² + 1/4`) or three distinct points
`p, q, r` on the circle, for which the exact circumradius identity
`4 Δ² R* = ‖q - p‖² ‖r - p‖² ‖q - r‖² ∈ ℤ` forces `Δ ≠ 0`, `4 Δ² < 64 (n + 1)⁴ < 128 (n + 1)⁴`,
and `R* ≥ n² + 1 / (4 Δ²) > n² + 1 / (128 (n + 1)⁴)`, a contradiction.
-/

open Finset

private def distSq (p : ℤ × ℤ) (c : ℝ × ℝ) : ℝ :=
  ((p.1 : ℝ) - c.1) ^ 2 + ((p.2 : ℝ) - c.2) ^ 2

private lemma continuous_distSq (p : ℤ × ℤ) : Continuous (distSq p) := by
  unfold distSq
  exact ((continuous_const.sub continuous_fst).pow 2).add
    ((continuous_const.sub continuous_snd).pow 2)

private lemma continuous_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℝ × ℝ → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun c => s.sup' hs (fun i => g i c)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hg a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have h1 : Continuous (g a) := hg a (Finset.mem_cons_self a t)
    have h2 : Continuous (fun c => t.sup' ht (fun i => g i c)) :=
      ih (fun i hi => hg i (Finset.mem_cons_of_mem hi))
    have heq : (fun c => (cons a t ha).sup' ⟨a, mem_cons_self a t⟩ (fun i => g i c)) =
        fun c => max (g a c) (t.sup' ht (fun i => g i c)) := by
      funext c
      exact Finset.sup'_cons ht (fun i => g i c)
    rw [heq]
    exact h1.max h2

private lemma exists_global_min_disk (n : ℕ) (S : Finset (ℤ × ℤ)) (hSne : S.Nonempty)
    (cx cy : ℝ)
    (hS : ∀ p ∈ S, distSq p (cx, cy) ≤ (n : ℝ) ^ 2 + 1 / (128 * ((n : ℝ) + 1) ^ 4)) :
    ∃ c : ℝ × ℝ,
      (∀ p ∈ S, distSq p c ≤ (n : ℝ) ^ 2 + 1 / (128 * ((n : ℝ) + 1) ^ 4)) ∧
      ∀ c' : ℝ × ℝ, S.sup' hSne (fun p => distSq p c) ≤ S.sup' hSne (fun p => distSq p c') := by
  let f : ℝ × ℝ → ℝ := fun c => S.sup' hSne (fun p => distSq p c)
  have hf_cont : Continuous f := continuous_sup' S hSne distSq (fun p _ => continuous_distSq p)
  let M : ℝ := 2 * ((n : ℝ) + 1)
  have hM_pos : 0 < M := by positivity
  let K : Set (ℝ × ℝ) := Set.Icc (cx - M) (cx + M) ×ˢ Set.Icc (cy - M) (cy + M)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_mem : (cx, cy) ∈ K := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨c, hcK, hc_min⟩ := hK_comp.exists_isMinOn ⟨(cx, cy), hK_mem⟩ hf_cont.continuousOn
  have hR0_lt : (n : ℝ) ^ 2 + 1 / (128 * ((n : ℝ) + 1) ^ 4) < ((n : ℝ) + 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : 1 / (128 * ((n : ℝ) + 1) ^ 4) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hf_init : f (cx, cy) ≤ (n : ℝ) ^ 2 + 1 / (128 * ((n : ℝ) + 1) ^ 4) :=
    Finset.sup'_le hSne _ hS
  have hf_c_le : f c ≤ (n : ℝ) ^ 2 + 1 / (128 * ((n : ℝ) + 1) ^ 4) :=
    (hc_min hK_mem).trans hf_init
  refine ⟨c, fun p hp => (Finset.le_sup' (fun q => distSq q c) hp).trans hf_c_le, ?_⟩
  intro c'
  by_cases hc'K : c' ∈ K
  · exact hc_min hc'K
  · have hfar : M ^ 2 < (c'.1 - cx) ^ 2 + (c'.2 - cy) ^ 2 := by
      by_contra hle
      push Not at hle
      apply hc'K
      have h1 : (c'.1 - cx) ^ 2 ≤ M ^ 2 := by nlinarith [sq_nonneg (c'.2 - cy)]
      have h2 : (c'.2 - cy) ^ 2 ≤ M ^ 2 := by nlinarith [sq_nonneg (c'.1 - cx)]
      have h1' : |c'.1 - cx| ≤ M := abs_le_of_sq_le_sq h1 hM_pos.le
      have h2' : |c'.2 - cy| ≤ M := abs_le_of_sq_le_sq h2 hM_pos.le
      rw [abs_le] at h1' h2'
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨p, hp⟩ := hSne
    have hp0 : distSq p (cx, cy) < ((n : ℝ) + 1) ^ 2 := (hS p hp).trans_lt hR0_lt
    have hpara : (c'.1 - cx) ^ 2 + (c'.2 - cy) ^ 2 ≤ 2 * distSq p (cx, cy) + 2 * distSq p c' := by
      unfold distSq
      nlinarith [sq_nonneg (((p.1 : ℝ) - cx) + ((p.1 : ℝ) - c'.1)),
                 sq_nonneg (((p.2 : ℝ) - cy) + ((p.2 : ℝ) - c'.2))]
    have hp_gt : ((n : ℝ) + 1) ^ 2 < distSq p c' := by
      have hM2 : M ^ 2 = 4 * ((n : ℝ) + 1) ^ 2 := by dsimp [M]; ring
      linarith
    have hfc'_gt : ((n : ℝ) + 1) ^ 2 < f c' :=
      hp_gt.trans_le (Finset.le_sup' (fun q => distSq q c') hp)
    exact (hf_c_le.trans_lt hR0_lt).le.trans hfc'_gt.le

private lemma no_improving_dir (S : Finset (ℤ × ℤ)) (hSne : S.Nonempty) (c : ℝ × ℝ)
    (hmin : ∀ c' : ℝ × ℝ, S.sup' hSne (fun p => distSq p c) ≤ S.sup' hSne (fun p => distSq p c'))
    (v : ℝ × ℝ) :
    let R := S.sup' hSne (fun p => distSq p c)
    let T := S.filter (fun p => distSq p c = R)
    ¬ ∀ p ∈ T, 0 < ((p.1 : ℝ) - c.1) * v.1 + ((p.2 : ℝ) - c.2) * v.2 := by
  intro R T hv
  have hnv_nonneg : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
  have hex_tp : ∀ p ∈ S, ∃ tp : ℝ, 0 < tp ∧
      ∀ t : ℝ, 0 < t → t < tp → distSq p (c.1 + t * v.1, c.2 + t * v.2) < R := by
    intro p hp
    have hple : distSq p c ≤ R := Finset.le_sup' (fun q => distSq q c) hp
    let dot : ℝ := ((p.1 : ℝ) - c.1) * v.1 + ((p.2 : ℝ) - c.2) * v.2
    have hexp : ∀ t : ℝ, distSq p (c.1 + t * v.1, c.2 + t * v.2) =
        distSq p c - 2 * t * dot + t ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by
      intro t; unfold distSq; dsimp only [dot]; ring
    by_cases hpeq : distSq p c = R
    · have hpT : p ∈ T := Finset.mem_filter.mpr ⟨hp, hpeq⟩
      have hdot_pos : 0 < dot := hv p hpT
      refine ⟨2 * dot / (v.1 ^ 2 + v.2 ^ 2 + 1), by positivity, fun t ht0 htt => ?_⟩
      rw [hexp t, hpeq]
      have hmul : t * (v.1 ^ 2 + v.2 ^ 2 + 1) < 2 * dot :=
        (lt_div_iff₀ (by positivity)).mp htt
      nlinarith [sq_nonneg t]
    · have hgap : 0 < R - distSq p c := sub_pos.mpr (lt_of_le_of_ne hple hpeq)
      let L : ℝ := 2 * |dot| + (v.1 ^ 2 + v.2 ^ 2) + 1
      have hL_pos : 0 < L := by positivity
      refine ⟨min 1 ((R - distSq p c) / L), lt_min one_pos (div_pos hgap hL_pos), fun t ht0 htt => ?_⟩
      have ht1 : t < 1 := lt_of_lt_of_le htt (min_le_left _ _)
      have ht2 : t < (R - distSq p c) / L := lt_of_lt_of_le htt (min_le_right _ _)
      have htL : t * L < R - distSq p c := (lt_div_iff₀ hL_pos).mp ht2
      rw [hexp t]
      have habs : -dot ≤ |dot| := neg_le_abs dot
      have htsq : t ^ 2 ≤ t := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left habs (show 0 ≤ 2 * t by linarith),
                 mul_le_mul_of_nonneg_right htsq hnv_nonneg]
  classical
  choose tp htp_pos htp_lt using fun p : S => hex_tp p.1 p.2
  have hatt_ne : S.attach.Nonempty := by
    obtain ⟨p, hp⟩ := hSne
    exact ⟨⟨p, hp⟩, Finset.mem_attach S ⟨p, hp⟩⟩
  let t₀ : ℝ := S.attach.inf' hatt_ne tp
  have ht₀_pos : 0 < t₀ := (Finset.lt_inf'_iff hatt_ne).mpr (fun p _ => htp_pos p)
  have hlt_all : ∀ p ∈ S, distSq p (c.1 + (t₀ / 2) * v.1, c.2 + (t₀ / 2) * v.2) < R := by
    intro p hp
    have hle : t₀ ≤ tp ⟨p, hp⟩ := Finset.inf'_le tp (Finset.mem_attach S ⟨p, hp⟩)
    exact htp_lt ⟨p, hp⟩ (t₀ / 2) (by linarith) (by linarith)
  have hsup_lt : S.sup' hSne (fun p => distSq p (c.1 + (t₀ / 2) * v.1, c.2 + (t₀ / 2) * v.2)) < R :=
    (Finset.sup'_lt_iff hSne).mpr hlt_all
  exact not_lt_of_ge (hmin (c.1 + (t₀ / 2) * v.1, c.2 + (t₀ / 2) * v.2)) hsup_lt

private lemma circumradius_identity {a b R u₁ u₂ v₁ v₂ : ℝ}
    (h0 : a ^ 2 + b ^ 2 = R)
    (h1 : (u₁ - a) ^ 2 + (u₂ - b) ^ 2 = R)
    (h2 : (v₁ - a) ^ 2 + (v₂ - b) ^ 2 = R) :
    4 * (u₁ * v₂ - u₂ * v₁) ^ 2 * R =
      (u₁ ^ 2 + u₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2) * ((u₁ - v₁) ^ 2 + (u₂ - v₂) ^ 2) := by
  have hd1 : 2 * (a * u₁ + b * u₂) = u₁ ^ 2 + u₂ ^ 2 := by linarith
  have hd2 : 2 * (a * v₁ + b * v₂) = v₁ ^ 2 + v₂ ^ 2 := by linarith
  have hx : 2 * a * (u₁ * v₂ - u₂ * v₁) = (u₁ ^ 2 + u₂ ^ 2) * v₂ - (v₁ ^ 2 + v₂ ^ 2) * u₂ := by
    linear_combination v₂ * hd1 - u₂ * hd2
  have hy : 2 * b * (u₁ * v₂ - u₂ * v₁) = (v₁ ^ 2 + v₂ ^ 2) * u₁ - (u₁ ^ 2 + u₂ ^ 2) * v₁ := by
    linear_combination -v₁ * hd1 + u₁ * hd2
  have hsq :
      (2 * a * (u₁ * v₂ - u₂ * v₁)) ^ 2 + (2 * b * (u₁ * v₂ - u₂ * v₁)) ^ 2 =
        ((u₁ ^ 2 + u₂ ^ 2) * v₂ - (v₁ ^ 2 + v₂ ^ 2) * u₂) ^ 2 +
          ((v₁ ^ 2 + v₂ ^ 2) * u₁ - (u₁ ^ 2 + u₂ ^ 2) * v₁) ^ 2 := by
    rw [hx, hy]
  calc
    4 * (u₁ * v₂ - u₂ * v₁) ^ 2 * R
        = (2 * a * (u₁ * v₂ - u₂ * v₁)) ^ 2 + (2 * b * (u₁ * v₂ - u₂ * v₁)) ^ 2 := by
          rw [← h0]; ring
    _ = ((u₁ ^ 2 + u₂ ^ 2) * v₂ - (v₁ ^ 2 + v₂ ^ 2) * u₂) ^ 2 +
          ((v₁ ^ 2 + v₂ ^ 2) * u₁ - (u₁ ^ 2 + u₂ ^ 2) * v₁) ^ 2 := hsq
    _ = (u₁ ^ 2 + u₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2) * ((u₁ - v₁) ^ 2 + (u₂ - v₂) ^ 2) := by ring

private lemma antipodal_contradiction {n : ℕ} {R : ℝ} {c : ℝ × ℝ} {p₀ q : ℤ × ℤ}
    (hRn_lt : (n : ℝ) ^ 2 < R)
    (hR_le : R ≤ (n : ℝ) ^ 2 + 1 / (128 * ((n : ℝ) + 1) ^ 4))
    (hp₀ : distSq p₀ c = R)
    (hqx : (q.1 : ℝ) - c.1 = -((p₀.1 : ℝ) - c.1))
    (hqy : (q.2 : ℝ) - c.2 = -((p₀.2 : ℝ) - c.2)) : False := by
  have h4R : 4 * R = (((p₀.1 - q.1) ^ 2 + (p₀.2 - q.2) ^ 2 : ℤ) : ℝ) := by
    unfold distSq at hp₀
    push_cast
    have hdx : (p₀.1 : ℝ) - (q.1 : ℝ) = 2 * ((p₀.1 : ℝ) - c.1) := by linarith
    have hdy : (p₀.2 : ℝ) - (q.2 : ℝ) = 2 * ((p₀.2 : ℝ) - c.2) := by linarith
    rw [hdx, hdy]
    linarith
  have hint_lt : (4 * (n : ℤ) ^ 2 : ℤ) < (p₀.1 - q.1) ^ 2 + (p₀.2 - q.2) ^ 2 := by
    have hreal : ((4 * (n : ℤ) ^ 2 : ℤ) : ℝ) < (((p₀.1 - q.1) ^ 2 + (p₀.2 - q.2) ^ 2 : ℤ) : ℝ) := by
      rw [← h4R]
      push_cast
      linarith
    exact_mod_cast hreal
  have hint_ge : (4 * (n : ℤ) ^ 2 + 1 : ℤ) ≤ (p₀.1 - q.1) ^ 2 + (p₀.2 - q.2) ^ 2 := by omega
  have h4R_ge : 4 * (n : ℝ) ^ 2 + 1 ≤ 4 * R := by
    rw [h4R]
    exact_mod_cast hint_ge
  have h128 : (4 : ℝ) < 128 * ((n : ℝ) + 1) ^ 4 := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hdiv : 1 / (128 * ((n : ℝ) + 1) ^ 4) < 1 / 4 :=
    one_div_lt_one_div_of_lt (by norm_num) h128
  linarith

private lemma no_closed_halfplane {T : Finset (ℤ × ℤ)} (hTne : T.Nonempty)
    {c : ℝ × ℝ} {R : ℝ} (hR_pos : 0 < R)
    {u₀ w : ℝ × ℝ}
    (hT_eq : ∀ q ∈ T, distSq q c = R)
    (hno_imp : ∀ v : ℝ × ℝ, ¬ ∀ q ∈ T, 0 < ((q.1 : ℝ) - c.1) * v.1 + ((q.2 : ℝ) - c.2) * v.2)
    (horth : ∀ q ∈ T,
      ((q.1 : ℝ) - c.1) * w.1 + ((q.2 : ℝ) - c.2) * w.2 = 0 →
      0 < ((q.1 : ℝ) - c.1) * u₀.1 + ((q.2 : ℝ) - c.2) * u₀.2) :
    ¬ ∀ q ∈ T, 0 ≤ ((q.1 : ℝ) - c.1) * w.1 + ((q.2 : ℝ) - c.2) * w.2 := by
  intro hge
  have _ := hT_eq
  have _ := hR_pos
  have hδ_ex : ∀ q ∈ T, ∃ δ : ℝ, 0 < δ ∧
      ∀ d : ℝ, 0 < d → d < δ →
        0 < ((q.1 : ℝ) - c.1) * (w.1 + d * u₀.1) + ((q.2 : ℝ) - c.2) * (w.2 + d * u₀.2) := by
    intro q hqT
    have hqw := hge q hqT
    let a := ((q.1 : ℝ) - c.1) * w.1 + ((q.2 : ℝ) - c.2) * w.2
    let b := ((q.1 : ℝ) - c.1) * u₀.1 + ((q.2 : ℝ) - c.2) * u₀.2
    have hlin : ∀ d : ℝ,
        ((q.1 : ℝ) - c.1) * (w.1 + d * u₀.1) + ((q.2 : ℝ) - c.2) * (w.2 + d * u₀.2) =
          a + d * b := fun d => by dsimp [a, b]; ring
    rcases eq_or_lt_of_le hqw with h0 | hpos
    · have hu : 0 < b := horth q hqT h0.symm
      refine ⟨1, one_pos, fun d hd _ => ?_⟩
      rw [hlin d]
      have ha0 : a = 0 := h0.symm
      rw [ha0, zero_add]
      exact mul_pos hd hu
    · have ha_pos : 0 < a := hpos
      refine ⟨a / (|b| + 1), by positivity, fun d hd hda => ?_⟩
      rw [hlin d]
      have h1 : d * (|b| + 1) < a := (lt_div_iff₀ (by positivity)).mp hda
      have h2 : -b ≤ |b| := neg_le_abs b
      nlinarith [mul_le_mul_of_nonneg_left h2 hd.le]
  classical
  choose δ hδ_pos hδ_ok using fun q : T => hδ_ex q.1 q.2
  have hatt_ne : T.attach.Nonempty := by
    obtain ⟨q, hq⟩ := hTne
    exact ⟨⟨q, hq⟩, Finset.mem_attach T ⟨q, hq⟩⟩
  let δ₀ : ℝ := T.attach.inf' hatt_ne δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hatt_ne).mpr (fun q _ => hδ_pos q)
  exact hno_imp (w.1 + (δ₀ / 2) * u₀.1, w.2 + (δ₀ / 2) * u₀.2) fun q hqT =>
    hδ_ok ⟨q, hqT⟩ (δ₀ / 2) (by linarith)
      (lt_of_lt_of_le (by linarith) (Finset.inf'_le δ (Finset.mem_attach T ⟨q, hqT⟩)))

private lemma circumcircle_contradiction {n : ℕ} {R : ℝ} {c : ℝ × ℝ} {p₀ q r : ℤ × ℤ}
    (hRn_lt : (n : ℝ) ^ 2 < R)
    (hR_le : R ≤ (n : ℝ) ^ 2 + 1 / (128 * ((n : ℝ) + 1) ^ 4))
    (hp₀ : distSq p₀ c = R) (hq : distSq q c = R) (hr : distSq r c = R)
    (hpq : p₀ ≠ q) (hpr : p₀ ≠ r) (hqr : q ≠ r) : False := by
  have hR_pos : 0 < R := lt_of_le_of_lt (by positivity) hRn_lt
  have hR_lt_succ : R < ((n : ℝ) + 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : 1 / (128 * ((n : ℝ) + 1) ^ 4) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let u₁ : ℤ := q.1 - p₀.1
  let u₂ : ℤ := q.2 - p₀.2
  let v₁ : ℤ := r.1 - p₀.1
  let v₂ : ℤ := r.2 - p₀.2
  let Δ : ℤ := u₁ * v₂ - u₂ * v₁
  have hsq_ne : ∀ {a b : ℤ × ℤ}, a ≠ b → ((b.1 - a.1 : ℤ) : ℝ) ^ 2 + ((b.2 - a.2 : ℤ) : ℝ) ^ 2 ≠ 0 := by
    intro a b hab h0
    have hx : ((b.1 - a.1 : ℤ) : ℝ) = 0 := by
      nlinarith [sq_nonneg ((b.1 - a.1 : ℤ) : ℝ), sq_nonneg ((b.2 - a.2 : ℤ) : ℝ)]
    have hy : ((b.2 - a.2 : ℤ) : ℝ) = 0 := by
      nlinarith [sq_nonneg ((b.1 - a.1 : ℤ) : ℝ), sq_nonneg ((b.2 - a.2 : ℤ) : ℝ)]
    have hx' : b.1 = a.1 := sub_eq_zero.mp (by exact_mod_cast hx)
    have hy' : b.2 = a.2 := sub_eq_zero.mp (by exact_mod_cast hy)
    exact hab (Prod.ext hx'.symm hy'.symm)
  have hu_ne : (u₁ : ℝ) ^ 2 + (u₂ : ℝ) ^ 2 ≠ 0 := hsq_ne hpq
  have hv_ne : (v₁ : ℝ) ^ 2 + (v₂ : ℝ) ^ 2 ≠ 0 := hsq_ne hpr
  have huv_ne : ((u₁ : ℝ) - (v₁ : ℝ)) ^ 2 + ((u₂ : ℝ) - (v₂ : ℝ)) ^ 2 ≠ 0 := by
    have h := hsq_ne hqr.symm
    have h1 : ((q.1 - r.1 : ℤ) : ℝ) = (u₁ : ℝ) - (v₁ : ℝ) := by dsimp [u₁, v₁]; push_cast; ring
    have h2 : ((q.2 - r.2 : ℤ) : ℝ) = (u₂ : ℝ) - (v₂ : ℝ) := by dsimp [u₂, v₂]; push_cast; ring
    rwa [h1, h2] at h
  have hid := circumradius_identity
    (a := c.1 - (p₀.1 : ℝ)) (b := c.2 - (p₀.2 : ℝ)) (R := R)
    (u₁ := (u₁ : ℝ)) (u₂ := (u₂ : ℝ)) (v₁ := (v₁ : ℝ)) (v₂ := (v₂ : ℝ))
    (by unfold distSq at hp₀; linarith)
    (by unfold distSq at hq; dsimp [u₁, u₂]; push_cast; linarith)
    (by unfold distSq at hr; dsimp [v₁, v₂]; push_cast; linarith)
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    have h0' : (u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ) = 0 := by
      have := congrArg (Int.cast (R := ℝ)) h0
      dsimp [Δ] at this
      simpa using this
    rw [h0'] at hid
    exact mul_ne_zero (mul_ne_zero hu_ne hv_ne) huv_ne (by linarith)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) ^ 2 := by
    have : (Δ : ℝ) ≠ 0 := by exact_mod_cast hΔ_ne
    positivity
  have hU_le : (u₁ : ℝ) ^ 2 + (u₂ : ℝ) ^ 2 ≤ 4 * R := by
    unfold distSq at hp₀ hq; dsimp [u₁, u₂]; push_cast
    nlinarith [sq_nonneg (((q.1 : ℝ) - c.1) + ((p₀.1 : ℝ) - c.1)),
               sq_nonneg (((q.2 : ℝ) - c.2) + ((p₀.2 : ℝ) - c.2))]
  have hV_le : (v₁ : ℝ) ^ 2 + (v₂ : ℝ) ^ 2 ≤ 4 * R := by
    unfold distSq at hp₀ hr; dsimp [v₁, v₂]; push_cast
    nlinarith [sq_nonneg (((r.1 : ℝ) - c.1) + ((p₀.1 : ℝ) - c.1)),
               sq_nonneg (((r.2 : ℝ) - c.2) + ((p₀.2 : ℝ) - c.2))]
  have hΔ2_le : (Δ : ℝ) ^ 2 ≤ ((u₁ : ℝ) ^ 2 + (u₂ : ℝ) ^ 2) * ((v₁ : ℝ) ^ 2 + (v₂ : ℝ) ^ 2) := by
    have hcs : ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) ^ 2 +
        ((u₁ : ℝ) * (v₁ : ℝ) + (u₂ : ℝ) * (v₂ : ℝ)) ^ 2 =
        ((u₁ : ℝ) ^ 2 + (u₂ : ℝ) ^ 2) * ((v₁ : ℝ) ^ 2 + (v₂ : ℝ) ^ 2) := by ring
    dsimp [Δ]; push_cast
    nlinarith [sq_nonneg ((u₁ : ℝ) * (v₁ : ℝ) + (u₂ : ℝ) * (v₂ : ℝ))]
  have h4Δ2_lt : 4 * (Δ : ℝ) ^ 2 < 128 * ((n : ℝ) + 1) ^ 4 := by
    have h1 : (Δ : ℝ) ^ 2 ≤ 16 * R ^ 2 := hΔ2_le.trans (by nlinarith)
    have h2 : R ^ 2 < ((n : ℝ) + 1) ^ 4 := by
      have : (((n : ℝ) + 1) ^ 2) ^ 2 = ((n : ℝ) + 1) ^ 4 := by ring
      rw [← this]
      exact pow_lt_pow_left₀ hR_lt_succ hR_pos.le (by decide)
    linarith
  let numZ : ℤ := (u₁ ^ 2 + u₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2) * ((u₁ - v₁) ^ 2 + (u₂ - v₂) ^ 2)
  have h4Δ2R : 4 * (Δ : ℝ) ^ 2 * R = (numZ : ℝ) := by
    dsimp [Δ, numZ]; push_cast; exact hid
  have hint_lt : 4 * Δ ^ 2 * (n : ℤ) ^ 2 < numZ := by
    have hreal : ((4 * Δ ^ 2 * (n : ℤ) ^ 2 : ℤ) : ℝ) < (numZ : ℝ) := by
      rw [← h4Δ2R]; push_cast
      nlinarith [hΔ_pos, hRn_lt]
    exact_mod_cast hreal
  have hint_ge : 4 * Δ ^ 2 * (n : ℤ) ^ 2 + 1 ≤ numZ := by omega
  have hreal_ge : 4 * (Δ : ℝ) ^ 2 * (n : ℝ) ^ 2 + 1 ≤ 4 * (Δ : ℝ) ^ 2 * R := by
    rw [h4Δ2R]; exact_mod_cast hint_ge
  have hdiff_le : R - (n : ℝ) ^ 2 ≤ 1 / (128 * ((n : ℝ) + 1) ^ 4) := by linarith
  have hprod_lt : 4 * (Δ : ℝ) ^ 2 * (R - (n : ℝ) ^ 2) < 1 := by
    calc
      4 * (Δ : ℝ) ^ 2 * (R - (n : ℝ) ^ 2)
          ≤ 4 * (Δ : ℝ) ^ 2 * (1 / (128 * ((n : ℝ) + 1) ^ 4)) :=
            mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ < (128 * ((n : ℝ) + 1) ^ 4) * (1 / (128 * ((n : ℝ) + 1) ^ 4)) :=
            mul_lt_mul_of_pos_right h4Δ2_lt (by positivity)
      _ = 1 := by field_simp
  linarith

private lemma orth_dot_pos_of_ne_neg {x₁ y₁ x₂ y₂ R : ℝ}
    (hR : 0 < R) (h1 : x₁ ^ 2 + y₁ ^ 2 = R) (h2 : x₂ ^ 2 + y₂ ^ 2 = R)
    (hzero : x₂ * (-y₁) + y₂ * x₁ = 0) (hne : ¬(x₂ = -x₁ ∧ y₂ = -y₁)) :
    0 < x₂ * x₁ + y₂ * y₁ := by
  have hlag : (x₂ * x₁ + y₂ * y₁) ^ 2 + (x₂ * (-y₁) + y₂ * x₁) ^ 2 =
      (x₂ ^ 2 + y₂ ^ 2) * (x₁ ^ 2 + y₁ ^ 2) := by ring
  rw [hzero, h1, h2] at hlag
  have hsq : (x₂ * x₁ + y₂ * y₁) ^ 2 = R ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · linarith
  · exfalso
    apply hne
    have hsum0 : (x₂ + x₁) ^ 2 + (y₂ + y₁) ^ 2 = 0 := by
      have hid : (x₂ + x₁) ^ 2 + (y₂ + y₁) ^ 2 =
          (x₂ ^ 2 + y₂ ^ 2) + (x₁ ^ 2 + y₁ ^ 2) + 2 * (x₂ * x₁ + y₂ * y₁) := by ring
      linarith
    have hboth := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum0
    exact ⟨by linarith [sq_eq_zero_iff.mp hboth.1], by linarith [sq_eq_zero_iff.mp hboth.2]⟩

private lemma min_disk_radius_contradiction {n : ℕ} {c : ℝ × ℝ} {R : ℝ} {T : Finset (ℤ × ℤ)}
    (hRn_lt : (n : ℝ) ^ 2 < R)
    (hR_le : R ≤ (n : ℝ) ^ 2 + 1 / (128 * ((n : ℝ) + 1) ^ 4))
    (hTne : T.Nonempty)
    (hT : ∀ q ∈ T, distSq q c = R)
    (hopt : ∀ v : ℝ × ℝ, ¬∀ q ∈ T,
      0 < ((q.1 : ℝ) - c.1) * v.1 + ((q.2 : ℝ) - c.2) * v.2) : False := by
  have hR_pos : 0 < R := lt_of_le_of_lt (by positivity) hRn_lt
  obtain ⟨p₀, hp₀T⟩ := hTne
  have hp₀R : distSq p₀ c = R := hT p₀ hp₀T
  let u₀ : ℝ × ℝ := ((p₀.1 : ℝ) - c.1, (p₀.2 : ℝ) - c.2)
  let w : ℝ × ℝ := (-u₀.2, u₀.1)
  by_cases hant : ∃ q ∈ T, (q.1 : ℝ) - c.1 = -u₀.1 ∧ (q.2 : ℝ) - c.2 = -u₀.2
  · obtain ⟨q, _, hqx, hqy⟩ := hant
    exact antipodal_contradiction hRn_lt hR_le hp₀R hqx hqy
  · have horth : ∀ q ∈ T,
        ((q.1 : ℝ) - c.1) * w.1 + ((q.2 : ℝ) - c.2) * w.2 = 0 →
        0 < ((q.1 : ℝ) - c.1) * u₀.1 + ((q.2 : ℝ) - c.2) * u₀.2 := by
      intro q hqT hzero
      exact orth_dot_pos_of_ne_neg hR_pos hp₀R (hT q hqT) hzero
        (fun h => hant ⟨q, hqT, h.1, h.2⟩)
    have hnot_ge := no_closed_halfplane ⟨p₀, hp₀T⟩ hR_pos hT hopt horth
    have hnot_le := no_closed_halfplane ⟨p₀, hp₀T⟩ hR_pos hT hopt (w := (-w.1, -w.2))
      fun q hq h0 => horth q hq (by linarith)
    push Not at hnot_ge hnot_le
    obtain ⟨r, hrT, hr_neg⟩ := hnot_ge
    obtain ⟨q, hqT, hq_pos⟩ := hnot_le
    have hq_pos' : 0 < ((q.1 : ℝ) - c.1) * w.1 + ((q.2 : ℝ) - c.2) * w.2 := by linarith
    have hp₀w : ((p₀.1 : ℝ) - c.1) * w.1 + ((p₀.2 : ℝ) - c.2) * w.2 = 0 := by
      dsimp [w, u₀]; ring
    have hpq : p₀ ≠ q := fun heq => by subst heq; linarith
    have hpr : p₀ ≠ r := fun heq => by subst heq; linarith
    have hqr : q ≠ r := fun heq => by subst heq; linarith
    exact circumcircle_contradiction hRn_lt hR_le hp₀R (hT q hqT) (hT r hrT) hpq hpr hqr

theorem OMA.solution : OMA.R_oeis_a295344_R2.H1 := by
  intro n S cx cy hS
  by_cases hSne : S.Nonempty
  · obtain ⟨c, hc_le, hmin⟩ := exists_global_min_disk n S hSne cx cy hS
    set R : ℝ := S.sup' hSne (fun p => distSq p c) with hR_def
    have hR_le : R ≤ (n : ℝ) ^ 2 + 1 / (128 * ((n : ℝ) + 1) ^ 4) :=
      Finset.sup'_le hSne _ hc_le
    by_cases hRn : R ≤ (n : ℝ) ^ 2
    · exact ⟨c.1, c.2, fun p hp => (Finset.le_sup' (fun q => distSq q c) hp).trans hRn⟩
    · exfalso
      obtain ⟨p₀, hp₀S, hp₀eq⟩ := Finset.exists_mem_eq_sup' hSne (fun p => distSq p c)
      let T : Finset (ℤ × ℤ) := S.filter (fun p => distSq p c = R)
      have hp₀T : p₀ ∈ T := Finset.mem_filter.mpr ⟨hp₀S, hp₀eq.symm⟩
      exact min_disk_radius_contradiction (lt_of_not_ge hRn) hR_le ⟨p₀, hp₀T⟩
        (fun q hq => (Finset.mem_filter.mp hq).2) (no_improving_dir S hSne c hmin)
  · exact ⟨0, 0, fun p hp => absurd ⟨p, hp⟩ hSne⟩
