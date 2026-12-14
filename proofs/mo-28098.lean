import OMAStatements.S_mo_28098
import Mathlib

open scoped BigOperators
open Filter

namespace OMA.S_mo_28098

noncomputable def hh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

noncomputable def ww (n : ℕ) (t : ℝ) : ℂ :=
  (1 / (Complex.I * (hh n : ℂ))) * (Complex.exp (Complex.I * (hh n : ℂ) * (t : ℂ)) - 1)

noncomputable def QQ (q : Polynomial ℂ) (n : ℕ) : Polynomial ℂ :=
  q.comp (Polynomial.C (1 / (Complex.I * (hh n : ℂ))) * (Polynomial.X - Polynomial.C 1))

theorem hh_pos (n : ℕ) : 0 < hh n := by unfold hh; positivity

theorem QQ_deg (q : Polynomial ℂ) (n : ℕ) : (QQ q n).natDegree < q.natDegree + 1 := by
  unfold QQ
  have h1 := Polynomial.natDegree_comp_le (p := q)
    (q := Polynomial.C (1 / (Complex.I * (hh n : ℂ))) * (Polynomial.X - Polynomial.C 1))
  have h2 : (Polynomial.C (1 / (Complex.I * (hh n : ℂ))) *
      (Polynomial.X - Polynomial.C (1 : ℂ))).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_sub_C]
  have h3 : q.natDegree * (Polynomial.C (1 / (Complex.I * (hh n : ℂ))) *
      (Polynomial.X - Polynomial.C (1 : ℂ))).natDegree ≤ q.natDegree := by
    calc _ ≤ q.natDegree * 1 := Nat.mul_le_mul_left _ h2
      _ = q.natDegree := mul_one _
  omega

theorem wave_split (a : ℝ) (n j : ℕ) (t : ℝ) :
    planeWave (a + (j : ℝ) / ((n : ℝ) + 1)) t =
      planeWave a t * Complex.exp (Complex.I * (hh n : ℂ) * (t : ℂ)) ^ j := by
  unfold planeWave hh
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem L4 (q : Polynomial ℂ) (a : ℝ) (n : ℕ) (t : ℝ) :
    ∑ j : Fin (q.natDegree + 1), (QQ q n).coeff j * planeWave (a + (j.val : ℝ) / ((n : ℝ) + 1)) t
      = planeWave a t * q.eval (ww n t) := by
  simp_rw [wave_split]
  have : ∀ j : Fin (q.natDegree + 1), (QQ q n).coeff j * (planeWave a t *
      Complex.exp (Complex.I * (hh n : ℂ) * (t : ℂ)) ^ (j : ℕ)) = planeWave a t *
      ((QQ q n).coeff j * Complex.exp (Complex.I * (hh n : ℂ) * (t : ℂ)) ^ (j : ℕ)) := by
    intro j; ring
  simp_rw [this]
  rw [← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j => (QQ q n).coeff j *
      Complex.exp (Complex.I * (hh n : ℂ) * (t : ℂ)) ^ j),
    ← Polynomial.eval_eq_sum_range' (QQ_deg q n)]
  unfold QQ ww
  simp [Polynomial.eval_comp]

theorem L1 (l u : ℝ) : TendstoUniformlyOn ww (fun t => (t : ℂ)) Filter.atTop (Set.Icc l u) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set M := |l| + |u| with hM
  have hM0 : 0 ≤ M := by positivity
  have hδ : 0 < min (1 / (M + 1)) (ε / (M ^ 2 + 1)) := by positivity
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
  filter_upwards [ht] with n hn
  intro t ht'
  have htM : |t| ≤ M := by
    rcases ht' with ⟨h1, h2⟩
    rw [abs_le]; constructor <;> cases abs_cases l <;> cases abs_cases u <;> linarith
  have hn' : hh n < min (1 / (M + 1)) (ε / (M ^ 2 + 1)) := hn
  have hh0 := hh_pos n
  have hx : ‖Complex.I * (hh n : ℂ) * (t : ℂ)‖ = hh n * |t| := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh0, one_mul]
  have hx1 : ‖Complex.I * (hh n : ℂ) * (t : ℂ)‖ ≤ 1 := by
    rw [hx]
    have h1 : hh n < 1 / (M + 1) := lt_of_lt_of_le hn' (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg t]
  have key := Complex.norm_exp_sub_one_sub_id_le hx1
  have heq : ww n t - (t : ℂ) = (1 / (Complex.I * (hh n : ℂ))) *
      (Complex.exp (Complex.I * (hh n : ℂ) * (t : ℂ)) - 1 - Complex.I * (hh n : ℂ) * (t : ℂ)) := by
    have : Complex.I * (hh n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hh0.ne')
    have e1 : 1 / (Complex.I * (hh n : ℂ)) * (Complex.I * (hh n : ℂ) * (t : ℂ)) = t := by
      rw [← mul_assoc, one_div_mul_cancel this, one_mul]
    unfold ww
    rw [mul_sub _ _ (Complex.I * (hh n : ℂ) * (t : ℂ)), e1]
  rw [dist_comm, dist_eq_norm, heq, norm_mul]
  have hinv : ‖1 / (Complex.I * (hh n : ℂ))‖ = 1 / hh n := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hh0]
  rw [hinv]
  have h2 : hh n < ε / (M ^ 2 + 1) := lt_of_lt_of_le hn' (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h2
  calc 1 / hh n * ‖Complex.exp (Complex.I * (hh n : ℂ) * (t : ℂ)) - 1 -
        Complex.I * (hh n : ℂ) * (t : ℂ)‖ ≤ 1 / hh n * (hh n * |t|) ^ 2 :=
        mul_le_mul_of_nonneg_left (le_of_le_of_eq key (by rw [hx])) (by positivity)
    _ = hh n * |t| ^ 2 := by field_simp
    _ ≤ hh n * M ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hh0.le
        exact pow_le_pow_left₀ (abs_nonneg _) htM 2
    _ < ε := by nlinarith

theorem L3 (q : Polynomial ℂ) (l u : ℝ) :
    TendstoUniformlyOn (fun n t => q.eval (ww n t)) (fun t => q.eval (t : ℂ))
      Filter.atTop (Set.Icc l u) := by
  set M := |l| + |u| with hM
  have hg : UniformContinuousOn (fun z => q.eval z) (Metric.closedBall (0 : ℂ) (M + 1)) :=
    (isCompact_closedBall 0 (M + 1)).uniformContinuousOn_of_continuous
      (Polynomial.continuous q).continuousOn
  have htM : ∀ t ∈ Set.Icc l u, |t| ≤ M := by
    intro t ht'
    rcases ht' with ⟨h1, h2⟩
    rw [abs_le]; constructor <;> cases abs_cases l <;> cases abs_cases u <;> linarith
  refine UniformContinuousOn.comp_tendstoUniformlyOn_eventually ?_ ?_ hg (L1 l u)
  · have := (Metric.tendstoUniformlyOn_iff.1 (L1 l u)) 1 one_pos
    filter_upwards [this] with n hn
    intro t ht
    have h1 := hn t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [dist_eq_norm] at h1
    have h2 : ‖ww n t‖ ≤ ‖(t : ℂ)‖ + ‖(t : ℂ) - ww n t‖ := by
      calc ‖ww n t‖ = ‖(t : ℂ) - ((t : ℂ) - ww n t)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    linarith [htM t ht]
  · intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith [htM t ht]

theorem norm_wave (a t : ℝ) : ‖planeWave a t‖ = 1 := by
  unfold planeWave
  rw [show Complex.I * (a : ℂ) * (t : ℂ) = ((a * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem part1 {m : ℕ} (q : Fin m → Polynomial ℂ) (a : Fin m → ℝ) (l u : ℝ) :
    TendstoUniformlyOn
        (fun n t => ∑ k, ∑ j : Fin ((q k).natDegree + 1),
          (QQ (q k) n).coeff j * planeWave (a k + (j.val : ℝ) / ((n : ℝ) + 1)) t)
        (amplitude q a) Filter.atTop (Set.Icc l u) := by
  simp_rw [L4]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε' : 0 < ε / ((m : ℝ) + 1) := by positivity
  have hall : ∀ᶠ n in Filter.atTop, ∀ k : Fin m, ∀ t ∈ Set.Icc l u,
      dist ((q k).eval (t : ℂ)) ((q k).eval (ww n t)) < ε / ((m : ℝ) + 1) :=
    Filter.eventually_all.2 fun k => Metric.tendstoUniformlyOn_iff.1 (L3 (q k) l u) _ hε'
  filter_upwards [hall] with n hn
  intro t ht
  rw [dist_eq_norm]
  unfold amplitude
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ k, ((q k).eval (t : ℂ) * planeWave (a k) t - planeWave (a k) t * (q k).eval (ww n t))‖
      ≤ ∑ k, ‖(q k).eval (t : ℂ) * planeWave (a k) t - planeWave (a k) t * (q k).eval (ww n t)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, ε / ((m : ℝ) + 1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [show (q k).eval (t : ℂ) * planeWave (a k) t - planeWave (a k) t * (q k).eval (ww n t)
          = planeWave (a k) t * ((q k).eval (t : ℂ) - (q k).eval (ww n t)) by ring, norm_mul,
          norm_wave, one_mul, ← dist_eq_norm]
        exact (hn k t ht).le
    _ = (m : ℝ) * (ε / ((m : ℝ) + 1)) := by simp
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith


end OMA.S_mo_28098

open OMA.S_mo_28098

theorem OMA.solution : type_of% @OMA.S_mo_28098.main := by
  intro m q a l u
  refine ⟨⟨fun n k j => (QQ (q k) n).coeff j, part1 q a l u⟩, ?_⟩
  intro E hE A hA D H B hB hEB t ht
  have hU := Metric.tendstoUniformlyOn_iff.1 (part1 q a l u)
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hAD : 0 ≤ A ^ D := pow_nonneg hA _
  set δ := ε / (A ^ D + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n, hn⟩ := (hU δ hδ0).exists
  let S : ℝ → ℂ := fun t => ∑ k, ∑ j : Fin ((q k).natDegree + 1),
    (QQ (q k) n).coeff j * planeWave (a k + (j.val : ℝ) / ((n : ℝ) + 1)) t
  have hS : ∀ t, S t = ∑ i : ((k : Fin m) × Fin ((q k).natDegree + 1)),
      (fun i : ((k : Fin m) × Fin ((q k).natDegree + 1)) => (QQ (q i.1) n).coeff i.2) i *
      planeWave ((fun i : ((k : Fin m) × Fin ((q k).natDegree + 1)) =>
        a i.1 + (i.2.val : ℝ) / ((n : ℝ) + 1)) i) t := by
    intro t
    rw [Fintype.sum_sigma]
  have hSE : ∀ s ∈ E, ‖S s‖ ≤ B + δ := by
    intro s hs
    have h1 := hn s (hE hs)
    rw [dist_eq_norm] at h1
    calc ‖S s‖ = ‖amplitude q a s - (amplitude q a s - S s)‖ := by ring_nf
      _ ≤ ‖amplitude q a s‖ + ‖amplitude q a s - S s‖ := norm_sub_le _ _
      _ ≤ B + δ := by linarith [hEB s hs]
  have hR := H _ _ (B + δ) (by linarith) (fun s hs => by rw [← hS]; exact hSE s hs) t ht
  rw [← hS] at hR
  have h1 := hn t ht
  rw [dist_eq_norm] at h1
  calc ‖amplitude q a t‖ = ‖S t + (amplitude q a t - S t)‖ := by ring_nf
    _ ≤ ‖S t‖ + ‖amplitude q a t - S t‖ := norm_add_le _ _
    _ < A ^ D * (B + δ) + δ := by linarith
    _ = A ^ D * B + δ * (A ^ D + 1) := by ring
    _ < A ^ D * B + ε := by
        have : δ * (A ^ D + 2) = ε := by rw [hδ]; field_simp
        nlinarith
