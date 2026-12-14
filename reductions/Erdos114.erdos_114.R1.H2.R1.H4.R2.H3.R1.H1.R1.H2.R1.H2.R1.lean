import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# Reduction of Core Bounded-Interval Bracket (`5 ≤ n ≤ 7`)

Splits `OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1.H2` into three leaves:
* `H1`: Crofton arc-length identity on `Ib = [-3, 3]` and `Mb '' Ib`.
* `H2`: Power-map curvature bound `≤ 12 * τ^2` on `Ib = [-3, 3]`.
* `H3`: Complex Möbius flow continuation and holomorphic square-root Jacobian on `|β| < 1/3`.

The `main` theorem combines `H1`, `H2`, `H3` with the universal circle length bound `hU`
(via `circle_inverse_speed_lintegral_Icc_eq` and `Un_and_Hsq_bounds_567`).
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H2_R1

open Polynomial MeasureTheory Set Metric Filter Topology Finset
open scoped ENNReal Real

/- Section 1: Regular values and root-sum continuity / measurability -/

private noncomputable def Sfun (Q : ℂ[X]) (w : ℂ) : ℝ :=
  ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum

private noncomputable def Mfun (β w : ℂ) : ℂ :=
  w / (1 - β * w)

private def critVals (F : ℂ[X]) : Set ℝ :=
  {r : ℝ | ∃ z : ℂ, F.eval z = (r : ℂ) ∧ F.derivative.eval z = 0}

private lemma Sfun_nonneg (Q : ℂ[X]) (w : ℂ) : 0 ≤ Sfun Q w := by
  unfold Sfun
  apply Multiset.sum_nonneg
  intro x hx
  rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
  exact inv_nonneg.mpr (norm_nonneg _)

private lemma ennreal_ofReal_multiset_sum (m : Multiset ℝ) (hm : ∀ x ∈ m, 0 ≤ x) :
    ENNReal.ofReal m.sum = (m.map ENNReal.ofReal).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 0 ≤ a := hm a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, 0 ≤ x := fun x hx => hm x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.sum_cons, Multiset.map_cons]
    rw [ENNReal.ofReal_add ha (Multiset.sum_nonneg hs), ih hs]

private lemma multiset_sum_map_le {α : Type*} (m : Multiset α) (f g : α → ℝ)
    (h : ∀ x ∈ m, f x ≤ g x) : (m.map f).sum ≤ (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self a s))
      (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))

private lemma multiset_sum_map_add {α : Type*} (m : Multiset α) (f g : α → ℝ) :
    (m.map (fun x => f x + g x)).sum = (m.map f).sum + (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    ring

private lemma summable_of_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (htop : (∑' k : ℕ, ENNReal.ofReal (f k)) ≠ ⊤) : Summable f := by
  refine summable_of_sum_le (c := (∑' k : ℕ, ENNReal.ofReal (f k)).toReal) hf (fun s => ?_)
  have h1 : (∑ k ∈ s, ENNReal.ofReal (f k)) ≤ ∑' k : ℕ, ENNReal.ofReal (f k) :=
    ENNReal.sum_le_tsum s
  have h2 := ENNReal.toReal_mono htop h1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hf k),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => hf k)] at h2
  exact h2

private lemma continuousAt_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert i s hi ih =>
    have h1 : ContinuousAt (f i) a := hf i (Finset.mem_insert_self i s)
    have h2 : ContinuousAt (fun x => ∑ j ∈ s, f j x) a :=
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h1.fun_add h2

private lemma deriv_ne_zero_of_monic_deg {F : ℂ[X]} (hFm : F.Monic) (hFd : 2 ≤ F.natDegree) :
    F.derivative ≠ 0 := by
  intro h0
  have hcoeff : F.derivative.coeff (F.natDegree - 1) = (F.natDegree : ℂ) := by
    rw [Polynomial.coeff_derivative]
    have hsub : F.natDegree - 1 + 1 = F.natDegree := by omega
    rw [hsub, hFm.coeff_natDegree, one_mul]
    exact_mod_cast hsub
  rw [h0, Polynomial.coeff_zero] at hcoeff
  have hne : (F.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hne hcoeff.symm

private lemma critVals_finite {F : ℂ[X]} (hFm : F.Monic) (hFd : 2 ≤ F.natDegree) :
    (critVals F).Finite := by
  have hdne : F.derivative ≠ 0 := deriv_ne_zero_of_monic_deg hFm hFd
  refine ((F.derivative.roots.toFinset.finite_toSet).image (fun z : ℂ => (F.eval z).re)).subset ?_
  intro r hr
  rcases hr with ⟨z, hFz, hdz⟩
  refine ⟨z, ?_, ?_⟩
  · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hdne]
    exact hdz
  · change (F.eval z).re = r
    rw [hFz]
    simp

private lemma poly_hasStrictDerivAt_eval (F : ℂ[X]) (z : ℂ) :
    HasStrictDerivAt (fun w : ℂ => F.eval w) (F.derivative.eval z) z := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : HasStrictDerivAt (fun w : ℂ => p.eval w + q.eval w)
        (p.derivative.eval z + q.derivative.eval z) z := hp.fun_add hq
    simpa only [Polynomial.eval_add, Polynomial.derivative_add] using h
  | monomial k a =>
    have h1 : HasStrictDerivAt (fun w : ℂ => a * w ^ k) (a * ((k : ℂ) * z ^ (k - 1))) z :=
      (hasStrictDerivAt_pow k z).const_mul a
    convert h1 using 1
    · ext w; simp [Polynomial.eval_monomial]
    · cases k with
      | zero => simp
      | succ m =>
        simp [Polynomial.eval_monomial]
        ring

private lemma monic_sub_C {F : ℂ[X]} (hFm : F.Monic) (hFd : 1 ≤ F.natDegree) (w : ℂ) :
    (F - C w).Monic ∧ (F - C w).natDegree = F.natDegree := by
  have hlt : (C w).natDegree < F.natDegree := by
    rw [Polynomial.natDegree_C]
    exact hFd
  exact ⟨hFm.sub_of_left (Polynomial.degree_lt_degree hlt),
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt⟩

private lemma card_roots_eq_natDegree_of_monic {P : ℂ[X]} (_hPm : P.Monic) :
    P.roots.card = P.natDegree :=
  (IsAlgClosed.splits P).natDegree_eq_card_roots.symm

private lemma roots_nodup_of_regular {F : ℂ[X]} (hFm : F.Monic) (hFd : 1 ≤ F.natDegree)
    {r : ℝ} (hr : r ∉ critVals F) :
    (F - C (r : ℂ)).roots.Nodup := by
  have hsub := monic_sub_C hFm hFd (r : ℂ)
  have hne : F - C (r : ℂ) ≠ 0 := hsub.1.ne_zero
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  by_cases hz : z ∈ (F - C (r : ℂ)).roots
  · have hFz : F.eval z = (r : ℂ) := by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, sub_eq_zero] at hz
      exact hz
    have hdz : F.derivative.eval z ≠ 0 := fun h0 => hr ⟨z, hFz, h0⟩
    have hmult : (F - C (r : ℂ)).rootMultiplicity z = 1 := by
      have hpos : 0 < (F - C (r : ℂ)).rootMultiplicity z := by
        rw [Polynomial.rootMultiplicity_pos hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_C, hFz, sub_self]
      by_contra hne1
      have hge2 : 2 ≤ (F - C (r : ℂ)).rootMultiplicity z := by omega
      have hdvd : (X - C z) ^ 2 ∣ (F - C (r : ℂ)) :=
        (Polynomial.le_rootMultiplicity_iff hne).mp hge2
      rcases hdvd with ⟨Q, hQ⟩
      have hderiv := congrArg Polynomial.derivative hQ
      simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
        Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
        Nat.cast_ofNat, mul_one] at hderiv
      have heval := congrArg (Polynomial.eval z) hderiv
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow] at heval
      exact hdz heval
    rw [Polynomial.count_roots, hmult]
  · rw [Multiset.count_eq_zero.mpr hz]
    exact zero_le_one

private lemma continuousAt_rootSum_of_regular {X : Type*} [TopologicalSpace X]
    {F : ℂ[X]} (hFm : F.Monic) (hFd : 1 ≤ F.natDegree)
    {r₀ : ℝ} (hr₀ : r₀ ∉ critVals F) {x₀ : X} {g : X → ℂ → ℝ}
    (hg : ∀ z ∈ (F - C (r₀ : ℂ)).roots, ContinuousAt (Function.uncurry g) (x₀, z)) :
    ContinuousAt
      (fun p : ℝ × X =>
        ((F - C (p.1 : ℂ)).roots.map (fun z => g p.2 z / ‖F.derivative.eval z‖)).sum)
      (r₀, x₀) := by
  classical
  have hsub₀ := monic_sub_C hFm hFd (r₀ : ℂ)
  have hne₀ : F - C (r₀ : ℂ) ≠ 0 := hsub₀.1.ne_zero
  have hnodup : (F - C (r₀ : ℂ)).roots.Nodup := roots_nodup_of_regular hFm hFd hr₀
  set S₀ : Finset ℂ := (F - C (r₀ : ℂ)).roots.toFinset
  have hS₀_val : S₀.val = (F - C (r₀ : ℂ)).roots :=
    (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hnodup)
  have hS₀_card : S₀.card = F.natDegree := by
    rw [← Finset.card_val, hS₀_val, card_roots_eq_natDegree_of_monic hsub₀.1, hsub₀.2]
  have hS₀_eval : ∀ z ∈ S₀, F.eval z = (r₀ : ℂ) := by
    intro z hz
    have hz' : z ∈ (F - C (r₀ : ℂ)).roots := by rwa [← hS₀_val]
    rw [Polynomial.mem_roots hne₀, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, sub_eq_zero] at hz'
    exact hz'
  have hS₀_deriv : ∀ z ∈ S₀, F.derivative.eval z ≠ 0 := fun z hz h0 => hr₀ ⟨z, hS₀_eval z hz, h0⟩
  let ψ : ℂ → ℂ → ℂ := fun z =>
    if hz : F.derivative.eval z ≠ 0 then
      (poly_hasStrictDerivAt_eval F z).localInverse (fun w => F.eval w) (F.derivative.eval z) z hz
    else fun _ => z
  have hψ_at : ∀ z ∈ S₀, ψ z (r₀ : ℂ) = z := by
    intro z hz
    have hdz := hS₀_deriv z hz
    simp only [ψ, dif_pos hdz]
    rw [← hS₀_eval z hz]
    exact ((poly_hasStrictDerivAt_eval F z).eventually_left_inverse hdz).self_of_nhds
  have hψ_cont : ∀ z ∈ S₀, ContinuousAt (ψ z) (r₀ : ℂ) := by
    intro z hz
    have hdz := hS₀_deriv z hz
    simp only [ψ, dif_pos hdz]
    rw [← hS₀_eval z hz]
    exact ((poly_hasStrictDerivAt_eval F z).to_localInverse hdz).hasDerivAt.continuousAt
  have hψ_right : ∀ z ∈ S₀, ∀ᶠ w in 𝓝 (r₀ : ℂ), F.eval (ψ z w) = w := by
    intro z hz
    have hdz := hS₀_deriv z hz
    simp only [ψ, dif_pos hdz]
    rw [← hS₀_eval z hz]
    exact (poly_hasStrictDerivAt_eval F z).eventually_right_inverse hdz
  have hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ z₁ ∈ S₀, ∀ z₂ ∈ S₀, z₁ ≠ z₂ → 2 * δ ≤ dist z₁ z₂ := by
    by_cases hpair : (S₀.offDiag).Nonempty
    · obtain ⟨⟨z₁, z₂⟩, hmem, hmin⟩ :=
        S₀.offDiag.exists_min_image (fun p : ℂ × ℂ => dist p.1 p.2) hpair
      have hpos : 0 < dist z₁ z₂ := dist_pos.mpr (Finset.mem_offDiag.mp hmem).2.2
      refine ⟨dist z₁ z₂ / 2, half_pos hpos, fun a ha b hb hab => ?_⟩
      have hmem' : (a, b) ∈ S₀.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
      have hle := hmin (a, b) hmem'
      linarith
    · refine ⟨1, zero_lt_one, fun a ha b hb hab => ?_⟩
      exact absurd ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩ hpair
  obtain ⟨δ, hδpos, hδsep⟩ := hsep
  have hev : ∀ᶠ r : ℝ in 𝓝 r₀, ∀ z ∈ S₀,
      dist (ψ z (r : ℂ)) z < δ ∧ F.eval (ψ z (r : ℂ)) = (r : ℂ) := by
    rw [Finset.eventually_all]
    intro z hz
    have h1 : ∀ᶠ r : ℝ in 𝓝 r₀, dist (ψ z (r : ℂ)) z < δ := by
      have hc : ContinuousAt (fun r : ℝ => ψ z (r : ℂ)) r₀ :=
        (hψ_cont z hz).comp Complex.continuous_ofReal.continuousAt
      have := hc.eventually (Metric.ball_mem_nhds (ψ z (r₀ : ℂ)) hδpos)
      simpa [Metric.mem_ball, hψ_at z hz] using this
    have h2 : ∀ᶠ r : ℝ in 𝓝 r₀, F.eval (ψ z (r : ℂ)) = (r : ℂ) :=
      Complex.continuous_ofReal.continuousAt.eventually (hψ_right z hz)
    exact h1.and h2
  have hev_eq : ∀ᶠ p : ℝ × X in 𝓝 (r₀, x₀),
      ((F - C (p.1 : ℂ)).roots.map (fun w => g p.2 w / ‖F.derivative.eval w‖)).sum =
      ∑ z ∈ S₀, g p.2 (ψ z (p.1 : ℂ)) / ‖F.derivative.eval (ψ z (p.1 : ℂ))‖ := by
    filter_upwards [continuous_fst.continuousAt.eventually hev] with p hp
    have hsub := monic_sub_C hFm hFd (p.1 : ℂ)
    have hne : F - C (p.1 : ℂ) ≠ 0 := hsub.1.ne_zero
    have hinj : Set.InjOn (fun z => ψ z (p.1 : ℂ)) (S₀ : Set ℂ) := by
      intro z₁ hz₁ z₂ hz₂ heq
      dsimp only at heq
      by_contra hne12
      have h1 := (hp z₁ hz₁).1
      have h2 := (hp z₂ hz₂).1
      have htri : dist z₁ z₂ ≤ dist (ψ z₁ (p.1 : ℂ)) z₁ + dist (ψ z₂ (p.1 : ℂ)) z₂ := by
        calc dist z₁ z₂
            ≤ dist z₁ (ψ z₁ (p.1 : ℂ)) + dist (ψ z₁ (p.1 : ℂ)) z₂ := dist_triangle _ _ _
          _ = dist (ψ z₁ (p.1 : ℂ)) z₁ + dist (ψ z₂ (p.1 : ℂ)) z₂ := by rw [dist_comm z₁, heq]
      have hle := hδsep z₁ hz₁ z₂ hz₂ hne12
      linarith
    have hroots_eq : (F - C (p.1 : ℂ)).roots = S₀.val.map (fun z => ψ z (p.1 : ℂ)) := by
      have himg_nodup : (S₀.val.map (fun z => ψ z (p.1 : ℂ))).Nodup := by
        rw [← Finset.image_val_of_injOn hinj]
        exact (S₀.image (fun z => ψ z (p.1 : ℂ))).nodup
      have hle : S₀.val.map (fun z => ψ z (p.1 : ℂ)) ≤ (F - C (p.1 : ℂ)).roots := by
        rw [Multiset.le_iff_subset himg_nodup]
        intro w hw
        rcases Multiset.mem_map.mp hw with ⟨z, hz, rfl⟩
        rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_C, (hp z hz).2, sub_self]
      have hcard : (F - C (p.1 : ℂ)).roots.card ≤ (S₀.val.map (fun z => ψ z (p.1 : ℂ))).card := by
        rw [Multiset.card_map, Finset.card_val, hS₀_card,
          card_roots_eq_natDegree_of_monic hsub.1, hsub.2]
      exact (Multiset.eq_of_le_of_card_le hle hcard).symm
    rw [hroots_eq, Multiset.map_map]
    rfl
  have hsum_cont : ContinuousAt
      (fun p : ℝ × X => ∑ z ∈ S₀, g p.2 (ψ z (p.1 : ℂ)) / ‖F.derivative.eval (ψ z (p.1 : ℂ))‖)
      (r₀, x₀) := by
    refine continuousAt_finset_sum_real S₀ (fun z hz => ?_)
    have hofR : ContinuousAt (fun p : ℝ × X => (p.1 : ℂ)) (r₀, x₀) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousAt
    have hψp : ContinuousAt (fun p : ℝ × X => ψ z (p.1 : ℂ)) (r₀, x₀) :=
      (hψ_cont z hz).comp (f := fun p : ℝ × X => (p.1 : ℂ)) hofR
    have hnum : ContinuousAt (fun p : ℝ × X => g p.2 (ψ z (p.1 : ℂ))) (r₀, x₀) := by
      have hz' : z ∈ (F - C (r₀ : ℂ)).roots := by rwa [← hS₀_val]
      have hpair : ContinuousAt (fun p : ℝ × X => (p.2, ψ z (p.1 : ℂ))) (r₀, x₀) :=
        continuous_snd.continuousAt.prodMk hψp
      have hg' : ContinuousAt (Function.uncurry g) (x₀, ψ z (r₀ : ℂ)) := by
        rw [hψ_at z hz]; exact hg z hz'
      exact hg'.comp (f := fun p : ℝ × X => (p.2, ψ z (p.1 : ℂ))) hpair
    have hden : ContinuousAt (fun p : ℝ × X => ‖F.derivative.eval (ψ z (p.1 : ℂ))‖) (r₀, x₀) :=
      (F.derivative.continuous.continuousAt.comp (f := fun p : ℝ × X => ψ z (p.1 : ℂ)) hψp).norm
    have hden_ne : ‖F.derivative.eval (ψ z (r₀ : ℂ))‖ ≠ 0 := by
      rw [hψ_at z hz, norm_ne_zero_iff]
      exact hS₀_deriv z hz
    exact hnum.div hden hden_ne
  exact hsum_cont.congr (hev_eq.mono fun p hp => hp.symm)

/- Section 2: Power series and scalar Parseval -/

private noncomputable def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f 0 / (k.factorial : ℂ)

private lemma hasSum_taylorCoeff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (1 / 3)))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 3) :
    Summable (fun k : ℕ => ‖taylorCoeff f k‖ * η ^ k) ∧
    ∀ β : ℂ, ‖β‖ ≤ η → HasSum (fun k : ℕ => taylorCoeff f k * β ^ k) (f β) := by
  set R : ℝ := (η + 1 / 3) / 2
  have hηR : η < R := by dsimp [R]; linarith
  have hR0 : 0 < R := lt_trans hη0 hηR
  have hR1 : R < 1 / 3 := by dsimp [R]; linarith
  set Rnn : NNReal := ⟨R, hR0.le⟩
  have hsub : Metric.closedBall (0 : ℂ) (Rnn : ℝ) ⊆ Metric.ball (0 : ℂ) (1 / 3) := by
    intro w hw
    simp only [Metric.mem_closedBall, dist_zero_right] at hw
    simp only [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hw hR1
  have hp : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 Rnn) 0 Rnn :=
    (hf.mono hsub).hasFPowerSeriesOnBall (by exact_mod_cast hR0)
  have hcoeff : ∀ k : ℕ, ∀ w : ℂ, cauchyPowerSeries f 0 Rnn k (fun _ => w) = taylorCoeff f k * w ^ k := by
    intro k w
    have hfac := hp.factorial_smul (1 : ℂ) k
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hfac
    have h1 : cauchyPowerSeries f 0 Rnn k (fun _ => (1 : ℂ)) = taylorCoeff f k := by
      have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfac' : (k.factorial : ℂ) * cauchyPowerSeries f 0 Rnn k (fun _ => (1 : ℂ)) =
          iteratedDeriv k f 0 := by
        simpa [nsmul_eq_mul] using hfac
      rw [taylorCoeff, eq_div_iff hk, mul_comm]
      exact hfac'
    have hpow : cauchyPowerSeries f 0 Rnn k (fun _ => w) =
        w ^ k * cauchyPowerSeries f 0 Rnn k (fun _ => (1 : ℂ)) := by
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (cauchyPowerSeries f 0 Rnn k).map_smul_univ (fun _ : Fin k => w) (fun _ : Fin k => (1 : ℂ))
    rw [hpow, h1, mul_comm]
  have hs : Summable (fun k : ℕ => ‖taylorCoeff f k‖ * η ^ k) := by
    have hlt : (ENNReal.ofReal η) < (Rnn : ENNReal) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hη0.le]
      exact_mod_cast hηR
    have hrad : (η : ℂ) ∈ Metric.eball (0 : ℂ) (cauchyPowerSeries f 0 Rnn).radius := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hη0.le]
      exact lt_of_lt_of_le hlt hp.r_le
    have hsum := (cauchyPowerSeries f 0 Rnn).summable_norm_apply hrad
    refine hsum.congr (fun k => ?_)
    rw [hcoeff k (η : ℂ), norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη0.le]
  refine ⟨hs, fun β hβ => ?_⟩
  have hmem : β ∈ Metric.eball (0 : ℂ) Rnn := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
      ENNReal.ofReal_eq_coe_nnreal (norm_nonneg β)]
    exact_mod_cast (lt_of_le_of_lt hβ hηR)
  have hhas := hp.hasSum hmem
  simpa [zero_add, hcoeff] using hhas

private lemma integral_exp_I_int_mul_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) = 0 := by
  have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
  have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * Real.pi) hc
  have hexp : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [h, hexp]
  simp

private lemma parseval_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    (hs : Summable (fun k : ℕ => ‖a k‖ * η ^ k))
    (hsum : ∀ φ : ℝ,
      HasSum (fun k : ℕ => a k * ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ k)
        (f ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))) :
    (∑' k : ℕ, ENNReal.ofReal (‖a k‖ ^ 2 * η ^ (2 * k))) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (‖f ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2) := by
  set M : ℝ := ∑' k : ℕ, ‖a k‖ * η ^ k
  let S : ℕ → ℝ → ℂ := fun N φ =>
    ∑ k ∈ Finset.range N, a k * ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ k
  have hS_norm : ∀ N φ, ‖S N φ‖ ≤ M := by
    intro N φ
    calc ‖S N φ‖
        ≤ ∑ k ∈ Finset.range N, ‖a k * ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ k‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.range N, ‖a k‖ * η ^ k := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le,
            Complex.norm_exp_I_mul_ofReal, mul_one]
      _ ≤ M := hs.sum_le_tsum (Finset.range N) (fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hη.le _))
  have hS_int : ∀ N : ℕ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ‖S N φ‖ ^ 2) =
        (2 * Real.pi) * ∑ k ∈ Finset.range N, ‖a k‖ ^ 2 * η ^ (2 * k) := by
    intro N
    have hpt : ∀ φ : ℝ, ‖S N φ‖ ^ 2 =
        (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          a j * star (a k) * ((η : ℂ) ^ (j + k)) *
            Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ))).re := by
      intro φ
      have hsq : (‖S N φ‖ ^ 2 : ℝ) = (S N φ * star (S N φ)).re := by
        have h1 : S N φ * star (S N φ) = ((‖S N φ‖ ^ 2 : ℝ) : ℂ) := by
          simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (S N φ)
        rw [h1, Complex.ofReal_re]
      rw [hsq]
      congr 1
      change (∑ j ∈ Finset.range N, a j * ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ j) *
          star (∑ k ∈ Finset.range N, a k * ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ k) = _
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hconj : star (((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ k) =
          (η : ℂ) ^ k * Complex.exp (-Complex.I * (k : ℂ) * (φ : ℂ)) := by
        rw [star_pow, star_mul, Complex.star_def, Complex.conj_ofReal,
          ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_comm,
          mul_pow, ← Complex.exp_nat_mul]
        congr 2
        ring
      have hexp_j : ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ j =
          (η : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (φ : ℂ)) := by
        rw [mul_pow, ← Complex.exp_nat_mul]
        congr 2
        ring
      have hstar_prod : star (a k * ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ k) =
          star (a k) * ((η : ℂ) ^ k * Complex.exp (-Complex.I * (k : ℂ) * (φ : ℂ))) := by
        rw [star_mul, mul_comm, hconj]
      rw [hstar_prod, hexp_j]
      have hexp_mul : Complex.exp (Complex.I * (j : ℂ) * (φ : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (φ : ℂ)) =
          Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc a j * ((η : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (φ : ℂ))) *
            (star (a k) * ((η : ℂ) ^ k * Complex.exp (-Complex.I * (k : ℂ) * (φ : ℂ))))
          = a j * star (a k) * ((η : ℂ) ^ j * (η : ℂ) ^ k) *
            (Complex.exp (Complex.I * (j : ℂ) * (φ : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (φ : ℂ))) := by ring
        _ = a j * star (a k) * (η : ℂ) ^ (j + k) *
            Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
            rw [← pow_add, hexp_mul]
    simp_rw [hpt]
    have hint_term : ∀ j k : ℕ, IntervalIntegrable
        (fun φ : ℝ => a j * star (a k) * (η : ℂ) ^ (j + k) *
          Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)))
        volume 0 (2 * Real.pi) := fun j k => (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint_inner : ∀ j : ℕ, IntervalIntegrable
        (fun φ : ℝ => ∑ k ∈ Finset.range N,
          a j * star (a k) * (η : ℂ) ^ (j + k) *
            Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)))
        volume 0 (2 * Real.pi) := fun j =>
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint_all : IntervalIntegrable
        (fun φ : ℝ => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          a j * star (a k) * (η : ℂ) ^ (j + k) *
            Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hre : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          a j * star (a k) * (η : ℂ) ^ (j + k) *
            Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ))).re) =
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            a j * star (a k) * (η : ℂ) ^ (j + k) *
              Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ))).re :=
      Complex.reCLM.intervalIntegral_comp_comm hint_all
    rw [hre]
    rw [intervalIntegral.integral_finsetSum (fun j _ => hint_inner j)]
    have hinner : ∀ j ∈ Finset.range N,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∑ k ∈ Finset.range N,
            a j * star (a k) * (η : ℂ) ^ (j + k) *
              Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ))) =
        a j * star (a j) * (η : ℂ) ^ (2 * j) * ((2 * Real.pi : ℝ) : ℂ) := by
      intro j hj
      rw [intervalIntegral.integral_finsetSum (fun k _ => hint_term j k)]
      simp_rw [intervalIntegral.integral_const_mul]
      rw [Finset.sum_eq_single j]
      · simp [two_mul]
      · intro k _ hkj
        have hm : (j : ℤ) - (k : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkj.symm)
        rw [integral_exp_I_int_mul_zero hm, mul_zero]
      · intro hj'; exact absurd hj hj'
    rw [Finset.sum_congr rfl hinner, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h1 : (a j * star (a j) * (η : ℂ) ^ (2 * j) * ((2 * Real.pi : ℝ) : ℂ)) =
        (((2 * Real.pi) * (‖a j‖ ^ 2 * η ^ (2 * j)) : ℝ) : ℂ) := by
      have hconj_j : a j * star (a j) = ((‖a j‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (a j)
      rw [hconj_j]
      push_cast
      ring
    rw [h1, Complex.ofReal_re]
  have htend_pt : ∀ φ : ℝ, Tendsto (fun N => ‖S N φ‖ ^ 2) atTop
      (𝓝 (‖f ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2)) := by
    intro φ
    exact (((hsum φ).tendsto_sum_nat).norm).pow 2
  have htend_int : Tendsto (fun N => ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖S N φ‖ ^ 2) atTop
      (𝓝 (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M ^ 2)
      (Eventually.of_forall fun N => ((by fun_prop : Continuous fun φ : ℝ => ‖S N φ‖ ^ 2).aestronglyMeasurable))
      (Eventually.of_forall fun N => Eventually.of_forall fun φ _ => ?_)
      intervalIntegrable_const
      (Eventually.of_forall fun φ _ => htend_pt φ)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hS_norm N φ) 2
  have hs2 : Summable (fun k : ℕ => ‖a k‖ ^ 2 * η ^ (2 * k)) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (pow_nonneg hη.le _))
      (fun k => ?_) (hs.mul_left M)
    have hle : ‖a k‖ * η ^ k ≤ M :=
      hs.le_tsum k (fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg hη.le _))
    have hsq : ‖a k‖ ^ 2 * η ^ (2 * k) = (‖a k‖ * η ^ k) * (‖a k‖ * η ^ k) := by
      rw [two_mul, pow_add]; ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hle (mul_nonneg (norm_nonneg _) (pow_nonneg hη.le _))
  have heq_real : (2 * Real.pi) * (∑' k : ℕ, ‖a k‖ ^ 2 * η ^ (2 * k)) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖f ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 := by
    have h1 : Tendsto (fun N => (2 * Real.pi) * ∑ k ∈ Finset.range N, ‖a k‖ ^ 2 * η ^ (2 * k))
        atTop (𝓝 ((2 * Real.pi) * ∑' k : ℕ, ‖a k‖ ^ 2 * η ^ (2 * k))) :=
      hs2.hasSum.tendsto_sum_nat.const_mul (2 * Real.pi)
    simp_rw [← hS_int] at h1
    exact tendsto_nhds_unique h1 htend_int
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hf_int : IntegrableOn (fun φ : ℝ => ‖f ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2)
      (Set.Icc 0 (2 * Real.pi)) := by
    have hmeas : AEStronglyMeasurable
        (fun φ : ℝ => ‖f ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2)
        (volume.restrict (Set.Icc 0 (2 * Real.pi))) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun N => (by fun_prop : Continuous fun φ : ℝ => ‖S N φ‖ ^ 2).aestronglyMeasurable)
        (Eventually.of_forall htend_pt)
    refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M ^ 2)) hmeas ?_
    refine Eventually.of_forall fun φ => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_of_tendsto (htend_pt φ) (Eventually.of_forall fun N =>
      pow_le_pow_left₀ (norm_nonneg _) (hS_norm N φ) 2)
  have hlint_eq : ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (‖f ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2) =
      ENNReal.ofReal (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    rw [intervalIntegral.integral_of_le h2pi.le, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hlint_eq, ← heq_real, ENNReal.ofReal_mul h2pi.le, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2pi).ne' ENNReal.ofReal_ne_top, one_mul,
    ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (sq_nonneg _) (pow_nonneg hη.le _)) hs2]

private lemma continuousAt_taylorCoeff_u {F : ℂ[X]} {u : ℂ → ℂ → ℂ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Metric.ball (0 : ℂ) (1 / 3) ×ˢ {z : ℂ | ‖F.eval z‖ ≤ 3}))
    (hu_diff : ∀ z : ℂ, ‖F.eval z‖ ≤ 3 → DifferentiableOn ℂ (fun β => u β z) (Metric.ball (0 : ℂ) (1 / 3)))
    {z₀ : ℂ} (hz₀ : ‖F.eval z₀‖ < 3) (k : ℕ) :
    ContinuousAt (fun z : ℂ => taylorCoeff (fun β => u β z) k) z₀ := by
  set r₀ : ℝ := 1 / 6
  have hr₀_pos : 0 < r₀ := by norm_num [r₀]
  have hsub_ball : Metric.closedBall (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) (1 / 3) := by
    intro w hw
    simp only [Metric.mem_closedBall, dist_zero_right, r₀] at hw
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hopen : IsOpen {z : ℂ | ‖F.eval z‖ < 3} :=
    isOpen_lt F.continuous.norm continuous_const
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  set δ' : ℝ := δ / 2
  have hδ'pos : 0 < δ' := half_pos hδpos
  have hKsub : Metric.closedBall z₀ δ' ⊆ {z : ℂ | ‖F.eval z‖ < 3} := by
    intro z hz
    exact hδsub (lt_of_le_of_lt hz (half_lt_self hδpos))
  have hKsub_le : Metric.closedBall z₀ δ' ⊆ {z : ℂ | ‖F.eval z‖ ≤ 3} := by
    intro z hz
    have hlt : ‖F.eval z‖ < 3 := hKsub hz
    exact hlt.le
  have hform : ∀ z ∈ Metric.closedBall z₀ δ',
      taylorCoeff (fun β => u β z) k =
        (2 * Real.pi * Complex.I)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap 0 r₀) θ * ((1 / (circleMap 0 r₀ θ) ^ (k + 1)) * u (circleMap 0 r₀ θ) z) := by
    intro z hz
    have hdiff_z : DifferentiableOn ℂ (fun β => u β z) (Metric.ball 0 (1 / 3)) :=
      hu_diff z (hKsub_le hz)
    have hdc : DiffContOnCl ℂ (fun β => u β z) (Metric.ball 0 r₀) :=
      (hdiff_z.mono (closure_ball_subset_closedBall.trans hsub_ball)).diffContOnCl
    have hci := hdc.circleIntegral_one_div_sub_center_pow_smul hr₀_pos k
    simp only [sub_zero, smul_eq_mul] at hci
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [taylorCoeff, div_eq_mul_inv, mul_comm (iteratedDeriv k (fun β => u β z) 0)]
    have hci' : (2 * Real.pi * Complex.I)⁻¹ * (∮ ζ in C(0, r₀), (1 / ζ ^ (k + 1)) * u ζ z) =
        (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun β => u β z) 0 := by
      rw [hci]
      field_simp [h2piI, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    rw [← hci', circleIntegral]
    simp only [smul_eq_mul]
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) r₀ ×ˢ Metric.closedBall z₀ δ') :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hu_cont_K : ContinuousOn (Function.uncurry u)
      (Metric.closedBall (0 : ℂ) r₀ ×ˢ Metric.closedBall z₀ δ') :=
    hu_cont.mono (Set.prod_mono hsub_ball hKsub_le)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hu_cont_K
  set B : ℝ := r₀ * (r₀ ^ (k + 1))⁻¹ * max C 0
  have hcont_int : ContinuousAt
      (fun z : ℂ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 r₀) θ * ((1 / (circleMap 0 r₀ θ) ^ (k + 1)) * u (circleMap 0 r₀ θ) z))
      z₀ := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [Metric.closedBall_mem_nhds z₀ hδ'pos] with z hz
      have hcθ : Continuous (fun θ : ℝ => u (circleMap 0 r₀ θ) z) := by
        have h1 : Continuous (fun θ : ℝ => (circleMap 0 r₀ θ, z)) :=
          (continuous_circleMap 0 r₀).prodMk continuous_const
        exact hu_cont_K.comp_continuous h1 (fun θ => ⟨by simp [circleMap, abs_of_pos hr₀_pos], hz⟩)
      have hc2 : Continuous (fun θ : ℝ =>
          deriv (circleMap 0 r₀) θ * ((1 / (circleMap 0 r₀ θ) ^ (k + 1)) * u (circleMap 0 r₀ θ) z)) := by
        have hderiv : ∀ θ : ℝ, deriv (circleMap 0 r₀) θ = circleMap 0 r₀ θ * Complex.I :=
          fun θ => deriv_circleMap 0 r₀ θ
        simp_rw [hderiv]
        have hne : ∀ θ : ℝ, (circleMap 0 r₀ θ) ^ (k + 1) ≠ 0 := fun θ =>
          pow_ne_zero _ (by simp [circleMap, hr₀_pos.ne'])
        exact ((continuous_circleMap 0 r₀).mul continuous_const).mul
          ((continuous_const.div ((continuous_circleMap 0 r₀).pow _) hne).mul hcθ)
      exact hc2.aestronglyMeasurable
    · filter_upwards [Metric.closedBall_mem_nhds z₀ hδ'pos] with z hz
      refine Eventually.of_forall fun θ _ => ?_
      rw [deriv_circleMap, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        norm_div, norm_one, norm_pow, norm_circleMap_zero, abs_of_pos hr₀_pos, one_div, ← mul_assoc]
      have hu_le : ‖u (circleMap 0 r₀ θ) z‖ ≤ max C 0 :=
        (hC (circleMap 0 r₀ θ, z) ⟨by simp [circleMap, abs_of_pos hr₀_pos], hz⟩).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left hu_le
        (mul_nonneg hr₀_pos.le (inv_nonneg.mpr (pow_nonneg hr₀_pos.le _)))
    · refine Eventually.of_forall fun θ _ => ?_
      have hmem_open : (circleMap 0 r₀ θ, z₀) ∈ Metric.ball (0 : ℂ) (1 / 3) ×ˢ {z : ℂ | ‖F.eval z‖ < 3} := by
        refine ⟨?_, hz₀⟩
        simp only [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr₀_pos, r₀]
        norm_num
      have hnhds : Metric.ball (0 : ℂ) (1 / 3) ×ˢ {z : ℂ | ‖F.eval z‖ ≤ 3} ∈
          𝓝 (circleMap 0 r₀ θ, z₀) :=
        Filter.mem_of_superset
          ((Metric.isOpen_ball.prod hopen).mem_nhds hmem_open)
          (Set.prod_mono Subset.rfl (fun z (hz : ‖F.eval z‖ < 3) => hz.le))
      have hu_z : ContinuousAt (fun z : ℂ => u (circleMap 0 r₀ θ) z) z₀ :=
        (hu_cont.continuousAt hnhds).comp (f := fun z : ℂ => (circleMap 0 r₀ θ, z))
          (continuousAt_const.prodMk continuousAt_id)
      exact (continuousAt_const.mul (continuousAt_const.mul hu_z))
  have hcont_mul : ContinuousAt
      (fun z : ℂ => (2 * Real.pi * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap 0 r₀) θ * ((1 / (circleMap 0 r₀ θ) ^ (k + 1)) * u (circleMap 0 r₀ θ) z))
      z₀ :=
    continuousAt_const.mul hcont_int
  exact hcont_mul.congr (Filter.mem_of_superset (Metric.closedBall_mem_nhds z₀ hδ'pos)
    (fun z hz => (hform z hz).symm))

/- Section 3: Moebius circle geometry and polynomial rescaling -/

private lemma mobius_circle_param {β : ℂ} (hβ : ‖β‖ < 1 / 3) (hb : β.im ≠ 0) :
    let a : ℝ := β.re
    let b : ℝ := β.im
    let w₀ : ℂ := Complex.I / (2 * (b : ℂ))
    let T : ℝ := 1 / (2 * |b|)
    let θ : ℝ → ℝ := fun r =>
      (if 0 < b then -Real.pi / 2 else Real.pi / 2) + 2 * Real.arctan (b * r / (1 - a * r))
    (∀ r ∈ Set.Icc (-3 : ℝ) 3,
      Mfun β (r : ℂ) = w₀ + (T : ℂ) * Complex.exp (Complex.I * (θ r : ℂ)) ∧
      HasDerivAt θ (2 * b / ‖1 - β * (r : ℂ)‖ ^ 2) r) ∧
    Set.InjOn θ (Set.Icc (-3 : ℝ) 3) ∧
    ((0 < b → θ '' Set.Icc (-3 : ℝ) 3 ⊆ Set.Icc (-3 * Real.pi / 2) (Real.pi / 2)) ∧
     (b < 0 → θ '' Set.Icc (-3 : ℝ) 3 ⊆ Set.Icc (-Real.pi / 2) (3 * Real.pi / 2))) := by
  intro a b w₀ T θ
  have h1ar_pos : ∀ r ∈ Set.Icc (-3 : ℝ) 3, 0 < 1 - a * r := by
    intro r hr
    have ha : |a| < 1 / 3 := lt_of_le_of_lt (Complex.abs_re_le_norm β) hβ
    have hr' : |r| ≤ 3 := abs_le.mpr ⟨hr.1, hr.2⟩
    have hmul : |a * r| < 1 := by
      rw [abs_mul]
      calc |a| * |r| ≤ |a| * 3 := mul_le_mul_of_nonneg_left hr' (abs_nonneg _)
        _ < (1 / 3) * 3 := by linarith
        _ = 1 := by norm_num
    linarith [(abs_lt.mp hmul).2]
  have hden_eq : ∀ r : ℝ, ‖1 - β * (r : ℂ)‖ ^ 2 = (1 - a * r) ^ 2 + (b * r) ^ 2 := by
    intro r
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [a, b]
    ring
  have hden_ne : ∀ r ∈ Set.Icc (-3 : ℝ) 3, (1 : ℂ) - β * (r : ℂ) ≠ 0 := by
    intro r hr h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    linarith [h1ar_pos r hr]
  have hmain : ∀ r ∈ Set.Icc (-3 : ℝ) 3,
      Mfun β (r : ℂ) = w₀ + (T : ℂ) * Complex.exp (Complex.I * (θ r : ℂ)) ∧
      HasDerivAt θ (2 * b / ‖1 - β * (r : ℂ)‖ ^ 2) r := by
    intro r hr
    have hpos := h1ar_pos r hr
    have hne : 1 - a * r ≠ 0 := hpos.ne'
    have hne_c : ((1 - a * r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    set D : ℂ := ((1 - a * r : ℝ) : ℂ) - Complex.I * ((b * r : ℝ) : ℂ)
    set N : ℂ := ((1 - a * r : ℝ) : ℂ) + Complex.I * ((b * r : ℝ) : ℂ)
    have hden_c : D = 1 - β * (r : ℂ) := by
      dsimp only [D]
      apply Complex.ext <;> simp [a, b]
    have hD_ne : D ≠ 0 := by rw [hden_c]; exact hden_ne r hr
    constructor
    · set α : ℝ := Real.arctan (b * r / (1 - a * r))
      have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
        ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
      have hcos_ne : (Real.cos α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
      have htan : Real.sin α / Real.cos α = b * r / (1 - a * r) := by
        rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      have hsin_eq : (Real.sin α : ℂ) * ((1 - a * r : ℝ) : ℂ) = (Real.cos α : ℂ) * ((b * r : ℝ) : ℂ) := by
        have htan_c : (Real.sin α : ℂ) / (Real.cos α : ℂ) = ((b * r : ℝ) : ℂ) / ((1 - a * r : ℝ) : ℂ) := by
          exact_mod_cast htan
        rw [div_eq_div_iff hcos_ne hne_c] at htan_c
        exact htan_c.trans (mul_comm _ _)
      have hexp2 : Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) = N / D := by
        have h1 : Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) =
            Complex.exp ((α : ℂ) * Complex.I) / Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_sub]
          congr 1
          push_cast
          ring
        rw [h1, Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, neg_mul,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have hdenom_ne : (Real.cos α : ℂ) + -((Real.sin α : ℂ) * Complex.I) ≠ 0 := by
          intro hzero
          have hmul := congrArg (fun z : ℂ => z * ((1 - a * r : ℝ) : ℂ)) hzero
          simp only [zero_mul] at hmul
          have h2 : (Real.cos α : ℂ) * D = 0 := by
            dsimp only [D]
            linear_combination hmul + Complex.I * hsin_eq
          exact (mul_ne_zero hcos_ne hD_ne) h2
        rw [div_eq_div_iff hdenom_ne hD_ne]
        dsimp only [N, D]
        linear_combination 2 * Complex.I * hsin_eq
      have hTexp : (T : ℂ) * Complex.exp (Complex.I * (θ r : ℂ)) =
          -(Complex.I / (2 * (b : ℂ))) * (N / D) := by
        dsimp only [T, θ]
        split_ifs with hbpos
        · have habs : |b| = b := abs_of_pos hbpos
          rw [habs]
          have hexp_split : Complex.exp (Complex.I * ((-Real.pi / 2 + 2 * α : ℝ) : ℂ)) =
              -Complex.I * Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) := by
            rw [Complex.ofReal_add, mul_add, Complex.exp_add]
            congr 1
            have : Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = -(Real.pi / 2 * Complex.I) := by
              push_cast; ring
            rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
          rw [hexp_split, hexp2]
          push_cast
          ring
        · have hbneg : b < 0 := lt_of_le_of_ne (not_lt.mp hbpos) hb
          have habs : |b| = -b := abs_of_neg hbneg
          rw [habs]
          have hexp_split : Complex.exp (Complex.I * ((Real.pi / 2 + 2 * α : ℝ) : ℂ)) =
              Complex.I * Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) := by
            rw [Complex.ofReal_add, mul_add, Complex.exp_add]
            congr 1
            have : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = Real.pi / 2 * Complex.I := by
              push_cast; ring
            rw [this, Complex.exp_pi_div_two_mul_I]
          rw [hexp_split, hexp2]
          push_cast
          ring
      rw [hTexp, Mfun, ← hden_c]
      dsimp only [w₀]
      have hDN : D - N = -2 * Complex.I * ((b : ℂ) * (r : ℂ)) := by
        dsimp only [D, N]
        rw [Complex.ofReal_mul]
        ring
      have hstep1 : Complex.I / (2 * (b : ℂ)) + -(Complex.I / (2 * (b : ℂ))) * (N / D) =
          (Complex.I / (2 * (b : ℂ))) * ((D - N) / D) := by
        field_simp [hbc, hD_ne]
        ring
      rw [hstep1, hDN]
      have hstep2 : (Complex.I / (2 * (b : ℂ))) * ((-2 * Complex.I * ((b : ℂ) * (r : ℂ))) / D) =
          (r : ℂ) / D := by
        field_simp [hbc, hD_ne]
        linear_combination (-(r : ℂ)) * Complex.I_sq
      exact hstep2.symm
    · have hnum : HasDerivAt (fun x : ℝ => b * x) b r := by
        simpa using (hasDerivAt_id' r).const_mul b
      have hden : HasDerivAt (fun x : ℝ => 1 - a * x) (-a) r := by
        have h1 : HasDerivAt (fun x : ℝ => a * x) a r := by
          simpa using (hasDerivAt_id' r).const_mul a
        simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub h1
      have hquot : HasDerivAt (fun x : ℝ => b * x / (1 - a * x))
          ((b * (1 - a * r) - b * r * (-a)) / (1 - a * r) ^ 2) r :=
        hnum.fun_div hden hne
      have harctan : HasDerivAt (fun x : ℝ => Real.arctan (b * x / (1 - a * x)))
          (1 / (1 + (b * r / (1 - a * r)) ^ 2) * ((b * (1 - a * r) - b * r * (-a)) / (1 - a * r) ^ 2)) r :=
        (Real.hasDerivAt_arctan _).comp r hquot
      have hθ : HasDerivAt θ
          (2 * (1 / (1 + (b * r / (1 - a * r)) ^ 2) * ((b * (1 - a * r) - b * r * (-a)) / (1 - a * r) ^ 2))) r := by
        have h2 := (hasDerivAt_const r (if 0 < b then -Real.pi / 2 else Real.pi / 2)).fun_add
          (harctan.const_mul 2)
        simpa only [zero_add] using h2
      convert hθ using 1
      rw [hden_eq r]
      have hsum_pos : (1 - a * r) ^ 2 + (b * r) ^ 2 ≠ 0 := by positivity
      have h1plus_pos : 1 + (b * r / (1 - a * r)) ^ 2 ≠ 0 := by positivity
      field_simp [hne, hsum_pos, h1plus_pos]
      ring
  refine ⟨hmain, ?_, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    dsimp only [θ] at heq
    have harctan_eq : Real.arctan (b * r₁ / (1 - a * r₁)) = Real.arctan (b * r₂ / (1 - a * r₂)) := by
      linarith
    have hq_eq : b * r₁ / (1 - a * r₁) = b * r₂ / (1 - a * r₂) := by
      have := congrArg Real.tan harctan_eq
      rwa [Real.tan_arctan, Real.tan_arctan] at this
    have h1 := (h1ar_pos r₁ hr₁).ne'
    have h2 := (h1ar_pos r₂ hr₂).ne'
    have hcross : b * r₁ * (1 - a * r₂) = b * r₂ * (1 - a * r₁) := by
      rwa [div_eq_div_iff h1 h2] at hq_eq
    have hdiff : b * (r₁ - r₂) = 0 := by linarith
    have := (mul_eq_zero.mp hdiff).resolve_left hb
    linarith
  · intro hbpos y hy
    rcases hy with ⟨r, _, rfl⟩
    dsimp only [θ]
    rw [if_pos hbpos]
    have h1 := Real.neg_pi_div_two_lt_arctan (b * r / (1 - a * r))
    have h2 := Real.arctan_lt_pi_div_two (b * r / (1 - a * r))
    exact ⟨by linarith, by linarith⟩
  · intro hbneg y hy
    rcases hy with ⟨r, _, rfl⟩
    dsimp only [θ]
    rw [if_neg (not_lt.mpr hbneg.le)]
    have h1 := Real.neg_pi_div_two_lt_arctan (b * r / (1 - a * r))
    have h2 := Real.arctan_lt_pi_div_two (b * r / (1 - a * r))
    exact ⟨by linarith, by linarith⟩

private lemma lintegral_Ioc_eq_Ioo (a b : ℝ) (g : ℝ → ENNReal) :
    ∫⁻ u in Set.Ioc a b, g u = ∫⁻ u in Set.Ioo a b, g u := by
  apply le_antisymm
  · have hsub : Set.Ioc a b ⊆ Set.Ioo a b ∪ {b} := by
      intro x ⟨h1, h2⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨h1, hlt⟩
    calc ∫⁻ u in Set.Ioc a b, g u
        ≤ ∫⁻ u in Set.Ioo a b ∪ {b}, g u := lintegral_mono_set hsub
      _ ≤ (∫⁻ u in Set.Ioo a b, g u) + ∫⁻ u in ({b} : Set ℝ), g u := lintegral_union_le _ _ _
      _ = ∫⁻ u in Set.Ioo a b, g u := by simp
  · exact lintegral_mono_set Set.Ioo_subset_Ioc_self

private lemma lintegral_Icc_eq_Ioc (a b : ℝ) (g : ℝ → ENNReal) :
    ∫⁻ u in Set.Icc a b, g u = ∫⁻ u in Set.Ioc a b, g u := by
  apply le_antisymm
  · have hsub : Set.Icc a b ⊆ Set.Ioc a b ∪ {a} := by
      intro x ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hlt, h2⟩
    calc ∫⁻ u in Set.Icc a b, g u
        ≤ ∫⁻ u in Set.Ioc a b ∪ {a}, g u := lintegral_mono_set hsub
      _ ≤ (∫⁻ u in Set.Ioc a b, g u) + ∫⁻ u in ({a} : Set ℝ), g u := lintegral_union_le _ _ _
      _ = ∫⁻ u in Set.Ioc a b, g u := by simp
  · exact lintegral_mono_set Set.Ioc_subset_Icc_self

private lemma lintegral_periodic_subinterval_le (g : ℝ → ENNReal)
    (hg : ∀ x : ℝ, g (x + 2 * Real.pi) = g x) :
    (∫⁻ u in Set.Icc (-3 * Real.pi / 2) (Real.pi / 2), g u ≤
      ∫⁻ u in Set.Icc (0 : ℝ) (2 * Real.pi), g u) ∧
    (∫⁻ u in Set.Icc (-Real.pi / 2) (3 * Real.pi / 2), g u ≤
      ∫⁻ u in Set.Icc (0 : ℝ) (2 * Real.pi), g u) := by
  have hshift : ∀ a b : ℝ,
      ∫⁻ u in Set.Icc a b, g u = ∫⁻ u in Set.Icc (a + 2 * Real.pi) (b + 2 * Real.pi), g u := by
    intro a b
    have h1 : Set.Icc (a + 2 * Real.pi) (b + 2 * Real.pi) =
        (fun x : ℝ => x + 2 * Real.pi) '' Set.Icc a b := by
      ext y; constructor
      · intro ⟨h1, h2⟩; exact ⟨y - 2 * Real.pi, ⟨by linarith, by linarith⟩, by ring⟩
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    rw [h1, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
      (fun x _ => ((hasDerivAt_id' x).add_const (2 * Real.pi)).hasDerivWithinAt)
      (fun x₁ _ x₂ _ h => by linarith)]
    simp [hg]
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · have hunion : Set.Icc (-3 * Real.pi / 2) (Real.pi / 2) ⊆
        Set.Icc (-3 * Real.pi / 2) 0 ∪ Set.Ioc 0 (Real.pi / 2) := by
      intro x ⟨h1, h2⟩
      by_cases hx : x ≤ 0
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨lt_of_not_ge hx, h2⟩
    calc ∫⁻ u in Set.Icc (-3 * Real.pi / 2) (Real.pi / 2), g u
        ≤ ∫⁻ u in Set.Icc (-3 * Real.pi / 2) 0 ∪ Set.Ioc 0 (Real.pi / 2), g u :=
          lintegral_mono_set hunion
      _ ≤ (∫⁻ u in Set.Icc (-3 * Real.pi / 2) 0, g u) +
          (∫⁻ u in Set.Ioc 0 (Real.pi / 2), g u) := lintegral_union_le _ _ _
      _ = (∫⁻ u in Set.Icc (Real.pi / 2) (2 * Real.pi), g u) +
          (∫⁻ u in Set.Ioc 0 (Real.pi / 2), g u) := by
          rw [hshift (-3 * Real.pi / 2) 0,
            show -3 * Real.pi / 2 + 2 * Real.pi = Real.pi / 2 by ring,
            show (0 : ℝ) + 2 * Real.pi = 2 * Real.pi by ring]
      _ = (∫⁻ u in Set.Ioo 0 (Real.pi / 2), g u) +
          (∫⁻ u in Set.Icc (Real.pi / 2) (2 * Real.pi), g u) := by
          rw [add_comm, lintegral_Ioc_eq_Ioo]
      _ = ∫⁻ u in Set.Ioo 0 (Real.pi / 2) ∪ Set.Icc (Real.pi / 2) (2 * Real.pi), g u := by
          rw [lintegral_union measurableSet_Icc]
          exact Set.disjoint_left.mpr (fun x hx1 hx2 => not_lt_of_ge hx2.1 hx1.2)
      _ ≤ ∫⁻ u in Set.Icc 0 (2 * Real.pi), g u := by
          refine lintegral_mono_set ?_
          intro x hx
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1.le, by linarith⟩
          · exact ⟨by linarith, h2⟩
  · have hunion : Set.Icc (-Real.pi / 2) (3 * Real.pi / 2) ⊆
        Set.Icc (-Real.pi / 2) 0 ∪ Set.Ioc 0 (3 * Real.pi / 2) := by
      intro x ⟨h1, h2⟩
      by_cases hx : x ≤ 0
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨lt_of_not_ge hx, h2⟩
    calc ∫⁻ u in Set.Icc (-Real.pi / 2) (3 * Real.pi / 2), g u
        ≤ ∫⁻ u in Set.Icc (-Real.pi / 2) 0 ∪ Set.Ioc 0 (3 * Real.pi / 2), g u :=
          lintegral_mono_set hunion
      _ ≤ (∫⁻ u in Set.Icc (-Real.pi / 2) 0, g u) +
          (∫⁻ u in Set.Ioc 0 (3 * Real.pi / 2), g u) := lintegral_union_le _ _ _
      _ = (∫⁻ u in Set.Icc (3 * Real.pi / 2) (2 * Real.pi), g u) +
          (∫⁻ u in Set.Ioc 0 (3 * Real.pi / 2), g u) := by
          rw [hshift (-Real.pi / 2) 0,
            show -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 by ring,
            show (0 : ℝ) + 2 * Real.pi = 2 * Real.pi by ring]
      _ = (∫⁻ u in Set.Ioo 0 (3 * Real.pi / 2), g u) +
          (∫⁻ u in Set.Icc (3 * Real.pi / 2) (2 * Real.pi), g u) := by
          rw [add_comm, lintegral_Ioc_eq_Ioo]
      _ = ∫⁻ u in Set.Ioo 0 (3 * Real.pi / 2) ∪ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), g u := by
          rw [lintegral_union measurableSet_Icc]
          exact Set.disjoint_left.mpr (fun x hx1 hx2 => not_lt_of_ge hx2.1 hx1.2)
      _ ≤ ∫⁻ u in Set.Icc 0 (2 * Real.pi), g u := by
          refine lintegral_mono_set ?_
          intro x hx
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1.le, by linarith⟩
          · exact ⟨by linarith, h2⟩

private lemma rootMultiplicity_scale_comp {P : ℂ[X]} (hP : P ≠ 0) {s : ℂ} (hs : s ≠ 0) (y : ℂ) :
    (P.comp (C s * X)).rootMultiplicity (s⁻¹ * y) = P.rootMultiplicity y := by
  have hcomp_ne : P.comp (C s * X) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q : ℂ[X] => q.comp (C s⁻¹ * X)) h0
    simp only [Polynomial.zero_comp, Polynomial.comp_assoc, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp] at h1
    have hcancel : C s * (C s⁻¹ * X) = X := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, one_mul]
    rw [hcancel, Polynomial.comp_X] at h1
    exact hP h1
  apply le_antisymm
  · rw [Polynomial.le_rootMultiplicity_iff hP]
    set k := (P.comp (C s * X)).rootMultiplicity (s⁻¹ * y)
    have hdvd : (X - C (s⁻¹ * y)) ^ k ∣ P.comp (C s * X) :=
      Polynomial.pow_rootMultiplicity_dvd _ _
    rcases hdvd with ⟨Q, hQ⟩
    have hcomp := congrArg (fun q : ℂ[X] => q.comp (C s⁻¹ * X)) hQ
    simp only [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp] at hcomp
    have hcancel : C s * (C s⁻¹ * X) = X := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, one_mul]
    rw [hcancel, Polynomial.comp_X] at hcomp
    have hfac : C s⁻¹ * X - C (s⁻¹ * y) = C s⁻¹ * (X - C y) := by
      rw [mul_sub, ← map_mul]
    rw [hfac, mul_pow] at hcomp
    exact ⟨C (s⁻¹ ^ k) * Q.comp (C s⁻¹ * X), by
      rw [hcomp, ← map_pow]; ring⟩
  · rw [Polynomial.le_rootMultiplicity_iff hcomp_ne]
    set k := P.rootMultiplicity y
    have hdvd : (X - C y) ^ k ∣ P := Polynomial.pow_rootMultiplicity_dvd _ _
    rcases hdvd with ⟨Q, hQ⟩
    have hcomp := congrArg (fun q : ℂ[X] => q.comp (C s * X)) hQ
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.C_comp, Polynomial.X_comp] at hcomp
    have hfac : C s * X - C y = C s * (X - C (s⁻¹ * y)) := by
      rw [mul_sub, ← map_mul, mul_inv_cancel_left₀ hs]
    rw [hfac, mul_pow] at hcomp
    exact ⟨C (s ^ k) * Q.comp (C s * X), by
      rw [hcomp, ← map_pow]; ring⟩

private lemma Sfun_rescale {n : ℕ} (hn : 1 ≤ n) {Q₀ : ℂ[X]} (hQm : Q₀.Monic) (hQd : Q₀.natDegree = n)
    (w₀ : ℂ) {T : ℝ} (hT : 0 < T) :
    let s : ℝ := T ^ (1 / (n : ℝ))
    let Q : ℂ[X] := C ((T⁻¹ : ℝ) : ℂ) * ((Q₀ - C w₀).comp (C (s : ℂ) * X))
    Q.Monic ∧ Q.natDegree = n ∧
    ∀ w : ℂ, Sfun Q₀ (w₀ + (T : ℂ) * w) * T = s * Sfun Q w := by
  intro s Q
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hT _
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hTinv_ne : ((T⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hT.ne')
  have hsn : s ^ n = T := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
      Real.rpow_one]
  have hsub := monic_sub_C hQm (by omega) w₀
  have hlin_deg : (C (s : ℂ) * X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul hs_ne, Polynomial.natDegree_X]
  have hlin_lc : (C (s : ℂ) * X).leadingCoeff = (s : ℂ) := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
  have hcomp_deg : ((Q₀ - C w₀).comp (C (s : ℂ) * X)).natDegree = n := by
    rw [Polynomial.natDegree_comp, hsub.2, hQd, hlin_deg, mul_one]
  have hcomp_lc : ((Q₀ - C w₀).comp (C (s : ℂ) * X)).leadingCoeff = (T : ℂ) := by
    rw [Polynomial.leadingCoeff_comp (by rw [hlin_deg]; exact Nat.one_ne_zero),
      hsub.1.leadingCoeff, one_mul, hlin_lc, hsub.2, hQd]
    exact_mod_cast hsn
  have hQ_deg : Q.natDegree = n := by
    dsimp only [Q]
    rw [Polynomial.natDegree_C_mul hTinv_ne, hcomp_deg]
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic.def]
    dsimp only [Q]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc,
      Complex.ofReal_inv, inv_mul_cancel₀ hT_ne]
  refine ⟨hQ_monic, hQ_deg, fun w => ?_⟩
  have hQ_sub : Q - C w = C ((T⁻¹ : ℝ) : ℂ) * ((Q₀ - C (w₀ + (T : ℂ) * w)).comp (C (s : ℂ) * X)) := by
    dsimp only [Q]
    simp only [Polynomial.sub_comp, Polynomial.C_comp, mul_sub]
    have h1 : C ((T⁻¹ : ℝ) : ℂ) * C (w₀ + (T : ℂ) * w) = C ((T⁻¹ : ℝ) : ℂ) * C w₀ + C w := by
      rw [← map_mul, ← map_mul, Complex.ofReal_inv, mul_add, inv_mul_cancel_left₀ hT_ne, map_add]
    rw [h1]
    ring
  have hP_ne : Q₀ - C (w₀ + (T : ℂ) * w) ≠ 0 := (monic_sub_C hQm (by omega) _).1.ne_zero
  have hroots : (Q₀ - C (w₀ + (T : ℂ) * w)).roots = (Q - C w).roots.map (fun z => (s : ℂ) * z) := by
    ext y
    rw [Polynomial.count_roots]
    have hcount_map : Multiset.count y ((Q - C w).roots.map (fun z => (s : ℂ) * z)) =
        Multiset.count ((s : ℂ)⁻¹ * y) (Q - C w).roots := by
      have hinj : Function.Injective (fun z : ℂ => (s : ℂ) * z) := mul_right_injective₀ hs_ne
      conv_lhs => rw [show y = (s : ℂ) * ((s : ℂ)⁻¹ * y) by rw [mul_inv_cancel_left₀ hs_ne]]
      exact Multiset.count_map_eq_count' (fun z : ℂ => (s : ℂ) * z) _ hinj _
    rw [hcount_map, Polynomial.count_roots, hQ_sub]
    have hCne : C ((T⁻¹ : ℝ) : ℂ) ≠ 0 := Polynomial.C_ne_zero.mpr hTinv_ne
    have hcomp_ne : (Q₀ - C (w₀ + (T : ℂ) * w)).comp (C (s : ℂ) * X) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q : ℂ[X] => C ((T⁻¹ : ℝ) : ℂ) * q) h0
      rw [mul_zero, ← hQ_sub] at h1
      exact (monic_sub_C hQ_monic (by omega) w).1.ne_zero h1
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hCne hcomp_ne),
      Polynomial.rootMultiplicity_C, zero_add, rootMultiplicity_scale_comp hP_ne hs_ne y]
  have hderiv : ∀ z : ℂ, Q.derivative.eval z =
      ((T⁻¹ : ℝ) : ℂ) * (s : ℂ) * Q₀.derivative.eval ((s : ℂ) * z) := by
    intro z
    dsimp only [Q]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_comp,
      Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  unfold Sfun
  rw [hroots, Multiset.map_map, ← Multiset.sum_map_mul_right, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl (fun z _ => ?_)
  dsimp only [Function.comp_apply]
  rw [hderiv z, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hT.le), Real.norm_of_nonneg hs_pos.le]
  by_cases hd : ‖Q₀.derivative.eval ((s : ℂ) * z)‖ = 0
  · simp [hd]
  · field_simp [hT.ne', hs_pos.ne', hd]

/- Section 4: Jordan inequality integral bound -/

private lemma lintegral_sin_rpow_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (|Real.sin φ| ^ (-x)) ≤
      ENNReal.ofReal (2 * Real.pi / (1 - x)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'
  have hquarter : ∫⁻ φ in Set.Icc (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (|Real.sin φ| ^ (-x)) ≤
      ENNReal.ofReal (Real.pi / (2 * (1 - x))) := by
    rw [lintegral_Icc_eq_Ioc]
    have hle : ∀ φ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (|Real.sin φ| ^ (-x)) ≤
          ENNReal.ofReal ((Real.pi / 2) ^ x * φ ^ (-x)) := by
      intro φ ⟨hφ0, hφ1⟩
      apply ENNReal.ofReal_le_ofReal
      have hsin_ge : 2 / Real.pi * φ ≤ Real.sin φ := Real.mul_le_sin hφ0.le hφ1
      have h2pi_pos : 0 < 2 / Real.pi * φ := by positivity
      have hsin_pos : 0 < Real.sin φ := lt_of_lt_of_le h2pi_pos hsin_ge
      rw [abs_of_pos hsin_pos]
      calc (Real.sin φ) ^ (-x)
          ≤ (2 / Real.pi * φ) ^ (-x) := Real.rpow_le_rpow_of_nonpos h2pi_pos hsin_ge (by linarith)
        _ = (2 / Real.pi) ^ (-x) * φ ^ (-x) := Real.mul_rpow (by positivity) hφ0.le
        _ = (Real.pi / 2) ^ x * φ ^ (-x) := by
            congr 1
            rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    calc ∫⁻ φ in Set.Ioc (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (|Real.sin φ| ^ (-x))
        ≤ ∫⁻ φ in Set.Ioc (0 : ℝ) (Real.pi / 2),
            ENNReal.ofReal ((Real.pi / 2) ^ x * φ ^ (-x)) :=
          setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hle)
      _ = ENNReal.ofReal (∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.pi / 2) ^ x * φ ^ (-x)) := by
          have hint : IntegrableOn (fun φ : ℝ => (Real.pi / 2) ^ x * φ ^ (-x))
              (Set.Ioc 0 (Real.pi / 2)) := by
            have hrp : IntervalIntegrable (fun φ : ℝ => φ ^ (-x)) volume 0 (Real.pi / 2) :=
              intervalIntegral.intervalIntegrable_rpow' (by linarith)
            have hrp' : IntegrableOn (fun φ : ℝ => φ ^ (-x)) (Set.Ioc 0 (Real.pi / 2)) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hrp
            exact hrp'.const_mul _
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (ae_restrict_of_forall_mem measurableSet_Ioc (fun φ hφ => by
              exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hφ.1.le _)))]
          rw [intervalIntegral.integral_of_le (by positivity)]
      _ = ENNReal.ofReal (Real.pi / (2 * (1 - x))) := by
          congr 1
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
          rw [Real.zero_rpow (by linarith), sub_zero]
          have h1 : (Real.pi / 2) ^ x * ((Real.pi / 2) ^ (-x + 1) / (-x + 1)) =
              ((Real.pi / 2) ^ x * (Real.pi / 2) ^ (-x + 1)) / (1 - x) := by ring
          rw [h1, ← Real.rpow_add (by positivity), show x + (-x + 1) = 1 by ring, Real.rpow_one]
          field_simp [h1mx]
  have hsym : ∀ a b : ℝ, ∀ s : ℝ, (∀ φ, |Real.sin (s - φ)| = |Real.sin φ|) →
      ∫⁻ φ in Set.Icc a b, ENNReal.ofReal (|Real.sin φ| ^ (-x)) =
        ∫⁻ φ in Set.Icc (s - b) (s - a), ENNReal.ofReal (|Real.sin φ| ^ (-x)) := by
    intro a b s hs
    have himg : Set.Icc (s - b) (s - a) = (fun φ : ℝ => s - φ) '' Set.Icc a b := by
      ext y; constructor
      · intro ⟨h1, h2⟩; exact ⟨s - y, ⟨by linarith, by linarith⟩, by ring⟩
      · rintro ⟨φ, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    rw [himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
      (fun φ _ => ((hasDerivAt_const φ s).fun_sub (hasDerivAt_id' φ)).hasDerivWithinAt)
      (fun φ₁ _ φ₂ _ h => by linarith)]
    simp [hs]
  have hshift_pi : ∫⁻ φ in Set.Icc Real.pi (2 * Real.pi), ENNReal.ofReal (|Real.sin φ| ^ (-x)) =
      ∫⁻ φ in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal (|Real.sin φ| ^ (-x)) := by
    have himg : Set.Icc Real.pi (2 * Real.pi) = (fun φ : ℝ => φ + Real.pi) '' Set.Icc 0 Real.pi := by
      ext y; constructor
      · intro ⟨h1, h2⟩; exact ⟨y - Real.pi, ⟨by linarith, by linarith⟩, by ring⟩
      · rintro ⟨φ, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    rw [himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
      (fun φ _ => ((hasDerivAt_id' φ).add_const Real.pi).hasDerivWithinAt)
      (fun φ₁ _ φ₂ _ h => by linarith)]
    simp [Real.sin_add_pi]
  have hhalf : ∫⁻ φ in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal (|Real.sin φ| ^ (-x)) ≤
      ENNReal.ofReal (Real.pi / (1 - x)) := by
    have hunion : Set.Icc (0 : ℝ) Real.pi ⊆ Set.Icc 0 (Real.pi / 2) ∪ Set.Icc (Real.pi / 2) Real.pi := by
      intro φ ⟨h1, h2⟩
      by_cases h : φ ≤ Real.pi / 2
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨le_of_not_ge h, h2⟩
    have hq2 : ∫⁻ φ in Set.Icc (Real.pi / 2) Real.pi, ENNReal.ofReal (|Real.sin φ| ^ (-x)) =
        ∫⁻ φ in Set.Icc (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (|Real.sin φ| ^ (-x)) := by
      rw [hsym (Real.pi / 2) Real.pi Real.pi (fun φ => by rw [Real.sin_pi_sub]),
        show Real.pi - Real.pi = 0 by ring, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    calc ∫⁻ φ in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal (|Real.sin φ| ^ (-x))
        ≤ ∫⁻ φ in Set.Icc 0 (Real.pi / 2) ∪ Set.Icc (Real.pi / 2) Real.pi,
            ENNReal.ofReal (|Real.sin φ| ^ (-x)) := lintegral_mono_set hunion
      _ ≤ (∫⁻ φ in Set.Icc 0 (Real.pi / 2), ENNReal.ofReal (|Real.sin φ| ^ (-x))) +
          (∫⁻ φ in Set.Icc (Real.pi / 2) Real.pi, ENNReal.ofReal (|Real.sin φ| ^ (-x))) :=
            lintegral_union_le _ _ _
      _ = (∫⁻ φ in Set.Icc 0 (Real.pi / 2), ENNReal.ofReal (|Real.sin φ| ^ (-x))) +
          (∫⁻ φ in Set.Icc 0 (Real.pi / 2), ENNReal.ofReal (|Real.sin φ| ^ (-x))) := by rw [hq2]
      _ ≤ ENNReal.ofReal (Real.pi / (2 * (1 - x))) + ENNReal.ofReal (Real.pi / (2 * (1 - x))) :=
            add_le_add hquarter hquarter
      _ = ENNReal.ofReal (Real.pi / (1 - x)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; field_simp [h1mx]; ring
  have hunion2 : Set.Icc (0 : ℝ) (2 * Real.pi) ⊆
      Set.Icc 0 Real.pi ∪ Set.Icc Real.pi (2 * Real.pi) := by
    intro φ ⟨h1, h2⟩
    by_cases h : φ ≤ Real.pi
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨le_of_not_ge h, h2⟩
  calc ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (|Real.sin φ| ^ (-x))
      ≤ ∫⁻ φ in Set.Icc 0 Real.pi ∪ Set.Icc Real.pi (2 * Real.pi),
          ENNReal.ofReal (|Real.sin φ| ^ (-x)) := lintegral_mono_set hunion2
    _ ≤ (∫⁻ φ in Set.Icc 0 Real.pi, ENNReal.ofReal (|Real.sin φ| ^ (-x))) +
        (∫⁻ φ in Set.Icc Real.pi (2 * Real.pi), ENNReal.ofReal (|Real.sin φ| ^ (-x))) :=
          lintegral_union_le _ _ _
    _ = (∫⁻ φ in Set.Icc 0 Real.pi, ENNReal.ofReal (|Real.sin φ| ^ (-x))) +
        (∫⁻ φ in Set.Icc 0 Real.pi, ENNReal.ofReal (|Real.sin φ| ^ (-x))) := by rw [hshift_pi]
    _ ≤ ENNReal.ofReal (Real.pi / (1 - x)) + ENNReal.ofReal (Real.pi / (1 - x)) :=
          add_le_add hhalf hhalf
    _ = ENNReal.ofReal (2 * Real.pi / (1 - x)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

/- Section 5: Pointwise Cauchy-Schwarz, AM-GM, and numerical bound -/

private lemma pointwise_distortion_bound {a : ℕ → ℂ} {τ : ℝ} (hτ : 0 < τ) (h3τ : 3 * τ < 1)
    {w : ℂ} (ha0 : a 0 = 1)
    (hs_tau : Summable (fun k : ℕ => ‖a k‖ * τ ^ k))
    (hsum_tau : HasSum (fun k : ℕ => a k * (Complex.I * (τ : ℂ)) ^ k) w)
    (hs_V : Summable (fun k : ℕ => ‖a (k + 1)‖ ^ 2 * ((1 / 3 : ℝ) ^ (2 * (k + 1))))) :
    let e : ℝ := 3 * τ / Real.sqrt (1 - 9 * τ ^ 2)
    let V : ℝ := ∑' k : ℕ, ‖a (k + 1)‖ ^ 2 * ((1 / 3 : ℝ) ^ (2 * (k + 1)))
    ‖w‖ ^ 2 ≤ (1 + e) + (e + e ^ 2) * V := by
  intro e V
  have h1m9 : 0 < 1 - 9 * τ ^ 2 := by nlinarith
  have he_pos : 0 < e := by positivity
  have hV_nonneg : 0 ≤ V := tsum_nonneg (fun k => by positivity)
  have hsum_shift : HasSum (fun k : ℕ => a (k + 1) * (Complex.I * (τ : ℂ)) ^ (k + 1)) (w - 1) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr hsum_tau
    simpa [Finset.sum_range_one, ha0] using h0
  have hgeom : Summable (fun k : ℕ => (9 * τ ^ 2) ^ (k + 1)) := by
    have hlt : 9 * τ ^ 2 < 1 := by nlinarith
    have hge : 0 ≤ 9 * τ ^ 2 := by positivity
    exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hge hlt)
  have hgeom_sum : ∑' k : ℕ, (9 * τ ^ 2) ^ (k + 1) = e ^ 2 := by
    have hlt : 9 * τ ^ 2 < 1 := by nlinarith
    have hge : 0 ≤ 9 * τ ^ 2 := by positivity
    have h1 : (∑' k : ℕ, (9 * τ ^ 2) ^ (k + 1)) = (9 * τ ^ 2) * (∑' k : ℕ, (9 * τ ^ 2) ^ k) := by
      simp_rw [pow_succ']
      exact tsum_mul_left
    rw [h1, tsum_geometric_of_lt_one hge hlt]
    dsimp only [e]
    rw [div_pow, Real.sq_sqrt h1m9.le]
    ring
  have hnorm_sub : ‖w - 1‖ ≤ e * Real.sqrt V := by
    have hs_norm : Summable (fun k : ℕ => ‖a (k + 1) * (Complex.I * (τ : ℂ)) ^ (k + 1)‖) := by
      have hs1 := (summable_nat_add_iff 1).mpr hs_tau
      refine hs1.congr (fun k => ?_)
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hτ.le]
    have hle1 : ‖w - 1‖ ≤ ∑' k : ℕ, ‖a (k + 1)‖ * τ ^ (k + 1) := by
      calc ‖w - 1‖
          = ‖∑' k : ℕ, a (k + 1) * (Complex.I * (τ : ℂ)) ^ (k + 1)‖ := by rw [hsum_shift.tsum_eq]
        _ ≤ ∑' k : ℕ, ‖a (k + 1) * (Complex.I * (τ : ℂ)) ^ (k + 1)‖ :=
            norm_tsum_le_tsum_norm hs_norm
        _ = ∑' k : ℕ, ‖a (k + 1)‖ * τ ^ (k + 1) := by
            congr 1; ext k
            rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg hτ.le]
    have hle2 : ∑' k : ℕ, ‖a (k + 1)‖ * τ ^ (k + 1) ≤ e * Real.sqrt V := by
      have hs_lhs : Summable (fun k : ℕ => ‖a (k + 1)‖ * τ ^ (k + 1)) :=
        (summable_nat_add_iff 1).mpr hs_tau
      refine le_of_tendsto hs_lhs.hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
      have hcs : (∑ k ∈ Finset.range N, ‖a (k + 1)‖ * τ ^ (k + 1)) ^ 2 ≤
          (∑ k ∈ Finset.range N, ‖a (k + 1)‖ ^ 2 * ((1 / 3 : ℝ) ^ (2 * (k + 1)))) *
          (∑ k ∈ Finset.range N, (9 * τ ^ 2) ^ (k + 1)) := by
        have hrew : ∑ k ∈ Finset.range N, ‖a (k + 1)‖ * τ ^ (k + 1) =
            ∑ k ∈ Finset.range N, (‖a (k + 1)‖ * (1 / 3 : ℝ) ^ (k + 1)) * ((3 * τ) ^ (k + 1)) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [mul_assoc, ← mul_pow]
          ring_nf
        rw [hrew]
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
          (fun k => ‖a (k + 1)‖ * (1 / 3 : ℝ) ^ (k + 1))
          (fun k => (3 * τ) ^ (k + 1))
        refine h.trans (le_of_eq ?_)
        congr 1
        · refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2]
        · refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]
          congr 1; ring
      have h1 : ∑ k ∈ Finset.range N, ‖a (k + 1)‖ ^ 2 * ((1 / 3 : ℝ) ^ (2 * (k + 1))) ≤ V :=
        hs_V.sum_le_tsum (Finset.range N) (fun k _ => by positivity)
      have h2 : ∑ k ∈ Finset.range N, (9 * τ ^ 2) ^ (k + 1) ≤ e ^ 2 := by
        rw [← hgeom_sum]
        exact hgeom.sum_le_tsum (Finset.range N) (fun k _ => by positivity)
      have hsq : (∑ k ∈ Finset.range N, ‖a (k + 1)‖ * τ ^ (k + 1)) ^ 2 ≤ (e * Real.sqrt V) ^ 2 := by
        calc (∑ k ∈ Finset.range N, ‖a (k + 1)‖ * τ ^ (k + 1)) ^ 2
            ≤ V * e ^ 2 := hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => by positivity) hV_nonneg)
          _ = (e * Real.sqrt V) ^ 2 := by rw [mul_pow, Real.sq_sqrt hV_nonneg]; ring
      nlinarith [Finset.sum_nonneg (s := Finset.range N) (f := fun k => ‖a (k + 1)‖ * τ ^ (k + 1))
        (fun _ _ => by positivity), mul_nonneg he_pos.le (Real.sqrt_nonneg V)]
    exact hle1.trans hle2
  have hw_le : ‖w‖ ≤ 1 + ‖w - 1‖ := by
    have := norm_add_le (1 : ℂ) (w - 1)
    simpa using this
  have hamgm : 2 * Real.sqrt V ≤ 1 + V := by
    have h0 : 0 ≤ (1 - Real.sqrt V) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt hV_nonneg]
  have hsq1 : ‖w‖ ^ 2 ≤ 1 + 2 * ‖w - 1‖ + ‖w - 1‖ ^ 2 := by
    nlinarith [norm_nonneg w, norm_nonneg (w - 1)]
  have hsq2 : ‖w - 1‖ ^ 2 ≤ e ^ 2 * V := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hnorm_sub 2
    rwa [mul_pow, Real.sq_sqrt hV_nonneg] at h
  nlinarith



private lemma numerical_bound_567 {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7) {τ : ℝ}
    (hτ : 0 < τ) (hτ0 : τ ≤ if n = 5 then (1/143:ℝ) else if n = 6 then 1/213 else 1/259) :
    let Umax : ℝ := if n = 5 then 14 else if n = 6 then 16 else 18
    let M : ℝ := Umax * (3 / 2 : ℝ) ^ (1 / (n : ℝ)) / (1 - 1 / (n : ℝ))
    let e : ℝ := 3 * τ / Real.sqrt (1 - 9 * τ ^ 2)
    M * (e + e ^ 2) ≤ (if n = 5 then (418/1000:ℝ) else if n = 6 then 299/1000 else 269/1000) := by
  intro Umax M e
  have hτ143 : τ ≤ 1 / 143 := by interval_cases n <;> norm_num at hτ0 ⊢ <;> linarith
  have hsqrt_ge : (999 / 1000 : ℝ) ≤ Real.sqrt (1 - 9 * τ ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 999 / 1000)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have he_le : e ≤ (3004 / 1000 : ℝ) * τ := by
    dsimp only [e]
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsqrt_ge)]
    nlinarith
  have he_nonneg : 0 ≤ e := div_nonneg (by positivity) (Real.sqrt_nonneg _)
  have he_sq : e + e ^ 2 ≤ (3004 / 1000 : ℝ) * τ + ((3004 / 1000 : ℝ) * τ) ^ 2 := by
    have : e ^ 2 ≤ ((3004 / 1000 : ℝ) * τ) ^ 2 := pow_le_pow_left₀ he_nonneg he_le 2
    linarith
  have hpow : ∀ (k : ℕ) (c : ℝ), 0 < k → 0 ≤ c → (3 / 2 : ℝ) ≤ c ^ k → (3 / 2 : ℝ) ^ (1 / (k : ℝ)) ≤ c := by
    intro k c hk hc hck
    apply le_of_pow_le_pow_left₀ hk.ne' hc
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
    exact hck
  dsimp only [M, Umax, e] at *
  interval_cases n
  · have hr : (3 / 2 : ℝ) ^ (1 / (5 : ℝ)) ≤ 1085 / 1000 := hpow 5 _ (by decide) (by norm_num) (by norm_num)
    have hM : (if (5 : ℕ) = 5 then (14 : ℝ) else if (5 : ℕ) = 6 then 16 else 18) * (3 / 2 : ℝ) ^ (1 / (5 : ℝ)) / (1 - 1 / (5 : ℝ)) ≤ 14 * (1085 / 1000) / (1 - 1 / 5) := by
      norm_num at hr ⊢; linarith
    have he1 : 3 * τ / Real.sqrt (1 - 9 * τ ^ 2) + (3 * τ / Real.sqrt (1 - 9 * τ ^ 2)) ^ 2 ≤ (3004 / 1000) * (1 / 143) + ((3004 / 1000) * (1 / 143)) ^ 2 := by
      norm_num at hτ0; nlinarith
    have := mul_le_mul hM he1 (by positivity) (by norm_num)
    norm_num at this ⊢; linarith
  · have hr : (3 / 2 : ℝ) ^ (1 / (6 : ℝ)) ≤ 1070 / 1000 := hpow 6 _ (by decide) (by norm_num) (by norm_num)
    have hM : (if (6 : ℕ) = 5 then (14 : ℝ) else if (6 : ℕ) = 6 then 16 else 18) * (3 / 2 : ℝ) ^ (1 / (6 : ℝ)) / (1 - 1 / (6 : ℝ)) ≤ 16 * (1070 / 1000) / (1 - 1 / 6) := by
      norm_num at hr ⊢; linarith
    have he1 : 3 * τ / Real.sqrt (1 - 9 * τ ^ 2) + (3 * τ / Real.sqrt (1 - 9 * τ ^ 2)) ^ 2 ≤ (3004 / 1000) * (1 / 213) + ((3004 / 1000) * (1 / 213)) ^ 2 := by
      norm_num at hτ0; nlinarith
    have := mul_le_mul hM he1 (by positivity) (by norm_num)
    norm_num at this ⊢; linarith
  · have hr : (3 / 2 : ℝ) ^ (1 / (7 : ℝ)) ≤ 1060 / 1000 := hpow 7 _ (by decide) (by norm_num) (by norm_num)
    have hM : (if (7 : ℕ) = 5 then (14 : ℝ) else if (7 : ℕ) = 6 then 16 else 18) * (3 / 2 : ℝ) ^ (1 / (7 : ℝ)) / (1 - 1 / (7 : ℝ)) ≤ 18 * (1060 / 1000) / (1 - 1 / 7) := by
      norm_num at hr ⊢; linarith
    have he1 : 3 * τ / Real.sqrt (1 - 9 * τ ^ 2) + (3 * τ / Real.sqrt (1 - 9 * τ ^ 2)) ^ 2 ≤ (3004 / 1000) * (1 / 259) + ((3004 / 1000) * (1 / 259)) ^ 2 := by
      norm_num at hτ0; nlinarith
    have := mul_le_mul hM he1 (by positivity) (by norm_num)
    norm_num at this ⊢; linarith

/-- Crofton integrability and arc-length identity on `Ib = [-3, 3]` and `Mb '' Ib`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (if n = 5 then (1/143:ℝ) else if n = 6 then 1/213 else 1/259) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Icc (0:ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ:ℂ) * ((P s)^2 % derivative (P s)).coeff k) (Icc 0 1) s) →
    let N := fun (Q : ℂ[X]) (S : Set ℂ) (θ h : ℝ) => (({x : ℝ | Q.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g => (1/2:ℝ) * ∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ:ℂ) * w)
    let S : ℂ[X] → ℂ → ℝ := fun Q w => ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    (∀ᵐ θ ∂(volume.restrict (Ioo (0:ℝ) Real.pi)), Integrable (fun h : ℝ => N (P 1) (Mb '' Ib) θ h - N F Ib θ h)) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (N (P 1) (Mb '' Ib) θ h - N F Ib θ h)) (Ioo (0:ℝ) Real.pi) ∧
    D (fun θ h => N (P 1) (Mb '' Ib) θ h - N F Ib θ h) =
      (∫ r in Icc (-3:ℝ) 3, S (P 1) (Mb (r:ℂ)) / (1 + τ^2 * r^2)) - (∫ r in Icc (-3:ℝ) 3, S F (r:ℂ))

/-- Power-map curvature bound on `Ib = [-3, 3]`: `D(N(X^n) Ib - N(X^n)(Mb '' Ib)) ≤ 12 * τ^2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 → ∀ τ : ℝ,
    0 < τ → τ ≤ (if n = 5 then (1/143:ℝ) else if n = 6 then 1/213 else 1/259) →
    let N := fun (Q : ℂ[X]) (S : Set ℂ) (θ h : ℝ) => (({x : ℝ | Q.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g => (1/2:ℝ) * ∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ:ℂ) * w)
    (∀ᵐ θ ∂(volume.restrict (Ioo (0:ℝ) Real.pi)), Integrable (fun h : ℝ => N (X^n) Ib θ h - N (X^n) (Mb '' Ib) θ h)) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (N (X^n) Ib θ h - N (X^n) (Mb '' Ib) θ h)) (Ioo (0:ℝ) Real.pi) ∧
    D (fun θ h => N (X^n) Ib θ h - N (X^n) (Mb '' Ib) θ h) ≤ 12 * τ^2

/-- Complex Möbius flow continuation and holomorphic square-root Jacobian on `|β| < 1/3`. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (if n = 5 then (1/143:ℝ) else if n = 6 then 1/213 else 1/259) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Icc (0:ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ:ℂ) * ((P s)^2 % derivative (P s)).coeff k) (Icc 0 1) s) →
    let M : ℂ → ℂ → ℂ := fun β w => w / (1 - β * w)
    let S : ℂ[X] → ℂ → ℝ := fun Q w => ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∃ (F_ : ℂ → ℂ[X]) (u : ℂ → ℂ → ℂ),
      (∀ β ∈ ball (0:ℂ) (1/3), (F_ β).Monic ∧ (F_ β).natDegree = n) ∧
      F_ (Complex.I * (τ:ℂ)) = P 1 ∧
      ContinuousOn (Function.uncurry u) (ball (0:ℂ) (1/3) ×ˢ {z : ℂ | ‖F.eval z‖ ≤ 3}) ∧
      (∀ z : ℂ, ‖F.eval z‖ ≤ 3 → DifferentiableOn ℂ (fun β => u β z) (ball (0:ℂ) (1/3)) ∧ u 0 z = 1) ∧
      (∀ r ∈ Icc (-3:ℝ) 3, (∀ z : ℂ, F.eval z = (r:ℂ) → F.derivative.eval z ≠ 0) →
        ∀ β ∈ ball (0:ℂ) (1/3),
          S (F_ β) (M β (r:ℂ)) / ‖1 - β * (r:ℂ)‖^2 =
            ((F - C (r:ℂ)).roots.map (fun z => ‖u β z‖^2 / ‖F.derivative.eval z‖)).sum)

lemma core_distortion (h3 : H3) {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    (hU : ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
      Erdos114.lemniscateLength Q ≤ ENNReal.ofReal (2*Real.pi - 2*Real.pi*Real.Gamma (-(1/(n:ℝ))) / Real.Gamma ((1 - 1/(n:ℝ))/2)^2))
    {τ : ℝ} {F : ℂ[X]} {P : ℝ → ℂ[X]}
    (hτ : 0 < τ) (hτ0 : τ ≤ if n = 5 then (1/143:ℝ) else if n = 6 then 1/213 else 1/259)
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFre : ∀ x, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1)
    (hP0 : P 0 = F)
    (hflow : ∀ s ∈ Icc (0:ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ:ℂ) * ((P s)^2 % derivative (P s)).coeff k) (Icc 0 1) s) :
    (∫ r in Icc (-3:ℝ) 3, Sfun (P 1) (Mfun (Complex.I * (τ:ℂ)) (r:ℂ)) / (1 + τ^2 * r^2)) -
      (∫ r in Icc (-3:ℝ) 3, Sfun F (r:ℂ)) ≤
        if n = 5 then (418/1000:ℝ) else if n = 6 then 299/1000 else 269/1000 := by
  let Umax : ℝ := if n = 5 then 14 else if n = 6 then 16 else 18
  have hUmax_ge := (OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1.Un_and_Hsq_bounds_567 n hn5 hn7).1
  obtain ⟨F_, u, hF_deg, hF_itau, hu_cont, hu_diff, hu_id⟩ :=
    h3 n hn5 hn7 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hFd1 : 1 ≤ F.natDegree := by omega
  have hFd2 : 2 ≤ F.natDegree := by omega
  have hτ_lt : 3 * τ < 1 := by
    interval_cases n <;> norm_num at hτ0 <;> linarith
  have hτ_ball : Complex.I * (τ : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 3) := by
    simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hτ.le]
    linarith
  set regSet : Set ℝ := Set.Ioo (-3 : ℝ) 3 \ critVals F
  have hreg_meas : MeasurableSet regSet :=
    measurableSet_Ioo.diff (critVals_finite hFm hFd2).measurableSet
  have hreg_sub : regSet ⊆ Set.Icc (-3 : ℝ) 3 := fun r hr => ⟨hr.1.1.le, hr.1.2.le⟩
  have hdiff_zero : volume (Set.Icc (-3 : ℝ) 3 \ regSet) = 0 := by
    have hcrit_zero : volume (critVals F) = 0 := (critVals_finite hFm hFd2).measure_zero volume
    have hbd_zero : volume ({-3, 3} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
    refine measure_mono_null ?_ (measure_union_null hbd_zero hcrit_zero)
    intro r ⟨hrI, hrnot⟩
    by_cases hrc : r ∈ critVals F
    · exact Or.inr hrc
    · refine Or.inl ?_
      have hnotoo : r ∉ Set.Ioo (-3 : ℝ) 3 := fun hoo => hrnot ⟨hoo, hrc⟩
      rcases eq_or_lt_of_le hrI.1 with rfl | h1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hrI.2 with rfl | h2
        · exact Or.inr rfl
        · exact absurd ⟨h1, h2⟩ hnotoo
  have hrestrict_eq : volume.restrict (Set.Icc (-3 : ℝ) 3) = volume.restrict regSet := by
    apply Measure.restrict_congr_set
    change ∀ᵐ r ∂volume, (r ∈ Set.Icc (-3 : ℝ) 3) = (r ∈ regSet)
    rw [ae_iff]
    refine measure_mono_null ?_ hdiff_zero
    intro r hr
    simp only [Set.mem_ofPred_eq] at hr
    by_cases h1 : r ∈ Set.Icc (-3 : ℝ) 3
    · refine ⟨h1, fun h2 => hr ?_⟩
      simp [h1, h2]
    · exfalso
      have h2 : r ∉ regSet := fun h => h1 (hreg_sub h)
      exact hr (by simp [h1, h2])
  have hreg_ae : ∀ᵐ r ∂(volume.restrict (Set.Icc (-3 : ℝ) 3)), r ∈ regSet := by
    rw [hrestrict_eq]
    exact ae_restrict_mem hreg_meas
  let c : ℕ → ℂ → ℂ := fun k z => taylorCoeff (fun β => u β z) k
  let Ak_integrand : ℕ → ℝ → ℝ := fun k r =>
    ((F - C (r : ℂ)).roots.map (fun z => ‖c k z‖ ^ 2 / ‖F.derivative.eval z‖)).sum
  let A : ℕ → ENNReal := fun k =>
    ∫⁻ r in Set.Icc (-3 : ℝ) 3, ENNReal.ofReal (Ak_integrand k r)
  have hAk_meas : ∀ k : ℕ,
      AEMeasurable (fun r : ℝ => ENNReal.ofReal (Ak_integrand k r))
        (volume.restrict (Set.Icc (-3 : ℝ) 3)) := by
    intro k
    have hcont : ContinuousOn (fun r : ℝ => ENNReal.ofReal (Ak_integrand k r)) regSet := by
      intro r₀ hr₀
      have h1 := continuousAt_rootSum_of_regular (X := Unit) hFm hFd1 hr₀.2 (x₀ := ())
        (g := fun _ z => ‖c k z‖ ^ 2) (fun z hz => by
          have hsub := monic_sub_C hFm hFd1 (r₀ : ℂ)
          have hFz : F.eval z = (r₀ : ℂ) := by
            rw [Polynomial.mem_roots hsub.1.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_sub,
              Polynomial.eval_C, sub_eq_zero] at hz
            exact hz
          have hlt3 : ‖F.eval z‖ < 3 := by
            rw [hFz, Complex.norm_real, Real.norm_eq_abs]
            exact abs_lt.mpr hr₀.1
          have hc : ContinuousAt (fun z : ℂ => ‖c k z‖ ^ 2) z :=
            ((continuousAt_taylorCoeff_u hu_cont (fun w hw => (hu_diff w hw).1) hlt3 k).norm).pow 2
          exact hc.comp (f := fun p : Unit × ℂ => p.2) (x := ((), z)) continuous_snd.continuousAt)
      have hpair : ContinuousAt (fun r : ℝ => (r, ())) r₀ :=
        continuousAt_id.prodMk continuousAt_const
      have h2 : ContinuousAt (Ak_integrand k) r₀ :=
        h1.comp (f := fun r : ℝ => (r, ())) hpair
      exact (ENNReal.continuous_ofReal.continuousAt.comp h2).continuousWithinAt
    rw [hrestrict_eq]
    exact hcont.aemeasurable hreg_meas
  have hparseval_eta : ∀ η : ℝ, 0 < η → η < 1 / 3 →
      (∑' k : ℕ, A k * ENNReal.ofReal (η ^ (2 * k))) ≤
        ENNReal.ofReal (Umax * (2 * η) ^ (-(1 / (n : ℝ))) / (1 - 1 / (n : ℝ))) := by
    intro η hη0 hη1
    let G : ℝ → ℝ → ℝ := fun r φ =>
      ((F - C (r : ℂ)).roots.map (fun z =>
        ‖u ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) z‖ ^ 2 / ‖F.derivative.eval z‖)).sum
    have hG_meas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (G p.1 p.2))
        ((volume.restrict (Set.Icc (-3 : ℝ) 3)).prod (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)))) := by
      have hcont : ContinuousOn (fun p : ℝ × ℝ => ENNReal.ofReal (G p.1 p.2))
          (regSet ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
        intro ⟨r₀, φ₀⟩ ⟨hr₀, _⟩
        have h1 := continuousAt_rootSum_of_regular (X := ℝ) hFm hFd1 hr₀.2 (x₀ := φ₀)
          (g := fun φ z => ‖u ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) z‖ ^ 2) (fun z hz => by
            have hsub := monic_sub_C hFm hFd1 (r₀ : ℂ)
            have hFz : F.eval z = (r₀ : ℂ) := by
              rw [Polynomial.mem_roots hsub.1.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_sub,
                Polynomial.eval_C, sub_eq_zero] at hz
              exact hz
            have hlt3 : ‖F.eval z‖ < 3 := by
              rw [hFz, Complex.norm_real, Real.norm_eq_abs]
              exact abs_lt.mpr hr₀.1
            have hmem : ((η : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)), z) ∈
                Metric.ball (0 : ℂ) (1 / 3) ×ˢ {w : ℂ | ‖F.eval w‖ < 3} := by
              refine ⟨?_, hlt3⟩
              simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hη0.le, Complex.norm_exp_I_mul_ofReal, mul_one]
              exact hη1
            have hopen : IsOpen (Metric.ball (0 : ℂ) (1 / 3) ×ˢ {w : ℂ | ‖F.eval w‖ < 3}) :=
              Metric.isOpen_ball.prod (isOpen_lt F.continuous.norm continuous_const)
            have hnhds : Metric.ball (0 : ℂ) (1 / 3) ×ˢ {w : ℂ | ‖F.eval w‖ ≤ 3} ∈
                𝓝 ((η : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)), z) :=
              Filter.mem_of_superset (hopen.mem_nhds hmem)
                (Set.prod_mono Subset.rfl (fun w (hw : ‖F.eval w‖ < 3) => hw.le))
            have hmap : ContinuousAt
                (fun q : ℝ × ℂ => ((η : ℂ) * Complex.exp (Complex.I * (q.1 : ℂ)), q.2)) (φ₀, z) :=
              ((by fun_prop : Continuous fun φ : ℝ => (η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).continuousAt.comp
                continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
            exact (((hu_cont.continuousAt hnhds).comp
              (f := fun q : ℝ × ℂ => ((η : ℂ) * Complex.exp (Complex.I * (q.1 : ℂ)), q.2)) hmap).norm).pow 2)
        exact (ENNReal.continuous_ofReal.continuousAt.comp h1).continuousWithinAt
      rw [hrestrict_eq, Measure.prod_restrict]
      exact hcont.aemeasurable (hreg_meas.prod measurableSet_Icc)
    have hpt_parseval : ∀ r ∈ regSet,
        (∑' k : ℕ, ENNReal.ofReal (Ak_integrand k r) * ENNReal.ofReal (η ^ (2 * k))) =
          (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (G r φ) := by
      intro r hr
      have hrI : r ∈ Set.Icc (-3 : ℝ) 3 := ⟨hr.1.1.le, hr.1.2.le⟩
      have hsub := monic_sub_C hFm hFd1 (r : ℂ)
      have hroot_mem : ∀ z ∈ (F - C (r : ℂ)).roots, ‖F.eval z‖ ≤ 3 := by
        intro z hz
        have hFz : F.eval z = (r : ℂ) := by
          rw [Polynomial.mem_roots hsub.1.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_C, sub_eq_zero] at hz
          exact hz
        rw [hFz, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr hrI
      have hLHS : ∀ k : ℕ,
          ENNReal.ofReal (Ak_integrand k r) * ENNReal.ofReal (η ^ (2 * k)) =
            ((F - C (r : ℂ)).roots.map (fun z =>
              ENNReal.ofReal (‖F.derivative.eval z‖⁻¹) *
                ENNReal.ofReal (‖c k z‖ ^ 2 * η ^ (2 * k)))).sum := by
        intro k
        dsimp only [Ak_integrand]
        rw [← ENNReal.ofReal_mul (Multiset.sum_nonneg fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; positivity)]
        rw [← Multiset.sum_map_mul_right]
        rw [ennreal_ofReal_multiset_sum]
        · rw [Multiset.map_map]
          refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => ?_)
          dsimp only [Function.comp_apply]
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _))]
          congr 1; ring
        · intro x hx
          rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
          positivity
      have hRHS_in : ∀ φ : ℝ,
          ENNReal.ofReal (G r φ) =
            ((F - C (r : ℂ)).roots.map (fun z =>
              ENNReal.ofReal (‖F.derivative.eval z‖⁻¹) *
                ENNReal.ofReal (‖u ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) z‖ ^ 2))).sum := by
        intro φ
        dsimp only [G]
        rw [ennreal_ofReal_multiset_sum]
        · rw [Multiset.map_map]
          refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => ?_)
          dsimp only [Function.comp_apply]
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)), div_eq_inv_mul]
        · intro x hx
          rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; positivity
      simp_rw [hLHS, hRHS_in]
      have hswap_tsum : ∀ (m : Multiset ℂ) (g : ℕ → ℂ → ENNReal),
          (∑' k : ℕ, (m.map (g k)).sum) = (m.map (fun z => ∑' k : ℕ, g k z)).sum := by
        intro m g
        induction m using Multiset.induction_on with
        | empty => simp
        | cons z m ih => simp [ENNReal.tsum_add, ih]
      have hswap_lint : ∀ (m : Multiset ℂ) (g : ℂ → ℝ → ENNReal),
          (∀ z ∈ m, Measurable (g z)) →
          (∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi), (m.map (fun z => g z φ)).sum) =
            (m.map (fun z => ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi), g z φ)).sum := by
        intro m g hm
        induction m using Multiset.induction_on with
        | empty => simp
        | cons z m ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          rw [lintegral_add_left (hm z (Multiset.mem_cons_self z m)),
            ih (fun w hw => hm w (Multiset.mem_cons_of_mem hw))]
      rw [hswap_tsum, hswap_lint]
      · have hmul_sum : ∀ (m : Multiset ℂ) (a : ENNReal) (g : ℂ → ENNReal),
            a * (m.map g).sum = (m.map (fun z => a * g z)).sum := by
          intro m a g
          induction m using Multiset.induction_on with
          | empty => simp
          | cons z m ih => simp [mul_add, ih]
        rw [hmul_sum]
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun z hz => ?_)
        have hdiff_z := (hu_diff z (hroot_mem z hz)).1
        obtain ⟨hs_z, hsum_z⟩ := hasSum_taylorCoeff hdiff_z hη0 hη1
        have hpar := parseval_of_hasSum (f := fun β => u β z) hη0 hs_z (fun φ =>
          hsum_z ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη0.le,
              Complex.norm_exp_I_mul_ofReal, mul_one]))
        rw [ENNReal.tsum_mul_left, hpar, lintegral_const_mul]
        · ring
        · have hcz : Continuous (fun φ : ℝ =>
              ENNReal.ofReal (‖u ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) z‖ ^ 2)) := by
            have h1 : Continuous (fun φ : ℝ => ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ)), z)) :=
              (by fun_prop : Continuous fun φ : ℝ => (η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).prodMk
                continuous_const
            have h2 : Continuous (fun φ : ℝ => u ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) z) :=
              hu_cont.comp_continuous h1 (fun φ => ⟨by
                simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg hη0.le, Complex.norm_exp_I_mul_ofReal, mul_one]
                exact hη1, hroot_mem z hz⟩)
            exact ENNReal.continuous_ofReal.comp ((h2.norm).pow 2)
          exact hcz.measurable
      · intro z hz
        have h1 : Continuous (fun φ : ℝ => ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ)), z)) :=
          (by fun_prop : Continuous fun φ : ℝ => (η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).prodMk
            continuous_const
        have h2 : Continuous (fun φ : ℝ => u ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) z) :=
          hu_cont.comp_continuous h1 (fun φ => ⟨by
            simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hη0.le, Complex.norm_exp_I_mul_ofReal, mul_one]
            exact hη1, hroot_mem z hz⟩)
        exact (measurable_const.mul (ENNReal.continuous_ofReal.comp ((h2.norm).pow 2)).measurable)
    have hinner_bound : ∀ φ : ℝ, Real.sin φ ≠ 0 →
        (∫⁻ r in Set.Icc (-3 : ℝ) 3, ENNReal.ofReal (G r φ)) ≤
          ENNReal.ofReal (Umax * (2 * η * |Real.sin φ|) ^ (-(1 / (n : ℝ)))) := by
      intro φ hsin
      set β : ℂ := (η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
      have hβ_norm : ‖β‖ = η := by
        dsimp only [β]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη0.le,
          Complex.norm_exp_I_mul_ofReal, mul_one]
      have hβ_ball : β ∈ Metric.ball (0 : ℂ) (1 / 3) := by
        simp only [Metric.mem_ball, dist_zero_right, hβ_norm]; exact hη1
      have hβ_im : β.im = η * Real.sin φ := by
        dsimp only [β]
        rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_add, add_zero, mul_one]
      have hb_ne : β.im ≠ 0 := by rw [hβ_im]; exact mul_ne_zero hη0.ne' hsin
      obtain ⟨hFβm, hFβd⟩ := hF_deg β hβ_ball
      set w₀ : ℂ := Complex.I / (2 * (β.im : ℂ))
      set T : ℝ := 1 / (2 * |β.im|)
      have hT_pos : 0 < T := by
        dsimp only [T]
        exact one_div_pos.mpr (mul_pos two_pos (abs_pos.mpr hb_ne))
      obtain ⟨hparam, hinj, hrange_pos, hrange_neg⟩ :=
        mobius_circle_param (by rwa [hβ_norm]) hb_ne
      set θ : ℝ → ℝ := fun r =>
        (if 0 < β.im then -Real.pi / 2 else Real.pi / 2) +
          2 * Real.arctan (β.im * r / (1 - β.re * r))
      have hae_G : ∀ᵐ r ∂(volume.restrict (Set.Icc (-3 : ℝ) 3)),
          ENNReal.ofReal (G r φ) =
            ENNReal.ofReal |2 * β.im / ‖1 - β * (r : ℂ)‖ ^ 2| *
              ENNReal.ofReal (Sfun (F_ β) (w₀ + (T : ℂ) * Complex.exp (Complex.I * (θ r : ℂ))) * T) := by
        filter_upwards [hreg_ae] with r hr
        have hrI : r ∈ Set.Icc (-3 : ℝ) 3 := ⟨hr.1.1.le, hr.1.2.le⟩
        have hreg_r : ∀ z : ℂ, F.eval z = (r : ℂ) → F.derivative.eval z ≠ 0 :=
          fun z hFz hdz => hr.2 ⟨z, hFz, hdz⟩
        have hid := hu_id r hrI hreg_r β hβ_ball
        have hGr : G r φ = Sfun (F_ β) (Mfun β (r : ℂ)) / ‖1 - β * (r : ℂ)‖ ^ 2 := hid.symm
        rw [hGr, (hparam r hrI).1, ← ENNReal.ofReal_mul (abs_nonneg _)]
        congr 1
        have hfac : |2 * β.im / ‖1 - β * (r : ℂ)‖ ^ 2| * T = (‖1 - β * (r : ℂ)‖ ^ 2)⁻¹ := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (sq_nonneg ‖1 - β * (r : ℂ)‖)]
          dsimp only [T]
          have habs_ne : |β.im| ≠ 0 := abs_ne_zero.mpr hb_ne
          field_simp [habs_ne]
        calc Sfun (F_ β) (w₀ + (T : ℂ) * Complex.exp (Complex.I * (θ r : ℂ))) / ‖1 - β * (r : ℂ)‖ ^ 2
            = Sfun (F_ β) (w₀ + (T : ℂ) * Complex.exp (Complex.I * (θ r : ℂ))) *
                (‖1 - β * (r : ℂ)‖ ^ 2)⁻¹ := div_eq_mul_inv _ _
          _ = Sfun (F_ β) (w₀ + (T : ℂ) * Complex.exp (Complex.I * (θ r : ℂ))) *
                (|2 * β.im / ‖1 - β * (r : ℂ)‖ ^ 2| * T) := by rw [← hfac]
          _ = |2 * β.im / ‖1 - β * (r : ℂ)‖ ^ 2| *
                (Sfun (F_ β) (w₀ + (T : ℂ) * Complex.exp (Complex.I * (θ r : ℂ))) * T) := by ring
      rw [lintegral_congr_ae hae_G]
      rw [← MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
        (fun r hr => (hparam r hr).2.hasDerivWithinAt) hinj
        (fun u => ENNReal.ofReal (Sfun (F_ β) (w₀ + (T : ℂ) * Complex.exp (Complex.I * (u : ℂ))) * T))]
      let gper : ℝ → ENNReal := fun u =>
        ENNReal.ofReal (Sfun (F_ β) (w₀ + (T : ℂ) * Complex.exp (Complex.I * (u : ℂ))) * T)
      have hper : ∀ x : ℝ, gper (x + 2 * Real.pi) = gper x := by
        intro x
        dsimp only [gper]
        congr 3
        have : Complex.I * ((x + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (x : ℂ) + 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hper_le := lintegral_periodic_subinterval_le gper hper
      have hsub_le : ∫⁻ u in θ '' Set.Icc (-3 : ℝ) 3, gper u ≤
          ∫⁻ u in Set.Icc (0 : ℝ) (2 * Real.pi), gper u := by
        rcases lt_or_gt_of_ne hb_ne with hbneg | hbpos
        · exact (lintegral_mono_set (hrange_neg hbneg)).trans hper_le.2
        · exact (lintegral_mono_set (hrange_pos hbpos)).trans hper_le.1
      obtain ⟨hQm, hQd, hS_eq⟩ := Sfun_rescale hn1 hFβm hFβd w₀ hT_pos
      set Q : ℂ[X] := C ((T⁻¹ : ℝ) : ℂ) * ((F_ β - C w₀).comp (C ((T ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X))
      have hH2 : (∫⁻ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (Sfun Q (Complex.exp (Complex.I * (θ : ℂ))))) ≤ ENNReal.ofReal Umax := by
        dsimp only [Sfun]
        rw [OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1.circle_inverse_speed_lintegral_Icc_eq hn2 hQm hQd]
        exact (hU Q hQm hQd).trans (ENNReal.ofReal_le_ofReal hUmax_ge)
      calc ∫⁻ u in θ '' Set.Icc (-3 : ℝ) 3, gper u
          ≤ ∫⁻ u in Set.Icc (0 : ℝ) (2 * Real.pi), gper u := hsub_le
        _ = ∫⁻ u in Set.Icc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal (T ^ (1 / (n : ℝ))) *
                ENNReal.ofReal (Sfun Q (Complex.exp (Complex.I * (u : ℂ)))) := by
            refine setLIntegral_congr_fun measurableSet_Icc (fun u _ => ?_)
            dsimp only [gper]
            rw [hS_eq (Complex.exp (Complex.I * (u : ℂ))),
              ENNReal.ofReal_mul (Real.rpow_nonneg hT_pos.le _)]
        _ = ENNReal.ofReal (T ^ (1 / (n : ℝ))) *
              ∫⁻ u in Set.Icc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal (Sfun Q (Complex.exp (Complex.I * (u : ℂ)))) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (T ^ (1 / (n : ℝ))) * ENNReal.ofReal (Umax) :=
            mul_le_mul_of_nonneg_left hH2 zero_le
        _ = ENNReal.ofReal (Umax * (2 * η * |Real.sin φ|) ^ (-(1 / (n : ℝ)))) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT_pos.le _)]
            congr 1
            rw [mul_comm]
            congr 1
            dsimp only [T]
            rw [hβ_im, abs_mul, abs_of_pos hη0, one_div, Real.inv_rpow (by positivity),
              ← Real.rpow_neg (by positivity)]
            ring_nf
    have hsin_ae : ∀ᵐ φ ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))), Real.sin φ ≠ 0 := by
      have hfin : ({0, Real.pi, 2 * Real.pi} : Set ℝ).Finite := Set.toFinite _
      have hzero : volume ({0, Real.pi, 2 * Real.pi} : Set ℝ) = 0 := hfin.measure_zero volume
      rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
      refine measure_mono_null (fun φ hφ => ?_) hzero
      simp only [Set.mem_ofPred_eq, Classical.not_imp] at hφ
      obtain ⟨⟨h0, h2pi⟩, hsin0⟩ := hφ
      rw [not_not, Real.sin_eq_zero_iff] at hsin0
      rcases hsin0 with ⟨k, hk⟩
      have hk0 : (0 : ℤ) ≤ k := by
        by_contra hlt
        push Not at hlt
        have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Real.pi_pos]
      have hk2 : k ≤ 2 := by
        by_contra hgt
        push Not at hgt
        have hk_ge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith [Real.pi_pos]
      interval_cases k
      · simp at hk; exact Or.inl hk.symm
      · simp at hk; exact Or.inr (Or.inl hk.symm)
      · simp at hk; exact Or.inr (Or.inr hk.symm)
    have h2pi : 0 < 2 * Real.pi := by positivity
    have htonelli :
        (∑' k : ℕ, A k * ENNReal.ofReal (η ^ (2 * k))) =
          (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
              ∫⁻ r in Set.Icc (-3 : ℝ) 3, ENNReal.ofReal (G r φ) := by
      calc (∑' k : ℕ, A k * ENNReal.ofReal (η ^ (2 * k)))
          = ∑' k : ℕ, ∫⁻ r in Set.Icc (-3 : ℝ) 3,
              ENNReal.ofReal (Ak_integrand k r) * ENNReal.ofReal (η ^ (2 * k)) := by
            refine tsum_congr (fun k => ?_)
            exact (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
        _ = ∫⁻ r in Set.Icc (-3 : ℝ) 3,
              ∑' k : ℕ, ENNReal.ofReal (Ak_integrand k r) * ENNReal.ofReal (η ^ (2 * k)) := by
            rw [lintegral_tsum (fun k => (hAk_meas k).mul_const _)]
        _ = ∫⁻ r in Set.Icc (-3 : ℝ) 3,
              (ENNReal.ofReal (2 * Real.pi))⁻¹ *
                ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (G r φ) :=
            lintegral_congr_ae (hreg_ae.mono hpt_parseval)
        _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
              ∫⁻ r in Set.Icc (-3 : ℝ) 3,
                ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (G r φ) :=
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h2pi).ne')
        _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
              ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
                ∫⁻ r in Set.Icc (-3 : ℝ) 3, ENNReal.ofReal (G r φ) := by
            rw [lintegral_lintegral_swap hG_meas]
    rw [htonelli]
    have hx0 : 0 < 1 / (n : ℝ) := by positivity
    have hx1 : 1 / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]
      have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      linarith
    calc (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
              ∫⁻ r in Set.Icc (-3 : ℝ) 3, ENNReal.ofReal (G r φ)
        ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal (Umax * (2 * η) ^ (-(1 / (n : ℝ)))) *
                ENNReal.ofReal (|Real.sin φ| ^ (-(1 / (n : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (lintegral_mono_ae (hsin_ae.mono fun φ hsin => ?_)) zero_le
          refine (hinner_bound φ hsin).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by positivity) (abs_nonneg _)]
          ring
      _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            (ENNReal.ofReal (Umax * (2 * η) ^ (-(1 / (n : ℝ)))) *
              ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal (|Real.sin φ| ^ (-(1 / (n : ℝ))))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            (ENNReal.ofReal (Umax * (2 * η) ^ (-(1 / (n : ℝ)))) *
              ENNReal.ofReal (2 * Real.pi / (1 - 1 / (n : ℝ)))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (lintegral_sin_rpow_le hx0 hx1) zero_le) zero_le
      _ = ENNReal.ofReal (Umax * (2 * η) ^ (-(1 / (n : ℝ))) / (1 - 1 / (n : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            show (Umax * (2 * η) ^ (-(1 / (n : ℝ)))) * (2 * Real.pi / (1 - 1 / (n : ℝ))) =
              (2 * Real.pi) * (Umax * (2 * η) ^ (-(1 / (n : ℝ))) / (1 - 1 / (n : ℝ))) by ring,
            ENNReal.ofReal_mul h2pi.le, ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2pi).ne' ENNReal.ofReal_ne_top, one_mul]
  set M : ℝ := Umax * (3 / 2 : ℝ) ^ (1 / (n : ℝ)) / (1 - 1 / (n : ℝ))
  have hUmax_pos : 0 < Umax := by dsimp only [Umax]; interval_cases n <;> norm_num
  have hM_pos : 0 < M := by
    dsimp only [M]
    have h1 : 0 < 1 - 1 / (n : ℝ) := by
      have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      have : 1 / (n : ℝ) ≤ 1 / (5 : ℝ) := one_div_le_one_div_of_le (by norm_num) this
      linarith
    positivity
  have hAk_lt_top : ∀ k : ℕ, A k ≠ ⊤ := by
    intro k
    have h1 := hparseval_eta (1 / 6) (by norm_num) (by norm_num)
    have hle : A k * ENNReal.ofReal ((1 / 6 : ℝ) ^ (2 * k)) ≤
        ENNReal.ofReal (Umax * (2 * (1 / 6 : ℝ)) ^ (-(1 / (n : ℝ))) / (1 - 1 / (n : ℝ))) :=
      (ENNReal.le_tsum k).trans h1
    intro htop
    rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
  have htsum_bound : (∑' k : ℕ, A k * ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * k))) ≤ ENNReal.ofReal M := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    let ηs : ℕ → ℝ := fun m => 1 / 3 - 1 / ((m : ℝ) + 6)
    have hηs_pos : ∀ m : ℕ, 0 < ηs m := fun m => by
      dsimp only [ηs]
      have : (6 : ℝ) ≤ (m : ℝ) + 6 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have : 1 / ((m : ℝ) + 6) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have hηs_lt : ∀ m : ℕ, ηs m < 1 / 3 := fun m => by
      dsimp only [ηs]
      have : (0 : ℝ) < 1 / ((m : ℝ) + 6) := by positivity
      linarith
    have hηs_tend : Tendsto ηs atTop (𝓝 (1 / 3 : ℝ)) := by
      have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 6)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        convert hnat.comp (tendsto_add_atTop_nat 5) using 1
        ext m; simp [Nat.cast_add]; ring
      simpa [ηs] using tendsto_const_nhds.sub h0
    have hLHS_tend : Tendsto
        (fun m : ℕ => ∑ k ∈ Finset.range N, A k * ENNReal.ofReal ((ηs m) ^ (2 * k)))
        atTop (𝓝 (∑ k ∈ Finset.range N, A k * ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * k)))) := by
      refine tendsto_finsetSum (Finset.range N) (fun k _ => ?_)
      have hc : Tendsto (fun m : ℕ => ENNReal.ofReal ((ηs m) ^ (2 * k))) atTop
          (𝓝 (ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * k)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hηs_tend.pow (2 * k))
      exact ENNReal.Tendsto.const_mul hc (Or.inr (hAk_lt_top k))
    have hRHS_tend : Tendsto
        (fun m : ℕ => ENNReal.ofReal (Umax * (2 * ηs m) ^ (-(1 / (n : ℝ))) / (1 - 1 / (n : ℝ))))
        atTop (𝓝 (ENNReal.ofReal M)) := by
      have h2η : Tendsto (fun m : ℕ => 2 * ηs m) atTop (𝓝 (2 / 3 : ℝ)) := by
        convert hηs_tend.const_mul 2 using 1; norm_num
      have hrp : Tendsto (fun m : ℕ => (2 * ηs m) ^ (-(1 / (n : ℝ)))) atTop
          (𝓝 ((2 / 3 : ℝ) ^ (-(1 / (n : ℝ))))) :=
        (Real.continuousAt_rpow_const (2 / 3 : ℝ) (-(1 / (n : ℝ))) (Or.inl (by norm_num))).tendsto.comp h2η
      have hM_eq : (2 / 3 : ℝ) ^ (-(1 / (n : ℝ))) = (3 / 2 : ℝ) ^ (1 / (n : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), inv_div]
      rw [hM_eq] at hrp
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((hrp.const_mul (Umax)).div_const (1 - 1 / (n : ℝ)))
    exact le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (Eventually.of_forall fun m =>
      (ENNReal.sum_le_tsum (Finset.range N)).trans (hparseval_eta (ηs m) (hηs_pos m) (hηs_lt m)))
  set V_tot : ENNReal := ∑' k : ℕ, A (k + 1) * ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * (k + 1)))
  have hA0_V : A 0 + V_tot ≤ ENNReal.ofReal M := by
    have hsplit := tsum_eq_zero_add' (f := fun k : ℕ => A k * ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * k)))
      ENNReal.summable
    simpa [V_tot] using hsplit.symm.trans_le htsum_bound
  have hV_fin : V_tot ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hA0_V)
  have hA0_fin : A 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hA0_V)
  have hA0_eq : A 0 = ∫⁻ r in Set.Icc (-3 : ℝ) 3, ENNReal.ofReal (Sfun F (r : ℂ)) := by
    refine lintegral_congr_ae (hreg_ae.mono fun r hr => ?_)
    have hrI : r ∈ Set.Icc (-3 : ℝ) 3 := ⟨hr.1.1.le, hr.1.2.le⟩
    have hsub := monic_sub_C hFm hFd1 (r : ℂ)
    dsimp only [Ak_integrand, Sfun]
    refine congrArg ENNReal.ofReal (congrArg Multiset.sum (Multiset.map_congr rfl fun z hz => ?_))
    have hFz : F.eval z = (r : ℂ) := by
      rw [Polynomial.mem_roots hsub.1.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, sub_eq_zero] at hz
      exact hz
    have hc0 : c 0 z = 1 := by
      dsimp only [c, taylorCoeff]
      simp [(hu_diff z (by rw [hFz, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hrI)).2]
    rw [hc0, norm_one, one_pow, one_div]
  set e : ℝ := 3 * τ / Real.sqrt (1 - 9 * τ ^ 2)
  have he_pos : 0 < e := by
    dsimp only [e]
    have : 0 < 1 - 9 * τ ^ 2 := by nlinarith
    positivity
  have hV_ae_fin : ∀ᵐ r ∂(volume.restrict (Set.Icc (-3 : ℝ) 3)),
      (∑' k : ℕ, ENNReal.ofReal (Ak_integrand (k + 1) r) * ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * (k + 1)))) ≠ ⊤ := by
    have hlint_V : ∫⁻ r in Set.Icc (-3 : ℝ) 3,
        ∑' k : ℕ, ENNReal.ofReal (Ak_integrand (k + 1) r) * ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * (k + 1))) = V_tot := by
      rw [lintegral_tsum (fun k => (hAk_meas (k + 1)).mul_const _)]
      refine tsum_congr (fun k => ?_)
      exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    exact (ae_lt_top' (AEMeasurable.tsum (fun k => (hAk_meas (k + 1)).mul_const _))
      (hlint_V.symm ▸ hV_fin)).mono (fun r hr => hr.ne)
  have hP1_lint :
      ∫⁻ r in Set.Icc (-3 : ℝ) 3,
        ENNReal.ofReal (Sfun (P 1) (Mfun (Complex.I * (τ : ℂ)) (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) ≤
        ENNReal.ofReal (1 + e) * A 0 + ENNReal.ofReal (e + e ^ 2) * V_tot := by
    have hpt_le : ∀ᵐ (r : ℝ) ∂(volume.restrict (Set.Icc (-3 : ℝ) 3)),
        ENNReal.ofReal (Sfun (P 1) (Mfun (Complex.I * (τ : ℂ)) (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) ≤
          ENNReal.ofReal (1 + e) * ENNReal.ofReal (Ak_integrand 0 r) +
          ENNReal.ofReal (e + e ^ 2) *
            ∑' k : ℕ, ENNReal.ofReal (Ak_integrand (k + 1) r) * ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * (k + 1))) := by
      filter_upwards [hreg_ae, hV_ae_fin] with r hr hrV
      have hrI : r ∈ Set.Icc (-3 : ℝ) 3 := ⟨hr.1.1.le, hr.1.2.le⟩
      have hreg_r : ∀ z : ℂ, F.eval z = (r : ℂ) → F.derivative.eval z ≠ 0 :=
        fun z hFz hdz => hr.2 ⟨z, hFz, hdz⟩
      have hsub := monic_sub_C hFm hFd1 (r : ℂ)
      have hden_eq : ‖1 - Complex.I * (τ : ℂ) * (r : ℂ)‖ ^ 2 = 1 + τ ^ 2 * r ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp; ring
      have hid := hu_id r hrI hreg_r (Complex.I * (τ : ℂ)) hτ_ball
      rw [hF_itau, hden_eq] at hid
      change ENNReal.ofReal (Sfun (P 1) (Mfun (Complex.I * (τ : ℂ)) (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) ≤ _
      rw [show Sfun (P 1) (Mfun (Complex.I * (τ : ℂ)) (r : ℂ)) / (1 + τ ^ 2 * r ^ 2) =
        ((F - C (r : ℂ)).roots.map (fun z => ‖u (Complex.I * (τ : ℂ)) z‖ ^ 2 / ‖F.derivative.eval z‖)).sum from hid]
      have hz_sum : ∀ z ∈ (F - C (r : ℂ)).roots,
          Summable (fun k : ℕ => ‖c (k + 1) z‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (k + 1))) := by
        intro z hz
        have hFz : F.eval z = (r : ℂ) := by
          rw [Polynomial.mem_roots hsub.1.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_C, sub_eq_zero] at hz
          exact hz
        have hdz_pos : 0 < ‖F.derivative.eval z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hreg_r z hFz))
        have htsum_ne_top : (∑' k : ℕ, ENNReal.ofReal (‖c (k + 1) z‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (k + 1)))) ≠ ⊤ := by
          have hle_z : ENNReal.ofReal (‖F.derivative.eval z‖⁻¹) *
              (∑' k : ℕ, ENNReal.ofReal (‖c (k + 1) z‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (k + 1)))) ≤
              ∑' k : ℕ, ENNReal.ofReal (Ak_integrand (k + 1) r) * ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * (k + 1))) := by
            rw [← ENNReal.tsum_mul_left]
            refine ENNReal.tsum_le_tsum (fun k => ?_)
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)),
              ← ENNReal.ofReal_mul (Multiset.sum_nonneg fun x hx => by
                rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩; positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hmem : ‖c (k + 1) z‖ ^ 2 / ‖F.derivative.eval z‖ ≤ Ak_integrand (k + 1) r :=
              Multiset.single_le_sum (fun x hx => by
                rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩; positivity) _
                (Multiset.mem_map.mpr ⟨z, hz, rfl⟩)
            have h1 : ‖F.derivative.eval z‖⁻¹ * (‖c (k + 1) z‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (k + 1))) =
                (‖c (k + 1) z‖ ^ 2 / ‖F.derivative.eval z‖) * (1 / 3 : ℝ) ^ (2 * (k + 1)) := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_right hmem (by positivity)
          intro htop
          rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hdz_pos).ne'] at hle_z
          exact hrV (top_le_iff.mp hle_z)
        exact summable_of_tsum_ofReal_ne_top (fun k => by positivity) htsum_ne_top
      have hrV_real : (∑' k : ℕ, ENNReal.ofReal (Ak_integrand (k + 1) r) * ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * (k + 1)))) =
          ENNReal.ofReal (((F - C (r : ℂ)).roots.map (fun z =>
            (∑' k : ℕ, ‖c (k + 1) z‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (k + 1))) / ‖F.derivative.eval z‖)).sum) := by
        rw [ennreal_ofReal_multiset_sum _ (fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
          exact div_nonneg (tsum_nonneg fun k => by positivity) (norm_nonneg _))]
        have hswap : ∀ (m : Multiset ℂ) (g : ℕ → ℂ → ENNReal),
            (∑' k : ℕ, (m.map (g k)).sum) = (m.map (fun z => ∑' k : ℕ, g k z)).sum := by
          intro m g
          induction m using Multiset.induction_on with
          | empty => simp
          | cons z m ih => simp [ENNReal.tsum_add, ih]
        have hterm : ∀ k : ℕ,
            ENNReal.ofReal (Ak_integrand (k + 1) r) * ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * (k + 1))) =
              ((F - C (r : ℂ)).roots.map (fun z =>
                ENNReal.ofReal (‖F.derivative.eval z‖⁻¹) *
                  ENNReal.ofReal (‖c (k + 1) z‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (k + 1))))).sum := by
          intro k
          dsimp only [Ak_integrand]
          rw [← ENNReal.ofReal_mul (Multiset.sum_nonneg fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩; positivity),
            ← Multiset.sum_map_mul_right,
            ennreal_ofReal_multiset_sum _ (fun x hx => by
              rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩; positivity),
            Multiset.map_map]
          refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => ?_)
          dsimp only [Function.comp_apply]
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _))]
          congr 1; ring
        simp_rw [hterm]
        rw [hswap, Multiset.map_map]
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun z hz => ?_)
        dsimp only [Function.comp_apply]
        rw [ENNReal.tsum_mul_left,
          ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hz_sum z hz),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)), ← div_eq_inv_mul]
      rw [hrV_real, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) (Multiset.sum_nonneg fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩; positivity))
          (mul_nonneg (by positivity) (Multiset.sum_nonneg fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩
            exact div_nonneg (tsum_nonneg fun k => by positivity) (norm_nonneg _)))]
      apply ENNReal.ofReal_le_ofReal
      rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left, ← multiset_sum_map_add]
      refine multiset_sum_map_le _ _ _ (fun z hz => ?_)
      have hFz : F.eval z = (r : ℂ) := by
        rw [Polynomial.mem_roots hsub.1.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_C, sub_eq_zero] at hz
        exact hz
      have hz3 : ‖F.eval z‖ ≤ 3 := by
        rw [hFz, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hrI
      obtain ⟨hdiff_z, hu0_z⟩ := hu_diff z hz3
      have hc0_z : c 0 z = 1 := by dsimp only [c, taylorCoeff]; simp [hu0_z]
      obtain ⟨hs_tau, hsum_tau⟩ := hasSum_taylorCoeff hdiff_z hτ (by linarith)
      have hpt_z := pointwise_distortion_bound hτ hτ_lt hc0_z hs_tau
        (hsum_tau (Complex.I * (τ : ℂ)) (by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]))
        (hz_sum z hz)
      have hrew : (1 + e) * (‖c 0 z‖ ^ 2 / ‖F.derivative.eval z‖) +
          (e + e ^ 2) * ((∑' k : ℕ, ‖c (k + 1) z‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (k + 1))) / ‖F.derivative.eval z‖) =
          ((1 + e) + (e + e ^ 2) * ∑' k : ℕ, ‖c (k + 1) z‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (k + 1))) /
            ‖F.derivative.eval z‖ := by
        rw [hc0_z, norm_one, one_pow]; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right hpt_z (norm_nonneg _)
    calc ∫⁻ r in Set.Icc (-3 : ℝ) 3,
          ENNReal.ofReal (Sfun (P 1) (Mfun (Complex.I * (τ : ℂ)) (r : ℂ)) / (1 + τ ^ 2 * r ^ 2))
        ≤ ∫⁻ r in Set.Icc (-3 : ℝ) 3,
            (ENNReal.ofReal (1 + e) * ENNReal.ofReal (Ak_integrand 0 r) +
              ENNReal.ofReal (e + e ^ 2) *
                ∑' k : ℕ, ENNReal.ofReal (Ak_integrand (k + 1) r) * ENNReal.ofReal ((1 / 3 : ℝ) ^ (2 * (k + 1)))) :=
          lintegral_mono_ae hpt_le
      _ = ENNReal.ofReal (1 + e) * A 0 + ENNReal.ofReal (e + e ^ 2) * V_tot := by
          rw [lintegral_add_left' ((hAk_meas 0).const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 2
          rw [lintegral_tsum (fun k => (hAk_meas (k + 1)).mul_const _)]
          refine tsum_congr (fun k => lintegral_mul_const' _ _ ENNReal.ofReal_ne_top)
  have hF_meas : AEStronglyMeasurable (fun r : ℝ => Sfun F (r : ℂ))
      (volume.restrict (Set.Icc (-3 : ℝ) 3)) := by
    have hcont : ContinuousOn (fun r : ℝ => Sfun F (r : ℂ)) regSet := by
      intro r₀ hr₀
      have h1 := continuousAt_rootSum_of_regular (X := Unit) hFm hFd1 hr₀.2 (x₀ := ())
        (g := fun _ _ => (1 : ℝ)) (fun _ _ => continuousAt_const)
      have hpair : ContinuousAt (fun r : ℝ => (r, ())) r₀ :=
        continuousAt_id.prodMk continuousAt_const
      have h2 : ContinuousAt (fun r : ℝ => ((F - C (r : ℂ)).roots.map (fun z => (1 : ℝ) / ‖F.derivative.eval z‖)).sum) r₀ :=
        h1.comp (f := fun r : ℝ => (r, ())) hpair
      have h3 : ContinuousAt (fun r : ℝ => Sfun F (r : ℂ)) r₀ := by
        simpa only [Sfun, one_div] using h2
      exact h3.continuousWithinAt
    rw [hrestrict_eq]
    exact hcont.aestronglyMeasurable hreg_meas
  have hP1_meas : AEStronglyMeasurable
      (fun r : ℝ => Sfun (P 1) (Mfun (Complex.I * (τ : ℂ)) (r : ℂ)) / (1 + τ ^ 2 * r ^ 2))
      (volume.restrict (Set.Icc (-3 : ℝ) 3)) := by
    have hcont : ContinuousOn (fun r : ℝ =>
        ((F - C (r : ℂ)).roots.map (fun z => ‖u (Complex.I * (τ : ℂ)) z‖ ^ 2 / ‖F.derivative.eval z‖)).sum)
        regSet := by
      intro r₀ hr₀
      have h1 := continuousAt_rootSum_of_regular (X := Unit) hFm hFd1 hr₀.2 (x₀ := ())
        (g := fun _ z => ‖u (Complex.I * (τ : ℂ)) z‖ ^ 2) (fun z hz => by
          have hsub := monic_sub_C hFm hFd1 (r₀ : ℂ)
          have hFz : F.eval z = (r₀ : ℂ) := by
            rw [Polynomial.mem_roots hsub.1.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_sub,
              Polynomial.eval_C, sub_eq_zero] at hz
            exact hz
          have hlt3 : ‖F.eval z‖ < 3 := by
            rw [hFz, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hr₀.1
          have hopen : IsOpen (Metric.ball (0 : ℂ) (1 / 3) ×ˢ {w : ℂ | ‖F.eval w‖ < 3}) :=
            Metric.isOpen_ball.prod (isOpen_lt F.continuous.norm continuous_const)
          have hnhds : Metric.ball (0 : ℂ) (1 / 3) ×ˢ {w : ℂ | ‖F.eval w‖ ≤ 3} ∈
              𝓝 (Complex.I * (τ : ℂ), z) :=
            Filter.mem_of_superset (hopen.mem_nhds ⟨hτ_ball, hlt3⟩)
              (Set.prod_mono Subset.rfl (fun w (hw : ‖F.eval w‖ < 3) => hw.le))
          have hmap : ContinuousAt (fun q : Unit × ℂ => (Complex.I * (τ : ℂ), q.2)) ((), z) :=
            continuousAt_const.prodMk continuous_snd.continuousAt
          exact (((hu_cont.continuousAt hnhds).comp
            (f := fun q : Unit × ℂ => (Complex.I * (τ : ℂ), q.2)) hmap).norm).pow 2)
      have hpair : ContinuousAt (fun r : ℝ => (r, ())) r₀ :=
        continuousAt_id.prodMk continuousAt_const
      exact (h1.comp (f := fun r : ℝ => (r, ())) hpair).continuousWithinAt
    have hm : AEStronglyMeasurable
        (fun r : ℝ => ((F - C (r : ℂ)).roots.map (fun z => ‖u (Complex.I * (τ : ℂ)) z‖ ^ 2 / ‖F.derivative.eval z‖)).sum)
        (volume.restrict (Set.Icc (-3 : ℝ) 3)) := by
      rw [hrestrict_eq]
      exact hcont.aestronglyMeasurable hreg_meas
    refine hm.congr ?_
    filter_upwards [hreg_ae] with r hr
    have hrI : r ∈ Set.Icc (-3 : ℝ) 3 := ⟨hr.1.1.le, hr.1.2.le⟩
    have hreg_r : ∀ z : ℂ, F.eval z = (r : ℂ) → F.derivative.eval z ≠ 0 :=
      fun z hFz hdz => hr.2 ⟨z, hFz, hdz⟩
    have hden_eq : ‖1 - Complex.I * (τ : ℂ) * (r : ℂ)‖ ^ 2 = 1 + τ ^ 2 * r ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp; ring
    have hid := hu_id r hrI hreg_r (Complex.I * (τ : ℂ)) hτ_ball
    rw [hF_itau, hden_eq] at hid
    exact hid.symm
  have hI_F : (∫ r in Set.Icc (-3 : ℝ) 3, Sfun F (r : ℂ)) = (A 0).toReal := by
    have h1 := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun (r : ℝ) => Sfun_nonneg F (r : ℂ)) hF_meas
    rw [h1, hA0_eq]
  have hI_P1 : (∫ r in Set.Icc (-3 : ℝ) 3,
      Sfun (P 1) (Mfun (Complex.I * (τ : ℂ)) (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) ≤
      (1 + e) * (A 0).toReal + (e + e ^ 2) * V_tot.toReal := by
    have h1 := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun (r : ℝ) => div_nonneg (Sfun_nonneg _ _) (by positivity)) hP1_meas
    rw [h1]
    have hrhs_fin : ENNReal.ofReal (1 + e) * A 0 + ENNReal.ofReal (e + e ^ 2) * V_tot ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA0_fin,
         ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_fin⟩
    have hle := ENNReal.toReal_mono hrhs_fin hP1_lint
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA0_fin)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_fin),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hle
    exact hle
  have hA0_V_real : (A 0).toReal + V_tot.toReal ≤ M := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA0_V
    rwa [ENNReal.toReal_add hA0_fin hV_fin, ENNReal.toReal_ofReal hM_pos.le] at hle
  have hdiff_le :
      (∫ r in Set.Icc (-3 : ℝ) 3,
        Sfun (P 1) (Mfun (Complex.I * (τ : ℂ)) (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Set.Icc (-3 : ℝ) 3, Sfun F (r : ℂ)) ≤ M * (e + e ^ 2) := by
    rw [hI_F]
    have hV0 : 0 ≤ V_tot.toReal := ENNReal.toReal_nonneg
    have hA00 : 0 ≤ (A 0).toReal := ENNReal.toReal_nonneg
    nlinarith
  exact hdiff_le.trans (numerical_bound_567 hn5 hn7 hτ hτ0)



theorem main : H1 → H2 → H3 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hn5 hn7 hU τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  obtain ⟨hf_ae, hf_out, hf_eq⟩ := h1 n hn5 hn7 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  obtain ⟨hg_ae, hg_out, hg_le⟩ := h2 n hn5 hn7 τ hτ hτ0
  have hdist := core_distortion h3 hn5 hn7 hU hτ hτ0 hFm hFd hFc hFre hP0 hflow
  dsimp only at hf_ae hf_out hf_eq hg_ae hg_out hg_le hdist ⊢
  let N := fun (Q : ℂ[X]) (S : Set ℂ) (θ h : ℝ) => (({x : ℝ | Q.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I)) ∈ S}).ncard : ℝ)
  let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
  let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ:ℂ) * w)
  have hsum_ae : (fun θ : ℝ => ∫ h : ℝ, (N (X^n) Ib θ h - N F Ib θ h - N (X^n) (Mb '' Ib) θ h + N (P 1) (Mb '' Ib) θ h)) =ᵐ[volume.restrict (Ioo (0:ℝ) Real.pi)]
      (fun θ : ℝ => (∫ h : ℝ, (N (P 1) (Mb '' Ib) θ h - N F Ib θ h)) + (∫ h : ℝ, (N (X^n) Ib θ h - N (X^n) (Mb '' Ib) θ h))) := by
    filter_upwards [hf_ae, hg_ae] with θ hfθ hgθ
    have hpt : (fun h : ℝ => N (X^n) Ib θ h - N F Ib θ h - N (X^n) (Mb '' Ib) θ h + N (P 1) (Mb '' Ib) θ h) =
        (fun h : ℝ => (N (P 1) (Mb '' Ib) θ h - N F Ib θ h) + (N (X^n) Ib θ h - N (X^n) (Mb '' Ib) θ h)) := by
      funext h; ring
    rw [hpt]; exact integral_add hfθ hgθ
  have hD : (1/2:ℝ) * ∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, (N (X^n) Ib θ h - N F Ib θ h - N (X^n) (Mb '' Ib) θ h + N (P 1) (Mb '' Ib) θ h) =
      ((1/2:ℝ) * ∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, (N (P 1) (Mb '' Ib) θ h - N F Ib θ h)) +
      ((1/2:ℝ) * ∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, (N (X^n) Ib θ h - N (X^n) (Mb '' Ib) θ h)) := by
    rw [integral_congr_ae hsum_ae, integral_add hf_out hg_out, mul_add]
  change (1/2:ℝ) * ∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, (N (X^n) Ib θ h - N F Ib θ h - N (X^n) (Mb '' Ib) θ h + N (P 1) (Mb '' Ib) θ h) ≤ _
  rw [hD, hf_eq]
  have h12 : 12 * τ^2 ≤ (if n = 5 then (2/1000:ℝ) else if n = 6 then 1/1000 else 1/1000) := by
    interval_cases n <;> norm_num at hτ0 ⊢ <;> nlinarith
  change ((∫ r in Icc (-3:ℝ) 3, Sfun (P 1) (Mfun (Complex.I * (τ:ℂ)) (r:ℂ)) / (1 + τ^2 * r^2)) -
      (∫ r in Icc (-3:ℝ) 3, Sfun F (r:ℂ))) + _ ≤ _
  dsimp only [N, Ib, Mb]
  simp only [Set.mem_setOf_eq, Set.mem_image]
  interval_cases n <;> norm_num at hdist hg_le h12 ⊢ <;> linarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H2_R1
