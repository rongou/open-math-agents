import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib


/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2
(lem:curvature256 Step 1, analytic conformal distortion bound on [-3, 3]).

Split the analytic bounded-interval distortion bound into two independent leaves:

- H1 (complex Moebius continuation and holomorphic square-root Jacobian on |beta| < 1/3):
  from lem:mobius-deformation, the Moebius flow extends to a family F_beta of monic degree-n
  polynomials on |beta| < 1/3 with F_(i tau) = P 1, together with a jointly continuous
  holomorphic square-root Jacobian u(beta, z) = sqrt(Phi_beta'(z)) with u(0, z) = 1 satisfying
  S (F_beta) (M_beta r) / |1 - beta r|^2 = sum_{F(z) = r} |u(beta, z)|^2 / |F'(z)| at every
  regular value r in [-3, 3].
- H2 (universal circle lemniscate length bound):
  for every monic polynomial Q of degree n >= 28, the inverse-speed integral around the unit
  circle is at most 4 pi n.

The main theorem combines H1 and H2 via scalar Parseval on |beta| = eta < 1/3, Tonelli, the
explicit arctan circle parametrization of M_beta([-3, 3]), polynomial rescaling to the unit
circle, Jordan's inequality for the beta-type sine integral, the limit eta -> 1/3, and pointwise
Cauchy-Schwarz + AM-GM to obtain M(e + e^2) <= 40 n tau.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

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

private lemma numerical_bound_40 {n : ℕ} (hn : 28 ≤ n) {τ : ℝ}
    (hτ : 0 < τ) (hτ0 : τ ≤ 1 / (128 * (n : ℝ) ^ 2)) :
    let M : ℝ := 4 * Real.pi * (n : ℝ) * (3 / 2 : ℝ) ^ (1 / (n : ℝ)) / (1 - 1 / (n : ℝ))
    let e : ℝ := 3 * τ / Real.sqrt (1 - 9 * τ ^ 2)
    M * (e + e ^ 2) ≤ 40 * (n : ℝ) * τ := by
  intro M e
  have hn_real : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hτ_small : τ ≤ 1 / 100000 := by
    have h1 : (100000 : ℝ) ≤ 128 * (n : ℝ) ^ 2 := by nlinarith
    exact hτ0.trans (one_div_le_one_div_of_le (by norm_num) h1)
  have h1m9 : (999999 : ℝ) / 1000000 ≤ 1 - 9 * τ ^ 2 := by nlinarith
  have hsqrt_ge : (9999 / 10000 : ℝ) ≤ Real.sqrt (1 - 9 * τ ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9999 / 10000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have he_le : e ≤ (3001 / 1000 : ℝ) * τ := by
    dsimp only [e]
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsqrt_ge)]
    nlinarith
  have he_nonneg : 0 ≤ e := by
    dsimp only [e]
    exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
  have he_sq : e + e ^ 2 ≤ (3002 / 1000 : ℝ) * τ := by
    have : e ^ 2 ≤ (3001 / 1000 * τ) ^ 2 := pow_le_pow_left₀ he_nonneg he_le 2
    nlinarith
  have hrpow_le : (3 / 2 : ℝ) ^ (1 / (n : ℝ)) ≤ (1015 / 1000 : ℝ) := by
    have h1 : (3 / 2 : ℝ) ^ (1 / (n : ℝ)) ≤ (3 / 2 : ℝ) ^ (1 / (28 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact one_div_le_one_div_of_le (by norm_num) hn_real
    refine h1.trans ?_
    have h2 : ((3 / 2 : ℝ) ^ (1 / (28 : ℝ))) ^ (28 : ℕ) ≤ (1015 / 1000 : ℝ) ^ (28 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 28 ≠ 0) (by norm_num) h2
  have h1mn : (27 / 28 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / (28 : ℝ) := one_div_le_one_div_of_le (by norm_num) hn_real
    linarith
  have hpi_le : Real.pi < (31416 / 10000 : ℝ) := by
    have := Real.pi_lt_d4
    linarith
  have hM_le : M ≤ (4 * (31416 / 10000) * (1015 / 1000) * (28 / 27)) * (n : ℝ) := by
    dsimp only [M]
    rw [div_le_iff₀ (by linarith)]
    have hstep1 : 4 * Real.pi * (n : ℝ) * (3 / 2 : ℝ) ^ (1 / (n : ℝ)) ≤
        4 * (31416 / 10000) * (n : ℝ) * (1015 / 1000) := by
      have h1 : 4 * Real.pi * (n : ℝ) ≤ 4 * (31416 / 10000) * (n : ℝ) := by nlinarith
      exact mul_le_mul h1 hrpow_le (Real.rpow_nonneg (by norm_num) _) (by positivity)
    nlinarith
  have hprod : M * (e + e ^ 2) ≤
      ((4 * (31416 / 10000) * (1015 / 1000) * (28 / 27)) * (n : ℝ)) * ((3002 / 1000) * τ) :=
    mul_le_mul hM_le he_sq (by nlinarith) (by positivity)
  nlinarith

/-- Complex Moebius flow and holomorphic square-root Jacobian u(beta, z) = sqrt(Phi_beta'(z))
on |beta| < 1/3 (lem:mobius-deformation and Step 1 of lem:curvature-general). -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ 1 / (128 * (n : ℝ) ^ 2) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    let M : ℂ → ℂ → ℂ := fun β w => w / (1 - β * w)
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∃ (F_ : ℂ → ℂ[X]) (u : ℂ → ℂ → ℂ),
      (∀ β ∈ Metric.ball (0 : ℂ) (1 / 3), (F_ β).Monic ∧ (F_ β).natDegree = n) ∧
      F_ (Complex.I * (τ : ℂ)) = P 1 ∧
      ContinuousOn (Function.uncurry u)
        (Metric.ball (0 : ℂ) (1 / 3) ×ˢ {z : ℂ | ‖F.eval z‖ ≤ 3}) ∧
      (∀ z : ℂ, ‖F.eval z‖ ≤ 3 →
        DifferentiableOn ℂ (fun β => u β z) (Metric.ball (0 : ℂ) (1 / 3)) ∧ u 0 z = 1) ∧
      (∀ r ∈ Set.Icc (-3 : ℝ) 3, (∀ z : ℂ, F.eval z = (r : ℂ) → F.derivative.eval z ≠ 0) →
        ∀ β ∈ Metric.ball (0 : ℂ) (1 / 3),
          S (F_ β) (M β (r : ℂ)) / ‖1 - β * (r : ℂ)‖ ^ 2 =
            ((F - C (r : ℂ)).roots.map (fun z => ‖u β z‖ ^ 2 / ‖F.derivative.eval z‖)).sum)

/-- Universal circle lemniscate length bound: for every monic polynomial Q of degree n >= 28,
the inverse-speed integral around the unit circle is at most 4 pi n. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    (∫⁻ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (S Q (Complex.exp (Complex.I * (θ : ℂ))))) ≤
      ENNReal.ofReal (4 * Real.pi * (n : ℝ))

/- Main reduction theorem -/

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  obtain ⟨F_, u, hF_deg, hF_itau, hu_cont, hu_diff, hu_id⟩ :=
    h1 n hn τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hFd1 : 1 ≤ F.natDegree := by omega
  have hFd2 : 2 ≤ F.natDegree := by omega
  have hτ_lt : 3 * τ < 1 := by
    have h1 : (128 * (n : ℝ) ^ 2) ≥ 128 * 28 ^ 2 := by
      have : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have : τ ≤ 1 / (128 * 28 ^ 2) := hτ0.trans (one_div_le_one_div_of_le (by norm_num) h1)
    linarith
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
        ENNReal.ofReal (4 * Real.pi * (n : ℝ) * (2 * η) ^ (-(1 / (n : ℝ))) / (1 - 1 / (n : ℝ))) := by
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
          ENNReal.ofReal (4 * Real.pi * (n : ℝ) * (2 * η * |Real.sin φ|) ^ (-(1 / (n : ℝ)))) := by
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
      have hH2 := h2 n hn Q hQm hQd
      dsimp only at hH2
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
        _ ≤ ENNReal.ofReal (T ^ (1 / (n : ℝ))) * ENNReal.ofReal (4 * Real.pi * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hH2 zero_le
        _ = ENNReal.ofReal (4 * Real.pi * (n : ℝ) * (2 * η * |Real.sin φ|) ^ (-(1 / (n : ℝ)))) := by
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
      have : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
              ∫⁻ r in Set.Icc (-3 : ℝ) 3, ENNReal.ofReal (G r φ)
        ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal (4 * Real.pi * (n : ℝ) * (2 * η) ^ (-(1 / (n : ℝ)))) *
                ENNReal.ofReal (|Real.sin φ| ^ (-(1 / (n : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (lintegral_mono_ae (hsin_ae.mono fun φ hsin => ?_)) zero_le
          refine (hinner_bound φ hsin).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by positivity) (abs_nonneg _)]
          ring
      _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            (ENNReal.ofReal (4 * Real.pi * (n : ℝ) * (2 * η) ^ (-(1 / (n : ℝ)))) *
              ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal (|Real.sin φ| ^ (-(1 / (n : ℝ))))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            (ENNReal.ofReal (4 * Real.pi * (n : ℝ) * (2 * η) ^ (-(1 / (n : ℝ)))) *
              ENNReal.ofReal (2 * Real.pi / (1 - 1 / (n : ℝ)))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (lintegral_sin_rpow_le hx0 hx1) zero_le) zero_le
      _ = ENNReal.ofReal (4 * Real.pi * (n : ℝ) * (2 * η) ^ (-(1 / (n : ℝ))) / (1 - 1 / (n : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            show (4 * Real.pi * (n : ℝ) * (2 * η) ^ (-(1 / (n : ℝ)))) * (2 * Real.pi / (1 - 1 / (n : ℝ))) =
              (2 * Real.pi) * (4 * Real.pi * (n : ℝ) * (2 * η) ^ (-(1 / (n : ℝ))) / (1 - 1 / (n : ℝ))) by ring,
            ENNReal.ofReal_mul h2pi.le, ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2pi).ne' ENNReal.ofReal_ne_top, one_mul]
  set M : ℝ := 4 * Real.pi * (n : ℝ) * (3 / 2 : ℝ) ^ (1 / (n : ℝ)) / (1 - 1 / (n : ℝ))
  have hM_pos : 0 < M := by
    dsimp only [M]
    have h1 : 0 < 1 - 1 / (n : ℝ) := by
      have : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : 1 / (n : ℝ) ≤ 1 / (28 : ℝ) := one_div_le_one_div_of_le (by norm_num) this
      linarith
    positivity
  have hAk_lt_top : ∀ k : ℕ, A k ≠ ⊤ := by
    intro k
    have h1 := hparseval_eta (1 / 6) (by norm_num) (by norm_num)
    have hle : A k * ENNReal.ofReal ((1 / 6 : ℝ) ^ (2 * k)) ≤
        ENNReal.ofReal (4 * Real.pi * (n : ℝ) * (2 * (1 / 6 : ℝ)) ^ (-(1 / (n : ℝ))) / (1 - 1 / (n : ℝ))) :=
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
        (fun m : ℕ => ENNReal.ofReal (4 * Real.pi * (n : ℝ) * (2 * ηs m) ^ (-(1 / (n : ℝ))) / (1 - 1 / (n : ℝ))))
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
        ((hrp.const_mul (4 * Real.pi * (n : ℝ))).div_const (1 - 1 / (n : ℝ)))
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
  exact hdiff_le.trans (numerical_bound_40 hn hτ hτ0)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1
(Complex Moebius flow F_beta and holomorphic square-root Jacobian u(beta, z) = sqrt(Phi_beta'(z))
on |beta| < 1/3, lem:mobius-deformation and Step 1 of lem:curvature-general).
-/

namespace Erdos114ComplexMobiusH1

open Polynomial Matrix DualNumber TrivSqZeroExt Metric Set Filter Topology
open scoped Real NNReal Classical

section PolyAndCompanion

/-- Centered monic polynomial of degree n from its n - 1 lower coefficients. -/
noncomputable def polyOf {n : ℕ} (a : Fin (n - 1) → ℂ) : ℂ[X] :=
  X ^ n + ∑ k : Fin (n - 1), C (a k) * X ^ (k : ℕ)

/-- Extract the lower n - 1 coefficients of a polynomial. -/
def coeffsOf_u2 (n : ℕ) (p : ℂ[X]) : Fin (n - 1) → ℂ :=
  fun k => p.coeff k

lemma coeff_polyOf_u2 {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (k : ℕ) :
    (polyOf a).coeff k =
      if k = n then 1
      else if h : k < n - 1 then a ⟨k, h⟩
      else 0 := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkn : k = n
  · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hne : k ≠ (x : ℕ) := by omega
      simp [hne]
    rw [if_pos hkn, hsum, add_zero, if_pos hkn]
  · by_cases hk : k < n - 1
    · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = a ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro x _ hx
          have hne : k ≠ (x : ℕ) := fun h => hx (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [if_neg hkn, zero_add, hsum, if_neg hkn, dif_pos hk]
    · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have hne : k ≠ (x : ℕ) := by omega
        simp [hne]
      rw [if_neg hkn, zero_add, hsum, if_neg hkn, dif_neg hk]

lemma natDegree_polyOf_u2 {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_polyOf_u2 hn]
    have h1 : k ≠ n := by omega
    have h2 : ¬ k < n - 1 := by omega
    simp [h1, h2]
  · apply le_natDegree_of_ne_zero
    rw [coeff_polyOf_u2 hn]
    simp

lemma monic_polyOf_u2 {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).Monic := by
  rw [Monic, leadingCoeff, natDegree_polyOf_u2 hn, coeff_polyOf_u2 hn]
  simp

lemma coeff_sub_one_polyOf_u2 {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).coeff (n - 1) = 0 := by
  rw [coeff_polyOf_u2 hn]
  have h1 : n - 1 ≠ n := by omega
  simp [h1]

lemma polyOf_coeffsOf_u2 {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0) :
    polyOf (coeffsOf_u2 n p) = p := by
  apply Polynomial.ext
  intro k
  rw [coeff_polyOf_u2 hn]
  by_cases hkn : k = n
  · subst hkn
    simp [← hd, hm.coeff_natDegree]
  · by_cases hk : k < n - 1
    · simp [hkn, hk, coeffsOf_u2]
    · by_cases hk1 : k = n - 1
      · subst hk1
        simp [hkn, hc]
      · have hgt : p.natDegree < k := by omega
        simp [hkn, hk, coeff_eq_zero_of_natDegree_lt hgt]

lemma coeffsOf_polyOf_u2 {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    coeffsOf_u2 n (polyOf a) = a := by
  ext k
  simp only [coeffsOf_u2, coeff_polyOf_u2 hn]
  have h1 : (k : ℕ) ≠ n := by omega
  simp [h1, k.isLt]

/-- Monic derivative of a degree-n polynomial over C. -/
noncomputable def monicDeriv (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  C ((n : ℂ)⁻¹) * derivative p

lemma natDegree_derivative_of_monic_u2 {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (derivative p).natDegree = n - 1 := by
  apply le_antisymm
  · rw [← hd]; exact natDegree_derivative_le p
  · apply le_natDegree_of_ne_zero
    rw [coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ n), ← hd, hm.coeff_natDegree, one_mul]
    rw [hd]
    have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
      have : (n - 1) + 1 = n := by omega
      exact_mod_cast this
    rw [hcast]
    exact Nat.cast_ne_zero.mpr (by omega)

lemma leadingCoeff_derivative_of_monic_u2 {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (derivative p).leadingCoeff = (n : ℂ) := by
  rw [leadingCoeff, natDegree_derivative_of_monic_u2 hn hm hd, coeff_derivative,
    Nat.sub_add_cancel (by omega : 1 ≤ n), ← hd, hm.coeff_natDegree, one_mul, hd]
  have : (n - 1) + 1 = n := by omega
  exact_mod_cast this

lemma monicDeriv_eq_mul_inv_leadingCoeff_u2 {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    monicDeriv n p = derivative p * C (derivative p).leadingCoeff⁻¹ := by
  rw [monicDeriv, leadingCoeff_derivative_of_monic_u2 hn hm hd, mul_comm]

lemma monic_monicDeriv_u2 {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (monicDeriv n p).Monic := by
  rw [monicDeriv_eq_mul_inv_leadingCoeff_u2 hn hm hd]
  have hne : derivative p ≠ 0 := by
    intro h
    have hlc := leadingCoeff_derivative_of_monic_u2 hn hm hd
    rw [h, leadingCoeff_zero] at hlc
    exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) hlc.symm
  exact monic_mul_leadingCoeff_inv hne

lemma natDegree_monicDeriv_u2 {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (monicDeriv n p).natDegree = n - 1 := by
  rw [monicDeriv, natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)))]
  exact natDegree_derivative_of_monic_u2 hn hm hd

lemma coeff_monicDeriv_u2 {n : ℕ} (p : ℂ[X]) (k : ℕ) :
    (monicDeriv n p).coeff k = (n : ℂ)⁻¹ * (p.coeff (k + 1) * ((k + 1 : ℕ) : ℂ)) := by
  rw [monicDeriv, coeff_C_mul, coeff_derivative]
  push_cast
  rfl

/-- Companion matrix of a polynomial g of degree m over any commutative ring R. -/
def companion_u2 {R : Type*} [CommRing R] (m : ℕ) (g : R[X]) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j =>
    if (j : ℕ) + 1 = m then -g.coeff i
    else if (i : ℕ) = (j : ℕ) + 1 then 1
    else 0

lemma companion_mulVec_single_u2 {R : Type*} [CommRing R] {m : ℕ} (g : R[X])
    (k : ℕ) (hk : k + 1 < m) :
    companion_u2 m g *ᵥ Pi.single ⟨k, by omega⟩ (1 : R) = Pi.single ⟨k + 1, hk⟩ 1 := by
  ext i
  simp only [mulVec, dotProduct, companion_u2, of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ⟨k, by omega⟩]
  · have hne : k + 1 ≠ m := by omega
    simp only [hne, ite_false, ite_true, mul_one]
    by_cases hi : (i : ℕ) = k + 1
    · have hfi : i = ⟨k + 1, hk⟩ := Fin.ext hi
      subst hfi; simp
    · have hfi : i ≠ ⟨k + 1, hk⟩ := fun h => hi (congr_arg Fin.val h)
      simp [hi, hfi]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma companion_pow_mulVec_zero_u2 {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (g : R[X]) :
    ∀ (k : ℕ) (hk : k < m),
      (companion_u2 m g ^ k) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = Pi.single ⟨k, hk⟩ 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [pow_zero, one_mulVec]
  | succ k ih =>
    intro hk
    rw [pow_succ', ← mulVec_mulVec, ih (by omega)]
    exact companion_mulVec_single_u2 g k hk

lemma companion_pow_m_mulVec_zero_u2 {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (g : R[X]) :
    (companion_u2 m g ^ m) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = fun i : Fin m => -g.coeff i := by
  have hpow : companion_u2 m g ^ m = companion_u2 m g * companion_u2 m g ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [hpow, ← mulVec_mulVec, companion_pow_mulVec_zero_u2 hm g (m - 1) (by omega)]
  ext i
  simp only [mulVec, dotProduct, companion_u2, of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · have h1 : m - 1 + 1 = m := by omega
    simp [h1]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma aeval_companion_self_mulVec_zero_u2 {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    {g : R[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = m) :
    (aeval (companion_u2 m g) g) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = 0 := by
  have hg_eq : g = X ^ m + ∑ k : Fin m, C (g.coeff k) * X ^ (k : ℕ) := by
    apply Polynomial.ext
    intro k
    rw [coeff_add, coeff_X_pow, finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hkm : k = m
    · have hsum : (∑ x : Fin m, if k = (x : ℕ) then g.coeff x else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
      rw [hsum, add_zero, if_pos hkm, hkm, ← hg_deg, hg_monic.coeff_natDegree]
    · by_cases hk : k < m
      · have hsum : (∑ x : Fin m, if k = (x : ℕ) then g.coeff x else 0) = g.coeff k := by
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro x _ hx; simp [show k ≠ (x : ℕ) by intro h; exact hx (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [if_neg hkm, zero_add, hsum]
      · have hsum : (∑ x : Fin m, if k = (x : ℕ) then g.coeff x else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
        rw [hsum, add_zero, if_neg hkm, coeff_eq_zero_of_natDegree_lt (by omega)]
  have h1 := congr_arg (fun q => aeval (companion_u2 m g) q *ᵥ Pi.single ⟨0, hm⟩ (1 : R)) hg_eq
  rw [h1]
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
  rw [add_mulVec, sum_mulVec]
  rw [companion_pow_m_mulVec_zero_u2 hm g]
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply]
  have hterm : ∀ k : Fin m,
      ((algebraMap R (Matrix (Fin m) (Fin m) R) (g.coeff k) * companion_u2 m g ^ (k : ℕ)) *ᵥ
        Pi.single ⟨0, hm⟩ (1 : R)) i = if i = k then g.coeff k else 0 := by
    intro k
    rw [← mulVec_mulVec, companion_pow_mulVec_zero_u2 hm g k k.isLt]
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  simp_rw [hterm]
  simp

lemma aeval_companion_of_natDegree_lt_u2 {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    (g : R[X]) {r : R[X]} (hr : r.natDegree < m) :
    (aeval (companion_u2 m g) r) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = fun i : Fin m => r.coeff i := by
  have hr_eq : r = ∑ k : Fin m, C (r.coeff k) * X ^ (k : ℕ) := by
    apply Polynomial.ext
    intro k
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < m
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro x _ hx; simp [show k ≠ (x : ℕ) by intro h; exact hx (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · intro x _; simp [show k ≠ (x : ℕ) by omega]
  have h1 := congr_arg (fun q => aeval (companion_u2 m g) q *ᵥ Pi.single ⟨0, hm⟩ (1 : R)) hr_eq
  rw [h1]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
  rw [sum_mulVec]
  ext i
  simp only [Finset.sum_apply]
  have hterm : ∀ k : Fin m,
      ((algebraMap R (Matrix (Fin m) (Fin m) R) (r.coeff k) * companion_u2 m g ^ (k : ℕ)) *ᵥ
        Pi.single ⟨0, hm⟩ (1 : R)) i = if i = k then r.coeff k else 0 := by
    intro k
    rw [← mulVec_mulVec, companion_pow_mulVec_zero_u2 hm g k k.isLt]
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  simp_rw [hterm]
  simp

lemma modByMonic_coeff_eq_aeval_companion_u2 {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm : 0 < m)
    {g : R[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = m) (h : R[X]) (k : Fin m) :
    (h %ₘ g).coeff k = (aeval (companion_u2 m g) h) k ⟨0, hm⟩ := by
  have hdiv := (modByMonic_add_div h g).symm
  have h0 : (aeval (companion_u2 m g) h) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) =
      (aeval (companion_u2 m g) (h %ₘ g)) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) := by
    conv_lhs => rw [hdiv]
    rw [map_add, map_mul, add_mulVec]
    have hcomm : aeval (companion_u2 m g) g * aeval (companion_u2 m g) (h /ₘ g) =
        aeval (companion_u2 m g) (h /ₘ g) * aeval (companion_u2 m g) g := by
      rw [← map_mul, ← map_mul, mul_comm]
    rw [hcomm, ← mulVec_mulVec,
      aeval_companion_self_mulVec_zero_u2 hm hg_monic hg_deg, mulVec_zero, add_zero]
  have hdeg : (h %ₘ g).natDegree < m := by
    by_cases hrem : h %ₘ g = 0
    · rw [hrem, natDegree_zero]; exact hm
    · have hlt : (h %ₘ g).degree < g.degree := degree_modByMonic_lt h hg_monic
      rw [← hg_deg]
      exact (natDegree_lt_iff_degree_lt hrem).mpr (by rwa [← degree_eq_natDegree hg_monic.ne_zero])
  rw [aeval_companion_of_natDegree_lt_u2 hm g hdeg] at h0
  have hk := congr_fun h0 k
  simp only [mulVec, dotProduct, Pi.single_apply] at hk
  rw [Finset.sum_eq_single ⟨0, hm⟩] at hk
  · simpa using hk.symm
  · intro j _ hj; simp [hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma vandermonde_mul_companion_u2 {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin m → R) (g : R[X]) (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    (hroot : ∀ i : Fin m, g.eval (c i) = 0) :
    vandermonde c * companion_u2 m g = diagonal c * vandermonde c := by
  ext i j
  rw [mul_apply, diagonal_mul, vandermonde_apply]
  by_cases hj : (j : ℕ) + 1 = m
  · have hsum : (∑ k : Fin m, vandermonde c i k * companion_u2 m g k j) =
        -∑ k : Fin m, g.coeff k * c i ^ (k : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp [vandermonde_apply, companion_u2, hj, mul_comm]
    rw [hsum]
    have heval : g.eval (c i) = c i ^ m + ∑ k : Fin m, g.coeff k * c i ^ (k : ℕ) := by
      rw [eval_eq_sum_range, hg_deg, Finset.sum_range_succ, ← hg_deg, hg_monic.coeff_natDegree,
        one_mul, add_comm, hg_deg, Fin.sum_univ_eq_sum_range (fun k => g.coeff k * c i ^ k)]
    rw [hroot i] at heval
    have hpowm : -(∑ k : Fin m, g.coeff k * c i ^ (k : ℕ)) = c i ^ m := by
      calc -(∑ k : Fin m, g.coeff k * c i ^ (k : ℕ))
          = c i ^ m - (c i ^ m + ∑ k : Fin m, g.coeff k * c i ^ (k : ℕ)) := by ring
        _ = c i ^ m - 0 := by rw [← heval]
        _ = c i ^ m := sub_zero _
    rw [hpowm, show c i ^ m = c i ^ ((j : ℕ) + 1) by rw [hj], pow_succ']
  · have hlt : (j : ℕ) + 1 < m := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hlt⟩]
    · simp [vandermonde_apply, companion_u2, hj, pow_succ']
    · intro k _ hk
      have hne : (k : ℕ) ≠ (j : ℕ) + 1 := fun h => hk (Fin.ext h)
      simp [companion_u2, hj, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma vandermonde_mul_aeval_companion_u2 {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin m → R) (g : R[X]) (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    (hroot : ∀ i : Fin m, g.eval (c i) = 0) (p : R[X]) :
    vandermonde c * aeval (companion_u2 m g) p = diagonal (fun i => p.eval (c i)) * vandermonde c := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, mul_add, eval_add]
    rw [ih₁, ih₂, ← diagonal_add, add_mul]
  | monomial k a =>
    simp only [aeval_monomial, eval_monomial]
    have hpow : ∀ k : ℕ, vandermonde c * companion_u2 m g ^ k =
        diagonal (fun i => c i ^ k) * vandermonde c := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih, mul_assoc,
          vandermonde_mul_companion_u2 c g hg_monic hg_deg hroot,
          ← mul_assoc, diagonal_mul_diagonal]
        simp_rw [← pow_succ]
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, hpow k]
    ext i j
    simp [diagonal_mul, mul_assoc]

lemma charpoly_aeval_companion_of_isUnit_vandermonde_u2 {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin m → R) (g : R[X]) (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    (hroot : ∀ i : Fin m, g.eval (c i) = 0) (hV : IsUnit (vandermonde c).det) (p : R[X]) :
    (aeval (companion_u2 m g) p).charpoly = ∏ i : Fin m, (X - C (p.eval (c i))) := by
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det (vandermonde c)).mpr hV
  have hUinv : (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (↑U : Matrix (Fin m) (Fin m) R) = 1 := by
    exact_mod_cast U.inv_mul
  have hUinv' : (↑U : Matrix (Fin m) (Fin m) R) * (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) = 1 := by
    exact_mod_cast U.mul_inv
  have hconj : aeval (companion_u2 m g) p =
      (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (diagonal (fun i => p.eval (c i)) * (↑U : Matrix (Fin m) (Fin m) R)) := by
    have h1 := vandermonde_mul_aeval_companion_u2 c g hg_monic hg_deg hroot p
    rw [← hU] at h1
    calc aeval (companion_u2 m g) p
        = 1 * aeval (companion_u2 m g) p := (one_mul _).symm
      _ = ((↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (↑U : Matrix (Fin m) (Fin m) R)) * aeval (companion_u2 m g) p := by
            rw [hUinv]
      _ = (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * ((↑U : Matrix (Fin m) (Fin m) R) * aeval (companion_u2 m g) p) := by
            rw [mul_assoc]
      _ = (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (diagonal (fun i => p.eval (c i)) * (↑U : Matrix (Fin m) (Fin m) R)) := by
            rw [h1]
  rw [hconj, Matrix.charpoly_mul_comm, mul_assoc, hUinv', mul_one, Matrix.charpoly_diagonal]

end PolyAndCompanion

section CriticalPolyAndDualIdentity

/-- Critical-value polynomial of a degree-n polynomial p. -/
noncomputable def critPolyOfPoly (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  (aeval (companion_u2 (n - 1) (monicDeriv n p)) p).charpoly

/-- Critical-value polynomial of a centered monic polynomial given by its lower coefficients. -/
noncomputable def critPoly {n : ℕ} (a : Fin (n - 1) → ℂ) : ℂ[X] :=
  critPolyOfPoly n (polyOf a)

/-- Remainder vector field: lower n - 1 coefficients of p^2 % derivative p. -/
noncomputable def remCoeffs {n : ℕ} (a : Fin (n - 1) → ℂ) : Fin (n - 1) → ℂ :=
  fun k => ((polyOf a) ^ 2 % derivative (polyOf a)).coeff k

lemma remCoeffs_eq_aeval_companion_u2 {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (k : Fin (n - 1)) :
    remCoeffs a k =
      (aeval (companion_u2 (n - 1) (monicDeriv n (polyOf a))) ((polyOf a) ^ 2)) k ⟨0, by omega⟩ := by
  unfold remCoeffs
  rw [Polynomial.mod_def]
  rw [← monicDeriv_eq_mul_inv_leadingCoeff_u2 hn (monic_polyOf_u2 hn a) (natDegree_polyOf_u2 hn a)]
  exact modByMonic_coeff_eq_aeval_companion_u2 (by omega)
    (monic_monicDeriv_u2 hn (monic_polyOf_u2 hn a) (natDegree_polyOf_u2 hn a))
    (natDegree_monicDeriv_u2 hn (monic_polyOf_u2 hn a) (natDegree_polyOf_u2 hn a))
    ((polyOf a) ^ 2) k

/-- Regularity helper: coefficient k of a product of polynomials with smooth coefficients is smooth. -/
lemma contDiff_coeff_mul_u2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p q : E → ℂ[X]} (hp : ∀ k, ContDiff ℂ 2 (fun x => (p x).coeff k))
    (hq : ∀ k, ContDiff ℂ 2 (fun x => (q x).coeff k)) (k : ℕ) :
    ContDiff ℂ 2 (fun x => (p x * q x).coeff k) := by
  simp_rw [coeff_mul]
  exact ContDiff.sum fun ij _ => (hp ij.1).mul (hq ij.2)

lemma contDiff_coeff_prod_u2 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {p : ι → E → ℂ[X]}
    (hp : ∀ i ∈ s, ∀ k, ContDiff ℂ 2 (fun x => (p i x).coeff k)) :
    ∀ k, ContDiff ℂ 2 (fun x => (∏ i ∈ s, p i x).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, coeff_one]
    exact contDiff_const
  | insert a s ha ih =>
    intro k
    have heq : (fun x => (∏ i ∈ insert a s, p i x).coeff k) =
        fun x => (p a x * ∏ i ∈ s, p i x).coeff k := by
      ext x; rw [Finset.prod_insert ha]
    rw [heq]
    exact contDiff_coeff_mul_u2 (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi)) k

lemma contDiff_charpoly_coeff_u2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {M : E → Matrix (Fin m) (Fin m) ℂ}
    (hM : ∀ i j, ContDiff ℂ 2 (fun x => M x i j)) (k : ℕ) :
    ContDiff ℂ 2 (fun x => (M x).charpoly.coeff k) := by
  have heq : (fun x => (M x).charpoly.coeff k) =
      fun x => ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin m, (charmatrix (M x)) (σ i) i).coeff k := by
    ext x
    rw [Matrix.charpoly, Matrix.det_apply, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, coeff_smul, zsmul_eq_mul]
  rw [heq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_coeff_prod_u2 Finset.univ (fun i _ r => ?_) k
  by_cases h : σ i = i
  · have hcm : (fun x => (charmatrix (M x) (σ i) i).coeff r) =
        fun x => (X - C (M x (σ i) i)).coeff r := by
      ext x; simp [charmatrix, h]
    rw [hcm]
    simp_rw [coeff_sub, coeff_X, coeff_C]
    exact contDiff_const.sub (by split_ifs <;> [exact hM (σ i) i; exact contDiff_const])
  · have hcm : (fun x => (charmatrix (M x) (σ i) i).coeff r) =
        fun x => (-C (M x (σ i) i)).coeff r := by
      ext x; simp [charmatrix, h]
    rw [hcm]
    simp_rw [coeff_neg, coeff_C]
    have hdiff : ContDiff ℂ 2 (fun x => if r = 0 then M x (σ i) i else 0) := by
      split_ifs
      · exact hM (σ i) i
      · exact contDiff_const
    exact hdiff.neg

lemma contDiff_matrix_mul_u2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A B : E → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiff ℂ 2 (fun x => A x i j))
    (hB : ∀ i j, ContDiff ℂ 2 (fun x => B x i j)) :
    ∀ i j, ContDiff ℂ 2 (fun x => (A x * B x) i j) := by
  intro i j
  have heq : (fun x => (A x * B x) i j) = fun x => ∑ k : Fin m, A x i k * B x k j := by
    ext x; rw [Matrix.mul_apply]
  rw [heq]
  exact ContDiff.sum fun k _ => (hA i k).mul (hB k j)

lemma contDiff_matrix_pow_u2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiff ℂ 2 (fun x => A x i j)) :
    ∀ (d : ℕ) (i j : Fin m), ContDiff ℂ 2 (fun x => (A x ^ d) i j) := by
  intro d
  induction d with
  | zero =>
    intro i j
    simp only [pow_zero]
    exact contDiff_const
  | succ d ih =>
    intro i j
    simp_rw [pow_succ]
    exact contDiff_matrix_mul_u2 ih hA i j

lemma contDiff_aeval_entry_u2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m N : ℕ} {A : E → Matrix (Fin m) (Fin m) ℂ} {p : E → ℂ[X]}
    (hA : ∀ i j, ContDiff ℂ 2 (fun x => A x i j))
    (hp : ∀ k, ContDiff ℂ 2 (fun x => (p x).coeff k))
    (hdeg : ∀ x, (p x).natDegree ≤ N) :
    ∀ i j, ContDiff ℂ 2 (fun x => (aeval (A x) (p x)) i j) := by
  intro i j
  have heq : (fun x => (aeval (A x) (p x)) i j) =
      fun x => ∑ k ∈ Finset.range (N + 1), (p x).coeff k * (A x ^ k) i j := by
    ext x
    have hpeq : p x = ∑ k ∈ Finset.range (N + 1), C ((p x).coeff k) * X ^ k := by
      apply Polynomial.ext
      intro r
      rw [finsetSum_coeff]
      simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hr : r < N + 1
      · rw [Finset.sum_eq_single r]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg x) (by omega))
        · intro b hb; simp [show r ≠ b by have := Finset.mem_range.mp hb; omega]
    have h1 := congr_arg (fun q => (aeval (A x) q) i j) hpeq
    rw [h1]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Matrix.sum_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact ContDiff.sum fun k _ => (hp k).mul (contDiff_matrix_pow_u2 hA k i j)

lemma contDiff_companion_monicDeriv_polyOf_u2 {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n - 1)) :
    ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ =>
      companion_u2 (n - 1) (monicDeriv n (polyOf a)) i j) := by
  simp only [companion_u2, of_apply]
  split_ifs
  · simp_rw [coeff_monicDeriv_u2, coeff_polyOf_u2 hn]
    have hcoeff : ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ =>
        if (i : ℕ) + 1 = n then (1 : ℂ)
        else if h : (i : ℕ) + 1 < n - 1 then a ⟨(i : ℕ) + 1, h⟩
        else 0) := by
      split_ifs
      · exact contDiff_const
      · exact contDiff_apply ℂ ℂ _
      · exact contDiff_const
    exact (contDiff_const.mul (hcoeff.mul contDiff_const)).neg
  · exact contDiff_const
  · exact contDiff_const

lemma contDiff_polyOf_coeff_u2 {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (polyOf a).coeff k) := by
  simp_rw [coeff_polyOf_u2 hn]
  split_ifs
  · exact contDiff_const
  · exact contDiff_apply ℂ ℂ _
  · exact contDiff_const

lemma contDiff_critPoly_coeff_u2 {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (critPoly a).coeff k) := by
  apply contDiff_charpoly_coeff_u2
  exact contDiff_aeval_entry_u2
    (contDiff_companion_monicDeriv_polyOf_u2 hn)
    (contDiff_polyOf_coeff_u2 hn)
    (fun a => le_of_eq (natDegree_polyOf_u2 hn a))

lemma differentiable_critPoly_coeff_u2 {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Differentiable ℂ (fun a : Fin (n - 1) → ℂ => (critPoly a).coeff k) :=
  (contDiff_critPoly_coeff_u2 hn k).differentiable (by simp)

lemma contDiff_remCoeffs_u2 {n : ℕ} (hn : 2 ≤ n) :
    ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => remCoeffs a) := by
  rw [contDiff_pi]
  intro k
  simp_rw [remCoeffs_eq_aeval_companion_u2 hn, sq]
  exact contDiff_aeval_entry_u2
    (contDiff_companion_monicDeriv_polyOf_u2 hn)
    (fun r => contDiff_coeff_mul_u2 (contDiff_polyOf_coeff_u2 hn) (contDiff_polyOf_coeff_u2 hn) r)
    (fun a => by
      have := natDegree_mul_le (p := polyOf a) (q := polyOf a)
      exact le_trans this (by rw [natDegree_polyOf_u2 hn a]))
    k ⟨0, by omega⟩

lemma differentiable_remCoeffs_u2 {n : ℕ} (hn : 2 ≤ n) :
    Differentiable ℂ (fun a : Fin (n - 1) → ℂ => remCoeffs a) :=
  (contDiff_remCoeffs_u2 hn).differentiable (by simp)

/-- Dual-number lift predicate for connecting DualNumber ℂ algebra to HasDerivAt at 0. -/
def IsDualLift_u2 (f : ℝ → ℂ) (d : DualNumber ℂ) : Prop :=
  f 0 = d.fst ∧ HasDerivAt f d.snd 0

lemma isDualLift_const_u2 (c : ℂ) : IsDualLift_u2 (fun _ => c) (inl c) :=
  ⟨rfl, hasDerivAt_const 0 c⟩

lemma isDualLift_affine_u2 (x v : ℂ) :
    IsDualLift_u2 (fun t : ℝ => x + (t : ℂ) * v) (inl x + inr v) := by
  constructor
  · simp
  · have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * v) (1 * v) 0 := h1.mul_const v
    simpa [one_mul] using h2.const_add x

lemma isDualLift_add_u2 {f g : ℝ → ℂ} {d₁ d₂ : DualNumber ℂ}
    (hf : IsDualLift_u2 f d₁) (hg : IsDualLift_u2 g d₂) :
    IsDualLift_u2 (fun t => f t + g t) (d₁ + d₂) :=
  ⟨by simp [hf.1, hg.1], hf.2.add hg.2⟩

lemma isDualLift_neg_u2 {f : ℝ → ℂ} {d : DualNumber ℂ}
    (hf : IsDualLift_u2 f d) : IsDualLift_u2 (fun t => -f t) (-d) :=
  ⟨by simp [hf.1], hf.2.neg⟩

lemma isDualLift_sub_u2 {f g : ℝ → ℂ} {d₁ d₂ : DualNumber ℂ}
    (hf : IsDualLift_u2 f d₁) (hg : IsDualLift_u2 g d₂) :
    IsDualLift_u2 (fun t => f t - g t) (d₁ - d₂) :=
  ⟨by simp [hf.1, hg.1], hf.2.sub hg.2⟩

lemma isDualLift_mul_u2 {f g : ℝ → ℂ} {d₁ d₂ : DualNumber ℂ}
    (hf : IsDualLift_u2 f d₁) (hg : IsDualLift_u2 g d₂) :
    IsDualLift_u2 (fun t => f t * g t) (d₁ * d₂) := by
  constructor
  · simp [hf.1, hg.1]
  · have h : HasDerivAt (fun t => f t * g t) (d₁.snd * g 0 + f 0 * d₂.snd) 0 := hf.2.mul hg.2
    rw [hf.1, hg.1] at h
    refine h.congr_deriv ?_
    rw [DualNumber.snd_mul]
    ring

lemma isDualLift_sum_u2 {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {d : ι → DualNumber ℂ}
    (h : ∀ i ∈ s, IsDualLift_u2 (f i) (d i)) :
    IsDualLift_u2 (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDualLift_const_u2 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isDualLift_add_u2 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isDualLift_poly_mul_u2 {p q : ℝ → ℂ[X]} {pd qd : (DualNumber ℂ)[X]}
    (hp : ∀ k, IsDualLift_u2 (fun t => (p t).coeff k) (pd.coeff k))
    (hq : ∀ k, IsDualLift_u2 (fun t => (q t).coeff k) (qd.coeff k)) (k : ℕ) :
    IsDualLift_u2 (fun t => (p t * q t).coeff k) ((pd * qd).coeff k) := by
  simp_rw [coeff_mul]
  exact isDualLift_sum_u2 _ fun ij _ => isDualLift_mul_u2 (hp ij.1) (hq ij.2)

lemma isDualLift_poly_prod_u2 {ι : Type*} (s : Finset ι) {p : ι → ℝ → ℂ[X]}
    {pd : ι → (DualNumber ℂ)[X]}
    (hp : ∀ i ∈ s, ∀ k, IsDualLift_u2 (fun t => (p i t).coeff k) ((pd i).coeff k)) :
    ∀ k, IsDualLift_u2 (fun t => (∏ i ∈ s, p i t).coeff k) ((∏ i ∈ s, pd i).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, coeff_one]
    split_ifs <;> [exact isDualLift_const_u2 1; exact isDualLift_const_u2 0]
  | insert a s ha ih =>
    intro k
    simp_rw [Finset.prod_insert ha]
    exact isDualLift_poly_mul_u2 (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi)) k

lemma isDualLift_charpoly_u2 {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Md : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hM : ∀ i j, IsDualLift_u2 (fun t => M t i j) (Md i j)) (k : ℕ) :
    IsDualLift_u2 (fun t => (M t).charpoly.coeff k) ((Md.charpoly).coeff k) := by
  have hL : (fun t => (M t).charpoly.coeff k) =
      fun t => ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin m, (charmatrix (M t)) (σ i) i).coeff k := by
    ext t
    rw [Matrix.charpoly, Matrix.det_apply, finsetSum_coeff]
    apply Finset.sum_congr rfl; intro σ _; rw [Units.smul_def, coeff_smul, zsmul_eq_mul]
  have hR : (Md.charpoly).coeff k =
      ∑ σ : Equiv.Perm (Fin m),
        inl ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin m, (charmatrix Md) (σ i) i).coeff k := by
    rw [Matrix.charpoly, Matrix.det_apply, finsetSum_coeff]
    apply Finset.sum_congr rfl; intro σ _
    rw [Units.smul_def, coeff_smul, zsmul_eq_mul]
    have hcast : ((Equiv.Perm.sign σ : ℤ) : DualNumber ℂ) = inl ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      rw [← map_intCast (inlHom ℂ ℂ)]; rfl
    rw [hcast]
  rw [hL, hR]
  refine isDualLift_sum_u2 Finset.univ fun σ _ => isDualLift_mul_u2 (isDualLift_const_u2 _) ?_
  refine isDualLift_poly_prod_u2 Finset.univ (fun i _ r => ?_) k
  by_cases h : σ i = i
  · have hcm1 : (fun t => (charmatrix (M t) (σ i) i).coeff r) =
        fun t => (X - C (M t (σ i) i)).coeff r := by ext t; simp [charmatrix, h]
    have hcm2 : (charmatrix Md (σ i) i).coeff r = (X - C (Md (σ i) i)).coeff r := by
      simp [charmatrix, h]
    rw [hcm1, hcm2]
    simp_rw [coeff_sub, coeff_X, coeff_C]
    refine isDualLift_sub_u2 ?_ ?_
    · split_ifs <;> [exact isDualLift_const_u2 1; exact isDualLift_const_u2 0]
    · split_ifs <;> [exact hM (σ i) i; exact isDualLift_const_u2 0]
  · have hcm1 : (fun t => (charmatrix (M t) (σ i) i).coeff r) =
        fun t => (-C (M t (σ i) i)).coeff r := by ext t; simp [charmatrix, h]
    have hcm2 : (charmatrix Md (σ i) i).coeff r = (-C (Md (σ i) i)).coeff r := by
      simp [charmatrix, h]
    rw [hcm1, hcm2]
    simp_rw [coeff_neg, coeff_C]
    exact isDualLift_neg_u2 (by split_ifs <;> [exact hM (σ i) i; exact isDualLift_const_u2 0])

lemma isDualLift_matrix_mul_u2 {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad Bd : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hA : ∀ i j, IsDualLift_u2 (fun t => A t i j) (Ad i j))
    (hB : ∀ i j, IsDualLift_u2 (fun t => B t i j) (Bd i j)) :
    ∀ i j, IsDualLift_u2 (fun t => (A t * B t) i j) ((Ad * Bd) i j) := by
  intro i j
  simp_rw [Matrix.mul_apply]
  exact isDualLift_sum_u2 Finset.univ fun k _ => isDualLift_mul_u2 (hA i k) (hB k j)

lemma isDualLift_matrix_pow_u2 {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hA : ∀ i j, IsDualLift_u2 (fun t => A t i j) (Ad i j)) :
    ∀ (d : ℕ) (i j : Fin m), IsDualLift_u2 (fun t => (A t ^ d) i j) ((Ad ^ d) i j) := by
  intro d
  induction d with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> [exact isDualLift_const_u2 1; exact isDualLift_const_u2 0]
  | succ d ih =>
    intro i j
    simp_rw [pow_succ]
    exact isDualLift_matrix_mul_u2 ih hA i j

lemma isDualLift_aeval_u2 {m N : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    {p : ℝ → ℂ[X]} {pd : (DualNumber ℂ)[X]}
    (hA : ∀ i j, IsDualLift_u2 (fun t => A t i j) (Ad i j))
    (hp : ∀ k, IsDualLift_u2 (fun t => (p t).coeff k) (pd.coeff k))
    (hdeg : ∀ t, (p t).natDegree ≤ N) (hdegd : pd.natDegree ≤ N) :
    ∀ i j, IsDualLift_u2 (fun t => (aeval (A t) (p t)) i j) ((aeval Ad pd) i j) := by
  intro i j
  have hpeq : ∀ t, (aeval (A t) (p t)) i j =
      ∑ k ∈ Finset.range (N + 1), (p t).coeff k * (A t ^ k) i j := by
    intro t
    have h1 : p t = ∑ k ∈ Finset.range (N + 1), C ((p t).coeff k) * X ^ k := by
      apply Polynomial.ext; intro r
      rw [finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hr : r < N + 1
      · rw [Finset.sum_eq_single r]; · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg t) (by omega))
        · intro b hb; simp [show r ≠ b by have := Finset.mem_range.mp hb; omega]
    have h2 := congr_arg (fun q => (aeval (A t) q) i j) h1
    rw [h2]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Matrix.sum_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  have hdeq : (aeval Ad pd) i j =
      ∑ k ∈ Finset.range (N + 1), pd.coeff k * (Ad ^ k) i j := by
    have h1 : pd = ∑ k ∈ Finset.range (N + 1), C (pd.coeff k) * X ^ k := by
      apply Polynomial.ext; intro r
      rw [finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hr : r < N + 1
      · rw [Finset.sum_eq_single r]; · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegd (by omega))
        · intro b hb; simp [show r ≠ b by have := Finset.mem_range.mp hb; omega]
    have h2 := congr_arg (fun q => (aeval Ad q) i j) h1
    rw [h2]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Matrix.sum_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hpeq, hdeq]
  exact isDualLift_sum_u2 (Finset.range (N + 1)) fun k _ =>
    isDualLift_mul_u2 (hp k) (isDualLift_matrix_pow_u2 hA k i j)

/-- Taylor expansion of a polynomial lifted to DualNumber ℂ. -/
lemma eval_map_inl_add_inr_u2 (q : ℂ[X]) (x y : ℂ) :
    (q.map (inlHom ℂ ℂ)).eval (inl x + inr y) =
      inl (q.eval x) + inr (y * q.derivative.eval x) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.map_add, eval_add, derivative_add, ih₁, ih₂]
    ext <;> simp [mul_add]
  | monomial k a =>
    simp only [Polynomial.map_monomial, eval_monomial, derivative_monomial, inlHom_apply]
    have hpow : ∀ k : ℕ, (inl x + inr y : DualNumber ℂ) ^ k =
        inl (x ^ k) + inr ((k : ℂ) * x ^ (k - 1) * y) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        ext
        · simp [pow_succ]
        · simp only [DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero,
            snd_add, snd_inl, snd_inr, zero_add]
          cases k with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
            ring
    rw [hpow k]
    ext
    · simp
    · simp only [DualNumber.snd_mul, fst_inl, snd_inl, fst_add, fst_inr, add_zero,
        snd_add, snd_inr, zero_add, zero_mul]
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring

lemma eval_eps_mul_map_inl_u2 (q : ℂ[X]) (x y : ℂ) :
    (C (eps : DualNumber ℂ) * q.map (inlHom ℂ ℂ)).eval (inl x + inr y) =
      inr (q.eval x) := by
  rw [eval_mul, eval_C, eval_map_inl_add_inr_u2]
  ext
  · simp
  · simp

/-- Perturbation sequence making a finite tuple of complex numbers pairwise distinct. -/
lemma exists_perturbation_injective_u2 {m : ℕ} (c : Fin m → ℂ) :
    ∃ N : ℕ, ∀ k ≥ N,
      Function.Injective (fun i : Fin m =>
        c i + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)) := by
  let bad : Set ℕ := {k : ℕ | ∃ i j : Fin m, i ≠ j ∧
    c i + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((m - 1 : ℕ) : ℂ) / 2) =
    c j + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((j : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)}
  have hfin : bad.Finite := by
    have hsub : bad ⊆ ⋃ p ∈ (Finset.univ.offDiag : Finset (Fin m × Fin m)),
        {k : ℕ | c p.1 + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((p.1 : ℂ) - ((m - 1 : ℕ) : ℂ) / 2) =
                 c p.2 + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((p.2 : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)} := by
      intro k hk
      rcases hk with ⟨i, j, hij, heq⟩
      exact Set.mem_biUnion (x := (i, j))
        (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩) heq
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => ?_
    have hij : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hdiff_ne : ((p.1 : ℂ) - (p.2 : ℂ)) ≠ 0 := by
      intro h
      have h1 : (p.1 : ℂ) = (p.2 : ℂ) := sub_eq_zero.mp h
      exact hij (Fin.ext (Nat.cast_injective h1))
    refine Set.Subsingleton.finite fun k₁ hk₁ k₂ hk₂ => ?_
    dsimp only [Set.mem_ofPred_eq] at hk₁ hk₂
    have h1 : (((1 / ((k₁ + 1 : ℕ) : ℝ) : ℝ) : ℂ) - ((1 / ((k₂ + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
        ((p.1 : ℂ) - (p.2 : ℂ)) = 0 := by
      linear_combination hk₁ - hk₂
    have h2 : ((1 / ((k₁ + 1 : ℕ) : ℝ) : ℝ) : ℂ) = ((1 / ((k₂ + 1 : ℕ) : ℝ) : ℝ) : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hdiff_ne)
    have h3 : (1 : ℝ) / ((k₁ + 1 : ℕ) : ℝ) = 1 / ((k₂ + 1 : ℕ) : ℝ) := Complex.ofReal_injective h2
    have h4 : ((k₁ + 1 : ℕ) : ℝ) = ((k₂ + 1 : ℕ) : ℝ) := by
      have := congr_arg Inv.inv h3
      simpa using this
    exact Nat.succ_injective (Nat.cast_injective h4)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk i j hij => ?_⟩
  by_contra hne
  have hmem : k ∈ bad := ⟨i, j, hne, hij⟩
  have hle := hN hmem
  omega

/-- Helper: product over a List equals Finset product over Fin L.length. -/
lemma list_prod_eq_fin_prod_u2 {R : Type*} [CommMonoid R] (L : List R) :
    L.prod = ∏ i : Fin L.length, L[i] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons, ih]
    symm
    exact Fin.prod_univ_succ (fun i : Fin (L.length + 1) => (a :: L)[i])

/-- Every monic degree-m polynomial over C splits into m linear factors. -/
lemma exists_roots_prod_of_monic_u2 {m : ℕ} {g : ℂ[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = m) :
    ∃ c : Fin m → ℂ, g = ∏ i : Fin m, (X - C (c i)) := by
  have hsp : g.Splits := IsAlgClosed.splits g
  have hcard : g.roots.card = m := by rw [← hg_deg]; exact hsp.natDegree_eq_card_roots.symm
  let L := g.roots.toList
  have hlen : L.length = m := by rw [Multiset.length_toList, hcard]
  refine ⟨fun i => L[i.cast hlen.symm], ?_⟩
  have hprod := hsp.eq_prod_roots_of_monic hg_monic
  conv_lhs => rw [hprod]
  have hml : g.roots = Multiset.ofList L := (Multiset.coe_toList g.roots).symm
  conv_lhs => rw [hml]
  rw [Multiset.map_coe, Multiset.prod_coe, list_prod_eq_fin_prod_u2]
  refine Finset.prod_equiv (finCongr (by simp [hlen])) (by simp) fun i _ => ?_
  simp

/-- For every monic degree-n polynomial p over C, critPolyOfPoly n p = prod_i (X - C (p.eval (c i))). -/
lemma critPolyOfPoly_eq_prod_u2 {n : ℕ} (_hn : 2 ≤ n) {p : ℂ[X]}
    (_hm : p.Monic) (_hd : p.natDegree = n)
    {c : Fin (n - 1) → ℂ} (hg : monicDeriv n p = ∏ i : Fin (n - 1), (X - C (c i))) :
    critPolyOfPoly n p = ∏ i : Fin (n - 1), (X - C (p.eval (c i))) := by
  obtain ⟨N, hN⟩ := exists_perturbation_injective_u2 c
  let cseq : ℕ → Fin (n - 1) → ℂ := fun k i =>
    c i + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2)
  let gseq : ℕ → ℂ[X] := fun k => ∏ i : Fin (n - 1), (X - C (cseq k i))
  have htend_c : ∀ i : Fin (n - 1), Filter.Tendsto (fun k : ℕ => cseq k i) Filter.atTop (nhds (c i)) := by
    intro i
    have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [Nat.cast_add, Nat.cast_one] using h
    have h1 : Filter.Tendsto (fun k : ℕ => ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp h0
      simpa [Function.comp_def] using h
    simpa [cseq] using tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
  have heq_ev : ∀ k ≥ N,
      (aeval (companion_u2 (n - 1) (gseq k)) p).charpoly =
        ∏ i : Fin (n - 1), (X - C (p.eval (cseq k i))) := by
    intro k hk
    have hmon : (gseq k).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hdeg : (gseq k).natDegree = n - 1 := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp
    have hroot : ∀ i : Fin (n - 1), (gseq k).eval (cseq k i) = 0 := by
      intro i
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hV : IsUnit (vandermonde (cseq k)).det :=
      isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr (hN k hk))
    exact charpoly_aeval_companion_of_isUnit_vandermonde_u2 (cseq k) (gseq k) hmon hdeg hroot hV p
  apply Polynomial.ext
  intro r
  have hLHS : Filter.Tendsto (fun k => ((aeval (companion_u2 (n - 1) (gseq k)) p).charpoly).coeff r)
      Filter.atTop (nhds ((critPolyOfPoly n p).coeff r)) := by
    have hcont : Continuous (fun v : Fin (n - 1) → ℂ =>
        ((aeval (companion_u2 (n - 1) (∏ i : Fin (n - 1), (X - C (v i)))) p).charpoly).coeff r) := by
      refine (contDiff_charpoly_coeff_u2 (m := n - 1) ?_ r).continuous
      refine contDiff_aeval_entry_u2 ?_ (fun _ => contDiff_const) (fun _ => le_rfl)
      intro i j
      simp only [companion_u2, of_apply]
      split_ifs
      · refine (contDiff_coeff_prod_u2 Finset.univ (fun l _ s => ?_) i).neg
        simp_rw [coeff_sub, coeff_X, coeff_C]
        exact contDiff_const.sub
          (by split_ifs <;> [exact contDiff_apply ℂ ℂ l; exact contDiff_const])
      · exact contDiff_const
      · exact contDiff_const
    have htc : Filter.Tendsto cseq Filter.atTop (nhds c) := tendsto_pi_nhds.mpr htend_c
    have hlim := (hcont.tendsto c).comp htc
    have hval : ((aeval (companion_u2 (n - 1) (∏ i : Fin (n - 1), (X - C (c i)))) p).charpoly).coeff r =
        (critPolyOfPoly n p).coeff r := by
      unfold critPolyOfPoly
      rw [← hg]
    rwa [hval] at hlim
  have hRHS : Filter.Tendsto (fun k => (∏ i : Fin (n - 1), (X - C (p.eval (cseq k i)))).coeff r)
      Filter.atTop (nhds ((∏ i : Fin (n - 1), (X - C (p.eval (c i)))).coeff r)) := by
    have hp_cd_all : ∀ q : ℂ[X], ContDiff ℂ 2 (fun z : ℂ => q.eval z) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp_rw [eval_add]; exact ih₁.add ih₂
      | monomial k a => simp_rw [eval_monomial]; exact contDiff_const.mul (contDiff_id.pow k)
    have hcont : Continuous (fun v : Fin (n - 1) → ℂ =>
        (∏ i : Fin (n - 1), (X - C (p.eval (v i)))).coeff r) := by
      refine (contDiff_coeff_prod_u2 Finset.univ (fun l _ s => ?_) r).continuous
      simp_rw [coeff_sub, coeff_X, coeff_C]
      refine contDiff_const.sub ?_
      split_ifs
      · exact (hp_cd_all p).comp (contDiff_apply ℂ ℂ l)
      · exact contDiff_const
    exact (hcont.tendsto c).comp (tendsto_pi_nhds.mpr htend_c)
  have hLHS' : Filter.Tendsto (fun k => (∏ i : Fin (n - 1), (X - C (p.eval (cseq k i)))).coeff r)
      Filter.atTop (nhds ((critPolyOfPoly n p).coeff r)) := by
    refine hLHS.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    rw [heq_ev k hk]
  exact tendsto_nhds_unique hLHS' hRHS

/-- RHS polynomial of the critical-value PDE: -X^2 * C' + (m * X - C.coeff (m - 1)) * C. -/
noncomputable def critRHS (m : ℕ) (P : ℂ[X]) : ℂ[X] :=
  -(X ^ 2 * derivative P) + (C (m : ℂ) * X - C (P.coeff (m - 1))) * P

lemma prod_X_sub_C_coeff_sub_one_u2 {ι : Type*} (s : Finset ι) (v : ι → ℂ) (hs : 1 ≤ s.card) :
    (∏ i ∈ s, (X - C (v i))).coeff (s.card - 1) = -∑ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    simp only [Nat.add_sub_cancel]
    by_cases hs0 : s = ∅
    · subst hs0
      simp
    · have hs1 : 1 ≤ s.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hs0)
      have hmon : (∏ i ∈ s, (X - C (v i))).Monic :=
        monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
      have hdeg : (∏ i ∈ s, (X - C (v i))).natDegree = s.card := by
        rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
        simp
      rw [sub_mul, coeff_sub, coeff_C_mul]
      have hX : (X * ∏ i ∈ s, (X - C (v i))).coeff s.card =
          (∏ i ∈ s, (X - C (v i))).coeff (s.card - 1) := by
        conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega]
        rw [coeff_X_mul]
      have hc1 : (∏ i ∈ s, (X - C (v i))).coeff s.card = 1 := by
        rw [← hdeg]; exact hmon.coeff_natDegree
      rw [hX, ih hs1, hc1, mul_one]
      ring

lemma prod_dual_sq_eq_u2 {ι : Type*} (s : Finset ι) (v : ι → ℂ) :
    ∏ i ∈ s, (X - C (inl (v i) + inr ((v i) ^ 2))) =
      (∏ i ∈ s, (X - C (v i))).map (inlHom ℂ ℂ) +
      C (eps : DualNumber ℂ) *
        (-(X ^ 2 * derivative (∏ i ∈ s, (X - C (v i)))) +
          (C (s.card : ℂ) * X + C (∑ i ∈ s, v i)) * (∏ i ∈ s, (X - C (v i)))).map
            (inlHom ℂ ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha, ih]
    set P : ℂ[X] := ∏ i ∈ s, (X - C (v i))
    set S : ℂ := ∑ i ∈ s, v i
    set R : ℂ[X] := -(X ^ 2 * derivative P) + (C (s.card : ℂ) * X + C S) * P
    have hlin : X - C (inl (v a) + inr ((v a) ^ 2)) =
        (X - C (v a)).map (inlHom ℂ ℂ) -
          C (eps : DualNumber ℂ) * (C ((v a) ^ 2)).map (inlHom ℂ ℂ) := by
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, inlHom_apply, C_add, ← C_mul]
      have hinr : inr ((v a) ^ 2) = (eps : DualNumber ℂ) * inl ((v a) ^ 2) := by
        ext <;> simp
      rw [hinr]
      ring
    have heps2 : (C (eps : DualNumber ℂ)) * C (eps : DualNumber ℂ) = 0 := by
      rw [← C_mul]
      have : (eps : DualNumber ℂ) * eps = 0 := by ext <;> simp
      rw [this, map_zero]
    rw [hlin]
    set A : (DualNumber ℂ)[X] := (X - C (v a)).map (inlHom ℂ ℂ)
    set B : (DualNumber ℂ)[X] := (C ((v a) ^ 2)).map (inlHom ℂ ℂ)
    set E : (DualNumber ℂ)[X] := C (eps : DualNumber ℂ)
    set P' : (DualNumber ℂ)[X] := P.map (inlHom ℂ ℂ)
    set R' : (DualNumber ℂ)[X] := R.map (inlHom ℂ ℂ)
    have hexpand : (A - E * B) * (P' + E * R') =
        ((X - C (v a)) * P).map (inlHom ℂ ℂ) +
          E * ((X - C (v a)) * R - C ((v a) ^ 2) * P).map (inlHom ℂ ℂ) := by
      have h1 : (A - E * B) * (P' + E * R') = A * P' + E * (A * R' - B * P') - (E * E) * (B * R') := by
        rw [sub_mul, mul_add, mul_add, mul_sub]
        have h2 : E * B * (E * R') = (E * E) * (B * R') := by
          rw [mul_assoc, mul_left_comm B E, ← mul_assoc]
        have h3 : A * (E * R') = E * (A * R') := by rw [← mul_assoc, mul_comm A E, mul_assoc]
        have h4 : E * B * P' = E * (B * P') := by rw [mul_assoc]
        rw [h2, h3, h4]
        abel
      rw [h1, heps2, zero_mul, sub_zero]
      simp only [A, B, P', R', Polynomial.map_mul, Polynomial.map_sub]
    rw [hexpand]
    congr 2
    apply congr_arg (Polynomial.map (inlHom ℂ ℂ))
    have hderiv : derivative ((X - C (v a)) * P) = P + (X - C (v a)) * derivative P := by
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    rw [hderiv]
    simp only [R, Nat.cast_add, Nat.cast_one, map_add, map_one, map_pow]
    ring

/-- Dual-number algebraic identity at a polynomial with distinct critical points. -/
lemma dual_critPoly_eq_of_distinct_crit_u2 {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ)
    {c : Fin (n - 1) → ℂ} (hc_inj : Function.Injective c)
    (hg : monicDeriv n (polyOf a) = ∏ i : Fin (n - 1), (X - C (c i))) :
    let p := polyOf a
    let R := p ^ 2 % derivative p
    let pd : (DualNumber ℂ)[X] := p.map (inlHom ℂ ℂ) + C eps * R.map (inlHom ℂ ℂ)
    let gd : (DualNumber ℂ)[X] :=
      (monicDeriv n p).map (inlHom ℂ ℂ) + C eps * (monicDeriv n R).map (inlHom ℂ ℂ)
    ∀ k : ℕ, (((aeval (companion_u2 (n - 1) gd) pd).charpoly).coeff k).snd =
      (critRHS (n - 1) (critPoly a)).coeff k := by
  intro p R pd gd k
  set g := monicDeriv n p
  have hg_mon : g.Monic := monic_monicDeriv_u2 hn (monic_polyOf_u2 hn a) (natDegree_polyOf_u2 hn a)
  have hg_deg : g.natDegree = n - 1 := natDegree_monicDeriv_u2 hn (monic_polyOf_u2 hn a) (natDegree_polyOf_u2 hn a)
  have hR_eq : R = p ^ 2 %ₘ g := by
    dsimp only [R, g, p]
    rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff_u2 hn (monic_polyOf_u2 hn a) (natDegree_polyOf_u2 hn a)]
  have hR_deg : R.natDegree < n - 1 := by
    rw [hR_eq]
    by_cases hrem : p ^ 2 %ₘ g = 0
    · rw [hrem, natDegree_zero]; omega
    · have hlt : (p ^ 2 %ₘ g).degree < g.degree := degree_modByMonic_lt (p ^ 2) hg_mon
      rw [← hg_deg]
      exact (natDegree_lt_iff_degree_lt hrem).mpr (by rwa [← degree_eq_natDegree hg_mon.ne_zero])
  have hgd_deg_R : (monicDeriv n R).natDegree < n - 1 := by
    have h1 : (monicDeriv n R).natDegree ≤ (derivative R).natDegree := by
      rw [monicDeriv]; exact natDegree_C_mul_le _ _
    have h2 : (derivative R).natDegree ≤ R.natDegree - 1 := natDegree_derivative_le R
    omega
  have hinj : Function.Injective (inlHom ℂ ℂ) := TrivSqZeroExt.inl_injective
  have hgd_mon : gd.Monic := by
    have hgm : (g.map (inlHom ℂ ℂ)).natDegree = n - 1 := by
      rw [natDegree_map_eq_of_injective hinj _, hg_deg]
    have hlt : (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree <
        (g.map (inlHom ℂ ℂ)).natDegree := by
      rw [hgm]
      calc (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree
          ≤ ((monicDeriv n R).map (inlHom ℂ ℂ)).natDegree := natDegree_C_mul_le _ _
        _ = (monicDeriv n R).natDegree := natDegree_map_eq_of_injective hinj _
        _ < n - 1 := hgd_deg_R
    exact (hg_mon.map (inlHom ℂ ℂ)).add_of_left (degree_lt_degree hlt)
  have hgd_deg : gd.natDegree = n - 1 := by
    have hgm : (g.map (inlHom ℂ ℂ)).natDegree = n - 1 := by
      rw [natDegree_map_eq_of_injective hinj _, hg_deg]
    have hlt : (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree <
        (g.map (inlHom ℂ ℂ)).natDegree := by
      rw [hgm]
      calc (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree
          ≤ ((monicDeriv n R).map (inlHom ℂ ℂ)).natDegree := natDegree_C_mul_le _ _
        _ = (monicDeriv n R).natDegree := natDegree_map_eq_of_injective hinj _
        _ < n - 1 := hgd_deg_R
    dsimp only [gd]
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hgm]
  have hg_root : ∀ i : Fin (n - 1), g.eval (c i) = 0 := by
    intro i; rw [show g = ∏ j : Fin (n - 1), (X - C (c j)) from hg, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hg_deriv_ne : ∀ i : Fin (n - 1), g.derivative.eval (c i) ≠ 0 := by
    intro i
    rw [show g = ∏ j : Fin (n - 1), (X - C (c j)) from hg, derivative_prod_finset, eval_finsetSum]
    rw [Finset.sum_eq_single i]
    · simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod]
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (fun h => hji (hc_inj h.symm))
    · intro j _ hji
      rw [eval_mul, eval_prod]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have hz : ∏ l ∈ Finset.univ.erase j, (X - C (c l)).eval (c i) = 0 :=
        Finset.prod_eq_zero hi_mem (by simp)
      rw [hz, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  let δ : Fin (n - 1) → ℂ := fun i => -((monicDeriv n R).eval (c i) / g.derivative.eval (c i))
  let cd : Fin (n - 1) → DualNumber ℂ := fun i => inl (c i) + inr (δ i)
  have hgd_root : ∀ i : Fin (n - 1), gd.eval (cd i) = 0 := by
    intro i
    dsimp only [gd, cd]
    rw [eval_add, eval_map_inl_add_inr_u2, eval_eps_mul_map_inl_u2, hg_root i]
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, δ, snd_zero]
      rw [neg_mul, div_mul_cancel₀ _ (hg_deriv_ne i), neg_add_cancel]
  have hV_unit : IsUnit (vandermonde cd).det := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have hfst : fst (vandermonde cd).det = (vandermonde c).det := by
      have hmap : (vandermonde cd).map (TrivSqZeroExt.fstHom ℂ ℂ ℂ) = vandermonde c := by
        ext i j
        simp only [Matrix.map_apply, vandermonde_apply, map_pow, fstHom_apply, cd,
          fst_add, fst_inl, fst_inr, add_zero]
      rw [← hmap]
      exact AlgHom.map_det (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (vandermonde cd)
    rw [hfst]
    exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hc_inj)
  have hchar := charpoly_aeval_companion_of_isUnit_vandermonde_u2 cd gd hgd_mon hgd_deg hgd_root hV_unit pd
  have hp_eval : ∀ i : Fin (n - 1), pd.eval (cd i) = inl (p.eval (c i)) + inr ((p.eval (c i)) ^ 2) := by
    intro i
    dsimp only [pd, cd]
    rw [eval_add, eval_map_inl_add_inr_u2, eval_eps_mul_map_inl_u2]
    have hp'_zero : p.derivative.eval (c i) = 0 := by
      have h1 := hg_root i
      dsimp only [g, monicDeriv] at h1
      rw [eval_mul, eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    have hR_eval : R.eval (c i) = (p.eval (c i)) ^ 2 := by
      have hdiv := modByMonic_add_div (p ^ 2) g
      have he := congr_arg (eval (c i)) hdiv
      rw [eval_add, eval_mul, hg_root i, zero_mul, add_zero, eval_pow] at he
      rw [hR_eq, he]
    rw [hp'_zero, mul_zero, hR_eval]
    ext <;> simp
  simp_rw [hp_eval] at hchar
  rw [hchar, prod_dual_sq_eq_u2]
  have hcp : critPoly a = ∏ i : Fin (n - 1), (X - C (p.eval (c i))) :=
    critPolyOfPoly_eq_prod_u2 hn (monic_polyOf_u2 hn a) (natDegree_polyOf_u2 hn a) hg
  rw [hcp]
  have hcoeff_m1 : (∏ i : Fin (n - 1), (X - C (p.eval (c i)))).coeff (n - 1 - 1) =
      -∑ i : Fin (n - 1), p.eval (c i) := by
    have := prod_X_sub_C_coeff_sub_one_u2 Finset.univ (fun i : Fin (n - 1) => p.eval (c i)) (by simp; omega)
    simpa using this
  rw [coeff_add, coeff_map, coeff_C_mul, coeff_map]
  simp only [inlHom_apply, snd_add, snd_inl, zero_add, DualNumber.snd_mul, fst_eps, snd_eps,
    zero_mul, one_mul, fst_inl, Finset.card_univ, Fintype.card_fin]
  simp only [critRHS, hcoeff_m1, map_neg, sub_neg_eq_add]

/-- Extend the fderiv identity to all centered monic polynomials by density. -/
lemma fderiv_critPoly_remCoeffs_u2 {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (k : ℕ) :
    fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) a (remCoeffs a) =
      (critRHS (n - 1) (critPoly a)).coeff k := by
  obtain ⟨c, hc⟩ := exists_roots_prod_of_monic_u2
    (monic_monicDeriv_u2 hn (monic_polyOf_u2 hn a) (natDegree_polyOf_u2 hn a))
    (natDegree_monicDeriv_u2 hn (monic_polyOf_u2 hn a) (natDegree_polyOf_u2 hn a))
  obtain ⟨N, hN⟩ := exists_perturbation_injective_u2 c
  let cseq : ℕ → Fin (n - 1) → ℂ := fun j i =>
    c i + ((1 / ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2)
  let gseq : ℕ → ℂ[X] := fun j => ∏ i : Fin (n - 1), (X - C (cseq j i))
  let aseq : ℕ → Fin (n - 1) → ℂ := fun j r =>
    if (r : ℕ) = 0 then a ⟨0, by omega⟩
    else (n : ℂ) / ((r : ℕ) : ℂ) * (gseq j).coeff ((r : ℕ) - 1)
  have hsum_zero : ∑ i : Fin (n - 1), ((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_nat : (∑ i : Fin (n - 1), (i : ℂ)) = ((n - 1 : ℕ) : ℂ) * ((n - 1 - 1 : ℕ) : ℂ) / 2 := by
      have h := Finset.sum_range_id (n - 1)
      have h2 : 2 * (∑ i ∈ Finset.range (n - 1), i) = (n - 1) * (n - 1 - 1) := by
        rw [h, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd]
      have h3 : (2 : ℂ) * (∑ i : Fin (n - 1), (i : ℂ)) = ((n - 1 : ℕ) : ℂ) * ((n - 1 - 1 : ℕ) : ℂ) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℂ))]
        have h2c : ((2 * ∑ i ∈ Finset.range (n - 1), i : ℕ) : ℂ) = (((n - 1) * (n - 1 - 1) : ℕ) : ℂ) :=
          congr_arg Nat.cast h2
        push_cast at h2c
        exact h2c
      linear_combination h3 / 2
    rw [hsum_nat]
    ring
  have hsum_c : ∑ i : Fin (n - 1), c i = 0 := by
    have h1 := prod_X_sub_C_coeff_sub_one_u2 Finset.univ c (by simp; omega)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    rw [← hc, coeff_monicDeriv_u2, Nat.sub_add_cancel (by omega : 1 ≤ n - 1)] at h1
    have h2 : (polyOf a).coeff (n - 1) = 0 := coeff_sub_one_polyOf_u2 hn a
    rw [h2, zero_mul, mul_zero] at h1
    exact neg_eq_zero.mp h1.symm
  have hgseq_m1 : ∀ j, (gseq j).coeff (n - 1 - 1) = 0 := by
    intro j
    have h1 := prod_X_sub_C_coeff_sub_one_u2 Finset.univ (cseq j) (by simp; omega)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]
    have hsum : ∑ i : Fin (n - 1), cseq j i = 0 := by
      simp only [cseq, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_c, hsum_zero, mul_zero, add_zero]
    rw [hsum, neg_zero]
  have hmd_aseq : ∀ j, monicDeriv n (polyOf (aseq j)) = gseq j := by
    intro j
    have hg_mon : (gseq j).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hg_deg : (gseq j).natDegree = n - 1 := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp
    apply Polynomial.ext
    intro r
    rw [coeff_monicDeriv_u2, coeff_polyOf_u2 hn]
    by_cases hr : r + 1 = n
    · have hrm : r = n - 1 := by omega
      subst hrm
      have h1 : (n - 1 + 1 : ℕ) = n := by omega
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [h1, ite_true, one_mul, inv_mul_cancel₀ hn0]
      rw [← hg_deg, hg_mon.coeff_natDegree]
    · by_cases hr1 : r + 1 < n - 1
      · simp only [hr, hr1, dite_true, ite_false, aseq]
        have hne0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
        simp only [hne0, ite_false, Nat.add_sub_cancel]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hr0 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne0
        field_simp
      · by_cases hrm1 : r = n - 1 - 1
        · subst hrm1
          simp only [hr, hr1, dite_false, ite_false, zero_mul, mul_zero]
          exact (hgseq_m1 j).symm
        · have hgt : (gseq j).natDegree < r := by omega
          simp only [hr, hr1, dite_false, ite_false, zero_mul, mul_zero]
          exact (coeff_eq_zero_of_natDegree_lt hgt).symm
  have htend_c : ∀ i : Fin (n - 1), Filter.Tendsto (fun j : ℕ => cseq j i) Filter.atTop (nhds (c i)) := by
    intro i
    have h0 : Filter.Tendsto (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [Nat.cast_add, Nat.cast_one] using h
    have h1 : Filter.Tendsto (fun j : ℕ => ((1 / ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp h0
      simpa [Function.comp_def] using h
    simpa [cseq] using tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
  have htend_g : ∀ r : ℕ, Filter.Tendsto (fun j : ℕ => (gseq j).coeff r) Filter.atTop
      (nhds ((monicDeriv n (polyOf a)).coeff r)) := by
    intro r
    have hcont : Continuous (fun v : Fin (n - 1) → ℂ => (∏ i : Fin (n - 1), (X - C (v i))).coeff r) := by
      refine (contDiff_coeff_prod_u2 Finset.univ (fun l _ s => ?_) r).continuous
      simp_rw [coeff_sub, coeff_X, coeff_C]
      exact contDiff_const.sub
        (by split_ifs <;> [exact contDiff_apply ℂ ℂ l; exact contDiff_const])
    have hlim := (hcont.tendsto c).comp (tendsto_pi_nhds.mpr htend_c)
    rwa [← hc] at hlim
  have htend_a : Filter.Tendsto aseq Filter.atTop (nhds a) := by
    rw [tendsto_pi_nhds]
    intro r
    by_cases hr0 : (r : ℕ) = 0
    · have hr' : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hr']
      simp only [aseq, ite_true]
      exact tendsto_const_nhds
    · simp only [aseq, hr0, ite_false]
      have hlim := (tendsto_const_nhds (x := (n : ℂ) / ((r : ℕ) : ℂ))).mul (htend_g ((r : ℕ) - 1))
      have hval : (n : ℂ) / ((r : ℕ) : ℂ) * (monicDeriv n (polyOf a)).coeff ((r : ℕ) - 1) = a r := by
        rw [coeff_monicDeriv_u2, Nat.sub_add_cancel (by omega : 1 ≤ (r : ℕ)), coeff_polyOf_u2 hn]
        have h1 : (r : ℕ) ≠ n := by omega
        simp only [h1, ite_false, r.isLt, dite_true, Fin.eta]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hr0' : ((r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
        field_simp
      rwa [hval] at hlim
  have hLHS_eq : ∀ b : Fin (n - 1) → ℂ,
      let pb := polyOf b
      let Rb := pb ^ 2 % derivative pb
      let pbd : (DualNumber ℂ)[X] := pb.map (inlHom ℂ ℂ) + C eps * Rb.map (inlHom ℂ ℂ)
      let gbd : (DualNumber ℂ)[X] :=
        (monicDeriv n pb).map (inlHom ℂ ℂ) + C eps * (monicDeriv n Rb).map (inlHom ℂ ℂ)
      (((aeval (companion_u2 (n - 1) gbd) pbd).charpoly).coeff k).snd =
        fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b (remCoeffs b) := by
    intro b pb Rb pbd gbd
    have hinj : Function.Injective (inlHom ℂ ℂ) := TrivSqZeroExt.inl_injective
    have hR_deg : Rb.natDegree < n - 1 := by
      have hR_eq : Rb = pb ^ 2 %ₘ monicDeriv n pb := by
        dsimp only [Rb, pb]
        rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff_u2 hn (monic_polyOf_u2 hn b) (natDegree_polyOf_u2 hn b)]
      rw [hR_eq]
      by_cases hrem : pb ^ 2 %ₘ monicDeriv n pb = 0
      · rw [hrem, natDegree_zero]; omega
      · have hmon := monic_monicDeriv_u2 hn (monic_polyOf_u2 hn b) (natDegree_polyOf_u2 hn b)
        have hdeg := natDegree_monicDeriv_u2 hn (monic_polyOf_u2 hn b) (natDegree_polyOf_u2 hn b)
        have hlt : (pb ^ 2 %ₘ monicDeriv n pb).degree < (monicDeriv n pb).degree :=
          degree_modByMonic_lt (pb ^ 2) hmon
        rw [← hdeg]
        exact (natDegree_lt_iff_degree_lt hrem).mpr (by rwa [← degree_eq_natDegree hmon.ne_zero])
    have hRb_eq : ∀ r : ℕ, Rb.coeff r = if h : r < n - 1 then remCoeffs b ⟨r, h⟩ else 0 := by
      intro r
      split_ifs with h
      · rfl
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hlift_p : ∀ r : ℕ,
        IsDualLift_u2 (fun t : ℝ => (polyOf (b + (t : ℂ) • remCoeffs b)).coeff r) (pbd.coeff r) := by
      intro r
      dsimp only [pbd, pb]
      rw [coeff_add, coeff_map, coeff_C_mul, coeff_map, inlHom_apply, hRb_eq, coeff_polyOf_u2 hn]
      simp_rw [coeff_polyOf_u2 hn]
      by_cases h1 : r = n
      · have h2' : ¬ n < n - 1 := by omega
        simp only [h1, ite_true, h2', dite_false, map_zero, mul_zero, add_zero]
        exact isDualLift_const_u2 1
      · by_cases h2 : r < n - 1
        · simp only [h1, ite_false, h2, dite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            inlHom_apply]
          have heq : inl (b ⟨r, h2⟩) + eps * inl (remCoeffs b ⟨r, h2⟩) =
              inl (b ⟨r, h2⟩) + inr (remCoeffs b ⟨r, h2⟩) := by
            ext <;> simp
          rw [heq]
          exact isDualLift_affine_u2 (b ⟨r, h2⟩) (remCoeffs b ⟨r, h2⟩)
        · simp only [h1, ite_false, h2, dite_false, map_zero, mul_zero, add_zero]
          exact isDualLift_const_u2 0
    have hlift_comp : ∀ i j : Fin (n - 1),
        IsDualLift_u2 (fun t : ℝ => companion_u2 (n - 1) (monicDeriv n (polyOf (b + (t : ℂ) • remCoeffs b))) i j)
          (companion_u2 (n - 1) gbd i j) := by
      intro i j
      simp only [companion_u2, of_apply]
      split_ifs
      · refine isDualLift_neg_u2 ?_
        dsimp only [gbd, pb]
        rw [coeff_add, coeff_map, coeff_C_mul, coeff_map]
        simp_rw [coeff_monicDeriv_u2]
        have hmul := isDualLift_mul_u2 (isDualLift_const_u2 (n : ℂ)⁻¹)
          (isDualLift_mul_u2 (hlift_p ((i : ℕ) + 1)) (isDualLift_const_u2 (((i : ℕ) + 1 : ℕ) : ℂ)))
        have heq : inl (n : ℂ)⁻¹ * (pbd.coeff ((i : ℕ) + 1) * inl (((i : ℕ) + 1 : ℕ) : ℂ)) =
            inlHom ℂ ℂ ((n : ℂ)⁻¹ * ((polyOf b).coeff ((i : ℕ) + 1) * (((i : ℕ) + 1 : ℕ) : ℂ))) +
            eps * inlHom ℂ ℂ ((n : ℂ)⁻¹ * (Rb.coeff ((i : ℕ) + 1) * (((i : ℕ) + 1 : ℕ) : ℂ))) := by
          dsimp only [pbd, pb]
          rw [coeff_add, coeff_map, coeff_C_mul, coeff_map]
          ext <;> simp [inlHom_apply]
        rwa [heq] at hmul
      · exact isDualLift_const_u2 1
      · exact isDualLift_const_u2 0
    have hpbd_deg : pbd.natDegree ≤ n := by
      calc pbd.natDegree
          ≤ max (pb.map (inlHom ℂ ℂ)).natDegree
              (C (eps : DualNumber ℂ) * Rb.map (inlHom ℂ ℂ)).natDegree := natDegree_add_le _ _
        _ ≤ n := by
            apply max_le
            · rw [natDegree_map_eq_of_injective hinj _, natDegree_polyOf_u2 hn b]
            · calc (C (eps : DualNumber ℂ) * Rb.map (inlHom ℂ ℂ)).natDegree
                  ≤ (Rb.map (inlHom ℂ ℂ)).natDegree := natDegree_C_mul_le _ _
                _ = Rb.natDegree := natDegree_map_eq_of_injective hinj _
                _ ≤ n := by omega
    have hlift_cp := isDualLift_charpoly_u2
      (isDualLift_aeval_u2 hlift_comp hlift_p (fun t => le_of_eq (natDegree_polyOf_u2 hn _)) hpbd_deg) k
    have hderiv_line : HasDerivAt (fun t : ℝ => (critPoly (b + (t : ℂ) • remCoeffs b)).coeff k)
        (((aeval (companion_u2 (n - 1) gbd) pbd).charpoly).coeff k).snd 0 := hlift_cp.2
    have hfderiv : HasDerivAt (fun t : ℝ => (critPoly (b + (t : ℂ) • remCoeffs b)).coeff k)
        (fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b (remCoeffs b)) 0 := by
      have hfd := ((differentiable_critPoly_coeff_u2 hn k b).hasFDerivAt).restrictScalars ℝ
      have hline : HasDerivAt (fun t : ℝ => b + (t : ℂ) • remCoeffs b) (remCoeffs b) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) • remCoeffs b) ((1 : ℂ) • remCoeffs b) 0 :=
          h1.smul_const (remCoeffs b)
        simpa [one_smul] using h2.const_add b
      have hb0 : b + ((0 : ℝ) : ℂ) • remCoeffs b = b := by simp
      rw [← hb0] at hfd
      have hcomp := hfd.comp_hasDerivAt 0 hline
      rw [hb0] at hcomp
      exact hcomp
    exact hderiv_line.unique hfderiv
  have hcont_LHS : Continuous (fun b : Fin (n - 1) → ℂ =>
      fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b (remCoeffs b)) := by
    have hdiff_cp : ContDiff ℂ 2 (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) :=
      contDiff_critPoly_coeff_u2 hn k
    have hcont_fd : Continuous (fun b : Fin (n - 1) → ℂ =>
        fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b) :=
      hdiff_cp.continuous_fderiv (by simp)
    exact Continuous.clm_apply hcont_fd (differentiable_remCoeffs_u2 hn).continuous
  have hcont_RHS : Continuous (fun b : Fin (n - 1) → ℂ => (critRHS (n - 1) (critPoly b)).coeff k) := by
    have h1 : ∀ r, Continuous (fun b : Fin (n - 1) → ℂ => (critPoly b).coeff r) :=
      fun r => (differentiable_critPoly_coeff_u2 hn r).continuous
    have hRHS_eq : (fun b : Fin (n - 1) → ℂ => (critRHS (n - 1) (critPoly b)).coeff k) =
        fun b =>
          -((X ^ 2 * derivative (critPoly b)).coeff k) +
          ((C ((n - 1 : ℕ) : ℂ) * X - C ((critPoly b).coeff (n - 1 - 1))) * critPoly b).coeff k := by
      ext b; simp [critRHS]
    rw [hRHS_eq]
    have hder : ∀ r, Continuous (fun b : Fin (n - 1) → ℂ => (derivative (critPoly b)).coeff r) := by
      intro r; simp_rw [coeff_derivative]; exact (h1 (r + 1)).mul continuous_const
    have hmul : ∀ {p q : (Fin (n - 1) → ℂ) → ℂ[X]},
        (∀ r, Continuous (fun b => (p b).coeff r)) →
        (∀ r, Continuous (fun b => (q b).coeff r)) →
        ∀ r, Continuous (fun b => (p b * q b).coeff r) := by
      intro p q hp hq r
      simp_rw [coeff_mul]
      exact continuous_finsetSum _ fun ij _ => (hp ij.1).mul (hq ij.2)
    refine (hmul (fun _ => continuous_const) hder k).neg.add (hmul (fun r => ?_) h1 k)
    simp_rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    exact continuous_const.sub (by split_ifs <;> [exact h1 (n - 1 - 1); exact continuous_const])
  have hLimL := (hcont_LHS.tendsto a).comp htend_a
  have hLimR := (hcont_RHS.tendsto a).comp htend_a
  have hLimL' : Filter.Tendsto (fun j => (critRHS (n - 1) (critPoly (aseq j))).coeff k)
      Filter.atTop (nhds (fderiv ℂ (fun x => (critPoly x).coeff k) a (remCoeffs a))) := by
    refine hLimL.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with j hj
    dsimp only [Function.comp_def]
    rw [← hLHS_eq (aseq j)]
    exact dual_critPoly_eq_of_distinct_crit_u2 hn (aseq j) (hN j hj) (hmd_aseq j) k
  exact tendsto_nhds_unique hLimL' hLimR

/-- Along any curve solving γ' = i * τ * remCoeffs(γ), critPoly(γ) solves the critical-value PDE. -/
lemma hasDerivWithinAt_critPoly_of_ode_u2 {n : ℕ} (hn : 2 ≤ n) (τ : ℝ)
    {γ : ℝ → Fin (n - 1) → ℂ} {S : Set ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (fun j => Complex.I * (τ : ℂ) * remCoeffs (γ s) j) S s) (k : ℕ) :
    HasDerivWithinAt (fun t => (critPoly (γ t)).coeff k)
      (Complex.I * (τ : ℂ) * (critRHS (n - 1) (critPoly (γ s))).coeff k) S s := by
  have hfd := ((differentiable_critPoly_coeff_u2 hn k (γ s)).hasFDerivAt).restrictScalars ℝ
  have hcomp := hfd.comp_hasDerivWithinAt s hγ
  have hval : (fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) (γ s)).restrictScalars ℝ
      (fun j => Complex.I * (τ : ℂ) * remCoeffs (γ s) j) =
      Complex.I * (τ : ℂ) * (critRHS (n - 1) (critPoly (γ s))).coeff k := by
    change fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) (γ s)
      ((Complex.I * (τ : ℂ)) • remCoeffs (γ s)) = _
    rw [map_smul, smul_eq_mul, fderiv_critPoly_remCoeffs_u2 hn (γ s) k]
  rw [hval] at hcomp
  exact hcomp

end CriticalPolyAndDualIdentity

section CriticalCompactness

lemma rootMultiplicity_derivative_of_pos_u2 {p : ℂ[X]} (hp : p ≠ 0) {ξ : ℂ}
    (hpos : 1 ≤ p.rootMultiplicity ξ) :
    p.derivative.rootMultiplicity ξ = p.rootMultiplicity ξ - 1 := by
  set k := p.rootMultiplicity ξ
  obtain ⟨q, hq_eq, hq_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp ξ
  have hq_eval : q.eval ξ ≠ 0 := by
    intro h
    exact hq_ndvd (dvd_iff_isRoot.mpr h)
  have hp' : p.derivative = (X - C ξ) ^ (k - 1) * (C (k : ℂ) * q + (X - C ξ) * q.derivative) := by
    rw [hq_eq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one]
    have hpow : (X - C ξ) ^ k = (X - C ξ) ^ (k - 1) * (X - C ξ) := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    conv_lhs => rw [hpow]
    ring
  have hfac_eval : (C (k : ℂ) * q + (X - C ξ) * q.derivative).eval ξ ≠ 0 := by
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hq_eval
  have hfac_ne : C (k : ℂ) * q + (X - C ξ) * q.derivative ≠ 0 := by
    intro h; rw [h, eval_zero] at hfac_eval; exact hfac_eval rfl
  rw [hp', rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero ξ)) hfac_ne),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hfac_eval), add_zero]

/-- Step 1 of lem:critical-compactness: centered monic with all critical values 0 equals X^n. -/
lemma centered_monic_eq_X_pow_of_critVal_zero_u2 {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0)
    (hcv : ∀ c : ℂ, p.derivative.IsRoot c → p.eval c = 0) :
    p = X ^ n := by
  have hp_ne : p ≠ 0 := hm.ne_zero
  have hp'_deg : p.derivative.natDegree = n - 1 := natDegree_derivative_of_monic_u2 hn hm hd
  have hp'_ne : p.derivative ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hp'_deg; omega
  have hsp : p.Splits := IsAlgClosed.splits p
  have hsp' : p.derivative.Splits := IsAlgClosed.splits p.derivative
  let S : Finset ℂ := p.roots.toFinset
  have hsum_p : ∑ ξ ∈ S, p.rootMultiplicity ξ = n := by
    have h1 : ∑ ξ ∈ S, Multiset.count ξ p.roots = p.roots.card :=
      Multiset.toFinset_sum_count_eq p.roots
    simp_rw [count_roots] at h1
    rw [h1, ← hd]
    exact hsp.natDegree_eq_card_roots.symm
  have hsub : p.derivative.roots.toFinset ⊆ S := by
    intro c hc'
    rw [Multiset.mem_toFinset, mem_roots hp'_ne] at hc'
    rw [Multiset.mem_toFinset, mem_roots hp_ne]
    exact hcv c hc'
  have hsum_p' : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ = n - 1 := by
    have h1 : ∑ ξ ∈ p.derivative.roots.toFinset, p.derivative.rootMultiplicity ξ = n - 1 := by
      have h0 : ∑ ξ ∈ p.derivative.roots.toFinset, Multiset.count ξ p.derivative.roots =
          p.derivative.roots.card := Multiset.toFinset_sum_count_eq p.derivative.roots
      simp_rw [count_roots] at h0
      rw [h0, ← hp'_deg]
      exact hsp'.natDegree_eq_card_roots.symm
    rw [← h1]
    apply (Finset.sum_subset hsub _).symm
    intro ξ _ hnot
    rw [Multiset.mem_toFinset, mem_roots hp'_ne] at hnot
    exact rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hnot)
  have hpos_S : ∀ ξ ∈ S, 1 ≤ p.rootMultiplicity ξ := by
    intro ξ hξ
    rw [Multiset.mem_toFinset, mem_roots hp_ne] at hξ
    exact Nat.pos_of_ne_zero (fun h => hp_ne (rootMultiplicity_eq_zero_iff.mp h hξ))
  have hsum_sub : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ + S.card = ∑ ξ ∈ S, p.rootMultiplicity ξ := by
    have hcongr : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ = ∑ ξ ∈ S, (p.rootMultiplicity ξ - 1) :=
      Finset.sum_congr rfl fun ξ hξ => rootMultiplicity_derivative_of_pos_u2 hp_ne (hpos_S ξ hξ)
    rw [hcongr]
    have hadd : ∑ ξ ∈ S, ((p.rootMultiplicity ξ - 1) + 1) = ∑ ξ ∈ S, p.rootMultiplicity ξ :=
      Finset.sum_congr rfl fun ξ hξ => Nat.sub_add_cancel (hpos_S ξ hξ)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hadd
    exact hadd
  rw [hsum_p', hsum_p] at hsum_sub
  have hScard : S.card = 1 := by omega
  obtain ⟨ξ, hS⟩ := Finset.card_eq_one.mp hScard
  have hmult : p.rootMultiplicity ξ = n := by
    rw [hS, Finset.sum_singleton] at hsum_p
    exact hsum_p
  have hroots : p.roots = Multiset.replicate n ξ := by
    ext z
    rw [count_roots, Multiset.count_replicate]
    by_cases hz : z = ξ
    · subst hz; simp [hmult]
    · have hnot : z ∉ S := by rw [hS, Finset.mem_singleton]; exact hz
      rw [Multiset.mem_toFinset, mem_roots hp_ne] at hnot
      simp [Ne.symm hz, rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hnot)]
  have hpeq : p = (X - C ξ) ^ n := by
    rw [hsp.eq_prod_roots_of_monic hm, hroots, Multiset.map_replicate, Multiset.prod_replicate]
  have hcoeff : ((X - C ξ) ^ n).coeff (n - 1) = -(n : ℂ) * ξ := by
    have h1 := prod_X_sub_C_coeff_sub_one_u2 (Finset.univ : Finset (Fin n)) (fun _ => ξ) (by simp; omega)
    simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [h1]
    ring
  rw [hpeq, hcoeff] at hc
  have hξ0 : ξ = 0 := by
    have hne : -(n : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hc).resolve_left hne
  rw [hpeq, hξ0, map_zero, sub_zero]

/-- Step 2 of lem:critical-compactness: uniform coefficient bound from critical-value bound. -/
lemma exists_coeff_bound_of_critVal_bound_u2 {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : Fin (n - 1) → ℂ,
      (∀ c : ℂ, (polyOf a).derivative.IsRoot c → ‖(polyOf a).eval c‖ ≤ M) → ‖a‖ ≤ R := by
  by_contra hcontra
  push Not at hcontra
  have hseq : ∀ k : ℕ, ∃ a : Fin (n - 1) → ℂ,
      (∀ c : ℂ, (polyOf a).derivative.IsRoot c → ‖(polyOf a).eval c‖ ≤ M) ∧
      ((k + 1 : ℕ) : ℝ) ^ n < ‖a‖ := by
    intro k
    exact hcontra (((k + 1 : ℕ) : ℝ) ^ n) (by positivity)
  choose aseq ha_cv ha_norm using hseq
  have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Kseq : ℕ → ℝ := fun k =>
    Finset.univ.sup' hne (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
  have hK_gt : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) < Kseq k := by
    intro k
    have hex : ∃ j : Fin (n - 1), ((k + 1 : ℕ) : ℝ) ^ n < ‖aseq k j‖ := by
      by_contra hall
      push Not at hall
      have hle : ‖aseq k‖ ≤ ((k + 1 : ℕ) : ℝ) ^ n :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr hall
      linarith [ha_norm k]
    obtain ⟨j, hj⟩ := hex
    have hj_le : ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ Kseq k :=
      Finset.le_sup' (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
        (Finset.mem_univ j)
    have hpos_k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ)) ≤ ((k + 1 : ℕ) : ℝ) ^ n :=
      pow_le_pow_right₀ hpos_k (Nat.sub_le n j)
    have hlt_j : ((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ)) < ‖aseq k j‖ := lt_of_le_of_lt hpow_le hj
    have hexp_pos : (0 : ℝ) < 1 / ((n - (j : ℕ) : ℕ) : ℝ) := by
      have : 0 < n - (j : ℕ) := by omega
      positivity
    have hpow_lt : (((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ))) ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) <
        ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) :=
      Real.rpow_lt_rpow (by positivity) hlt_j hexp_pos
    have hsimp : (((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ))) ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) =
        ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hne0 : ((n - (j : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_one_div_cancel hne0, Real.rpow_one]
    rw [hsimp] at hpow_lt
    exact lt_of_lt_of_le hpow_lt hj_le
  have hK_pos : ∀ k : ℕ, 0 < Kseq k := fun k => lt_trans (by positivity) (hK_gt k)
  let bseq : ℕ → Fin (n - 1) → ℂ := fun k j =>
    (((Kseq k ^ (n - (j : ℕ)))⁻¹ : ℝ) : ℂ) * aseq k j
  have hb_sphere : ∀ k : ℕ, bseq k ∈ Metric.sphere (0 : Fin (n - 1) → ℂ) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      simp only [bseq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (pow_pos (hK_pos k) _))]
      have hj_le : ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ Kseq k :=
        Finset.le_sup' (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
          (Finset.mem_univ j)
      have hpow : ‖aseq k j‖ ≤ Kseq k ^ (n - (j : ℕ)) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hj_le
          (Nat.cast_nonneg (n - (j : ℕ)))
        rw [← Real.rpow_mul (norm_nonneg _), Real.rpow_natCast] at h1
        have hne0 : ((n - (j : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rwa [one_div_mul_cancel hne0, Real.rpow_one] at h1
      rw [inv_mul_le_iff₀ (pow_pos (hK_pos k) _), mul_one]
      exact hpow
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne
        (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
      have hnorm_j0 : ‖bseq k j₀‖ = 1 := by
        simp only [bseq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (pow_pos (hK_pos k) _))]
        have hpow : ‖aseq k j₀‖ = Kseq k ^ (n - (j₀ : ℕ)) := by
          have h1 : (‖aseq k j₀‖ ^ (1 / ((n - (j₀ : ℕ) : ℕ) : ℝ))) ^ ((n - (j₀ : ℕ) : ℕ) : ℝ) =
              Kseq k ^ ((n - (j₀ : ℕ) : ℕ) : ℝ) := by rw [← hj₀]
          rw [← Real.rpow_mul (norm_nonneg _), Real.rpow_natCast] at h1
          have hne0 : ((n - (j₀ : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rwa [one_div_mul_cancel hne0, Real.rpow_one] at h1
        rw [hpow, inv_mul_cancel₀ (ne_of_gt (pow_pos (hK_pos k) _))]
      rw [← hnorm_j0]
      exact norm_le_pi_norm (bseq k) j₀
  obtain ⟨b, hb_mem, φ, hφ_mono, hφ_tend⟩ := (isCompact_sphere (0 : Fin (n - 1) → ℂ) 1).tendsto_subseq hb_sphere
  -- Critical values of polyOf (bseq k) are bounded by (Kseq k)⁻¹ ^ n * M
  have hb_cv : ∀ k : ℕ, ∀ c : ℂ, (polyOf (bseq k)).derivative.IsRoot c →
      ‖(polyOf (bseq k)).eval c‖ ≤ (Kseq k ^ n)⁻¹ * M := by
    intro k c hc
    have hscale_eval : ∀ z : ℂ, (polyOf (bseq k)).eval z =
        ((Kseq k : ℂ) ^ n)⁻¹ * (polyOf (aseq k)).eval ((Kseq k : ℂ) * z) := by
      intro z
      simp only [polyOf, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
        mul_pow, mul_add, Finset.mul_sum]
      have hK0 : (Kseq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hK_pos k))
      congr 1
      · field_simp
      · apply Finset.sum_congr rfl
        intro j _
        simp only [bseq, Complex.ofReal_inv, Complex.ofReal_pow]
        have hsub : n = (n - (j : ℕ)) + (j : ℕ) := by omega
        calc ((Kseq k : ℂ) ^ (n - (j : ℕ)))⁻¹ * aseq k j * z ^ (j : ℕ)
            = ((Kseq k : ℂ) ^ (n - (j : ℕ)) * (Kseq k : ℂ) ^ (j : ℕ))⁻¹ *
                (aseq k j * ((Kseq k : ℂ) ^ (j : ℕ) * z ^ (j : ℕ))) := by field_simp
          _ = ((Kseq k : ℂ) ^ n)⁻¹ * (aseq k j * ((Kseq k : ℂ) ^ (j : ℕ) * z ^ (j : ℕ))) := by
                rw [← pow_add, ← hsub]
    have hscale_deriv : ∀ z : ℂ, (polyOf (bseq k)).derivative.eval z =
        ((Kseq k : ℂ) ^ (n - 1))⁻¹ * (polyOf (aseq k)).derivative.eval ((Kseq k : ℂ) * z) := by
      intro z
      have hK0 : (Kseq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hK_pos k))
      have hd1 : HasDerivAt (fun w : ℂ => (polyOf (bseq k)).eval w) ((polyOf (bseq k)).derivative.eval z) z :=
        Polynomial.hasDerivAt (polyOf (bseq k)) z
      have hd2 : HasDerivAt (fun w : ℂ => ((Kseq k : ℂ) ^ n)⁻¹ * (polyOf (aseq k)).eval ((Kseq k : ℂ) * w))
          (((Kseq k : ℂ) ^ n)⁻¹ * ((polyOf (aseq k)).derivative.eval ((Kseq k : ℂ) * z) * (Kseq k : ℂ))) z := by
        have hlin : HasDerivAt (fun w : ℂ => (Kseq k : ℂ) * w) ((Kseq k : ℂ) * 1) z :=
          (hasDerivAt_id z).const_mul (Kseq k : ℂ)
        rw [mul_one] at hlin
        exact ((Polynomial.hasDerivAt (polyOf (aseq k)) ((Kseq k : ℂ) * z)).comp z hlin).const_mul _
      have heq_f : (fun w : ℂ => (polyOf (bseq k)).eval w) =
          fun w : ℂ => ((Kseq k : ℂ) ^ n)⁻¹ * (polyOf (aseq k)).eval ((Kseq k : ℂ) * w) :=
        funext hscale_eval
      rw [heq_f] at hd1
      have huniq := hd1.unique hd2
      rw [huniq]
      have hpow : (Kseq k : ℂ) ^ n = (Kseq k : ℂ) ^ (n - 1) * (Kseq k : ℂ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [hpow]
      field_simp
    have hc_a : (polyOf (aseq k)).derivative.IsRoot ((Kseq k : ℂ) * c) := by
      rw [IsRoot] at hc ⊢
      rw [hscale_deriv c] at hc
      have hne0 : ((Kseq k : ℂ) ^ (n - 1))⁻¹ ≠ 0 :=
        inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hK_pos k))))
      exact (mul_eq_zero.mp hc).resolve_left hne0
    rw [hscale_eval c, norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (hK_pos k))]
    exact mul_le_mul_of_nonneg_left (ha_cv k _ hc_a) (inv_nonneg.mpr (pow_nonneg (le_of_lt (hK_pos k)) _))
  -- Therefore critPoly (bseq (φ k)) → X^(n-1) AND critPoly (bseq (φ k)) → critPoly b
  have hcrit_eq : critPoly b = X ^ (n - 1) := by
    apply Polynomial.ext
    intro r
    have hlim1 : Filter.Tendsto (fun k => (critPoly (bseq (φ k))).coeff r) Filter.atTop
        (nhds ((critPoly b).coeff r)) :=
      ((differentiable_critPoly_coeff_u2 hn r).continuous.tendsto b).comp hφ_tend
    have hlim2 : Filter.Tendsto (fun k => (critPoly (bseq (φ k))).coeff r) Filter.atTop
        (nhds ((X ^ (n - 1) : ℂ[X]).coeff r)) := by
      have hfactor : ∀ k : ℕ, ∃ v : Fin (n - 1) → ℂ,
          critPoly (bseq (φ k)) = ∏ i : Fin (n - 1), (X - C (v i)) ∧
          ∀ i, ‖v i‖ ≤ (((φ k + 1 : ℕ) : ℝ) ^ n)⁻¹ * M := by
        intro k
        obtain ⟨c, hc⟩ := exists_roots_prod_of_monic_u2
          (monic_monicDeriv_u2 hn (monic_polyOf_u2 hn (bseq (φ k))) (natDegree_polyOf_u2 hn (bseq (φ k))))
          (natDegree_monicDeriv_u2 hn (monic_polyOf_u2 hn (bseq (φ k))) (natDegree_polyOf_u2 hn (bseq (φ k))))
        refine ⟨fun i => (polyOf (bseq (φ k))).eval (c i),
          critPolyOfPoly_eq_prod_u2 hn (monic_polyOf_u2 hn _) (natDegree_polyOf_u2 hn _) hc, fun i => ?_⟩
        have hroot : (polyOf (bseq (φ k))).derivative.IsRoot (c i) := by
          have h1 : (monicDeriv n (polyOf (bseq (φ k)))).eval (c i) = 0 := by
            rw [hc, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
          rw [monicDeriv, eval_mul, eval_C] at h1
          exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
        refine le_trans (hb_cv (φ k) (c i) hroot) ?_
        apply mul_le_mul_of_nonneg_right _ hM
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (le_of_lt (hK_gt (φ k))) n)
      choose v hv_eq hv_bound using hfactor
      have hv_tend : Filter.Tendsto v Filter.atTop (nhds 0) := by
        rw [tendsto_pi_nhds]
        intro i
        change Filter.Tendsto (fun k => v k i) Filter.atTop (nhds 0)
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun k => norm_nonneg _) (fun k => hv_bound k i) ?_
        have h0 : Filter.Tendsto (fun k : ℕ => (((φ k + 1 : ℕ) : ℝ) ^ n)⁻¹ * M) Filter.atTop (nhds (0 * M)) := by
          refine Filter.Tendsto.mul_const M ?_
          have h1 : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
            have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            simpa [one_div, Nat.cast_add, Nat.cast_one] using h
          have h2 : Filter.Tendsto (fun k : ℕ => (((φ k + 1 : ℕ) : ℝ)⁻¹) ^ n) Filter.atTop (nhds (0 ^ n)) :=
            (h1.comp hφ_mono.tendsto_atTop).pow n
          rw [zero_pow (by omega : n ≠ 0)] at h2
          simpa [inv_pow] using h2
        simpa using h0
      have hcont : Continuous (fun w : Fin (n - 1) → ℂ => (∏ i : Fin (n - 1), (X - C (w i))).coeff r) := by
        refine (contDiff_coeff_prod_u2 Finset.univ (fun l _ s => ?_) r).continuous
        simp_rw [coeff_sub, coeff_X, coeff_C]
        exact contDiff_const.sub
          (by split_ifs <;> [exact contDiff_apply ℂ ℂ l; exact contDiff_const])
      have hlim := (hcont.tendsto 0).comp hv_tend
      have hzero : (∏ i : Fin (n - 1), (X - C ((0 : Fin (n - 1) → ℂ) i))) = X ^ (n - 1) := by
        simp
      rw [hzero] at hlim
      simpa [Function.comp_def, hv_eq] using hlim
    exact tendsto_nhds_unique hlim1 hlim2
  -- Every critical value of polyOf b is a root of critPoly b = X^(n-1), hence 0
  have hb_cv0 : ∀ c : ℂ, (polyOf b).derivative.IsRoot c → (polyOf b).eval c = 0 := by
    intro c hc
    obtain ⟨cs, hcs⟩ := exists_roots_prod_of_monic_u2
      (monic_monicDeriv_u2 hn (monic_polyOf_u2 hn b) (natDegree_polyOf_u2 hn b))
      (natDegree_monicDeriv_u2 hn (monic_polyOf_u2 hn b) (natDegree_polyOf_u2 hn b))
    have hc_mem : ∃ i : Fin (n - 1), c = cs i := by
      have h1 : (monicDeriv n (polyOf b)).eval c = 0 := by
        rw [monicDeriv, eval_mul, eval_C, hc, mul_zero]
      rw [hcs, eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨i, _, hi⟩ := h1
      exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨i, rfl⟩ := hc_mem
    have hprod := critPolyOfPoly_eq_prod_u2 hn (monic_polyOf_u2 hn b) (natDegree_polyOf_u2 hn b) hcs
    have hev : (critPoly b).eval ((polyOf b).eval (cs i)) = 0 := by
      change (critPolyOfPoly n (polyOf b)).eval _ = 0
      rw [hprod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hcrit_eq, eval_pow, eval_X] at hev
    exact eq_zero_of_pow_eq_zero hev
  have hb_Xn : polyOf b = X ^ n :=
    centered_monic_eq_X_pow_of_critVal_zero_u2 hn (monic_polyOf_u2 hn b) (natDegree_polyOf_u2 hn b)
      (coeff_sub_one_polyOf_u2 hn b) hb_cv0
  have hb_zero : b = 0 := by
    rw [← coeffsOf_polyOf_u2 hn b, hb_Xn]
    ext j
    simp only [coeffsOf_u2, coeff_X_pow, Pi.zero_apply]
    have hne : (j : ℕ) ≠ n := by omega
    simp [hne]
  rw [mem_sphere_zero_iff_norm, hb_zero, norm_zero] at hb_mem
  norm_num at hb_mem

end CriticalCompactness

section ODEAndGlobalExtension

/-- Monic polynomial of degree m from its m lower coefficients. -/
noncomputable def monicPoly (m : ℕ) (y : Fin m → ℂ) : ℂ[X] :=
  X ^ m + ∑ k : Fin m, C (y k) * X ^ (k : ℕ)

lemma coeff_monicPoly_u2 (m : ℕ) (y : Fin m → ℂ) (k : ℕ) :
    (monicPoly m y).coeff k =
      if k = m then 1
      else if h : k < m then y ⟨k, h⟩
      else 0 := by
  unfold monicPoly
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkm : k = m
  · have hsum : (∑ x : Fin m, if k = (x : ℕ) then y x else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
    rw [if_pos hkm, hsum, add_zero, if_pos hkm]
  · by_cases hk : k < m
    · have hsum : (∑ x : Fin m, if k = (x : ℕ) then y x else 0) = y ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro x _ hx; simp [show k ≠ (x : ℕ) by intro h; exact hx (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [if_neg hkm, zero_add, hsum, if_neg hkm, dif_pos hk]
    · have hsum : (∑ x : Fin m, if k = (x : ℕ) then y x else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
      rw [if_neg hkm, zero_add, hsum, if_neg hkm, dif_neg hk]

lemma monicPoly_of_monic_u2 {m : ℕ} {P : ℂ[X]} (hm : P.Monic) (hd : P.natDegree = m) :
    monicPoly m (fun k : Fin m => P.coeff k) = P := by
  apply Polynomial.ext
  intro k
  rw [coeff_monicPoly_u2]
  by_cases hkm : k = m
  · subst hkm; simp [← hd, hm.coeff_natDegree]
  · by_cases hk : k < m
    · simp [hkm, hk]
    · have hgt : P.natDegree < k := by omega
      simp [hkm, hk, coeff_eq_zero_of_natDegree_lt hgt]

/-- Vector field for the critical-value polynomial ODE on Fin m → ℂ. -/
noncomputable def critVF (m : ℕ) (τ : ℝ) (y : Fin m → ℂ) : Fin m → ℂ :=
  fun k => Complex.I * (τ : ℂ) * (critRHS m (monicPoly m y)).coeff k

lemma contDiff_critVF_u2 (m : ℕ) (τ : ℝ) : ContDiff ℂ 2 (critVF m τ) := by
  rw [contDiff_pi]
  intro k
  unfold critVF
  refine contDiff_const.mul ?_
  have h1 : ∀ r, ContDiff ℂ 2 (fun y : Fin m → ℂ => (monicPoly m y).coeff r) := by
    intro r
    simp_rw [coeff_monicPoly_u2]
    split_ifs
    · exact contDiff_const
    · exact contDiff_apply ℂ ℂ _
    · exact contDiff_const
  have hder : ∀ r, ContDiff ℂ 2 (fun y : Fin m → ℂ => (derivative (monicPoly m y)).coeff r) := by
    intro r; simp_rw [coeff_derivative]; exact (h1 (r + 1)).mul contDiff_const
  have hRHS_eq : (fun y : Fin m → ℂ => (critRHS m (monicPoly m y)).coeff k) =
      fun y => -((X ^ 2 * derivative (monicPoly m y)).coeff k) +
        ((C (m : ℂ) * X - C ((monicPoly m y).coeff (m - 1))) * monicPoly m y).coeff k := by
    ext y; simp [critRHS]
  rw [hRHS_eq]
  refine (contDiff_coeff_mul_u2 (fun _ => contDiff_const) hder k).neg.add
    (contDiff_coeff_mul_u2 (fun r => ?_) h1 k)
  simp_rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
  exact contDiff_const.sub
    (by split_ifs <;> [exact h1 (m - 1); exact contDiff_const])

/-- Any ContDiff ℂ 2 function on a finite-dimensional space is Lipschitz on every closed ball. -/
lemma lipschitzOnWith_closedBall_of_contDiff_u2 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} (hf : ContDiff ℂ 1 f) (x₀ : E) (R : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K f (closedBall x₀ R) := by
  have hcd : ContDiff ℝ 1 f := hf.restrict_scalars ℝ
  have hcont : ContinuousOn (fun x => ‖fderiv ℝ f x‖) (closedBall x₀ R) :=
    (hcd.continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hcont
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, (convex_closedBall x₀ R).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => hcd.differentiable (by simp) x) (fun x hx => ?_)⟩
  have h1 : ‖fderiv ℝ f x‖ ≤ C := by
    have := hC x hx
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at this
  exact NNReal.coe_le_coe.mp (le_trans h1 (le_max_left _ _))

/-- Product rule for the Möbius critical-value polynomial M_poly(s) = prod (X - C (w_j s)). -/
lemma hasDerivAt_prod_X_sub_C_of_sq_u2 {ι : Type*} (s_set : Finset ι)
    {w : ι → ℝ → ℂ} {c : ℂ} {s : ℝ}
    (hw : ∀ j ∈ s_set, HasDerivAt (w j) (c * (w j s) ^ 2) s) :
    ∀ k : ℕ, HasDerivAt (fun t => (∏ j ∈ s_set, (X - C (w j t))).coeff k)
      (c * (-(X ^ 2 * derivative (∏ j ∈ s_set, (X - C (w j s)))) +
        (C (s_set.card : ℂ) * X + C (∑ j ∈ s_set, w j s)) * (∏ j ∈ s_set, (X - C (w j s)))).coeff k) s := by
  classical
  induction s_set using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, map_zero, zero_mul,
      Finset.sum_empty, add_zero, derivative_one, mul_zero, neg_zero, coeff_zero, coeff_one]
    exact hasDerivAt_const s _
  | insert a t ha ih =>
    intro k
    have hwa := hw a (Finset.mem_insert_self a t)
    have hwt := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
    have hmul_eq : (fun u => (∏ j ∈ insert a t, (X - C (w j u))).coeff k) =
        fun u => ((X - C (w a u)) * ∏ j ∈ t, (X - C (w j u))).coeff k := by
      ext u; rw [Finset.prod_insert ha]
    rw [hmul_eq]
    set P : ℝ → ℂ[X] := fun u => ∏ j ∈ t, (X - C (w j u))
    set S : ℂ := ∑ j ∈ t, w j s
    set R : ℂ[X] := -(X ^ 2 * derivative (P s)) + (C (t.card : ℂ) * X + C S) * P s
    have hlin_deriv : ∀ r : ℕ, HasDerivAt (fun u => (X - C (w a u)).coeff r)
        (c * (-C ((w a s) ^ 2)).coeff r) s := by
      intro r
      simp_rw [coeff_sub, coeff_X, coeff_C, coeff_neg, coeff_C]
      by_cases hr0 : r = 0
      · subst hr0
        simp only [one_ne_zero, ite_false, ite_true, zero_sub]
        have hneg : HasDerivAt (fun u => -w a u) (-(c * w a s ^ 2)) s := hwa.neg
        refine hneg.congr_deriv ?_
        ring
      · simp only [hr0, ite_false, sub_zero, neg_zero, mul_zero]
        exact hasDerivAt_const s _
    have hsum_deriv : HasDerivAt (fun u => ((X - C (w a u)) * P u).coeff k)
        (c * ((X - C (w a s)) * R - C ((w a s) ^ 2) * P s).coeff k) s := by
      simp_rw [coeff_mul]
      refine (HasDerivAt.fun_sum fun ij _ => (hlin_deriv ij.1).mul (hwt ij.2)).congr_deriv ?_
      rw [coeff_sub, coeff_mul, coeff_mul, mul_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ij _
      simp only [coeff_neg]
      ring
    refine hsum_deriv.congr_deriv ?_
    congr 1
    apply congr_arg (fun q : ℂ[X] => q.coeff k)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hderiv : derivative ((X - C (w a s)) * P s) = P s + (X - C (w a s)) * derivative (P s) := by
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    rw [hderiv]
    dsimp only [P, R, S]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_pow]
    ring


/-- Radial clamp onto closedBall 0 M in ℂ. -/
noncomputable def clampC (M : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ M then z else ((M / ‖z‖ : ℝ) : ℂ) * z

lemma norm_clampC_le_u2 {M : ℝ} (hM : 0 ≤ M) (z : ℂ) : ‖clampC M z‖ ≤ M := by
  unfold clampC
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖z‖ := lt_of_le_of_lt hM (not_le.mp h)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hM (le_of_lt hpos)),
      div_mul_cancel₀ _ (ne_of_gt hpos)]

lemma clampC_of_norm_le_u2 {M : ℝ} {z : ℂ} (hz : ‖z‖ ≤ M) : clampC M z = z :=
  if_pos hz

lemma lipschitzWith_clampC_u2 {M : ℝ} (hM : 0 ≤ M) : LipschitzWith 2 (clampC M) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  simp only [NNReal.coe_ofNat, dist_eq_norm]
  unfold clampC
  split_ifs with hz hw hw
  · linarith [norm_nonneg (z - w)]
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_lt hM (not_le.mp hw)
    have h1 : ‖w - ((M / ‖w‖ : ℝ) : ℂ) * w‖ = ‖w‖ - M := by
      have heq : w - ((M / ‖w‖ : ℝ) : ℂ) * w = ((1 - M / ‖w‖ : ℝ) : ℂ) * w := by
        push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
        rw [sub_nonneg, div_le_one hwpos]; exact le_of_lt (not_le.mp hw)),
        sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hwpos)]
    calc ‖z - ((M / ‖w‖ : ℝ) : ℂ) * w‖
        = ‖(z - w) + (w - ((M / ‖w‖ : ℝ) : ℂ) * w)‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w - ((M / ‖w‖ : ℝ) : ℂ) * w‖ := norm_add_le _ _
      _ = ‖z - w‖ + (‖w‖ - M) := by rw [h1]
      _ ≤ ‖z - w‖ + (‖w‖ - ‖z‖) := by linarith
      _ ≤ ‖z - w‖ + ‖z - w‖ := by linarith [norm_sub_norm_le w z, norm_sub_rev z w]
      _ = 2 * ‖z - w‖ := by ring
  · have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hM (not_le.mp hz)
    have h1 : ‖((M / ‖z‖ : ℝ) : ℂ) * z - z‖ = ‖z‖ - M := by
      rw [norm_sub_rev]
      have heq : z - ((M / ‖z‖ : ℝ) : ℂ) * z = ((1 - M / ‖z‖ : ℝ) : ℂ) * z := by
        push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
        rw [sub_nonneg, div_le_one hzpos]; exact le_of_lt (not_le.mp hz)),
        sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hzpos)]
    calc ‖((M / ‖z‖ : ℝ) : ℂ) * z - w‖
        = ‖(((M / ‖z‖ : ℝ) : ℂ) * z - z) + (z - w)‖ := by ring_nf
      _ ≤ ‖((M / ‖z‖ : ℝ) : ℂ) * z - z‖ + ‖z - w‖ := norm_add_le _ _
      _ = (‖z‖ - M) + ‖z - w‖ := by rw [h1]
      _ ≤ (‖z‖ - ‖w‖) + ‖z - w‖ := by linarith
      _ ≤ ‖z - w‖ + ‖z - w‖ := by linarith [norm_sub_norm_le z w]
      _ = 2 * ‖z - w‖ := by ring
  · have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hM (not_le.mp hz)
    have hwpos : 0 < ‖w‖ := lt_of_le_of_lt hM (not_le.mp hw)
    have hdecomp : ((M / ‖z‖ : ℝ) : ℂ) * z - ((M / ‖w‖ : ℝ) : ℂ) * w =
        ((M / ‖z‖ : ℝ) : ℂ) * (z - w) + (((M / ‖z‖ - M / ‖w‖ : ℝ) : ℂ)) * w := by
      push_cast; ring
    rw [hdecomp]
    have hM_le_z : M / ‖z‖ ≤ 1 := (div_le_one hzpos).mpr (le_of_lt (not_le.mp hz))
    have hdiff : |M / ‖z‖ - M / ‖w‖| * ‖w‖ ≤ ‖z - w‖ := by
      have h1 : M / ‖z‖ - M / ‖w‖ = M * (‖w‖ - ‖z‖) / (‖z‖ * ‖w‖) := by field_simp
      rw [h1, abs_div, abs_mul, abs_of_nonneg hM, abs_of_pos (mul_pos hzpos hwpos)]
      calc M * |‖w‖ - ‖z‖| / (‖z‖ * ‖w‖) * ‖w‖
          = (M / ‖z‖) * |‖w‖ - ‖z‖| := by field_simp
        _ ≤ 1 * |‖w‖ - ‖z‖| := mul_le_mul_of_nonneg_right hM_le_z (abs_nonneg _)
        _ = |‖z‖ - ‖w‖| := by rw [one_mul, abs_sub_comm]
        _ ≤ ‖z - w‖ := abs_norm_sub_norm_le z w
    calc ‖((M / ‖z‖ : ℝ) : ℂ) * (z - w) + (((M / ‖z‖ - M / ‖w‖ : ℝ) : ℂ)) * w‖
        ≤ ‖((M / ‖z‖ : ℝ) : ℂ) * (z - w)‖ + ‖(((M / ‖z‖ - M / ‖w‖ : ℝ) : ℂ)) * w‖ := norm_add_le _ _
      _ = (M / ‖z‖) * ‖z - w‖ + |M / ‖z‖ - M / ‖w‖| * ‖w‖ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg hM (le_of_lt hzpos))]
      _ ≤ 1 * ‖z - w‖ + ‖z - w‖ := add_le_add (mul_le_mul_of_nonneg_right hM_le_z (norm_nonneg _)) hdiff
      _ = 2 * ‖z - w‖ := by ring

/-- Coordinatewise radial clamp onto closedBall 0 M in Fin m → ℂ. -/
noncomputable def clampVec {m : ℕ} (M : ℝ) (a : Fin m → ℂ) : Fin m → ℂ :=
  fun k => clampC M (a k)

lemma clampVec_mem_closedBall_u2 {m : ℕ} {M : ℝ} (hM : 0 ≤ M) (a : Fin m → ℂ) :
    clampVec M a ∈ closedBall (0 : Fin m → ℂ) M := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM]
  intro k
  exact norm_clampC_le_u2 hM (a k)

lemma clampVec_of_norm_le_u2 {m : ℕ} {M : ℝ} {a : Fin m → ℂ} (ha : ‖a‖ ≤ M) :
    clampVec M a = a := by
  ext k
  exact clampC_of_norm_le_u2 (le_trans (norm_le_pi_norm a k) ha)

lemma lipschitzWith_clampVec_u2 {m : ℕ} {M : ℝ} (hM : 0 ≤ M) : LipschitzWith 2 (clampVec (m := m) M) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
  intro k
  have h1 := (lipschitzWith_clampC_u2 hM).dist_le_mul (a k) (b k)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (dist_le_pi_dist a b k) (by norm_num))

end ODEAndGlobalExtension

section VariationalGronwall

lemma norm_sub_sub_fderiv_le_of_lipschitzOnWith_u2 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : E → F} {S : Set E} {L_D : ℝ≥0}
    (hS : Convex ℝ S)
    (hG_diff : ∀ x ∈ S, DifferentiableAt ℂ G x)
    (hG'_lip : LipschitzOnWith L_D (fderiv ℂ G) S)
    {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    ‖G q - G p - fderiv ℂ G p (q - p)‖ ≤ (L_D : ℝ) * ‖q - p‖ ^ 2 := by
  let h : E → F := fun y => G y - fderiv ℂ G p y
  have hh_sub : h q - h p = G q - G p - fderiv ℂ G p (q - p) := by
    simp only [h, map_sub]; abel
  rw [← hh_sub]
  have hseg : segment ℝ p q ⊆ S := hS.segment_subset hp hq
  have hseg_conv : Convex ℝ (segment ℝ p q) := convex_segment p q
  have hderiv : ∀ y ∈ segment ℝ p q,
      HasFDerivWithinAt h ((fderiv ℂ G y - fderiv ℂ G p).restrictScalars ℝ) (segment ℝ p q) y := by
    intro y hy
    have h1 := ((hG_diff y (hseg hy)).hasFDerivAt.sub
      (fderiv ℂ G p).hasFDerivAt).restrictScalars ℝ
    exact h1.hasFDerivWithinAt
  have hbound : ∀ y ∈ segment ℝ p q,
      ‖(fderiv ℂ G y - fderiv ℂ G p).restrictScalars ℝ‖ ≤ (L_D : ℝ) * ‖q - p‖ := by
    intro y hy
    have hnorm : ‖(fderiv ℂ G y - fderiv ℂ G p).restrictScalars ℝ‖ ≤ ‖fderiv ℂ G y - fderiv ℂ G p‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
        (fderiv ℂ G y - fderiv ℂ G p).le_opNorm x
    have hlip : ‖fderiv ℂ G y - fderiv ℂ G p‖ ≤ (L_D : ℝ) * ‖y - p‖ := by
      simpa [dist_eq_norm] using hG'_lip.dist_le_mul y (hseg hy) p hp
    have hy_le : ‖y - p‖ ≤ ‖q - p‖ := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
      have hsub : a • p + b • q - p = b • (q - p) := by
        have ha' : a = 1 - b := by linarith
        rw [ha', sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact le_trans hnorm (le_trans hlip (mul_le_mul_of_nonneg_left hy_le L_D.coe_nonneg))
  have hmvt := hseg_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  simpa [sq, mul_assoc] using hmvt

lemma gronwallBound_le_add_mul_exp_u2 {δ K e t : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (he : 0 ≤ e) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gronwallBound δ K e t ≤ (δ + e) * Real.exp K := by
  rw [gronwallBound]
  split_ifs with hK0
  · simp only [hK0, Real.exp_zero, mul_one]
    have : e * t ≤ e := mul_le_of_le_one_right he ht1
    linarith
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hKt : K * t ≤ K := mul_le_of_le_one_right hK ht1
    have hexp_mono : Real.exp (K * t) ≤ Real.exp K := Real.exp_le_exp.mpr hKt
    have hexp_le : (Real.exp (K * t) - 1) / K ≤ Real.exp K := by
      rw [div_le_iff₀ hK_pos]
      have h1 := Real.add_one_le_exp (-K)
      have h2 : Real.exp K * Real.exp (-K) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos K).le
      nlinarith
    have hterm1 : δ * Real.exp (K * t) ≤ δ * Real.exp K :=
      mul_le_mul_of_nonneg_left hexp_mono hδ
    have hterm2 : e / K * (Real.exp (K * t) - 1) ≤ e * Real.exp K := by
      rw [show e / K * (Real.exp (K * t) - 1) = e * ((Real.exp (K * t) - 1) / K) by ring]
      exact mul_le_mul_of_nonneg_left hexp_le he
    linarith

lemma hasDerivAt_radial_ode_solution_u2 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : ℂ × E → E} {r₁ C : ℝ} (_hr₁ : 0 < r₁) (_hC : 0 ≤ C)
    {M_G M_D : ℝ} (hM_G : 0 ≤ M_G) (hM_D : 0 ≤ M_D)
    {L_G L_D : ℝ≥0}
    (hG_diff : ∀ p ∈ closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : E) C, DifferentiableAt ℂ G p)
    (hG_bound : ∀ p ∈ closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : E) C, ‖G p‖ ≤ M_G)
    (hG'_bound : ∀ p ∈ closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : E) C, ‖fderiv ℂ G p‖ ≤ M_D)
    (hG_lip : LipschitzOnWith L_G G (closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : E) C))
    (hG'_lip : LipschitzOnWith L_D (fderiv ℂ G) (closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : E) C))
    {γ : ℂ → ℝ → E} {x₀ : E}
    (hγ0 : ∀ β ∈ closedBall (0 : ℂ) r₁, γ β 0 = x₀)
    (hγ_mem : ∀ β ∈ closedBall (0 : ℂ) r₁, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ β t‖ ≤ C)
    (hγ_ode : ∀ β ∈ closedBall (0 : ℂ) r₁, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (γ β) (β • G ((t : ℂ) * β, γ β t)) (Icc 0 1) t)
    {β₀ : ℂ} (hβ₀ : β₀ ∈ ball (0 : ℂ) r₁) :
    HasDerivAt (fun β => γ β 1) (G (β₀, γ β₀ 1)) β₀ := by
  let S : Set (ℂ × E) := closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : E) C
  have hS_conv : Convex ℝ S := (convex_closedBall (0 : ℂ) r₁).prod (convex_closedBall (0 : E) C)
  have hβ₀_cl : β₀ ∈ closedBall (0 : ℂ) r₁ := ball_subset_closedBall hβ₀
  have hmem_S : ∀ β ∈ closedBall (0 : ℂ) r₁, ∀ t ∈ Icc (0 : ℝ) 1, ((t : ℂ) * β, γ β t) ∈ S := by
    intro β hβ t ht
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hβ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg β) ht.2) hβ
    · rw [mem_closedBall_zero_iff]
      exact hγ_mem β hβ t ht
  let w : ℝ → E := fun t => (t : ℂ) • G ((t : ℂ) * β₀, γ β₀ t)
  have hw_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt w
        (G ((t : ℂ) * β₀, γ β₀ t) +
          β₀ • fderiv ℂ G ((t : ℂ) * β₀, γ β₀ t) ((t : ℂ), w t)) (Icc 0 1) t := by
    intro t ht
    have ht_deriv : HasDerivWithinAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) (Icc 0 1) t :=
      (Complex.ofRealCLM.hasDerivAt).hasDerivWithinAt
    have hp_deriv : HasDerivWithinAt (fun s : ℝ => ((s : ℂ) * β₀, γ β₀ s))
        (β₀, β₀ • G ((t : ℂ) * β₀, γ β₀ t)) (Icc 0 1) t := by
      refine HasDerivWithinAt.prodMk ?_ (hγ_ode β₀ hβ₀_cl t ht)
      simpa using ht_deriv.mul_const β₀
    have hG_at : HasFDerivAt G ((fderiv ℂ G ((t : ℂ) * β₀, γ β₀ t)).restrictScalars ℝ)
        ((t : ℂ) * β₀, γ β₀ t) :=
      (hG_diff _ (hmem_S β₀ hβ₀_cl t ht)).hasFDerivAt.restrictScalars ℝ
    have hGp_deriv : HasDerivWithinAt (fun s : ℝ => G ((s : ℂ) * β₀, γ β₀ s))
        (β₀ • fderiv ℂ G ((t : ℂ) * β₀, γ β₀ t) (1, G ((t : ℂ) * β₀, γ β₀ t))) (Icc 0 1) t := by
      have hcomp := hG_at.comp_hasDerivWithinAt t hp_deriv
      refine hcomp.congr_deriv ?_
      change fderiv ℂ G ((t : ℂ) * β₀, γ β₀ t) (β₀, β₀ • G ((t : ℂ) * β₀, γ β₀ t)) = _
      have hv : (β₀, β₀ • G ((t : ℂ) * β₀, γ β₀ t)) = β₀ • ((1 : ℂ), G ((t : ℂ) * β₀, γ β₀ t)) :=
        Prod.ext (by simp) rfl
      rw [hv, map_smul]
    have hsmul := ht_deriv.smul hGp_deriv
    refine hsmul.congr_deriv ?_
    rw [one_smul, add_comm]
    congr 1
    rw [smul_comm (t : ℂ) β₀, ← map_smul]
    congr 1
    congr 1
    exact Prod.ext (by simp) rfl
  have hδ_pos : 0 < r₁ - ‖β₀‖ := by
    rw [mem_ball_zero_iff] at hβ₀; linarith
  let K_lip : ℝ := ‖β₀‖ * (L_G : ℝ)
  let C_1 : ℝ := (‖β₀‖ * (L_G : ℝ) + M_G) * Real.exp K_lip
  let K_1 : ℝ := max 1 C_1
  let K_D : ℝ := ‖β₀‖ * M_D
  let C_2 : ℝ := (‖β₀‖ * (L_D : ℝ) * K_1 ^ 2 + (L_G : ℝ) * K_1) * Real.exp K_D
  have hquad : ∀ h : ℂ, ‖h‖ < r₁ - ‖β₀‖ →
      ‖γ (β₀ + h) 1 - γ β₀ 1 - h • G (β₀, γ β₀ 1)‖ ≤ C_2 * ‖h‖ ^ 2 := by
    intro h hh
    have hβh_cl : β₀ + h ∈ closedBall (0 : ℂ) r₁ := by
      rw [mem_closedBall_zero_iff]
      exact le_of_lt (lt_of_le_of_lt (norm_add_le β₀ h) (by linarith))
    let δ : ℝ → E := fun t => γ (β₀ + h) t - γ β₀ t
    let δ' : ℝ → E := fun s =>
      (β₀ + h) • G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s) - β₀ • G ((s : ℂ) * β₀, γ β₀ s)
    have hδ_cont : ContinuousOn δ (Icc 0 1) :=
      ContinuousOn.sub (fun t ht => (hγ_ode (β₀ + h) hβh_cl t ht).continuousWithinAt)
        (fun t ht => (hγ_ode β₀ hβ₀_cl t ht).continuousWithinAt)
    have hδ_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖δ t‖ ≤ C_1 * ‖h‖ := by
      intro t ht
      have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := δ) (f' := δ') (a := 0) (b := 1) (δ := 0) (K := K_lip)
        («ε» := (‖β₀‖ * (L_G : ℝ) + M_G) * ‖h‖)
        hδ_cont
        (fun s hs => by
          have hs_cl : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
          have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s :=
            Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
          have hd1 := ((hγ_ode (β₀ + h) hβh_cl s hs_cl).mono
            (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds
          have hd2 := ((hγ_ode β₀ hβ₀_cl s hs_cl).mono
            (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds
          exact hd1.sub hd2)
        (by simp [δ, hγ0 _ hβh_cl, hγ0 _ hβ₀_cl])
        (fun s hs => by
          have hs_cl : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
          have hrew : δ' s =
              β₀ • (G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s) - G ((s : ℂ) * β₀, γ β₀ s)) +
                h • G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s) := by
            dsimp only [δ']; rw [add_smul, smul_sub]; abel
          rw [hrew]
          have h1 : ‖β₀ • (G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s) - G ((s : ℂ) * β₀, γ β₀ s))‖ ≤
              ‖β₀‖ * ((L_G : ℝ) * max (s * ‖h‖) ‖δ s‖) := by
            rw [norm_smul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg β₀)
            have hlip := hG_lip.dist_le_mul
              _ (hmem_S (β₀ + h) hβh_cl s hs_cl) _ (hmem_S β₀ hβ₀_cl s hs_cl)
            rw [dist_eq_norm, dist_eq_norm] at hlip
            refine le_trans hlip (mul_le_mul_of_nonneg_left ?_ L_G.coe_nonneg)
            rw [Prod.norm_def]
            have hfst : ‖(s : ℂ) * (β₀ + h) - (s : ℂ) * β₀‖ = s * ‖h‖ := by
              rw [← mul_sub, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hs.1]
            simp [hfst, δ]
          have hmax : max (s * ‖h‖) ‖δ s‖ ≤ ‖h‖ + ‖δ s‖ := by
            refine max_le ?_ (le_add_of_nonneg_left (norm_nonneg h))
            have : s * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right (le_of_lt hs.2) (norm_nonneg h)
            linarith [norm_nonneg (δ s)]
          have h1' : ‖β₀ • (G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s) - G ((s : ℂ) * β₀, γ β₀ s))‖ ≤
              ‖β₀‖ * ((L_G : ℝ) * (‖h‖ + ‖δ s‖)) :=
            le_trans h1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax L_G.coe_nonneg)
              (norm_nonneg β₀))
          have h2 : ‖h • G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s)‖ ≤ M_G * ‖h‖ := by
            rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hG_bound _ (hmem_S (β₀ + h) hβh_cl s hs_cl))
              (norm_nonneg h)
          calc ‖β₀ • (G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s) - G ((s : ℂ) * β₀, γ β₀ s)) +
                  h • G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s)‖
              ≤ ‖β₀‖ * ((L_G : ℝ) * (‖h‖ + ‖δ s‖)) + M_G * ‖h‖ :=
                le_trans (norm_add_le _ _) (add_le_add h1' h2)
            _ = K_lip * ‖δ s‖ + (‖β₀‖ * (L_G : ℝ) + M_G) * ‖h‖ := by
                dsimp only [K_lip]; ring)
        t ht
      have hK_nn : 0 ≤ K_lip := mul_nonneg (norm_nonneg β₀) L_G.coe_nonneg
      have hε_nn : 0 ≤ (‖β₀‖ * (L_G : ℝ) + M_G) * ‖h‖ :=
        mul_nonneg (add_nonneg hK_nn hM_G) (norm_nonneg h)
      calc ‖δ t‖ ≤ gronwallBound 0 K_lip ((‖β₀‖ * (L_G : ℝ) + M_G) * ‖h‖) (t - 0) := hgron
        _ ≤ (0 + (‖β₀‖ * (L_G : ℝ) + M_G) * ‖h‖) * Real.exp K_lip := by
            rw [sub_zero]; exact gronwallBound_le_add_mul_exp_u2 le_rfl hK_nn hε_nn ht.1 ht.2
        _ = C_1 * ‖h‖ := by dsimp only [C_1]; ring
    let Δ : ℝ → E := fun t => δ t - h • w t
    let Δ' : ℝ → E := fun s =>
      δ' s - h • (G ((s : ℂ) * β₀, γ β₀ s) + β₀ • fderiv ℂ G ((s : ℂ) * β₀, γ β₀ s) ((s : ℂ), w s))
    have hΔ_cont : ContinuousOn Δ (Icc 0 1) :=
      hδ_cont.sub (continuousOn_const.smul (fun t ht => (hw_deriv t ht).continuousWithinAt))
    have hΔ_gron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := Δ) (f' := Δ') (a := 0) (b := 1) (δ := 0) (K := K_D)
      («ε» := (‖β₀‖ * (L_D : ℝ) * K_1 ^ 2 + (L_G : ℝ) * K_1) * ‖h‖ ^ 2)
      hΔ_cont
      (fun s hs => by
        have hs_cl : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
        have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s :=
          Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
        have hd1 := ((hγ_ode (β₀ + h) hβh_cl s hs_cl).mono
          (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds
        have hd2 := ((hγ_ode β₀ hβ₀_cl s hs_cl).mono
          (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds
        have hdw := ((hw_deriv s hs_cl).mono
          (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds
        exact (hd1.sub hd2).sub (hdw.const_smul h))
      (by simp [Δ, δ, w, hγ0 _ hβh_cl, hγ0 _ hβ₀_cl])
      (fun s hs => by
        have hs_cl : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
        let p : ℂ × E := ((s : ℂ) * β₀, γ β₀ s)
        let q : ℂ × E := ((s : ℂ) * (β₀ + h), γ (β₀ + h) s)
        have hpS : p ∈ S := hmem_S β₀ hβ₀_cl s hs_cl
        have hqS : q ∈ S := hmem_S (β₀ + h) hβh_cl s hs_cl
        have hqp : q - p = ((s : ℂ) * h, δ s) :=
          Prod.ext (by simp [p, q]; ring) (by simp [p, q, δ])
        have hqp_norm : ‖q - p‖ ≤ K_1 * ‖h‖ := by
          rw [hqp, Prod.norm_def]
          refine max_le ?_ ?_
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
            have hs1 : s ≤ 1 := le_of_lt hs.2
            have h1K : 1 ≤ K_1 := le_max_left _ _
            exact le_trans (mul_le_mul_of_nonneg_right hs1 (norm_nonneg h))
              (by simpa using mul_le_mul_of_nonneg_right h1K (norm_nonneg h))
          · exact le_trans (hδ_bound s hs_cl)
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg h))
        have hrew : Δ' s =
            β₀ • (G q - G p - fderiv ℂ G p (q - p)) +
              β₀ • fderiv ℂ G p (0, Δ s) +
              h • (G q - G p) := by
          have hlin : fderiv ℂ G p (q - p) - fderiv ℂ G p (0, Δ s) =
              h • fderiv ℂ G p ((s : ℂ), w s) := by
            rw [← map_sub, ← map_smul]
            congr 1
            rw [hqp]
            exact Prod.ext (by simp [mul_comm]) (by simp [Δ])
          have hlin' : β₀ • fderiv ℂ G p (q - p) - β₀ • fderiv ℂ G p (0, Δ s) =
              h • (β₀ • fderiv ℂ G p ((s : ℂ), w s)) := by
            rw [← smul_sub, hlin, smul_comm]
          dsimp only [Δ', δ', p, q]
          rw [add_smul, smul_add, smul_sub, smul_sub, smul_sub]
          have := hlin'
          rw [← sub_eq_zero] at this ⊢
          calc _ = (β₀ • fderiv ℂ G p (q - p) - β₀ • fderiv ℂ G p (0, Δ s) -
              h • (β₀ • fderiv ℂ G p ((s : ℂ), w s))) := by abel
            _ = 0 := this
        rw [hrew]
        have ht1 : ‖β₀ • (G q - G p - fderiv ℂ G p (q - p))‖ ≤
            ‖β₀‖ * (L_D : ℝ) * (K_1 * ‖h‖) ^ 2 := by
          rw [norm_smul]
          have hrem := norm_sub_sub_fderiv_le_of_lipschitzOnWith_u2 hS_conv hG_diff hG'_lip hpS hqS
          have hsq : ‖q - p‖ ^ 2 ≤ (K_1 * ‖h‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hqp_norm 2
          calc ‖β₀‖ * ‖G q - G p - fderiv ℂ G p (q - p)‖
              ≤ ‖β₀‖ * ((L_D : ℝ) * ‖q - p‖ ^ 2) := mul_le_mul_of_nonneg_left hrem (norm_nonneg β₀)
            _ ≤ ‖β₀‖ * ((L_D : ℝ) * (K_1 * ‖h‖) ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq L_D.coe_nonneg) (norm_nonneg β₀)
            _ = ‖β₀‖ * (L_D : ℝ) * (K_1 * ‖h‖) ^ 2 := by ring
        have ht2 : ‖β₀ • fderiv ℂ G p (0, Δ s)‖ ≤ K_D * ‖Δ s‖ := by
          rw [norm_smul]
          have h1 := ContinuousLinearMap.le_opNorm (fderiv ℂ G p) ((0 : ℂ), Δ s)
          have h2 : ‖((0 : ℂ), Δ s)‖ = ‖Δ s‖ := by simp [Prod.norm_def]
          rw [h2] at h1
          have h3 := le_trans h1 (mul_le_mul_of_nonneg_right (hG'_bound p hpS) (norm_nonneg _))
          calc ‖β₀‖ * ‖fderiv ℂ G p (0, Δ s)‖
              ≤ ‖β₀‖ * (M_D * ‖Δ s‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg β₀)
            _ = K_D * ‖Δ s‖ := by dsimp only [K_D]; ring
        have ht3 : ‖h • (G q - G p)‖ ≤ (L_G : ℝ) * K_1 * ‖h‖ ^ 2 := by
          rw [norm_smul]
          have hlip := hG_lip.dist_le_mul q hqS p hpS
          rw [dist_eq_norm, dist_eq_norm] at hlip
          calc ‖h‖ * ‖G q - G p‖
              ≤ ‖h‖ * ((L_G : ℝ) * ‖q - p‖) := mul_le_mul_of_nonneg_left hlip (norm_nonneg h)
            _ ≤ ‖h‖ * ((L_G : ℝ) * (K_1 * ‖h‖)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqp_norm L_G.coe_nonneg)
                  (norm_nonneg h)
            _ = (L_G : ℝ) * K_1 * ‖h‖ ^ 2 := by ring
        calc ‖β₀ • (G q - G p - fderiv ℂ G p (q - p)) +
                β₀ • fderiv ℂ G p (0, Δ s) + h • (G q - G p)‖
            ≤ ‖β₀ • (G q - G p - fderiv ℂ G p (q - p)) + β₀ • fderiv ℂ G p (0, Δ s)‖ +
                ‖h • (G q - G p)‖ := norm_add_le _ _
          _ ≤ (‖β₀ • (G q - G p - fderiv ℂ G p (q - p))‖ + ‖β₀ • fderiv ℂ G p (0, Δ s)‖) +
                ‖h • (G q - G p)‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ‖β₀‖ * (L_D : ℝ) * (K_1 * ‖h‖) ^ 2 + K_D * ‖Δ s‖ + (L_G : ℝ) * K_1 * ‖h‖ ^ 2 := by
              linarith
          _ = K_D * ‖Δ s‖ + (‖β₀‖ * (L_D : ℝ) * K_1 ^ 2 + (L_G : ℝ) * K_1) * ‖h‖ ^ 2 := by ring)
      1 (right_mem_Icc.mpr zero_le_one)
    have hΔ1 : Δ 1 = γ (β₀ + h) 1 - γ β₀ 1 - h • G (β₀, γ β₀ 1) := by
      simp [Δ, δ, w]
    rw [← hΔ1]
    have hKD_nn : 0 ≤ K_D := mul_nonneg (norm_nonneg β₀) hM_D
    have hε_nn : 0 ≤ (‖β₀‖ * (L_D : ℝ) * K_1 ^ 2 + (L_G : ℝ) * K_1) * ‖h‖ ^ 2 := by positivity
    calc ‖Δ 1‖ ≤ gronwallBound 0 K_D ((‖β₀‖ * (L_D : ℝ) * K_1 ^ 2 + (L_G : ℝ) * K_1) * ‖h‖ ^ 2) (1 - 0) :=
          hΔ_gron
      _ ≤ (0 + (‖β₀‖ * (L_D : ℝ) * K_1 ^ 2 + (L_G : ℝ) * K_1) * ‖h‖ ^ 2) * Real.exp K_D := by
          rw [sub_zero]; exact gronwallBound_le_add_mul_exp_u2 le_rfl hKD_nn hε_nn zero_le_one le_rfl
      _ = C_2 * ‖h‖ ^ 2 := by dsimp only [C_2]; ring
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hC2_nn : 0 ≤ C_2 := by positivity
  let δ₀ : ℝ := min (r₁ - ‖β₀‖) (c / (C_2 + 1))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds β₀ hδ₀_pos] with β hβ
  have hh_lt : ‖β - β₀‖ < r₁ - ‖β₀‖ := by
    rw [Metric.mem_ball, dist_eq_norm] at hβ
    exact lt_of_lt_of_le hβ (min_le_left _ _)
  have hh_le : ‖β - β₀‖ ≤ c / (C_2 + 1) := by
    rw [Metric.mem_ball, dist_eq_norm] at hβ
    exact le_of_lt (lt_of_lt_of_le hβ (min_le_right _ _))
  have hq := hquad (β - β₀) hh_lt
  rw [add_sub_cancel] at hq
  calc ‖γ β 1 - γ β₀ 1 - (β - β₀) • G (β₀, γ β₀ 1)‖
      ≤ C_2 * ‖β - β₀‖ ^ 2 := hq
    _ = (C_2 * ‖β - β₀‖) * ‖β - β₀‖ := by ring
    _ ≤ c * ‖β - β₀‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h1 : C_2 * ‖β - β₀‖ ≤ C_2 * (c / (C_2 + 1)) :=
          mul_le_mul_of_nonneg_left hh_le hC2_nn
        have h2 : C_2 * (c / (C_2 + 1)) ≤ c := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < C_2 + 1)]
          nlinarith
        exact le_trans h1 h2

/-- Radial antiderivative of a holomorphic function on a disk. -/
lemma hasDerivAt_radial_integral_u2 {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) {β₀ : ℂ} (hβ₀ : β₀ ∈ ball (0 : ℂ) R) :
    HasDerivAt (fun β => ∫ t in (0 : ℝ)..1, β * f ((t : ℂ) * β)) (f β₀) β₀ := by
  have hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) R) := hf.analyticOnNhd isOpen_ball
  have hf_cd : ContDiffOn ℂ 2 f (ball (0 : ℂ) R) := hf_an.contDiffOn isOpen_ball.uniqueDiffOn
  have hr_pos : 0 < (R - ‖β₀‖) / 2 := by rw [mem_ball_zero_iff] at hβ₀; linarith
  let r : ℝ := (R - ‖β₀‖) / 2
  let R₀ : ℝ := ‖β₀‖ + r
  have hR₀_lt : R₀ < R := by rw [mem_ball_zero_iff] at hβ₀; dsimp only [R₀, r]; linarith
  have hcl_sub : closedBall (0 : ℂ) R₀ ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR₀_lt
  have hf_cont : ContinuousOn f (closedBall (0 : ℂ) R₀) := hf_cd.continuousOn.mono hcl_sub
  have hf'_cont : ContinuousOn (deriv f) (closedBall (0 : ℂ) R₀) := by
    have h1 : ContinuousOn (fderiv ℂ f) (ball (0 : ℂ) R) := by
      have hfw := hf_cd.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)
      exact hfw.congr fun x hx => (fderivWithin_of_isOpen isOpen_ball hx).symm
    exact (h1.mono hcl_sub).clm_apply (continuousOn_const : ContinuousOn (fun _ : ℂ => (1 : ℂ)) _)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hf_cont
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hf'_cont
  let M : ℝ := max M₀ 0 + R₀ * max M₁ 0
  have hmem_R₀ : ∀ β ∈ ball β₀ r, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * β ∈ closedBall (0 : ℂ) R₀ := by
    intro β hβ t ht
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hβ_le : ‖β‖ ≤ R₀ := by
      rw [mem_ball, dist_eq_norm] at hβ
      have := norm_sub_norm_le β β₀
      dsimp only [R₀]; linarith
    exact le_trans (mul_le_of_le_one_left (norm_nonneg β) ht.2) hβ_le
  have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun β (t : ℝ) => β * f ((t : ℂ) * β))
    (F' := fun β (t : ℝ) => f ((t : ℂ) * β) + β * ((t : ℂ) * deriv f ((t : ℂ) * β)))
    (a := (0 : ℝ)) (b := 1) (x₀ := β₀) (s := ball β₀ r)
    (bound := fun _ => M) (μ := MeasureTheory.volume)
    (Metric.ball_mem_nhds β₀ hr_pos)
    (by
      filter_upwards [Metric.ball_mem_nhds β₀ hr_pos] with β hβ
      have hcont : ContinuousOn (fun t : ℝ => β * f ((t : ℂ) * β)) (Icc 0 1) :=
        continuousOn_const.mul (hf_cont.comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
          (fun t ht => hmem_R₀ β hβ t ht))
      exact (hcont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    (by
      have hcont : ContinuousOn (fun t : ℝ => β₀ * f ((t : ℂ) * β₀)) (uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact continuousOn_const.mul (hf_cont.comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
          (fun t ht => hmem_R₀ β₀ (mem_ball_self hr_pos) t ht))
      exact hcont.intervalIntegrable)
    (by
      have hcont : ContinuousOn (fun t : ℝ => f ((t : ℂ) * β₀) +
          β₀ * ((t : ℂ) * deriv f ((t : ℂ) * β₀))) (Icc 0 1) := by
        refine (hf_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
          (fun t ht => hmem_R₀ β₀ (mem_ball_self hr_pos) t ht)).add ?_
        exact continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
          (hf'_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
            (fun t ht => hmem_R₀ β₀ (mem_ball_self hr_pos) t ht)))
      exact (hcont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    (by
      refine Filter.Eventually.of_forall fun t ht β hβ => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_cl : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hm := hmem_R₀ β hβ t ht_cl
      have h1 : ‖f ((t : ℂ) * β)‖ ≤ max M₀ 0 := le_trans (hM₀ _ hm) (le_max_left _ _)
      have h2 : ‖deriv f ((t : ℂ) * β)‖ ≤ max M₁ 0 := le_trans (hM₁ _ hm) (le_max_left _ _)
      have hβ_le : ‖β‖ ≤ R₀ := by
        rw [mem_ball, dist_eq_norm] at hβ
        have := norm_sub_norm_le β β₀
        dsimp only [R₀]; linarith
      have ht_le : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht_cl.1]; exact ht_cl.2
      calc ‖f ((t : ℂ) * β) + β * ((t : ℂ) * deriv f ((t : ℂ) * β))‖
          ≤ ‖f ((t : ℂ) * β)‖ + ‖β * ((t : ℂ) * deriv f ((t : ℂ) * β))‖ := norm_add_le _ _
        _ = ‖f ((t : ℂ) * β)‖ + ‖β‖ * (‖(t : ℂ)‖ * ‖deriv f ((t : ℂ) * β)‖) := by
            rw [norm_mul, norm_mul]
        _ ≤ max M₀ 0 + R₀ * (1 * max M₁ 0) := by
            refine add_le_add h1 ?_
            have hmul1 : ‖(t : ℂ)‖ * ‖deriv f ((t : ℂ) * β)‖ ≤ 1 * max M₁ 0 :=
              mul_le_mul ht_le h2 (norm_nonneg _) zero_le_one
            exact mul_le_mul hβ_le hmul1 (by positivity) (by positivity)
        _ = M := by dsimp only [M]; ring)
    intervalIntegrable_const
    (by
      refine Filter.Eventually.of_forall fun t ht β hβ => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_cl : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hm : (t : ℂ) * β ∈ ball (0 : ℂ) R := hcl_sub (hmem_R₀ β hβ t ht_cl)
      have hf_at : HasDerivAt f (deriv f ((t : ℂ) * β)) ((t : ℂ) * β) :=
        (hf.differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt
      have hlin : HasDerivAt (fun b : ℂ => (t : ℂ) * b) (t : ℂ) β := by
        simpa using (hasDerivAt_id β).const_mul (t : ℂ)
      have hcomp := hf_at.comp β hlin
      have hprod := (hasDerivAt_id β).mul hcomp
      refine hprod.congr_deriv ?_
      simp only [Function.comp_apply, id_eq]; ring)
  refine hleib.2.congr_deriv ?_
  have hftc : ∫ t in (0 : ℝ)..1, (f ((t : ℂ) * β₀) + β₀ * ((t : ℂ) * deriv f ((t : ℂ) * β₀))) =
      ((1 : ℝ) : ℂ) * f (((1 : ℝ) : ℂ) * β₀) - ((0 : ℝ) : ℂ) * f (((0 : ℝ) : ℂ) * β₀) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (t : ℂ) * f ((t : ℂ) * β₀))
      (f' := fun t : ℝ => f ((t : ℂ) * β₀) + β₀ * ((t : ℂ) * deriv f ((t : ℂ) * β₀)))
      (fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hm : (t : ℂ) * β₀ ∈ ball (0 : ℂ) R := hcl_sub (hmem_R₀ β₀ (mem_ball_self hr_pos) t ht)
        have hf_at : HasDerivAt f (deriv f ((t : ℂ) * β₀)) ((t : ℂ) * β₀) :=
          (hf.differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt
        have ht_at : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * β₀) β₀ t := by
          simpa using ht_at.mul_const β₀
        have hcomp' : HasDerivAt (fun s : ℝ => f ((s : ℂ) * β₀)) (deriv f ((t : ℂ) * β₀) * β₀) t :=
          HasDerivAt.comp t hf_at hlin
        have hprod := ht_at.mul hcomp'
        refine hprod.congr_deriv ?_
        ring)
      hleib.1
  simpa using hftc

end VariationalGronwall

/-! ### Section B: Complex Moebius Polynomial Flow on |beta| < 1/2 -/

section ComplexMobiusFlow

lemma hasDerivWithinAt_critPoly_of_ode_complex_u2 {n : ℕ} (hn : 2 ≤ n) (β : ℂ)
    {γ : ℝ → Fin (n - 1) → ℂ} {S : Set ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (β • remCoeffs (γ s)) S s) (k : ℕ) :
    HasDerivWithinAt (fun t => (critPoly (γ t)).coeff k)
      (β * (critRHS (n - 1) (critPoly (γ s))).coeff k) S s := by
  have hfd := ((differentiable_critPoly_coeff_u2 hn k (γ s)).hasFDerivAt).restrictScalars ℝ
  have hcomp := hfd.comp_hasDerivWithinAt s hγ
  refine hcomp.congr_deriv ?_
  change fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) (γ s) (β • remCoeffs (γ s)) = _
  rw [map_smul, smul_eq_mul, fderiv_critPoly_remCoeffs_u2 hn (γ s) k]

noncomputable def critVF_complex (m : ℕ) (β : ℂ) (y : Fin m → ℂ) : Fin m → ℂ :=
  fun k => β * (critRHS m (monicPoly m y)).coeff k

lemma contDiff_critVF_complex_u2 (m : ℕ) (β : ℂ) : ContDiff ℂ 1 (critVF_complex m β) := by
  rw [contDiff_pi]
  intro k
  unfold critVF_complex
  refine contDiff_const.mul ?_
  have h1 : ∀ r, ContDiff ℂ 2 (fun y : Fin m → ℂ => (monicPoly m y).coeff r) := by
    intro r
    simp_rw [coeff_monicPoly_u2]
    split_ifs
    · exact contDiff_const
    · exact contDiff_apply ℂ ℂ _
    · exact contDiff_const
  have hder : ∀ r, ContDiff ℂ 2 (fun y : Fin m → ℂ => (derivative (monicPoly m y)).coeff r) := by
    intro r; simp_rw [coeff_derivative]; exact (h1 (r + 1)).mul contDiff_const
  have hRHS_eq : (fun y : Fin m → ℂ => (critRHS m (monicPoly m y)).coeff k) =
      fun y => -((X ^ 2 * derivative (monicPoly m y)).coeff k) +
        ((C (m : ℂ) * X - C ((monicPoly m y).coeff (m - 1))) * monicPoly m y).coeff k := by
    ext y; simp [critRHS]
  rw [hRHS_eq]
  have h2 : ContDiff ℂ 2 (fun y : Fin m → ℂ =>
      -((X ^ 2 * derivative (monicPoly m y)).coeff k) +
        ((C (m : ℂ) * X - C ((monicPoly m y).coeff (m - 1))) * monicPoly m y).coeff k) := by
    refine (contDiff_coeff_mul_u2 (fun _ => contDiff_const) hder k).neg.add
      (contDiff_coeff_mul_u2 (fun r => ?_) h1 k)
    simp_rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    exact contDiff_const.sub (by split_ifs <;> [exact h1 (m - 1); exact contDiff_const])
  exact h2.of_le (by norm_num)

noncomputable def mobiusC (β v : ℂ) (s : ℝ) : ℂ :=
  v / (1 - (s : ℂ) * β * v)

lemma norm_one_sub_ge_half_u2 {β v : ℂ} {s : ℝ}
    (hβ : ‖β‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ ‖1 - (s : ℂ) * β * v‖ := by
  have hprod : ‖(s : ℂ) * β * v‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc s * ‖β‖ * ‖v‖ ≤ 1 * (1 / 2) * 1 := by
          refine mul_le_mul (mul_le_mul hs.2 hβ (norm_nonneg _) zero_le_one) hv (norm_nonneg _) (by positivity)
      _ = 1 / 2 := by ring
  have htri := norm_sub_norm_le (1 : ℂ) ((s : ℂ) * β * v)
  rw [norm_one] at htri
  linarith

lemma mobiusC_denom_ne_zero_u2 {β v : ℂ} {s : ℝ}
    (hβ : ‖β‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    1 - (s : ℂ) * β * v ≠ 0 := by
  intro h0
  have := norm_one_sub_ge_half_u2 hβ hv hs
  rw [h0, norm_zero] at this
  linarith

lemma norm_mobiusC_le_two_u2 {β v : ℂ} {s : ℝ}
    (hβ : ‖β‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖mobiusC β v s‖ ≤ 2 := by
  rw [mobiusC, norm_div]
  have hden := norm_one_sub_ge_half_u2 hβ hv hs
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma hasDerivAt_mobiusC_u2 {β v : ℂ} {s : ℝ} (hden : 1 - (s : ℂ) * β * v ≠ 0) :
    HasDerivAt (mobiusC β v) (β * (mobiusC β v s) ^ 2) s := by
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ) * β * v) (-(β * v)) s := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
    have hmul : HasDerivAt (fun t : ℝ => (t : ℂ) * β * v) (β * v) s := by
      simpa [mul_assoc] using (ht.mul_const β).mul_const v
    exact hmul.const_sub 1
  have h2 := (hasDerivAt_const s v).div h1 hden
  refine h2.congr_deriv ?_
  simp only [mobiusC]
  field_simp [hden]
  ring

lemma critPoly_eq_mobiusC_of_ode_u2 {n : ℕ} (hn : 2 ≤ n) {β : ℂ} (hβ : ‖β‖ ≤ 1 / 2)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) 1)
    {γ : ℝ → Fin (n - 1) → ℂ}
    (hγ_ode : ∀ s ∈ Icc (0 : ℝ) s₁,
      HasDerivWithinAt γ (β • remCoeffs (γ s)) (Icc 0 s₁) s)
    {v : Fin (n - 1) → ℂ} (hv : ∀ j, ‖v j‖ ≤ 1)
    (hinit : critPoly (γ 0) = ∏ j : Fin (n - 1), (X - C (v j))) :
    ∀ s ∈ Icc (0 : ℝ) s₁, critPoly (γ s) = ∏ j : Fin (n - 1), (X - C (mobiusC β (v j) s)) := by
  let Mpoly : ℝ → ℂ[X] := fun s => ∏ j : Fin (n - 1), (X - C (mobiusC β (v j) s))
  let cvec : ℝ → Fin (n - 1) → ℂ := fun s k => (critPoly (γ s)).coeff k
  let mvec : ℝ → Fin (n - 1) → ℂ := fun s k => (Mpoly s).coeff k
  have hc_mon : ∀ s, (critPoly (γ s)).Monic := fun s => Matrix.charpoly_monic _
  have hc_deg : ∀ s, (critPoly (γ s)).natDegree = n - 1 := by
    intro s; rw [critPoly, critPolyOfPoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hm_mon : ∀ s, (Mpoly s).Monic := fun s => monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hm_deg : ∀ s, (Mpoly s).natDegree = n - 1 := by
    intro s; rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]; simp
  have hc_deriv : ∀ s ∈ Icc (0 : ℝ) s₁,
      HasDerivWithinAt cvec (critVF_complex (n - 1) β (cvec s)) (Icc 0 s₁) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]
    intro k
    have h1 := hasDerivWithinAt_critPoly_of_ode_complex_u2 hn β (hγ_ode s hs) k
    have hmp : monicPoly (n - 1) (cvec s) = critPoly (γ s) :=
      monicPoly_of_monic_u2 (hc_mon s) (hc_deg s)
    have hder_eq : critVF_complex (n - 1) β (cvec s) k =
        β * (critRHS (n - 1) (critPoly (γ s))).coeff k := by
      dsimp only [critVF_complex]; rw [hmp]
    rw [hder_eq]; exact h1
  have hm_deriv : ∀ s ∈ Icc (0 : ℝ) s₁,
      HasDerivAt mvec (critVF_complex (n - 1) β (mvec s)) s := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 hs₁.2⟩
    rw [hasDerivAt_pi]
    intro k
    have h1 := hasDerivAt_prod_X_sub_C_of_sq_u2 Finset.univ (w := fun j => mobiusC β (v j))
      (c := β) (s := s) (fun j _ => hasDerivAt_mobiusC_u2 (mobiusC_denom_ne_zero_u2 hβ (hv j) hs01)) k
    have hmp : monicPoly (n - 1) (mvec s) = Mpoly s :=
      monicPoly_of_monic_u2 (hm_mon s) (hm_deg s)
    have hcm1 : (Mpoly s).coeff (n - 1 - 1) = -∑ j : Fin (n - 1), mobiusC β (v j) s := by
      have := prod_X_sub_C_coeff_sub_one_u2 Finset.univ (fun j : Fin (n - 1) => mobiusC β (v j) s)
        (by simp; omega)
      simpa [Mpoly] using this
    refine h1.congr_deriv ?_
    simp only [critVF_complex, hmp, critRHS, Finset.card_univ, Fintype.card_fin, hcm1, map_neg,
      sub_neg_eq_add]
    rfl
  have hc_cont : ContinuousOn cvec (Icc 0 s₁) := fun s hs => (hc_deriv s hs).continuousWithinAt
  have hm_cont : ContinuousOn mvec (Icc 0 s₁) := fun s hs => (hm_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
  let B : ℝ := max (max B₁ B₂) 1
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff_u2 (contDiff_critVF_complex_u2 (n - 1) β) 0 B
  have huniq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => critVF_complex (n - 1) β) (s := fun _ => closedBall 0 B)
    (f := cvec) (g := mvec) (K := K) (a := 0) (b := s₁)
    (fun _ _ => hK)
    hc_cont
    (fun s hs => by
      have hs_cl : s ∈ Icc (0 : ℝ) s₁ := Ico_subset_Icc_self hs
      have hsub_nhds : Icc s s₁ ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
      exact ((hc_deriv s hs_cl).mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds)
    (fun s hs => by
      rw [mem_closedBall_zero_iff]
      exact le_trans (hB₁ s (Ico_subset_Icc_self hs)) (le_trans (le_max_left _ _) (le_max_left _ _)))
    hm_cont
    (fun s hs => (hm_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => by
      rw [mem_closedBall_zero_iff]
      exact le_trans (hB₂ s (Ico_subset_Icc_self hs)) (le_trans (le_max_right _ _) (le_max_left _ _)))
    (by
      ext k
      dsimp only [cvec, mvec, Mpoly]
      rw [hinit]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      simp [mobiusC])
  intro s hs
  have heq : cvec s = mvec s := huniq hs
  change critPoly (γ s) = Mpoly s
  rw [← monicPoly_of_monic_u2 (hc_mon s) (hc_deg s), ← monicPoly_of_monic_u2 (hm_mon s) (hm_deg s)]
  exact congr_arg (monicPoly (n - 1)) heq

lemma exists_complex_mobius_flow_u2 {n : ℕ} (hn : 2 ≤ n) (F : ℂ[X])
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFcv : ∀ x : ℂ, F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1) :
    ∃ (R : ℝ) (α : ℂ → Fin (n - 1) → ℂ),
      0 ≤ R ∧
      α 0 = coeffsOf_u2 n F ∧
      (∀ β ∈ closedBall (0 : ℂ) (1 / 2), ‖α β‖ ≤ R) ∧
      (∀ β ∈ ball (0 : ℂ) (1 / 2), HasDerivAt α (remCoeffs (α β)) β) := by
  let a₀ : Fin (n - 1) → ℂ := coeffsOf_u2 n F
  have hpolyF : polyOf a₀ = F := polyOf_coeffsOf_u2 hn hFm hFd hFc
  obtain ⟨cF, hcF⟩ := exists_roots_prod_of_monic_u2 (monic_monicDeriv_u2 hn hFm hFd) (natDegree_monicDeriv_u2 hn hFm hFd)
  let v : Fin (n - 1) → ℂ := fun j => F.eval (cF j)
  have hv : ∀ j, ‖v j‖ ≤ 1 := by
    intro j
    apply hFcv (cF j)
    have h1 : (monicDeriv n F).eval (cF j) = 0 := by
      rw [hcF, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [monicDeriv, eval_mul, eval_C] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  have hcritF : critPoly a₀ = ∏ j : Fin (n - 1), (X - C (v j)) := by
    change critPolyOfPoly n (polyOf a₀) = _
    rw [hpolyF, critPolyOfPoly_eq_prod_u2 hn hFm hFd hcF]
  obtain ⟨R, hR_nn, hR_bound⟩ := exists_coeff_bound_of_critVal_bound_u2 hn (by norm_num : (0 : ℝ) ≤ 2)
  have hR1_nn : 0 ≤ R + 1 := by linarith
  have ha₀_norm : ‖a₀‖ ≤ R := by
    apply hR_bound a₀
    intro c hc
    rw [hpolyF] at hc ⊢
    exact le_trans (hFcv c hc) (by norm_num)
  have hrem_cd1 : ContDiff ℂ 1 (remCoeffs (n := n)) := (contDiff_remCoeffs_u2 hn).of_le (by norm_num)
  obtain ⟨K₀, hK₀⟩ := lipschitzOnWith_closedBall_of_contDiff_u2 hrem_cd1 0 (R + 1)
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : Fin (n - 1) → ℂ) (R + 1)).exists_bound_of_continuousOn
    hrem_cd1.continuous.continuousOn
  let L : NNReal := ⟨max L₀ 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hexists_γ : ∀ β ∈ closedBall (0 : ℂ) (1 / 2),
      ∃ γ : ℝ → Fin (n - 1) → ℂ,
        γ 0 = a₀ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ R) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (β • remCoeffs (γ t)) (Icc 0 1) t) := by
    intro β hβ
    rw [mem_closedBall_zero_iff] at hβ
    let V_cut : (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := fun a => β • remCoeffs (clampVec (R + 1) a)
    have hV_bound : ∀ a, ‖V_cut a‖ ≤ L := by
      intro a
      rw [norm_smul]
      have h1 : ‖remCoeffs (clampVec (R + 1) a)‖ ≤ L :=
        le_trans (hL₀ _ (clampVec_mem_closedBall_u2 hR1_nn a)) (le_max_left _ _)
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) h1
    have hV_lip : LipschitzWith (K₀ * 2) V_cut := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      rw [dist_eq_norm, ← smul_sub, norm_smul]
      have h1 := hK₀.dist_le_mul _ (clampVec_mem_closedBall_u2 hR1_nn a) _ (clampVec_mem_closedBall_u2 hR1_nn b)
      have h2 := (lipschitzWith_clampVec_u2 (m := n - 1) hR1_nn).dist_le_mul a b
      rw [dist_eq_norm] at h1
      calc ‖β‖ * ‖remCoeffs (clampVec (R + 1) a) - remCoeffs (clampVec (R + 1) b)‖
          ≤ 1 * ((K₀ : ℝ) * (2 * dist a b)) :=
            mul_le_mul (by linarith) (le_trans h1 (mul_le_mul_of_nonneg_left h2 K₀.coe_nonneg))
              (norm_nonneg _) zero_le_one
        _ = ((K₀ * 2 : NNReal) : ℝ) * dist a b := by push_cast; ring
    have hPL : IsPicardLindelof (fun _ => V_cut) (tmin := (0 : ℝ)) (tmax := 1)
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ a₀ L 0 L (K₀ * 2) := by
      refine IsPicardLindelof.of_time_independent (fun x _ => hV_bound x) hV_lip.lipschitzOnWith ?_
      simp
    obtain ⟨γ_fs, hγ_fix⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
    let γ : ℝ → Fin (n - 1) → ℂ := γ_fs.compProj
    have hγ_cont : Continuous γ := ODE.FunSpace.continuous_compProj γ_fs
    have hγ_picard : ∀ t ∈ Icc (0 : ℝ) 1, γ t = ODE.picard (fun _ => V_cut) 0 a₀ γ t := by
      intro t ht
      have h1 := congr_arg (fun f : ODE.FunSpace _ _ _ _ => f.compProj t) hγ_fix
      dsimp only [γ]
      rw [← h1, ODE.FunSpace.compProj_apply, ODE.FunSpace.next_apply, projIcc_of_mem _ ht]
    have hγ0 : γ 0 = a₀ := by
      rw [hγ_picard 0 (left_mem_Icc.mpr zero_le_one), ODE.picard_apply₀]
    have hγ_deriv_cut : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (V_cut (γ s)) (Icc 0 1) s := by
      intro s hs
      have hpic := ODE.hasDerivWithinAt_picard_Icc (E := Fin (n - 1) → ℂ)
        (f := fun _ => V_cut) (tmin := 0) (tmax := 1) (t₀ := 0) (u := univ)
        (left_mem_Icc.mpr zero_le_one)
        (hV_lip.continuous.comp _root_.continuous_snd).continuousOn
        hγ_cont.continuousOn (fun _ _ => mem_univ _) a₀ hs
      exact hpic.congr (fun t ht => hγ_picard t ht) (hγ_picard s hs)
    let S_good : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | ∀ t ∈ Icc 0 s, ‖γ t‖ ≤ R + 1}
    have h0_mem : (0 : ℝ) ∈ S_good := by
      refine ⟨left_mem_Icc.mpr zero_le_one, fun t ht => ?_⟩
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0, hγ0]; linarith
    have hS_bdd : BddAbove S_good := ⟨1, fun s hs => hs.1.2⟩
    let s₁ : ℝ := sSup S_good
    have hs₁_mem_Icc : s₁ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨le_csSup hS_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ (fun s hs => hs.1.2)⟩
    have hs₁_mem_S : s₁ ∈ S_good := by
      refine ⟨hs₁_mem_Icc, fun t ht => ?_⟩
      by_cases hts : t < s₁
      · obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hts
        exact hs_mem.2 t ⟨ht.1, le_of_lt hs_gt⟩
      · have hteq : t = s₁ := le_antisymm ht.2 (not_lt.mp hts)
        subst hteq
        by_contra hgt
        push Not at hgt
        have hev : ∀ᶠ u in nhds s₁, R + 1 < ‖γ u‖ :=
          hγ_cont.norm.continuousAt.eventually (Ioi_mem_nhds hgt)
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ_pos, hδ⟩ := hev
        obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (sub_lt_self s₁ hδ_pos)
        have hdist_s : dist s s₁ < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hS_bdd hs_mem))]
          linarith
        have h1 := hδ hdist_s
        have h2 := hs_mem.2 s ⟨hs_mem.1.1, le_rfl⟩
        linarith
    have hγ_ode_s₁ : ∀ s ∈ Icc (0 : ℝ) s₁, HasDerivWithinAt γ (β • remCoeffs (γ s)) (Icc 0 s₁) s := by
      intro s hs
      have hs_01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 hs₁_mem_Icc.2⟩
      have h1 := (hγ_deriv_cut s hs_01).mono (Icc_subset_Icc_right hs₁_mem_Icc.2)
      have hclamp : V_cut (γ s) = β • remCoeffs (γ s) := by
        dsimp only [V_cut]; rw [clampVec_of_norm_le_u2 (hs₁_mem_S.2 s hs)]
      rwa [hclamp] at h1
    have hcrit_s₁ := critPoly_eq_mobiusC_of_ode_u2 hn hβ hs₁_mem_Icc hγ_ode_s₁ hv (by rw [hγ0]; exact hcritF)
    have hnorm_s₁ : ∀ s ∈ Icc (0 : ℝ) s₁, ‖γ s‖ ≤ R := by
      intro s hs
      apply hR_bound (γ s)
      intro c hc
      obtain ⟨cs, hcs⟩ := exists_roots_prod_of_monic_u2
        (monic_monicDeriv_u2 hn (monic_polyOf_u2 hn (γ s)) (natDegree_polyOf_u2 hn (γ s)))
        (natDegree_monicDeriv_u2 hn (monic_polyOf_u2 hn (γ s)) (natDegree_polyOf_u2 hn (γ s)))
      have hc_mem : ∃ i : Fin (n - 1), c = cs i := by
        have h1 : (monicDeriv n (polyOf (γ s))).eval c = 0 := by
          rw [monicDeriv, eval_mul, eval_C, hc, mul_zero]
        rw [hcs, eval_prod, Finset.prod_eq_zero_iff] at h1
        obtain ⟨i, _, hi⟩ := h1
        exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
      obtain ⟨i, rfl⟩ := hc_mem
      have hprod := critPolyOfPoly_eq_prod_u2 hn (monic_polyOf_u2 hn (γ s)) (natDegree_polyOf_u2 hn (γ s)) hcs
      have hev : (critPoly (γ s)).eval ((polyOf (γ s)).eval (cs i)) = 0 := by
        change (critPolyOfPoly n (polyOf (γ s))).eval _ = 0
        rw [hprod, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [hcrit_s₁ s hs, eval_prod, Finset.prod_eq_zero_iff] at hev
      obtain ⟨j, _, hj⟩ := hev
      have hval : (polyOf (γ s)).eval (cs i) = mobiusC β (v j) s := sub_eq_zero.mp (by simpa using hj)
      rw [hval]
      exact norm_mobiusC_le_two_u2 hβ (hv j) ⟨hs.1, le_trans hs.2 hs₁_mem_Icc.2⟩
    have hs₁_one : s₁ = 1 := by
      by_contra hne1
      have hlt1 : s₁ < 1 := lt_of_le_of_ne hs₁_mem_Icc.2 hne1
      have hlt : ‖γ s₁‖ < R + 1 := by linarith [hnorm_s₁ s₁ ⟨hs₁_mem_Icc.1, le_rfl⟩]
      have hev : ∀ᶠ u in nhds s₁, ‖γ u‖ < R + 1 :=
        hγ_cont.norm.continuousAt.eventually (Iio_mem_nhds hlt)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      let s₂ : ℝ := min 1 (s₁ + δ / 2)
      have hs₂_gt : s₁ < s₂ := lt_min hlt1 (by linarith)
      have hs₂_mem : s₂ ∈ S_good := by
        refine ⟨⟨le_trans hs₁_mem_Icc.1 (le_of_lt hs₂_gt), min_le_left _ _⟩, fun t ht => ?_⟩
        by_cases hts : t ≤ s₁
        · exact hs₁_mem_S.2 t ⟨ht.1, hts⟩
        · have hdist : dist t s₁ < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (not_le.mp hts))]
            have : t ≤ s₁ + δ / 2 := le_trans ht.2 (min_le_right _ _)
            linarith
          exact le_of_lt (hδ hdist)
      exact not_lt_of_ge (le_csSup hS_bdd hs₂_mem) hs₂_gt
    rw [hs₁_one] at hnorm_s₁ hγ_ode_s₁
    exact ⟨γ, hγ0, hnorm_s₁, hγ_ode_s₁⟩
  let γ_fun : ℂ → ℝ → Fin (n - 1) → ℂ := fun β =>
    if hβ : β ∈ closedBall (0 : ℂ) (1 / 2) then Classical.choose (hexists_γ β hβ) else fun _ => a₀
  have hγ_spec : ∀ β (hβ : β ∈ closedBall (0 : ℂ) (1 / 2)),
      γ_fun β 0 = a₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖γ_fun β t‖ ≤ R) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (γ_fun β) (β • remCoeffs (γ_fun β t)) (Icc 0 1) t) := by
    intro β hβ
    simp only [γ_fun, dif_pos hβ]
    exact Classical.choose_spec (hexists_γ β hβ)
  let α : ℂ → Fin (n - 1) → ℂ := fun β => γ_fun β 1
  have hα0 : α 0 = a₀ := by
    have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) (1 / 2) := mem_closedBall_self (by norm_num)
    have hspec := hγ_spec 0 h0_mem
    have hderiv0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (γ_fun 0) 0 (Icc 0 1) t := by
      intro t ht; simpa using hspec.2.2 t ht
    have hconst : γ_fun 0 1 = γ_fun 0 0 :=
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hderiv0 t ht).differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv0 t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
          simp)
        (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    rw [← hspec.1]; exact hconst
  let G : ℂ × (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := fun p => remCoeffs p.2
  have hG_cd2 : ContDiff ℂ 2 G := (contDiff_remCoeffs_u2 hn).comp contDiff_snd
  have hG_cd1 : ContDiff ℂ 1 G := hG_cd2.of_le (by norm_num)
  have hG'_cd1 : ContDiff ℂ 1 (fderiv ℂ G) := hG_cd2.fderiv_right (by norm_num)
  let S_comp : Set (ℂ × (Fin (n - 1) → ℂ)) := closedBall (0 : ℂ) (1 / 2) ×ˢ closedBall (0 : Fin (n - 1) → ℂ) R
  have hS_sub : S_comp ⊆ closedBall (0 : ℂ × (Fin (n - 1) → ℂ)) (max (1 / 2) R) := by
    intro p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (le_trans (mem_closedBall_zero_iff.mp hp.1) (le_max_left _ _))
      (le_trans (mem_closedBall_zero_iff.mp hp.2) (le_max_right _ _))
  obtain ⟨L_G, hL_G⟩ := lipschitzOnWith_closedBall_of_contDiff_u2 hG_cd1 0 (max (1 / 2) R)
  obtain ⟨L_D, hL_D⟩ := lipschitzOnWith_closedBall_of_contDiff_u2 hG'_cd1 0 (max (1 / 2) R)
  obtain ⟨M_G0, hM_G0⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
    hG_cd1.continuous.continuousOn
  obtain ⟨M_D0, hM_D0⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
    hG'_cd1.continuous.continuousOn
  refine ⟨R, α, hR_nn.le, hα0, fun β hβ => (hγ_spec β hβ).2.1 1 (right_mem_Icc.mpr zero_le_one), ?_⟩
  intro β₀ hβ₀
  exact hasDerivAt_radial_ode_solution_u2 (G := G) (r₁ := 1 / 2) (C := R) (by norm_num) hR_nn.le
    (le_max_right M_G0 0) (le_max_right M_D0 0)
    (fun p _ => hG_cd1.differentiable (by simp) p)
    (fun p hp => le_trans (hM_G0 p hp) (le_max_left _ _))
    (fun p hp => le_trans (hM_D0 p hp) (le_max_left _ _))
    (hL_G.mono hS_sub) (hL_D.mono hS_sub)
    (fun β hβ => (hγ_spec β hβ).1)
    (fun β hβ t ht => (hγ_spec β hβ).2.1 t ht)
    (fun β hβ t ht => (hγ_spec β hβ).2.2 t ht)
    hβ₀

lemma complex_flow_eq_P1_u2 {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {F : ℂ[X]} (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    {P : ℝ → ℂ[X]} (hP0 : P 0 = F)
    (hflow : ∀ s ∈ Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Icc 0 1) s)
    {α : ℂ → Fin (n - 1) → ℂ} (hα0 : α 0 = coeffsOf_u2 n F)
    (hα_deriv : ∀ β ∈ ball (0 : ℂ) (1 / 2), HasDerivAt α (remCoeffs (α β)) β) :
    polyOf (α (Complex.I * (τ : ℂ))) = P 1 := by
  have hPc : ∀ s ∈ Icc (0 : ℝ) 1, (P s).coeff (n - 1) = 0 := by
    have hderiv0 : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ => (P t).coeff (n - 1)) 0 (Icc 0 1) s := by
      intro s hs
      have h1 := (hflow s hs).2.2 (n - 1)
      have hrem0 : ((P s) ^ 2 % derivative (P s)).coeff (n - 1) = 0 := by
        rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff_u2 hn (hflow s hs).1 (hflow s hs).2.1]
        have hmon := monic_monicDeriv_u2 hn (hflow s hs).1 (hflow s hs).2.1
        have hdeg := natDegree_monicDeriv_u2 hn (hflow s hs).1 (hflow s hs).2.1
        by_cases h0 : (P s) ^ 2 %ₘ monicDeriv n (P s) = 0
        · rw [h0, coeff_zero]
        · have hlt : ((P s) ^ 2 %ₘ monicDeriv n (P s)).natDegree < n - 1 := by
            rw [← hdeg]
            exact (natDegree_lt_iff_degree_lt h0).mpr
              (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
          exact coeff_eq_zero_of_natDegree_lt hlt
      rwa [hrem0, mul_zero] at h1
    intro s hs
    have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hderiv0 t ht).differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv0 t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        simp)
      hs (left_mem_Icc.mpr zero_le_one)
    rw [hconst, hP0, hFc]
  let f₁ : ℝ → Fin (n - 1) → ℂ := fun s => coeffsOf_u2 n (P s)
  let f₂ : ℝ → Fin (n - 1) → ℂ := fun s => α ((s : ℂ) * (Complex.I * (τ : ℂ)))
  let V : (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := fun a => (Complex.I * (τ : ℂ)) • remCoeffs a
  have hf₁_ode : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f₁ (V (f₁ s)) (Icc 0 1) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]
    intro k
    have hpoly : polyOf (f₁ s) = P s := polyOf_coeffsOf_u2 hn (hflow s hs).1 (hflow s hs).2.1 (hPc s hs)
    have h1 := (hflow s hs).2.2 k
    simpa [f₁, V, remCoeffs, coeffsOf_u2, hpoly] using h1
  have hf₂_ode : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (V (f₂ s)) s := by
    intro s hs
    have hmem : (s : ℂ) * (Complex.I * (τ : ℂ)) ∈ ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball_zero_iff, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
        Complex.norm_real, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg hτ.le, one_mul]
      calc s * τ ≤ 1 * τ := mul_le_mul_of_nonneg_right hs.2 hτ.le
        _ < 1 / 2 := by linarith
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * (Complex.I * (τ : ℂ))) (Complex.I * (τ : ℂ)) s := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const (Complex.I * (τ : ℂ))
    have hfd := ((hα_deriv _ hmem).hasFDerivAt).restrictScalars ℝ
    have hcomp := hfd.comp_hasDerivAt s hlin
    refine hcomp.congr_deriv ?_
    change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (remCoeffs (f₂ s))) (Complex.I * (τ : ℂ)) = V (f₂ s)
    simp [V]
  have hf₁_cont : ContinuousOn f₁ (Icc 0 1) := fun s hs => (hf₁_ode s hs).continuousWithinAt
  have hf₂_cont : ContinuousOn f₂ (Icc 0 1) := fun s hs => (hf₂_ode s hs).continuousAt.continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₁_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₂_cont
  let B : ℝ := max (max B₁ B₂) 1
  have hrem_cd1 : ContDiff ℂ 1 (remCoeffs (n := n)) := (contDiff_remCoeffs_u2 hn).of_le (by norm_num)
  have hV_cd : ContDiff ℂ 1 V := hrem_cd1.const_smul (Complex.I * (τ : ℂ))
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff_u2 hV_cd 0 B
  have huniq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => V) (s := fun _ => closedBall 0 B)
    (f := f₁) (g := f₂) (K := K) (a := 0) (b := 1)
    (fun _ _ => hK)
    hf₁_cont
    (fun s hs => by
      have hs_cl : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
      have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
      exact ((hf₁_ode s hs_cl).mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds)
    (fun s hs => by
      rw [mem_closedBall_zero_iff]
      exact le_trans (hB₁ s (Ico_subset_Icc_self hs)) (le_trans (le_max_left _ _) (le_max_left _ _)))
    hf₂_cont
    (fun s hs => (hf₂_ode s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => by
      rw [mem_closedBall_zero_iff]
      exact le_trans (hB₂ s (Ico_subset_Icc_self hs)) (le_trans (le_max_right _ _) (le_max_left _ _)))
    (by simp [f₁, f₂, hP0, hα0])
  have h1 : f₁ 1 = f₂ 1 := huniq (right_mem_Icc.mpr zero_le_one)
  have hpoly1 : polyOf (f₁ 1) = P 1 :=
    polyOf_coeffsOf_u2 hn (hflow 1 (right_mem_Icc.mpr zero_le_one)).1
      (hflow 1 (right_mem_Icc.mpr zero_le_one)).2.1 (hPc 1 (right_mem_Icc.mpr zero_le_one))
  rw [← hpoly1, h1]
  simp [f₂]

end ComplexMobiusFlow

/-! ### Section C: Quotient Polynomial qPoly and Regularity -/

section QuotientPoly

noncomputable def qPoly (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  C ((n : ℂ)⁻¹) * (p ^ 2 /ₘ monicDeriv n p)

lemma sq_eq_mod_add_derivative_mul_qPoly_u2 {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    p ^ 2 = p ^ 2 % derivative p + derivative p * qPoly n p := by
  have hdiv := Polynomial.modByMonic_add_div (p ^ 2) (monicDeriv n p)
  have hmod : p ^ 2 % derivative p = p ^ 2 %ₘ monicDeriv n p := by
    rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff_u2 hn hm hd]
  rw [hmod]
  conv_lhs => rw [← hdiv]
  congr 1
  unfold qPoly monicDeriv
  ring

lemma natDegree_divByMonic_monicDeriv_le_u2 {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (p ^ 2 /ₘ monicDeriv n p).natDegree ≤ n + 1 := by
  have hmon := monic_monicDeriv_u2 hn hm hd
  have hdeg := natDegree_monicDeriv_u2 hn hm hd
  have h1 := Polynomial.natDegree_divByMonic (p ^ 2) hmon
  have hsq : (p ^ 2).natDegree = 2 * n := by rw [Polynomial.natDegree_pow, hd]
  rw [h1, hsq, hdeg]
  omega

lemma natDegree_qPoly_le_u2 {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (qPoly n p).natDegree ≤ n + 1 := by
  unfold qPoly
  exact le_trans (natDegree_C_mul_le _ _) (natDegree_divByMonic_monicDeriv_le_u2 hn hm hd)

lemma contDiff_qPoly_coeff_u2 {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : ℕ, ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (qPoly n (polyOf a)).coeff k) := by
  let qraw : (Fin (n - 1) → ℂ) → ℂ[X] := fun a => (polyOf a) ^ 2 /ₘ monicDeriv n (polyOf a)
  have hqraw : ∀ d : ℕ, ∀ k : ℕ, n + 2 - d ≤ k →
      ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (qraw a).coeff k) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have h0 : (fun a : Fin (n - 1) → ℂ => (qraw a).coeff k) = fun _ => 0 := by
        ext a
        apply coeff_eq_zero_of_natDegree_lt
        dsimp only [qraw]
        have := natDegree_divByMonic_monicDeriv_le_u2 hn (monic_polyOf_u2 hn a) (natDegree_polyOf_u2 hn a)
        omega
      rw [h0]
      exact contDiff_const
    | succ d ih =>
      intro k hk
      by_cases hk_ge : n + 2 - d ≤ k
      · exact ih k hk_ge
      · have heq : (fun a : Fin (n - 1) → ℂ => (qraw a).coeff k) =
            fun a => (polyOf a * polyOf a).coeff ((n - 1) + k) -
              ∑ j ∈ Finset.range (n - 1), (monicDeriv n (polyOf a)).coeff j * (qraw a).coeff ((n - 1) + k - j) := by
          ext a
          rw [← sq]
          have hm := monic_polyOf_u2 hn a
          have hd := natDegree_polyOf_u2 hn a
          have hmon := monic_monicDeriv_u2 hn hm hd
          have hdeg := natDegree_monicDeriv_u2 hn hm hd
          have hdiv := Polynomial.modByMonic_add_div ((polyOf a) ^ 2) (monicDeriv n (polyOf a))
          have hrem0 : ((polyOf a) ^ 2 %ₘ monicDeriv n (polyOf a)).coeff ((n - 1) + k) = 0 := by
            by_cases h0 : (polyOf a) ^ 2 %ₘ monicDeriv n (polyOf a) = 0
            · rw [h0, coeff_zero]
            · have hlt : ((polyOf a) ^ 2 %ₘ monicDeriv n (polyOf a)).natDegree < n - 1 := by
                rw [← hdeg]
                exact (natDegree_lt_iff_degree_lt h0).mpr
                  (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
              exact coeff_eq_zero_of_natDegree_lt (by omega)
          have hcoeff := congr_arg (fun P : ℂ[X] => P.coeff ((n - 1) + k)) hdiv
          rw [coeff_add, hrem0, zero_add] at hcoeff
          rw [← hcoeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
            (monicDeriv n (polyOf a)).coeff i * (qraw a).coeff j)]
          have hsub : Finset.range (n - 1 + k + 1) =
              (Finset.range (n - 1) ∪ {n - 1}) ∪ Finset.Ico n (n - 1 + k + 1) := by
            ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
            omega
          rw [hsub, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
          · have htop : (monicDeriv n (polyOf a)).coeff (n - 1) = 1 := by
              rw [← hdeg]; exact hmon.leadingCoeff
            have htail : ∑ x ∈ Finset.Ico n (n - 1 + k + 1),
                (monicDeriv n (polyOf a)).coeff x * (qraw a).coeff (n - 1 + k - x) = 0 := by
              apply Finset.sum_eq_zero
              intro x hx
              rw [Finset.mem_Ico] at hx
              rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
            rw [htop, one_mul, Nat.add_sub_cancel_left, htail, add_zero]
            ring
          · rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
          · rw [Finset.disjoint_left]
            intro x hx hx2
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hx
            rw [Finset.mem_Ico] at hx2
            omega
        rw [heq]
        refine (contDiff_coeff_mul_u2 (contDiff_polyOf_coeff_u2 hn) (contDiff_polyOf_coeff_u2 hn) ((n - 1) + k)).sub ?_
        refine ContDiff.sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hmd : ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (monicDeriv n (polyOf a)).coeff j) := by
          simp_rw [coeff_monicDeriv_u2]
          exact contDiff_const.mul ((contDiff_polyOf_coeff_u2 hn (j + 1)).mul contDiff_const)
        exact hmd.mul (ih ((n - 1) + k - j) (by omega))
  intro k
  simp_rw [qPoly, coeff_C_mul]
  exact contDiff_const.mul (hqraw (n + 2) k (by omega))

end QuotientPoly

/-! ### Section D: Regularity of Q and Source Flow Phi_beta(z) -/

section SourceFlowAndU

lemma norm_le_of_eval_le_u2 {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hm : p.Monic) (hd : p.natDegree = n)
    {R B : ℝ} (hR : 0 ≤ R) (hcoeff : ∀ k < n, ‖p.coeff k‖ ≤ R) {w : ℂ} (hw : ‖p.eval w‖ ≤ B) :
    ‖w‖ ≤ max 1 ((n : ℝ) * R + B) := by
  by_cases hw1 : ‖w‖ ≤ 1
  · exact le_trans hw1 (le_max_left _ _)
  · push Not at hw1
    have hw_pos : 0 < ‖w‖ := lt_trans zero_lt_one hw1
    have hpow_pos : 0 < ‖w‖ ^ (n - 1) := pow_pos hw_pos _
    have heval : p.eval w = w ^ n + ∑ k ∈ Finset.range n, p.coeff k * w ^ k := by
      rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ, ← hd, hm.coeff_natDegree, one_mul, add_comm]
    have hwn : ‖w‖ ^ n ≤ B + ∑ k ∈ Finset.range n, R * ‖w‖ ^ (n - 1) := by
      have h1 : w ^ n = p.eval w - ∑ k ∈ Finset.range n, p.coeff k * w ^ k := by
        rw [heval]; ring
      calc ‖w‖ ^ n = ‖w ^ n‖ := (norm_pow w n).symm
        _ ≤ ‖p.eval w‖ + ‖∑ k ∈ Finset.range n, p.coeff k * w ^ k‖ := by
            rw [h1]; exact norm_sub_le _ _
        _ ≤ B + ∑ k ∈ Finset.range n, ‖p.coeff k * w ^ k‖ :=
            add_le_add hw (norm_sum_le _ _)
        _ ≤ B + ∑ k ∈ Finset.range n, R * ‖w‖ ^ (n - 1) := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
            rw [Finset.mem_range] at hk
            rw [norm_mul, norm_pow]
            exact mul_le_mul (hcoeff k hk)
              (pow_le_pow_right₀ hw1.le (by omega)) (by positivity) hR
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hwn
    have hpow_eq : ‖w‖ ^ n = ‖w‖ * ‖w‖ ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have h1_le : 1 ≤ ‖w‖ ^ (n - 1) := one_le_pow₀ hw1.le
    have hB_le : B ≤ B * ‖w‖ ^ (n - 1) := by
      have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) hw
      nlinarith
    have hle : ‖w‖ * ‖w‖ ^ (n - 1) ≤ ((n : ℝ) * R + B) * ‖w‖ ^ (n - 1) := by
      nlinarith
    exact le_trans (le_of_mul_le_mul_right hle hpow_pos) (le_max_right _ _)

lemma contDiffOn_qPoly_eval_u2 {n : ℕ} (hn : 2 ≤ n) {α : ℂ → Fin (n - 1) → ℂ}
    (hα_deriv : ∀ β ∈ ball (0 : ℂ) (1 / 2), HasDerivAt α (remCoeffs (α β)) β) :
    ContDiffOn ℂ 2 (fun p : ℂ × ℂ => (qPoly n (polyOf (α p.1))).eval p.2) (ball (0 : ℂ) (1 / 2) ×ˢ univ) ∧
    ContDiffOn ℂ 2 (fun p : ℂ × ℂ => (qPoly n (polyOf (α p.1))).derivative.eval p.2) (ball (0 : ℂ) (1 / 2) ×ˢ univ) := by
  have hα_diff : DifferentiableOn ℂ α (ball (0 : ℂ) (1 / 2)) :=
    fun β hβ => (hα_deriv β hβ).differentiableAt.differentiableWithinAt
  have hα_cd2 : ContDiffOn ℂ 2 α (ball (0 : ℂ) (1 / 2)) :=
    (hα_diff.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn
  refine ⟨?_, ?_⟩
  · have heq : (fun p : ℂ × ℂ => (qPoly n (polyOf (α p.1))).eval p.2) =
        fun p => ∑ k ∈ Finset.range (n + 2), (qPoly n (polyOf (α p.1))).coeff k * p.2 ^ k := by
      ext p
      have hlt : (qPoly n (polyOf (α p.1))).natDegree < n + 2 :=
        lt_of_le_of_lt (natDegree_qPoly_le_u2 hn (monic_polyOf_u2 hn (α p.1)) (natDegree_polyOf_u2 hn (α p.1))) (by omega)
      exact Polynomial.eval_eq_sum_range' hlt p.2
    rw [heq]
    refine ContDiffOn.sum fun k _ => ?_
    have hcoeff : ContDiffOn ℂ 2 (fun p : ℂ × ℂ => (qPoly n (polyOf (α p.1))).coeff k) (ball (0 : ℂ) (1 / 2) ×ˢ univ) :=
      ((contDiff_qPoly_coeff_u2 hn k).contDiffOn.comp (hα_cd2.comp contDiffOn_fst (fun p hp => hp.1)) (fun _ _ => mem_univ _))
    exact hcoeff.mul (contDiffOn_snd.pow k)
  · have heq : (fun p : ℂ × ℂ => (qPoly n (polyOf (α p.1))).derivative.eval p.2) =
        fun p => ∑ k ∈ Finset.range (n + 2), ((k + 1 : ℂ) * (qPoly n (polyOf (α p.1))).coeff (k + 1)) * p.2 ^ k := by
      ext p
      have hdeg : (qPoly n (polyOf (α p.1))).derivative.natDegree < n + 2 := by
        have h1 := natDegree_qPoly_le_u2 hn (monic_polyOf_u2 hn (α p.1)) (natDegree_polyOf_u2 hn (α p.1))
        have h2 := natDegree_derivative_le (p := qPoly n (polyOf (α p.1)))
        omega
      rw [Polynomial.eval_eq_sum_range' hdeg]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_derivative]; ring
    rw [heq]
    refine ContDiffOn.sum fun k _ => ?_
    have hcoeff : ContDiffOn ℂ 2 (fun p : ℂ × ℂ => (qPoly n (polyOf (α p.1))).coeff (k + 1)) (ball (0 : ℂ) (1 / 2) ×ˢ univ) :=
      ((contDiff_qPoly_coeff_u2 hn (k + 1)).contDiffOn.comp (hα_cd2.comp contDiffOn_fst (fun p hp => hp.1)) (fun _ _ => mem_univ _))
    exact (contDiffOn_const.mul hcoeff).mul (contDiffOn_snd.pow k)

lemma lip_bounds_of_contDiffOn_box_u2 {Q : ℂ × ℂ → ℂ}
    (hQ_cd2 : ContDiffOn ℂ 2 Q (ball (0 : ℂ) (1 / 2) ×ˢ univ))
    {r₁ C : ℝ} (hr₁ : r₁ < 1 / 2) :
    ∃ (M_G M_D : ℝ) (L_G L_D : ℝ≥0), 0 ≤ M_G ∧ 0 ≤ M_D ∧
      (∀ p ∈ closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) C, ‖Q p‖ ≤ M_G) ∧
      (∀ p ∈ closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) C, ‖fderiv ℂ Q p‖ ≤ M_D) ∧
      LipschitzOnWith L_G Q (closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) C) ∧
      LipschitzOnWith L_D (fderiv ℂ Q) (closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) C) := by
  let S_box : Set (ℂ × ℂ) := closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) C
  have hS_sub : S_box ⊆ ball (0 : ℂ) (1 / 2) ×ˢ univ :=
    prod_mono (closedBall_subset_ball hr₁) (subset_univ _)
  have hS_comp : IsCompact S_box := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hS_conv : Convex ℝ S_box := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hopen : IsOpen (ball (0 : ℂ) (1 / 2) ×ˢ (univ : Set ℂ)) := isOpen_ball.prod isOpen_univ
  have hQ_cont : ContinuousOn Q S_box := hQ_cd2.continuousOn.mono hS_sub
  have hQ'_cd1 : ContDiffOn ℂ 1 (fderiv ℂ Q) (ball (0 : ℂ) (1 / 2) ×ˢ univ) := by
    have h1 := hQ_cd2.fderivWithin hopen.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact h1.congr fun p hp => (fderivWithin_of_isOpen hopen hp).symm
  have hQ'_cont : ContinuousOn (fun p => ‖fderiv ℂ Q p‖) S_box :=
    (hQ'_cd1.continuousOn.mono hS_sub).norm
  have hQ''_cont : ContinuousOn (fun p => ‖fderiv ℂ (fderiv ℂ Q) p‖) S_box := by
    have h1 := hQ'_cd1.continuousOn_fderivWithin hopen.uniqueDiffOn (by norm_num)
    exact ((h1.mono hS_sub).congr fun p hp => (fderivWithin_of_isOpen hopen (hS_sub hp)).symm).norm
  obtain ⟨M_G0, hM_G0⟩ := hS_comp.exists_bound_of_continuousOn hQ_cont
  obtain ⟨M_D0, hM_D0⟩ := hS_comp.exists_bound_of_continuousOn hQ'_cont
  obtain ⟨M_D2, hM_D2⟩ := hS_comp.exists_bound_of_continuousOn hQ''_cont
  have hMD0_le : ∀ p ∈ S_box, ‖fderiv ℂ Q p‖ ≤ M_D0 := fun p hp => by
    have := hM_D0 p hp; rwa [Real.norm_of_nonneg (norm_nonneg (fderiv ℂ Q p))] at this
  have hMD2_le : ∀ p ∈ S_box, ‖fderiv ℂ (fderiv ℂ Q) p‖ ≤ M_D2 := fun p hp => by
    have := hM_D2 p hp; rwa [Real.norm_of_nonneg (ContinuousLinearMap.opNorm_nonneg (fderiv ℂ (fderiv ℂ Q) p))] at this
  let L_G : ℝ≥0 := ⟨max M_D0 0, le_max_right _ _⟩
  let L_D : ℝ≥0 := ⟨max M_D2 0, le_max_right _ _⟩
  refine ⟨max M_G0 0, max M_D0 0, L_G, L_D, le_max_right _ _, le_max_right _ _,
    fun p hp => le_trans (hM_G0 p hp) (le_max_left _ _),
    fun p hp => le_trans (hMD0_le p hp) (le_max_left _ _), ?_, ?_⟩
  · refine hS_conv.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun p hp => (hQ_cd2.differentiableOn (by norm_num) p (hS_sub hp)).differentiableAt
        (hopen.mem_nhds (hS_sub hp)) |>.restrictScalars ℝ)
      (fun p hp => ?_)
    have h1 : ‖fderiv ℝ Q p‖ ≤ ‖fderiv ℂ Q p‖ := by
      have hdiff : DifferentiableAt ℂ Q p :=
        (hQ_cd2.differentiableOn (by norm_num) p (hS_sub hp)).differentiableAt (hopen.mem_nhds (hS_sub hp))
      rw [hdiff.hasFDerivAt.restrictScalars ℝ |>.fderiv]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℂ Q p)) fun x => (fderiv ℂ Q p).le_opNorm x
    exact NNReal.coe_le_coe.mp (le_trans h1 (le_trans (hMD0_le p hp) (le_max_left _ _)))
  · refine hS_conv.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun p hp => (hQ'_cd1.differentiableOn (by norm_num) p (hS_sub hp)).differentiableAt
        (hopen.mem_nhds (hS_sub hp)) |>.restrictScalars ℝ)
      (fun p hp => ?_)
    have h1 : ‖fderiv ℝ (fderiv ℂ Q) p‖ ≤ ‖fderiv ℂ (fderiv ℂ Q) p‖ := by
      have hdiff : DifferentiableAt ℂ (fderiv ℂ Q) p :=
        (hQ'_cd1.differentiableOn (by norm_num) p (hS_sub hp)).differentiableAt (hopen.mem_nhds (hS_sub hp))
      rw [hdiff.hasFDerivAt.restrictScalars ℝ |>.fderiv]
      exact ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg (fderiv ℂ (fderiv ℂ Q) p))
        fun x => (fderiv ℂ (fderiv ℂ Q) p).le_opNorm x
    exact NNReal.coe_le_coe.mp (le_trans h1 (le_trans (hMD2_le p hp) (le_max_left _ _)))

lemma hasDerivWithinAt_eval_polyOf_flow_u2 {n : ℕ} (hn : 2 ≤ n)
    {α : ℂ → Fin (n - 1) → ℂ}
    (hα_deriv : ∀ β ∈ ball (0 : ℂ) (1 / 2), HasDerivAt α (remCoeffs (α β)) β)
    {β : ℂ} (hβ : β ∈ ball (0 : ℂ) (1 / 2))
    {φ : ℝ → ℂ} {S : Set ℝ} {t : ℝ} {φ' : ℂ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hφ : HasDerivWithinAt φ φ' S t) :
    HasDerivWithinAt (fun s : ℝ => (polyOf (α ((s : ℂ) * β))).eval (φ s))
      (β * ((polyOf (α ((t : ℂ) * β))) ^ 2 % derivative (polyOf (α ((t : ℂ) * β)))).eval (φ t) +
        (polyOf (α ((t : ℂ) * β))).derivative.eval (φ t) * φ') S t := by
  let F_ : ℂ → ℂ[X] := fun b => polyOf (α b)
  have hF_mon : ∀ b, (F_ b).Monic := fun b => monic_polyOf_u2 hn (α b)
  have hF_deg : ∀ b, (F_ b).natDegree = n := fun b => natDegree_polyOf_u2 hn (α b)
  have htβ : (t : ℂ) * β ∈ ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff] at hβ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg β) ht.2) hβ
  have hrem0_ge : ∀ m : ℕ, n - 1 ≤ m →
      ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).coeff m = 0 := by
    intro m hm
    rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff_u2 hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))]
    have hmon := monic_monicDeriv_u2 hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
    have hdeg := natDegree_monicDeriv_u2 hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
    by_cases h0 : (F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β)) = 0
    · rw [h0, coeff_zero]
    · have hlt : ((F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β))).natDegree < n - 1 := by
        rw [← hdeg]
        exact (natDegree_lt_iff_degree_lt h0).mpr
          (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff_deriv : ∀ k : ℕ, HasDerivWithinAt (fun s : ℝ => (F_ ((s : ℂ) * β)).coeff k)
      (β * ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).coeff k) S t := by
    intro k
    simp_rw [F_, coeff_polyOf_u2 hn]
    split_ifs with hkn hk
    · rw [hrem0_ge k (by omega), mul_zero]; exact hasDerivWithinAt_const t S 1
    · have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * β) β t := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const β
      have hcomp := ((hasDerivAt_pi.mp (hα_deriv _ htβ)) ⟨k, hk⟩).comp t hlin
      refine (hcomp.hasDerivWithinAt).congr_deriv ?_
      dsimp only [remCoeffs]; ring
    · rw [hrem0_ge k (by omega), mul_zero]; exact hasDerivWithinAt_const t S 0
  have heval_eq : (fun s : ℝ => (F_ ((s : ℂ) * β)).eval (φ s)) =
      fun s : ℝ => ∑ k ∈ Finset.range (n + 1), (F_ ((s : ℂ) * β)).coeff k * (φ s) ^ k := by
    ext s
    have hlt : (F_ ((s : ℂ) * β)).natDegree < n + 1 := by rw [hF_deg]; omega
    exact Polynomial.eval_eq_sum_range' hlt (φ s)
  change HasDerivWithinAt (fun s : ℝ => (F_ ((s : ℂ) * β)).eval (φ s)) _ S t
  rw [heval_eq]
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.range (n + 1)) fun k _ =>
    (hcoeff_deriv k).mul (hφ.pow k)
  refine hsum.congr_deriv ?_
  have hrem_eval : ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).eval (φ t) =
      ∑ k ∈ Finset.range (n + 1),
        ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).coeff k * (φ t) ^ k := by
    apply Polynomial.eval_eq_sum_range'
    rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff_u2 hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))]
    have hmon := monic_monicDeriv_u2 hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
    have hdeg := natDegree_monicDeriv_u2 hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
    by_cases h0 : (F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β)) = 0
    · rw [h0, natDegree_zero]; omega
    · have hlt : ((F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β))).natDegree < n - 1 := by
        rw [← hdeg]
        exact (natDegree_lt_iff_degree_lt h0).mpr
          (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
      omega
  have hder_eval : (F_ ((t : ℂ) * β)).derivative.eval (φ t) =
      ∑ k ∈ Finset.range (n + 1), (F_ ((t : ℂ) * β)).coeff k * ((k : ℂ) * (φ t) ^ (k - 1)) := by
    have hlt_der : (F_ ((t : ℂ) * β)).derivative.natDegree < n + 1 := by
      have h1 := natDegree_derivative_le (p := F_ ((t : ℂ) * β))
      rw [hF_deg] at h1; omega
    rw [Polynomial.eval_eq_sum_range' hlt_der]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    conv_lhs => rw [Finset.sum_range_succ]
    have htop : (F_ ((t : ℂ) * β)).derivative.coeff n = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      have h1 := natDegree_derivative_le (p := F_ ((t : ℂ) * β))
      rw [hF_deg] at h1; omega
    rw [htop, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_derivative]; push_cast; ring
  rw [hrem_eval, hder_eval, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.pow_apply]; ring

lemma exists_source_flow_single_u2 {n : ℕ} (hn : 2 ≤ n) {F : ℂ[X]}
    (hFm : F.Monic) (hFd : F.natDegree = n)
    {R : ℝ} (hR_nn : 0 ≤ R) {α : ℂ → Fin (n - 1) → ℂ}
    (hF0 : polyOf (α 0) = F)
    (hα_bound : ∀ β ∈ closedBall (0 : ℂ) (1 / 2), ‖α β‖ ≤ R)
    (hα_deriv : ∀ β ∈ ball (0 : ℂ) (1 / 2), HasDerivAt α (remCoeffs (α β)) β)
    {β : ℂ} (hβ : β ∈ ball (0 : ℂ) (1 / 3)) {z : ℂ} (hz : ‖F.eval z‖ ≤ 3) :
    let F_ : ℂ → ℂ[X] := fun b => polyOf (α b)
    let Q : ℂ × ℂ → ℂ := fun p => (qPoly n (F_ p.1)).eval p.2
    let B_φ : ℝ → ℝ := fun r => max 1 ((n : ℝ) * R + 3 / (1 - 3 * r))
    ∃ φ : ℝ → ℂ,
      φ 0 = z ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖φ t‖ ≤ B_φ ‖β‖) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (F_ ((t : ℂ) * β)).eval (φ t) = F.eval z / (1 - (t : ℂ) * β * F.eval z)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (β * Q ((t : ℂ) * β, φ t)) (Icc 0 1) t) := by
  intro F_ Q B_φ
  have hF_mon : ∀ b, (F_ b).Monic := fun b => monic_polyOf_u2 hn (α b)
  have hF_deg : ∀ b, (F_ b).natDegree = n := fun b => natDegree_polyOf_u2 hn (α b)
  have hQ_cd2 : ContDiffOn ℂ 2 Q (ball (0 : ℂ) (1 / 2) ×ˢ univ) :=
    (contDiffOn_qPoly_eval_u2 hn hα_deriv).1
  have hβ_lt : ‖β‖ < 1 / 3 := mem_ball_zero_iff.mp hβ
  have hβ_half : β ∈ ball (0 : ℂ) (1 / 2) := mem_ball_zero_iff.mpr (by linarith)
  let r₁ : ℝ := max ‖β‖ (1 / 4)
  have hr₁_lt : r₁ < 1 / 2 := max_lt (by linarith) (by norm_num)
  let C_φ : ℝ := B_φ ‖β‖ + 1
  have hB_nn : 0 ≤ B_φ ‖β‖ := le_trans zero_le_one (le_max_left _ _)
  have hC_φ_nn : 0 ≤ C_φ := by linarith
  obtain ⟨M_Q, _, L_Q, _, _, _, hM_Q, _, hL_Q, _⟩ := lip_bounds_of_contDiffOn_box_u2 hQ_cd2 hr₁_lt (C := C_φ)
  let V : ℝ → ℂ → ℂ := fun t w => β * Q ((t : ℂ) * β, clampC C_φ w)
  let L_V : ℝ≥0 := ⟨max (‖β‖ * M_Q) 1, le_trans zero_le_one (le_max_right _ _)⟩
  let K_V : ℝ≥0 := ⟨‖β‖, norm_nonneg β⟩ * (L_Q * 2)
  have htβ_mem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * β ∈ closedBall (0 : ℂ) r₁ := by
    intro t ht
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg β) ht.2) (le_max_left _ _)
  have hV_cont : ContinuousOn (fun p : ℝ × ℂ => V p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    refine continuousOn_const.mul ?_
    refine hQ_cd2.continuousOn.comp ?_ (fun p hp => ⟨closedBall_subset_ball hr₁_lt (htβ_mem p.1 hp.1), mem_univ _⟩)
    exact (Complex.continuous_ofReal.comp _root_.continuous_fst |>.mul continuous_const).prodMk
      ((lipschitzWith_clampC_u2 hC_φ_nn).continuous.comp _root_.continuous_snd) |>.continuousOn
  have hV_lip : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzOnWith K_V (V t) (closedBall z L_V) := by
    intro t ht
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro w₁ _ w₂ _
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    have h1 := hL_Q.dist_le_mul ((t : ℂ) * β, clampC C_φ w₁)
      ⟨htβ_mem t ht, mem_closedBall_zero_iff.mpr (norm_clampC_le_u2 hC_φ_nn w₁)⟩
      ((t : ℂ) * β, clampC C_φ w₂)
      ⟨htβ_mem t ht, mem_closedBall_zero_iff.mpr (norm_clampC_le_u2 hC_φ_nn w₂)⟩
    rw [dist_eq_norm] at h1
    have hdist_prod : dist ((t : ℂ) * β, clampC C_φ w₁) ((t : ℂ) * β, clampC C_φ w₂) ≤
        2 * dist w₁ w₂ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact (lipschitzWith_clampC_u2 hC_φ_nn).dist_le_mul w₁ w₂
    have hK_eq : (K_V : ℝ) = ‖β‖ * ((L_Q : ℝ) * 2) := by
      dsimp only [K_V]; push_cast; rfl
    rw [hK_eq]
    calc ‖β‖ * ‖Q ((t : ℂ) * β, clampC C_φ w₁) - Q ((t : ℂ) * β, clampC C_φ w₂)‖
        ≤ ‖β‖ * ((L_Q : ℝ) * (2 * dist w₁ w₂)) :=
          mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left hdist_prod L_Q.coe_nonneg))
            (norm_nonneg β)
      _ = ‖β‖ * ((L_Q : ℝ) * 2) * dist w₁ w₂ := by ring
  have hV_cont_t : ∀ w ∈ closedBall z L_V, ContinuousOn (V · w) (Icc 0 1) := by
    intro w _
    refine continuousOn_const.mul (hQ_cd2.continuousOn.comp ?_
      (fun t ht => ⟨closedBall_subset_ball hr₁_lt (htβ_mem t ht), mem_univ _⟩))
    exact ((Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const).continuousOn
  have hV_norm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall z L_V, ‖V t w‖ ≤ L_V := by
    intro t ht w _
    rw [norm_mul]
    have h1 := hM_Q ((t : ℂ) * β, clampC C_φ w)
      ⟨htβ_mem t ht, mem_closedBall_zero_iff.mpr (norm_clampC_le_u2 hC_φ_nn w)⟩
    exact le_trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg β)) (le_max_left _ _)
  have hPL : IsPicardLindelof V (tmin := (0 : ℝ)) (tmax := 1)
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ z L_V 0 L_V K_V :=
    ⟨hV_lip, hV_cont_t, hV_norm, by simp⟩
  obtain ⟨φ_fs, hφ_fix⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
  let φ : ℝ → ℂ := φ_fs.compProj
  have hφ_cont : Continuous φ := ODE.FunSpace.continuous_compProj φ_fs
  have hφ_picard : ∀ t ∈ Icc (0 : ℝ) 1, φ t = ODE.picard V 0 z φ t := by
    intro t ht
    have h1 := congr_arg (fun f : ODE.FunSpace _ _ _ _ => f.compProj t) hφ_fix
    dsimp only [φ]
    rw [← h1, ODE.FunSpace.compProj_apply, ODE.FunSpace.next_apply, projIcc_of_mem _ ht]
  have hφ0 : φ 0 = z := by rw [hφ_picard 0 (left_mem_Icc.mpr zero_le_one), ODE.picard_apply₀]
  have hφ_deriv_cut : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (V s (φ s)) (Icc 0 1) s := by
    intro s hs
    have hpic := ODE.hasDerivWithinAt_picard_Icc (E := ℂ) (f := V) (tmin := 0) (tmax := 1)
      (t₀ := 0) (u := univ) (left_mem_Icc.mpr zero_le_one) hV_cont hφ_cont.continuousOn
      (fun _ _ => mem_univ _) z hs
    exact hpic.congr (fun t ht => hφ_picard t ht) (hφ_picard s hs)
  have hcons : ∀ {s₁ : ℝ}, s₁ ∈ Icc (0 : ℝ) 1 → (∀ t ∈ Icc (0 : ℝ) s₁, ‖φ t‖ ≤ C_φ) →
      ∀ t ∈ Icc (0 : ℝ) s₁, (F_ ((t : ℂ) * β)).eval (φ t) = F.eval z / (1 - (t : ℂ) * β * F.eval z) := by
    intro s₁ hs₁ hle
    let H : ℝ → ℂ := fun t => (F_ ((t : ℂ) * β)).eval (φ t)
    let m : ℝ → ℂ := fun t => F.eval z / (1 - (t : ℂ) * β * F.eval z)
    have hden : ∀ t ∈ Icc (0 : ℝ) 1, 1 - (t : ℂ) * β * F.eval z ≠ 0 := by
      intro t ht h0
      have hprod : ‖(t : ℂ) * β * F.eval z‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        calc t * ‖β‖ * ‖F.eval z‖ ≤ 1 * ‖β‖ * 3 := by
              refine mul_le_mul (mul_le_mul ht.2 le_rfl (norm_nonneg _) zero_le_one) hz (norm_nonneg _) (by positivity)
          _ < 1 := by linarith
      have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * β * F.eval z)
      rw [h0, norm_zero, norm_one] at htri
      linarith
    have hH_ode : ∀ t ∈ Icc (0 : ℝ) s₁, HasDerivWithinAt H (β * (H t) ^ 2) (Icc 0 s₁) t := by
      intro t ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hs₁.2⟩
      have hφ_t : HasDerivWithinAt φ (β * Q ((t : ℂ) * β, φ t)) (Icc 0 s₁) t := by
        have h1 := (hφ_deriv_cut t ht01).mono (Icc_subset_Icc_right hs₁.2)
        have hc : V t (φ t) = β * Q ((t : ℂ) * β, φ t) := by
          dsimp only [V]; rw [clampC_of_norm_le_u2 (hle t ht)]
        rwa [hc] at h1
      have h1 := hasDerivWithinAt_eval_polyOf_flow_u2 hn hα_deriv hβ_half ht01 hφ_t
      refine h1.congr_deriv ?_
      have hsq := congr_arg (fun P : ℂ[X] => P.eval (φ t))
        (sq_eq_mod_add_derivative_mul_qPoly_u2 hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β)))
      simp only [eval_pow, eval_add, eval_mul] at hsq
      dsimp only [H, Q, F_] at hsq ⊢
      rw [hsq]; ring
    have hm_ode : ∀ t ∈ Icc (0 : ℝ) s₁, HasDerivAt m (β * (m t) ^ 2) t := fun t ht =>
      hasDerivAt_mobiusC_u2 (hden t ⟨ht.1, le_trans ht.2 hs₁.2⟩)
    have hH_cont : ContinuousOn H (Icc 0 s₁) := fun t ht => (hH_ode t ht).continuousWithinAt
    have hm_cont : ContinuousOn m (Icc 0 s₁) := fun t ht => (hm_ode t ht).continuousAt.continuousWithinAt
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
    obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
    let B : ℝ := max (max B₁ B₂) 1
    have hsq_cd : ContDiff ℂ 1 (fun y : ℂ => β * y ^ 2) := contDiff_const.mul (contDiff_id.pow 2)
    obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff_u2 hsq_cd 0 B
    have huniq := ODE_solution_unique_of_mem_Icc_right
      (v := fun _ (y : ℂ) => β * y ^ 2) (s := fun _ => closedBall 0 B)
      (f := H) (g := m) (K := K) (a := 0) (b := s₁)
      (fun _ _ => hK) hH_cont
      (fun s hs => by
        have hs_cl : s ∈ Icc (0 : ℝ) s₁ := Ico_subset_Icc_self hs
        have hsub_nhds : Icc s s₁ ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
        exact ((hH_ode s hs_cl).mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds)
      (fun s hs => mem_closedBall_zero_iff.mpr (le_trans (hB₁ s (Ico_subset_Icc_self hs)) (le_trans (le_max_left _ _) (le_max_left _ _))))
      hm_cont
      (fun s hs => (hm_ode s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (fun s hs => mem_closedBall_zero_iff.mpr (le_trans (hB₂ s (Ico_subset_Icc_self hs)) (le_trans (le_max_right _ _) (le_max_left _ _))))
      (by simp [H, m, hφ0, F_, hF0])
    intro t ht; exact huniq ht
  have hz_norm : ‖z‖ ≤ B_φ ‖β‖ := by
    have hcoeff : ∀ k < n, ‖F.coeff k‖ ≤ R := by
      intro k hk
      rw [← hF0, coeff_polyOf_u2 hn]
      split_ifs with hkn hk'
      · omega
      · exact le_trans (norm_le_pi_norm (α 0) ⟨k, hk'⟩) (hα_bound 0 (mem_closedBall_self (by norm_num)))
      · rw [norm_zero]; exact hR_nn
    have h3_le : (3 : ℝ) ≤ 3 / (1 - 3 * ‖β‖) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 - 3 * ‖β‖)]
      nlinarith [norm_nonneg β]
    exact le_trans (norm_le_of_eval_le_u2 (by omega) hFm hFd hR_nn hcoeff hz)
      (max_le_max_left 1 (by linarith))
  let S_good : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | ∀ t ∈ Icc 0 s, ‖φ t‖ ≤ C_φ}
  have h0_mem : (0 : ℝ) ∈ S_good := by
    refine ⟨left_mem_Icc.mpr zero_le_one, fun t ht => ?_⟩
    rw [le_antisymm ht.2 ht.1, hφ0]; linarith
  have hS_bdd : BddAbove S_good := ⟨1, fun s hs => hs.1.2⟩
  let s₁ : ℝ := sSup S_good
  have hs₁_mem_Icc : s₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ (fun s hs => hs.1.2)⟩
  have hs₁_mem_S : s₁ ∈ S_good := by
    refine ⟨hs₁_mem_Icc, fun t ht => ?_⟩
    by_cases hts : t < s₁
    · obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hts
      exact hs_mem.2 t ⟨ht.1, le_of_lt hs_gt⟩
    · have hteq : t = s₁ := le_antisymm ht.2 (not_lt.mp hts)
      subst hteq
      by_contra hgt
      push Not at hgt
      have hev : ∀ᶠ u in nhds s₁, C_φ < ‖φ u‖ :=
        hφ_cont.norm.continuousAt.eventually (Ioi_mem_nhds hgt)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (sub_lt_self s₁ hδ_pos)
      have hdist_s : dist s s₁ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hS_bdd hs_mem))]
        linarith
      linarith [hδ hdist_s, hs_mem.2 s ⟨hs_mem.1.1, le_rfl⟩]
  have hnorm_s₁ : ∀ t ∈ Icc (0 : ℝ) s₁, ‖φ t‖ ≤ B_φ ‖β‖ := by
    intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hs₁_mem_Icc.2⟩
    have hev := hcons hs₁_mem_Icc hs₁_mem_S.2 t ht
    have hden_ge : 1 - 3 * ‖β‖ ≤ ‖1 - (t : ℂ) * β * F.eval z‖ := by
      have hprod : ‖(t : ℂ) * β * F.eval z‖ ≤ 3 * ‖β‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        calc t * ‖β‖ * ‖F.eval z‖ ≤ 1 * ‖β‖ * 3 := by
              refine mul_le_mul (mul_le_mul ht01.2 le_rfl (norm_nonneg _) zero_le_one) hz (norm_nonneg _) (by positivity)
          _ = 3 * ‖β‖ := by ring
      have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * β * F.eval z)
      rw [norm_one] at htri; linarith
    have hval_le : ‖(F_ ((t : ℂ) * β)).eval (φ t)‖ ≤ 3 / (1 - 3 * ‖β‖) := by
      rw [hev, norm_div]
      exact div_le_div₀ (by norm_num) hz (by linarith) hden_ge
    have hcoeff : ∀ k < n, ‖(F_ ((t : ℂ) * β)).coeff k‖ ≤ R := by
      intro k hk
      dsimp only [F_]
      rw [coeff_polyOf_u2 hn]
      split_ifs with hkn hk'
      · omega
      · have htβ_half : (t : ℂ) * β ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact le_trans (mul_le_of_le_one_left (norm_nonneg β) ht01.2) (by linarith)
        exact le_trans (norm_le_pi_norm (α ((t : ℂ) * β)) ⟨k, hk'⟩) (hα_bound _ htβ_half)
      · rw [norm_zero]; exact hR_nn
    exact norm_le_of_eval_le_u2 (by omega) (hF_mon _) (hF_deg _) hR_nn hcoeff hval_le
  have hs₁_one : s₁ = 1 := by
    by_contra hne1
    have hlt1 : s₁ < 1 := lt_of_le_of_ne hs₁_mem_Icc.2 hne1
    have hlt : ‖φ s₁‖ < C_φ := by linarith [hnorm_s₁ s₁ ⟨hs₁_mem_Icc.1, le_rfl⟩]
    have hev : ∀ᶠ u in nhds s₁, ‖φ u‖ < C_φ :=
      hφ_cont.norm.continuousAt.eventually (Iio_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let s₂ : ℝ := min 1 (s₁ + δ / 2)
    have hs₂_gt : s₁ < s₂ := lt_min hlt1 (by linarith)
    have hs₂_mem : s₂ ∈ S_good := by
      refine ⟨⟨le_trans hs₁_mem_Icc.1 (le_of_lt hs₂_gt), min_le_left _ _⟩, fun t ht => ?_⟩
      by_cases hts : t ≤ s₁
      · exact hs₁_mem_S.2 t ⟨ht.1, hts⟩
      · have hdist : dist t s₁ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (not_le.mp hts))]
          linarith [le_trans ht.2 (min_le_right _ _)]
        exact le_of_lt (hδ hdist)
    exact not_lt_of_ge (le_csSup hS_bdd hs₂_mem) hs₂_gt
  have hcons1 := hcons hs₁_mem_Icc hs₁_mem_S.2
  rw [hs₁_one] at hnorm_s₁ hcons1
  refine ⟨φ, hφ0, hnorm_s₁, hcons1, fun t ht => ?_⟩
  have h1 := hφ_deriv_cut t ht
  have hle_t : ‖φ t‖ ≤ C_φ := le_trans (hnorm_s₁ t ht) (by linarith)
  have hc : V t (φ t) = β * Q ((t : ℂ) * β, φ t) := by
    dsimp only [V]; rw [clampC_of_norm_le_u2 hle_t]
  rwa [hc] at h1

/-! ### Section E: Derivative Transport and Root-Sum Identity -/

lemma derivative_transport_identity_u2 {n : ℕ} (hn : 2 ≤ n) {F : ℂ[X]}
    {α : ℂ → Fin (n - 1) → ℂ}
    (hF0 : polyOf (α 0) = F)
    (hα_deriv : ∀ β ∈ ball (0 : ℂ) (1 / 2), HasDerivAt α (remCoeffs (α β)) β)
    {r : ℝ} (hr : r ∈ Icc (-3 : ℝ) 3)
    {β : ℂ} (hβ : β ∈ ball (0 : ℂ) (1 / 3))
    {z : ℂ} (hz_eq : F.eval z = (r : ℂ))
    {φ : ℝ → ℂ} (hφ0 : φ 0 = z)
    (hφ_cons : ∀ t ∈ Icc (0 : ℝ) 1, (polyOf (α ((t : ℂ) * β))).eval (φ t) = (r : ℂ) / (1 - (t : ℂ) * β * (r : ℂ)))
    (hφ_ode : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ (β * (qPoly n (polyOf (α ((t : ℂ) * β)))).eval (φ t)) (Icc 0 1) t) :
    let F_ : ℂ → ℂ[X] := fun b => polyOf (α b)
    let Q' : ℂ × ℂ → ℂ := fun p => (qPoly n (F_ p.1)).derivative.eval p.2
    let u_val : ℂ := Complex.exp ((1 / 2 : ℂ) * ∫ t in (0 : ℝ)..1, β * Q' ((t : ℂ) * β, φ t))
    (F_ β).derivative.eval (φ 1) * (1 - β * (r : ℂ)) ^ 2 * u_val ^ 2 = F.derivative.eval z := by
  intro F_ Q' u_val
  have hF_mon : ∀ b, (F_ b).Monic := fun b => monic_polyOf_u2 hn (α b)
  have hF_deg : ∀ b, (F_ b).natDegree = n := fun b => natDegree_polyOf_u2 hn (α b)
  have hQ'_cd2 : ContDiffOn ℂ 2 Q' (ball (0 : ℂ) (1 / 2) ×ˢ univ) :=
    (contDiffOn_qPoly_eval_u2 hn hα_deriv).2
  have hβ_half : β ∈ ball (0 : ℂ) (1 / 2) := ball_subset_ball (by norm_num) hβ
  let D : ℝ → ℂ := fun t => (F_ ((t : ℂ) * β)).derivative.eval (φ t)
  have hD_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt D
        (β * (2 * ((r : ℂ) / (1 - (t : ℂ) * β * (r : ℂ))) -
          Q' ((t : ℂ) * β, φ t)) * D t) (Icc 0 1) t := by
    intro t ht
    have htβ : (t : ℂ) * β ∈ ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball_zero_iff] at hβ_half ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg β) ht.2) hβ_half
    have hrem0_ge : ∀ m : ℕ, n - 1 ≤ m →
        ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).coeff m = 0 := by
      intro m hm
      rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff_u2 hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))]
      have hmon := monic_monicDeriv_u2 hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
      have hdeg := natDegree_monicDeriv_u2 hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
      by_cases h0 : (F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β)) = 0
      · rw [h0, coeff_zero]
      · have hlt : ((F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β))).natDegree < n - 1 := by
          rw [← hdeg]
          exact (natDegree_lt_iff_degree_lt h0).mpr
            (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hcoeff_deriv : ∀ k : ℕ, HasDerivWithinAt (fun s : ℝ => (F_ ((s : ℂ) * β)).derivative.coeff k)
        (β * ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).derivative.coeff k) (Icc 0 1) t := by
      intro k
      simp_rw [coeff_derivative]
      have hbase : HasDerivWithinAt (fun s : ℝ => (F_ ((s : ℂ) * β)).coeff (k + 1))
          (β * ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).coeff (k + 1)) (Icc 0 1) t := by
        simp_rw [F_, coeff_polyOf_u2 hn]
        split_ifs with hkn hk
        · rw [hrem0_ge (k + 1) (by omega), mul_zero]; exact hasDerivWithinAt_const t _ 1
        · have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * β) β t := by
            simpa using Complex.ofRealCLM.hasDerivAt.mul_const β
          have hcomp := ((hasDerivAt_pi.mp (hα_deriv _ htβ)) ⟨k + 1, hk⟩).comp t hlin
          refine (hcomp.hasDerivWithinAt).congr_deriv ?_
          dsimp only [remCoeffs]; ring
        · rw [hrem0_ge (k + 1) (by omega), mul_zero]; exact hasDerivWithinAt_const t _ 0
      refine (hbase.mul_const ((k : ℂ) + 1)).congr_deriv ?_; ring
    have heval_eq : D = fun s : ℝ => ∑ k ∈ Finset.range n, (F_ ((s : ℂ) * β)).derivative.coeff k * (φ s) ^ k := by
      ext s
      have hlt : (F_ ((s : ℂ) * β)).derivative.natDegree < n := by
        have h1 := natDegree_derivative_le (p := F_ ((s : ℂ) * β))
        rw [hF_deg] at h1; omega
      exact Polynomial.eval_eq_sum_range' hlt (φ s)
    rw [heval_eq]
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.range n) fun k _ =>
      (hcoeff_deriv k).mul ((hφ_ode t ht).pow k)
    refine hsum.congr_deriv ?_
    have hpoly_der := congr_arg Polynomial.derivative
      (sq_eq_mod_add_derivative_mul_qPoly_u2 hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β)))
    have hpoly_der' : 2 * F_ ((t : ℂ) * β) * (F_ ((t : ℂ) * β)).derivative =
        ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).derivative +
        (F_ ((t : ℂ) * β)).derivative.derivative * qPoly n (F_ ((t : ℂ) * β)) +
        (F_ ((t : ℂ) * β)).derivative * (qPoly n (F_ ((t : ℂ) * β))).derivative := by
      rw [derivative_pow, derivative_add, derivative_mul] at hpoly_der
      simpa [Nat.cast_ofNat, map_ofNat, pow_one, mul_assoc, add_assoc] using hpoly_der
    have hev_der := congr_arg (fun P : ℂ[X] => P.eval (φ t)) hpoly_der'
    simp only [eval_mul, eval_add, eval_ofNat] at hev_der
    have hrem'_eval : ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).derivative.eval (φ t) =
        ∑ k ∈ Finset.range n,
          ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).derivative.coeff k * (φ t) ^ k := by
      apply Polynomial.eval_eq_sum_range'
      refine lt_of_le_of_lt (natDegree_derivative_le (p := (F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β)))) ?_
      rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff_u2 hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))]
      have hmon := monic_monicDeriv_u2 hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
      have hdeg := natDegree_monicDeriv_u2 hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
      by_cases h0 : (F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β)) = 0
      · rw [h0, natDegree_zero]; omega
      · have hlt : ((F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β))).natDegree < n - 1 := by
          rw [← hdeg]
          exact (natDegree_lt_iff_degree_lt h0).mpr
            (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
        omega
    have hder2_eval : (F_ ((t : ℂ) * β)).derivative.derivative.eval (φ t) =
        ∑ k ∈ Finset.range n,
          (F_ ((t : ℂ) * β)).derivative.coeff k * ((k : ℂ) * (φ t) ^ (k - 1)) := by
      have hlt_der2 : (F_ ((t : ℂ) * β)).derivative.derivative.natDegree < n := by
        have h1 := natDegree_derivative_le (p := F_ ((t : ℂ) * β))
        have h2 := natDegree_derivative_le (p := (F_ ((t : ℂ) * β)).derivative)
        rw [hF_deg] at h1; omega
      rw [Polynomial.eval_eq_sum_range' hlt_der2]
      have hnd : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hnd, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
      conv_lhs => rw [hnd, Finset.sum_range_succ]
      have htop : (F_ ((t : ℂ) * β)).derivative.derivative.coeff (n - 1) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have h1 := natDegree_derivative_le (p := F_ ((t : ℂ) * β))
        have h2 := natDegree_derivative_le (p := (F_ ((t : ℂ) * β)).derivative)
        rw [hF_deg] at h1; omega
      rw [htop, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_derivative]; push_cast; ring
    have hsum_eq : ∑ k ∈ Finset.range n,
        (β * ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).derivative.coeff k * (φ t) ^ k +
          (F_ ((t : ℂ) * β)).derivative.coeff k * ((k : ℂ) * (φ t) ^ (k - 1) * (β * (qPoly n (F_ ((t : ℂ) * β))).eval (φ t)))) =
        β * (((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).derivative.eval (φ t) +
          (F_ ((t : ℂ) * β)).derivative.derivative.eval (φ t) * (qPoly n (F_ ((t : ℂ) * β))).eval (φ t)) := by
      rw [hrem'_eval, hder2_eval, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp only [Pi.pow_apply]
    change ∑ k ∈ Finset.range n,
        (β * ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).derivative.coeff k * (φ t) ^ k +
          (F_ ((t : ℂ) * β)).derivative.coeff k * ((k : ℂ) * (φ t) ^ (k - 1) * (β * (qPoly n (F_ ((t : ℂ) * β))).eval (φ t)))) = _
    rw [hsum_eq]
    have hFev := hφ_cons t ht
    have hDt : ∑ k ∈ Finset.range n, (F_ ((t : ℂ) * β)).derivative.coeff k * (φ t) ^ k =
        (F_ ((t : ℂ) * β)).derivative.eval (φ t) := (congr_fun heval_eq t).symm
    rw [hDt]
    dsimp only [D, Q', F_] at hev_der ⊢
    rw [hFev] at hev_der
    linear_combination β * hev_der.symm
  let g_int : ℝ → ℂ := fun s => β * Q' ((s : ℂ) * β, φ s)
  have hg_cont : ContinuousOn g_int (Icc 0 1) := by
    refine continuousOn_const.mul (hQ'_cd2.continuousOn.comp
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn.prodMk
        (fun s hs => (hφ_ode s hs).continuousWithinAt))
      (fun s hs => ⟨mem_ball_zero_iff.mpr (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2)
          (lt_trans (mem_ball_zero_iff.mp hβ) (by norm_num))), mem_univ _⟩))
  let E_fun : ℝ → ℂ := fun t => Complex.exp (∫ s in (0 : ℝ)..t, g_int s)
  let R_fun : ℝ → ℂ := fun t => D t * (1 - (t : ℂ) * β * (r : ℂ)) ^ 2 * E_fun t
  have hR_cont : ContinuousOn R_fun (Icc 0 1) := by
    have hD_cont : ContinuousOn D (Icc 0 1) := fun t ht => (hD_deriv t ht).continuousWithinAt
    have hE_cont : ContinuousOn E_fun (Icc 0 1) := by
      have hg_uIcc : ContinuousOn g_int (uIcc 0 1) := by rwa [Set.uIcc_of_le zero_le_one]
      have hint_cont : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, g_int s) (Icc 0 1) := by
        rw [← Set.uIcc_of_le zero_le_one]
        exact intervalIntegral.continuousOn_primitive_interval (hg_uIcc.integrableOn_compact isCompact_uIcc)
      exact hint_cont.cexp
    have hfac_cont : ContinuousOn (fun u : ℝ => (1 - (u : ℂ) * β * (r : ℂ)) ^ 2) (Icc 0 1) :=
      ((continuous_const.sub ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)).pow 2).continuousOn
    exact (hD_cont.mul hfac_cont).mul hE_cont
  have hR_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt R_fun 0 t := by
    intro t ht
    have ht_cl : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hD_at : HasDerivAt D (β * (2 * ((r : ℂ) / (1 - (t : ℂ) * β * (r : ℂ))) -
        Q' ((t : ℂ) * β, φ t)) * D t) t :=
      (hD_deriv t ht_cl).hasDerivAt hnhds
    have hE_at : HasDerivAt E_fun (g_int t * E_fun t) t := by
      have hsm := hg_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume) measurableSet_Icc t
      rw [nhdsWithin_eq_nhds.mpr hnhds] at hsm
      have hint : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, g_int s) (g_int t) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((hg_cont.mono (by rw [Set.uIcc_of_le ht_cl.1]; exact Icc_subset_Icc_right ht_cl.2)).intervalIntegrable)
          hsm
          (hg_cont.continuousAt hnhds)
      simpa [E_fun, mul_comm] using hint.cexp
    have hfac_at : HasDerivAt (fun u : ℝ => (1 - (u : ℂ) * β * (r : ℂ)) ^ 2)
        (2 * (1 - (t : ℂ) * β * (r : ℂ)) * (-(β * (r : ℂ)))) t := by
      have hlin : HasDerivAt (fun u : ℝ => (1 : ℂ) - (u : ℂ) * β * (r : ℂ)) (-(β * (r : ℂ))) t := by
        have ht1 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
        have hmul : HasDerivAt (fun u : ℝ => (u : ℂ) * β * (r : ℂ)) (β * (r : ℂ)) t := by
          simpa [mul_assoc] using (ht1.mul_const β).mul_const (r : ℂ)
        exact hmul.const_sub 1
      have hsq : (fun u : ℝ => (1 - (u : ℂ) * β * (r : ℂ)) ^ 2) =
          fun u : ℝ => (1 - (u : ℂ) * β * (r : ℂ)) * (1 - (u : ℂ) * β * (r : ℂ)) := by ext u; ring
      rw [hsq]
      exact (hlin.mul hlin).congr_deriv (by ring)
    have hprod := (hD_at.mul hfac_at).mul hE_at
    refine hprod.congr_deriv ?_
    have hden : 1 - (t : ℂ) * β * (r : ℂ) ≠ 0 := by
      intro h0
      have hprod_lt : ‖(t : ℂ) * β * (r : ℂ)‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ht_cl.1, Real.norm_eq_abs]
        calc t * ‖β‖ * |r| ≤ 1 * ‖β‖ * 3 := by
              refine mul_le_mul (mul_le_mul ht_cl.2 le_rfl (norm_nonneg _) zero_le_one) (abs_le.mpr hr) (abs_nonneg _) (by positivity)
          _ < 1 := by linarith [mem_ball_zero_iff.mp hβ]
      have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * β * (r : ℂ))
      rw [h0, norm_zero, norm_one] at htri; linarith
    have hden' : 1 - β * (r : ℂ) * (t : ℂ) ≠ 0 := by convert hden using 1; ring
    simp only [Pi.mul_apply, g_int]
    field_simp [hden, hden']
    ring
  have hR_const : R_fun 1 = R_fun 0 := by
    apply Complex.ext
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t => (R_fun t).re) (fun _ => 0) zero_lt_one
        (Complex.continuous_re.comp_continuousOn hR_cont)
        (fun t ht => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hR_deriv t ht)).congr_deriv (by simp))
      linarith
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t => (R_fun t).im) (fun _ => 0) zero_lt_one
        (Complex.continuous_im.comp_continuousOn hR_cont)
        (fun t ht => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hR_deriv t ht)).congr_deriv (by simp))
      linarith
  have hE1 : E_fun 1 = u_val ^ 2 := by
    dsimp only [E_fun, u_val, g_int]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hR0 : R_fun 0 = F.derivative.eval z := by
    simp [R_fun, D, E_fun, hφ0, F_, hF0]
  have hR1 : R_fun 1 = (F_ β).derivative.eval (φ 1) * (1 - β * (r : ℂ)) ^ 2 * u_val ^ 2 := by
    simp [R_fun, D, hE1]
  rw [← hR1, hR_const, hR0]

private lemma prove_H1_u_cont_u2 {n : ℕ} {R : ℝ} {F : ℂ[X]}
    {F_ : ℂ → ℂ[X]} {Q Q' : ℂ × ℂ → ℂ} {φ_fun : ℂ → ℂ → ℝ → ℂ}
    (hQ_cd2 : ContDiffOn ℂ 2 Q (ball (0 : ℂ) (1 / 2) ×ˢ univ))
    (hQ'_cd2 : ContDiffOn ℂ 2 Q' (ball (0 : ℂ) (1 / 2) ×ˢ univ))
    (hφ_spec : ∀ {β z : ℂ}, β ∈ ball (0 : ℂ) (1 / 3) → z ∈ {z : ℂ | ‖F.eval z‖ ≤ 3} →
      φ_fun β z 0 = z ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖φ_fun β z t‖ ≤ max 1 ((n : ℝ) * R + 3 / (1 - 3 * ‖β‖))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (F_ ((t : ℂ) * β)).eval (φ_fun β z t) = F.eval z / (1 - (t : ℂ) * β * F.eval z)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (φ_fun β z) (β * Q ((t : ℂ) * β, φ_fun β z t)) (Icc 0 1) t)) :
    ContinuousOn (Function.uncurry (fun β z =>
      Complex.exp (1 / 2 * ∫ t in (0 : ℝ)..1, β * Q' ((t : ℂ) * β, φ_fun β z t))))
      (ball (0 : ℂ) (1 / 3) ×ˢ {z : ℂ | ‖F.eval z‖ ≤ 3}) := by
  let Kset : Set ℂ := {z : ℂ | ‖F.eval z‖ ≤ 3}
  let B_φ : ℝ → ℝ := fun r => max 1 ((n : ℝ) * R + 3 / (1 - 3 * r))
  let J : ℂ → ℂ → ℂ := fun β z => ∫ t in (0 : ℝ)..1, β * Q' ((t : ℂ) * β, φ_fun β z t)
  let u : ℂ → ℂ → ℂ := fun β z => Complex.exp (1 / 2 * J β z)
  change ContinuousOn (Function.uncurry u) (ball (0 : ℂ) (1 / 3) ×ˢ Kset)
  intro p₀ hp₀
  rcases p₀ with ⟨β₀, z₀⟩
  rcases hp₀ with ⟨hβ₀, hz₀⟩
  let r₁ : ℝ := (‖β₀‖ + 1 / 3) / 2
  have hβ₀_lt : ‖β₀‖ < r₁ := by dsimp only [r₁]; linarith [mem_ball_zero_iff.mp hβ₀]
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (norm_nonneg β₀) hβ₀_lt
  have hr₁_lt3 : r₁ < 1 / 3 := by dsimp only [r₁]; linarith [mem_ball_zero_iff.mp hβ₀]
  have hr₁_lt2 : r₁ < 1 / 2 := by linarith
  obtain ⟨M_Q, _, L_Q, _, hM_Q_nn, _, hM_Q, _, hL_Q, _⟩ :=
    lip_bounds_of_contDiffOn_box_u2 hQ_cd2 hr₁_lt2 (C := B_φ r₁)
  have hB_mono : ∀ β ∈ closedBall (0 : ℂ) r₁, B_φ ‖β‖ ≤ B_φ r₁ := by
    intro β hβ
    rw [mem_closedBall_zero_iff] at hβ
    apply max_le_max_left 1
    have : 3 / (1 - 3 * ‖β‖) ≤ 3 / (1 - 3 * r₁) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith
  have hφ_unif : ∀ β ∈ closedBall (0 : ℂ) r₁, ∀ z ∈ Kset, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖φ_fun β z t - φ_fun β₀ z₀ t‖ ≤
        (‖z - z₀‖ + (r₁ * (L_Q : ℝ) + M_Q) * ‖β - β₀‖) * Real.exp (r₁ * (L_Q : ℝ)) := by
    intro β hβ z hz t ht
    have hβ3 : β ∈ ball (0 : ℂ) (1 / 3) := closedBall_subset_ball hr₁_lt3 hβ
    have hsp := hφ_spec hβ3 hz
    have hsp0 := hφ_spec hβ₀ hz₀
    let d : ℝ → ℂ := fun s => φ_fun β z s - φ_fun β₀ z₀ s
    let d' : ℝ → ℂ := fun s => β * Q ((s : ℂ) * β, φ_fun β z s) - β₀ * Q ((s : ℂ) * β₀, φ_fun β₀ z₀ s)
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := d) (f' := d') (a := 0) (b := 1) (δ := ‖z - z₀‖) (K := r₁ * (L_Q : ℝ))
      («ε» := (r₁ * (L_Q : ℝ) + M_Q) * ‖β - β₀‖)
      (ContinuousOn.sub (fun s hs => (hsp.2.2.2 s hs).continuousWithinAt)
        (fun s hs => (hsp0.2.2.2 s hs).continuousWithinAt))
      (fun s hs => by
        have hs_cl : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
        have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
        exact (((hsp.2.2.2 s hs_cl).mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds).sub
          (((hsp0.2.2.2 s hs_cl).mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds))
      (by simp [d, hsp.1, hsp0.1])
      (fun s hs => by
        have hs_cl : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
        have hrew : d' s = β * (Q ((s : ℂ) * β, φ_fun β z s) - Q ((s : ℂ) * β₀, φ_fun β₀ z₀ s)) +
            (β - β₀) * Q ((s : ℂ) * β₀, φ_fun β₀ z₀ s) := by dsimp only [d']; ring
        rw [hrew]
        have hp1 : ((s : ℂ) * β, φ_fun β z s) ∈ closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) (B_φ r₁) :=
          ⟨mem_closedBall_zero_iff.mpr (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
            exact le_trans (mul_le_of_le_one_left (norm_nonneg β) hs_cl.2) (mem_closedBall_zero_iff.mp hβ)),
           mem_closedBall_zero_iff.mpr (le_trans (hsp.2.1 s hs_cl) (hB_mono β hβ))⟩
        have hp0 : ((s : ℂ) * β₀, φ_fun β₀ z₀ s) ∈ closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) (B_φ r₁) :=
          ⟨mem_closedBall_zero_iff.mpr (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
            exact le_trans (mul_le_of_le_one_left (norm_nonneg β₀) hs_cl.2) hβ₀_lt.le),
           mem_closedBall_zero_iff.mpr (le_trans (hsp0.2.1 s hs_cl) (hB_mono β₀ (mem_closedBall_zero_iff.mpr hβ₀_lt.le)))⟩
        have hlip := hL_Q.dist_le_mul _ hp1 _ hp0
        rw [dist_eq_norm, dist_eq_norm, Prod.norm_def] at hlip
        have hfst : ‖(s : ℂ) * β - (s : ℂ) * β₀‖ ≤ ‖β - β₀‖ := by
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hs_cl.2
        have hmax : max ‖(s : ℂ) * β - (s : ℂ) * β₀‖ ‖d s‖ ≤ ‖β - β₀‖ + ‖d s‖ :=
          max_le (le_add_of_le_of_nonneg hfst (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
        have h1 : ‖β * (Q ((s : ℂ) * β, φ_fun β z s) - Q ((s : ℂ) * β₀, φ_fun β₀ z₀ s))‖ ≤
            r₁ * ((L_Q : ℝ) * (‖β - β₀‖ + ‖d s‖)) := by
          rw [norm_mul]
          exact mul_le_mul (mem_closedBall_zero_iff.mp hβ)
            (le_trans hlip (mul_le_mul_of_nonneg_left hmax L_Q.coe_nonneg)) (norm_nonneg _) hr₁_pos.le
        have h2 : ‖(β - β₀) * Q ((s : ℂ) * β₀, φ_fun β₀ z₀ s)‖ ≤ M_Q * ‖β - β₀‖ := by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hM_Q _ hp0) (norm_nonneg _)
        calc ‖β * (Q ((s : ℂ) * β, φ_fun β z s) - Q ((s : ℂ) * β₀, φ_fun β₀ z₀ s)) +
                (β - β₀) * Q ((s : ℂ) * β₀, φ_fun β₀ z₀ s)‖
            ≤ r₁ * ((L_Q : ℝ) * (‖β - β₀‖ + ‖d s‖)) + M_Q * ‖β - β₀‖ :=
              le_trans (norm_add_le _ _) (add_le_add h1 h2)
          _ = (r₁ * (L_Q : ℝ)) * ‖d s‖ + (r₁ * (L_Q : ℝ) + M_Q) * ‖β - β₀‖ := by ring)
      t ht
    have hK_nn : 0 ≤ r₁ * (L_Q : ℝ) := mul_nonneg hr₁_pos.le L_Q.coe_nonneg
    have hε_nn : 0 ≤ (r₁ * (L_Q : ℝ) + M_Q) * ‖β - β₀‖ := mul_nonneg (add_nonneg hK_nn hM_Q_nn) (norm_nonneg _)
    rw [sub_zero] at hgron
    exact le_trans hgron (gronwallBound_le_add_mul_exp_u2 (norm_nonneg _) hK_nn hε_nn ht.1 ht.2)
  have hJ_cont : ContinuousWithinAt (Function.uncurry J) (ball (0 : ℂ) (1 / 3) ×ˢ Kset) (β₀, z₀) := by
    let S_box : Set (ℂ × ℂ) := closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) (B_φ r₁)
    have hS_sub : S_box ⊆ ball (0 : ℂ) (1 / 2) ×ˢ univ :=
      prod_mono (closedBall_subset_ball hr₁_lt2) (subset_univ _)
    have hQ'_uc : UniformContinuousOn Q' S_box :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
        (hQ'_cd2.continuousOn.mono hS_sub)
    obtain ⟨M_Q', hM_Q'⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
      (hQ'_cd2.continuousOn.mono hS_sub)
    rw [Metric.continuousWithinAt_iff]
    intro e he
    have he2 : 0 < e / (2 * (r₁ + 1)) := div_pos he (by positivity)
    rw [Metric.uniformContinuousOn_iff] at hQ'_uc
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hQ'_uc (e / (2 * (r₁ + 1))) he2
    let C_exp : ℝ := Real.exp (r₁ * (L_Q : ℝ))
    let C_β : ℝ := (r₁ * (L_Q : ℝ) + M_Q) * C_exp + 1
    let δ₂ : ℝ := min (r₁ - ‖β₀‖) (min (δ₁ / (2 * (C_exp + C_β))) (e / (2 * (max M_Q' 0 + 1))))
    have hδ₂_pos : 0 < δ₂ := lt_min (by linarith) (lt_min (div_pos hδ₁_pos (by positivity))
      (div_pos he (by positivity)))
    refine ⟨δ₂, hδ₂_pos, fun p hp hdist => ?_⟩
    rcases p with ⟨β, z⟩
    rcases hp with ⟨hβ3, hz⟩
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff] at hdist
    dsimp only at hdist
    have hβ_cl : β ∈ closedBall (0 : ℂ) r₁ := by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖β - β₀‖ < r₁ - ‖β₀‖ := lt_of_lt_of_le hdist.1 (min_le_left _ _)
      linarith [norm_sub_norm_le β β₀]
    have hφ_int : ∀ β' ∈ ball (0 : ℂ) (1 / 3), ∀ z' ∈ Kset,
        IntervalIntegrable (fun t : ℝ => β' * Q' ((t : ℂ) * β', φ_fun β' z' t)) MeasureTheory.volume 0 1 := by
      intro β' hβ' z' hz'
      have hcont : ContinuousOn (fun t : ℝ => β' * Q' ((t : ℂ) * β', φ_fun β' z' t)) (uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hQ'_cd2.continuousOn.comp
          ((Complex.continuous_ofReal.mul continuous_const).continuousOn.prodMk
            (fun t ht => ((hφ_spec hβ' hz').2.2.2 t ht).continuousWithinAt))
          (fun t ht => ⟨mem_ball_zero_iff.mpr (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
            exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2)
              (lt_trans (mem_ball_zero_iff.mp hβ') (by norm_num))), mem_univ _⟩))
      exact hcont.intervalIntegrable
    rw [dist_eq_norm]
    change ‖J β z - J β₀ z₀‖ < e
    rw [show J β z - J β₀ z₀ = ∫ t in (0 : ℝ)..1,
        (β * Q' ((t : ℂ) * β, φ_fun β z t) - β₀ * Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t)) from
      (intervalIntegral.integral_sub (hφ_int β hβ3 z hz) (hφ_int β₀ hβ₀ z₀ hz₀)).symm]
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖β * Q' ((t : ℂ) * β, φ_fun β z t) - β₀ * Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t)‖ ≤
          r₁ * (e / (2 * (r₁ + 1))) + (max M_Q' 0) * ‖β - β₀‖ := by
      intro t ht
      have hp1 : ((t : ℂ) * β, φ_fun β z t) ∈ S_box :=
        ⟨mem_closedBall_zero_iff.mpr (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact le_trans (mul_le_of_le_one_left (norm_nonneg β) ht.2) (mem_closedBall_zero_iff.mp hβ_cl)),
         mem_closedBall_zero_iff.mpr (le_trans ((hφ_spec hβ3 hz).2.1 t ht) (hB_mono β hβ_cl))⟩
      have hp0 : ((t : ℂ) * β₀, φ_fun β₀ z₀ t) ∈ S_box :=
        ⟨mem_closedBall_zero_iff.mpr (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact le_trans (mul_le_of_le_one_left (norm_nonneg β₀) ht.2) hβ₀_lt.le),
         mem_closedBall_zero_iff.mpr (le_trans ((hφ_spec hβ₀ hz₀).2.1 t ht)
           (hB_mono β₀ (mem_closedBall_zero_iff.mpr hβ₀_lt.le)))⟩
      have hdist_p : dist ((t : ℂ) * β, φ_fun β z t) ((t : ℂ) * β₀, φ_fun β₀ z₀ t) < δ₁ := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff]
        dsimp only
        have hδ_le : δ₂ ≤ δ₁ / (2 * (C_exp + C_β)) := le_trans (min_le_right _ _) (min_le_left _ _)
        have hC_ge1 : (1 : ℝ) ≤ C_exp := Real.one_le_exp (mul_nonneg hr₁_pos.le L_Q.coe_nonneg)
        have hCβ_ge1 : (1 : ℝ) ≤ C_β := by dsimp only [C_β]; linarith [mul_nonneg (add_nonneg (mul_nonneg hr₁_pos.le L_Q.coe_nonneg) hM_Q_nn) (by linarith : (0 : ℝ) ≤ C_exp)]
        refine ⟨?_, ?_⟩
        · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          have h1 : t * ‖β - β₀‖ ≤ ‖β - β₀‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
          have h2 : δ₁ / (2 * (C_exp + C_β)) < δ₁ := by
            rw [div_lt_iff₀ (by linarith)]; nlinarith
          have hβ_lt_δ2 : ‖β - β₀‖ < δ₂ := hdist.1
          linarith
        · have h1 : ‖φ_fun β z t - φ_fun β₀ z₀ t‖ ≤
              (‖z - z₀‖ + (r₁ * (L_Q : ℝ) + M_Q) * ‖β - β₀‖) * C_exp := hφ_unif β hβ_cl z hz t ht
          have h2 : (‖z - z₀‖ + (r₁ * (L_Q : ℝ) + M_Q) * ‖β - β₀‖) * C_exp ≤
              (C_exp + C_β) * max ‖β - β₀‖ ‖z - z₀‖ := by
            have hle1 : ‖z - z₀‖ ≤ max ‖β - β₀‖ ‖z - z₀‖ := le_max_right _ _
            have hle2 : ‖β - β₀‖ ≤ max ‖β - β₀‖ ‖z - z₀‖ := le_max_left _ _
            have hmax_nn : 0 ≤ max ‖β - β₀‖ ‖z - z₀‖ := le_trans (norm_nonneg _) hle1
            have hnn : 0 ≤ (r₁ * (L_Q : ℝ) + M_Q) * C_exp := by positivity
            have ha : ‖z - z₀‖ * C_exp ≤ max ‖β - β₀‖ ‖z - z₀‖ * C_exp :=
              mul_le_mul_of_nonneg_right hle1 (by linarith)
            have hb : ((r₁ * (L_Q : ℝ) + M_Q) * C_exp) * ‖β - β₀‖ ≤
                ((r₁ * (L_Q : ℝ) + M_Q) * C_exp) * max ‖β - β₀‖ ‖z - z₀‖ :=
              mul_le_mul_of_nonneg_left hle2 hnn
            have hc : (r₁ * (L_Q : ℝ) + M_Q) * C_exp ≤ C_β := by dsimp only [C_β]; linarith
            have hd : ((r₁ * (L_Q : ℝ) + M_Q) * C_exp) * max ‖β - β₀‖ ‖z - z₀‖ ≤
                C_β * max ‖β - β₀‖ ‖z - z₀‖ :=
              mul_le_mul_of_nonneg_right hc hmax_nn
            linarith
          have h3 : max ‖β - β₀‖ ‖z - z₀‖ < δ₂ := max_lt hdist.1 hdist.2
          have h4 : (C_exp + C_β) * δ₂ ≤ δ₁ / 2 := by
            have : (C_exp + C_β) * (δ₁ / (2 * (C_exp + C_β))) = δ₁ / 2 := by
              field_simp [show C_exp + C_β ≠ 0 by linarith]
            nlinarith
          have h5 : (C_exp + C_β) * max ‖β - β₀‖ ‖z - z₀‖ < (C_exp + C_β) * δ₂ :=
            mul_lt_mul_of_pos_left h3 (by linarith)
          linarith
      have hQ'_lt : ‖Q' ((t : ℂ) * β, φ_fun β z t) - Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t)‖ <
          e / (2 * (r₁ + 1)) := by
        simpa [dist_eq_norm] using hδ₁ _ hp1 _ hp0 hdist_p
      have hrew : β * Q' ((t : ℂ) * β, φ_fun β z t) - β₀ * Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t) =
          β * (Q' ((t : ℂ) * β, φ_fun β z t) - Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t)) +
            (β - β₀) * Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t) := by ring
      rw [hrew]
      have h1 : ‖β * (Q' ((t : ℂ) * β, φ_fun β z t) - Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t))‖ ≤
          r₁ * (e / (2 * (r₁ + 1))) := by
        rw [norm_mul]
        exact mul_le_mul (mem_closedBall_zero_iff.mp hβ_cl) hQ'_lt.le (norm_nonneg _) hr₁_pos.le
      have h2 : ‖(β - β₀) * Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t)‖ ≤ max M_Q' 0 * ‖β - β₀‖ := by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_trans (hM_Q' _ hp0) (le_max_left _ _)) (norm_nonneg _)
      exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := r₁ * (e / (2 * (r₁ + 1))) + (max M_Q' 0) * ‖β - β₀‖)
      (fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact hbd t (Ioc_subset_Icc_self ht))
    rw [sub_zero, abs_one, mul_one] at hint_le
    have hterm1 : r₁ * (e / (2 * (r₁ + 1))) < e / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hterm2 : max M_Q' 0 * ‖β - β₀‖ < e / 2 := by
      have hδ_le : δ₂ ≤ e / (2 * (max M_Q' 0 + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
      have h1 : ‖β - β₀‖ < e / (2 * (max M_Q' 0 + 1)) := lt_of_lt_of_le hdist.1 hδ_le
      have h2 : max M_Q' 0 * (e / (2 * (max M_Q' 0 + 1))) < e / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [le_max_right M_Q' 0]
      have h3 : max M_Q' 0 * ‖β - β₀‖ ≤ max M_Q' 0 * (e / (2 * (max M_Q' 0 + 1))) :=
        mul_le_mul_of_nonneg_left h1.le (le_max_right M_Q' 0)
      linarith
    linarith
  exact (hJ_cont.const_mul (1 / 2 : ℂ)).cexp

private lemma prove_H1_root_sum_u2 {n : ℕ} (hn2 : 2 ≤ n) {R : ℝ} {F : ℂ[X]}
    (hFm : F.Monic) (hFd : F.natDegree = n)
    {α : ℂ → Fin (n - 1) → ℂ}
    (hF0 : polyOf (α 0) = F)
    (hα_deriv : ∀ β ∈ ball (0 : ℂ) (1 / 2), HasDerivAt α (remCoeffs (α β)) β)
    (hQ_cd2 : ContDiffOn ℂ 2 (fun p : ℂ × ℂ => (qPoly n (polyOf (α p.1))).eval p.2)
      (ball (0 : ℂ) (1 / 2) ×ˢ univ))
    {φ_fun : ℂ → ℂ → ℝ → ℂ}
    (hφ_spec : ∀ {β z : ℂ}, β ∈ ball (0 : ℂ) (1 / 3) → z ∈ {z : ℂ | ‖F.eval z‖ ≤ 3} →
      φ_fun β z 0 = z ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖φ_fun β z t‖ ≤ max 1 ((n : ℝ) * R + 3 / (1 - 3 * ‖β‖))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (polyOf (α ((t : ℂ) * β))).eval (φ_fun β z t) = F.eval z / (1 - (t : ℂ) * β * F.eval z)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (φ_fun β z)
        (β * (qPoly n (polyOf (α ((t : ℂ) * β)))).eval (φ_fun β z t)) (Icc 0 1) t))
    {r : ℝ} (hr : r ∈ Set.Icc (-3 : ℝ) 3)
    (hreg : ∀ z : ℂ, F.eval z = (r : ℂ) → F.derivative.eval z ≠ 0)
    {β : ℂ} (hβ : β ∈ Metric.ball (0 : ℂ) (1 / 3)) :
    let F_ : ℂ → ℂ[X] := fun b => polyOf (α b)
    let Q' : ℂ × ℂ → ℂ := fun p => (qPoly n (F_ p.1)).derivative.eval p.2
    let u : ℂ → ℂ → ℂ := fun b z => Complex.exp (1 / 2 * ∫ t in (0 : ℝ)..1, b * Q' ((t : ℂ) * b, φ_fun b z t))
    let M : ℂ → ℂ → ℂ := fun b w => w / (1 - b * w)
    let S : ℂ[X] → ℂ → ℝ := fun P w => ((P - C w).roots.map (fun z => ‖P.derivative.eval z‖⁻¹)).sum
    S (F_ β) (M β (r : ℂ)) / ‖1 - β * (r : ℂ)‖ ^ 2 =
      ((F - C (r : ℂ)).roots.map (fun z => ‖u β z‖ ^ 2 / ‖F.derivative.eval z‖)).sum := by
  intro F_ Q' u M S
  have hF_mon : ∀ b, (F_ b).Monic := fun b => monic_polyOf_u2 hn2 (α b)
  have hF_deg : ∀ b, (F_ b).natDegree = n := fun b => natDegree_polyOf_u2 hn2 (α b)
  let Q : ℂ × ℂ → ℂ := fun p => (qPoly n (F_ p.1)).eval p.2
  let Kset : Set ℂ := {z : ℂ | ‖F.eval z‖ ≤ 3}
  let B_φ : ℝ → ℝ := fun r => max 1 ((n : ℝ) * R + 3 / (1 - 3 * r))
  let Φ : ℂ → ℂ → ℂ := fun b z => φ_fun b z 1
  have hΦ_inj : Set.InjOn (Φ β) Kset := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hsp1 := hφ_spec hβ hz₁
    have hsp2 := hφ_spec hβ hz₂
    let f₁ : ℝ → ℂ := fun s => φ_fun β z₁ (1 - s)
    let f₂ : ℝ → ℂ := fun s => φ_fun β z₂ (1 - s)
    let r₁ : ℝ := max ‖β‖ (1 / 4)
    have hr₁_lt2 : r₁ < 1 / 2 := max_lt (by linarith [mem_ball_zero_iff.mp hβ]) (by norm_num)
    obtain ⟨_, _, L_Q, _, _, _, _, _, hL_Q, _⟩ := lip_bounds_of_contDiffOn_box_u2 hQ_cd2 hr₁_lt2 (C := B_φ ‖β‖)
    let K_rev : ℝ≥0 := ⟨‖β‖, norm_nonneg β⟩ * L_Q
    have hlip_rev : ∀ s ∈ Ico (0 : ℝ) 1,
        LipschitzOnWith K_rev (fun w => -(β * Q (((1 - s : ℝ) : ℂ) * β, w))) (closedBall (0 : ℂ) (B_φ ‖β‖)) := by
      intro s hs
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro w₁ hw₁ w₂ hw₂
      rw [dist_eq_norm, neg_sub_neg, ← mul_sub, norm_mul]
      have hs_mem : ((1 - s : ℝ) : ℂ) * β ∈ closedBall (0 : ℂ) r₁ := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2])]
        exact le_trans (mul_le_of_le_one_left (norm_nonneg β) (by linarith [hs.1])) (le_max_left _ _)
      have h1 := hL_Q.dist_le_mul (((1 - s : ℝ) : ℂ) * β, w₂) ⟨hs_mem, hw₂⟩
        (((1 - s : ℝ) : ℂ) * β, w₁) ⟨hs_mem, hw₁⟩
      rw [dist_eq_norm, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm] at h1
      have hK_eq : (K_rev : ℝ) = ‖β‖ * (L_Q : ℝ) := by dsimp only [K_rev]; push_cast; rfl
      rw [hK_eq]
      calc ‖β‖ * ‖Q (((1 - s : ℝ) : ℂ) * β, w₂) - Q (((1 - s : ℝ) : ℂ) * β, w₁)‖
          ≤ ‖β‖ * ((L_Q : ℝ) * dist w₁ w₂) := mul_le_mul_of_nonneg_left h1 (norm_nonneg β)
        _ = ‖β‖ * (L_Q : ℝ) * dist w₁ w₂ := by ring
    have hf1_cont : ContinuousOn f₁ (Icc 0 1) := by
      have hcont1 : ContinuousOn (φ_fun β z₁) (Icc 0 1) := fun s hs => (hsp1.2.2.2 s hs).continuousWithinAt
      exact hcont1.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have hf2_cont : ContinuousOn f₂ (Icc 0 1) := by
      have hcont2 : ContinuousOn (φ_fun β z₂) (Icc 0 1) := fun s hs => (hsp2.2.2.2 s hs).continuousWithinAt
      exact hcont2.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have huniq := ODE_solution_unique_of_mem_Icc_right
      (v := fun s w => -(β * Q (((1 - s : ℝ) : ℂ) * β, w)))
      (s := fun _ => closedBall (0 : ℂ) (B_φ ‖β‖))
      (f := f₁) (g := f₂) (K := K_rev) (a := 0) (b := 1)
      hlip_rev hf1_cont
      (fun s hs => by
        have hs1 : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hlin : HasDerivWithinAt (fun u : ℝ => 1 - u) (-1) (Icc s 1) s :=
          ((hasDerivAt_id s).const_sub 1).hasDerivWithinAt
        have hcomp := (hsp1.2.2.2 (1 - s) hs1).scomp s hlin (fun u hu => ⟨by linarith [hu.2], by linarith [hs.1, hu.1]⟩)
        have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
        simpa [f₁, Function.comp_def] using hcomp.mono_of_mem_nhdsWithin hsub_nhds)
      (fun s hs => mem_closedBall_zero_iff.mpr (hsp1.2.1 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
      hf2_cont
      (fun s hs => by
        have hs1 : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hlin : HasDerivWithinAt (fun u : ℝ => 1 - u) (-1) (Icc s 1) s :=
          ((hasDerivAt_id s).const_sub 1).hasDerivWithinAt
        have hcomp := (hsp2.2.2.2 (1 - s) hs1).scomp s hlin (fun u hu => ⟨by linarith [hu.2], by linarith [hs.1, hu.1]⟩)
        have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
        simpa [f₂, Function.comp_def] using hcomp.mono_of_mem_nhdsWithin hsub_nhds)
      (fun s hs => mem_closedBall_zero_iff.mpr (hsp2.2.1 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
      (by simpa [f₁, f₂, Φ] using hEq)
    simpa [f₁, f₂, hsp1.1, hsp2.1] using huniq (right_mem_Icc.mpr zero_le_one)
  have hFr_mon : (F - C (r : ℂ)).Monic :=
    hFm.sub_of_left (Polynomial.degree_lt_degree (by rw [natDegree_C, hFd]; omega))
  have hFr_deg : (F - C (r : ℂ)).natDegree = n := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, hFd]; omega), hFd]
  have hFβ_mon : (F_ β - C ((r : ℂ) / (1 - β * (r : ℂ)))).Monic :=
    (hF_mon β).sub_of_left (Polynomial.degree_lt_degree (by rw [natDegree_C, hF_deg]; omega))
  have hFβ_deg : (F_ β - C ((r : ℂ) / (1 - β * (r : ℂ)))).natDegree = n := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, hF_deg]; omega), hF_deg]
  have hFr_card : (F - C (r : ℂ)).roots.card = n := by
    rw [← hFr_deg]; exact (IsAlgClosed.splits (F - C (r : ℂ))).natDegree_eq_card_roots.symm
  have hFβ_card : (F_ β - C ((r : ℂ) / (1 - β * (r : ℂ)))).roots.card = n := by
    rw [← hFβ_deg]; exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  have hFr_nodup : (F - C (r : ℂ)).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [Polynomial.count_roots]
    by_contra hgt
    push Not at hgt
    have hdvd : (X - C z) ^ 2 ∣ F - C (r : ℂ) :=
      dvd_trans (pow_dvd_pow _ (by omega)) (Polynomial.pow_rootMultiplicity_dvd _ _)
    obtain ⟨q, hq⟩ := hdvd
    have hz_ev : F.eval z = (r : ℂ) := by
      have h1 := congr_arg (fun P : ℂ[X] => P.eval z) hq
      simp only [eval_sub, eval_C, eval_mul, eval_pow, eval_X, sub_self, zero_pow (by norm_num : 2 ≠ 0),
        zero_mul] at h1
      exact sub_eq_zero.mp h1
    have hder0 : F.derivative.eval z = 0 := by
      have h1 := congr_arg (fun P : ℂ[X] => P.derivative.eval z) hq
      simp [derivative_sub, derivative_C, derivative_mul, derivative_pow, derivative_X] at h1
      exact h1
    exact hreg z hz_ev hder0
  have hmem_K : ∀ z : ℂ, F.eval z = (r : ℂ) → z ∈ Kset := by
    intro z hz_ev
    show ‖F.eval z‖ ≤ 3
    rw [hz_ev, Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hr
  have hmap_nodup : ((F - C (r : ℂ)).roots.map (Φ β)).Nodup := by
    refine Multiset.Nodup.map_on ?_ hFr_nodup
    intro z₁ hz₁ z₂ hz₂ hEq
    have hz1_ev : F.eval z₁ = (r : ℂ) := sub_eq_zero.mp (by simpa [mem_roots hFr_mon.ne_zero, IsRoot] using hz₁)
    have hz2_ev : F.eval z₂ = (r : ℂ) := sub_eq_zero.mp (by simpa [mem_roots hFr_mon.ne_zero, IsRoot] using hz₂)
    exact hΦ_inj (hmem_K z₁ hz1_ev) (hmem_K z₂ hz2_ev) hEq
  have hmap_sub : ∀ w ∈ (F - C (r : ℂ)).roots.map (Φ β), w ∈ (F_ β - C ((r : ℂ) / (1 - β * (r : ℂ)))).roots := by
    intro w hw
    rw [Multiset.mem_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hz_ev : F.eval z = (r : ℂ) := sub_eq_zero.mp (by simpa [mem_roots hFr_mon.ne_zero, IsRoot] using hz)
    rw [mem_roots hFβ_mon.ne_zero, IsRoot, eval_sub, eval_C, sub_eq_zero]
    simpa [Φ, hz_ev] using (hφ_spec hβ (hmem_K z hz_ev)).2.2.1 1 (right_mem_Icc.mpr zero_le_one)
  have hroots_eq : (F_ β - C ((r : ℂ) / (1 - β * (r : ℂ)))).roots = (F - C (r : ℂ)).roots.map (Φ β) := by
    have hle : (F - C (r : ℂ)).roots.map (Φ β) ≤ (F_ β - C ((r : ℂ) / (1 - β * (r : ℂ)))).roots :=
      (Multiset.le_iff_subset hmap_nodup).mpr hmap_sub
    exact (Multiset.eq_of_le_of_card_le hle (by rw [Multiset.card_map, hFr_card, hFβ_card])).symm
  dsimp only [S, M]
  rw [hroots_eq, Multiset.map_map, div_eq_mul_inv, ← Multiset.sum_map_mul_right]
  congr 1
  refine Multiset.map_congr rfl fun z hz => ?_
  have hz_ev : F.eval z = (r : ℂ) := sub_eq_zero.mp (by simpa [mem_roots hFr_mon.ne_zero, IsRoot] using hz)
  have hsp := hφ_spec hβ (hmem_K z hz_ev)
  have hpt := derivative_transport_identity_u2 hn2 hF0 hα_deriv hr hβ hz_ev hsp.1
    (fun t ht => by simpa [hz_ev] using hsp.2.2.1 t ht) hsp.2.2.2
  have hnorm := congr_arg (fun c : ℂ => ‖c‖) hpt
  simp only [norm_mul, norm_pow] at hnorm
  have hF'_pos : 0 < ‖F.derivative.eval z‖ := norm_pos_iff.mpr (hreg z hz_ev)
  have hden_pos : 0 < ‖1 - β * (r : ℂ)‖ := by
    have hprod_lt : ‖β * (r : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖β‖ * |r| ≤ ‖β‖ * 3 := mul_le_mul_of_nonneg_left (abs_le.mpr hr) (norm_nonneg _)
        _ < 1 := by linarith [mem_ball_zero_iff.mp hβ]
    have htri := norm_sub_norm_le (1 : ℂ) (β * (r : ℂ))
    rw [norm_one] at htri; linarith
  have hu_pos : 0 < ‖u β z‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hFβ'_pos : 0 < ‖(F_ β).derivative.eval (Φ β z)‖ := by
    by_contra h0
    have hzero : ‖(F_ β).derivative.eval (Φ β z)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    change ‖(F_ β).derivative.eval (Φ β z)‖ * ‖1 - β * (r : ℂ)‖ ^ 2 * ‖u β z‖ ^ 2 = ‖F.derivative.eval z‖ at hnorm
    rw [hzero, zero_mul, zero_mul] at hnorm
    linarith
  dsimp only [Function.comp_apply]
  change ‖(F_ β).derivative.eval (Φ β z)‖ * ‖1 - β * (r : ℂ)‖ ^ 2 * ‖u β z‖ ^ 2 = ‖F.derivative.eval z‖ at hnorm
  field_simp [hF'_pos.ne', hden_pos.ne', hFβ'_pos.ne']
  linarith


theorem prove_H1_u2 :
    ∀ n : ℕ, 28 ≤ n → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
      0 < τ → τ ≤ 1 / (128 * (n : ℝ) ^ 2) →
      F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
      (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
      P 0 = F →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
        ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
          (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
      let M : ℂ → ℂ → ℂ := fun β w => w / (1 - β * w)
      let S : ℂ[X] → ℂ → ℝ := fun Q w =>
        ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
      ∃ (F_ : ℂ → ℂ[X]) (u : ℂ → ℂ → ℂ),
        (∀ β ∈ Metric.ball (0 : ℂ) (1 / 3), (F_ β).Monic ∧ (F_ β).natDegree = n) ∧
        F_ (Complex.I * (τ : ℂ)) = P 1 ∧
        ContinuousOn (Function.uncurry u)
          (Metric.ball (0 : ℂ) (1 / 3) ×ˢ {z : ℂ | ‖F.eval z‖ ≤ 3}) ∧
        (∀ z : ℂ, ‖F.eval z‖ ≤ 3 →
          DifferentiableOn ℂ (fun β => u β z) (Metric.ball (0 : ℂ) (1 / 3)) ∧ u 0 z = 1) ∧
        (∀ r ∈ Set.Icc (-3 : ℝ) 3, (∀ z : ℂ, F.eval z = (r : ℂ) → F.derivative.eval z ≠ 0) →
          ∀ β ∈ Metric.ball (0 : ℂ) (1 / 3),
            S (F_ β) (M β (r : ℂ)) / ‖1 - β * (r : ℂ)‖ ^ 2 =
              ((F - C (r : ℂ)).roots.map (fun z => ‖u β z‖ ^ 2 / ‖F.derivative.eval z‖)).sum) := by
  intro n hn τ F P hτ hτ_le hFm hFd hFc hFre hP0 hflow
  have hn2 : 2 ≤ n := by omega
  have hFcv : ∀ x : ℂ, F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1 := by
    intro x hx
    obtain ⟨him, hre⟩ := hFre x hx
    have heq : F.eval x = ((F.eval x).re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [heq, Complex.norm_real, Real.norm_eq_abs]; exact hre
  obtain ⟨R, α, hR_nn, hα0, hα_bound, hα_deriv⟩ := exists_complex_mobius_flow_u2 hn2 F hFm hFd hFc hFcv
  let F_ : ℂ → ℂ[X] := fun β => polyOf (α β)
  have hF0 : F_ 0 = F := by dsimp only [F_]; rw [hα0]; exact polyOf_coeffsOf_u2 hn2 hFm hFd hFc
  have hF_mon : ∀ β, (F_ β).Monic := fun β => monic_polyOf_u2 hn2 (α β)
  have hF_deg : ∀ β, (F_ β).natDegree = n := fun β => natDegree_polyOf_u2 hn2 (α β)
  have hτ_lt : τ < 1 / 2 := by
    have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / (128 * (n : ℝ) ^ 2) ≤ 1 / 128 := by gcongr; nlinarith
    linarith
  have hF_P1 : F_ (Complex.I * (τ : ℂ)) = P 1 :=
    complex_flow_eq_P1_u2 hn2 hτ hτ_lt hFm hFd hFc hP0 hflow hα0 hα_deriv
  let Q : ℂ × ℂ → ℂ := fun p => (qPoly n (F_ p.1)).eval p.2
  let Q' : ℂ × ℂ → ℂ := fun p => (qPoly n (F_ p.1)).derivative.eval p.2
  have hQ_cd2 : ContDiffOn ℂ 2 Q (ball (0 : ℂ) (1 / 2) ×ˢ univ) := (contDiffOn_qPoly_eval_u2 hn2 hα_deriv).1
  have hQ'_cd2 : ContDiffOn ℂ 2 Q' (ball (0 : ℂ) (1 / 2) ×ˢ univ) := (contDiffOn_qPoly_eval_u2 hn2 hα_deriv).2
  let Kset : Set ℂ := {z : ℂ | ‖F.eval z‖ ≤ 3}
  let B_φ : ℝ → ℝ := fun r => max 1 ((n : ℝ) * R + 3 / (1 - 3 * r))
  have hB_φ_nn : ∀ r, 0 ≤ B_φ r := fun r => le_trans zero_le_one (le_max_left _ _)
  let φ_fun : ℂ → ℂ → ℝ → ℂ := fun β z =>
    if h : β ∈ ball (0 : ℂ) (1 / 3) ∧ z ∈ Kset then
      Classical.choose (exists_source_flow_single_u2 hn2 hFm hFd hR_nn hF0 hα_bound hα_deriv h.1 h.2)
    else fun _ => z
  have hφ_spec : ∀ {β z}, β ∈ ball (0 : ℂ) (1 / 3) → z ∈ Kset →
      φ_fun β z 0 = z ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖φ_fun β z t‖ ≤ B_φ ‖β‖) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (F_ ((t : ℂ) * β)).eval (φ_fun β z t) = F.eval z / (1 - (t : ℂ) * β * F.eval z)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (φ_fun β z) (β * Q ((t : ℂ) * β, φ_fun β z t)) (Icc 0 1) t) := by
    intro β z hβ hz
    simp only [φ_fun, dif_pos (And.intro hβ hz)]
    exact Classical.choose_spec (exists_source_flow_single_u2 hn2 hFm hFd hR_nn hF0 hα_bound hα_deriv hβ hz)
  let Φ : ℂ → ℂ → ℂ := fun β z => φ_fun β z 1
  -- Scaling invariance
  have hφ_scale : ∀ {β z}, β ∈ ball (0 : ℂ) (1 / 3) → z ∈ Kset → ∀ t ∈ Icc (0 : ℝ) 1,
      φ_fun β z t = Φ ((t : ℂ) * β) z := by
    intro β z hβ hz t ht
    have htβ : (t : ℂ) * β ∈ ball (0 : ℂ) (1 / 3) := by
      rw [mem_ball_zero_iff] at hβ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg β) ht.2) hβ
    let f₁ : ℝ → ℂ := fun s => φ_fun β z (s * t)
    let f₂ : ℝ → ℂ := fun s => φ_fun ((t : ℂ) * β) z s
    have hsp1 := hφ_spec hβ hz
    have hsp2 := hφ_spec htβ hz
    let r₁ : ℝ := max ‖β‖ (1 / 4)
    have hr₁_lt : r₁ < 1 / 2 := max_lt (by linarith [mem_ball_zero_iff.mp hβ]) (by norm_num)
    let C₀ : ℝ := max (B_φ ‖β‖) (B_φ ‖(t : ℂ) * β‖)
    obtain ⟨_, _, L_Q, _, _, _, _, _, hL_Q, _⟩ := lip_bounds_of_contDiffOn_box_u2 hQ_cd2 hr₁_lt (C := C₀)
    let K_u : ℝ≥0 := ⟨‖(t : ℂ) * β‖, norm_nonneg _⟩ * L_Q
    have hlip_u : ∀ s ∈ Ico (0 : ℝ) 1,
        LipschitzOnWith K_u (fun w => ((t : ℂ) * β) * Q ((s : ℂ) * ((t : ℂ) * β), w)) (closedBall (0 : ℂ) C₀) := by
      intro s hs
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro w₁ hw₁ w₂ hw₂
      rw [dist_eq_norm, ← mul_sub, norm_mul]
      have hs_mem : (s : ℂ) * ((t : ℂ) * β) ∈ closedBall (0 : ℂ) r₁ := by
        rw [mem_closedBall_zero_iff, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]
        have hst : s * (t * ‖β‖) ≤ 1 * (1 * ‖β‖) :=
          mul_le_mul (le_of_lt hs.2) (mul_le_mul ht.2 le_rfl (norm_nonneg _) zero_le_one)
            (mul_nonneg ht.1 (norm_nonneg β)) zero_le_one
        exact le_trans (by linarith) (le_max_left _ _)
      have h1 := hL_Q.dist_le_mul ((s : ℂ) * ((t : ℂ) * β), w₁) ⟨hs_mem, hw₁⟩
        ((s : ℂ) * ((t : ℂ) * β), w₂) ⟨hs_mem, hw₂⟩
      rw [dist_eq_norm, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h1
      have hK_eq : (K_u : ℝ) = ‖(t : ℂ) * β‖ * (L_Q : ℝ) := by dsimp only [K_u]; push_cast; rfl
      rw [hK_eq]
      calc ‖(t : ℂ) * β‖ * ‖Q ((s : ℂ) * ((t : ℂ) * β), w₁) - Q ((s : ℂ) * ((t : ℂ) * β), w₂)‖
          ≤ ‖(t : ℂ) * β‖ * ((L_Q : ℝ) * dist w₁ w₂) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖(t : ℂ) * β‖ * (L_Q : ℝ) * dist w₁ w₂ := by ring
    have hf1_cont : ContinuousOn f₁ (Icc 0 1) := by
      have hcont1 : ContinuousOn (φ_fun β z) (Icc 0 1) := fun s hs => (hsp1.2.2.2 s hs).continuousWithinAt
      exact hcont1.comp (continuous_id.mul continuous_const).continuousOn
        (fun s hs => ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩)
    have hf1_deriv : ∀ s ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt f₁ (((t : ℂ) * β) * Q ((s : ℂ) * ((t : ℂ) * β), f₁ s)) (Ici s) s := by
      intro s hs
      have hst : s * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ (le_of_lt hs.2) ht.1 ht.2⟩
      have hlin : HasDerivWithinAt (fun u : ℝ => u * t) t (Icc s 1) s := by
        simpa using (hasDerivAt_id s).mul_const t |>.hasDerivWithinAt
      have hmaps : Set.MapsTo (fun u : ℝ => u * t) (Icc s 1) (Icc (0 : ℝ) 1) := fun u hu =>
          ⟨mul_nonneg (le_trans hs.1 hu.1) ht.1, mul_le_one₀ hu.2 ht.1 ht.2⟩
      have hcomp := (hsp1.2.2.2 (s * t) hst).scomp s hlin hmaps
      have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
      refine (hcomp.mono_of_mem_nhdsWithin hsub_nhds).congr_deriv ?_
      dsimp only [f₁]
      rw [Complex.real_smul]
      push_cast; rw [mul_assoc]; ring
    have huniq := ODE_solution_unique_of_mem_Icc_right
      (v := fun s w => ((t : ℂ) * β) * Q ((s : ℂ) * ((t : ℂ) * β), w))
      (s := fun _ => closedBall (0 : ℂ) C₀)
      (f := f₁) (g := f₂) (K := K_u) (a := 0) (b := 1)
      hlip_u hf1_cont hf1_deriv
      (fun s hs => mem_closedBall_zero_iff.mpr (le_trans (hsp1.2.1 (s * t)
        ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ (le_of_lt hs.2) ht.1 ht.2⟩) (le_max_left _ _)))
      (fun s hs => (hsp2.2.2.2 s hs).continuousWithinAt)
      (fun s hs => by
        have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
        exact ((hsp2.2.2.2 s (Ico_subset_Icc_self hs)).mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds)
      (fun s hs => mem_closedBall_zero_iff.mpr (le_trans (hsp2.2.1 s (Ico_subset_Icc_self hs)) (le_max_right _ _)))
      (by simp [f₁, f₂, hsp1.1, hsp2.1])
    simpa [f₁, f₂, Φ] using huniq (right_mem_Icc.mpr zero_le_one)
  -- Holomorphicity of β ↦ Φ β z
  have hΦ_diff : ∀ z ∈ Kset, DifferentiableOn ℂ (fun β => Φ β z) (ball (0 : ℂ) (1 / 3)) := by
    intro z hz β₀ hβ₀
    let r₁ : ℝ := (‖β₀‖ + 1 / 3) / 2
    have hβ₀_lt : ‖β₀‖ < r₁ := by dsimp only [r₁]; linarith [mem_ball_zero_iff.mp hβ₀]
    have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (norm_nonneg β₀) hβ₀_lt
    have hr₁_lt3 : r₁ < 1 / 3 := by dsimp only [r₁]; linarith [mem_ball_zero_iff.mp hβ₀]
    have hr₁_lt2 : r₁ < 1 / 2 := by linarith
    obtain ⟨M_Q, M_D, L_Q, L_D, hM_Q_nn, hM_D_nn, hM_Q, hM_D, hL_Q, hL_D⟩ :=
      lip_bounds_of_contDiffOn_box_u2 hQ_cd2 hr₁_lt2 (C := B_φ r₁)
    have hB_mono : ∀ β ∈ closedBall (0 : ℂ) r₁, B_φ ‖β‖ ≤ B_φ r₁ := by
      intro β hβ
      rw [mem_closedBall_zero_iff] at hβ
      apply max_le_max_left 1
      have : 3 / (1 - 3 * ‖β‖) ≤ 3 / (1 - 3 * r₁) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      linarith
    have hopen : IsOpen (ball (0 : ℂ) (1 / 2) ×ˢ (univ : Set ℂ)) := isOpen_ball.prod isOpen_univ
    have hderiv := hasDerivAt_radial_ode_solution_u2 (G := Q) (r₁ := r₁) (C := B_φ r₁)
      hr₁_pos (hB_φ_nn r₁) hM_Q_nn hM_D_nn
      (fun p hp => (hQ_cd2.differentiableOn (by norm_num) p
        ⟨closedBall_subset_ball hr₁_lt2 hp.1, mem_univ _⟩).differentiableAt
        (hopen.mem_nhds ⟨closedBall_subset_ball hr₁_lt2 hp.1, mem_univ _⟩))
      hM_Q hM_D hL_Q hL_D
      (γ := fun β => φ_fun β z) (x₀ := z)
      (fun β hβ => (hφ_spec (closedBall_subset_ball hr₁_lt3 hβ) hz).1)
      (fun β hβ t ht => le_trans ((hφ_spec (closedBall_subset_ball hr₁_lt3 hβ) hz).2.1 t ht) (hB_mono β hβ))
      (fun β hβ t ht => (hφ_spec (closedBall_subset_ball hr₁_lt3 hβ) hz).2.2.2 t ht)
      (mem_ball_zero_iff.mpr hβ₀_lt)
    exact hderiv.differentiableAt.differentiableWithinAt
  let J : ℂ → ℂ → ℂ := fun β z => ∫ t in (0 : ℝ)..1, β * Q' ((t : ℂ) * β, φ_fun β z t)
  let u : ℂ → ℂ → ℂ := fun β z => Complex.exp ((1 / 2 : ℂ) * J β z)
  have hu0 : ∀ z, u 0 z = 1 := by intro z; simp [u, J]
  have hu_diff : ∀ z ∈ Kset, DifferentiableOn ℂ (fun β => u β z) (ball (0 : ℂ) (1 / 3)) := by
    intro z hz
    let f : ℂ → ℂ := fun s => Q' (s, Φ s z)
    have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) (1 / 3)) := by
      intro s hs
      have hopen : IsOpen (ball (0 : ℂ) (1 / 2) ×ˢ (univ : Set ℂ)) := isOpen_ball.prod isOpen_univ
      have hs2 : s ∈ ball (0 : ℂ) (1 / 2) := ball_subset_ball (by norm_num) hs
      have hQ'_at : DifferentiableAt ℂ Q' (s, Φ s z) :=
        (hQ'_cd2.differentiableOn (by norm_num) (s, Φ s z) ⟨hs2, mem_univ _⟩).differentiableAt
          (hopen.mem_nhds ⟨hs2, mem_univ _⟩)
      exact hQ'_at.differentiableWithinAt.comp s
        (differentiableWithinAt_id.prodMk (hΦ_diff z hz s hs)) (fun _ _ => mem_univ _)
    have hJ_eq : ∀ β ∈ ball (0 : ℂ) (1 / 3), J β z = ∫ t in (0 : ℝ)..1, β * f ((t : ℂ) * β) := by
      intro β hβ
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [f, hφ_scale hβ hz t ht]
    intro β hβ
    have hJ_at := hasDerivAt_radial_integral_u2 hf_diff hβ
    have hJ_diff : DifferentiableWithinAt ℂ (fun b => J b z) (ball (0 : ℂ) (1 / 3)) β :=
      hJ_at.differentiableAt.differentiableWithinAt.congr hJ_eq (hJ_eq β hβ)
    exact (hJ_diff.const_mul (1 / 2 : ℂ)).cexp
  have hu_cont : ContinuousOn (Function.uncurry u) (ball (0 : ℂ) (1 / 3) ×ˢ Kset) :=
    prove_H1_u_cont_u2 hQ_cd2 hQ'_cd2 hφ_spec
  refine ⟨F_, u, fun β _ => ⟨hF_mon β, hF_deg β⟩, hF_P1, hu_cont,
    fun z hz => ⟨hu_diff z hz, hu0 z⟩, ?_⟩
  intro r hr hreg β hβ
  exact prove_H1_root_sum_u2 hn2 hFm hFd hF0 hα_deriv hQ_cd2 hφ_spec hr hreg hβ

end SourceFlowAndU

end Erdos114ComplexMobiusH1

private theorem h_1 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 :=
  Erdos114ComplexMobiusH1.prove_H1_u2

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2:
Universal circle lemniscate length bound <= 4 * pi * n for every monic degree-n polynomial Q
(n >= 28), proved by combining the 1D Cauchy-Crofton formula on the unit circle with Polya
projection measure inequality (volume (re image {|P| <= 1}) <= 4 via Chebyshev Vandermonde
lower bound and monomial-basis Vandermonde upper bound).
-/

namespace OMA.Erdos114UniversalCircleBound

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Real

noncomputable section


private lemma integral_abs_sin_sub_u4 (α : ℝ) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, |Real.sin (α - θ)| = 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [intervalIntegral.integral_comp_sub_left (fun u => |Real.sin u|) α]
  simp only [sub_zero]
  have hper : Function.Periodic (fun u : ℝ => |Real.sin u|) Real.pi := by
    intro u
    simp [Real.sin_add_pi]
  have hshift := hper.intervalIntegral_add_eq (α - Real.pi) 0
  have h1 : α - Real.pi + Real.pi = α := by ring
  have h2 : (0 : ℝ) + Real.pi = Real.pi := by ring
  rw [h1, h2] at hshift
  rw [hshift]
  have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi, |Real.sin u| = Real.sin u := by
    intro u hu
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)
  rw [intervalIntegral.integral_congr hcongr, integral_sin]
  simp
  norm_num

private lemma im_exp_neg_mul_u4 (θ : ℝ) (w : ℂ) :
    (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = ‖w‖ * Real.sin (Complex.arg w - θ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  rw [show Complex.exp (-(θ : ℂ) * Complex.I) * (‖w‖ * Complex.exp (Complex.arg w * Complex.I)) =
      (‖w‖ : ℂ) * Complex.exp ((Complex.arg w - θ : ℝ) * Complex.I) by
    push_cast
    rw [sub_mul, Complex.exp_sub, neg_mul, Complex.exp_neg]
    ring]
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

private lemma lintegral_abs_im_exp_neg_mul_u4 (w : ℂ) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * w).im| =
      ENNReal.ofReal (2 * ‖w‖) := by
  have hpt : ∀ θ : ℝ, |(Complex.exp (-(θ : ℂ) * Complex.I) * w).im| =
      ‖w‖ * |Real.sin (Complex.arg w - θ)| := by
    intro θ
    rw [im_exp_neg_mul_u4, abs_mul, abs_of_nonneg (norm_nonneg w)]
  simp_rw [hpt]
  have hcont : Continuous (fun θ : ℝ => ‖w‖ * |Real.sin (Complex.arg w - θ)|) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.sub continuous_id)).abs
  have hint : IntegrableOn (fun θ : ℝ => ‖w‖ * |Real.sin (Complex.arg w - θ)|) (Set.Ioo 0 Real.pi) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun θ => by positivity)]
  rw [MeasureTheory.integral_const_mul, integral_abs_sin_sub_u4, mul_comm]

private lemma det_smulRight_real_u4 (a : ℝ) :
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a).det = a := by
  rw [ContinuousLinearMap.det]
  have hlm : ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a) : ℝ →ₗ[ℝ] ℝ) =
      a • LinearMap.id := by
    ext
    simp [mul_comm]
  rw [hlm, LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]

private lemma area_formula_real_u4 {f f' : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hst : ∀ x ∈ s, f' x ≠ 0 → HasStrictDerivAt f (f' x) x) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ᵐ y, g y = ((f ⁻¹' {y} ∩ s).encard : ℝ≥0∞)) ∧
      ∫⁻ y, g y = ∫⁻ x in s, ENNReal.ofReal |f' x| := by
  let L : ℝ → (ℝ →L[ℝ] ℝ) := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' x)
  have hLdet : ∀ x, (L x).det = f' x := fun x => det_smulRight_real_u4 (f' x)
  have hfd : ∀ x ∈ s, HasFDerivWithinAt f (L x) s x := fun x hx => (hd x hx).hasFDerivWithinAt
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis ℝ
  have hbne : b.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hb.sUnion_eq
    rw [h, sUnion_empty] at this
    exact empty_ne_univ this
  obtain ⟨e, rfl⟩ := hbc.exists_eq_range hbne
  classical
  let W : ℕ → Set ℝ := fun n => if InjOn f (s ∩ e n) then e n else ∅
  let D := disjointed W
  have hWm : ∀ n, MeasurableSet (W n) := by
    intro n
    simp only [W]
    split_ifs
    · exact (hb.isOpen (mem_range_self n)).measurableSet
    · exact MeasurableSet.empty
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hWm
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed W
  have inj : ∀ n, InjOn f (s ∩ D n) := by
    intro n
    have hsub : D n ⊆ W n := disjointed_subset W n
    simp only [W] at hsub
    split_ifs at hsub with h
    · exact h.mono (inter_subset_inter_right _ hsub)
    · rw [subset_empty_iff] at hsub
      rw [hsub, inter_empty]
      exact injOn_empty f
  have cover : ∀ x ∈ s, f' x ≠ 0 → x ∈ ⋃ n, D n := by
    intro x hx hne
    rw [iUnion_disjointed]
    have hdet : (L x).det ≠ 0 := by rw [hLdet]; exact hne
    let Llin := LinearMap.equivOfDetNeZero (L x : ℝ →ₗ[ℝ] ℝ) hdet
    let Lc : ℝ ≃L[ℝ] ℝ := Llin.toContinuousLinearEquiv
    have hL : (Lc : ℝ →L[ℝ] ℝ) = L x := by
      ext
      rfl
    have hst' : HasStrictFDerivAt f (Lc : ℝ →L[ℝ] ℝ) x := hL ▸ (hst x hx hne).hasStrictFDerivAt
    obtain ⟨v, ⟨n, rfl⟩, hxv, hvs⟩ := hb.exists_subset_of_mem_open
      hst'.mem_toOpenPartialHomeomorph_source
      (hst'.toOpenPartialHomeomorph f).open_source
    have hinj : InjOn f (s ∩ e n) := by
      have := (hst'.toOpenPartialHomeomorph f).injOn
      rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at this
      exact this.mono (inter_subset_right.trans hvs)
    refine mem_iUnion.2 ⟨n, ?_⟩
    simp only [W, if_pos hinj]
    exact hxv
  let s0 := s \ ⋃ n, D n
  have hs0 : ∀ x ∈ s0, (L x).det = 0 := by
    intro x hx
    rw [hLdet]
    by_contra h
    exact hx.2 (cover x hx.1 h)
  have hnull : volume (f '' s0) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hfd x hx.1).mono sdiff_subset) hs0
  have himm : ∀ n, MeasurableSet (f '' (s ∩ D n)) := fun n =>
    measurable_image_of_fderivWithin (hs.inter (hDm n))
      (fun x hx => (hfd x hx.1).mono inter_subset_left) (inj n)
  refine ⟨fun y => ∑' n, (f '' (s ∩ D n)).indicator 1 y, ?_, ?_, ?_⟩
  · exact Measurable.tsum fun n => measurable_one.indicator (himm n)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
    have hpiece : ∀ n, ((f ⁻¹' {y} ∩ (s ∩ D n)).encard : ℝ≥0∞) =
        (f '' (s ∩ D n)).indicator 1 y := by
      intro n
      by_cases hyn : y ∈ f '' (s ∩ D n)
      · obtain ⟨x, hx, rfl⟩ := hyn
        have : f ⁻¹' {f x} ∩ (s ∩ D n) = {x} := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
          constructor
          · rintro ⟨hz, hzs⟩
            exact inj n hzs hx hz
          · rintro rfl
            exact ⟨rfl, hx⟩
        rw [this, indicator_of_mem (mem_image_of_mem f hx)]
        simp
      · have : f ⁻¹' {y} ∩ (s ∩ D n) = ∅ := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          intro hz hzs hzD
          exact hyn ⟨z, ⟨hzs, hzD⟩, hz⟩
        rw [this, indicator_of_notMem hyn]
        simp
    have hfin : ∀ n, (f ⁻¹' {y} ∩ (s ∩ D n)).Finite := by
      intro n
      refine Set.Subsingleton.finite ?_
      intro a ha c hc
      exact inj n ha.2 hc.2 (ha.1.trans hc.1.symm)
    have hU : f ⁻¹' {y} ∩ s = ⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion]
      constructor
      · rintro ⟨hxy, hxs⟩
        by_cases hx : x ∈ ⋃ n, D n
        · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
          exact ⟨n, hxy, hxs, hn⟩
        · exact absurd ⟨x, ⟨hxs, hx⟩, hxy⟩ hy
      · rintro ⟨n, hxy, hxs, -⟩
        exact ⟨hxy, hxs⟩
    have hUm : MeasurableSet (⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n))) :=
      MeasurableSet.iUnion fun n => (hfin n).measurableSet
    rw [hU, ← Measure.count_apply hUm, measure_iUnion _ fun n => (hfin n).measurableSet]
    · refine tsum_congr fun n => ?_
      rw [Measure.count_apply (hfin n).measurableSet, hpiece]
    · intro i j hij
      exact (hDd hij).mono (fun z hz => hz.2.2) (fun z hz => hz.2.2)
  · rw [lintegral_tsum fun n => (measurable_one.indicator (himm n)).aemeasurable]
    simp_rw [lintegral_indicator_one (himm _)]
    rw [← lintegral_inter_add_sdiff _ s (MeasurableSet.iUnion hDm)]
    have h0 : ∫⁻ x in s \ ⋃ n, D n, ENNReal.ofReal |f' x| = 0 := by
      rw [setLIntegral_congr_fun (hs.diff (MeasurableSet.iUnion hDm))
        (g := fun _ => 0) (fun x hx => by have := hs0 x hx; rw [hLdet] at this; simp [this])]
      simp
    rw [h0, add_zero, inter_iUnion, lintegral_iUnion (fun n => hs.inter (hDm n))]
    · refine tsum_congr fun n => ?_
      have hdet_eq : ∫⁻ x in s ∩ D n, ENNReal.ofReal |f' x| =
          ∫⁻ x in s ∩ D n, ENNReal.ofReal |(L x).det| :=
        setLIntegral_congr_fun (hs.inter (hDm n)) (fun x _ => by rw [hLdet])
      rw [hdet_eq, lintegral_abs_det_fderiv_eq_addHaar_image volume (hs.inter (hDm n))
        (fun x hx => (hfd x hx.1).mono inter_subset_left) (inj n)]
    · intro i j hij
      exact (hDd hij).mono inter_subset_right inter_subset_right

private lemma lintegral_encard_curve_proj_u4 {γ γ' : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hγ : ∀ r ∈ s, HasStrictDerivAt γ (γ' r) r) (θ : ℝ) :
    AEMeasurable (fun h : ℝ =>
      (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞)) volume ∧
    ∫⁻ h : ℝ, (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) =
      ∫⁻ r in s, ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * γ' r).im| := by
  let f : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im
  let f' : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * γ' r).im
  have hst : ∀ r ∈ s, HasStrictDerivAt f (f' r) r := by
    intro r hr
    have h1 : HasStrictDerivAt (fun t : ℝ => Complex.exp (-(θ : ℂ) * Complex.I) * γ t)
        (Complex.exp (-(θ : ℂ) * Complex.I) * γ' r) r :=
      (hγ r hr).const_mul (Complex.exp (-(θ : ℂ) * Complex.I))
    exact Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt r h1
  obtain ⟨g, hgm, hgae, hge⟩ := area_formula_real_u4 hs
    (fun r hr => (hst r hr).hasDerivAt.hasDerivWithinAt)
    (fun r hr _ => hst r hr)
  have hgae' : g =ᵐ[volume] fun h : ℝ =>
      (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) := by
    filter_upwards [hgae] with h hh
    rw [hh]
    congr 2
    ext r
    simp [f, and_comm]
  refine ⟨hgm.aemeasurable.congr hgae', ?_⟩
  rw [← hge]
  exact lintegral_congr_ae hgae'.symm

private lemma crofton_1d_curve_u4 {γ γ' : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hγ : ∀ r ∈ s, HasStrictDerivAt γ (γ' r) r) (hγ'_cont : ContinuousOn γ' s) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ∫⁻ h : ℝ, (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) =
      2 * ∫⁻ r in s, ENNReal.ofReal ‖γ' r‖ := by
  simp_rw [fun θ => (lintegral_encard_curve_proj_u4 hs hγ θ).2]
  have hmeas : AEMeasurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * γ' p.2).im|)
      ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict s)) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * γ' p.2).im|)
        ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine continuous_abs.comp_continuousOn ?_
      refine Complex.continuous_im.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ (hγ'_cont.comp continuousOn_snd fun p hp => hp.2)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).continuousOn
    have hprod_meas : MeasurableSet ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) :=
      measurableSet_Ioo.prod hs
    have hrest : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict s) =
        volume.restrict ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hrest]
    exact hcont.aemeasurable hprod_meas
  rw [lintegral_lintegral_swap hmeas]
  simp_rw [lintegral_abs_im_exp_neg_mul_u4]
  have h2 : ∀ r : ℝ, ENNReal.ofReal (2 * ‖γ' r‖) = 2 * ENNReal.ofReal ‖γ' r‖ := fun r => by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  simp_rw [h2]
  rw [lintegral_const_mul' 2 _ (by simp)]

-- Section 3a: Complex derivative helpers

private noncomputable def complexMulEquiv (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc)).restrictScalars ℝ

private lemma hasStrictFDerivAt_of_complex_hasStrictDerivAt_u4 {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasStrictDerivAt f f' z) (hne : f' ≠ 0) :
    HasStrictFDerivAt f (complexMulEquiv f' hne : ℂ →L[ℝ] ℂ) z := by
  have h1 : HasStrictFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ) z :=
    hf.hasStrictFDerivAt.restrictScalars ℝ
  convert h1 using 1
  ext v
  simp [complexMulEquiv, mul_comm]

private lemma poly_derivative_ne_zero_u4 {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) : Q.derivative ≠ 0 := by
  intro h0
  have hsub : n - 1 + 1 = n := by omega
  have hc : (derivative Q).coeff (n - 1) = (n : ℂ) := by
    have h1 : (derivative Q).coeff (n - 1) = Q.coeff n * (n : ℂ) := by
      rw [Polynomial.coeff_derivative, hsub]
      have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hsub
      rw [hcast]
    rw [h1, ← hQd, hQm.coeff_natDegree, one_mul]
  rw [h0, Polynomial.coeff_zero] at hc
  exact Nat.cast_ne_zero.mpr (by omega) hc.symm

private lemma poly_norm_bound_of_eval_le_u4 {Q : ℂ[X]} (hQm : Q.Monic) (hQd : 1 ≤ Q.natDegree)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, ‖Q.eval z‖ ≤ M → ‖z‖ ≤ R := by
  set n := Q.natDegree
  set K := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max 1 (M + K + 1), by positivity, fun z hz => ?_⟩
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := le_of_lt ((le_max_left _ _).trans_lt hgt)
  have hzMK : M + K + 1 < ‖z‖ := (le_max_right _ _).trans_lt hgt
  have hsum : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
    have h := congr_arg (Polynomial.eval z) hQm.as_sum
    simpa [n, Polynomial.eval_finsetSum] using h
  have hle : ‖z ^ n‖ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
    calc ‖z ^ n‖
        = ‖Q.eval z - ∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := by rw [hsum, add_sub_cancel_right]
      _ ≤ ‖Q.eval z‖ + ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := norm_sub_le _ _
      _ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
          gcongr; exact norm_sum_le _ _
  have hterm : ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ ≤ K * ‖z‖ ^ (n - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
      (norm_nonneg _)
  have hpow1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  rw [norm_pow, hpow] at hle
  nlinarith

private lemma poly_roots_sub_C_nodup_u4 {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    (Q - C w).roots.Nodup ∧ (Q - C w).roots.card = n := by
  have hdeg : (Q - C w).natDegree = n := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hQd
    · rw [Polynomial.natDegree_C]; omega
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hcard : (Q - C w).roots.card = n := by
    rw [← hdeg]
    exact (IsAlgClosed.splits (Q - C w)).natDegree_eq_card_roots.symm
  refine ⟨?_, hcard⟩
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_contra hgt
  push Not at hgt
  have hmul : 2 ≤ (Q - C w).rootMultiplicity z := hgt
  have hdvd : (X - C z) ^ 2 ∣ Q - C w :=
    (Polynomial.le_rootMultiplicity_iff hne).1 hmul
  obtain ⟨q, hq⟩ := hdvd
  have hqz : Q.eval z = w := by
    have h0 := congr_arg (Polynomial.eval z) hq
    simp at h0
    exact sub_eq_zero.mp h0
  have hd := congr_arg Polynomial.derivative hq
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
    mul_one] at hd
  have hdz := congr_arg (Polynomial.eval z) hd
  simp at hdz
  exact hreg z hqz hdz

private lemma poly_regular_roots_equiv_u4 {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    ∃ z : Fin n → ℂ, Function.Injective z ∧
      (∀ j, Q.eval (z j) = w) ∧
      (∀ u : ℂ, Q.eval u = w → ∃ j, z j = u) ∧
      ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
        ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
  obtain ⟨hnodup, hcard⟩ := poly_roots_sub_C_nodup_u4 hn hQd hreg
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, Polynomial.roots_zero, Multiset.card_zero] at hcard
    omega
  obtain ⟨l, hl⟩ := Quotient.exists_rep (Q - C w).roots
  have hl' : (l : Multiset ℂ) = (Q - C w).roots := hl
  have hlen : l.length = n := by
    have : (l : Multiset ℂ).card = n := by rw [hl', hcard]
    simpa using this
  have hlnodup : l.Nodup := by
    rw [← Multiset.coe_nodup, hl']
    exact hnodup
  let z : Fin n → ℂ := fun j => l[j.1]'(by omega)
  have hofFn : (List.ofFn z : Multiset ℂ) = (Q - C w).roots := by
    rw [← hl']
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp [z]
  have hinj : Function.Injective z := by
    intro i j hij
    have h1 : (⟨i.1, by omega⟩ : Fin l.length) = ⟨j.1, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hlnodup hij
    exact Fin.ext (by simpa using congr_arg Fin.val h1)
  have heval : ∀ j, Q.eval (z j) = w := by
    intro j
    have hmem : z j ∈ (Q - C w).roots := by
      rw [← hofFn]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, sub_eq_zero] at hmem
    exact hmem
  have hsurj : ∀ u : ℂ, Q.eval u = w → ∃ j, z j = u := by
    intro u hu
    have hmem : u ∈ (Q - C w).roots := by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, hu, sub_self]
    rw [← hofFn] at hmem
    exact List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
  have hsum : ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
      ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
    rw [← hofFn]
    simp [List.map_ofFn, List.sum_ofFn]
  exact ⟨z, hinj, heval, hsurj, hsum⟩

private lemma poly_hasStrictDerivAt_u4 (Q : ℂ[X]) (z : ℂ) :
    HasStrictDerivAt (fun w : ℂ => Q.eval w) (Q.derivative.eval z) z := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    have hfun : (fun w : ℂ => (p + q).eval w) = (fun w : ℂ => p.eval w + q.eval w) := by
      ext w; exact Polynomial.eval_add
    rw [hfun, Polynomial.derivative_add, Polynomial.eval_add]
    exact h
  | monomial k a =>
    have hpow : HasStrictDerivAt (fun w : ℂ => w ^ k) ((k : ℂ) * z ^ (k - 1)) z :=
      hasStrictDerivAt_pow k z
    have hmul := hpow.const_mul a
    have hfun : (fun w : ℂ => (monomial k a).eval w) = (fun w : ℂ => a * w ^ k) := by
      ext w; exact Polynomial.eval_monomial
    have hder : (derivative (monomial k a)).eval z = a * ((k : ℂ) * z ^ (k - 1)) := by
      rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      ring
    rw [hfun, hder]
    exact hmul


-- Section 3: Polynomial root branches on regular arcs of the unit circle

private def unitCirc_u4 (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I)

private def unitCirc_u4' (t : ℝ) : ℂ :=
  Complex.I * Complex.exp ((t : ℂ) * Complex.I)

private lemma unitCirc_norm_u4 (t : ℝ) : ‖unitCirc_u4 t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private lemma unitCirc_continuous_u4 : Continuous unitCirc_u4 :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private lemma unitCirc_u4'_u4_continuous_u4 : Continuous unitCirc_u4' :=
  continuous_const.mul unitCirc_continuous_u4

private lemma unitCirc_hasStrictDerivAt_u4 (t : ℝ) :
    HasStrictDerivAt unitCirc_u4 (unitCirc_u4' t) t := by
  have h1 : HasStrictDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasStrictDerivAt (x := t)).mul_const Complex.I
  have h2 := (Complex.hasStrictDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
  rw [mul_comm (Complex.exp _) Complex.I] at h2
  exact h2

private lemma unitCirc_norm_sub_le_u4 (s t : ℝ) : ‖unitCirc_u4 s - unitCirc_u4 t‖ ≤ |s - t| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := 1)
    (fun x _ => (unitCirc_hasStrictDerivAt_u4 x).hasDerivAt.differentiableAt)
    (fun x _ => by
      rw [(unitCirc_hasStrictDerivAt_u4 x).hasDerivAt.deriv]
      simp [unitCirc_u4', Complex.norm_exp_ofReal_mul_I])
    (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using h

private lemma unitCirc_injOn_Ioo_u4 : InjOn unitCirc_u4 (Ioo (0 : ℝ) (2 * Real.pi)) := by
  intro s hs t ht heq
  rw [unitCirc_u4, unitCirc_u4, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hk' : ((s : ℂ) - (t : ℂ) - (k : ℂ) * (2 * Real.pi)) * Complex.I = 0 := by
    linear_combination hk
  have hzero : (s : ℂ) - (t : ℂ) - (k : ℂ) * (2 * Real.pi) = 0 :=
    (mul_eq_zero.mp hk').resolve_right Complex.I_ne_zero
  have hreal : s - t - (k : ℝ) * (2 * Real.pi) = 0 := by
    have := congr_arg Complex.re hzero
    simpa using this
  have hlt1 : -(2 * Real.pi) < s - t := by linarith [hs.1, ht.2]
  have hlt2 : s - t < 2 * Real.pi := by linarith [hs.2, ht.1]
  have hk_lt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_lt2 : (k : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_lt1
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt2
    omega
  subst hk0
  simp at hreal
  linarith

private lemma exists_unitCirc_of_norm_eq_one_u4 {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), unitCirc_u4 t = w := by
  have hexp : Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at h
    exact h
  by_cases harg : 0 ≤ w.arg
  · refine ⟨w.arg, ⟨harg, lt_of_le_of_lt (Complex.arg_le_pi w) (by linarith [Real.pi_pos])⟩, hexp⟩
  · push Not at harg
    refine ⟨w.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩, ?_⟩
    rw [unitCirc_u4, Complex.ofReal_add, add_mul, Complex.exp_add]
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
    exact hexp

private lemma local_branches_at_reg_circ_u4 {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b r₀ : ℝ} (hr₀ : r₀ ∈ Ioo a b)
    (hreg : ∀ z : ℂ, Q.eval z = unitCirc_u4 r₀ → Q.derivative.eval z ≠ 0) :
    ∃ (δ : ℝ) (ψ : Fin n → ℝ → ℂ), 0 < δ ∧ Ioo (r₀ - δ) (r₀ + δ) ⊆ Ioo a b ∧
      (∀ j, ContinuousOn (ψ j) (Ioo (r₀ - δ) (r₀ + δ))) ∧
      (∀ j, ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Q.eval (ψ j r) = unitCirc_u4 r) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Function.Injective (fun j => ψ j r)) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ∀ z : ℂ, Q.eval z = unitCirc_u4 r → ∃ j, ψ j r = z) := by
  obtain ⟨z, hinj, heval, hsurj, -⟩ := poly_regular_roots_equiv_u4 hn hQd hreg
  let hf : ∀ j : Fin n, HasStrictFDerivAt (fun w => Q.eval w)
      (complexMulEquiv (Q.derivative.eval (z j)) (hreg (z j) (heval j)) : ℂ →L[ℝ] ℂ) (z j) :=
    fun j => hasStrictFDerivAt_of_complex_hasStrictDerivAt_u4
      (poly_hasStrictDerivAt_u4 Q (z j)) (hreg (z j) (heval j))
  let e : Fin n → OpenPartialHomeomorph ℂ ℂ := fun j =>
    (hf j).toOpenPartialHomeomorph (fun w => Q.eval w)
  have he_src : ∀ j, z j ∈ (e j).source := fun j =>
    (hf j).mem_toOpenPartialHomeomorph_source
  have he_coe : ∀ j w, e j w = Q.eval w := fun j w =>
    congr_fun (hf j).toOpenPartialHomeomorph_coe w
  have he_symm_apply : ∀ j w, w ∈ (e j).target → Q.eval ((e j).symm w) = w := fun j w hw => by
    rw [← he_coe j ((e j).symm w)]
    exact (e j).right_inv hw
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧
      (∀ j, Metric.ball (z j) ε ⊆ (e j).source) ∧
      (∀ i j, i ≠ j → Disjoint (Metric.ball (z i) ε) (Metric.ball (z j) ε)) := by
    have hε1 : ∀ j, ∃ ε > 0, Metric.ball (z j) ε ⊆ (e j).source := fun j =>
      Metric.isOpen_iff.mp (e j).open_source (z j) (he_src j)
    choose ε1 hε1_pos hε1_sub using hε1
    have hpair : ∀ i j : Fin n, ∃ d > 0, i ≠ j → d ≤ dist (z i) (z j) / 2 := by
      intro i j
      by_cases h : i = j
      · exact ⟨1, zero_lt_one, fun hne => absurd h hne⟩
      · refine ⟨dist (z i) (z j) / 2, by positivity [dist_pos.mpr (hinj.ne h)], fun _ => le_rfl⟩
    choose d hd_pos hd_le using hpair
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact Finset.univ_nonempty
    let ε_src := (Finset.univ.image ε1).min' (hne_fin.image _)
    let ε_sep := ((Finset.univ ×ˢ Finset.univ).image (fun p : Fin n × Fin n => d p.1 p.2)).min'
      ((hne_fin.product hne_fin).image _)
    have hε_src_pos : 0 < ε_src := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact hε1_pos j
    have hε_sep_pos : 0 < ε_sep := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
      exact hd_pos p.1 p.2
    refine ⟨min ε_src ε_sep, lt_min hε_src_pos hε_sep_pos, ?_, ?_⟩
    · intro j
      refine (Metric.ball_subset_ball ?_).trans (hε1_sub j)
      exact (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · intro i j hij
      rw [Set.disjoint_left]
      intro w hwi hwj
      have h1 : min ε_src ε_sep ≤ dist (z i) (z j) / 2 :=
        ((min_le_right _ _).trans (Finset.min'_le _ _
          (Finset.mem_image_of_mem (fun p : Fin n × Fin n => d p.1 p.2)
            (Finset.mem_univ (i, j))))).trans (hd_le i j hij)
      have htri := dist_triangle (z i) w (z j)
      rw [dist_comm w (z j)] at htri
      simp only [Metric.mem_ball, dist_comm w] at hwi hwj
      linarith
  obtain ⟨ε, hε_pos, hε_sub, hε_disj⟩ := hε_exists
  let Uj : Fin n → Set ℂ := fun j => (e j).target ∩ (e j).symm ⁻¹' Metric.ball (z j) ε
  have hUj_open : ∀ j, IsOpen (Uj j) := fun j =>
    (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target Metric.isOpen_ball
  have hUj_mem : ∀ j, unitCirc_u4 r₀ ∈ Uj j := fun j => by
    have ht : unitCirc_u4 r₀ ∈ (e j).target := by
      rw [← heval j, ← he_coe j]
      exact (e j).map_source (he_src j)
    refine ⟨ht, ?_⟩
    show (e j).symm (unitCirc_u4 r₀) ∈ Metric.ball (z j) ε
    rw [← heval j, ← he_coe j, (e j).left_inv (he_src j)]
    exact Metric.mem_ball_self hε_pos
  have hU_open : IsOpen (⋂ j : Fin n, Uj j) := isOpen_iInter_of_finite hUj_open
  have hU_mem : unitCirc_u4 r₀ ∈ ⋂ j : Fin n, Uj j := Set.mem_iInter.mpr hUj_mem
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hU_open (unitCirc_u4 r₀) hU_mem
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le_u4 hQm (by omega) 1 (by norm_num)
  let K : Set ℂ := Metric.closedBall 0 R \ ⋃ j : Fin n, Metric.ball (z j) ε
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).diff (isOpen_iUnion fun j => Metric.isOpen_ball)
  have hδ₂_exists : ∃ δ₂ > 0, ∀ w ∈ K, δ₂ ≤ ‖Q.eval w - unitCirc_u4 r₀‖ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨w₀, hw₀K, hw₀min⟩ := hK_comp.exists_isMinOn hKne
        ((Q.continuous.sub continuous_const).norm.continuousOn)
      have hw₀_pos : 0 < ‖Q.eval w₀ - unitCirc_u4 r₀‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        obtain ⟨j, hj⟩ := hsurj w₀ heq
        exact hw₀K.2 (Set.mem_iUnion.mpr ⟨j, by rw [← hj]; exact Metric.mem_ball_self hε_pos⟩)
      exact ⟨‖Q.eval w₀ - unitCirc_u4 r₀‖, hw₀_pos, fun w hw => hw₀min hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun w hw => by rw [hKne] at hw; exact hw.elim⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hδ₂_exists
  let δ := min (min (min (r₀ - a) (b - r₀)) δ₁) δ₂
  have hδ_pos : 0 < δ := by
    have ha : 0 < r₀ - a := sub_pos.mpr hr₀.1
    have hb : 0 < b - r₀ := sub_pos.mpr hr₀.2
    positivity
  let ψ : Fin n → ℝ → ℂ := fun j r => (e j).symm (unitCirc_u4 r)
  have hmemU : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), unitCirc_u4 r ∈ ⋂ j : Fin n, Uj j := by
    intro r hr
    apply hδ₁_sub
    rw [Metric.mem_ball, Complex.dist_eq]
    have h0 := unitCirc_norm_sub_le_u4 r r₀
    have h1 : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h2 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine ⟨δ, ψ, hδ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have h1 : δ ≤ r₀ - a := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 : δ ≤ b - r₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · intro j
    have hmap : MapsTo unitCirc_u4 (Ioo (r₀ - δ) (r₀ + δ)) (e j).target :=
      fun r hr => (Set.mem_iInter.mp (hmemU r hr) j).1
    exact (e j).continuousOn_symm.comp unitCirc_continuous_u4.continuousOn hmap
  · intro j r hr
    exact he_symm_apply j (unitCirc_u4 r) (Set.mem_iInter.mp (hmemU r hr) j).1
  · intro r hr i j hij
    by_contra hne
    have hi : ψ i r ∈ Metric.ball (z i) ε := (Set.mem_iInter.mp (hmemU r hr) i).2
    have hj : ψ j r ∈ Metric.ball (z j) ε := (Set.mem_iInter.mp (hmemU r hr) j).2
    dsimp only at hij
    rw [hij] at hi
    exact Set.disjoint_left.mp (hε_disj i j hne) hi hj
  · intro r hr w hw
    have hdist : ‖Q.eval w - unitCirc_u4 r₀‖ < δ₂ := by
      rw [hw]
      have h0 := unitCirc_norm_sub_le_u4 r r₀
      have h1 : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have h2 : δ ≤ δ₂ := min_le_right _ _
      linarith
    have hwR : w ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR_bound w (by rw [hw, unitCirc_norm_u4])
    have hw_union : w ∈ ⋃ j : Fin n, Metric.ball (z j) ε := by
      by_contra hnot
      have := hδ₂_le w ⟨hwR, hnot⟩
      linarith
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw_union
    refine ⟨j, ?_⟩
    have hw_src : w ∈ (e j).source := hε_sub j hj
    dsimp [ψ]
    rw [← hw, ← he_coe j w, (e j).left_inv hw_src]

private lemma clopen_subset_eq_univ_of_isPreconnected_u4 {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {A : Set S} (hA : IsClopen A) (hne : A.Nonempty) :
    A = Set.univ := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  exact hA.eq_univ hne

private lemma unique_lift_on_uIcc_circ_u4 {Q : ℂ[X]} {a b r₀ c : ℝ}
    (hr₀ : r₀ ∈ Ioo a b) (hc : c ∈ Ioo a b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc_u4 r → Q.derivative.eval z ≠ 0)
    {u v : ℝ → ℂ} (hu : ContinuousOn u (uIcc r₀ c)) (hv : ContinuousOn v (uIcc r₀ c))
    (hQu : ∀ r ∈ uIcc r₀ c, Q.eval (u r) = unitCirc_u4 r)
    (hQv : ∀ r ∈ uIcc r₀ c, Q.eval (v r) = unitCirc_u4 r)
    (heq₀ : u r₀ = v r₀) :
    ∀ r ∈ uIcc r₀ c, u r = v r := by
  let S : Set ℝ := uIcc r₀ c
  have hS_sub : S ⊆ Ioo a b := by
    intro r hr
    rw [Set.mem_uIcc] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
    · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
  have hA_closed : IsClosed {r : S | u r.1 = v r.1} := by
    have hcu : Continuous (fun r : S => u r.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun r : S => v r.1) := continuousOn_iff_continuous_domRestrict.mp hv
    exact isClosed_eq hcu hcv
  have hA_open : IsOpen {r : S | u r.1 = v r.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨r, hrS⟩ heq
    have hne : Q.derivative.eval (u r) ≠ 0 := hreg r (hS_sub hrS) (u r) (hQu r hrS)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt_u4 (poly_hasStrictDerivAt_u4 Q (u r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : u r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hcu : Continuous (fun t : S => u t.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun t : S => v t.1) := continuousOn_iff_continuous_domRestrict.mp hv
    have hnbhd : {t : S | u t.1 ∈ e.source ∧ v t.1 ∈ e.source} ∈ 𝓝 (⟨r, hrS⟩ : S) := by
      refine Filter.inter_mem ?_ ?_
      · exact hcu.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
      · exact hcv.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rw [← heq]; exact hsrc))
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨t, htS⟩ ⟨htu, htv⟩
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    exact e.injOn htu htv (by rw [hcoe, hcoe, hQu t htS, hQv t htS])
  have huniv : {r : S | u r.1 = v r.1} = Set.univ :=
    clopen_subset_eq_univ_of_isPreconnected_u4 isPreconnected_uIcc ⟨hA_closed, hA_open⟩
      ⟨⟨r₀, left_mem_uIcc⟩, heq₀⟩
  intro r hr
  have : (⟨r, hr⟩ : S) ∈ ({t : S | u t.1 = v t.1} : Set S) := by rw [huniv]; trivial
  exact this

private lemma exists_branches_on_Ioo_circ_u4 {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc_u4 r → Q.derivative.eval z ≠ 0) :
    ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = unitCirc_u4 r) ∧
      (∀ j, ∀ r ∈ Ioo a b, HasStrictDerivAt (γ j) (unitCirc_u4' r / Q.derivative.eval (γ j r)) r) ∧
      (∀ j, ContinuousOn (fun r => unitCirc_u4' r / Q.derivative.eval (γ j r)) (Ioo a b)) ∧
      (∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r)) ∧
      (∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc_u4 r → ∃ j, γ j r = z) := by
  set r₀ : ℝ := (a + b) / 2 with hr₀_def
  have hr₀ : r₀ ∈ Ioo a b := ⟨by linarith [hr₀_def], by linarith [hr₀_def]⟩
  obtain ⟨z₀, hz₀_inj, hz₀_eval, -, -⟩ := poly_regular_roots_equiv_u4 (by omega) hQd (hreg r₀ hr₀)
  let Good : ℝ → Prop := fun c =>
    ∃ γ : Fin n → ℝ → ℂ, (∀ j, γ j r₀ = z₀ j) ∧
      (∀ j, ContinuousOn (γ j) (uIcc r₀ c)) ∧
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γ j r) = unitCirc_u4 r)
  have hGood_r₀ : Good r₀ :=
    ⟨fun j _ => z₀ j, fun _ => rfl, fun _ => continuousOn_const, fun j r hr => by
      rw [uIcc_self, Set.mem_singleton_iff] at hr; rw [hr]; exact hz₀_eval j⟩
  have hstep : ∀ c ∈ Ioo a b, ∀ c' ∈ Ioo a b, Good c →
      (∃ ψ : Fin n → ℝ → ℂ,
        (∀ j, ContinuousOn (ψ j) (uIcc c c')) ∧
        (∀ j, ∀ r ∈ uIcc c c', Q.eval (ψ j r) = unitCirc_u4 r) ∧
        (∀ z : ℂ, Q.eval z = unitCirc_u4 c → ∃ k, ψ k c = z)) →
      Good c' := by
    intro c hc c' hc' ⟨γ, hγ0, hγc, hγQ⟩ ⟨ψ, hψc, hψQ, hψsurj⟩
    have hmatch : ∀ j : Fin n, ∃ k : Fin n, ψ k c = γ j c := fun j =>
      hψsurj (γ j c) (hγQ j c right_mem_uIcc)
    choose perm hperm using hmatch
    classical
    let γ' : Fin n → ℝ → ℂ := fun j r => if r ∈ uIcc r₀ c then γ j r else ψ (perm j) r
    have hsub : uIcc r₀ c' ⊆ uIcc r₀ c ∪ uIcc c c' := by
      intro r hr
      rw [Set.mem_uIcc] at hr
      by_cases hrc : r ∈ uIcc r₀ c
      · exact Or.inl hrc
      · refine Or.inr ?_
        rw [Set.mem_uIcc] at hrc ⊢
        push Not at hrc
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hrc.1 h1).le, h2⟩
        · have hrc_lt : r < c := by
            by_contra hge; push Not at hge
            exact not_lt.mpr h2 (hrc.2 hge)
          exact Or.inr ⟨h1, hrc_lt.le⟩
    refine ⟨γ', ?_, ?_, ?_⟩
    · intro j
      simp [γ', left_mem_uIcc, hγ0 j]
    · intro j
      have hc1 : ContinuousOn (γ' j) (uIcc r₀ c) :=
        (hγc j).congr fun r hr => by simp [γ', hr]
      have hc2 : ContinuousOn (γ' j) (uIcc c c') := by
        refine (hψc (perm j)).congr fun r hr => ?_
        by_cases hrc : r ∈ uIcc r₀ c
        · simp only [γ', hrc, ↓reduceIte]
          have hsub_both : uIcc c r ⊆ uIcc r₀ c ∧ uIcc c r ⊆ uIcc c c' := by
            constructor
            · intro t ht
              rw [Set.mem_uIcc] at ht hrc ⊢
              rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
            · intro t ht
              rw [Set.mem_uIcc] at ht hr ⊢
              rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
          have hr_mem : r ∈ Ioo a b := by
            rw [Set.mem_uIcc] at hrc
            rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
            · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
          exact (unique_lift_on_uIcc_circ_u4 hc hr_mem hreg
            ((hγc j).mono hsub_both.1) ((hψc (perm j)).mono hsub_both.2)
            (fun t ht => hγQ j t (hsub_both.1 ht))
            (fun t ht => hψQ (perm j) t (hsub_both.2 ht))
            (hperm j).symm) r right_mem_uIcc
        · simp [γ', hrc]
      exact (hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).mono hsub
    · intro j r hr
      by_cases hrc : r ∈ uIcc r₀ c
      · simp only [γ', hrc, ↓reduceIte]; exact hγQ j r hrc
      · simp only [γ', hrc, ↓reduceIte]
        have hr2 : r ∈ uIcc c c' := (hsub hr).resolve_left hrc
        exact hψQ (perm j) r hr2
  have hGood_open : IsOpen {x : Ioo a b | Good x.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨c, hc⟩ hGc
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
      local_branches_at_reg_circ_u4 (by omega) hQm hQd hc (hreg c hc)
    have hnbhd : {x : Ioo a b | x.1 ∈ Ioo (c - δ) (c + δ)} ∈ 𝓝 (⟨c, hc⟩ : Ioo a b) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨c', hc'⟩ hcc'
    have hsub_u : uIcc c c' ⊆ Ioo (c - δ) (c + δ) := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
    exact hstep c hc c' hc' hGc ⟨ψ, fun j => (hψc j).mono hsub_u,
      fun j r hr => hψQ j r (hsub_u hr), hψsurj c ⟨by linarith, by linarith⟩⟩
  have hGood_closed : IsClosed {x : Ioo a b | Good x.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨c, hc⟩ hnotGc
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
      local_branches_at_reg_circ_u4 (by omega) hQm hQd hc (hreg c hc)
    have hnbhd : {x : Ioo a b | x.1 ∈ Ioo (c - δ) (c + δ)} ∈ 𝓝 (⟨c, hc⟩ : Ioo a b) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨c', hc'⟩ hcc' hGc'
    apply hnotGc
    have hsub_u : uIcc c' c ⊆ Ioo (c - δ) (c + δ) := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
    exact hstep c' hc' c hc hGc' ⟨ψ, fun j => (hψc j).mono hsub_u,
      fun j r hr => hψQ j r (hsub_u hr), hψsurj c' hcc'⟩
  have hGood_univ : {x : Ioo a b | Good x.1} = Set.univ :=
    clopen_subset_eq_univ_of_isPreconnected_u4 isPreconnected_Ioo ⟨hGood_closed, hGood_open⟩
      ⟨⟨r₀, hr₀⟩, hGood_r₀⟩
  have hGood_all : ∀ c ∈ Ioo a b, Good c := fun c hc => by
    have : (⟨c, hc⟩ : Ioo a b) ∈ ({x : Ioo a b | Good x.1} : Set (Ioo a b)) := by
      rw [hGood_univ]; trivial
    exact this
  classical
  let γ : Fin n → ℝ → ℂ := fun j r =>
    if hr : r ∈ Ioo a b then (Classical.choose (hGood_all r hr)) j r else 0
  have hγ_eq_choose : ∀ c (hc : c ∈ Ioo a b),
      ∀ (γc : Fin n → ℝ → ℂ), (∀ j, γc j r₀ = z₀ j) →
      (∀ j, ContinuousOn (γc j) (uIcc r₀ c)) →
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γc j r) = unitCirc_u4 r) →
      ∀ j, ∀ r ∈ uIcc r₀ c, γ j r = γc j r := by
    intro c hc γc h0 hcc hcQ j r hr
    have hr_mem : r ∈ Ioo a b := by
      rw [Set.mem_uIcc] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
      · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
    simp only [γ, hr_mem, ↓reduceDIte]
    have hspec := Classical.choose_spec (hGood_all r hr_mem)
    have hsub_r : uIcc r₀ r ⊆ uIcc r₀ c := by
      intro t ht
      rw [Set.mem_uIcc] at ht hr ⊢
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
    exact unique_lift_on_uIcc_circ_u4 hr₀ hr_mem hreg
      (hspec.2.1 j) ((hcc j).mono hsub_r)
      (hspec.2.2 j) (fun t ht => hcQ j t (hsub_r ht))
      (by rw [hspec.1 j, h0 j]) r right_mem_uIcc
  have hγQ : ∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = unitCirc_u4 r := by
    intro j r hr
    simp only [γ, hr, ↓reduceDIte]
    exact (Classical.choose_spec (hGood_all r hr)).2.2 j r right_mem_uIcc
  have hγ_cont : ∀ j, ContinuousOn (γ j) (Ioo a b) := by
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    rintro ⟨r, hr⟩
    obtain ⟨c, hc, hrc⟩ : ∃ c ∈ Ioo a b, r ∈ interior (uIcc r₀ c) ∨ r = r₀ := by
      by_cases h : r = r₀
      · exact ⟨r₀, hr₀, Or.inr h⟩
      · rcases lt_or_gt_of_ne h with hlt | hgt
        · refine ⟨(a + r) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [Set.uIcc_of_ge (by linarith [hr.1] : (a + r) / 2 ≤ r₀), interior_Icc]
          exact ⟨by linarith [hr.1], hlt⟩
        · refine ⟨(r + b) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [Set.uIcc_of_le (by linarith [hr.2] : r₀ ≤ (r + b) / 2), interior_Icc]
          exact ⟨hgt, by linarith [hr.2]⟩
    rcases hrc with hint | rfl
    · obtain ⟨γc, h0, hcc, hcQ⟩ := hGood_all c hc
      have heq_on : ∀ t ∈ uIcc r₀ c, γ j t = γc j t := hγ_eq_choose c hc γc h0 hcc hcQ j
      have hca : ContinuousAt (γ j) r := by
        have hca' : ContinuousAt (γc j) r := (hcc j).continuousAt (mem_interior_iff_mem_nhds.mp hint)
        refine hca'.congr ?_
        filter_upwards [mem_interior_iff_mem_nhds.mp hint] with t ht
        exact (heq_on t ht).symm
      exact hca.comp continuous_subtype_val.continuousAt
    · set cL := (a + r₀) / 2 with hcL_def
      set cR := (r₀ + b) / 2 with hcR_def
      have hcL : cL ∈ Ioo a b := ⟨by linarith [hr₀.1, hcL_def], by linarith [hr₀.2, hcL_def]⟩
      have hcR : cR ∈ Ioo a b := ⟨by linarith [hr₀.1, hcR_def], by linarith [hr₀.2, hcR_def]⟩
      obtain ⟨γL, h0L, hcL_cont, hQL⟩ := hGood_all cL hcL
      obtain ⟨γR, h0R, hcR_cont, hQR⟩ := hGood_all cR hcR
      have h1 : ContinuousOn (γ j) (Icc cL r₀) := by
        have : Icc cL r₀ = uIcc r₀ cL := (Set.uIcc_of_ge (by linarith [hr₀.1, hcL_def])).symm
        rw [this]
        exact (hcL_cont j).congr fun t ht => hγ_eq_choose cL hcL γL h0L hcL_cont hQL j t ht
      have h2 : ContinuousOn (γ j) (Icc r₀ cR) := by
        have : Icc r₀ cR = uIcc r₀ cR := (Set.uIcc_of_le (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact (hcR_cont j).congr fun t ht => hγ_eq_choose cR hcR γR h0R hcR_cont hQR j t ht
      have hU : ContinuousOn (γ j) (Icc cL cR) := by
        have : Icc cL cR = Icc cL r₀ ∪ Icc r₀ cR :=
          (Set.Icc_union_Icc_eq_Icc (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      have hca : ContinuousAt (γ j) r₀ :=
        hU.continuousAt (Icc_mem_nhds (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def]))
      exact ContinuousAt.comp (f := Subtype.val) (g := γ j) hca continuous_subtype_val.continuousAt
  have hγ_deriv : ∀ j, ∀ r ∈ Ioo a b,
      HasStrictDerivAt (γ j) (unitCirc_u4' r / Q.derivative.eval (γ j r)) r := by
    intro j r hr
    have hne : Q.derivative.eval (γ j r) ≠ 0 := hreg r hr (γ j r) (hγQ j r hr)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt_u4 (poly_hasStrictDerivAt_u4 Q (γ j r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : γ j r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hinv_f := hf.to_localInverse
    rw [hγQ j r hr] at hinv_f
    have hcomp_f := hinv_f.comp r (unitCirc_hasStrictDerivAt_u4 r).hasStrictFDerivAt
    have hlin : (((complexMulEquiv (Q.derivative.eval (γ j r)) hne).symm : ℂ →L[ℝ] ℂ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (unitCirc_u4' r))) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (unitCirc_u4' r / Q.derivative.eval (γ j r)) := by
      ext
      simp [complexMulEquiv, div_eq_inv_mul, mul_comm]
    have hcomp : HasStrictDerivAt (fun t : ℝ => e.symm (unitCirc_u4 t))
        (unitCirc_u4' r / Q.derivative.eval (γ j r)) r := by
      rw [hlin] at hcomp_f
      exact hcomp_f
    have hca : ContinuousAt (γ j) r := (hγ_cont j).continuousAt (isOpen_Ioo.mem_nhds hr)
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    have hmem : ∀ᶠ t in 𝓝 r, γ j t = e.symm (unitCirc_u4 t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr,
        hca.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with t ht htsrc
      have hQt : Q.eval (γ j t) = unitCirc_u4 t := hγQ j t ht
      have hli := e.left_inv htsrc
      rw [hcoe, hQt] at hli
      exact hli.symm
    exact hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.symm hmem)
  have hγ'_cont : ∀ j, ContinuousOn (fun r => unitCirc_u4' r / Q.derivative.eval (γ j r)) (Ioo a b) := by
    intro j
    exact unitCirc_u4'_u4_continuous_u4.continuousOn.div
      (Q.derivative.continuous.comp_continuousOn (hγ_cont j))
      (fun r hr => hreg r hr (γ j r) (hγQ j r hr))
  have hγ_inj : ∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r) := by
    intro r hr i j hij
    have hspec := Classical.choose_spec (hGood_all r hr)
    have hi_eq : ∀ t ∈ uIcc r₀ r, γ i t = (Classical.choose (hGood_all r hr)) i t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 i
    have hj_eq : ∀ t ∈ uIcc r₀ r, γ j t = (Classical.choose (hGood_all r hr)) j t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 j
    have heq_all := unique_lift_on_uIcc_circ_u4 hr hr₀ hreg
      ((hspec.2.1 i).mono (by rw [uIcc_comm])) ((hspec.2.1 j).mono (by rw [uIcc_comm]))
      (fun t ht => hspec.2.2 i t (by rwa [uIcc_comm] at ht))
      (fun t ht => hspec.2.2 j t (by rwa [uIcc_comm] at ht))
      (by rw [← hi_eq r right_mem_uIcc, ← hj_eq r right_mem_uIcc]; exact hij)
    have h0 := heq_all r₀ right_mem_uIcc
    rw [hspec.1 i, hspec.1 j] at h0
    exact hz₀_inj h0
  have hγ_surj : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc_u4 r → ∃ j, γ j r = z := by
    intro r hr z hz
    obtain ⟨w, hwinj, hweval, hwsurj, -⟩ := poly_regular_roots_equiv_u4 (by omega) hQd (hreg r hr)
    have himg_sub : Finset.univ.image (fun j : Fin n => γ j r) ⊆
        Finset.univ.image (fun j : Fin n => w j) := by
      intro u hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨k, hk⟩ := hwsurj (γ j r) (hγQ j r hr)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    have hcard_eq : (Finset.univ.image (fun j : Fin n => γ j r)).card =
        (Finset.univ.image (fun j : Fin n => w j)).card := by
      rw [Finset.card_image_of_injective _ (hγ_inj r hr),
        Finset.card_image_of_injective _ hwinj]
    have heq_set := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
    obtain ⟨k, hk⟩ := hwsurj z hz
    have hz_mem : z ∈ Finset.univ.image (fun j : Fin n => γ j r) := by
      rw [heq_set]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hz_mem
    exact ⟨j, hj⟩
  exact ⟨γ, hγQ, hγ_deriv, hγ'_cont, hγ_inj, hγ_surj⟩

-- Section 4: Crofton identity for lemniscates of monic polynomials

private lemma lemniscate_line_roots_finite_and_card_le_u4 {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) (θ h : ℝ) :
    let S : Set ℝ := {x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}
    S.Finite ∧ S.ncard ≤ 2 * n := by
  intro S
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  let L : ℂ[X] := C u * X + C (u * ((h : ℂ) * Complex.I))
  have hL_deg : L.natDegree = 1 := by
    have h1 : (C u * X : ℂ[X]).natDegree = 1 := Polynomial.natDegree_C_mul_X u hu_ne
    have hlt : (C (u * ((h : ℂ) * Complex.I)) : ℂ[X]).natDegree < (C u * X : ℂ[X]).natDegree := by
      rw [Polynomial.natDegree_C, h1]; exact zero_lt_one
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]
  have hL_lc : L.leadingCoeff = u := by
    rw [Polynomial.leadingCoeff, hL_deg]
    simp [L]
  let q : ℂ[X] := P.comp L
  have hq_deg : q.natDegree = n := by
    rw [Polynomial.natDegree_comp, hPd, hL_deg, mul_one]
  have hq_lc : q.leadingCoeff = u ^ n := by
    rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; exact one_ne_zero), hPm.leadingCoeff,
      one_mul, hL_lc, hPd]
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hq_lc
    exact pow_ne_zero n hu_ne hq_lc.symm
  let qbar : ℂ[X] := q.map (starRingEnd ℂ)
  have hqb_deg : qbar.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective, hq_deg]
  have hqb_lc : qbar.leadingCoeff = starRingEnd ℂ (u ^ n) := by
    rw [Polynomial.leadingCoeff_map_of_injective (starRingEnd ℂ).injective, hq_lc]
  have hqb_ne : qbar ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hqb_lc
    exact (map_ne_zero (starRingEnd ℂ)).mpr (pow_ne_zero n hu_ne) hqb_lc.symm
  have hprod_deg : (q * qbar).natDegree = 2 * n := by
    rw [Polynomial.natDegree_mul hq_ne hqb_ne, hq_deg, hqb_deg]; omega
  let R : ℂ[X] := q * qbar - 1
  have hR_deg : R.natDegree = 2 * n := by
    have hlt : (1 : ℂ[X]).natDegree < (q * qbar).natDegree := by
      rw [Polynomial.natDegree_one, hprod_deg]; omega
    dsimp only [R]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_neg]),
      hprod_deg]
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hR_deg; omega
  have hsub : (fun x : ℝ => (x : ℂ)) '' S ⊆ (R.roots.toFinset : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
    have hLx : L.eval (x : ℂ) = u * ((x : ℂ) + (h : ℂ) * Complex.I) := by
      simp [L, mul_add]
    have hqx : q.eval (x : ℂ) = P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
      rw [Polynomial.eval_comp, hLx]
    have hqbx : qbar.eval (x : ℂ) = starRingEnd ℂ (q.eval (x : ℂ)) := by
      dsimp only [qbar]
      rw [Polynomial.eval_map]
      have h1 : Polynomial.eval₂ (starRingEnd ℂ) (x : ℂ) q =
          (starRingEnd ℂ) (q.eval ((starRingEnd ℂ) (x : ℂ))) := by
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => simp [Polynomial.eval₂_add, Polynomial.eval_add, map_add, hp₁, hp₂]
        | monomial k a =>
          simp only [Polynomial.eval₂_monomial, Polynomial.eval_monomial, map_mul, map_pow,
            RingHomCompTriple.comp_apply]
          congr 1
      rw [h1, Complex.conj_ofReal]
    have hnorm : ‖q.eval (x : ℂ)‖ = 1 := by rw [hqx]; exact hx
    have hns : Complex.normSq (q.eval (x : ℂ)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, hqbx]
    rw [Complex.mul_conj, hns, Complex.ofReal_one, sub_self]
  have hfin_img : ((fun x : ℝ => (x : ℂ)) '' S).Finite :=
    (Finset.finite_toSet _).subset hsub
  have hfin : S.Finite := hfin_img.of_finite_image Complex.ofReal_injective.injOn
  refine ⟨hfin, ?_⟩
  calc S.ncard = ((fun x : ℝ => (x : ℂ)) '' S).ncard :=
        (Set.ncard_image_of_injective S Complex.ofReal_injective).symm
    _ ≤ (R.roots.toFinset : Set ℂ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = R.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ R.roots.card := Multiset.toFinset_card_le _
    _ ≤ R.natDegree := Polynomial.card_roots' R
    _ = 2 * n := hR_deg

private lemma lemniscate_line_empty_of_abs_gt_u4 {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    ∃ R > 0, ∀ θ h : ℝ, R < |h| →
      {x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1} = ∅ := by
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le_u4 hPm (by omega) 1 (by norm_num)
  refine ⟨R, hR_pos, fun θ h hh => ?_⟩
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hx
  have hle := hR_bound _ (le_of_eq hx)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at hle
  have him : |h| ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := by
    calc |h| = |((x : ℂ) + (h : ℂ) * Complex.I).im| := by simp
      _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
  linarith

private lemma encard_biUnion_finset_u4 {α ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → Set α)
    (hdisj : (t : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ t, f i).encard = ∑ i ∈ t, (f i).encard := by
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    rw [Set.encard_union_eq hdisj_a, ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]


-- Section 4: Polya projection inequality (volume (re '' {|P| <= 1}) <= 4)

private lemma fin_sum_card_Ioi_mul_two_u4 (m : ℕ) :
    2 * ∑ i : Fin m, (Finset.Ioi i).card = m * (m - 1) := by
  have hpair : ∀ i : Fin m, (Finset.Iio i).card + (Finset.Ioi i).card = m - 1 := by
    intro i
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Iio] at hx1; rw [Finset.mem_Ioi] at hx2
      exact lt_asymm hx1 hx2
    have hunion : Finset.Iio i ∪ Finset.Ioi i = Finset.univ.erase i := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ne_iff_lt_or_gt.symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]
  have hsymm : ∑ i : Fin m, (Finset.Iio i).card = ∑ i : Fin m, (Finset.Ioi i).card := by
    have h1 : ∑ i : Fin m, (Finset.Iio i).card =
        ∑ i : Fin m, ∑ j : Fin m, if j < i then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter]; congr 1; ext j; simp
    have h2 : ∑ i : Fin m, (Finset.Ioi i).card =
        ∑ i : Fin m, ∑ j : Fin m, if i < j then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter]; congr 1; ext j; simp
    rw [h1, h2, Finset.sum_comm]
  have htot : ∑ i : Fin m, ((Finset.Iio i).card + (Finset.Ioi i).card) = m * (m - 1) := by
    simp_rw [hpair]; simp
  rw [Finset.sum_add_distrib, hsymm, ← two_mul] at htot
  exact htot

private lemma prod_erase_eq_sq_prod_Ioi_u4 {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hsymm : ∀ i j, f i j = f j i) :
    (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, f i j) ^ 2 := by
  have hsplit : ∀ i : Fin m,
      ∏ j ∈ Finset.univ.erase i, f i j =
        (∏ j ∈ Finset.Iio i, f i j) * (∏ j ∈ Finset.Ioi i, f i j) := by
    intro i
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Iio] at hx1; rw [Finset.mem_Ioi] at hx2
      exact lt_asymm hx1 hx2
    have hunion : Finset.Iio i ∪ Finset.Ioi i = Finset.univ.erase i := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ne_iff_lt_or_gt.symm
    rw [← hunion, Finset.prod_union hdisj]
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, sq]
  congr 1
  have h1 : ∀ i : Fin m, ∏ j ∈ Finset.Iio i, f i j =
      ∏ j : Fin m, if j < i then f i j else 1 := fun i => by
    rw [← Finset.prod_filter]; congr 1; ext j; simp
  have h2 : ∀ j : Fin m, ∏ i ∈ Finset.Ioi j, f j i =
      ∏ i : Fin m, if j < i then f j i else 1 := fun j => by
    rw [← Finset.prod_filter]; congr 1; ext i; simp
  simp_rw [h1, h2]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> [exact hsymm i j; rfl]

private lemma derivative_prod_X_sub_C_u4 {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ) :
    (∏ k ∈ s, (X - C (u k))).derivative =
      ∑ k ∈ s, ∏ l ∈ s.erase k, (X - C (u l)) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, one_mul, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hka : k ≠ a := fun h => ha (h ▸ hk)
    rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert (by simp [ha])]

private lemma chebyshev_vandermonde_lower_bound_u4 (m : ℕ) (hm : 1 ≤ m) :
    let u : Fin m → ℝ := fun j => Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))
    (∀ j : Fin m, -1 < u j ∧ u j < 1) ∧
    (1 : ℝ) ≤ (2 : ℝ) ^ (m * (m - 1)) *
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |u j - u i|) ^ 2 := by
  intro u
  let θ : Fin m → ℝ := fun j => (2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hθ_bounds : ∀ j : Fin m, 0 < θ j ∧ θ j < Real.pi := by
    intro j
    have hj_le : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
    constructor
    · dsimp only [θ]; positivity
    · dsimp only [θ]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
      nlinarith [Real.pi_pos]
  have hu_bounds : ∀ j : Fin m, -1 < u j ∧ u j < 1 := by
    intro j
    have h1 := hθ_bounds j
    constructor
    · rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨le_of_lt h1.1, le_of_lt h1.2⟩ ⟨le_of_lt Real.pi_pos, le_rfl⟩ h1.2
    · rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩ ⟨le_of_lt h1.1, le_of_lt h1.2⟩ h1.1
  refine ⟨hu_bounds, ?_⟩
  have hθ_strictMono : StrictMono θ := by
    intro i j hij
    dsimp only [θ]
    have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) (by positivity)
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Real.strictAntiOn_cos ⟨le_of_lt (hθ_bounds i).1, le_of_lt (hθ_bounds i).2⟩
        ⟨le_of_lt (hθ_bounds j).1, le_of_lt (hθ_bounds j).2⟩ (hθ_strictMono hlt)
      exact ne_of_gt h1 hij
    · have h1 := Real.strictAntiOn_cos ⟨le_of_lt (hθ_bounds j).1, le_of_lt (hθ_bounds j).2⟩
        ⟨le_of_lt (hθ_bounds i).1, le_of_lt (hθ_bounds i).2⟩ (hθ_strictMono hgt)
      exact ne_of_lt h1 hij
  let T : ℝ[X] := Polynomial.Chebyshev.T ℝ (m : ℤ)
  have hT_deg : T.natDegree = m := by
    simp [T, Polynomial.Chebyshev.natDegree_T]
  have hT_lc : T.leadingCoeff = (2 : ℝ) ^ (m - 1) := by
    simp [T, Polynomial.Chebyshev.leadingCoeff_T]
  have hmθ : ∀ j : Fin m, (m : ℝ) * θ j = (j.1 : ℝ) * Real.pi + Real.pi / 2 := by
    intro j; dsimp only [θ]; field_simp
  have hT_root : ∀ j : Fin m, T.eval (u j) = 0 := by
    intro j
    dsimp only [T, u]
    rw [Polynomial.Chebyshev.T_real_cos]
    simp only [Int.cast_natCast]
    rw [hmθ j, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  let D : ℝ[X] := ∏ j : Fin m, (X - C (u j))
  have hD_monic : D.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hD_deg : D.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp
  have hD_dvd : D ∣ T := by
    refine Finset.prod_dvd_of_coprime ?_ (fun j _ => Polynomial.dvd_iff_isRoot.mpr (hT_root j))
    intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr (fun h => hij (hu_inj h))))
  obtain ⟨R, hTR⟩ := hD_dvd
  have hT_ne : T ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hT_lc
    exact (pow_ne_zero (m - 1) (by norm_num : (2 : ℝ) ≠ 0)) hT_lc.symm
  have hR_ne : R ≠ 0 := by intro h0; rw [h0, mul_zero] at hTR; exact hT_ne hTR
  have hR_deg : R.natDegree = 0 := by
    have h1 := congr_arg Polynomial.natDegree hTR
    rw [Polynomial.natDegree_mul hD_monic.ne_zero hR_ne, hT_deg, hD_deg] at h1
    omega
  have hR_eq : R = C ((2 : ℝ) ^ (m - 1)) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
    have hlc := congr_arg Polynomial.leadingCoeff hTR
    rw [Polynomial.leadingCoeff_mul, hD_monic.leadingCoeff, one_mul, hT_lc,
      Polynomial.leadingCoeff, hR_deg] at hlc
    rw [← hlc]
  have hT_fact : T = C ((2 : ℝ) ^ (m - 1)) * ∏ j : Fin m, (X - C (u j)) := by
    rw [hTR, hR_eq, mul_comm]
  have hT'_eval : ∀ j : Fin m,
      T.derivative.eval (u j) = (2 : ℝ) ^ (m - 1) * ∏ k ∈ Finset.univ.erase j, (u j - u k) := by
    intro j
    rw [hT_fact, Polynomial.derivative_C_mul, derivative_prod_X_sub_C_u4,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
    · intro k _ hkj
      rw [Polynomial.eval_prod]
      have hj_mem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩
      rw [Finset.prod_eq_zero hj_mem (by simp)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hT'_ge_one : ∀ j : Fin m, 1 ≤ |T.derivative.eval (u j)| := by
    intro j
    have hfun : (fun t : ℝ => T.eval (Real.cos t)) = (fun t : ℝ => Real.cos ((m : ℝ) * t)) := by
      ext t
      dsimp only [T]
      rw [Polynomial.Chebyshev.T_real_cos]
      simp
    have hT_deriv : HasDerivAt (fun x : ℝ => T.eval x) (T.derivative.eval (u j)) (u j) :=
      T.hasDerivAt (u j)
    have hd1 : HasDerivAt (fun t : ℝ => T.eval (Real.cos t))
        (T.derivative.eval (u j) * (-Real.sin (θ j))) (θ j) := by
      simpa [Function.comp_def] using hT_deriv.comp (θ j) (Real.hasDerivAt_cos (θ j))
    have hd2 : HasDerivAt (fun t : ℝ => Real.cos ((m : ℝ) * t))
        (-Real.sin ((m : ℝ) * θ j) * (m : ℝ)) (θ j) := by
      have hlin : HasDerivAt (fun t : ℝ => (m : ℝ) * t) (m : ℝ) (θ j) := by
        simpa using (hasDerivAt_id (θ j)).const_mul (m : ℝ)
      exact (Real.hasDerivAt_cos ((m : ℝ) * θ j)).comp (θ j) hlin
    rw [hfun] at hd1
    have heq := hd1.unique hd2
    have hsin_pos : 0 < Real.sin (θ j) := Real.sin_pos_of_pos_of_lt_pi (hθ_bounds j).1 (hθ_bounds j).2
    have hsin_le : Real.sin (θ j) ≤ 1 := Real.sin_le_one (θ j)
    have hsin_m : |Real.sin ((m : ℝ) * θ j)| = 1 := by
      rw [hmθ j, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
      simp [abs_pow]
    have habs : |T.derivative.eval (u j)| * Real.sin (θ j) = (m : ℝ) := by
      have h1 := congr_arg abs heq
      simp only [abs_mul, abs_neg, abs_of_pos hsin_pos, hsin_m, one_mul, abs_of_pos hm_pos] at h1
      exact h1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [abs_nonneg (T.derivative.eval (u j))]
  have hprod_ge : (1 : ℝ) ≤ ∏ j : Fin m, |T.derivative.eval (u j)| :=
    Finset.one_le_prod (fun j _ => hT'_ge_one j)
  have hprod_eq : (∏ j : Fin m, |T.derivative.eval (u j)|) =
      (2 : ℝ) ^ (m * (m - 1)) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |u j - u i|) ^ 2 := by
    have hstep : ∀ j : Fin m, |T.derivative.eval (u j)| =
        (2 : ℝ) ^ (m - 1) * ∏ k ∈ Finset.univ.erase j, |u j - u k| := fun j => by
      rw [hT'_eval j, abs_mul, abs_of_nonneg (by positivity), Finset.abs_prod]
    simp_rw [hstep]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm (m - 1) m,
      prod_erase_eq_sq_prod_Ioi_u4 (fun i j => |u i - u j|) (fun i j => abs_sub_comm _ _)]
    congr 2
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => abs_sub_comm _ _
  linarith

private lemma vandermonde_upper_bound_u4 {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n)
    {R : ℝ} (hR : 1 ≤ R) (hR_bound : ∀ z : ℂ, ‖P.eval z‖ ≤ 1 → ‖z‖ ≤ R)
    {m : ℕ} (z : Fin m → ℂ) (hz : ∀ j : Fin m, ‖P.eval (z j)‖ ≤ 1) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖) ≤ ((m : ℝ) * R ^ n) ^ m := by
  let q : Fin m → ℂ[X] := fun r => X ^ (r.1 % n) * P ^ (r.1 / n)
  have hq_monic : ∀ r : Fin m, (q r).Monic := fun r =>
    (Polynomial.monic_X_pow _).mul (hPm.pow _)
  have hq_deg : ∀ r : Fin m, (q r).natDegree = r.1 := fun r => by
    dsimp only [q]
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
      (pow_ne_zero _ hPm.ne_zero), Polynomial.natDegree_X_pow,
      Polynomial.natDegree_pow, hPd, mul_comm (r.1 / n) n, Nat.mod_add_div]
  let V : Matrix (Fin m) (Fin m) ℂ := Matrix.vandermonde z
  let U : Matrix (Fin m) (Fin m) ℂ := fun s r => (q r).coeff s.1
  have hU_tri : U.IsUpperTriangular := by
    intro s r hlt
    dsimp only [U]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hq_deg r]; exact hlt)
  have hU_diag : ∀ r : Fin m, U r r = 1 := fun r => by
    dsimp only [U]
    rw [← hq_deg r, ← Polynomial.leadingCoeff, (hq_monic r).leadingCoeff]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    simp [hU_diag]
  let A : Matrix (Fin m) (Fin m) ℂ := V * U
  have hA_det : A.det = V.det := by
    rw [Matrix.det_mul, hU_det, mul_one]
  have hA_entry : ∀ j r : Fin m, A j r = (q r).eval (z j) := by
    intro j r
    change (V * U) j r = (q r).eval (z j)
    rw [Matrix.mul_apply]
    simp only [V, U, Matrix.vandermonde_apply]
    rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt (hq_deg r) r.2)]
    rw [← Fin.sum_univ_eq_sum_range (fun k => (q r).coeff k * z j ^ k) m]
    refine Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hA_norm : ∀ j r : Fin m, ‖A j r‖ ≤ R ^ n := by
    intro j r
    rw [hA_entry j r]
    dsimp only [q]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_pow,
      norm_mul, norm_pow, norm_pow]
    have hzR : ‖z j‖ ≤ R := hR_bound (z j) (hz j)
    have h1 : ‖z j‖ ^ (r.1 % n) ≤ R ^ n :=
      (pow_le_pow_left₀ (norm_nonneg _) hzR _).trans
        (pow_le_pow_right₀ hR (le_of_lt (Nat.mod_lt r.1 (by omega))))
    have h2 : ‖P.eval (z j)‖ ^ (r.1 / n) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (hz j)
    calc ‖z j‖ ^ (r.1 % n) * ‖P.eval (z j)‖ ^ (r.1 / n)
        ≤ R ^ n * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = R ^ n := mul_one _
  have hdet_le : ‖A.det‖ ≤ ((m : ℝ) * R ^ n) ^ m := by
    rw [Matrix.det_apply]
    calc ‖∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ j : Fin m, A (σ j) j‖
        ≤ ∑ σ : Equiv.Perm (Fin m), ‖Equiv.Perm.sign σ • ∏ j : Fin m, A (σ j) j‖ :=
          norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin m), ∏ j : Fin m, ‖A (σ j) j‖ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_prod]
      _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ _j : Fin m, R ^ n :=
          Finset.sum_le_sum fun σ _ => Finset.prod_le_prod (fun j _ => norm_nonneg _)
            (fun j _ => hA_norm (σ j) j)
      _ = (m.factorial : ℝ) * (R ^ n) ^ m := by
          simp [Fintype.card_perm]
      _ ≤ (m : ℝ) ^ m * (R ^ n) ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.factorial_le_pow m
      _ = ((m : ℝ) * R ^ n) ^ m := by rw [mul_pow]
  have hV_norm : ‖V.det‖ = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ := by
    rw [Matrix.det_vandermonde, norm_prod]
    exact Finset.prod_congr rfl fun i _ => norm_prod _ _
  rw [← hV_norm, ← hA_det]
  exact hdet_le

private lemma polya_projection_measure_le_four_u4 {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    let K : Set ℝ := Complex.re '' {z : ℂ | ‖P.eval z‖ ≤ 1}
    MeasurableSet K ∧ volume K ≤ ENNReal.ofReal 4 := by
  intro K
  let E : Set ℂ := {z : ℂ | ‖P.eval z‖ ≤ 1}
  obtain ⟨R₀, hR₀_pos, hR₀_bound⟩ := poly_norm_bound_of_eval_le_u4 hPm (by omega) 1 (by norm_num)
  let R : ℝ := max 1 R₀
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_bound : ∀ z : ℂ, ‖P.eval z‖ ≤ 1 → ‖z‖ ≤ R := fun z hz =>
    (hR₀_bound z hz).trans (le_max_right _ _)
  have hE_closed : IsClosed E := isClosed_le P.continuous.norm continuous_const
  have hE_sub : E ⊆ Metric.closedBall (0 : ℂ) R := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hR_bound z hz
  have hE_compact : IsCompact E := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hE_closed hE_sub
  have hK_compact : IsCompact K := hE_compact.image Complex.continuous_re
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  refine ⟨hK_meas, ?_⟩
  have hK_sub : K ⊆ Set.Icc (-R) R := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans (hR_bound z hz)
    exact abs_le.mp h1
  have hK_fin : volume K ≠ ⊤ := ne_of_lt hK_compact.measure_lt_top
  let L : ℝ := (volume K).toReal
  have hL_eq : volume K = ENNReal.ofReal L := (ENNReal.ofReal_toReal hK_fin).symm
  rw [hL_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hgt
  push Not at hgt
  have hL_pos : 0 < L := by linarith
  let φ : ℝ → ℝ := fun x => (volume (K ∩ Set.Iic x)).toReal
  have hφ_fin : ∀ x : ℝ, volume (K ∩ Set.Iic x) ≠ ⊤ := fun x =>
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hK_compact.measure_lt_top)
  have hφ_mono : Monotone φ := fun x y hxy =>
    ENNReal.toReal_mono (hφ_fin y) (measure_mono (Set.inter_subset_inter_right K (Set.Iic_subset_Iic.mpr hxy)))
  have hφ_lip : ∀ x y : ℝ, |φ x - φ y| ≤ |x - y| := by
    have hle : ∀ a b : ℝ, a ≤ b → φ b - φ a ≤ b - a := by
      intro a b hab
      have hunion : K ∩ Set.Iic b = (K ∩ Set.Iic a) ∪ (K ∩ Set.Ioc a b) := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
        constructor
        · rintro ⟨htK, htb⟩
          rcases le_or_gt t a with hta | hta
          · exact Or.inl ⟨htK, hta⟩
          · exact Or.inr ⟨htK, hta, htb⟩
        · rintro (⟨htK, hta⟩ | ⟨htK, _, htb⟩)
          · exact ⟨htK, hta.trans hab⟩
          · exact ⟨htK, htb⟩
      have hdisj : Disjoint (K ∩ Set.Iic a) (K ∩ Set.Ioc a b) := by
        rw [Set.disjoint_left]
        intro t ht1 ht2
        exact not_lt.mpr ht1.2 ht2.2.1
      have hmeas_add : volume (K ∩ Set.Iic b) =
          volume (K ∩ Set.Iic a) + volume (K ∩ Set.Ioc a b) := by
        rw [hunion, measure_union hdisj (hK_meas.inter measurableSet_Ioc)]
      have hfin_Ioc : volume (K ∩ Set.Ioc a b) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hK_compact.measure_lt_top)
      have htoReal : φ b = φ a + (volume (K ∩ Set.Ioc a b)).toReal := by
        dsimp only [φ]
        rw [hmeas_add, ENNReal.toReal_add (hφ_fin a) hfin_Ioc]
      have hIoc_le : (volume (K ∩ Set.Ioc a b)).toReal ≤ b - a := by
        have h1 : volume (K ∩ Set.Ioc a b) ≤ volume (Set.Ioc a b) :=
          measure_mono Set.inter_subset_right
        rw [Real.volume_Ioc] at h1
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h2
      linarith
    intro x y
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (hφ_mono hxy)), abs_of_nonpos (sub_nonpos.mpr hxy),
        neg_sub, neg_sub]
      exact hle x y hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (hφ_mono hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hle y x hyx
  have hφ_cont : Continuous φ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    exact ⟨ε, hε, fun y hy => lt_of_le_of_lt (hφ_lip y x) hy⟩
  have hφ_lo : φ (-R - 1) = 0 := by
    dsimp only [φ]
    have hemp : K ∩ Set.Iic (-R - 1) = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and]
      intro htK htle; linarith [(hK_sub htK).1]
    rw [hemp, measure_empty, ENNReal.toReal_zero]
  have hφ_hi : φ (R + 1) = L := by
    dsimp only [φ, L]
    have heq : K ∩ Set.Iic (R + 1) = K :=
      Set.inter_eq_left.mpr fun t ht => le_trans (hK_sub ht).2 (by linarith)
    rw [heq]
  have hφ_surj : ∀ t ∈ Set.Ioo (0 : ℝ) L, ∃ x ∈ K, φ x = t := by
    intro t ht
    let S : Set ℝ := {y : ℝ | t ≤ φ y}
    have hS_ne : S.Nonempty := ⟨R + 1, by show t ≤ φ (R + 1); rw [hφ_hi]; exact le_of_lt ht.2⟩
    have hS_bdd : BddBelow S := ⟨-R - 1, fun y hy => by
      by_contra hlt; push Not at hlt
      have h1 : φ y ≤ φ (-R - 1) := hφ_mono (le_of_lt hlt)
      rw [hφ_lo] at h1
      linarith [ht.1, show t ≤ φ y from hy]⟩
    let x := sInf S
    have hS_closed : IsClosed S := isClosed_le continuous_const hφ_cont
    have hx_mem : x ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hφx : φ x = t := by
      refine le_antisymm ?_ hx_mem
      by_contra hgt_t; push Not at hgt_t
      have hδ : 0 < φ x - t := by linarith
      obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuous_iff.mp hφ_cont x ((φ x - t) / 2) (by linarith)
      have hlt_x : t ≤ φ (x - δ / 2) := by
        have hd := hδ_cont (x - δ / 2) (by
          rw [Real.dist_eq]; simp only [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]
          linarith)
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).1]
      have hle_inf : x ≤ x - δ / 2 := csInf_le hS_bdd hlt_x
      linarith
    have hxK : x ∈ K := by
      by_contra hxnot
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl x hxnot
      have heq_inter : K ∩ Set.Iic (x - δ / 2) = K ∩ Set.Iic x := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iic]
        constructor
        · rintro ⟨hyK, hyle⟩; exact ⟨hyK, by linarith⟩
        · rintro ⟨hyK, hyle⟩
          refine ⟨hyK, ?_⟩
          by_contra hgt_y; push Not at hgt_y
          have hyball : y ∈ Metric.ball x δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith
          exact hball hyball hyK
      have hφ_prev : φ (x - δ / 2) = t := by
        rw [← hφx]; dsimp only [φ]; rw [heq_inter]
      have hle_inf : x ≤ x - δ / 2 := csInf_le hS_bdd (le_of_eq hφ_prev.symm)
      linarith
    exact ⟨x, hxK, hφx⟩
  have hpow_bound : ∀ m : ℕ, 1 ≤ m → (L / 4) ^ (m - 1) ≤ ((m : ℝ) * R ^ n) ^ 2 := by
    intro m hm
    obtain ⟨hu_bounds, hcheb⟩ := chebyshev_vandermonde_lower_bound_u4 m hm
    let u : Fin m → ℝ := fun j => Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))
    let t : Fin m → ℝ := fun j => (L / 2) * (1 + u j)
    have ht_mem : ∀ j : Fin m, t j ∈ Set.Ioo (0 : ℝ) L := fun j => by
      dsimp only [t]
      constructor <;> nlinarith [(hu_bounds j).1, (hu_bounds j).2]
    have hex_z : ∀ j : Fin m, ∃ z : ℂ, ‖P.eval z‖ ≤ 1 ∧ φ z.re = t j := by
      intro j
      obtain ⟨x, ⟨z, hzE, rfl⟩, hφz⟩ := hφ_surj (t j) (ht_mem j)
      exact ⟨z, hzE, hφz⟩
    choose z hzE hφz using hex_z
    have hdist : ∀ i j : Fin m, (L / 2) * |u j - u i| ≤ ‖z j - z i‖ := by
      intro i j
      have h1 : (L / 2) * |u j - u i| = |t j - t i| := by
        dsimp only [t]
        rw [show (L / 2) * (1 + u j) - (L / 2) * (1 + u i) = (L / 2) * (u j - u i) by ring,
          abs_mul, abs_of_pos (by linarith : (0 : ℝ) < L / 2)]
      rw [h1, ← hφz j, ← hφz i]
      calc |φ (z j).re - φ (z i).re|
          ≤ |(z j).re - (z i).re| := hφ_lip _ _
        _ = |(z j - z i).re| := by simp
        _ ≤ ‖z j - z i‖ := Complex.abs_re_le_norm _
    have hprod_le :
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (L / 2) * |u j - u i|) ≤
          ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ :=
      Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ => by positivity)
        fun i _ => Finset.prod_le_prod (fun j _ => by positivity) fun j _ => hdist i j
    have hprod_factor :
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (L / 2) * |u j - u i|) ^ 2 =
          (L / 2) ^ (m * (m - 1)) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |u j - u i|) ^ 2 := by
      have hinner : ∀ i : Fin m,
          (∏ j ∈ Finset.Ioi i, (L / 2) * |u j - u i|) =
            (L / 2) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, |u j - u i| := fun i => by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
      simp_rw [hinner]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_pow, ← pow_mul,
        mul_comm _ 2, fin_sum_card_Ioi_mul_two_u4 m]
    have hupper := vandermonde_upper_bound_u4 hn hPm hPd hR1 hR_bound z hzE
    have hsq_le :
        (L / 2) ^ (m * (m - 1)) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |u j - u i|) ^ 2 ≤
          (((m : ℝ) * R ^ n) ^ 2) ^ m := by
      have h1 : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (L / 2) * |u j - u i|) ^ 2 ≤
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          hprod_le 2
      have h2 : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖) ^ 2 ≤
          (((m : ℝ) * R ^ n) ^ m) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
          hupper 2
      rw [← hprod_factor]
      calc (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (L / 2) * |u j - u i|) ^ 2
          ≤ (((m : ℝ) * R ^ n) ^ m) ^ 2 := h1.trans h2
        _ = (((m : ℝ) * R ^ n) ^ 2) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm m 2]
    have hL4_pow : ((L / 4) ^ (m - 1)) ^ m ≤ (((m : ℝ) * R ^ n) ^ 2) ^ m := by
      rw [← pow_mul, mul_comm (m - 1) m]
      have hdiv : (L / 4) ^ (m * (m - 1)) * (2 : ℝ) ^ (m * (m - 1)) = (L / 2) ^ (m * (m - 1)) := by
        rw [← mul_pow]; congr 1; ring
      calc (L / 4) ^ (m * (m - 1))
          ≤ (L / 4) ^ (m * (m - 1)) *
              ((2 : ℝ) ^ (m * (m - 1)) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |u j - u i|) ^ 2) :=
            le_mul_of_one_le_right (by positivity) hcheb
        _ = (L / 2) ^ (m * (m - 1)) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |u j - u i|) ^ 2 := by
            rw [← mul_assoc, hdiv]
        _ ≤ (((m : ℝ) * R ^ n) ^ 2) ^ m := hsq_le
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : m ≠ 0)).mp hL4_pow
  set δ : ℝ := L / 4 - 1
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set M : ℝ := R ^ n
  have hM : 1 ≤ M := one_le_pow₀ hR1
  obtain ⟨m, hm⟩ := exists_nat_gt (max 6 (48 * M ^ 2 / δ ^ 3))
  have hm6 : (6 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hm_big : 48 * M ^ 2 / δ ^ 3 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hm4 : 4 ≤ m := by
    exact_mod_cast (show (4 : ℝ) ≤ (m : ℝ) by linarith)
  have hbinom : (((m - 1).choose 3 : ℕ) : ℝ) * δ ^ 3 ≤ (1 + δ) ^ (m - 1) := by
    rw [add_comm, add_pow]
    have h3 : 3 ∈ Finset.range ((m - 1) + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j => δ ^ j * (1 : ℝ) ^ ((m - 1) - j) * ((m - 1).choose j : ℝ))
      (fun j _ => by positivity) h3
    simp only [one_pow, mul_one] at hle ⊢
    linarith
  have hchoose : (((m - 1).choose 3 : ℕ) : ℝ) * 6 = ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * ((m - 3 : ℕ) : ℝ) := by
    have hnat : (m - 1).choose 3 * 6 = (m - 1) * (m - 2) * (m - 3) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose (m - 1) 3
      have h2 : (m - 1).descFactorial 3 = (m - 1) * (m - 2) * (m - 3) := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.descFactorial_succ,
          show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
        have ha : m - 1 - 1 = m - 2 := by omega
        have hb : m - 1 - 2 = m - 3 := by omega
        rw [ha, hb]; ring
      have h3 : (3 : ℕ).factorial = 6 := by decide
      rw [h1, h3] at h2
      linarith
    exact_mod_cast hnat
  have hm_cast1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hm_cast2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
  have hm_cast3 : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ m), Nat.cast_ofNat]
  have hcub : ((m : ℝ) ^ 3 / 48) * δ ^ 3 ≤ (L / 4) ^ (m - 1) := by
    have h1 : (m : ℝ) / 2 ≤ (m : ℝ) - 3 := by linarith
    have h2 : (m : ℝ) / 2 ≤ (m : ℝ) - 2 := by linarith
    have h3 : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
    have hprod_ge : (m : ℝ) ^ 3 / 8 ≤ ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) := by
      have hpos : 0 ≤ (m : ℝ) / 2 := by linarith
      have ha : ((m : ℝ) / 2) * ((m : ℝ) / 2) ≤ ((m : ℝ) - 1) * ((m : ℝ) - 2) :=
        mul_le_mul h3 h2 hpos (by linarith)
      have hb : (((m : ℝ) / 2) * ((m : ℝ) / 2)) * ((m : ℝ) / 2) ≤
          (((m : ℝ) - 1) * ((m : ℝ) - 2)) * ((m : ℝ) - 3) :=
        mul_le_mul ha h1 hpos (by nlinarith)
      linarith
    rw [hm_cast1, hm_cast2, hm_cast3] at hchoose
    have hch_ge : (m : ℝ) ^ 3 / 48 ≤ (((m - 1).choose 3 : ℕ) : ℝ) := by linarith
    have hL4_eq : L / 4 = 1 + δ := by dsimp only [δ]; ring
    rw [hL4_eq]
    exact (mul_le_mul_of_nonneg_right hch_ge (by positivity)).trans hbinom
  have hup := hpow_bound m (by omega)
  have hM_mul : 48 * M ^ 2 < (m : ℝ) * δ ^ 3 := by
    rwa [div_lt_iff₀ (by positivity : (0 : ℝ) < δ ^ 3)] at hm_big
  have hcontra : ((m : ℝ) * M) ^ 2 < ((m : ℝ) ^ 3 / 48) * δ ^ 3 := by
    have hm2_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  linarith

-- Section 5: Crofton identity for S Q on the unit circle and universal 4*pi*n bound

private lemma crofton_circle_S_eq_u4 {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) :
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    2 * ∫⁻ t in Set.Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (S Q (unitCirc_u4 t)) =
      ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        ∫⁻ h : ℝ, (({x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞) := by
  intro S
  have hQ'_ne : Q.derivative ≠ 0 := poly_derivative_ne_zero_u4 hn hQm hQd
  let CritAngles : Set ℝ :=
    {t ∈ Ioo (0 : ℝ) (2 * Real.pi) | ∃ c ∈ Q.derivative.roots.toFinset, Q.eval c = unitCirc_u4 t}
  have hCrit_fin : CritAngles.Finite := by
    have himg_sub : unitCirc_u4 '' CritAngles ⊆ Q.eval '' (Q.derivative.roots.toFinset : Set ℂ) := by
      rintro _ ⟨t, ⟨_, c, hc, hce⟩, rfl⟩
      exact ⟨c, Finset.mem_coe.mpr hc, hce⟩
    have himg_fin : (unitCirc_u4 '' CritAngles).Finite :=
      ((Finset.finite_toSet _).image Q.eval).subset himg_sub
    exact himg_fin.of_finite_image (unitCirc_injOn_Ioo_u4.mono fun _ ht => ht.1)
  classical
  let pts : Finset ℝ := insert (0 : ℝ) (insert (2 * Real.pi) hCrit_fin.toFinset)
  have h0_mem : (0 : ℝ) ∈ pts := Finset.mem_insert_self _ _
  have h2pi_mem : 2 * Real.pi ∈ pts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hpts_card : 2 ≤ pts.card := by
    have hsub : ({0, 2 * Real.pi} : Finset ℝ) ⊆ pts := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0_mem
      · exact h2pi_mem
    have hpair : ({0, 2 * Real.pi} : Finset ℝ).card = 2 :=
      Finset.card_pair (by linarith [Real.pi_pos])
    linarith [Finset.card_le_card hsub]
  let m : ℕ := pts.card - 1
  have hm_eq : pts.card = m + 1 := by omega
  let a : Fin (m + 1) ↪o ℝ := pts.orderEmbOfFin hm_eq
  have ha_mem : ∀ k : Fin (m + 1), a k ∈ pts := fun k => Finset.orderEmbOfFin_mem pts hm_eq k
  have ha_bounds : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ 2 * Real.pi := by
    intro x hx
    simp only [pts, Finset.mem_insert, Set.Finite.mem_toFinset] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
    · exact ⟨le_of_lt hx.1.1, le_of_lt hx.1.2⟩
  have ha_range : Set.range a = (pts : Set ℝ) := Finset.range_orderEmbOfFin pts hm_eq
  have ha_zero : a ⟨0, by omega⟩ = 0 := by
    have hge : 0 ≤ a ⟨0, by omega⟩ := (ha_bounds _ (ha_mem _)).1
    have hmem : (0 : ℝ) ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr h0_mem
    obtain ⟨k, hk⟩ := hmem
    have hle : a ⟨0, by omega⟩ ≤ a k := a.monotone (Fin.zero_le k)
    linarith
  have ha_last : a ⟨m, by omega⟩ = 2 * Real.pi := by
    have hle : a ⟨m, by omega⟩ ≤ 2 * Real.pi := (ha_bounds _ (ha_mem _)).2
    have hmem : 2 * Real.pi ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr h2pi_mem
    obtain ⟨k, hk⟩ := hmem
    have hge : a k ≤ a ⟨m, by omega⟩ := a.monotone (by exact Nat.le_of_lt_succ k.2)
    linarith
  let lo : Fin m → ℝ := fun i => a ⟨i.1, by omega⟩
  let hi : Fin m → ℝ := fun i => a ⟨i.1 + 1, by omega⟩
  have hlo_lt_hi : ∀ i : Fin m, lo i < hi i := fun i =>
    a.strictMono (show (⟨i.1, by omega⟩ : Fin (m + 1)) < ⟨i.1 + 1, by omega⟩ from Nat.lt_succ_self _)
  have hIoo_sub : ∀ i : Fin m, Ioo (lo i) (hi i) ⊆ Ioo (0 : ℝ) (2 * Real.pi) := by
    intro i t ht
    have h1 : 0 ≤ lo i := by rw [← ha_zero]; exact a.monotone (Nat.zero_le i.1)
    have h2 : hi i ≤ 2 * Real.pi := by rw [← ha_last]; exact a.monotone (by exact i.2)
    exact ⟨lt_of_le_of_lt h1 ht.1, lt_of_lt_of_le ht.2 h2⟩
  have hIoo_disj_pts : ∀ i : Fin m, ∀ t ∈ Ioo (lo i) (hi i), t ∉ pts := by
    intro i t ht hmem
    have hmem' : t ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr hmem
    obtain ⟨k, rfl⟩ := hmem'
    have h1 : (⟨i.1, by omega⟩ : Fin (m + 1)) < k := a.lt_iff_lt.mp ht.1
    have h2 : k < (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) := a.lt_iff_lt.mp ht.2
    have h1' : i.1 < k.1 := h1
    have h2' : k.1 < i.1 + 1 := h2
    omega
  have hIoo_reg : ∀ i : Fin m, ∀ t ∈ Ioo (lo i) (hi i),
      ∀ z : ℂ, Q.eval z = unitCirc_u4 t → Q.derivative.eval z ≠ 0 := by
    intro i t ht z hz hdz
    have hz_root : z ∈ Q.derivative.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ'_ne, Polynomial.IsRoot.def]
      exact hdz
    have ht_crit : t ∈ CritAngles := ⟨hIoo_sub i ht, z, hz_root, hz⟩
    have ht_pts : t ∈ pts :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hCrit_fin.mem_toFinset.mpr ht_crit))
    exact hIoo_disj_pts i t ht ht_pts
  have hIoo_pair_disj : Pairwise fun i₁ i₂ : Fin m =>
      Disjoint (Ioo (lo i₁) (hi i₁)) (Ioo (lo i₂) (hi i₂)) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : hi i₁ ≤ lo i₂ := a.monotone (show (i₁.1 + 1 : ℕ) ≤ i₂.1 by omega)
      linarith [ht₁.2, ht₂.1]
    · have hle : hi i₂ ≤ lo i₁ := a.monotone (show (i₂.1 + 1 : ℕ) ≤ i₁.1 by omega)
      linarith [ht₂.2, ht₁.1]
  have hcover_Ico : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), t ∉ pts →
      ∃ i : Fin m, t ∈ Ioo (lo i) (hi i) := by
    intro t ht hnot
    let S_lt : Finset (Fin (m + 1)) := Finset.univ.filter fun k => a k < t
    have h0_lt : (⟨0, by omega⟩ : Fin (m + 1)) ∈ S_lt := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ha_zero]
      exact lt_of_le_of_ne ht.1 (fun h => hnot (h ▸ h0_mem))
    let kmax := S_lt.max' ⟨⟨0, by omega⟩, h0_lt⟩
    have hkmax_mem : kmax ∈ S_lt := Finset.max'_mem S_lt _
    have hkmax_lt : a kmax < t := (Finset.mem_filter.mp hkmax_mem).2
    have hkmax_ne_m : kmax.1 < m := by
      have hkm : kmax.1 ≤ m := Nat.le_of_lt_succ kmax.2
      by_contra hge
      have heq : kmax = ⟨m, by omega⟩ := Fin.ext (show kmax.1 = m by omega)
      rw [heq, ha_last] at hkmax_lt
      linarith [ht.2]
    refine ⟨⟨kmax.1, hkmax_ne_m⟩, hkmax_lt, ?_⟩
    have hnext_not : (⟨kmax.1 + 1, by omega⟩ : Fin (m + 1)) ∉ S_lt := by
      intro hmem
      have hle := Finset.le_max' S_lt _ hmem
      have : kmax.1 + 1 ≤ kmax.1 := hle
      omega
    rw [Finset.mem_filter] at hnext_not
    have hge : t ≤ hi ⟨kmax.1, hkmax_ne_m⟩ := by
      by_contra hlt; push Not at hlt
      exact hnext_not ⟨Finset.mem_univ _, hlt⟩
    exact lt_of_le_of_ne hge (fun heq => hnot (heq ▸ ha_mem _))
  have hbr : ∀ i : Fin m, ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Ioo (lo i) (hi i), Q.eval (γ j r) = unitCirc_u4 r) ∧
      (∀ j, ∀ r ∈ Ioo (lo i) (hi i),
        HasStrictDerivAt (γ j) (unitCirc_u4' r / Q.derivative.eval (γ j r)) r) ∧
      (∀ j, ContinuousOn (fun r => unitCirc_u4' r / Q.derivative.eval (γ j r)) (Ioo (lo i) (hi i))) ∧
      (∀ r ∈ Ioo (lo i) (hi i), Function.Injective (fun j => γ j r)) ∧
      (∀ r ∈ Ioo (lo i) (hi i), ∀ z : ℂ, Q.eval z = unitCirc_u4 r → ∃ j, γ j r = z) :=
    fun i => exists_branches_on_Ioo_circ_u4 hn hQm hQd (hlo_lt_hi i) (hIoo_reg i)
  choose γ hγP hγ_deriv hγ'_cont hγ_inj hγ_surj using hbr
  let γ' : Fin m → Fin n → ℝ → ℂ := fun i j r => unitCirc_u4' r / Q.derivative.eval (γ i j r)
  have hγ_injOn : ∀ (i : Fin m) (j : Fin n), InjOn (γ i j) (Ioo (lo i) (hi i)) := by
    intro i j r₁ hr₁ r₂ hr₂ heq
    have h1 : unitCirc_u4 r₁ = unitCirc_u4 r₂ := by
      rw [← hγP i j r₁ hr₁, ← hγP i j r₂ hr₂, heq]
    exact unitCirc_injOn_Ioo_u4 (hIoo_sub i hr₁) (hIoo_sub i hr₂) h1
  let imgSet : Fin m × Fin n → Set ℂ := fun p => γ p.1 p.2 '' Ioo (lo p.1) (hi p.1)
  have himg_disj : Pairwise fun p₁ p₂ : Fin m × Fin n => Disjoint (imgSet p₁) (imgSet p₂) := by
    intro p₁ p₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have hu : unitCirc_u4 t₁ = unitCirc_u4 t₂ := by
      rw [← hγP p₁.1 p₁.2 t₁ ht₁, ← hγP p₂.1 p₂.2 t₂ ht₂, heq]
    have ht_eq : t₁ = t₂ := unitCirc_injOn_Ioo_u4 (hIoo_sub p₁.1 ht₁) (hIoo_sub p₂.1 ht₂) hu
    subst ht_eq
    have hi_eq : p₁.1 = p₂.1 := by
      by_contra hne_i
      exact Set.disjoint_left.mp (hIoo_pair_disj hne_i) ht₁ ht₂
    have hj_eq : p₁.2 = p₂.2 := by
      cases p₁; cases p₂; dsimp only at hi_eq heq ⊢
      subst hi_eq
      exact hγ_inj _ t₁ ht₁ heq.symm
    exact hne (Prod.ext hi_eq hj_eq)
  let Fbad : Set ℂ := {z : ℂ | ∃ t ∈ pts, Q.eval z = unitCirc_u4 t}
  have hFbad_fin : Fbad.Finite := by
    have heq : Fbad = ⋃ t ∈ pts, {z : ℂ | Q.eval z = unitCirc_u4 t} := by
      ext z; simp [Fbad]
    rw [heq]
    refine Set.Finite.biUnion (Finset.finite_toSet pts) fun t _ => ?_
    have hsub : {z : ℂ | Q.eval z = unitCirc_u4 t} ⊆ ((Q - C (unitCirc_u4 t)).roots.toFinset : Set ℂ) := by
      intro z hz
      dsimp only [mem_ofPred_eq] at hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots, Polynomial.IsRoot.def]
      · simp [hz]
      · intro h0
        have hdeg : (Q - C (unitCirc_u4 t)).natDegree = n := by
          rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · exact hQd
          · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, hQd]; omega
        rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    exact (Finset.finite_toSet _).subset hsub
  have hlem_eq : {z : ℂ | ‖Q.eval z‖ = 1} = (⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, ht, hteq⟩ := exists_unitCirc_of_norm_eq_one_u4 hz
      by_cases hmem : t ∈ pts
      · exact Or.inr ⟨t, hmem, hteq.symm⟩
      · obtain ⟨i, hi_t⟩ := hcover_Ico t ht hmem
        obtain ⟨j, hj⟩ := hγ_surj i t hi_t z hteq.symm
        exact Or.inl (mem_iUnion.mpr ⟨(i, j), t, hi_t, hj⟩)
    · rintro (hz | ⟨t, _, hteq⟩)
      · obtain ⟨⟨i, j⟩, t, ht, rfl⟩ := mem_iUnion.mp hz
        show ‖Q.eval (γ i j t)‖ = 1
        rw [hγP i j t ht, unitCirc_norm_u4]
      · show ‖Q.eval z‖ = 1
        rw [hteq, unitCirc_norm_u4]
  have hS_branch : ∀ (i : Fin m) (t : ℝ), t ∈ Ioo (lo i) (hi i) →
      ENNReal.ofReal (S Q (unitCirc_u4 t)) = ∑ j : Fin n, ENNReal.ofReal ‖γ' i j t‖ := by
    intro i t ht
    have hnodup := (poly_roots_sub_C_nodup_u4 (by omega : 1 ≤ n) hQd (hIoo_reg i t ht)).1
    have hsub_ne : Q - C (unitCirc_u4 t) ≠ 0 := by
      intro h0
      have hdeg : (Q - C (unitCirc_u4 t)).natDegree = n := by
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact hQd
        · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, hQd]; omega
      rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    have hfinset_eq : (Q - C (unitCirc_u4 t)).roots.toFinset =
        Finset.univ.image (fun j : Fin n => γ i j t) := by
      ext z
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · exact hγ_surj i t ht z
      · rintro ⟨j, rfl⟩; exact hγP i j t ht
    have hS_eq : S Q (unitCirc_u4 t) = ∑ j : Fin n, (‖Q.derivative.eval (γ i j t)‖)⁻¹ := by
      dsimp only [S]
      have hval : (Q - C (unitCirc_u4 t)).roots = ((Q - C (unitCirc_u4 t)).roots.toFinset).val := by
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
      rw [hval, hfinset_eq]
      change ∑ z ∈ Finset.univ.image (fun j : Fin n => γ i j t), (‖Q.derivative.eval z‖)⁻¹ = _
      rw [Finset.sum_image (fun j₁ _ j₂ _ heq => hγ_inj i t ht heq)]
    rw [hS_eq, ENNReal.ofReal_sum_of_nonneg (fun j _ => inv_nonneg.mpr (norm_nonneg _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    dsimp only [γ', unitCirc_u4']
    rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_div]
  have hIcc_eq_sum :
      ∫⁻ t in Set.Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (S Q (unitCirc_u4 t)) =
        ∑ p : Fin m × Fin n, ∫⁻ t in Ioo (lo p.1) (hi p.1), ENNReal.ofReal ‖γ' p.1 p.2 t‖ := by
    have hae_set : (Set.Icc (0 : ℝ) (2 * Real.pi) : Set ℝ) =ᵐ[volume]
        ⋃ i : Fin m, Ioo (lo i) (hi i) := by
      have hsub1 : (⋃ i : Fin m, Ioo (lo i) (hi i)) ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        Set.iUnion_subset fun i => (hIoo_sub i).trans Set.Ioo_subset_Icc_self
      have hdiff_sub : Set.Icc (0 : ℝ) (2 * Real.pi) \ (⋃ i : Fin m, Ioo (lo i) (hi i)) ⊆
          (pts : Set ℝ) := by
        rintro t ⟨ht, hnot⟩
        by_contra hnot_pts
        have ht_lt : t < 2 * Real.pi := lt_of_le_of_ne ht.2 (fun h => hnot_pts (h ▸ h2pi_mem))
        obtain ⟨i, hi⟩ := hcover_Ico t ⟨ht.1, ht_lt⟩ hnot_pts
        exact hnot (Set.mem_iUnion.mpr ⟨i, hi⟩)
      have hdiff_zero : volume (Set.Icc (0 : ℝ) (2 * Real.pi) \ ⋃ i : Fin m, Ioo (lo i) (hi i)) = 0 :=
        measure_mono_null hdiff_sub ((Finset.finite_toSet pts).measure_zero volume)
      exact Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨by
        rw [Set.sdiff_eq_empty.mpr hsub1, measure_empty], hdiff_zero⟩)
    rw [Measure.restrict_congr_set hae_set,
      lintegral_iUnion (fun i => measurableSet_Ioo) hIoo_pair_disj, tsum_fintype]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun t ht => hS_branch i t ht)]
    have hmeas_j : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        AEMeasurable (fun t : ℝ => ENNReal.ofReal ‖γ' i j t‖) (volume.restrict (Ioo (lo i) (hi i))) :=
      fun j _ => (ENNReal.continuous_ofReal.comp_continuousOn (hγ'_cont i j).norm).aemeasurable
        measurableSet_Ioo
    exact lintegral_finsetSum' Finset.univ hmeas_j
  have hline_ae : ∀ θ : ℝ, ∀ᵐ h : ℝ ∂volume,
      (({x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞) =
      ∑ p : Fin m × Fin n,
        (({t ∈ Ioo (lo p.1) (hi p.1) |
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h}).encard : ℝ≥0∞) := by
    intro θ
    let badH : Set ℝ := (fun z : ℂ => (Complex.exp (-(θ : ℂ) * Complex.I) * z).im) '' Fbad
    have hbadH_zero : volume badH = 0 := (hFbad_fin.image _).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hbadH_zero] with h hh
    let lineMap : ℝ → ℂ := fun x =>
      Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
    have hset_eq : {x : ℝ | ‖Q.eval (lineMap x)‖ = 1} =
        ⋃ p ∈ (Finset.univ : Finset (Fin m × Fin n)), {x : ℝ | lineMap x ∈ imgSet p} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · intro hx
        have hx' : lineMap x ∈ {z : ℂ | ‖Q.eval z‖ = 1} := hx
        rw [hlem_eq] at hx'
        rcases hx' with hu | hbad
        · exact mem_iUnion.mp hu
        · exfalso; apply hh
          refine ⟨lineMap x, hbad, ?_⟩
          simp only [lineMap, ← mul_assoc, ← Complex.exp_add]
          have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
          simp
      · rintro ⟨p, hp⟩
        have : lineMap x ∈ {z : ℂ | ‖Q.eval z‖ = 1} := by
          rw [hlem_eq]; exact Or.inl (mem_iUnion.mpr ⟨p, hp⟩)
        exact this
    have hdisj_x : ((Finset.univ : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)).PairwiseDisjoint
        (fun p => {x : ℝ | lineMap x ∈ imgSet p}) := by
      intro p₁ _ p₂ _ hne
      exact Set.disjoint_left.mpr fun x hx₁ hx₂ => Set.disjoint_left.mp (himg_disj hne) hx₁ hx₂
    have hcoe_sum : ∀ (s : Finset (Fin m × Fin n)) (f : Fin m × Fin n → ℕ∞),
        ((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ENat.toENNReal_add, ih]
    rw [hset_eq, encard_biUnion_finset_u4 Finset.univ _ hdisj_x, hcoe_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    let toX : ℝ → ℝ := fun t => (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).re
    have himg_eq : toX '' {t ∈ Ioo (lo p.1) (hi p.1) |
        (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h} =
        {x : ℝ | lineMap x ∈ imgSet p} := by
      ext x
      constructor
      · rintro ⟨t, ⟨ht, him⟩, rfl⟩
        refine ⟨t, ht, ?_⟩
        dsimp only [lineMap, toX]
        have hre_im : ((Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).re : ℂ) +
            (h : ℂ) * Complex.I = Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t := by
          rw [← him, Complex.re_add_im]
        rw [hre_im, ← mul_assoc, ← Complex.exp_add]
        have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
      · rintro ⟨t, ht, hteq⟩
        refine ⟨t, ⟨ht, ?_⟩, ?_⟩
        · rw [hteq]
          simp only [lineMap, ← mul_assoc, ← Complex.exp_add]
          have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
          simp
        · dsimp only [toX]
          rw [hteq]
          simp only [lineMap, ← mul_assoc, ← Complex.exp_add]
          have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
          simp
    have htoX_inj : InjOn toX {t ∈ Ioo (lo p.1) (hi p.1) |
        (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h} := by
      rintro t₁ ⟨ht₁, him₁⟩ t₂ ⟨ht₂, him₂⟩ heq
      have hce : Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t₁ =
          Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t₂ :=
        Complex.ext heq (by rw [him₁, him₂])
      have hge : γ p.1 p.2 t₁ = γ p.1 p.2 t₂ :=
        mul_left_cancel₀ (Complex.exp_ne_zero _) hce
      exact hγ_injOn p.1 p.2 ht₁ ht₂ hge
    rw [← himg_eq, htoX_inj.encard_image]
  rw [hIcc_eq_sum, Finset.mul_sum]
  have hcrofton_p : ∀ p : Fin m × Fin n,
      2 * ∫⁻ t in Ioo (lo p.1) (hi p.1), ENNReal.ofReal ‖γ' p.1 p.2 t‖ =
        ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
          ∫⁻ h : ℝ, (({t ∈ Ioo (lo p.1) (hi p.1) |
            (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h}).encard : ℝ≥0∞) :=
    fun p => (crofton_1d_curve_u4 measurableSet_Ioo (hγ_deriv p.1 p.2) (hγ'_cont p.1 p.2)).symm
  simp_rw [hcrofton_p]
  have hmeas_θ : ∀ p : Fin m × Fin n, AEMeasurable (fun θ : ℝ =>
      ∫⁻ h : ℝ, (({t ∈ Ioo (lo p.1) (hi p.1) |
        (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h}).encard : ℝ≥0∞))
      (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    intro p
    simp_rw [fun θ => (lintegral_encard_curve_proj_u4 measurableSet_Ioo (hγ_deriv p.1 p.2) θ).2]
    have hcont : ContinuousOn (fun q : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(q.1 : ℂ) * Complex.I) * γ' p.1 p.2 q.2).im|)
        ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ Ioo (lo p.1) (hi p.1)) := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine continuous_abs.comp_continuousOn ?_
      refine Complex.continuous_im.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ ((hγ'_cont p.1 p.2).comp continuousOn_snd fun q hq => hq.2)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).continuousOn
    have hm_prod : AEMeasurable (fun q : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(q.1 : ℂ) * Complex.I) * γ' p.1 p.2 q.2).im|)
        ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (lo p.1) (hi p.1)))) := by
      have hrest : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod
          (volume.restrict (Ioo (lo p.1) (hi p.1))) =
          volume.restrict ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ Ioo (lo p.1) (hi p.1)) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      rw [hrest]
      exact hcont.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    exact hm_prod.lintegral_prod_right'
  rw [← lintegral_finsetSum' Finset.univ (fun p _ => hmeas_θ p)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  rw [← lintegral_finsetSum' Finset.univ (fun p _ =>
    (lintegral_encard_curve_proj_u4 measurableSet_Ioo (hγ_deriv p.1 p.2) θ).1)]
  exact (lintegral_congr_ae (hline_ae θ)).symm

private lemma universal_circle_lemniscate_bound_u4 {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) :
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    (∫⁻ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (S Q (Complex.exp (Complex.I * (θ : ℂ))))) ≤
      ENNReal.ofReal (4 * Real.pi * (n : ℝ)) := by
  intro S
  have hcomm : (∫⁻ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (S Q (Complex.exp (Complex.I * (θ : ℂ))))) =
      ∫⁻ θ in Set.Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (S Q (unitCirc_u4 θ)) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
    dsimp only [unitCirc_u4]; rw [mul_comm]
  rw [hcomm]
  have h2_le : 2 * ∫⁻ t in Set.Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (S Q (unitCirc_u4 t)) ≤
      2 * ENNReal.ofReal (4 * Real.pi * (n : ℝ)) := by
    rw [crofton_circle_S_eq_u4 hn hQm hQd]
    have hinner_le : ∀ θ : ℝ,
        ∫⁻ h : ℝ, (({x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞) ≤
          ((2 * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal 4 := by
      intro θ
      let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * Complex.I
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
      let L : ℂ[X] := C u * X
      have hL_deg : L.natDegree = 1 := Polynomial.natDegree_C_mul_X u hu_ne
      have hL_lc : L.leadingCoeff = u := by
        rw [Polynomial.leadingCoeff, hL_deg]; simp [L]
      let P : ℂ[X] := C (u⁻¹ ^ n) * Q.comp L
      have hP_deg : P.natDegree = n := by
        have hcomp_deg : (Q.comp L).natDegree = n := by
          rw [Polynomial.natDegree_comp, hQd, hL_deg, mul_one]
        rw [Polynomial.natDegree_C_mul (pow_ne_zero n (inv_ne_zero hu_ne)), hcomp_deg]
      have hP_monic : P.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          Polynomial.leadingCoeff_comp (by rw [hL_deg]; exact one_ne_zero),
          hQm.leadingCoeff, one_mul, hL_lc, hQd, ← mul_pow, inv_mul_cancel₀ hu_ne, one_pow]
      obtain ⟨hK_meas, hK_vol⟩ := polya_projection_measure_le_four_u4 (by omega) hP_monic hP_deg
      let K : Set ℝ := Complex.re '' {z : ℂ | ‖P.eval z‖ ≤ 1}
      have hpt : ∀ h : ℝ,
          (({x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞) ≤
          K.indicator (fun _ => ((2 * n : ℕ) : ℝ≥0∞)) h := by
        intro h
        by_cases hhK : h ∈ K
        · rw [Set.indicator_of_mem hhK]
          have hfin_card := lemniscate_line_roots_finite_and_card_le_u4 (by omega) hQm hQd θ h
          rw [← hfin_card.1.cast_ncard_eq]
          exact_mod_cast hfin_card.2
        · rw [Set.indicator_of_notMem hhK]
          have hemp : {x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1} = ∅ := by
            ext x
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hx
            apply hhK
            let z : ℂ := (h : ℂ) - (x : ℂ) * Complex.I
            refine ⟨z, ?_, by simp [z]⟩
            show ‖P.eval z‖ ≤ 1
            have huz : u * z = Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) := by
              dsimp only [u, z]; ring_nf; rw [Complex.I_sq]; ring
            have hPz : P.eval z = u⁻¹ ^ n * Q.eval (u * z) := by
              simp [P, L, Polynomial.eval_comp]
            rw [hPz, norm_mul, norm_pow, norm_inv, hu_norm, inv_one, one_pow, one_mul, huz, hx]
          rw [hemp, Set.encard_empty]; simp
      calc ∫⁻ h : ℝ, (({x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞)
          ≤ ∫⁻ h : ℝ, K.indicator (fun _ => ((2 * n : ℕ) : ℝ≥0∞)) h := lintegral_mono hpt
        _ = ((2 * n : ℕ) : ℝ≥0∞) * volume K := by
            rw [lintegral_indicator hK_meas, setLIntegral_const]
        _ ≤ ((2 * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal 4 := by gcongr
    calc ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
          ∫⁻ h : ℝ, (({x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞)
        ≤ ∫⁻ _θ in Set.Ioo (0 : ℝ) Real.pi, ((2 * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal 4 :=
          lintegral_mono hinner_le
      _ = ((2 * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal 4 * volume (Set.Ioo (0 : ℝ) Real.pi) := by
          rw [setLIntegral_const]
      _ = 2 * ENNReal.ofReal (4 * Real.pi * (n : ℝ)) := by
          rw [Real.volume_Ioo, sub_zero,
            show ((2 * n : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (n : ℝ)) by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
                Nat.cast_mul, Nat.cast_ofNat],
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp h2_le

end

end OMA.Erdos114UniversalCircleBound

private theorem h_3 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n hn Q hQm hQd
  exact OMA.Erdos114UniversalCircleBound.universal_circle_lemniscate_bound_u4 (by omega) hQm hQd

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.main h_1 h_3
