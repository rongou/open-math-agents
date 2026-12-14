import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
abbrev Fs := Finset
abbrev Zm := ZMod
abbrev Ms := Multiset
open Erdos114 Polynomial Complex MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Real
noncomputable section
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop :=
 ∀ n : ℕ, 28 ≤ n ->
 ∀ q : ℂ[X], q.Monic -> q.natDegree = n ->
   (∀ z, q.derivative.IsRoot z -> ‖q.eval z‖ = 1) ->
   ∃ (c : ℂ) (G : ℂ -> ℂ[X]) (F : ℝ -> ℂ[X]) (P : ℝ -> ℝ -> ℂ[X]),
     G 0 = q.comp (X + C c) /\
     (∀ β ∈ ball (0 : ℂ) 1,
       (G β).Monic /\ (G β).natDegree = n /\ (G β).coeff (n - 1) = 0) /\
     (∀ j β, β ∈ ball (0 : ℂ) 1 ->
       HasDerivAt (fun t => (G t).coeff j) (((G β)^2 % (G β).derivative).coeff j) β) /\
     (∀ t : ℝ, (∀ z, q.derivative.IsRoot z -> cexp (t * I) * q.eval z ≠ 1) ->
       (F t).Monic /\ (F t).natDegree = n /\
       (∀ z, q.derivative.IsRoot z -> ∃ y, (F t).derivative.IsRoot y /\
         (F t).eval y = q.eval z / (1 - cexp (t * I) * q.eval z)) /\
       ∀ k, Tendsto (fun r : ℝ => (C ((1 - r ^ 2 : ℂ)⁻¹) *
         ((P r t).comp (C (((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) +
           C (r * cexp (-t * I)))).coeff k) (nhdsWithin 1 (Iio 1)) (nhds ((F t).coeff k))) /\
     (∀ r ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, (P r t).Monic /\ (P r t).natDegree = n /\
         ∀ y, (P r t).derivative.IsRoot y -> ∃ z, q.derivative.IsRoot z /\
           (P r t).eval y = (q.eval z - r * cexp (-t * I)) / (1 - r * cexp (t * I) * q.eval z)) /\
     (∀ r ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ,
       let β := (r : ℂ) * cexp ((t : ℂ) * I)
       (1 - r ^ 2) ^ (-(1 / (n : ℝ))) * (lemniscateLength (P r t)).toReal =
         (μH[1] ((G β).eval ⁻¹' ((fun v : ℂ => v / (1 - β * v)) '' sphere (0 : ℂ) 1))).toReal)
def H2 : Prop :=
 ∀ n : ℕ, 28 ≤ n ->
 ∀ q : ℂ[X], q.Monic -> q.natDegree = n ->
   (∀ z, q.derivative.IsRoot z -> ‖q.eval z‖ = 1) ->
 ∀ (c : ℂ) (G : ℂ -> ℂ[X]), G 0 = q.comp (X + C c) ->
     (∀ β ∈ ball (0 : ℂ) 1,
       (G β).Monic /\ (G β).natDegree = n /\ (G β).coeff (n - 1) = 0) ->
     (∀ j β, β ∈ ball (0 : ℂ) 1 ->
       HasDerivAt (fun t => (G t).coeff j) (((G β)^2 % (G β).derivative).coeff j) β) ->
   ∃ (u : ℂ -> ℂ -> ℂ) (A : ℕ -> ℂ[X]),
     (∀ β ∈ ball (0 : ℂ) 1,
       (μH[1] ((G β).eval ⁻¹' ((fun v : ℂ => v / (1 - β * v)) '' sphere (0 : ℂ) 1))).toReal =
       ∫ z in {z : ℂ | ‖q.eval z‖ = 1}, ‖u β z‖ ^ 2 ∂(μH[1])) /\
     ContinuousOn (Function.uncurry u) (Metric.ball (0 : ℂ) 1 ×ˢ {z : ℂ | ‖q.eval z‖ = 1}) /\
     (∀ z ∈ {z : ℂ | ‖q.eval z‖ = 1},
       DifferentiableOn ℂ (fun β => u β z) (Metric.ball (0 : ℂ) 1) /\
       ∀ k : ℕ, iteratedDeriv k (fun β => u β z) 0 / (k.factorial : ℂ) = (A k).eval z) /\
     A 0 = 1 /\
     A 1 = C (1 / 2 : ℂ) *
       (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative /\
     ∀ k : ℕ, (A k).natDegree = n * k /\
       (A k).leadingCoeff =
         (((∏ i ∈ Finset.range k, ((1 + 1 / (n : ℝ)) / 2 + (i : ℝ))) / (k.factorial : ℝ) : ℝ) : ℂ)
theorem main : H1 -> H2 -> OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
 intro h1 h2 n hn
 dsimp only
 intro q hq hd hc _
 obtain ⟨c,G,F,P,hG0,hG,aQ,hF,hP,hL⟩ := h1 n hn q hq hd hc
 obtain ⟨u,A,hu,hucont,hudiff,hA0,hA1,hAk⟩ := h2 n hn q hq hd hc c G hG0 hG aQ
 refine ⟨F,P,u,A,hF,fun r hr => ⟨hP r hr,fun t => ?_⟩,hucont,hudiff,hA0,hA1,hAk⟩
 rw [hL r hr t]
 apply hu
 rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_exp]
 simp [Complex.mul_re, abs_of_pos hr.1,hr.2]
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
namespace OMACombCase1
noncomputable section
section
open Polynomial
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
theorem es (p : ℂ[X]) (hp : p ≠ 0) (hn : 0 < p.natDegree)
   (gf : ∀ ζ : ℂ, p.derivative.IsRoot ζ -> p.IsRoot ζ) :
   p.derivative.roots + p.roots.dedup = p.roots := by
 classical
 have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
 apply Multiset.ext.mpr
 intro ζ
 by_cases hζ : ζ ∈ p.roots
 · have hr : p.IsRoot ζ := (mem_roots hp).mp hζ
   rw [Multiset.count_add, count_roots, Multiset.count_dedup,
     if_pos hζ, count_roots, derivative_rootMultiplicity_of_root hr]
   have hm : 0 < p.rootMultiplicity ζ := by
     rw [← count_roots]
     exact Multiset.count_pos.mpr hζ
   omega
 · have hζ' : ζ ∉ p.derivative.roots := by
     intro h
     exact hζ ((mem_roots hp).mpr (gf ζ ((mem_roots hp').mp h)))
   simp [hζ, hζ']
theorem cQ (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree)
   (gf : ∀ ζ : ℂ, p.derivative.IsRoot ζ -> p.IsRoot ζ) :
   ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
 classical
 have lg := es p hp.ne_zero hn gf
 have lj := congrArg Multiset.card lg
 rw [Multiset.card_add,
   ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
   ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
   natDegree_derivative] at lj
 have nA : p.roots.dedup.card = 1 := by omega
 obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp nA
 have lm : p.roots = Multiset.replicate p.roots.card z₀ := by
   apply Multiset.eq_replicate_card.mpr
   intro z hz
   have hd : z ∈ p.roots.dedup := Multiset.mem_dedup.mpr hz
   rw [hz₀] at hd
   exact Multiset.mem_singleton.mp hd
 refine ⟨z₀, ?_⟩
 calc
   p = (p.roots.map fun z => X - C z).prod :=
     (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
   _ = (X - C z₀) ^ p.roots.card := by rw [lm]; simp
   _ = (X - C z₀) ^ p.natDegree := by
     rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
theorem fz (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ -> p.eval ζ = v) :
   ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
 have hq : (p - C v).Monic := by
   exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
 have hnq : 0 < (p - C v).natDegree := by simpa using hn
 have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ -> (p - C v).IsRoot ζ := by
   intro ζ hζ
   have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
   simp [IsRoot.def, hv ζ hpc]
 obtain ⟨z₀, hz₀⟩ := cQ (p - C v) hq hnq hc
 refine ⟨z₀, ?_⟩
 simpa using (sub_eq_iff_eq_add.mp hz₀)
end EHP
end
section
open Polynomial
namespace EHP
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
end EHP
end
section
open Polynomial
namespace EHP
theorem dI (p : ℂ[X]) (hp : p.Monic)
   (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (v : ℂ)
   (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ -> p.eval ζ = v) :
   p = X ^ p.natDegree + C v := by
 have lG : 0 < p.natDegree := by omega
 have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr lG.ne'
 obtain ⟨z₀, hz₀⟩ := fz p hp lG v hv
 have cK : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
 change p.coeff (p.natDegree - 1) = 0 at hc
 have lt : (p - C v).nextCoeff = 0 := by
   rw [nextCoeff_of_natDegree_pos (by simpa using lG), natDegree_sub_C,
     coeff_sub, coeff_C]
   simp [show p.natDegree - 1 ≠ 0 by omega, hc]
 have hh := congrArg Polynomial.nextCoeff cK
 rw [lt, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
   nsmul_eq_mul] at hh
 have hz : z₀ = 0 := by
   have lN : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
   exact neg_eq_zero.mp ((mul_eq_zero.mp lN).resolve_left hn₀)
 simpa [hz] using hz₀
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem cx (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hP : ∀ k, (P k).Monic)
   (eC : ∀ k, (P k).natDegree = p.natDegree)
   (dC : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   {a : ℂ} (ha : p.eval a = 0) :
   ∃ z : ℕ -> ℂ, (∀ k, (P k).eval (z k) = 0) /\ Tendsto z atTop (𝓝 a) := by
 classical
 let e : ℕ -> (Fin (p.natDegree + 1) -> ℂ) :=
   fun k j => (P k).coeff j - p.coeff j
 let δ : ℕ -> ℝ := fun k => ‖e k‖ + 1 / ((k : ℝ) + 1)
 have hδpos : ∀ k, 0 < δ k := by
   intro k
   dsimp [δ]
   positivity
 have he : Tendsto e atTop (𝓝 0) := by
   apply tendsto_pi_nhds.mpr
   intro j
   simpa [e] using (dC j).sub (tendsto_const_nhds (x := p.coeff j))
 have hδ : Tendsto δ atTop (𝓝 0) := by
   simpa [δ] using he.norm.add tendsto_one_div_add_atTop_nhds_zero_nat
 have mx : ∀ k j, ‖(P k).coeff j - p.coeff j‖ < δ k := by
   intro k j
   by_cases hj : j < p.natDegree + 1
   · have hle : ‖(P k).coeff j - p.coeff j‖ ≤ ‖e k‖ :=
       norm_le_pi_norm (e k) ⟨j, hj⟩
     exact hle.trans_lt (lt_add_of_pos_right _ (by positivity))
   · have hlt : p.natDegree < j := by omega
     rw [coeff_eq_zero_of_natDegree_lt (by rw [eC k]; exact hlt),
       coeff_eq_zero_of_natDegree_lt hlt, sub_self, norm_zero]
     exact hδpos k
 have hx : ∀ k, ∃ z ∈ (P k).roots,
     ‖a - z‖ < ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1 := by
   intro k
   exact exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hδpos k) ha hp (hP k)
     (eC k) (mx k) (IsAlgClosed.splits _)
 choose z hz hb using hx
 refine ⟨z, fun k => (mem_roots (hP k).ne_zero).mp (hz k), ?_⟩
 have hn : p.natDegree ≠ 0 := by
   intro h
   have hp1 := (hp.natDegree_eq_zero).mp h
   simp [hp1] at ha
 have fJ : 0 < (p.natDegree : ℝ)⁻¹ := by positivity
 have my : Tendsto
     (fun k => ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1)
     atTop (𝓝 0) := by
   have hm : Tendsto (fun k => ((p.natDegree : ℝ) + 1) * δ k) atTop (𝓝 0) := by
     simpa using (tendsto_const_nhds (x := (p.natDegree : ℝ) + 1)).mul hδ
   have h := (Real.continuousAt_rpow_const 0 (p.natDegree : ℝ)⁻¹
     (Or.inr fJ.le)).tendsto.comp hm
   simpa [Real.zero_rpow fJ.ne'] using h.mul_const (max ‖a‖ 1)
 apply tendsto_iff_norm_sub_tendsto_zero.mpr
 exact squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa [norm_sub_rev] using (hb k).le)
   my
theorem dP (P : ℕ -> ℂ[X]) (p : ℂ[X]) (n : ℕ)
   (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (z : ℕ -> ℂ) (a : ℂ) (hz : Tendsto z atTop (𝓝 a)) :
   Tendsto (fun k => (P k).eval (z k)) atTop (𝓝 (p.eval a)) := by
 have he : ∀ k, (P k).eval (z k) =
     ∑ j ∈ Finset.range (n + 1), (P k).coeff j * z k ^ j :=
   fun k => eval_eq_sum_range' ((hP k).trans_lt (Nat.lt_succ_self n)) _
 simp_rw [he, eval_eq_sum_range' (hp.trans_lt (Nat.lt_succ_self n))]
 exact tendsto_finsetSum _ fun j _ => (hc j).mul (hz.pow j)
def as (p : ℂ[X]) : ℂ[X] :=
 C (p.natDegree : ℂ)⁻¹ * p.derivative
theorem be (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
   (as p).Monic := by
 have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
 simp [as, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]
theorem aZ (p : ℂ[X]) (hn : 0 < p.natDegree) :
   (as p).natDegree = p.natDegree - 1 := by
 have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
 rw [as, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]
theorem bq (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
   (as p).eval ζ = 0 ↔ IsCriticalPoint p ζ := by
 have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
 simp [as, IsCriticalPoint, hnz]
theorem bF (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
   (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   {ζ : ℂ} (hζ : IsCriticalPoint p ζ) :
   ∃ z : ℕ -> ℂ, (∀ k, IsCriticalPoint (P k) (z k)) /\ Tendsto z atTop (𝓝 ζ) := by
 have hkn : ∀ k, 0 < (P k).natDegree := fun k => by rw [hd k]; exact hn
 obtain ⟨z, hz, gP⟩ := cx
   (as p) (fun k => as (P k))
   (be p hp hn)
   (fun k => be (P k) (hP k) (hkn k))
   (fun k => by rw [aZ _ (hkn k),
     aZ _ hn, hd k])
   (fun j => by
     simp only [as, coeff_C_mul, coeff_derivative, hd]
     exact tendsto_const_nhds.mul ((hc (j + 1)).mul tendsto_const_nhds))
   ((bq p hn ζ).mpr hζ)
 exact ⟨z, fun k => (bq (P k) (hkn k) (z k)).mp (hz k),
   gP⟩
theorem bG (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
   (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (M : ℕ -> ℝ) (m : ℝ) (hlimM : Tendsto M atTop (𝓝 m))
   (hM : ∀ k ζ, IsCriticalPoint (P k) ζ -> ‖(P k).eval ζ‖ ≤ M k)
   {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ m := by
 obtain ⟨z, hz, gP⟩ := bF
   p P hp hn hP hd hc hζ
 have he := dP P p p.natDegree
   (fun k => (hd k).le) le_rfl hc z ζ gP
 exact le_of_tendsto_of_tendsto he.norm hlimM
   (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))
theorem cZ (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hn : 2 ≤ p.natDegree) (bA : IsCentered p)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (M : ℕ -> ℝ) (hlimM : Tendsto M atTop (𝓝 0))
   (hM : ∀ k ζ, IsCriticalPoint (P k) ζ -> ‖(P k).eval ζ‖ ≤ M k) :
   p = X ^ p.natDegree := by
 have gf : ∀ ζ, IsCriticalPoint p ζ -> p.eval ζ = 0 := by
   intro ζ hζ
   exact norm_eq_zero.mp (le_antisymm
     (bG p P hp (by omega) hP hd hc M 0
       hlimM hM hζ) (norm_nonneg _))
 simpa using dI p hp hn bA 0 gf
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def aa (n : ℕ) (a : Fin n -> ℂ) : ℂ[X] :=
 X ^ n + Polynomial.ofFn n a
theorem az (n : ℕ) (a : Fin n -> ℂ) :
   (aa n a).Monic := by
 apply (monic_X_pow n).add_of_left
 simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem af (n : ℕ) (a : Fin n -> ℂ) :
   (aa n a).natDegree = n := by
 rw [aa, natDegree_add_eq_left_of_degree_lt]
 · simp
 · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem aq (n : ℕ) (a : Fin n -> ℂ) (j : Fin n) :
   (aa n a).coeff j = a j := by
 simp [aa, coeff_X_pow, j.isLt.ne, Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt]
theorem ay (n : ℕ) (a : Fin n -> ℂ) (j : ℕ)
   (hj : n ≤ j) :
   (aa n a).coeff j = if j = n then 1 else 0 := by
 simp [aa, Polynomial.ofFn_coeff_eq_zero_of_ge a hj, coeff_X_pow]
theorem continuous_monicFromCoefficients_coeff (n j : ℕ) :
   Continuous (fun a : Fin n -> ℂ => (aa n a).coeff j) := by
 by_cases hj : j < n
 · have he : (fun a : Fin n -> ℂ => (aa n a).coeff j) =
       fun a => a ⟨j, hj⟩ := by
     funext a
     exact aq n a ⟨j, hj⟩
   rw [he]
   exact continuous_apply _
 · have he : (fun a : Fin n -> ℂ => (aa n a).coeff j) =
       fun _ => if j = n then 1 else 0 := by
     funext a
     exact ay n a j (by omega)
   rw [he]
   exact continuous_const
theorem aG (n : ℕ) (hn : 0 < n) (a : Fin n -> ℂ) :
   IsCentered (aa n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
 rw [IsCentered, af]
 exact congrArg (fun z : ℂ => z = 0)
   (aq n a ⟨n - 1, by omega⟩) |>.to_iff
theorem cX (n : ℕ) (a : Fin n -> ℂ) :
   aa n a = X ^ n ↔ a = 0 := by
 constructor
 · intro h
   funext j
   have hc := congrArg (fun p : ℂ[X] => p.coeff j) h
   rw [aq] at hc
   simpa [coeff_X_pow, j.isLt.ne] using hc
 · rintro rfl
   simp [aa]
theorem ct (p : ℂ[X]) (hp : p.Monic) :
   aa p.natDegree (Polynomial.toFn p.natDegree p) = p := by
 ext j
 by_cases hj : j < p.natDegree
 · rw [aq _ _ ⟨j, hj⟩]
   rfl
 · rw [ay _ _ j (by omega)]
   by_cases h : j = p.natDegree
   · subst j
     simp [hp.coeff_natDegree]
   · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
     simp [h]
def em (n : ℕ) (M : ℝ) : Set (Fin n -> ℂ) :=
 {a | IsCentered (aa n a) /\
   ∀ ζ, IsCriticalPoint (aa n a) ζ ->
     ‖(aa n a).eval ζ‖ ≤ M}
theorem di (n : ℕ) (hn : 2 ≤ n) :
   ∃ ε : ℝ, 0 < ε /\ ∀ a : Fin n -> ℂ,
     IsCentered (aa n a) -> ‖a‖ = 1 ->
     ∃ ζ : ℂ, IsCriticalPoint (aa n a) ζ /\
       ε < ‖(aa n a).eval ζ‖ := by
 classical
 by_contra! h
 have hex : ∀ k : ℕ, ∃ a : Fin n -> ℂ,
     IsCentered (aa n a) /\ ‖a‖ = 1 /\
     ∀ ζ, IsCriticalPoint (aa n a) ζ ->
       ‖(aa n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
   intro k
   exact h (1 / ((k : ℝ) + 1)) (by positivity)
 choose a hac han hab using hex
 obtain ⟨v, hv, φ, hφ, gP⟩ := (isCompact_sphere (0 : Fin n -> ℂ) 1).tendsto_subseq
   (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
 have dC : ∀ j, Tendsto
     (fun k => (aa n (a (φ k))).coeff j) atTop
     (𝓝 ((aa n v).coeff j)) :=
   fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp gP
 have bA : IsCentered (aa n v) := by
   change (aa n v).coeff ((aa n v).natDegree - 1) = 0
   rw [af]
   have hz : ∀ k, (aa n (a (φ k))).coeff (n - 1) = 0 := by
     intro k
     simpa [IsCentered, af] using hac (φ k)
   exact tendsto_nhds_unique (dC (n - 1))
     (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
 have heq : aa n v = X ^ n := by
   have lT := cZ
     (aa n v) (fun k => aa n (a (φ k)))
     (az n v) (by simpa only [af])
     bA (fun k => az n (a (φ k)))
     (fun k => by simp only [af]) dC
     (fun k => 1 / ((φ k : ℝ) + 1))
     (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
     (fun k => hab (φ k))
   simpa only [af] using lT
 have mh := (cX n v).mp heq
 simp [mh] at hv
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def ao (n : ℕ) (s : ℝ) (a : Fin n -> ℂ) : Fin n -> ℂ :=
 fun j => (s : ℂ) ^ (n - j.val) * a j
@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n -> ℂ) :
   ao n 0 a = 0 := by
 funext j
 simp [ao, show n - j.val ≠ 0 by omega]
@[simp] theorem scaledCoefficients_one (n : ℕ) (a : Fin n -> ℂ) :
   ao n 1 a = a := by
 funext j
 simp [ao]
theorem dX (n : ℕ) (a : Fin n -> ℂ) :
   Continuous (fun s : ℝ => ao n s a) := by
 apply continuous_pi
 intro j
 exact (Complex.continuous_ofReal.pow _).mul continuous_const
theorem ej (n : ℕ) (hn : 0 < n) (s : ℝ) (a : Fin n -> ℂ)
   (hc : IsCentered (aa n a)) :
   IsCentered (aa n (ao n s a)) := by
 rw [aG n hn] at hc ⊢
 simp [ao, hc]
theorem cb (n : ℕ) (s : ℝ) (hs : s ≠ 0)
   (a : Fin n -> ℂ) :
   aa n (ao n s a) =
     C ((s : ℂ) ^ n) * (aa n a).comp (C (s : ℂ)⁻¹ * X) := by
 have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
 ext j
 rw [coeff_C_mul, comp_C_mul_X_coeff]
 by_cases hj : j < n
 · rw [aq n (ao n s a) ⟨j, hj⟩,
     aq n a ⟨j, hj⟩]
   simp only [ao, pow_sub₀ _ hsc hj.le, inv_pow]
   ring
 · rw [ay n _ j (by omega),
     ay n _ j (by omega)]
   split_ifs with h
   · subst j
     simp [inv_pow, pow_ne_zero n hsc]
   · simp
theorem de (n : ℕ) (s : ℝ) (hs : 0 < s)
   (a : Fin n -> ℂ) (M : ℝ)
   (hM : ∀ ζ, IsCriticalPoint (aa n a) ζ ->
     ‖(aa n a).eval ζ‖ ≤ M) :
   ∀ ζ, IsCriticalPoint (aa n (ao n s a)) ζ ->
     ‖(aa n (ao n s a)).eval ζ‖ ≤ s ^ n * M := by
 intro ζ hζ
 have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
 rw [IsCriticalPoint, cb n s hs.ne',
   derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp] at hζ
 have gf : IsCriticalPoint (aa n a) ((s : ℂ)⁻¹ * ζ) := by
   simpa [IsCriticalPoint, hsc] using hζ
 rw [cb n s hs.ne', eval_mul, Polynomial.eval_C, eval_comp,
   eval_mul, Polynomial.eval_C, Polynomial.eval_X, norm_mul, norm_pow,
   Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
 exact mul_le_mul_of_nonneg_left (hM _ gf) (pow_nonneg hs.le n)
theorem cE (n : ℕ) (a : Fin n -> ℂ) (ha : 1 < ‖a‖) :
   ∃ s : ℝ, 0 < s /\ s ≤ 1 /\ ‖ao n s a‖ = 1 := by
 have eQ := (dX n a).norm
 have hm : (1 : ℝ) ∈ Set.Icc (‖ao n 0 a‖) (‖ao n 1 a‖) := by
   simp only [scaledCoefficients_zero, norm_zero, scaledCoefficients_one, Set.mem_Icc]
   exact ⟨by norm_num, ha.le⟩
 obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
   eQ.continuousOn hm
 refine ⟨s, lt_of_le_of_ne hs.1 ?_, hs.2, he⟩
 intro hz
 simp [← hz] at he
theorem cW (n : ℕ) (s : ℝ) (hs : 0 < s)
   (hs1 : s ≤ 1) (a : Fin n -> ℂ) (ci : ‖ao n s a‖ = 1) :
   ‖a‖ ≤ (s ^ n)⁻¹ := by
 apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
 intro j
 have hle := norm_le_pi_norm (ao n s a) j
 rw [ci] at hle
 have hc : s ^ (n - j.val) * ‖a j‖ ≤ 1 := by
   simpa [ao, norm_mul, norm_pow, Complex.norm_real,
     Real.norm_eq_abs, abs_of_pos hs] using hle
 have hp : s ^ n ≤ s ^ (n - j.val) := pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le _ _)
 rw [inv_eq_one_div]
 apply (le_div_iff₀ (pow_pos hs n)).mpr
 nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (a j))]
theorem bN (n : ℕ) (hn : 2 ≤ n) (M : ℝ) :
   ∃ B : ℝ, ∀ a ∈ em n M, ‖a‖ ≤ B := by
 obtain ⟨ε, hε, hgap⟩ := di n hn
 refine ⟨max 1 (M / ε), ?_⟩
 intro a ha
 by_cases ha1 : ‖a‖ ≤ 1
 · exact ha1.trans (le_max_left _ _)
 · obtain ⟨s, hs, hs1, ci⟩ := cE n a (lt_of_not_ge ha1)
   obtain ⟨ζ, hζ, hζgap⟩ := hgap (ao n s a)
     (ej n (by omega) s a ha.1) ci
   have hb := de n s hs a M ha.2 ζ hζ
   have hεM : ε < s ^ n * M := hζgap.trans_le hb
   have lo : (s ^ n)⁻¹ ≤ M / ε := by
     apply (le_div_iff₀ hε).mpr
     apply (mul_le_mul_iff_right₀ (pow_pos hs n)).mp
     simpa [mul_assoc, mul_comm, mul_left_comm, pow_ne_zero n hs.ne'] using hεM.le
   exact (cW n s hs hs1 a ci).trans
     (lo.trans (le_max_right _ _))
end EHP
end
section
open Polynomial
namespace EHP
def deformationQuotient (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative
def ad (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative
theorem fV (p : ℂ[X]) :
   p ^ 2 = p.derivative * deformationQuotient p + ad p := by
 exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm
theorem dj (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
   (ad p).natDegree < p.natDegree - 1 := by
 have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
 simpa [ad, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd
end EHP
end
section
open Polynomial
namespace EHP
def aE (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
 X ^ n + Polynomial.ofFn n (fun j => MvPolynomial.X j)
theorem fM (n : ℕ) : (aE n).Monic := by
 apply (monic_X_pow n).add_of_left
 simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
   (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem eT (n : ℕ) : (aE n).natDegree = n := by
 rw [aE, natDegree_add_eq_left_of_degree_lt]
 · simp
 · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
     (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem aL (n : ℕ) (a : Fin n -> ℂ) :
   (aE n).map (MvPolynomial.eval a) = aa n a := by
 ext j
 by_cases hj : j < n
 · simp [aE, aa, coeff_X_pow, hj.ne,
     Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
 · simp [aE, aa,
     Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : n ≤ j)]
def ax (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
 C (MvPolynomial.C (n : ℂ)⁻¹) * (aE n).derivative
theorem aF (n : ℕ) (hn : 0 < n) :
   (ax n).Monic := by
 apply monic_C_mul_of_mul_leadingCoeff_eq_one
 rw [leadingCoeff_derivative, (fM n).leadingCoeff,
   eT, one_mul]
 have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
 simpa only [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ),
   ← map_mul, inv_mul_cancel₀ hnc, map_one]
theorem aw (n : ℕ) (a : Fin n -> ℂ) :
   (ax n).map (MvPolynomial.eval a) =
     C (n : ℂ)⁻¹ * (aa n a).derivative := by
 simp only [ax, Polynomial.map_mul, Polynomial.map_C,
   MvPolynomial.eval_C, ← derivative_map, aL]
theorem fO (p q : ℂ[X]) (a : ℂ) (ha : a ≠ 0) :
   p % (C a * q) = p % q := by
 rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div, div_C_mul]
 congr 1
 rw [mul_assoc, mul_left_comm q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
def bC (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
 (G.map MvPolynomial.C).comp (aE n) %ₘ ax n
theorem cL (n : ℕ) (hn : 0 < n)
   (G : ℂ[X]) (a : Fin n -> ℂ) :
   (bC n G).map (MvPolynomial.eval a) =
     G.comp (aa n a) % (aa n a).derivative := by
 rw [bC, map_modByMonic _ (aF n hn)]
 have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
   ext j
   simp
 rw [Polynomial.map_comp, hg, aL,
   aw]
 have mo : (C (n : ℂ)⁻¹ * (aa n a).derivative).Monic := by
   rw [← aw n a]
   exact (aF n hn).map (MvPolynomial.eval a)
 rw [modByMonic_eq_mod _ mo]
 exact fO _ _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
theorem dM (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
   AnalyticOnNhd ℂ
     (fun a : Fin n -> ℂ =>
       (G.comp (aa n a) % (aa n a).derivative).coeff j)
     Set.univ := by
 have h := AnalyticOnNhd.eval_mvPolynomial ((bC n G).coeff j)
 convert h using 1
 all_goals try with_reducible_and_instances rfl
 funext a
 have he := congrArg (fun p : ℂ[X] => p.coeff j)
   (cL n hn G a)
 simpa only [coeff_map] using he.symm
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem dV (V : E -> E) (hV : Differentiable ℂ V) (a : E) :
   ∃ F : ℕ -> ℂ -> E,
     (∀ z, F 0 z = a) /\
     (∀ k, F k 0 = a) /\
     (∀ k, Differentiable ℂ (F k)) /\
     (∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z) := by
 let A := {f : ℂ -> E // Differentiable ℂ f}
 have hex (f : A) : ∃ g : ℂ -> E, g 0 = a /\ ∀ z, HasDerivAt g (V (f.val z)) z := by
   obtain ⟨g, hg0, hg⟩ := (hV.comp f.property).isExactOn_univ.with_val_at 0 a
   exact ⟨g, hg0, fun z => hg z (Set.mem_univ z)⟩
 choose g hg0 hg using hex
 let next (f : A) : A := ⟨g f, fun z => (hg f z).differentiableAt⟩
 let lr : A := ⟨fun _ => a, differentiable_const a⟩
 let F (k : ℕ) : A := next^[k] lr
 have lt (k : ℕ) : F (k + 1) = next (F k) := Function.iterate_succ_apply' next k lr
 refine ⟨fun k => (F k).val, (fun z => rfl), ?_, (fun k => (F k).property), ?_⟩
 · intro k
   cases k with
   | zero => rfl
   | succ k =>
     change (F (k + 1)).val 0 = a
     rw [lt]
     exact hg0 (F k)
 · intro k z
   change HasDerivAt (F (k + 1)).val (V ((F k).val z)) z
   rw [lt]
   exact hg (F k) z
theorem dG (V : E -> E) (a : E) (F : ℕ -> ℂ -> E)
   (bR : ∀ z, F 0 z = a) (ch : ∀ k, F k 0 = a)
   (bb : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
   (r R M : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (gB : M * r ≤ R)
   (aC : ∀ x, ‖x - a‖ ≤ R -> ‖V x‖ ≤ M) :
   ∀ k z, ‖z‖ ≤ r -> ‖F k z - a‖ ≤ R := by
 intro k
 induction k with
 | zero => simp [bR, hR]
 | succ k ih =>
   intro z hz
   have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
     (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (bb k w).hasDerivWithinAt)
     (fun w hw => aC (F k w) (ih w (by simpa using hw)))
     (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
     (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
   rw [ch, sub_zero] at H
   exact H.trans ((mul_le_mul_of_nonneg_left hz hM).trans gB)
theorem eu (V : E -> E) (a : E) (F : ℕ -> ℂ -> E)
   (bR : ∀ z, F 0 z = a) (ch : ∀ k, F k 0 = a)
   (bb : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
   (r R M L : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
   (gB : M * r ≤ R)
   (aC : ∀ x, ‖x - a‖ ≤ R -> ‖V x‖ ≤ M)
   (kY : ∀ x y, ‖x - a‖ ≤ R -> ‖y - a‖ ≤ R -> ‖V x - V y‖ ≤ L * ‖x - y‖) :
   ∀ k z, ‖z‖ ≤ r -> ‖F (k + 1) z - F k z‖ ≤ (M * r) * (L * r) ^ k := by
 have ln := dG V a F bR ch bb r R M hr hR hM gB aC
 intro k
 induction k with
 | zero =>
   intro z hz
   have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
     (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (bb 0 w).hasDerivWithinAt)
     (fun w hw => aC (F 0 w) (ln 0 w (by simpa using hw)))
     (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
     (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
   simp only [ch, sub_zero] at H
   simpa only [bR, pow_zero, mul_one] using
     H.trans (mul_le_mul_of_nonneg_left hz hM)
 | succ k ih =>
   intro z hz
   have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
     (fun w (_ : w ∈ closedBall (0 : ℂ) r) =>
       ((bb (k + 1) w).sub (bb k w)).hasDerivWithinAt)
     (fun w hw => (kY (F (k + 1) w) (F k w)
       (ln (k + 1) w (by simpa using hw)) (ln k w (by simpa using hw))).trans
       (mul_le_mul_of_nonneg_left (ih w (by simpa using hw)) hL))
     (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
     (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
   simp only [Pi.sub_apply, ch, sub_self, sub_zero] at H
   calc
     _ ≤ (L * ((M * r) * (L * r) ^ k)) * ‖z‖ := H
     _ ≤ (L * ((M * r) * (L * r) ^ k)) * r :=
       mul_le_mul_of_nonneg_left hz (by positivity)
     _ = (M * r) * (L * r) ^ (k + 1) := by ring
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem cr (F : ℕ -> ℂ -> E) (a : E)
   (bR : ∀ z, F 0 z = a) (s : Set ℂ) (C q : ℝ)
   (hq0 : 0 ≤ q) (hq1 : q < 1)
   (aC : ∀ k z, z ∈ s -> ‖F (k + 1) z - F k z‖ ≤ C * q ^ k) :
   ∃ f : ℂ -> E, TendstoUniformlyOn F f atTop s := by
 have lg : Summable (fun k : ℕ => C * q ^ k) :=
   (summable_geometric_of_lt_one hq0 hq1).mul_left C
 have HU := tendstoUniformlyOn_tsum_nat lg aC
 have HC : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a) (fun _ => a) atTop s :=
   tendsto_const_nhds.tendstoUniformlyOn_const s
 have H := HC.add HU
 refine ⟨fun z => a + ∑' k, (F (k + 1) z - F k z), ?_⟩
 convert H using 1
 case e'_6 => funext z; rfl
 funext k z
 simp only [Pi.add_apply]
 rw [Finset.sum_range_sub (fun i => F i z), bR]
 abel
theorem bB (V : E -> E) (hV : Differentiable ℂ V) (a : E)
   (r R M L : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
   (gB : M * r ≤ R) (fe : L * r < 1)
   (aC : ∀ x, ‖x - a‖ ≤ R -> ‖V x‖ ≤ M)
   (kY : ∀ x y, ‖x - a‖ ≤ R -> ‖y - a‖ ≤ R -> ‖V x - V y‖ ≤ L * ‖x - y‖) :
   ∃ f : ℂ -> E, f 0 = a /\
     (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) /\
     (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ R) := by
 obtain ⟨F, bR, ch, lX, bb⟩ := dV V hV a
 have lQ := eu V a F bR ch bb r R M L
   hr.le hR hM hL gB aC kY
 obtain ⟨f, HU⟩ := cr F a bR (closedBall (0 : ℂ) r)
   (M * r) (L * r) (mul_nonneg hL hr.le) fe
   (fun k z hz => lQ k z (by simpa using hz))
 have HL := (HU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
 have lX' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) :=
   Eventually.of_forall (fun k => (lX k).differentiableOn)
 have kZ := HL.differentiableOn lX' isOpen_ball
 refine ⟨f, ?_, ?_, ?_⟩
 · have H := HU.tendsto_at (mem_closedBall_self hr.le)
   exact tendsto_nhds_unique H (by simpa only [ch] using
     (tendsto_const_nhds (x := a) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
 · intro z hz
   have HD := (HL.deriv lX' isOpen_ball).tendsto_at hz
   have HD' := HD.comp (tendsto_add_atTop_nat 1)
   have HV := (hV.continuous.continuousAt.tendsto.comp (HL.tendsto_at hz))
   have he : (fun k : ℕ => deriv (F (k + 1)) z) = fun k => V (F k z) :=
     funext (fun k => (bb k z).deriv)
   change Tendsto (fun k : ℕ => deriv (F (k + 1)) z) atTop (𝓝 (deriv f z)) at HD'
   rw [he] at HD'
   have lv : deriv f z = V (f z) := tendsto_nhds_unique HD' HV
   rw [← lv]
   exact (kZ.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
 · intro z hz
   have H := (HU.tendsto_at hz).sub_const a |>.norm
   apply le_of_tendsto H
   exact Eventually.of_forall (fun k =>
     dG V a F bR ch bb r R M hr.le hR hM gB aC
       k z (by simpa using hz))
theorem bZ (V : E -> E) (hV : AnalyticOnNhd ℂ V Set.univ) (a : E) :
   ∃ r > (0 : ℝ), ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
 obtain ⟨L, s, hs, hLs⟩ := (hV a (Set.mem_univ a)).hasStrictFDerivAt.exists_lipschitzOnWith
 obtain ⟨R₀, hR₀, hRs⟩ := Metric.mem_nhds_iff.mp hs
 let R := R₀ / 2
 have hR : 0 < R := by dsimp [R]; positivity
 have ls : closedBall a R ⊆ s := by
   apply Set.Subset.trans _ hRs
   exact closedBall_subset_ball (by dsimp [R]; linarith)
 have kY : ∀ x y, ‖x - a‖ ≤ R -> ‖y - a‖ ≤ R ->
     ‖V x - V y‖ ≤ (L : ℝ) * ‖x - y‖ := by
   intro x y hx hy
   simpa only [dist_eq_norm] using hLs.dist_le_mul x
     (ls (by simpa [mem_closedBall, dist_eq_norm] using hx)) y
     (ls (by simpa [mem_closedBall, dist_eq_norm] using hy))
 let M : ℝ := L * R + ‖V a‖
 have hM : 0 ≤ M := by dsimp [M]; positivity
 have aC : ∀ x, ‖x - a‖ ≤ R -> ‖V x‖ ≤ M := by
   intro x hx
   calc
     ‖V x‖ ≤ ‖V x - V a‖ + ‖V a‖ := norm_le_norm_sub_add _ _
     _ ≤ (L : ℝ) * ‖x - a‖ + ‖V a‖ :=
       add_le_add (kY x a hx (by simpa using hR.le)) le_rfl
     _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx L.coe_nonneg) le_rfl
 let r : ℝ := min (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1)))
 have hr : 0 < r := by dsimp [r]; positivity
 have gB : M * r ≤ R := by
   have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_left
     (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
   change r * (M + 1) ≤ R at H
   nlinarith
 have fe : (L : ℝ) * r < 1 := by
   have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp (min_le_right
     (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
   change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
   nlinarith
 have hd : Differentiable ℂ V := differentiableOn_univ.mp hV.differentiableOn
 obtain ⟨f, hf0, hf, _⟩ := bB V hd a r R M L hr hR.le hM
   L.coe_nonneg gB fe aC kY
 exact ⟨r, hr, f, hf0, hf⟩
end EHP
end
section
open Polynomial Metric
namespace EHP
def ar (G p : ℂ[X]) : ℂ[X] := G.comp p % p.derivative
def al (n : ℕ) (G : ℂ[X]) (a : Fin n -> ℂ) : Fin n -> ℂ :=
 fun j => (ar G (aa n a)).coeff j
theorem aJ (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
   AnalyticOnNhd ℂ (al n G) Set.univ :=
 AnalyticOnNhd.pi (fun j : Fin n => dM n hn G j)
theorem aP (G p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
   (ar G p).natDegree < p.natDegree - 1 := by
 have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
 simpa only [ar, natDegree_derivative] using natDegree_mod_lt (G.comp p) hd
theorem dF (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X]) (a : Fin n -> ℂ) :
   al n G a ⟨n - 1, by omega⟩ = 0 := by
 apply coeff_eq_zero_of_natDegree_lt
 simpa only [af] using aP G
   (aa n a) (by simpa only [af])
theorem eg (n : ℕ) (hn : 2 ≤ n) (G p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
   ∃ r > (0 : ℝ), ∃ F : ℂ -> ℂ[X], F 0 = p /\
     (∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) /\
     (∀ j β, β ∈ ball (0 : ℂ) r ->
       HasDerivAt (fun t => (F t).coeff j) ((ar G (F β)).coeff j) β) := by
 let a₀ : Fin n -> ℂ := Polynomial.toFn n p
 have ha₀ : aa n a₀ = p := by
   subst n
   exact ct p hp
 obtain ⟨r, hr, a, ha0, ha⟩ := bZ (al n G)
   (aJ n (by omega) G) a₀
 have ft (j : Fin n) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
     HasDerivAt (fun t => a t j) (al n G (a β) j) β := by
   exact (ContinuousLinearMap.proj j : (Fin n -> ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
 have lV (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) : a β ⟨n - 1, by omega⟩ = 0 := by
   have hd0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
       HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
     simpa only [dF n hn G] using ft ⟨n - 1, by omega⟩ t ht
   have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
     (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
     (fun t ht => (hd0 t ht).deriv) hβ (mem_ball_self hr)
   rw [ha0] at H
   have hc0 : a₀ ⟨n - 1, by omega⟩ = 0 := by
     change p.coeff (n - 1) = 0
     simpa only [IsCentered, hd] using hc
   exact H.trans hc0
 refine ⟨r, hr, (fun β => aa n (a β)), ?_, ?_, ?_⟩
 · simpa only [ha0] using ha₀
 · intro β hβ
   exact ⟨az n _, af n _,
     (aG n (by omega) _).mpr (lV β hβ)⟩
 · intro j β hβ
   by_cases hj : j < n
   · simpa only [aq n _ ⟨j, hj⟩, al] using
       ft ⟨j, hj⟩ β hβ
   · have hR : (ar G (aa n (a β))).coeff j = 0 := by
       apply coeff_eq_zero_of_natDegree_lt
       have H := aP G (aa n (a β))
         (by simpa only [af])
       rw [af] at H
       omega
     simp only [ay n _ j (by omega), hR]
     exact hasDerivAt_const β _
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem bc (F : ℂ -> ℂ[X]) (R : ℂ[X])
   (φ : ℂ -> ℂ) (φ' β : ℂ) (N : ℕ)
   (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
   (hF : ∀ j < N, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
   (hφ : HasDerivAt φ φ' β) :
   HasDerivAt (fun t => (F t).eval (φ t))
     (R.eval (φ β) + (F β).derivative.eval (φ β) * φ') β := by
 have H := HasDerivAt.fun_sum (u := Finset.range N)
   (fun j hj => (hF j (Finset.mem_range.mp hj)).mul (hφ.pow j))
 simp only [Pi.mul_apply, Pi.pow_apply] at H
 have he : (∑ j ∈ Finset.range N,
     (R.coeff j * φ β ^ j + (F β).coeff j * ((j : ℂ) * φ β ^ (j - 1) * φ'))) =
     R.eval (φ β) + (F β).derivative.eval (φ β) * φ' := by
   rw [Finset.sum_add_distrib, ← eval_eq_sum_range' hR,
     Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) N hN.self_of_nhds,
     Finset.sum_mul]
   congr 1
   apply Finset.sum_congr rfl
   intro j hj
   ring
 rw [he] at H
 apply H.congr_of_eventuallyEq
 filter_upwards [hN] with t ht
 exact eval_eq_sum_range' ht (φ t)
theorem db (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (G : ℂ[X])
   (β : ℂ) (n : ℕ) (hn : 2 ≤ n)
   (fs : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
   (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
     ((ar G (F β)).coeff j) β)
   (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
   HasDerivAt (fun t => (F t).eval (φ t)) (G.eval ((F β).eval (φ β))) β := by
 have hd : (F β).natDegree = n := fs.self_of_nhds
 have hR : (ar G (F β)).natDegree < n + 1 := by
   have H := aP G (F β) (by omega)
   omega
 have H := bc F (ar G (F β)) φ _ β (n + 1)
   (fs.mono (fun t ht => by omega)) hR (fun j _ => hF j) hφ
 convert H using 1
 have he := congrArg (fun p : ℂ[X] => p.eval (φ β))
   (EuclideanDomain.div_add_mod (G.comp (F β)) (F β).derivative)
 simpa only [eval_add, eval_mul, eval_comp, ar, add_comm] using he.symm
end EHP
end
section
open Polynomial
namespace EHP
def cq (n : ℕ) (w : ℂ) : MvPolynomial (Fin n) ℂ :=
 Polynomial.resultant (ax n)
   (aE n - C (MvPolynomial.C w)) (n - 1) n
def aK (n : ℕ) (p : ℂ[X]) (w : ℂ) : ℂ :=
 Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n
theorem cu (n : ℕ) (a : Fin n -> ℂ) (w : ℂ) :
   MvPolynomial.eval a (cq n w) =
     aK n (aa n a) w := by
 have h₁ := aw n a
 have h₂ : (aE n - C (MvPolynomial.C w)).map (MvPolynomial.eval a) =
     aa n a - C w := by
   rw [Polynomial.map_sub, aL, Polynomial.map_C, MvPolynomial.eval_C]
 exact (resultant_map_map (ax n)
   (aE n - C (MvPolynomial.C w)) (n - 1) n (MvPolynomial.eval a)).symm.trans
     (congrArg₂ (fun f g : ℂ[X] => Polynomial.resultant f g (n - 1) n) h₁ h₂)
theorem dt (n : ℕ) (w : ℂ) :
   AnalyticOnNhd ℂ (fun a : Fin n -> ℂ => aK n (aa n a) w)
     Set.univ := by
 simpa only [cu] using
   AnalyticOnNhd.eval_mvPolynomial (cq n w)
theorem criticalResultant_eq_product (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
   aK n p w =
     (p.derivative.roots.map (fun z => p.eval z - w)).prod := by
 have hn0 : 0 < p.natDegree := by omega
 have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
 have ci : C (n : ℂ)⁻¹ * p.derivative = as p := by
   simp only [as, hd]
 have fs : (p - C w).natDegree ≤ n := by
   simpa only [hd, natDegree_C, Nat.max_zero] using natDegree_sub_le p (C w)
 have H := resultant_eq_prod_eval (as p) (p - C w) n fs
   (IsAlgClosed.splits _)
 rw [aZ p hn0, hd,
   (be p hp hn0).leadingCoeff, one_pow, one_mul] at H
 change Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n = _
 rw [ci, H]
 simp only [as, hd, roots_C_mul _ (inv_ne_zero hnc),
   eval_sub, Polynomial.eval_C]
theorem bL (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (z : ℂ) (hz : IsCriticalPoint p z) :
   aK n p (p.eval z) = 0 := by
 rw [criticalResultant_eq_product n (by omega) p hp hd]
 apply Multiset.prod_eq_zero
 apply Multiset.mem_map.mpr
 exact ⟨z, (mem_roots (derivative_ne_zero.mpr (by omega))).mpr hz, sub_self _⟩
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem cD (V : ℂ -> E -> E) (f g : ℂ -> E)
   (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (lB : L * r < 1)
   (hf : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt f (V z (f z)) z)
   (hg : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt g (V z (g z)) z)
   (hfg : f 0 = g 0)
   (aC : ∀ z ∈ closedBall (0 : ℂ) r, ‖V z (f z) - V z (g z)‖ ≤ L * ‖f z - g z‖) :
   Set.EqOn f g (closedBall (0 : ℂ) r) := by
 have mw : ContinuousOn f (closedBall (0 : ℂ) r) :=
   fun z hz => (hf z hz).continuousAt.continuousWithinAt
 have mv : ContinuousOn g (closedBall (0 : ℂ) r) :=
   fun z hz => (hg z hz).continuousAt.continuousWithinAt
 have eQ : ContinuousOn (fun z => ‖f z - g z‖) (closedBall (0 : ℂ) r) :=
   (mw.sub mv).norm
 obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
   ⟨0, mem_closedBall_self hr⟩ eQ
 have mn : ‖c‖ ≤ r := by simpa using hc
 have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (fun z hz => ((hf z hz).sub (hg z hz)).hasDerivWithinAt)
   (fun z hz => (aC z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) hL))
   (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr) hc
 simp only [Pi.sub_apply, hfg, sub_self, sub_zero] at H
 have H' : ‖f c - g c‖ ≤ (L * r) * ‖f c - g c‖ := by
   calc
     _ ≤ (L * ‖f c - g c‖) * ‖c‖ := H
     _ ≤ (L * ‖f c - g c‖) * r := mul_le_mul_of_nonneg_left mn (by positivity)
     _ = _ := by ring
 have hz : ‖f c - g c‖ = 0 := by nlinarith [norm_nonneg (f c - g c)]
 intro z hzr
 have lM := hmax hzr
 change ‖f z - g z‖ ≤ ‖f c - g c‖ at lM
 rw [hz] at lM
 exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm lM (norm_nonneg _)))
theorem bw (V : E -> E) (a : E)
   (hV : AnalyticAt ℂ V a) (f g : ℂ -> E)
   (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (V (f z)) z)
   (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (V (g z)) z)
   (hf0 : f 0 = a) (hg0 : g 0 = a) : f =ᶠ[𝓝 (0 : ℂ)] g := by
 obtain ⟨L, U, hU, ks⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
 have hfr : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ U :=
   hf.self_of_nhds.continuousAt.tendsto.eventually (by
     change U ∈ 𝓝 (f 0)
     rw [hf0]
     exact hU)
 have hgr : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ U :=
   hg.self_of_nhds.continuousAt.tendsto.eventually (by
     change U ∈ 𝓝 (g 0)
     rw [hg0]
     exact hU)
 obtain ⟨ε, hε, jX⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hg).and (hfr.and hgr))
 let r : ℝ := min (ε / 2) (1 / (2 * ((L : ℝ) + 1)))
 have hr : 0 < r := by dsimp [r]; positivity
 have hre : r < ε := (min_le_left _ _).trans_lt (by linarith)
 have lB : (L : ℝ) * r < 1 := by
   have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp
     (min_le_right (ε / 2) (1 / (2 * ((L : ℝ) + 1))))
   change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
   nlinarith
 have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :=
   jX z (closedBall_subset_ball hre hz)
 have H := cD (fun _ => V) f g r L hr.le
   L.coe_nonneg lB (fun z hz => (hb z hz).1.1) (fun z hz => (hb z hz).1.2)
   (hf0.trans hg0.symm) (fun z hz => by
     simpa only [dist_eq_norm] using ks.dist_le_mul (f z) (hb z hz).2.1
       (g z) (hb z hz).2.2)
 exact Filter.mem_of_superset (closedBall_mem_nhds (0 : ℂ) hr) H
theorem aU (V : E -> E) (a : E) (hV : AnalyticAt ℂ V a)
   (f g : ℂ -> E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
   (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
   (hf0 : f 0 = a) (hg0 : g 0 = a) : Set.EqOn f g U := by
 have kZ : AnalyticOnNhd ℂ f U :=
   (show DifferentiableOn ℂ f U from
     fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have lJ : AnalyticOnNhd ℂ g U :=
   (show DifferentiableOn ℂ g U from
     fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 apply kZ.eqOn_of_preconnected_of_eventuallyEq lJ hUc h0
 exact bw V a hV f g
   (Filter.mem_of_superset (hU.mem_nhds h0) hf)
   (Filter.mem_of_superset (hU.mem_nhds h0) hg) hf0 hg0
end EHP
end
section
open Metric
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [CompleteSpace E] [ProperSpace E]
theorem bv (V : E -> E)
   (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
   ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ a : E, ‖a‖ ≤ B -> ∃ f : ℂ -> E, f 0 = a /\
     (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) /\
     (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ 1) /\
     (∀ z ∈ ball (0 : ℂ) r, ‖f z - a‖ ≤ M * ‖z‖) := by
 have hK := isCompact_closedBall (0 : E) (B + 1)
 obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
   (hV.continuousOn.mono (Set.subset_univ _))
 obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn
   (hV.fderiv.continuousOn.mono (Set.subset_univ _))
 let M : ℝ := max M₀ 0
 let L : ℝ := max L₀ 0
 have hM : 0 ≤ M := le_max_right _ _
 have hL : 0 ≤ L := le_max_right _ _
 let r : ℝ := min (1 / (M + 1)) (1 / (2 * (L + 1)))
 have hr : 0 < r := by dsimp [r]; positivity
 have gB : M * r ≤ 1 := by
   have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
     (min_le_left (1 / (M + 1)) (1 / (2 * (L + 1))))
   change r * (M + 1) ≤ 1 at H
   nlinarith
 have fe : L * r < 1 := by
   have H := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
     (min_le_right (1 / (M + 1)) (1 / (2 * (L + 1))))
   change r * (2 * (L + 1)) ≤ 1 at H
   nlinarith
 refine ⟨r, hr, M, hM, fun a ha => ?_⟩
 have cK (x : E) (hx : ‖x - a‖ ≤ 1) : x ∈ closedBall (0 : E) (B + 1) := by
   simp only [mem_closedBall, dist_zero_right]
   calc
     ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
     _ ≤ 1 + B := add_le_add hx ha
     _ = B + 1 := by ring
 have aC (x : E) (hx : ‖x - a‖ ≤ 1) : ‖V x‖ ≤ M :=
   (hM₀ x (cK x hx)).trans (le_max_left _ _)
 have kY (x y : E) (hx : ‖x - a‖ ≤ 1) (hy : ‖y - a‖ ≤ 1) :
     ‖V x - V y‖ ≤ L * ‖x - y‖ := by
   exact (convex_closedBall (0 : E) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
     (fun z _ => (hV z (Set.mem_univ _)).differentiableAt)
     (fun z hz => (hL₀ z hz).trans (le_max_left _ _)) (cK y hy) (cK x hx)
 obtain ⟨f, hf0, hf, hfb⟩ := bB V
   (differentiableOn_univ.mp hV.differentiableOn) a r 1 M L hr zero_le_one hM hL
   gB fe aC kY
 refine ⟨f, hf0, hf, hfb, ?_⟩
 intro z hz
 have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (fun t ht => (hf t ht).hasDerivWithinAt)
   (fun t ht => aC (f t) (hfb t (ball_subset_closedBall ht)))
   (convex_ball (0 : ℂ) r) (mem_ball_self hr) hz
 simpa only [hf0, sub_zero] using H
theorem bK (V : E -> E)
   (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
   ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ ≤ B -> ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
 obtain ⟨r, hr, _, _, H⟩ := bv V hV B hB
 refine ⟨r, hr, fun a ha => ?_⟩
 obtain ⟨f, h0, hf, _, _⟩ := H a ha
 exact ⟨f, h0, hf⟩
end EHP
end
section
open Metric Filter Set
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem bj (V : E -> E) (hV : AnalyticOnNhd ℂ V univ)
   (f g : ℂ -> E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
   (c : ℂ) (hc : c ∈ U)
   (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
   (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
   (hfg : f c = g c) : EqOn f g U := by
 have kZ : AnalyticOnNhd ℂ f U :=
   (show DifferentiableOn ℂ f U from
     fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have lJ : AnalyticOnNhd ℂ g U :=
   (show DifferentiableOn ℂ g U from
     fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have lH : ∀ᶠ z in 𝓝 (0 : ℂ), c + z ∈ U := by
   have ht : Tendsto (fun z : ℂ => c + z) (𝓝 0) (𝓝 c) := by
     have H : Continuous (fun z : ℂ => c + z) := by fun_prop
     simpa only [add_zero] using H.tendsto 0
   exact ht.eventually (hU.mem_nhds hc)
 have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => f (c + t)) (V (f (c + z))) z := by
   filter_upwards [lH] with z hz
   simpa only [one_smul, Function.comp_apply] using!
     (hf (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
 have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => g (c + t)) (V (g (c + z))) z := by
   filter_upwards [lH] with z hz
   simpa only [one_smul, Function.comp_apply] using!
     (hg (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
 have H := bw V (f c) (hV (f c) (mem_univ _))
   (fun t => f (c + t)) (fun t => g (c + t)) hf' hg'
   (by simp) (by simpa using hfg.symm)
 have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
   have H : Continuous (fun z : ℂ => z - c) := by fun_prop
   simpa only [sub_self] using H.tendsto c
 have H' : f =ᶠ[𝓝 c] g := by
   filter_upwards [H.comp_tendsto ht] with z hz
   change f (c + (z - c)) = g (c + (z - c)) at hz
   have he : c + (z - c) = z := by ring
   simpa only [he] using hz
 exact kZ.eqOn_of_preconnected_of_eventuallyEq lJ hUc hc H'
theorem dS {ι : Type*} (V : E -> E)
   (U : ι -> Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : ι -> ℂ -> E)
   (hf : ∀ i z, z ∈ U i -> HasDerivAt (f i) (V (f i z)) z)
   (iA : ∀ i j z, z ∈ U i -> z ∈ U j -> f i z = f j z) :
   ∃ g : ℂ -> E, (∀ i, EqOn g (f i) (U i)) /\
     ∀ z ∈ ⋃ i, U i, HasDerivAt g (V (g z)) z := by
 classical
 let g : ℂ -> E := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
 have heq (i : ι) (z : ℂ) (hz : z ∈ U i) : g z = f i z := by
   have H : ∃ j, z ∈ U j := ⟨i, hz⟩
   dsimp [g]
   rw [dif_pos H]
   exact iA H.choose i z H.choose_spec hz
 refine ⟨g, heq, ?_⟩
 intro z hz
 obtain ⟨i, hi⟩ := mem_iUnion.mp hz
 have H : g =ᶠ[𝓝 z] f i := Filter.mem_of_superset ((hU i).mem_nhds hi) (heq i)
 rw [heq i z hi]
 exact (hf i z hi).congr_of_eventuallyEq H
theorem ek (V : E -> E) (hV : AnalyticOnNhd ℂ V univ)
   (f : ℂ -> E) (r δ B : ℝ) (hr : 0 < r) (hδ : 0 < δ)
   (hf : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z)
   (aC : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
   (hex : ∀ a : E, ‖a‖ ≤ B -> ∃ g : ℂ -> E, g 0 = a /\
     ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt g (V (g z)) z) :
   ∃ g : ℂ -> E, EqOn g f (ball (0 : ℂ) r) /\
     ∀ z ∈ ball (0 : ℂ) (r + δ), HasDerivAt g (V (g z)) z := by
 classical
 choose G hG0 hG using fun c : ball (0 : ℂ) r => hex (f c) (aC c c.property)
 let H : ball (0 : ℂ) r -> ℂ -> E := fun c z => G c (z - c)
 have hH (c : ball (0 : ℂ) r) (z : ℂ) (hz : z ∈ ball (c : ℂ) δ) :
     HasDerivAt (H c) (V (H c z)) z := by
   have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa [dist_eq_norm] using hz
   simpa only [H, one_smul, Function.comp_apply] using!
     (hG c (z - c) hz').scomp z ((hasDerivAt_id z).sub_const (c : ℂ))
 have bA (c : ball (0 : ℂ) r) : H c c = f c := by simpa [H] using hG0 c
 have ix (c : ball (0 : ℂ) r) : EqOn (H c) f (ball (c : ℂ) δ ∩ ball 0 r) :=
   bj V hV (H c) f _ (isOpen_ball.inter isOpen_ball)
     ((convex_ball (c : ℂ) δ).inter (convex_ball 0 r)).isPreconnected c
     ⟨mem_ball_self hδ, c.property⟩
     (fun z hz => hH c z hz.1) (fun z hz => hf z hz.2) (bA c)
 have iA (c d : ball (0 : ℂ) r) (z : ℂ)
     (hc : z ∈ ball (c : ℂ) δ) (hd : z ∈ ball (d : ℂ) δ) : H c z = H d z := by
   let m : ℂ := midpoint ℝ (c : ℂ) (d : ℂ)
   have jW : dist (c : ℂ) (d : ℂ) < 2 * δ := by
     have := dist_triangle (c : ℂ) z (d : ℂ)
     rw [dist_comm (c : ℂ) z] at this
     simp only [mem_ball] at hc hd
     linarith
   have hmc : m ∈ ball (c : ℂ) δ := by
     simp only [mem_ball, m, dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
     norm_num
     linarith
   have hmd : m ∈ ball (d : ℂ) δ := by
     simp only [mem_ball, m, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
     norm_num
     linarith
   have hmr : m ∈ ball (0 : ℂ) r := (convex_ball (0 : ℂ) r).midpoint_mem c.property d.property
   have he := bj V hV (H c) (H d) _
     (isOpen_ball.inter isOpen_ball)
     ((convex_ball (c : ℂ) δ).inter (convex_ball (d : ℂ) δ)).isPreconnected m ⟨hmc, hmd⟩
     (fun w hw => hH c w hw.1) (fun w hw => hH d w hw.2)
     ((ix c ⟨hmc, hmr⟩).trans (ix d ⟨hmd, hmr⟩).symm)
   exact he ⟨hc, hd⟩
 obtain ⟨g, heq, hg⟩ := dS V (fun c : ball (0 : ℂ) r => ball (c : ℂ) δ)
   (fun _ => isOpen_ball) H hH iA
 refine ⟨g, ?_, ?_⟩
 · intro z hz
   exact (heq ⟨z, hz⟩ (mem_ball_self hδ)).trans (bA ⟨z, hz⟩)
 · intro z hz
   apply hg z
   obtain ⟨c, hc, hcz⟩ := exists_dist_lt_lt (x := (0 : ℂ)) (z := z) hr hδ (by
     simpa only [mem_ball, dist_comm, add_comm] using hz)
   exact mem_iUnion.mpr ⟨⟨c, by simpa only [mem_ball, dist_comm] using hc⟩,
     by simpa only [mem_ball, dist_comm] using hcz⟩
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [CompleteSpace E] [ProperSpace E]
theorem bx (V : E -> E)
   (hV : AnalyticOnNhd ℂ V univ) (a : E) (R B : ℝ) (hR : 0 < R)
   (aC : ∀ r : ℝ, 0 < r -> r ≤ R -> ∀ f : ℂ -> E, f 0 = a ->
     (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ->
     ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
   ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z := by
 obtain ⟨r₀, hr₀, f₀, hf₀0, hf₀⟩ := bZ V hV a
 have hab : ‖a‖ ≤ B := by
   have H := aC (min r₀ R) (lt_min hr₀ hR) (min_le_right _ _) f₀ hf₀0
     (fun z hz => hf₀ z (ball_subset_ball (min_le_left _ _) hz)) 0
     (mem_ball_self (lt_min hr₀ hR))
   simpa only [hf₀0] using H
 obtain ⟨δ, hδ, hex⟩ := bK V hV B
   ((norm_nonneg a).trans hab)
 have H (k : ℕ) : ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) (min (((k : ℝ) + 1) * δ) R), HasDerivAt f (V (f z)) z := by
   induction k with
   | zero =>
     obtain ⟨f, hf0, hf⟩ := hex a hab
     refine ⟨f, hf0, fun z hz => hf z ?_⟩
     apply ball_subset_ball (min_le_left δ R)
     simpa only [Nat.cast_zero, zero_add, one_mul] using hz
   | succ k ih =>
     obtain ⟨f, hf0, hf⟩ := ih
     let r : ℝ := min (((k : ℝ) + 1) * δ) R
     have hr : 0 < r := lt_min (mul_pos (by positivity) hδ) hR
     obtain ⟨g, hgf, hg⟩ := ek V hV f r δ B hr hδ hf
       (aC r hr (min_le_right _ _) f hf0 hf) hex
     refine ⟨g, (hgf (mem_ball_self hr)).trans hf0, fun z hz => hg z ?_⟩
     apply ball_subset_ball (show min (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R ≤ r + δ from ?_) hz
     dsimp [r]
     by_cases hk : ((k : ℝ) + 1) * δ ≤ R
     · rw [min_eq_left hk]
       have H := min_le_left (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R
       push_cast at H ⊢
       nlinarith
     · rw [min_eq_right (le_of_not_ge hk)]
       exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)
 obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
 have hkR : R ≤ ((k : ℝ) + 1) * δ := by
   have H := (div_lt_iff₀ hδ).mp hk
   nlinarith
 simpa only [min_eq_right hkR] using H k
theorem bU (V : E -> E)
   (hV : AnalyticOnNhd ℂ V univ) (a : E)
   (aC : ∀ R : ℝ, 0 < R -> R < 1 -> ∃ B : ℝ,
     ∀ r : ℝ, 0 < r -> r ≤ R -> ∀ f : ℂ -> E, f 0 = a ->
     (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ->
     ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
   ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (V (f z)) z := by
 classical
 have hex (R : {r : ℝ // 0 < r /\ r < 1}) :
     ∃ f : ℂ -> E, f 0 = a /\
       ∀ z ∈ ball (0 : ℂ) R.val, HasDerivAt f (V (f z)) z := by
   obtain ⟨B, hB⟩ := aC R R.property.1 R.property.2
   exact bx V hV a R B R.property.1 hB
 choose F hF0 hF using hex
 have iA (R S : {r : ℝ // 0 < r /\ r < 1}) (z : ℂ)
     (hRz : z ∈ ball (0 : ℂ) R.val) (hSz : z ∈ ball (0 : ℂ) S.val) : F R z = F S z := by
   have nC : 0 < min R.val S.val := lt_min R.property.1 S.property.1
   have heq := aU V a (hV a (mem_univ _)) (F R) (F S)
     (ball (0 : ℂ) (min R.val S.val)) isOpen_ball (convex_ball _ _).isPreconnected
     (mem_ball_self nC)
     (fun w hw => hF R w (ball_subset_ball (min_le_left _ _) hw))
     (fun w hw => hF S w (ball_subset_ball (min_le_right _ _) hw)) (hF0 R) (hF0 S)
   exact heq (by simpa only [mem_ball, lt_min_iff] using And.intro hRz hSz)
 obtain ⟨f, heq, hf⟩ := dS V
   (fun R : {r : ℝ // 0 < r /\ r < 1} => ball (0 : ℂ) R.val) (fun _ => isOpen_ball)
   F hF iA
 refine ⟨f, ?_, ?_⟩
 · let R : {r : ℝ // 0 < r /\ r < 1} := ⟨1 / 2, by norm_num⟩
   exact (heq R (mem_ball_self R.property.1)).trans (hF0 R)
 · intro z hz
   have hz1 : ‖z‖ < 1 := by simpa using hz
   let R : {r : ℝ // 0 < r /\ r < 1} :=
     ⟨(‖z‖ + 1) / 2, by constructor <;> linarith [norm_nonneg z]⟩
   exact hf z (mem_iUnion.mpr ⟨R, by simp only [mem_ball, dist_zero_right, R]; linarith⟩)
end EHP
end
section
open Polynomial
namespace EHP
def aX (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
 C (MvPolynomial.C (n : ℂ)⁻¹) *
   ((G.map MvPolynomial.C).comp (aE n) /ₘ ax n)
theorem aY (n : ℕ) (hn : 0 < n)
   (G : ℂ[X]) (a : Fin n -> ℂ) :
   (aX n G).map (MvPolynomial.eval a) =
     G.comp (aa n a) / (aa n a).derivative := by
 rw [aX, Polynomial.map_mul, Polynomial.map_C,
   MvPolynomial.eval_C, map_divByMonic _ (aF n hn)]
 have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
   ext j
   simp
 rw [Polynomial.map_comp, hg, aL,
   aw]
 have mo : (C (n : ℂ)⁻¹ * (aa n a).derivative).Monic := by
   rw [← aw n a]
   exact (aF n hn).map (MvPolynomial.eval a)
 rw [divByMonic_eq_div _ mo, div_C_mul, inv_inv, ← mul_assoc, ← C_mul,
   inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), C_1, one_mul]
theorem bS (n : ℕ) (Q : (MvPolynomial (Fin n) ℂ)[X]) :
   AnalyticOnNhd ℂ
     (fun x : (Fin n -> ℂ) × ℂ => (Q.map (MvPolynomial.eval x.1)).eval x.2)
     Set.univ := by
 induction Q using Polynomial.induction_on' with
 | add p q hp hq =>
     simpa only [Polynomial.map_add, eval_add, Pi.add_apply] using! hp.add hq
 | monomial j a =>
     have ha := AnalyticOnNhd.eval_continuousLinearMap
       (ContinuousLinearMap.fst ℂ (Fin n -> ℂ) ℂ) a
     have hz : AnalyticOnNhd ℂ (fun x : (Fin n -> ℂ) × ℂ => x.2) Set.univ :=
       fun x _ => (ContinuousLinearMap.snd ℂ (Fin n -> ℂ) ℂ).analyticAt x
     simpa only [map_monomial, eval_monomial, Pi.pow_apply] using! ha.mul (hz.pow j)
theorem cU (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
   AnalyticOnNhd ℂ
     (fun x : (Fin n -> ℂ) × ℂ =>
       (G.comp (aa n x.1) /
         (aa n x.1).derivative).eval x.2) Set.univ := by
 simpa only [aY n hn G] using
   bS n (aX n G)
end EHP
end
section
open Polynomial Metric
namespace EHP
def av (n : ℕ) (G : ℂ[X]) (x : (Fin n -> ℂ) × ℂ) :
   (Fin n -> ℂ) × ℂ :=
 (al n G x.1,
   (G.comp (aa n x.1) /
     (aa n x.1).derivative).eval x.2)
theorem bd (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
   AnalyticOnNhd ℂ (av n G) Set.univ := by
 have ha : AnalyticOnNhd ℂ
     (fun x : (Fin n -> ℂ) × ℂ => al n G x.1) Set.univ :=
   (aJ n hn G).comp
     (fun x _ => (ContinuousLinearMap.fst ℂ (Fin n -> ℂ) ℂ).analyticAt x)
     (Set.mapsTo_univ _ _)
 exact ha.prod (cU n hn G)
theorem monicFromCoefficients_toFn_of_degree (p : ℂ[X]) (n : ℕ)
   (hp : p.Monic) (hd : p.natDegree = n) :
   aa n (Polynomial.toFn n p) = p := by
 subst n
 exact ct p hp
theorem dK (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
   (F : ℂ -> ℂ[X]) (r : ℝ) (hr : 0 < r)
   (hF : ∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) r ->
     HasDerivAt (fun t => (F t).coeff j) ((ar G (F β)).coeff j) β)
   (z : ℂ) :
   ∃ ρ > (0 : ℝ), ρ ≤ r /\ ∃ φ : ℂ -> ℂ, φ 0 = z /\
     ∀ β ∈ ball (0 : ℂ) ρ,
       HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have iJ (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
     aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have ha (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
     HasDerivAt a (al n G (a β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, iJ β hβ] using! aQ j β hβ
 obtain ⟨s, hs, γ, hγ0, hγ⟩ := bZ (av n G)
   (bd n (by omega) G) (a 0, z)
 let ρ : ℝ := min r s
 have hρ : 0 < ρ := lt_min hr hs
 have hρr : ρ ≤ r := min_le_left _ _
 have hρs : ρ ≤ s := min_le_right _ _
 have heq : Set.EqOn a (fun β => (γ β).1) (ball (0 : ℂ) ρ) := by
   apply aU (al n G) (a 0)
     (aJ n (by omega) G (a 0) (Set.mem_univ _))
     a (fun β => (γ β).1) (ball (0 : ℂ) ρ) isOpen_ball
     (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
   · intro β hβ
     exact ha β (ball_subset_ball hρr hβ)
   · intro β hβ
     exact (hγ β (ball_subset_ball hρs hβ)).fst
   · rfl
   · simpa only [hγ0]
 refine ⟨ρ, hρ, hρr, (fun β => (γ β).2), ?_, ?_⟩
 · simpa only [hγ0]
 · intro β hβ
   have H := (hγ β (ball_subset_ball hρs hβ)).snd
   change HasDerivAt (fun β => (γ β).2)
     ((G.comp (aa n (γ β).1) /
       (aa n (γ β).1).derivative).eval (γ β).2) β at H
   have he : a β = (γ β).1 := heq hβ
   rwa [← he, iJ β (ball_subset_ball hρr hβ)] at H
end EHP
end
section
open Polynomial
namespace EHP
theorem ea (n : ℕ) (hn : 1 ≤ n) (G : ℂ[X])
   (F H : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (hH : ∀ β ∈ U, (H β).Monic /\ (H β).natDegree = n)
   (hdF : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ar G (F β)).coeff j) β)
   (hdH : ∀ j β, β ∈ U -> HasDerivAt (fun t => (H t).coeff j)
     ((ar G (H β)).coeff j) β)
   (bR : F 0 = H 0) : Set.EqOn F H U := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 let b : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (H β)
 have iJ (β : ℂ) (hβ : β ∈ U) : aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have mX (β : ℂ) (hβ : β ∈ U) : aa n (b β) = H β :=
   monicFromCoefficients_toFn_of_degree (H β) n (hH β hβ).1 (hH β hβ).2
 have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (al n G (a β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, iJ β hβ] using! hdF j β hβ
 have hb (β : ℂ) (hβ : β ∈ U) : HasDerivAt b (al n G (b β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, mX β hβ] using! hdH j β hβ
 have hba : b 0 = a 0 := by simp only [a, b, bR]
 have heq := aU (al n G) (a 0)
   (aJ n (by omega) G (a 0) (Set.mem_univ _))
   a b U hU hUc h0 ha hb rfl hba
 intro β hβ
 rw [← iJ β hβ, ← mX β hβ, heq hβ]
end EHP
end
section
open Polynomial
namespace EHP
theorem dm (n : ℕ) (a : Fin n -> ℂ) :
   Polynomial.toFn n (aa n a) = a := by
 funext j
 exact aq n a j
theorem cd (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
   (a : ℂ -> Fin n -> ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
   (h0 : 0 ∈ U) (bA : IsCentered (aa n (a 0)))
   (ha : ∀ β ∈ U, HasDerivAt a (al n G (a β)) β) :
   (∀ β ∈ U, IsCentered (aa n (a β))) /\
   (∀ j β, β ∈ U -> HasDerivAt (fun t => (aa n (a t)).coeff j)
     ((ar G (aa n (a β))).coeff j) β) := by
 have ft (j : Fin n) (β : ℂ) (hβ : β ∈ U) :
     HasDerivAt (fun t => a t j) (al n G (a β) j) β :=
   (ContinuousLinearMap.proj j : (Fin n -> ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
 constructor
 · intro β hβ
   apply (aG n (by omega) _).mpr
   have hd0 (t : ℂ) (ht : t ∈ U) : HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
     simpa only [dF n hn G] using ft ⟨n - 1, by omega⟩ t ht
   have H := hU.is_const_of_deriv_eq_zero hUc
     (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
     (fun t ht => (hd0 t ht).deriv) hβ h0
   exact H.trans ((aG n (by omega) _).mp bA)
 · intro j β hβ
   by_cases hj : j < n
   · simpa only [aq n _ ⟨j, hj⟩, al] using
       ft ⟨j, hj⟩ β hβ
   · have hR : (ar G (aa n (a β))).coeff j = 0 := by
       apply coeff_eq_zero_of_natDegree_lt
       have H := aP G (aa n (a β))
         (by simpa only [af])
       rw [af] at H
       omega
     simp only [ay n _ j (by omega), hR]
     exact hasDerivAt_const β _
end EHP
end
section
namespace EHP
def mobius (β w : ℂ) : ℂ := w / (1 - β * w)
theorem bn {β w : ℂ} (hw : 1 - β * w ≠ 0) :
   HasDerivAt (fun t : ℂ => mobius t w) (mobius β w ^ 2) β := by
 have h := (hasDerivAt_const β w).div
   ((hasDerivAt_const β (1 : ℂ)).sub ((hasDerivAt_id β).mul_const w)) hw
 convert h using 1
 all_goals try with_reducible_and_instances rfl
 all_goals first | rfl | (simp only [mobius, Pi.sub_apply, Pi.div_apply, id]; field_simp [hw]; ring)
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem cs (f : ℂ -> ℂ) (w : ℂ) (r : ℝ) (hr : 0 < r)
   (hf : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt f (f β ^ 2) β)
   (hf0 : f 0 = w) (eb : ∀ β ∈ ball (0 : ℂ) r, 1 - β * w ≠ 0) :
   Set.EqOn f (fun β => mobius β w) (ball (0 : ℂ) r) := by
 apply aU (fun u : ℂ => u ^ 2) w (analyticAt_id.pow 2)
   f (fun β => mobius β w) (ball (0 : ℂ) r) isOpen_ball
   (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf
 · intro β hβ
   exact bn (eb β hβ)
 · exact hf0
 · simp [mobius]
theorem cw (β w : ℂ)
   (hβ : ‖β‖ < 1 / (‖w‖ + 1)) : 1 - β * w ≠ 0 := by
 have H := (lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp hβ
 have ci : ‖β * w‖ < 1 := by
   rw [norm_mul]
   nlinarith [norm_nonneg β]
 intro he
 have hm : β * w = 1 := (sub_eq_zero.mp he).symm
 rw [hm, norm_one] at ci
 exact lt_irrefl _ ci
theorem eV (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
   ∃ r > (0 : ℝ), ∃ F : ℂ -> ℂ[X], F 0 = p /\
     (∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) /\
     (∀ j β, β ∈ ball (0 : ℂ) r -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β) /\
     ∀ z : ℂ, ∃ ρ > (0 : ℝ), ρ ≤ r /\ ∃ φ : ℂ -> ℂ, φ 0 = z /\
       (∀ β ∈ ball (0 : ℂ) ρ, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) /\
       (∀ β ∈ ball (0 : ℂ) ρ, (F β).eval (φ β) = mobius β (p.eval z)) := by
 obtain ⟨r, hr, F, hF0, hF, aQ⟩ := eg n hn (X ^ 2) p hp hd hc
 refine ⟨r, hr, F, hF0, hF, ?_, ?_⟩
 · simpa only [ar, pow_comp, X_comp, ad] using aQ
 · intro z
   obtain ⟨s, hs, hsr, φ, hφ0, hφ⟩ := dK n hn (X ^ 2) F r hr
     (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) aQ z
   let ρ : ℝ := min s (1 / (‖p.eval z‖ + 1))
   have hρ : 0 < ρ := by dsimp [ρ]; positivity
   have hρs : ρ ≤ s := min_le_left _ _
   have hρr : ρ ≤ r := hρs.trans hsr
   have iz (β : ℂ) (hβ : β ∈ ball (0 : ℂ) ρ) :
       HasDerivAt (fun t => (F t).eval (φ t)) ((F β).eval (φ β) ^ 2) β := by
     have hb : β ∈ ball (0 : ℂ) r := ball_subset_ball hρr hβ
     have eC : ∀ᶠ t in 𝓝 β, (F t).natDegree = n :=
       Filter.mem_of_superset (isOpen_ball.mem_nhds hb) (fun t ht => (hF t ht).2.1)
     simpa only [eval_pow, Polynomial.eval_X] using db F φ (X ^ 2) β n hn
       eC (fun j => aQ j β hb) (hφ β (ball_subset_ball hρs hβ))
   refine ⟨ρ, hρ, hρr, φ, hφ0, ?_, ?_⟩
   · intro β hβ
     simpa only [pow_comp, X_comp, deformationQuotient] using
       hφ β (ball_subset_ball hρs hβ)
   · apply cs (fun t => (F t).eval (φ t)) (p.eval z) ρ hρ iz
     · simp only [hF0, hφ0]
     · intro β hβ
       apply cw
       have H : ‖β‖ < ρ := by simpa using hβ
       exact H.trans_le (min_le_right _ _)
end EHP
end
section
namespace EHP
theorem dd (A f : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hA : AnalyticAt ℂ A 0)
   (hf : ∀ z ∈ U, HasDerivAt f (A z * f z) z) (hf0 : f 0 = 0) :
   ∀ z ∈ U, f z = 0 := by
 let V : ℂ × ℂ -> ℂ × ℂ := fun x => (1, A x.1 * x.2)
 have hV : AnalyticAt ℂ V (0, 0) := by
   have nb : AnalyticAt ℂ (fun x : ℂ × ℂ => A x.1) (0, 0) :=
     hA.comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)) rfl
   exact analyticAt_const.prod (nb.mul
     ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)))
 have H := aU V (0, 0) hV
   (fun z : ℂ => (z, f z)) (fun z : ℂ => (z, 0)) U hU hUc h0
   (fun z hz => (hasDerivAt_id z).prodMk (hf z hz))
   (fun z _ => by simpa only [V, mul_zero] using!
     (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ)))
   (by simp only [hf0]) rfl
 intro z hz
 exact congrArg Prod.snd (H hz)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem co (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
   AnalyticOnNhd ℂ
     (fun x : (Fin n -> ℂ) × ℂ =>
       (G.comp (aa n x.1) /
         (aa n x.1).derivative).derivative.eval x.2) Set.univ := by
 have H := bS n (aX n G).derivative
 simpa only [← derivative_map, aY n hn G] using H
end EHP
end
section
open Polynomial
namespace EHP
theorem dg (m : ℕ) (p q : ℂ[X]) :
   Polynomial.derivative^[m] (p + q) =
     Polynomial.derivative^[m] p + Polynomial.derivative^[m] q := by
 induction m with
 | zero => rfl
 | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_add]
theorem dA (p q : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
   (hp : ∀ j < m - 1, (Polynomial.derivative^[j] p).eval z = 0) :
   (Polynomial.derivative^[m] (p * q)).eval z =
     (Polynomial.derivative^[m] p).eval z * q.eval z +
       (m : ℂ) * (Polynomial.derivative^[m - 1] p).eval z * q.derivative.eval z := by
 classical
 rw [iterate_derivative_mul]
 simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
 have hs : ({0, 1} : Fs ℕ) ⊆ Finset.range (m + 1) := by
   intro j hj
   simp only [Finset.mem_insert, Finset.mem_singleton] at hj
   rcases hj with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
 rw [← Finset.sum_subset hs]
 · simp [Function.iterate_zero_apply, Function.iterate_one, mul_assoc]
 · intro j hj hnot
   have hjm : j ≤ m := by simpa using hj
   have hj2 : 2 ≤ j := by
     simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
     omega
   rw [hp (m - j) (by omega)]
   simp
theorem ev (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
   (hp : ∀ j, 1 ≤ j -> j < m -> (Polynomial.derivative^[j] p).eval z = 0) :
   (Polynomial.derivative^[m] (p ^ 2)).eval z =
     2 * p.eval z * (Polynomial.derivative^[m] p).eval z := by
 classical
 rw [pow_two, iterate_derivative_mul]
 simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
 have hs : ({0, m} : Fs ℕ) ⊆ Finset.range (m + 1) := by
   intro j hj
   simp only [Finset.mem_insert, Finset.mem_singleton] at hj
   rcases hj with rfl | rfl <;> simp
 rw [← Finset.sum_subset hs]
 · simp only [Finset.sum_pair (by omega : (0 : ℕ) ≠ m), Nat.choose_zero_right,
     Nat.sub_zero, Function.iterate_zero_apply, Nat.cast_one, one_mul,
     Nat.choose_self, Nat.sub_self, eval_one]
   ring
 · intro j hj hnot
   have hjm : j ≤ m := by simpa using hj
   have hj0 : j ≠ 0 := by
     simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
     exact hnot.1
   have ot : j ≠ m := by
     simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
     exact hnot.2
   rw [hp j (by omega) (by omega)]
   simp
theorem fg (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
   (hp : ∀ j, 1 ≤ j -> j < m -> (Polynomial.derivative^[j] p).eval z = 0) :
   (Polynomial.derivative^[m] (ad p)).eval z +
       (Polynomial.derivative^[m + 1] p).eval z * (deformationQuotient p).eval z =
     (2 * p.eval z - (m : ℂ) * (deformationQuotient p).derivative.eval z) *
       (Polynomial.derivative^[m] p).eval z := by
 have H := congrArg (fun q : ℂ[X] => (Polynomial.derivative^[m] q).eval z)
   (fV p)
 rw [dg, eval_add,
   ev p z m hm hp,
   dA p.derivative (deformationQuotient p) z m hm] at H
 · have he (j : ℕ) : Polynomial.derivative^[j] p.derivative =
       Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
   rw [he m, he (m - 1), Nat.sub_add_cancel hm] at H
   linear_combination -H
 · intro j hj
   have he : Polynomial.derivative^[j] p.derivative =
       Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
   rw [he]
   exact hp (j + 1) (by omega) (by omega)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem dp (F : ℂ -> ℂ[X]) (R : ℂ[X])
   (φ : ℂ -> ℂ) (φ' β : ℂ) (N m : ℕ)
   (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
   (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
   (hφ : HasDerivAt φ φ' β) :
   HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
     ((Polynomial.derivative^[m] R).eval (φ β) +
       (Polynomial.derivative^[m + 1] (F β)).eval (φ β) * φ') β := by
 have hN' : ∀ᶠ t in 𝓝 β, (Polynomial.derivative^[m] (F t)).natDegree < N := by
   filter_upwards [hN] with t ht
   exact (natDegree_iterate_derivative (F t) m).trans_lt ((Nat.sub_le _ _).trans_lt ht)
 have hR' : (Polynomial.derivative^[m] R).natDegree < N :=
   (natDegree_iterate_derivative R m).trans_lt ((Nat.sub_le _ _).trans_lt hR)
 have dC (j : ℕ) : HasDerivAt
     (fun t => (Polynomial.derivative^[m] (F t)).coeff j)
     ((Polynomial.derivative^[m] R).coeff j) β := by
   simpa only [coeff_iterate_derivative, nsmul_eq_mul] using!
     (hF (j + m)).const_mul ((j + m).descFactorial m : ℂ)
 have H := bc (fun t => Polynomial.derivative^[m] (F t))
   (Polynomial.derivative^[m] R) φ φ' β N hN' hR' (fun j _ => dC j) hφ
 simpa only [Function.iterate_succ_apply'] using H
theorem ez (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (β : ℂ) (m : ℕ) (hm : 1 ≤ m)
   (fs : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
   (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
   (kX : ∀ j, 1 ≤ j -> j < m ->
     (Polynomial.derivative^[j] (F β)).eval (φ β) = 0) :
   HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
     ((2 * (F β).eval (φ β) - (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) *
       (Polynomial.derivative^[m] (F β)).eval (φ β)) β := by
 have hd : (F β).natDegree = n := fs.self_of_nhds
 have hR : (ad (F β)).natDegree < n + 1 := by
   have H := dj (F β) (by omega)
   omega
 have H := dp F (ad (F β)) φ _ β (n + 1) m
   (fs.mono (fun t ht => by omega)) hR hF hφ
 rwa [fg (F β) (φ β) m hm kX] at H
theorem cy (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
   (M : ℕ) (bR : ∀ j, 1 ≤ j -> j ≤ M ->
     (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0) :
   ∀ m, 1 ≤ m -> m ≤ M -> ∀ β ∈ U,
     (Polynomial.derivative^[m] (F β)).eval (φ β) = 0 := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have iJ (β : ℂ) (hβ : β ∈ U) : aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have ha : AnalyticOnNhd ℂ a U := by
   apply AnalyticOnNhd.pi
   intro j
   exact (show DifferentiableOn ℂ (fun t => a t j) U from
     fun β hβ => (aQ j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have hφa : AnalyticOnNhd ℂ φ U :=
   (show DifferentiableOn ℂ φ U from
     fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have iz : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
   have H := (bS n (aE n)).comp (ha.prod hφa)
     (Set.mapsTo_univ _ _)
   simp only [aL] at H
   apply AnalyticOnNhd.congr hU H
   intro β hβ
   change (aa n (a β)).eval (φ β) = (F β).eval (φ β)
   rw [iJ β hβ]
 have hQ : AnalyticOnNhd ℂ
     (fun β => (deformationQuotient (F β)).derivative.eval (φ β)) U := by
   have H := (co n (by omega) (X ^ 2)).comp
     (ha.prod hφa) (Set.mapsTo_univ _ _)
   apply AnalyticOnNhd.congr hU H
   intro β hβ
   change ((X ^ 2).comp (aa n (a β)) /
     (aa n (a β)).derivative).derivative.eval (φ β) = _
   simp only [iJ β hβ, pow_comp, X_comp, deformationQuotient]
 intro m
 induction m using Nat.strong_induction_on with
 | h m ih =>
   intro hm hMm
   have hA : AnalyticAt ℂ
       (fun β => 2 * (F β).eval (φ β) -
         (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) 0 :=
     ((analyticOnNhd_const.mul iz).sub (analyticOnNhd_const.mul hQ)) 0 h0
   apply dd _ _ U hU hUc h0 hA _ (bR m hm hMm)
   intro β hβ
   exact ez n hn F φ β m hm
     (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
     (fun j => aQ j β hβ) (hφ β hβ)
     (fun j hj hjm => ih j hjm hj (by omega) β hβ)
end EHP
end
section
open Polynomial
namespace EHP
theorem bg (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
   ∀ β ∈ U, (F 0).derivative.rootMultiplicity (φ 0) ≤
     (F β).derivative.rootMultiplicity (φ β) := by
 let M := (F 0).derivative.rootMultiplicity (φ 0)
 have bR (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
     (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0 := by
   have H := isRoot_iterate_derivative_of_lt_rootMultiplicity
     (p := (F 0).derivative) (t := φ 0) (n := j - 1) (by dsimp [M] at hjM; omega)
   change (Polynomial.derivative^[j - 1] (F 0).derivative).eval (φ 0) = 0 at H
   rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj] at H
   exact H
 have H := cy n hn F φ U hU hUc h0 hF aQ hφ M bR
 intro β hβ
 by_cases hM : M = 0
 · change M ≤ _
   simp only [hM, Nat.zero_le]
 · have nB : (F β).derivative ≠ 0 := derivative_ne_zero.mpr (by
     rw [(hF β hβ).2]
     omega)
   have oj := lt_rootMultiplicity_of_isRoot_iterate_derivative
     (p := (F β).derivative) (t := φ β) (n := M - 1) nB (fun j hj => by
       change (Polynomial.derivative^[j] (F β).derivative).eval (φ β) = 0
       rw [← Function.iterate_succ_apply]
       exact H (j + 1) (by omega) (by omega) β hβ)
   change M ≤ _
   omega
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem ck (p q : ℂ[X]) (f : ℂ -> ℂ)
   (hd : p.natDegree = q.natDegree)
   (bM : Set.InjOn f {z | z ∈ p.roots})
   (hm : ∀ z ∈ p.roots, p.rootMultiplicity z ≤ q.rootMultiplicity (f z)) :
   p.roots.map f = q.roots := by
 classical
 apply Multiset.eq_of_le_of_card_le
 · apply Multiset.le_iff_count.mpr
   intro w
   by_cases hw : w ∈ p.roots.map f
   · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
     rw [Multiset.count_map_eq_count f p.roots bM z hz, count_roots, count_roots]
     exact hm z hz
   · simp only [Multiset.count_eq_zero_of_notMem hw, Nat.zero_le]
 · rw [Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
     ← (IsAlgClosed.splits q).natDegree_eq_card_roots, hd]
theorem cj (S : Fs ℂ) (φ : ℂ -> ℂ -> ℂ)
   (bR : ∀ z ∈ S, φ z 0 = z) (eQ : ∀ z ∈ S, ContinuousAt (φ z) 0) :
   ∀ᶠ β in 𝓝 (0 : ℂ), Set.InjOn (fun z => φ z β) (S : Set ℂ) := by
 classical
 have H : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, ∀ w ∈ S, φ z β = φ w β -> z = w := by
   apply (eventually_all_finset S).mpr
   intro z hz
   apply (eventually_all_finset S).mpr
   intro w hw
   by_cases hzw : z = w
   · exact Eventually.of_forall (fun _ _ => hzw)
   · have Hne := ((eQ z hz).ne_iff_eventually_ne (eQ w hw)).mp
       (by simpa only [bR z hz, bR w hw] using hzw)
     filter_upwards [Hne] with β hβ
     exact fun h => False.elim (hβ h)
 exact H
theorem cP (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
   ∃ r > (0 : ℝ), ∃ F : ℂ -> ℂ[X], F 0 = p /\
     (∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) /\
     (∀ j β, β ∈ ball (0 : ℂ) r -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β) /\
     ∀ᶠ β in 𝓝 (0 : ℂ),
       (F β).derivative.roots.map (F β).eval =
         p.derivative.roots.map (fun z => mobius β (p.eval z)) := by
 classical
 obtain ⟨r, hr, F, hF0, hF, aQ, hsource⟩ := eV n hn p hp hd hc
 choose ρ hρ hρr φ hφ0 hφ cB using hsource
 let S := p.derivative.roots.toFinset
 have eQ (z : ℂ) : ContinuousAt (φ z) 0 := (hφ z 0 (mem_ball_self (hρ z))).continuousAt
 have bM := cj S φ
   (fun z _ => hφ0 z) (fun z _ => eQ z)
 have mz : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, β ∈ ball (0 : ℂ) (ρ z) :=
   (eventually_all_finset S).mpr (fun z _ => ball_mem_nhds (0 : ℂ) (hρ z))
 refine ⟨r, hr, F, hF0, hF, aQ, ?_⟩
 filter_upwards [bM, mz, ball_mem_nhds (0 : ℂ) hr] with β hinjβ hballsβ hβ
 have hm (z : ℂ) (hz : z ∈ p.derivative.roots) :
     p.derivative.rootMultiplicity z ≤ (F β).derivative.rootMultiplicity (φ z β) := by
   have H := bg n hn F (φ z)
     (ball (0 : ℂ) (ρ z)) isOpen_ball (convex_ball (0 : ℂ) (ρ z)).isPreconnected
     (mem_ball_self (hρ z))
     (fun t ht => ⟨(hF t (ball_subset_ball (hρr z) ht)).1,
       (hF t (ball_subset_ball (hρr z) ht)).2.1⟩)
     (fun j t ht => aQ j t (ball_subset_ball (hρr z) ht)) (hφ z)
     β (hballsβ z (by simpa [S] using hz))
   simpa only [hF0, hφ0 z] using H
 have lO := ck p.derivative (F β).derivative
   (fun z => φ z β) (by rw [natDegree_derivative, natDegree_derivative, hd, (hF β hβ).2.1])
   (fun x hx y hy hxy => hinjβ (by simpa [S] using hx) (by simpa [S] using hy) hxy) hm
 rw [← lO, Multiset.map_map]
 apply Multiset.map_congr rfl
 intro z hz
 exact cB z β (hballsβ z (by simpa [S] using hz))
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem eM (s : Ms ℂ) (f : ℂ -> ℂ -> ℂ) (U : Set ℂ)
   (hf : ∀ z ∈ s, AnalyticOnNhd ℂ (f z) U) :
   AnalyticOnNhd ℂ (fun β => (s.map (fun z => f z β)).prod) U := by
 induction s using Multiset.induction_on with
 | empty => simpa only [Multiset.map_zero, Multiset.prod_zero] using
     (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U)
 | @cons z s ih =>
   have hz := hf z (Multiset.mem_cons_self _ _)
   have hs := ih (fun w hw => hf w (Multiset.mem_cons_of_mem hw))
   simpa only [Multiset.map_cons, Multiset.prod_cons] using! hz.mul hs
theorem dh (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β) :
   ∀ᶠ β in 𝓝 (0 : ℂ), (F β).derivative.roots.map (F β).eval =
     (F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z)) := by
 obtain ⟨r, hr, H, hH0, hH, hdH, hcv⟩ := cP n hn
   (F 0) (hF 0 h0).1 (hF 0 h0).2 bA
 obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
 let ρ : ℝ := min r ε
 have hρ : 0 < ρ := lt_min hr hε
 have lA : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
 have ma : ball (0 : ℂ) ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
 have heq := ea n (by omega) (X ^ 2) F H
   (ball (0 : ℂ) ρ) isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
   (fun β hβ => hF β (ma hβ))
   (fun β hβ => ⟨(hH β (lA hβ)).1, (hH β (lA hβ)).2.1⟩)
   (fun j β hβ => by
     simpa only [ar, pow_comp, X_comp, ad]
       using (aQ j β (ma hβ)))
   (fun j β hβ => by
     simpa only [ar, pow_comp, X_comp, ad]
       using (hdH j β (lA hβ))) hH0.symm
 filter_upwards [hcv, ball_mem_nhds (0 : ℂ) hρ] with β hcvβ hβ
 rw [heq hβ]
 exact hcvβ
theorem cv (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (eb : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
   (w : ℂ) :
   ∀ β ∈ U, aK n (F β) w =
     ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have iJ (β : ℂ) (hβ : β ∈ U) : aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have ha : AnalyticOnNhd ℂ a U := by
   apply AnalyticOnNhd.pi
   intro j
   exact (show DifferentiableOn ℂ (fun t => a t j) U from
     fun β hβ => (aQ j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have hl : AnalyticOnNhd ℂ (fun β => aK n (F β) w) U := by
   have H := (dt n w).comp ha (Set.mapsTo_univ _ _)
   apply AnalyticOnNhd.congr hU H
   intro β hβ
   change aK n (aa n (a β)) w = _
   rw [iJ β hβ]
 have hr : AnalyticOnNhd ℂ
     (fun β => ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod) U := by
   apply eM
   intro z hz
   apply AnalyticOnNhd.sub _ analyticOnNhd_const
   exact (show DifferentiableOn ℂ (fun β => mobius β ((F 0).eval z)) U from
     fun β hβ => (bn (eb β hβ z hz)).differentiableAt.differentiableWithinAt
     ).analyticOnNhd hU
 apply hl.eqOn_of_preconnected_of_eventuallyEq hr hUc h0
 have hcv := dh n hn F U hU h0 hF bA aQ
 filter_upwards [hcv, hU.mem_nhds h0] with β hcvβ hβ
 rw [criticalResultant_eq_product n (by omega) (F β) (hF β hβ).1 (hF β hβ).2]
 have H := congrArg (fun s : Ms ℂ => (s.map (fun v => v - w)).prod) hcvβ
 simpa only [Multiset.map_map, Function.comp_apply] using H
theorem critical_value_of_mobius_flow (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (eb : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
   (β : ℂ) (hβ : β ∈ U) (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) :
   ∃ z, IsCriticalPoint (F 0) z /\ (F β).eval ζ = mobius β ((F 0).eval z) := by
 have H := cv n hn F U hU hUc h0 hF bA aQ eb
   ((F β).eval ζ) β hβ
 rw [bL n hn (F β) (hF β hβ).1 (hF β hβ).2 ζ hζ] at H
 obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
 refine ⟨z, (mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2]; omega))).mp hz, ?_⟩
 exact (sub_eq_zero.mp he).symm
end EHP
end
section
open Polynomial Metric
namespace EHP
theorem bV (β v : ℂ) (r : ℝ)
   (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
   1 - r ≤ ‖1 - β * v‖ := by
 have H : ‖β * v‖ ≤ r := by
   rw [norm_mul]
   exact (mul_le_mul_of_nonneg_left hv (norm_nonneg β)).trans (by simpa using hβ)
 have H' := norm_sub_norm_le (1 : ℂ) (β * v)
 simp only [norm_one] at H'
 linarith
theorem iq (β v : ℂ) (r : ℝ) (hr : r < 1)
   (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
   ‖mobius β v‖ ≤ 1 / (1 - r) := by
 have hd := bV β v r hβ hv
 have hp : 0 < 1 - r := by linarith
 have hdp : 0 < ‖1 - β * v‖ := hp.trans_le hd
 simp only [mobius, norm_div]
 exact div_le_div₀ zero_le_one hv hp hd
theorem dr (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (bR : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1)
   (r : ℝ) (hr : r < 1) (hUr : U ⊆ closedBall (0 : ℂ) r) :
   ∀ β ∈ U, ∀ ζ, IsCriticalPoint (F β) ζ -> ‖(F β).eval ζ‖ ≤ 1 / (1 - r) := by
 have eb (β : ℂ) (hβ : β ∈ U) (z : ℂ) (hz : z ∈ (F 0).derivative.roots) :
     1 - β * (F 0).eval z ≠ 0 := by
   have hcv := bR z ((mem_roots (derivative_ne_zero.mpr
     (by rw [(hF 0 h0).2]; omega))).mp hz)
   have H := bV β ((F 0).eval z) r
     (by simpa using hUr hβ) hcv
   exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - r) H)
 intro β hβ ζ hζ
 obtain ⟨z, hz, he⟩ := critical_value_of_mobius_flow n hn F U hU hUc h0 hF
   bA aQ eb β hβ ζ hζ
 rw [he]
 exact iq β ((F 0).eval z) r hr (by simpa using hUr hβ) (bR z hz)
theorem cF (n : ℕ) (hn : 2 ≤ n)
   (r : ℝ) (hr : r < 1) :
   ∃ B : ℝ, ∀ (F : ℂ -> ℂ[X]) (U : Set ℂ),
     IsOpen U -> IsPreconnected U -> 0 ∈ U ->
     (∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) ->
     (∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β) ->
     (∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1) ->
     U ⊆ closedBall (0 : ℂ) r -> ∀ β ∈ U, ‖Polynomial.toFn n (F β)‖ ≤ B := by
 obtain ⟨B, hB⟩ := bN n hn (1 / (1 - r))
 refine ⟨B, ?_⟩
 intro F U hU hUc h0 hF aQ bR hUr β hβ
 apply hB
 have heq := monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1
 change IsCentered (aa n (Polynomial.toFn n (F β))) /\ _
 rw [heq]
 exact ⟨(hF β hβ).2.2, dr n hn F U hU hUc h0
   (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 aQ bR r hr hUr β hβ⟩
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem exists_global_mobius_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1) :
   ∃ F : ℂ -> ℂ[X], F 0 = p /\
     (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) /\
     (∀ j β, β ∈ ball (0 : ℂ) 1 -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β) := by
 let a₀ : Fin n -> ℂ := Polynomial.toFn n p
 have ha₀ : aa n a₀ = p :=
   monicFromCoefficients_toFn_of_degree p n hp hd
 have hex := bU (al n (X ^ 2))
   (aJ n (by omega) (X ^ 2)) a₀
 obtain ⟨a, ha0, ha⟩ := hex (by
   intro R hR hR1
   obtain ⟨B, hB⟩ := cF n hn R hR1
   refine ⟨B, ?_⟩
   intro r hr hrR f hf0 hf
   let F : ℂ -> ℂ[X] := fun β => aa n (f β)
   have bR : F 0 = p := by simp only [F, hf0, ha₀]
   obtain ⟨hcen, aQ⟩ := cd n hn (X ^ 2) f
     (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr)
     (by simpa only [hf0, ha₀]) hf
   have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
       (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β) :=
     ⟨az n _, af n _, hcen β hβ⟩
   have aQ' : ∀ j β, β ∈ ball (0 : ℂ) r -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β := by
     simpa only [F, ar, pow_comp, X_comp, ad] using aQ
   have H := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
     (mem_ball_self hr) hF aQ' (by simpa only [bR])
     ((ball_subset_ball hrR).trans ball_subset_closedBall)
   simpa only [F, dm] using H)
 obtain ⟨bA, aQ⟩ := cd n hn (X ^ 2) a
   (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
   (mem_ball_self zero_lt_one) (by simpa only [ha0, ha₀]) ha
 refine ⟨fun β => aa n (a β), ?_, ?_, ?_⟩
 · simpa only [ha0] using ha₀
 · intro β hβ
   exact ⟨az n _, af n _, bA β hβ⟩
 · simpa only [ar, pow_comp, X_comp, ad] using aQ
end EHP
end
end
section
noncomputable section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHP
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)
def kx (n : ℕ) : ℂ[X] := X ^ n - 1
def bi (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v
def lb (n : ℕ) (p : ℂ[X]) : Prop :=
 ∃ z₀ v : ℂ, ‖v‖ = 1 /\ p = bi n z₀ v
def LengthFiniteness : Prop :=
 ∀ p : ℂ[X], 1 ≤ p.natDegree -> length p < ⊤
def MainInequality : Prop :=
 ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n -> p.Monic -> p.natDegree = n ->
   length p ≤ length (kx n)
def EqualityClassification : Prop :=
 ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n -> p.Monic -> p.natDegree = n ->
   (length p = length (kx n) ↔ lb n p)
@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
   z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl
@[simp] theorem model_eval (n : ℕ) (z : ℂ) :
   (kx n).eval z = z ^ n - 1 := by simp [kx]
@[simp] theorem extremalPolynomial_eval (n : ℕ) (z₀ v z : ℂ) :
   (bi n z₀ v).eval z = (z - z₀) ^ n - v := by
 simp [bi]
theorem isExtremalForm_iff_exp (n : ℕ) (p : ℂ[X]) :
   lb n p ↔
     ∃ (z₀ : ℂ) (θ : ℝ), p = (X - C z₀) ^ n - C (Complex.exp (θ * Complex.I)) := by
 constructor
 · rintro ⟨z₀, v, hv, hp⟩
   obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff v).mp hv
   exact ⟨z₀, θ, by simpa [bi, hθ] using hp⟩
 · rintro ⟨z₀, θ, hp⟩
   exact ⟨z₀, Complex.exp (θ * Complex.I), Complex.norm_exp_ofReal_mul_I θ, hp⟩
end EHP
end
section
open Polynomial
namespace EHP
theorem monic_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
   (p.comp (X + C a)).Monic := by
 change (p.comp (X + C a)).leadingCoeff = 1
 rw [← taylor_apply, leadingCoeff_taylor]
 exact hp
theorem natDegree_comp_translate (p : ℂ[X]) (a : ℂ) :
   (p.comp (X + C a)).natDegree = p.natDegree := by
 rw [← taylor_apply, natDegree_taylor]
theorem nextCoeff_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
   (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
 have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
   simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
 rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
   (monic_comp_translate p hp a), hr,
   (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
 simp only [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const',
   Multiset.sum_replicate, nsmul_eq_mul]
 rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
 ring
end EHP
end
section
namespace EHP
theorem mobius_denominator_ne_zero {β w : ℂ} (hβ : ‖β‖ < 1) (hw : ‖w‖ ≤ 1) :
   1 - β * w ≠ 0 := by
 intro h
 have hm : β * w = 1 := (sub_eq_zero.mp h).symm
 have hlt : ‖β * w‖ < 1 := by
   rw [norm_mul]
   exact (mul_le_of_le_one_right (norm_nonneg β) hw).trans_lt hβ
 simp [hm] at hlt
theorem jS {β w : ℂ} (hw : 1 - β * w ≠ 0) :
   mobius (-β) (mobius β w) = w := by
 have hi : 1 - (-β) * mobius β w = (1 - β * w)⁻¹ := by
   dsimp [mobius]
   field_simp
   ring
 rw [mobius, hi, div_inv_eq_mul, mobius, div_mul_cancel₀ _ hw]
theorem jq (z : ℂ) :
   ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
 simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
   Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
 ring
theorem cf (β u : ℂ) :
   ‖u‖ = ‖1 + β * u‖ ↔
     (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 := by
 rw [← sq_eq_sq₀ (norm_nonneg u) (norm_nonneg (1 + β * u)),
   jq, norm_mul, mul_pow]
 constructor <;> intro h <;> nlinarith
theorem iV (β : ℂ) (hβ : ‖β‖ < 1) :
   mobius β '' {w : ℂ | ‖w‖ = 1} =
     {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} := by
 ext u
 constructor
 · rintro ⟨w, hw, rfl⟩
   apply (cf β (mobius β w)).mp
   have hd := mobius_denominator_ne_zero hβ hw.le
   have he : mobius β w = w * (1 + β * mobius β w) := by
     have kK : mobius β w * (1 - β * w) = w := by
       exact div_mul_cancel₀ w hd
     linear_combination kK
   calc
     ‖mobius β w‖ = ‖w * (1 + β * mobius β w)‖ := congrArg norm he
     _ = ‖1 + β * mobius β w‖ := by rw [norm_mul, hw, one_mul]
 · intro h
   have he := (cf β u).mpr h
   have hd : 1 + β * u ≠ 0 := by
     intro hz
     have hu : u = 0 := norm_eq_zero.mp (by simpa [hz] using he)
     simp [hu] at hz
   refine ⟨mobius (-β) u, ?_, ?_⟩
   · dsimp [mobius]
     rw [neg_mul, sub_neg_eq_add, norm_div, he, div_self (norm_ne_zero_iff.mpr hd)]
   · simpa using jS (β := -β) (w := u) (by simpa using hd)
theorem limiting_circle_eq_line {β : ℂ} (hβ : ‖β‖ = 1) :
   {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} =
     {u : ℂ | (β * u).re = -(1 / 2 : ℝ)} := by
 ext u
 simp only [Set.mem_ofPred_eq, hβ, one_pow, sub_self, zero_mul, zero_sub]
 constructor <;> intro h <;> linarith
end EHP
end
section
noncomputable section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [CompleteSpace E] [ProperSpace E]
theorem gD (V : E -> E)
   (hV : AnalyticOnNhd ℂ V univ) (f : ℂ -> E) (U : Set ℂ)
   (hU : IsOpen U) (hconv : Convex ℝ U) (ξ : ℂ) (hξ : ξ ∈ closure U)
   (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
   (ε B : ℝ) (hε : 0 < ε)
   (aC : ∀ z ∈ U ∩ ball ξ ε, ‖f z‖ ≤ B) :
   ∃ W : Set ℂ, ∃ g : ℂ -> E, IsOpen W /\ ξ ∈ W /\
     EqOn g f (U ∩ W) /\ ∀ z ∈ W, HasDerivAt g (V (g z)) z := by
 obtain ⟨δ, hδ, hex⟩ := bK V hV (max B 0) (le_max_right _ _)
 obtain ⟨c, hcU, jW⟩ := Metric.mem_closure_iff.mp hξ (min ε δ) (lt_min hε hδ)
 have hcε : c ∈ ball ξ ε := by
   rw [mem_ball, dist_comm]
   exact jW.trans_le (min_le_left _ _)
 obtain ⟨G, hG0, hG⟩ := hex (f c) ((aC c ⟨hcU, hcε⟩).trans (le_max_left _ _))
 let g : ℂ -> E := fun z => G (z - c)
 have hg (z : ℂ) (hz : z ∈ ball c δ) : HasDerivAt g (V (g z)) z := by
   have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa only [mem_ball, dist_eq_norm, sub_zero] using hz
   simpa only [g, Function.comp_def, one_smul] using!
     (hG (z - c) hz').scomp z ((hasDerivAt_id z).sub_const c)
 refine ⟨ball c δ, g, isOpen_ball, jW.trans_le (min_le_right _ _), ?_, hg⟩
 apply bj V hV g f (U ∩ ball c δ)
   (hU.inter isOpen_ball) (hconv.inter (convex_ball c δ)).isPreconnected
   c ⟨hcU, mem_ball_self hδ⟩
   (fun z hz => hg z hz.2) (fun z hz => hf z hz.1)
 simpa only [g, sub_self] using hG0
end EHP
end
section
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology BigOperators
namespace EHP
theorem gp (S : Fs ℂ) (v : ℂ -> ℂ) (ξ : ℂ)
   (eb : ∀ ζ ∈ S, 1 - ξ * v ζ ≠ 0) :
   ∃ M : ℝ, ∀ᶠ β in 𝓝 ξ, ∀ ζ ∈ S, ‖mobius β (v ζ)‖ ≤ M := by
 let M : ℝ := ∑ ζ ∈ S, (‖mobius ξ (v ζ)‖ + 1)
 refine ⟨M, (eventually_all_finset S).mpr ?_⟩
 intro ζ hζ
 have hc := (bn (eb ζ hζ)).continuousAt.norm
 have H := hc.eventually_lt_const (by linarith : ‖mobius ξ (v ζ)‖ < ‖mobius ξ (v ζ)‖ + 1)
 filter_upwards [H] with β hβ
 exact hβ.le.trans (Finset.single_le_sum (f := fun η => ‖mobius ξ (v η)‖ + 1)
   (fun η _ => by positivity) hζ)
theorem fY (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X])
   (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β))
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) 1 -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1)
   (ξ : ℂ) (hξ : ‖ξ‖ = 1)
   (eb : ∀ ζ, IsCriticalPoint (F 0) ζ -> 1 - ξ * (F 0).eval ζ ≠ 0) :
   ∃ W : Set ℂ, ∃ a : ℂ -> Fin n -> ℂ, IsOpen W /\ ξ ∈ W /\
     EqOn a (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) 1 ∩ W) /\
     AnalyticOnNhd ℂ a W /\
     ∀ β ∈ W, HasDerivAt a (al n (X ^ 2) (a β)) β := by
 classical
 have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
 have hne : (F 0).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega)
 let S := (F 0).derivative.roots.toFinset
 have iw (ζ : ℂ) : ζ ∈ S ↔ IsCriticalPoint (F 0) ζ := by
   simp only [S, Multiset.mem_toFinset, mem_roots hne, IsRoot, IsCriticalPoint]
 obtain ⟨M, hM⟩ := gp S (F 0).eval ξ
   (fun ζ hζ => eb ζ ((iw ζ).mp hζ))
 obtain ⟨ε, hε, hεM⟩ := Metric.mem_nhds_iff.mp hM
 obtain ⟨B, hB⟩ := bN n hn M
 let a₀ : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have lw (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) : aa n (a₀ β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1
 have oq (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) :
     HasDerivAt a₀ (al n (X ^ 2) (a₀ β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, ar, pow_comp, X_comp,
     lw β hβ, ad] using! aQ j β hβ
 have aC (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1 ∩ ball ξ ε) : ‖a₀ β‖ ≤ B := by
   apply hB
   change IsCentered (aa n (a₀ β)) /\ _
   rw [lw β hβ.1]
   refine ⟨(hF β hβ.1).2.2, ?_⟩
   intro ζ hζ
   obtain ⟨η, hη, heq⟩ := critical_value_of_mobius_flow n hn F (ball (0 : ℂ) 1)
     isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected h0
     (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 aQ
     (fun t ht η hη => mobius_denominator_ne_zero (by simpa using ht)
       (hcv η ((mem_roots hne).mp hη))) β hβ.1 ζ hζ
   rw [heq]
   exact hεM hβ.2 η ((iw η).mpr hη)
 have mW : ξ ∈ closure (ball (0 : ℂ) 1) := by
   rw [closure_ball (0 : ℂ) one_ne_zero]
   simp only [mem_closedBall, dist_zero_right, hξ, le_refl]
 obtain ⟨W, a, hW, hξW, heq, ha⟩ := gD
   (al n (X ^ 2)) (aJ n (by omega) (X ^ 2))
   a₀ (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1) ξ mW oq ε B hε aC
 refine ⟨W, a, hW, hξW, heq, ?_, ha⟩
 exact (show DifferentiableOn ℂ a W from
   fun β hβ => (ha β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hW
end EHP
end
section
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem exists_mobius_boundary_polynomial (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X])
   (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β))
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) 1 -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1)
   (ξ : ℂ) (hξ : ‖ξ‖ = 1)
   (eb : ∀ ζ, IsCriticalPoint (F 0) ζ -> 1 - ξ * (F 0).eval ζ ≠ 0) :
   ∃ p : ℂ[X], p.Monic /\ p.natDegree = n /\ IsCentered p /\
     Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
       (𝓝 (Polynomial.toFn n p)) := by
 obtain ⟨W, a, hW, hξW, heq, han, _⟩ :=
   fY n hn F hF aQ hcv ξ hξ eb
 have nJ : (fun β => Polynomial.toFn n (F β)) =ᶠ[𝓝[ball (0 : ℂ) 1] ξ] a := by
   filter_upwards [show W ∈ 𝓝[ball (0 : ℂ) 1] ξ from nhdsWithin_le_nhds (hW.mem_nhds hξW),
     self_mem_nhdsWithin] with β hβW hβ
   exact (heq ⟨hβ, hβW⟩).symm
 have gP : Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 (a ξ)) :=
   ((han ξ hξW).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' nJ.symm
 haveI : NeBot (𝓝[ball (0 : ℂ) 1] ξ) := mem_closure_iff_nhdsWithin_neBot.mp (by
   rw [closure_ball (0 : ℂ) one_ne_zero]
   simp only [mem_closedBall, dist_zero_right, hξ, le_refl])
 have lV : a ξ ⟨n - 1, by omega⟩ = 0 := by
   apply tendsto_nhds_unique ((continuous_apply ⟨n - 1, by omega⟩).tendsto (a ξ) |>.comp gP)
   apply tendsto_const_nhds.congr'
   filter_upwards [self_mem_nhdsWithin] with β hβ
   change 0 = (F β).coeff (n - 1)
   have H := (hF β hβ).2.2
   simpa only [IsCentered, (hF β hβ).2.1] using H.symm
 refine ⟨aa n (a ξ), az n _,
   af n _, (aG n (by omega) _).mpr lV, ?_⟩
 simpa only [dm] using gP
end EHP
end
section
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem boundary_critical_resultant (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X])
   (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β))
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) 1 -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1)
   (ξ : ℂ) (hξ : ‖ξ‖ = 1)
   (eb : ∀ ζ, IsCriticalPoint (F 0) ζ -> 1 - ξ * (F 0).eval ζ ≠ 0)
   (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
   (gP : Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
     (𝓝 (Polynomial.toFn n p))) (w : ℂ) :
   aK n p w =
     ((F 0).derivative.roots.map (fun ζ => mobius ξ ((F 0).eval ζ) - w)).prod := by
 have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
 have hne : (F 0).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega)
 have hnb : NeBot (𝓝[ball (0 : ℂ) 1] ξ) := mem_closure_iff_nhdsWithin_neBot.mp (by
   rw [closure_ball (0 : ℂ) one_ne_zero]
   simp only [mem_closedBall, dist_zero_right, hξ, le_refl])
 have lw := monicFromCoefficients_toFn_of_degree p n hp hd
 have hl₀ := ((dt n w) (Polynomial.toFn n p)
   (mem_univ _)).continuousAt.tendsto.comp gP
 simp only [lw] at hl₀
 have hl : Tendsto (fun β => aK n (F β) w)
     (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 (aK n p w)) := by
   apply hl₀.congr'
   filter_upwards [self_mem_nhdsWithin] with β hβ
   simp only [Function.comp_apply,
     monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1]
 have hr : Tendsto
     (fun β => ((F 0).derivative.roots.map (fun ζ => mobius β ((F 0).eval ζ) - w)).prod)
     (𝓝[ball (0 : ℂ) 1] ξ)
     (𝓝 (((F 0).derivative.roots.map (fun ζ => mobius ξ ((F 0).eval ζ) - w)).prod)) := by
   apply tendsto_multiset_prod
   intro ζ hζ
   exact ((bn (eb ζ ((mem_roots hne).mp hζ))).continuousAt.sub
     continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
 apply tendsto_nhds_unique (hl.congr' ?_) hr
 filter_upwards [self_mem_nhdsWithin] with β hβ
 exact cv n hn F (ball (0 : ℂ) 1) isOpen_ball
   (convex_ball (0 : ℂ) 1).isPreconnected h0
   (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 aQ
   (fun t ht ζ hζ => mobius_denominator_ne_zero (by simpa using ht)
     (hcv ζ ((mem_roots hne).mp hζ))) w β hβ
theorem gN (ξ v : ℂ) (hξ : ‖ξ‖ = 1)
   (hv : ‖v‖ = 1) (eb : 1 - ξ * v ≠ 0) :
   (ξ * mobius ξ v).re = -(1 / 2 : ℝ) := by
 have kK : mobius ξ v * (1 - ξ * v) = v := div_mul_cancel₀ v eb
 have he : mobius ξ v = v * (1 + ξ * mobius ξ v) := by
   linear_combination kK
 have ci : ‖mobius ξ v‖ = ‖1 + ξ * mobius ξ v‖ := by
   calc
     ‖mobius ξ v‖ = ‖v * (1 + ξ * mobius ξ v)‖ := congrArg norm he
     _ = ‖1 + ξ * mobius ξ v‖ := by rw [norm_mul, hv, one_mul]
 have H := (cf ξ (mobius ξ v)).mp ci
 rw [hξ] at H
 nlinarith
theorem exists_mobius_boundary_polynomial_on_line (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X])
   (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β))
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) 1 -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ = 1)
   (ξ : ℂ) (hξ : ‖ξ‖ = 1)
   (eb : ∀ ζ, IsCriticalPoint (F 0) ζ -> 1 - ξ * (F 0).eval ζ ≠ 0) :
   ∃ p : ℂ[X], p.Monic /\ p.natDegree = n /\ IsCentered p /\
     Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
       (𝓝 (Polynomial.toFn n p)) /\
     ∀ ζ, IsCriticalPoint p ζ -> (ξ * p.eval ζ).re = -(1 / 2 : ℝ) := by
 obtain ⟨p, hp, hd, hc, gP⟩ := exists_mobius_boundary_polynomial n hn F hF aQ
   (fun ζ hζ => (hcv ζ hζ).le) ξ hξ eb
 refine ⟨p, hp, hd, hc, gP, ?_⟩
 intro ζ hζ
 have H := boundary_critical_resultant n hn F hF aQ (fun η hη => (hcv η hη).le)
   ξ hξ eb p hp hd gP (p.eval ζ)
 rw [bL n hn p hp hd ζ hζ] at H
 obtain ⟨η, hη, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
 have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
 have hη' : IsCriticalPoint (F 0) η := (mem_roots (derivative_ne_zero.mpr
   (by rw [(hF 0 h0).2.1]; omega))).mp hη
 rw [← sub_eq_zero.mp he]
 exact gN ξ ((F 0).eval η) hξ (hcv η hη') (eb η hη')
end EHP
end
section
noncomputable section
open Polynomial
namespace EHP
def ap (p : ℂ[X]) (a b : ℂ) : ℂ[X] :=
 C (a ^ p.natDegree)⁻¹ * p.comp (C a * X + C b)
theorem bk (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
   (ap p a b).natDegree = p.natDegree := by
 simp [ap, natDegree_C_mul (inv_ne_zero (pow_ne_zero _ ha)),
   natDegree_comp, natDegree_C_mul_X a ha]
theorem du (p : ℂ[X]) (hp : p.Monic)
   (a b : ℂ) (ha : a ≠ 0) : (ap p a b).Monic := by
 have hl : (C a * X + C b : ℂ[X]).leadingCoeff = a := by
   rw [add_comm, leadingCoeff_add_of_degree_lt
     (degree_C_le.trans_lt (by rw [degree_C_mul_X ha]; norm_num)), leadingCoeff_C_mul_X]
 apply monic_C_mul_of_mul_leadingCoeff_eq_one
 rw [leadingCoeff_comp (by simp [natDegree_C_mul_X a ha]), hp.leadingCoeff, hl,
   one_mul, inv_mul_cancel₀ (pow_ne_zero _ ha)]
theorem dE (p : ℂ[X]) (a b z : ℂ) :
   (ap p a b).eval z =
     (a ^ p.natDegree)⁻¹ * p.eval (a * z + b) := by
 simp [ap, eval_comp]
theorem ca (p : ℂ[X]) (a b z : ℂ) :
   (ap p a b).derivative.eval z =
     (a ^ p.natDegree)⁻¹ * a * p.derivative.eval (a * z + b) := by
 simp [ap, derivative_comp, eval_comp]
 ring
theorem cS (p : ℂ[X]) (a b z : ℂ) (ha : a ≠ 0) :
   IsCriticalPoint (ap p a b) z ↔
     IsCriticalPoint p (a * z + b) := by
 simp only [IsCriticalPoint, ca, mul_eq_zero,
   inv_eq_zero, pow_ne_zero _ ha, ha, false_or]
end EHP
end
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal Pointwise ComplexConjugate
namespace EHP
theorem bm (β u : ℂ) (hβ : ‖β‖ < 1) :
   u ∈ mobius β '' sphere (0 : ℂ) 1 ↔
     ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ = 1 := by
 have hs : sphere (0 : ℂ) 1 = {w : ℂ | ‖w‖ = 1} := by
   ext w; simp only [mem_sphere, dist_zero_right, mem_ofPred_eq]
 rw [hs, iV β hβ]
 change (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 ↔ _
 have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
 have he : ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ ^ 2 - 1 =
     (1 - ‖β‖ ^ 2) * ((1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re - 1) := by
   change ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - conj β‖ ^ 2 - 1 = _
   simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
     Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
     Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, zero_add]
   ring
 rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), one_pow]
 constructor
 · intro h
   rw [h, sub_self, mul_zero] at he
   linarith
 · intro h
   rw [h, sub_self] at he
   have H := (mul_eq_zero.mp he.symm).resolve_left (ne_of_gt ht)
   linarith
def circleNormalizedPolynomial (p : ℂ[X]) (β : ℂ) (a : ℝ) : ℂ[X] :=
 ap p (a : ℂ)⁻¹ 0 - C (star β)
theorem circleNormalizedPolynomial_eval (p : ℂ[X]) (β z : ℂ) (a : ℝ) :
   (circleNormalizedPolynomial p β a).eval z =
     (a : ℂ) ^ p.natDegree * p.eval ((a : ℂ)⁻¹ * z) - star β := by
 simp only [circleNormalizedPolynomial, eval_sub, Polynomial.eval_C, dE,
   inv_pow, inv_inv, add_zero]
theorem circleNormalizedPolynomial_natDegree (p : ℂ[X]) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
   (circleNormalizedPolynomial p β a).natDegree = p.natDegree := by
 rw [circleNormalizedPolynomial, natDegree_sub_C,
   bk p _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))]
theorem circleNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
   (circleNormalizedPolynomial p β a).Monic := by
 have eC := bk p (a : ℂ)⁻¹ 0
   (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))
 change (ap p (a : ℂ)⁻¹ 0 - C (star β)).leadingCoeff = 1
 rw [leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt
   (natDegree_pos_iff_degree_pos.mp (by simpa only [eC] using hn)))]
 exact du p hp _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))
theorem gH (p : ℂ[X]) (hc : IsCentered p)
   (hn : 2 ≤ p.natDegree) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
   IsCentered (circleNormalizedPolynomial p β a) := by
 unfold IsCentered at hc ⊢
 rw [circleNormalizedPolynomial_natDegree p β a ha]
 simp only [circleNormalizedPolynomial, ap, map_zero, add_zero, coeff_sub,
   coeff_C_mul, comp_C_mul_X_coeff, hc, zero_mul, mul_zero, coeff_C,
   if_neg (by omega : p.natDegree - 1 ≠ 0), sub_zero]
theorem cz (p : ℂ[X]) (β : ℂ) (hβ : ‖β‖ < 1)
   (a : ℝ) (ha : 0 < a) (fJ : a ^ p.natDegree = 1 - ‖β‖ ^ 2) :
   lemniscate (circleNormalizedPolynomial p β a) =
     (fun z : ℂ => (a : ℂ) * z) '' (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
 have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
 have mQ : (a : ℂ) ^ p.natDegree = ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
   exact_mod_cast fJ
 ext z
 simp only [mem_lemniscate, circleNormalizedPolynomial_eval, mQ]
 constructor
 · intro hz
   refine ⟨(a : ℂ)⁻¹ * z, ?_, ?_⟩
   · exact (bm β _ hβ).mpr hz
   · simp only [← mul_assoc, mul_inv_cancel₀ hac, one_mul]
 · rintro ⟨w, hw, rfl⟩
   simpa only [← mul_assoc, inv_mul_cancel₀ hac, one_mul] using
     (bm β (p.eval w) hβ).mp hw
theorem circleNormalizedPolynomial_length (p : ℂ[X]) (β : ℂ) (hβ : ‖β‖ < 1)
   (a : ℝ) (ha : 0 < a) (fJ : a ^ p.natDegree = 1 - ‖β‖ ^ 2) :
   length (circleNormalizedPolynomial p β a) =
     ENNReal.ofReal a * μH[1] (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
 rw [length, cz p β hβ a ha fJ]
 have he : (fun z : ℂ => (a : ℂ) * z) ''
     (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) =
     (a : ℂ) • (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
   rfl
 rw [he, Measure.hausdorffMeasure_smul₀ zero_le_one (Complex.ofReal_ne_zero.mpr ha.ne')]
 simp only [NNReal.rpow_one, NNReal.smul_def, smul_eq_mul]
 congr 1
 apply NNReal.eq
 simp only [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
   Real.coe_toNNReal a ha.le]
theorem circleNormalizedPolynomial_critical (p : ℂ[X]) (β ζ : ℂ) (a : ℝ) (ha : a ≠ 0) :
   IsCriticalPoint (circleNormalizedPolynomial p β a) ζ ↔
     IsCriticalPoint p ((a : ℂ)⁻¹ * ζ) := by
 have he : IsCriticalPoint (circleNormalizedPolynomial p β a) ζ ↔
     IsCriticalPoint (ap p (a : ℂ)⁻¹ 0) ζ := by
   simp only [circleNormalizedPolynomial, IsCriticalPoint, derivative_sub,
     derivative_C, sub_zero]
 rw [he, cS p _ _ _
   (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha)), add_zero]
def aO (n : ℕ) (β : ℂ) : ℝ :=
 (1 - ‖β‖ ^ 2) ^ ((n : ℝ)⁻¹)
theorem dY (n : ℕ) (hn : 0 < n) (β : ℂ) (hβ : ‖β‖ < 1) :
   0 < aO n β /\
     aO n β ^ n = 1 - ‖β‖ ^ 2 := by
 have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
 exact ⟨Real.rpow_pos_of_pos ht _, Real.rpow_inv_natCast_pow ht.le hn.ne'⟩
theorem eA
   (p : ℂ[X]) (hn : 0 < p.natDegree) (β : ℂ) (hβ : ‖β‖ < 1)
   (hc : ∀ ζ, IsCriticalPoint p ζ -> p.eval ζ ∈ mobius β '' sphere (0 : ℂ) 1) :
   ∀ ζ, IsCriticalPoint
     (circleNormalizedPolynomial p β (aO p.natDegree β)) ζ ->
     ‖(circleNormalizedPolynomial p β (aO p.natDegree β)).eval ζ‖ = 1 := by
 obtain ⟨ha, lL⟩ := dY p.natDegree hn β hβ
 intro ζ hζ
 have hz := (circleNormalizedPolynomial_critical p β ζ _ ha.ne').mp hζ
 have H := (bm β _ hβ).mp (hc _ hz)
 rw [circleNormalizedPolynomial_eval]
 have mA : (aO p.natDegree β : ℂ) ^ p.natDegree =
     ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast lL
 rw [mA]
 exact H
end EHP
end
open Polynomial Complex Metric Set MeasureTheory Filter Erdos114
open scoped Topology ENNReal NNReal ComplexConjugate
theorem cn : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
 classical
 intro n hn q hq hd hcv
 have hn2 : 2 ≤ n := by omega
 let c : ℂ := -q.nextCoeff / q.natDegree
 let p := q.comp (X + C c)
 have hp : p.Monic := EHP.monic_comp_translate q hq c
 have hpd : p.natDegree = n := (EHP.natDegree_comp_translate q c).trans hd
 have hpc : EHP.IsCentered p := by
   unfold EHP.IsCentered
   rw [← nextCoeff_of_natDegree_pos (by omega)]
   dsimp only [p]
   rw [EHP.nextCoeff_comp_translate q hq c]
   dsimp only [c]
   field_simp [show (q.natDegree : ℂ) ≠ 0 by exact_mod_cast (show q.natDegree ≠ 0 by omega)]
   <;> ring
 have iz (z : ℂ) : p.eval z = q.eval (z + c) := by simp [p, eval_comp]
 have gf (z : ℂ) : p.derivative.IsRoot z ↔ q.derivative.IsRoot (z + c) := by
   simp [p, derivative_comp, IsRoot, eval_comp]
 have nX (z : ℂ) (hz : EHP.IsCriticalPoint p z) : ‖p.eval z‖ = 1 := by
   rw [iz]
   exact hcv _ ((gf z).mp hz)
 obtain ⟨G,hG0,hG,aQ⟩ := EHP.exists_global_mobius_polynomial_flow n hn2 p hp hpd hpc
   (fun z hz => (nX z hz).le)
 have na (z : ℂ) (hz : EHP.IsCriticalPoint (G 0) z) : ‖(G 0).eval z‖ = 1 := by
   rw [hG0] at hz ⊢
   exact nX z hz
 let ξ : ℝ -> ℂ := fun t => cexp ((t : ℂ) * I)
 have hξ (t : ℝ) : ‖ξ t‖ = 1 := by simp [ξ, Complex.norm_exp, Complex.mul_re]
 have ch : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
 have nM (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) (z : ℂ)
     (hz : z ∈ (G 0).derivative.roots) : 1 - β * (G 0).eval z ≠ 0 :=
   EHP.mobius_denominator_ne_zero (by simpa using hb) (na z ((mem_roots
     (derivative_ne_zero.mpr (by rw [(hG 0 ch).2.1]; omega))).mp hz)).le
 have eb (t : ℝ) (ht : ∀ z, q.derivative.IsRoot z -> ξ t * q.eval z ≠ 1) :
     ∀ z, EHP.IsCriticalPoint (G 0) z -> 1 - ξ t * (G 0).eval z ≠ 0 := by
   intro z hz
   rw [hG0] at hz ⊢
   rw [iz]
   exact sub_ne_zero.mpr (Ne.symm (ht _ ((gf z).mp hz)))
 have hex (t : ℝ) : ∃ f : ℂ[X],
     (∀ z, q.derivative.IsRoot z -> ξ t * q.eval z ≠ 1) ->
     f.Monic /\ f.natDegree = n /\
     Tendsto (fun β => Polynomial.toFn n (G β)) (𝓝[ball (0 : ℂ) 1] (ξ t))
       (𝓝 (Polynomial.toFn n f)) := by
   by_cases ht : ∀ z, q.derivative.IsRoot z -> ξ t * q.eval z ≠ 1
   · obtain ⟨f,hf,hfd,_,hl⟩ := EHP.exists_mobius_boundary_polynomial n hn2 G hG aQ
       (fun z hz => (na z hz).le) (ξ t) (hξ t) (eb t ht)
     exact ⟨f,fun _ => ⟨hf,hfd,hl⟩⟩
   · exact ⟨0,fun H => (ht H).elim⟩
 choose F hF using hex
 let β : ℝ -> ℝ -> ℂ := fun r t => (r : ℂ) * ξ t
 let a : ℝ -> ℝ := fun r => (1-r^2) ^ (1 / (n : ℝ))
 let P : ℝ -> ℝ -> ℂ[X] := fun r t =>
   EHP.circleNormalizedPolynomial (G (β r t)) (β r t) (a r)
 have hβnorm (r t : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : ‖β r t‖ = r := by
   simp [β, hξ t, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
 have hβ (r t : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : β r t ∈ ball (0 : ℂ) 1 := by
   simpa [mem_ball, dist_zero_right, hβnorm r t hr] using hr.2
 have ha (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < a r :=
   Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _
 have lL (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : a r ^ n = 1 - r ^ 2 := by
   dsimp only [a]
   rw [one_div]
   exact Real.rpow_inv_natCast_pow (by nlinarith [hr.1, hr.2]) (by omega)
 have nt (r t : ℝ) : star (β r t) = (r : ℂ) * cexp (-(t : ℂ) * I) := by
   simp only [β, ξ, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
     map_mul, Complex.conj_I, mul_neg, neg_mul]
   ring
 refine ⟨c,G,F,P,hG0,fun b hb => ⟨(hG b hb).1,(hG b hb).2.1,by
   simpa only [EHP.IsCentered,(hG b hb).2.1] using (hG b hb).2.2⟩,aQ,?_,?_,?_⟩
 · intro t ht
   obtain ⟨hf,hfd,hl⟩ := hF t ht
   refine ⟨hf,hfd,?_,?_⟩
   · intro z hz
     let w := z-c
     have hw : EHP.IsCriticalPoint (G 0) w := by
       rw [hG0]
       apply (gf w).mpr
       simpa [w] using hz
     have he : (G 0).eval w = q.eval z := by
       rw [hG0,iz]; simp [w]
     have H := EHP.boundary_critical_resultant n hn2 G hG aQ (fun z hz => (na z hz).le)
       (ξ t) (hξ t) (eb t ht) (F t) hf hfd hl (EHP.mobius (ξ t) ((G 0).eval w))
     have ll : w ∈ (G 0).derivative.roots :=
       (mem_roots (derivative_ne_zero.mpr (by rw [(hG 0 ch).2.1]; omega))).mpr hw
     have mP : ((G 0).derivative.roots.map (fun z =>
         EHP.mobius (ξ t) ((G 0).eval z) - EHP.mobius (ξ t) ((G 0).eval w))).prod = 0 :=
       Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨w,ll,sub_self _⟩)
     rw [mP,EHP.criticalResultant_eq_product n (by omega) (F t) hf hfd] at H
     obtain ⟨y,hy,mi⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H)
     exact ⟨y,(mem_roots (derivative_ne_zero.mpr (by omega))).mp hy,by
       simpa [EHP.mobius,he,ξ] using sub_eq_zero.mp mi⟩
   · intro k
     have gP : Tendsto (fun b => (G b).coeff k) (𝓝[ball (0 : ℂ) 1] (ξ t))
         (𝓝 ((F t).coeff k)) := by
       have H := ((EHP.continuous_monicFromCoefficients_coeff n k).tendsto
         (Polynomial.toFn n (F t))).comp hl
       rw [EHP.monicFromCoefficients_toFn_of_degree (F t) n hf hfd] at H
       apply H.congr'
       filter_upwards [self_mem_nhdsWithin] with b hb
       simp only [Function.comp_apply, EHP.monicFromCoefficients_toFn_of_degree (G b) n
         (hG b hb).1 (hG b hb).2.1]
     have hbT : Tendsto (fun r => β r t) (𝓝[Iio (1 : ℝ)] 1)
         (𝓝[ball (0 : ℂ) 1] (ξ t)) := by
       apply tendsto_nhdsWithin_iff.mpr
       refine ⟨?_,?_⟩
       · have hc : Continuous (fun r : ℝ => (r : ℂ) * ξ t) := Complex.continuous_ofReal.mul continuous_const
         simpa only [β, Complex.ofReal_one, one_mul] using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
       · filter_upwards [self_mem_nhdsWithin,
           (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with r hr hr0
         exact hβ r t ⟨hr0,hr⟩
     apply (gP.comp hbT).congr'
     filter_upwards [self_mem_nhdsWithin,
       (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with r hr hr0
     have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨hr0,hr⟩
     have hac : (a r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha r hr').ne'
     have no : (a r : ℂ)^n = (1 - r^2 : ℂ) := by exact_mod_cast lL r hr'
     have lx : C ((1-r^2 : ℂ)⁻¹) *
         ((P r t).comp (C (a r : ℂ) * X) + C (r * cexp (-(t : ℂ) * I))) = G (β r t) := by
       apply Polynomial.funext
       intro z
       simp only [eval_mul,Polynomial.eval_C,eval_add,eval_comp,Polynomial.eval_X,P,EHP.circleNormalizedPolynomial_eval]
       rw [(hG _ (hβ r t hr')).2.1,no,nt r t,←mul_assoc,inv_mul_cancel₀ hac,one_mul,sub_add_cancel]
       rw [←mul_assoc,inv_mul_cancel₀ (by rw [←no]; exact pow_ne_zero _ hac),one_mul]
     simpa only [Function.comp_apply,a,lx]
 · intro r hr t
   have hb := hβ r t hr
   have hab := (ha r hr).ne'
   refine ⟨EHP.circleNormalizedPolynomial_monic (G (β r t)) (hG _ hb).1 (by rw [(hG _ hb).2.1]; omega) _ _ hab,
     (EHP.circleNormalizedPolynomial_natDegree _ _ _ hab).trans (hG _ hb).2.1,?_⟩
   intro y hy
   have hy' := (EHP.circleNormalizedPolynomial_critical (G (β r t)) (β r t) y _ hab).mp hy
   obtain ⟨z,hz,he⟩ := EHP.critical_value_of_mobius_flow n hn2 G (ball (0 : ℂ) 1)
     isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected ch
     (fun b hb => ⟨(hG b hb).1,(hG b hb).2.1⟩) (hG 0 ch).2.2 aQ nM _ hb _ hy'
   have hz' : q.derivative.IsRoot (z+c) := (gf z).mp (by simpa only [hG0, EHP.IsCriticalPoint, IsRoot] using hz)
   have he' : (G 0).eval z = q.eval (z+c) := by rw [hG0,iz]
   refine ⟨z+c,hz',?_⟩
   change (EHP.circleNormalizedPolynomial (G (β r t)) (β r t) (a r)).eval y = _
   rw [EHP.circleNormalizedPolynomial_eval,(hG _ hb).2.1,he,he',nt]
   have no : (a r : ℂ)^n = (1 - r^2 : ℂ) := by exact_mod_cast lL r hr
   rw [no]
   have nL : 1 - β r t * q.eval (z+c) ≠ 0 :=
     EHP.mobius_denominator_ne_zero (by simpa using hb) (hcv _ hz').le
   have nI : ξ t * cexp (-(t : ℂ)*I) = 1 := by
     dsimp only [ξ]
     rw [←Complex.exp_add]
     simp
   dsimp only [EHP.mobius]
   simp only [β,ξ] at nL ⊢
   have nI' : cexp ((t : ℂ)*I) * cexp (-(t : ℂ)*I) = 1 := nI
   apply (eq_div_iff nL).mpr
   rw [sub_mul, mul_assoc, div_mul_cancel₀ _ nL]
   linear_combination (r : ℂ)^2 * q.eval (z+c) * (nI'-1)
 · intro r hr t
   dsimp only
   have hb := hβ r t hr
   have H := EHP.circleNormalizedPolynomial_length (G (β r t)) (β r t)
     (by simpa using hb) (a r) (ha r hr)
     (by rw [(hG _ hb).2.1,lL r hr,hβnorm r t hr])
   change (1-r^2)^(-(1/(n:ℝ))) * (EHP.length (P r t)).toReal = _
   rw [show EHP.length (P r t) = _ from H,ENNReal.toReal_mul,ENNReal.toReal_ofReal (ha r hr).le]
   rw [←mul_assoc,Real.rpow_neg (by nlinarith [hr.1,hr.2] : 0 ≤ 1-r^2)]
   change (a r)⁻¹ * a r * _ = _
   rw [inv_mul_cancel₀ (ha r hr).ne',one_mul]
   rfl
end
end
end
end
end
end
end
end OMACombCase1
namespace OMACombCase2
noncomputable section
section CircleIntegralBackport
open MeasureTheory Metric Set Filter
open scoped Real Topology Interval NNReal
variable {𝕜 E : Type*} [RCLike 𝕜]
 [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℂ E] [SMulCommClass 𝕜 ℂ E]
 {c : ℂ} {R : ℝ} {bound : ℂ -> ℝ}
theorem dx {f : ℂ -> E}
   (hf : AEStronglyMeasurable (f <| circleMap c R ·) (volume.restrict (Ι 0 (2 * π)))) :
   AEStronglyMeasurable (fun θ : ℝ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
     (volume.restrict (Ι 0 (2 * π))) := by
 have : Continuous (deriv (circleMap c R) ·) := by simp only [deriv_circleMap]; fun_prop
 exact this.aestronglyMeasurable.smul hf
theorem js {v : E} {θ b : ℝ} (h : ‖v‖ ≤ b) :
   ‖deriv (circleMap c R) θ • v‖ ≤ |R| * b := by
 grw [norm_smul_le, h]; simp
theorem ef
   {F : 𝕜 -> ℂ -> E} {F' : 𝕜 -> ℂ -> E} {x₀ : 𝕜} {s : Set 𝕜} (hs : s ∈ 𝓝 x₀)
   (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun θ : ℝ ↦ F x (circleMap c R θ))
     (volume.restrict (Ι 0 (2 * π))))
   (hF_int : CircleIntegrable (F x₀) c R)
   (hF'_meas : AEStronglyMeasurable (fun θ : ℝ ↦ F' x₀ (circleMap c R θ))
     (volume.restrict (Ι 0 (2 * π))))
   (h_bound : ∀ z ∈ sphere c |R|, ∀ x ∈ s, ‖F' x z‖ ≤ bound z)
   (bound_integrable : CircleIntegrable bound c R)
   (h_diff : ∀ z ∈ sphere c |R|, ∀ x ∈ s, HasDerivAt (fun x ↦ F x z) (F' x z) x) :
   CircleIntegrable (F' x₀) c R /\
     HasDerivAt (fun x ↦ ∮ z in C(c, R), F x z) (∮ z in C(c, R), F' x₀ z) x₀ := by
 rw [circleIntegrable_iff]
 exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (bound := fun θ ↦ |R| * bound (circleMap c R θ)) hs
   (hF_meas.mono fun _ hx ↦ dx hx)
   ((circleIntegrable_iff R).mp hF_int) (dx hF'_meas)
   (.of_forall fun θ _ x hx ↦
     js (h_bound _ (circleMap_mem_sphere' c R θ) x hx))
   (bound_integrable.const_mul _)
   (.of_forall fun θ _ x hx ↦ (h_diff _ (circleMap_mem_sphere' c R θ) x hx).const_smul _)
end CircleIntegralBackport
section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHP
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)
def kx (n : ℕ) : ℂ[X] := X ^ n - 1
def bi (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v
@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
   z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl
end EHP
end
section
open Polynomial
open MeasureTheory
namespace EHP
def dl (p : ℂ[X]) : ℝ[X] :=
 Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
   (dl p).coeff j = (p.coeff j).im := rfl
theorem fT (p : ℂ[X]) :
   (dl p).natDegree ≤ p.natDegree := by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 simp [coeff_eq_zero_of_natDegree_lt hj]
theorem jU (p : ℂ[X]) (x : ℝ) :
   (dl p).eval x = (p.eval (x : ℂ)).im := by
 rw [eval_eq_sum_range' ((fT p).trans_lt (Nat.lt_succ_self _)),
   eval_eq_sum_range]
 simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
   Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
end EHP
end
section
open Polynomial
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
def aM (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}
theorem es (p : ℂ[X]) (hp : p ≠ 0) (hn : 0 < p.natDegree)
   (gf : ∀ ζ : ℂ, p.derivative.IsRoot ζ -> p.IsRoot ζ) :
   p.derivative.roots + p.roots.dedup = p.roots := by
 classical
 have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
 apply Multiset.ext.mpr
 intro ζ
 by_cases hζ : ζ ∈ p.roots
 · have hr : p.IsRoot ζ := (mem_roots hp).mp hζ
   rw [Multiset.count_add, count_roots, Multiset.count_dedup,
     if_pos hζ, count_roots, derivative_rootMultiplicity_of_root hr]
   have hm : 0 < p.rootMultiplicity ζ := by
     rw [← count_roots]
     exact Multiset.count_pos.mpr hζ
   omega
 · have hζ' : ζ ∉ p.derivative.roots := by
     intro h
     exact hζ ((mem_roots hp).mpr (gf ζ ((mem_roots hp').mp h)))
   simp [hζ, hζ']
theorem cQ (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree)
   (gf : ∀ ζ : ℂ, p.derivative.IsRoot ζ -> p.IsRoot ζ) :
   ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
 classical
 have lg := es p hp.ne_zero hn gf
 have lj := congrArg Multiset.card lg
 rw [Multiset.card_add,
   ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
   ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
   natDegree_derivative] at lj
 have nA : p.roots.dedup.card = 1 := by omega
 obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp nA
 have lm : p.roots = Multiset.replicate p.roots.card z₀ := by
   apply Multiset.eq_replicate_card.mpr
   intro z hz
   have hd : z ∈ p.roots.dedup := Multiset.mem_dedup.mpr hz
   rw [hz₀] at hd
   exact Multiset.mem_singleton.mp hd
 refine ⟨z₀, ?_⟩
 calc
   p = (p.roots.map fun z => X - C z).prod :=
     (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
   _ = (X - C z₀) ^ p.roots.card := by rw [lm]; simp
   _ = (X - C z₀) ^ p.natDegree := by
     rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
theorem fz (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ -> p.eval ζ = v) :
   ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
 have hq : (p - C v).Monic := by
   exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
 have hnq : 0 < (p - C v).natDegree := by simpa using hn
 have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ -> (p - C v).IsRoot ζ := by
   intro ζ hζ
   have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
   simp [IsRoot.def, hv ζ hpc]
 obtain ⟨z₀, hz₀⟩ := cQ (p - C v) hq hnq hc
 refine ⟨z₀, ?_⟩
 simpa using (sub_eq_iff_eq_add.mp hz₀)
end EHP
end
section
open Polynomial
namespace EHP
theorem dH (p : ℂ[X]) (hn : 0 < p.natDegree) :
   (aM p).Finite := by
 apply Set.Finite.image
 simpa [IsCriticalPoint, IsRoot] using
   finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : p.derivative ≠ 0)
theorem bE (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
   p - C w ≠ 0 := by
 apply ne_zero_of_natDegree_gt (n := 0)
 simpa only [natDegree_sub_C] using hn
theorem jI (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
   Set.Finite {z : ℂ | p.eval z = w} := by
 simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot (bE p hn w)
end EHP
end
section
open Polynomial
open scoped MeasureTheory
namespace EHP
theorem kI (p : ℂ[X]) (u a : ℂ) :
   lemniscate (p.comp (C u * X + C a)) =
     (fun z : ℂ => u * z + a) ⁻¹' lemniscate p := by
 ext z
 simp [lemniscate, Polynomial.eval_comp]
theorem jT (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
   length (p.comp (C u * X + C a)) = length p := by
 have hu₀ : u ≠ 0 := by
   intro h
   simp [h] at hu
 have hi : Isometry (fun z : ℂ => u * z + a) := by
   apply isometry_iff_dist_eq.mpr
   intro z w
   simp only [dist_eq_norm]
   calc
     ‖u * z + a - (u * w + a)‖ = ‖u * (z - w)‖ := by congr 1; ring
     _ = ‖z - w‖ := by rw [norm_mul, hu, one_mul]
 have hs : Function.Surjective (fun z : ℂ => u * z + a) := by
   intro w
   refine ⟨(w - a) / u, ?_⟩
   field_simp
   ring
 unfold length
 rw [kI, hi.hausdorffMeasure_preimage (Or.inr hs)]
 simp [hs.range_eq]
theorem kP (p : ℂ[X]) (a : ℂ) :
   length (p.comp (X + C a)) = length p := by
 simpa using jT p (u := 1) (by simp) a
theorem ld (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
   lemniscate (C v * p) = lemniscate p := by
 ext z
 simp [lemniscate, hv]
theorem ly (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
   length (C v * p) = length p := by
 unfold length
 rw [ld p hv]
theorem gd (n : ℕ) (hn : 0 < n) (z₀ v : ℂ)
   (hv : ‖v‖ = 1) :
   length (bi n z₀ v) = length (kx n) := by
 obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v hn
 have hun : ‖u‖ ^ n = 1 := by
   rw [← norm_pow, hu, hv]
 have hu₁ : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp hun
 have lx : (bi n z₀ v).comp (C u * X + C z₀) =
     C v * kx n := by
   simp only [bi, sub_comp, pow_comp, X_comp, C_comp,
     add_sub_cancel_right, mul_pow, ← map_pow, hu, kx]
   ring
 calc
   length (bi n z₀ v) =
       length ((bi n z₀ v).comp (C u * X + C z₀)) :=
     (jT _ hu₁ _).symm
   _ = length (C v * kx n) := by rw [lx]
   _ = length (kx n) := ly _ hv
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem cH (p : ℂ[X]) :
   lemniscate p = p.eval ⁻¹' Metric.sphere (0 : ℂ) 1 := by
 ext z
 simp [lemniscate]
theorem ba (p : ℂ[X]) : IsClosed (lemniscate p) := by
 rw [cH]
 exact Metric.isClosed_sphere.preimage p.continuous
theorem isCompact_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
   IsCompact (lemniscate p) := by
 rw [cH]
 exact (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
   (isCompact_sphere 0 1)
theorem dJ :
   μH[1] (Metric.sphere (0 : ℂ) 1) ≤ ENNReal.ofReal (2 * Real.pi) := by
 have h := (lipschitzWith_circleMap (0 : ℂ) 1).hausdorffMeasure_image_le
   (d := 1) (by positivity) (Set.Ioc (-Real.pi) Real.pi)
 have hf : circleMap (0 : ℂ) 1 = fun θ : ℝ => Complex.exp (θ * Complex.I) := by
   funext θ
   simp [circleMap]
 rw [hf, Complex.image_exp_Ioc_eq_sphere] at h
 simpa [hausdorffMeasure_real, Real.volume_Ioc, sub_neg_eq_add, two_mul] using h
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem cV
   (f : ℂ -> ℂ) (a d : ℂ) (hf : HasStrictDerivAt f d a) (hd : d ≠ 0)
   (S : Set ℂ) (hS : μH[1] S < ⊤) :
   (μH[1] : Measure ℂ).FiniteAtFilter (𝓝[f ⁻¹' S] a) := by
 let g := hf.localInverse f d a hd
 have hg : HasStrictDerivAt g d⁻¹ (f a) := hf.to_localInverse hd
 obtain ⟨K, V, hV, ks⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
 refine ⟨g '' (V ∩ S), ?_, ?_⟩
 · rw [mem_nhdsWithin_iff_eventually]
   filter_upwards [hf.eventually_left_inverse hd, hf.hasDerivAt.continuousAt.preimage_mem_nhds hV]
     with z hz hzV
   intro hzS
   exact ⟨f z, ⟨hzV, hzS⟩, hz⟩
 · have lI := (ks.mono (show V ∩ S ⊆ V from Set.inter_subset_left)).hausdorffMeasure_image_le
     (d := 1) (by norm_num)
   apply lI.trans_lt
   rw [ENNReal.rpow_one]
   exact ENNReal.mul_lt_top (by simp) ((measure_mono Set.inter_subset_right).trans_lt hS)
end EHP
end
section
open Polynomial Topology Filter
open scoped Topology
namespace EHP
theorem fP (p : ℂ[X]) :
   IsLocalHomeomorphOn p.eval (p.eval ⁻¹' (aM p)ᶜ) := by
 intro z hz
 have hd : p.derivative.eval z ≠ 0 := by
   intro ch
   exact hz ⟨z, ch, rfl⟩
 let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
 exact ⟨hf.toOpenPartialHomeomorph p.eval, hf.mem_toOpenPartialHomeomorph_source, rfl⟩
theorem et (p : ℂ[X]) (hn : 0 < p.natDegree) :
   IsCoveringMapOn p.eval (aM p)ᶜ := by
 have nm := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isClosedMap
 apply nm.isCoveringMapOn_of_isLocalHomeomorphOn
 · intro w hw
   change Set.Finite {z : ℂ | p.eval z = w}
   exact jI p hn w
 · exact fP p
end EHP
end
section
open Polynomial
namespace EHP
theorem jf (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
   ∃ (m : ℕ) (φ : ℂ -> ℂ) (b : ℂ),
     0 < m /\ b ≠ 0 /\ φ ζ = 0 /\ HasStrictDerivAt φ b ζ /\
     ∀ z, p.eval z = φ z ^ m + p.eval ζ := by
 classical
 let q : ℂ[X] := p - C (p.eval ζ)
 have hq : q ≠ 0 := by
   intro hq
   have hp : p = C (p.eval ζ) := sub_eq_zero.mp hq
   have eC := congrArg Polynomial.natDegree hp
   rw [natDegree_C] at eC
   omega
 let m : ℕ := q.rootMultiplicity ζ
 have hm : 0 < m := (rootMultiplicity_pos hq).mpr (by simp [IsRoot, q])
 obtain ⟨g, hg, hgn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq ζ
 have hgv : g.eval ζ ≠ 0 := by
   intro hz
   exact hgn (dvd_iff_isRoot.mpr hz)
 obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (g.eval ζ) hm
 have oz : b ≠ 0 := by
   intro h
   simp [h, hm.ne'] at hb
   exact hgv hb.symm
 let φ : ℂ -> ℂ := fun z => (z - ζ) * b * ((g.eval z / g.eval ζ) ^ ((m : ℂ)⁻¹))
 have iw := ((g.hasStrictDerivAt ζ).div_const (g.eval ζ)).cpow_const
   (c := (m : ℂ)⁻¹) (by simp [hgv, Complex.slitPlane])
 have nj : HasStrictDerivAt (fun z : ℂ => z - ζ) 1 ζ := by
   simpa using! (hasStrictDerivAt_id ζ).sub (hasStrictDerivAt_const ζ ζ)
 have hd : HasStrictDerivAt φ b ζ := by
   convert (nj.mul_const b).mul iw using 1
   all_goals try with_reducible_and_instances rfl
   all_goals first | rfl | simp [hgv]
 refine ⟨m, φ, b, hm, oz, by simp [φ], hd, ?_⟩
 intro z
 have he := congrArg (fun r : ℂ[X] => r.eval z) hg
 simp only [q, eval_sub, Polynomial.eval_C, eval_mul, eval_pow, Polynomial.eval_X] at he
 have hp : φ z ^ m = (z - ζ) ^ m * g.eval z := by
   dsimp [φ]
   rw [mul_pow, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne', hb]
   field_simp [hgv]
 rw [hp]
 exact sub_eq_iff_eq_add.mp he
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem cO
   (f : ℂ -> ℂ) (S : Set ℂ) (hcompact : IsCompact S)
   (bY : μH[1] S < ⊤)
   (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
   μH[1] (f '' S) < ⊤ := by
 have ix : LocallyLipschitzOn S f := by
   intro z hz
   obtain ⟨d, hd⟩ := hf z hz
   obtain ⟨K, V, hV, ks⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
   exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, ks⟩
 obtain ⟨K, hK⟩ := ix.exists_lipschitzOnWith_of_compact hcompact
 apply (hK.hausdorffMeasure_image_le (d := 1) (by norm_num)).trans_lt
 rw [ENNReal.rpow_one]
 exact ENNReal.mul_lt_top (by simp) bY
theorem kN (s : ℝ) (hs : 0 ≤ s) :
   (s : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt s : ℂ) := by
 rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hs]
 norm_num
def iR (m : ℕ) (σ z : ℂ) : ℂ :=
 -(z ^ m) / 2 + σ * (1 - z ^ (2 * m) / 4) ^ (2⁻¹ : ℂ)
def fc (m : ℕ) (σ z : ℂ) : ℂ :=
 z * iR m σ z ^ ((m : ℂ)⁻¹)
theorem jp (m : ℕ) (σ : ℂ) (r : ℝ)
   (hr : r ∈ Set.Icc (0 : ℝ) 1) :
   iR m σ r = -(r : ℂ) ^ m / 2 +
     σ * (Real.sqrt (1 - r ^ (2 * m) / 4) : ℂ) := by
 have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
 have hs : 0 ≤ 1 - r ^ (2 * m) / 4 := by linarith
 unfold iR
 rw [show (1 - (r : ℂ) ^ (2 * m) / 4) =
   ((1 - r ^ (2 * m) / 4 : ℝ) : ℂ) by push_cast; rfl,
   kN _ hs]
theorem km (m : ℕ) (σ : ℂ)
   (hσ : σ = Complex.I \/ σ = -Complex.I) (r : ℝ)
   (hr : r ∈ Set.Icc (0 : ℝ) 1) :
   iR m σ r ∈ Complex.slitPlane := by
 have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
 have hs : 0 < Real.sqrt (1 - r ^ (2 * m) / 4) :=
   Real.sqrt_pos.mpr (by linarith)
 rw [jp m σ r hr, Complex.mem_slitPlane_iff]
 right
 rcases hσ with rfl | rfl <;> simpa [← Complex.ofReal_pow] using hs.ne'
theorem jR (m : ℕ) (σ : ℂ)
   (hσ : σ = Complex.I \/ σ = -Complex.I) (r : ℝ)
   (hr : r ∈ Set.Icc (0 : ℝ) 1) :
   ∃ d, HasStrictDerivAt (fc m σ) d (r : ℂ) := by
 have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
 have jV : (1 - (r : ℂ) ^ (2 * m) / 4) ∈ Complex.slitPlane := by
   left
   simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
     ← Complex.ofReal_pow, Complex.ofReal_re]
   linarith
 have fJ := (hasStrictDerivAt_id (r : ℂ)).pow (2 * m)
 have iw := (fJ.div_const (4 : ℂ)).const_sub (1 : ℂ)
 have iw' := iw.cpow_const (c := (2⁻¹ : ℂ)) jV
 have hb := (((hasStrictDerivAt_id (r : ℂ)).pow m).neg.div_const (2 : ℂ)).add
   (iw'.const_mul σ)
 have hb' : ∃ d, HasStrictDerivAt (iR m σ) d (r : ℂ) := by
   exact ⟨_, hb⟩
 obtain ⟨d, hd⟩ := hb'
 have ha := hd.cpow_const (c := ((m : ℂ)⁻¹)) (km m σ hσ r hr)
 exact ⟨_, (hasStrictDerivAt_id (r : ℂ)).mul ha⟩
theorem ij (m : ℕ) (σ : ℂ)
   (hσ : σ = Complex.I \/ σ = -Complex.I) :
   μH[1] ((fc m σ) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) < ⊤ := by
 apply cO
 · exact isCompact_Icc.image Complex.continuous_ofReal
 · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
   simp [hausdorffMeasure_real, Real.volume_Icc]
 · rintro z ⟨r, hr, rfl⟩
   exact jR m σ hσ r hr
theorem iK (m : ℕ) (hm : 0 < m) (z : ℂ)
   (hz : ‖z ^ m + 1‖ = 1) (hzbound : ‖z‖ ≤ 1) :
   ∃ σ u : ℂ, (σ = Complex.I \/ σ = -Complex.I) /\ u ^ m = 1 /\
     z = u * fc m σ (‖z‖ : ℂ) := by
 let r : ℝ := ‖z‖
 have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hzbound⟩
 have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
 have hsq : (Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 =
     1 - r ^ (2 * m) / 4 := Real.sq_sqrt (by linarith)
 have ci := Complex.normSq_eq_norm_sq (z ^ m)
 have fE := Complex.normSq_eq_norm_sq (z ^ m + 1)
 rw [hz] at fE
 simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
   Complex.one_re, Complex.one_im] at fE ci
 rw [norm_pow] at ci
 change (z ^ m).re * (z ^ m).re + (z ^ m).im * (z ^ m).im = (r ^ m) ^ 2 at ci
 have hre : (z ^ m).re = -(r ^ m) ^ 2 / 2 := by nlinarith
 have fJ : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
 have him : (z ^ m).im ^ 2 =
     (r ^ m * Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 := by
   rw [mul_pow, hsq, fJ]
   rw [hre] at ci
   nlinarith
 obtain ⟨σ, hσ, kD⟩ : ∃ σ : ℂ, (σ = Complex.I \/ σ = -Complex.I) /\
     z ^ m = (r : ℂ) ^ m * iR m σ r := by
   rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with him | him
   · refine ⟨Complex.I, Or.inl rfl, ?_⟩
     rw [jp m Complex.I r hr]
     apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
     ring
   · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
     rw [jp m (-Complex.I) r hr]
     apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
     ring
 have ha : (fc m σ r) ^ m = z ^ m := by
   rw [fc, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne']
   exact kD.symm
 by_cases hz0 : z = 0
 · refine ⟨σ, 1, hσ, by simp, ?_⟩
   simp [hz0, fc]
 · have oA : fc m σ r ≠ 0 := by
     intro h
     rw [h, zero_pow hm.ne'] at ha
     exact pow_ne_zero _ hz0 ha.symm
   refine ⟨σ, z / fc m σ r, hσ, ?_, ?_⟩
   · rw [div_pow, ha, div_self (pow_ne_zero _ hz0)]
   · exact (div_mul_cancel₀ z oA).symm
theorem ic (u : ℂ) (S : Set ℂ)
   (hS : μH[1] S < ⊤) : μH[1] ((fun z : ℂ => u * z) '' S) < ⊤ := by
 have ks : LipschitzWith ‖u‖₊ (fun z : ℂ => u * z) := by
   apply LipschitzWith.of_dist_le_mul
   intro x y
   simp [dist_eq_norm, ← mul_sub]
 apply (ks.hausdorffMeasure_image_le (d := 1) (by norm_num) S).trans_lt
 rw [ENNReal.rpow_one]
 exact ENNReal.mul_lt_top (by simp) hS
theorem iT (m : ℕ) (hm : 0 < m) :
   μH[1] {z : ℂ | ‖z‖ ≤ 1 /\ ‖z ^ m + 1‖ = 1} < ⊤ := by
 let A : Set ℂ := (fc m Complex.I '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) ∪
   (fc m (-Complex.I) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1))
 have hA : μH[1] A < ⊤ := measure_union_lt_top
   (ij m Complex.I (Or.inl rfl))
   (ij m (-Complex.I) (Or.inr rfl))
 have lm : Set.Finite {u : ℂ | u ^ m = 1} := by
   have lx : (X ^ m - 1 : ℂ[X]) ≠ 0 := by
     apply ne_zero_of_natDegree_gt (n := 0)
     simpa only [← C_1, natDegree_X_pow_sub_C] using hm
   simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot lx
 have hU : μH[1] (⋃ u ∈ {u : ℂ | u ^ m = 1}, (fun z => u * z) '' A) < ⊤ :=
   measure_biUnion_lt_top lm (fun u _ => ic u A hA)
 apply lt_of_le_of_lt (measure_mono ?_) hU
 rintro z ⟨hzbound, hz⟩
 obtain ⟨σ, u, hσ, hu, heq⟩ := iK m hm z hz hzbound
 refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, ?_⟩⟩
 refine ⟨fc m σ (‖z‖ : ℂ), ?_, heq.symm⟩
 have kr : (‖z‖ : ℂ) ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 :=
   ⟨‖z‖, ⟨norm_nonneg _, hzbound⟩, rfl⟩
 rcases hσ with rfl | rfl
 · exact Or.inl ⟨_, kr, rfl⟩
 · exact Or.inr ⟨_, kr, rfl⟩
theorem jF (m : ℕ) (hm : 0 < m) :
   length (X ^ m + 1 : ℂ[X]) < ⊤ := by
 have hn : 0 < (X ^ m + 1 : ℂ[X]).natDegree := by
   rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, natDegree_X_pow]; exact hm),
     natDegree_X_pow]
   exact hm
 apply (isCompact_lemniscate (X ^ m + 1) hn).measure_lt_top_of_nhdsWithin
 intro z hz
 by_cases hz0 : z = 0
 · subst z
   refine ⟨{z : ℂ | ‖z‖ ≤ 1 /\ ‖z ^ m + 1‖ = 1}, ?_,
     iT m hm⟩
   rw [mem_nhdsWithin_iff_eventually]
   filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hzball
   intro hzcurve
   exact ⟨le_of_lt (by simpa using hzball), by simpa [lemniscate] using hzcurve⟩
 · have bb : (X ^ m + 1 : ℂ[X]).derivative.eval z ≠ 0 := by
     simpa [derivative_pow] using mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
       (pow_ne_zero (m - 1) hz0)
   have h := cV
     (X ^ m + 1 : ℂ[X]).eval z ((X ^ m + 1 : ℂ[X]).derivative.eval z)
     ((X ^ m + 1 : ℂ[X]).hasStrictDerivAt z) bb (Metric.sphere 0 1)
     (dJ.trans_lt ENNReal.ofReal_lt_top)
   rwa [← cH] at h
theorem lc (m : ℕ) (hm : 0 < m) : length (kx m) < ⊤ := by
 have h := gd m hm 0 (-1) (by norm_num)
 have heq : length (X ^ m + 1 : ℂ[X]) = length (kx m) := by
   simpa [bi] using h
 rw [← heq]
 exact jF m hm
theorem jt (m : ℕ) (hm : 0 < m) (v : ℂ) (hv : ‖v‖ = 1) :
   length (X ^ m + C v : ℂ[X]) < ⊤ := by
 have h := gd m hm 0 (-v) (by simpa using hv)
 have heq : length (X ^ m + C v : ℂ[X]) = length (kx m) := by
   simpa [bi] using h
 rw [heq]
 exact lc m hm
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem iX (p : ℂ[X]) (hn : 0 < p.natDegree) : length p < ⊤ := by
 apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
 intro ζ hζ
 obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := jf p hn ζ
 have hv : ‖p.eval ζ‖ = 1 := hζ
 have bY := jt m hm (p.eval ζ) hv
 have heq : φ ⁻¹' lemniscate (X ^ m + C (p.eval ζ)) = lemniscate p := by
   ext z
   simp only [Set.mem_preimage, lemniscate, Set.mem_ofPred_eq, eval_add, eval_pow,
     Polynomial.eval_X, Polynomial.eval_C]
   rw [hnormal z]
 have h := cV φ ζ b hφ hb
   (lemniscate (X ^ m + C (p.eval ζ))) bY
 rwa [heq] at h
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
theorem gQ (f : ℂ -> ℂ) (x d : ℂ)
   (hf : HasStrictDerivAt f d x) (K : ℝ≥0) (hK : ‖d‖₊ < K) :
   ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] (f '' S) ≤ (K : ℝ≥0∞) * μH[1] S := by
 obtain ⟨U, hU, ks⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
   (by simpa using hK)
 refine ⟨U, hU, fun S hS => ?_⟩
 simpa using (ks.mono hS).hausdorffMeasure_image_le (d := 1) (by norm_num)
theorem gR (f : ℂ -> ℂ) (x d : ℂ)
   (hf : HasStrictDerivAt f d x) (hd : d ≠ 0)
   (K : ℝ≥0) (hK : ‖d⁻¹‖₊ < K) :
   ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] S ≤ (K : ℝ≥0∞) * μH[1] (f '' S) := by
 let g := hf.localInverse f d x hd
 have hg : HasStrictDerivAt g d⁻¹ (f x) := hf.to_localInverse hd
 obtain ⟨V, hV, ks⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
   (by simpa using hK)
 let U := {z | g (f z) = z} ∩ f ⁻¹' V
 have hU : U ∈ 𝓝 x := inter_mem (hf.eventually_left_inverse hd)
   (hf.hasDerivAt.continuousAt.preimage_mem_nhds hV)
 refine ⟨U, hU, fun S hS => ?_⟩
 have iy : f '' S ⊆ V := by
   rintro w ⟨z, hz, rfl⟩
   exact (hS hz).2
 have mV : g '' (f '' S) = S := by
   ext z
   constructor
   · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
     have nS : g (f y) = y := (hS hy).1
     rw [nS]
     exact hy
   · intro hz
     exact ⟨f z, ⟨z, hz, rfl⟩, (hS hz).1⟩
 have h := (ks.mono iy).hausdorffMeasure_image_le (d := 1) (by norm_num)
 simpa [mV] using h
end EHP
end
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
def bh (f : ℂ -> ℂ) (S : Set ℂ) : Measure ℂ :=
 Measure.map (fun z : S => (z : ℂ))
   ((μH[1] : Measure ℂ).comap (fun z : S => f z))
theorem bD (f : ℂ -> ℂ) (S : Set ℂ)
   (hS : IsCompact S) (hf : ContinuousOn f S) (bM : Set.InjOn f S)
   (A : Set ℂ) (hA : MeasurableSet A) :
   bh f S A = μH[1] (f '' (A ∩ S)) := by
 let : CompactSpace S := isCompact_iff_compactSpace.mp hS
 have nK : MeasurableEmbedding (fun z : S => f z) :=
   (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp bM)).measurableEmbedding
 unfold bh
 rw [Measure.map_apply measurable_subtype_coe hA, nK.comap_apply]
 congr 1
 ext z
 constructor
 · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
   exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
 · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
   exact ⟨⟨w, hwS⟩, hwA, rfl⟩
theorem kQ (f : ℂ -> ℂ) (S : Set ℂ)
   (hS : IsCompact S) (bM : Set.InjOn f S)
   (K : ℝ≥0) (ks : LipschitzOnWith K f S) :
   bh f S ≤ (K : ℝ≥0∞) • (μH[1] : Measure ℂ).restrict S := by
 apply Measure.le_iff.mpr
 intro A hA
 rw [bD f S hS ks.continuousOn bM A hA,
   Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
 simpa using (ks.mono (show A ∩ S ⊆ S from Set.inter_subset_right)).hausdorffMeasure_image_le
   (d := 1) (by norm_num)
theorem fI (f : ℂ -> ℂ) (S : Set ℂ)
   (hS : IsCompact S) (bM : Set.InjOn f S)
   (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
   bh f S ≪ (μH[1] : Measure ℂ).restrict S := by
 have ix : LocallyLipschitzOn S f := by
   intro z hz
   obtain ⟨d, hd⟩ := hf z hz
   obtain ⟨K, V, hV, ks⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
   exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, ks⟩
 obtain ⟨K, hK⟩ := ix.exists_lipschitzOnWith_of_compact hS
 exact Measure.absolutelyContinuous_of_le_smul (kQ f S hS bM K hK)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem ff (a : ℝ≥0∞) (b : ℝ≥0)
   (h : ∀ K : ℝ≥0, b < K -> a ≤ K) : a ≤ b := by
 apply le_of_forall_gt_imp_ge_of_dense
 intro c hc
 induction c using ENNReal.recTopCoe with
 | top => exact le_top
 | coe K => exact h K (ENNReal.coe_lt_coe.mp hc)
theorem kp (f : ℂ -> ℂ) (S : Set ℂ)
   (hS : IsCompact S) (bY : μH[1] S < ⊤)
   (hf : ContinuousOn f S) (bM : Set.InjOn f S)
   (x d : ℂ) (bb : HasStrictDerivAt f d x) (hd : d ≠ 0)
   (hx : x ∈ ((μH[1] : Measure ℂ).restrict S).support)
   (L : ℝ≥0∞)
   (gP : Tendsto (fun r : ℝ => bh f S (closedBall x r) /
     ((μH[1] : Measure ℂ).restrict S) (closedBall x r)) (𝓝[>] 0) (𝓝 L)) :
   L = (‖d‖₊ : ℝ≥0∞) := by
 let μ := (μH[1] : Measure ℂ).restrict S
 let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr bY.ne
 have lW (r : ℝ) (hr : 0 < r) : μ (closedBall x r) ≠ 0 := by
   exact ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)).ne'
 have nx : L ≤ (‖d‖₊ : ℝ≥0∞) := by
   apply ff
   intro K hK
   obtain ⟨U, hU, aC⟩ := gQ f x d bb K hK
   apply le_of_tendsto gP
   filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
     self_mem_nhdsWithin] with r hrU hrpos
   rw [ENNReal.div_le_iff (lW r hrpos) (measure_ne_top μ _)]
   rw [bD f S hS hf bM _ isClosed_closedBall.measurableSet,
     Measure.restrict_apply isClosed_closedBall.measurableSet]
   exact aC _ (Set.inter_subset_left.trans hrU)
 have kX : L⁻¹ ≤ (‖d⁻¹‖₊ : ℝ≥0∞) := by
   apply ff
   intro K hK
   have hK0 : K ≠ 0 := (lt_of_le_of_lt zero_le hK).ne'
   obtain ⟨U, hU, aC⟩ := gR f x d bb hd K hK
   have mT : (K : ℝ≥0∞)⁻¹ ≤ L := by
     apply ge_of_tendsto gP
     filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
       self_mem_nhdsWithin] with r hrU hrpos
     apply (ENNReal.le_div_iff_mul_le (Or.inl (lW r hrpos))
       (Or.inl (measure_ne_top μ _))).mpr
     apply (ENNReal.inv_mul_le_iff (by exact_mod_cast hK0) (by simp)).mpr
     rw [bD f S hS hf bM _ isClosed_closedBall.measurableSet,
       Measure.restrict_apply isClosed_closedBall.measurableSet]
     exact aC _ (Set.inter_subset_left.trans hrU)
   simpa using ENNReal.inv_le_inv.mpr mT
 have ci : (‖d⁻¹‖₊ : ℝ≥0∞) = (‖d‖₊ : ℝ≥0∞)⁻¹ := by
   rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
 rw [ci] at kX
 exact le_antisymm nx (ENNReal.inv_le_inv.mp kX)
theorem cc
   (f df : ℂ -> ℂ) (S : Set ℂ) (hS : IsCompact S) (bY : μH[1] S < ⊤)
   (bM : Set.InjOn f S)
   (bb : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
   (hdf : ∀ z ∈ S, df z ≠ 0) :
   bh f S =
     ((μH[1] : Measure ℂ).restrict S).withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) := by
 let μ := (μH[1] : Measure ℂ).restrict S
 let ν := bh f S
 let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr bY.ne
 have hf : ContinuousOn f S := fun z hz =>
   (bb z hz).hasDerivAt.continuousAt.continuousWithinAt
 have lY : μH[1] (f '' S) < ⊤ :=
   cO f S hS bY
     (fun z hz => ⟨df z, bb z hz⟩)
 let : IsFiniteMeasure ν := ⟨by
   change bh f S Set.univ < ⊤
   rw [bD f S hS hf bM _ MeasurableSet.univ, Set.univ_inter]
   exact lY⟩
 have hrn : ν.rnDeriv μ =ᵐ[μ] fun z => (‖df z‖₊ : ℝ≥0∞) := by
   filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, μ.support_mem_ae,
     ae_restrict_mem hS.measurableSet] with z hzlim hzsupport hzS
   exact kp f S hS bY hf bM z (df z)
     (bb z hzS) (hdf z hzS) hzsupport _ hzlim
 have oC : ν ≪ μ := fI f S hS bM
   (fun z hz => ⟨df z, bb z hz⟩)
 have lI : μ.withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) = ν :=
   (withDensity_congr_ae hrn.symm).trans (Measure.withDensity_rnDeriv_eq ν μ oC)
 exact lI.symm
theorem dw
   (f df : ℂ -> ℂ) (S : Set ℂ) (hS : IsCompact S) (bY : μH[1] S < ⊤)
   (bM : Set.InjOn f S)
   (bb : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
   (hdf : ∀ z ∈ S, df z ≠ 0) :
   μH[1] (f '' S) = ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
 have hf : ContinuousOn f S := fun z hz =>
   (bb z hz).hasDerivAt.continuousAt.continuousWithinAt
 have kW := congrArg (fun ρ : Measure ℂ => ρ Set.univ)
   (cc f df S hS bY bM bb hdf).symm
 rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at kW
 rw [bD f S hS hf bM _ MeasurableSet.univ, Set.univ_inter] at kW
 exact kW.symm
theorem cJ
   (f df : ℂ -> ℂ) (S : Set ℂ) (hS : IsCompact S) (bY : μH[1] S < ⊤)
   (bM : Set.InjOn f S)
   (bb : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
   (hdf : ∀ z ∈ S, df z ≠ 0) (A : Set ℂ) (hA : MeasurableSet A) :
   μH[1] (f '' (A ∩ S)) =
     ∫⁻ z in A ∩ S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
 have hf : ContinuousOn f S := fun z hz =>
   (bb z hz).hasDerivAt.continuousAt.continuousWithinAt
 have kW := congrArg (fun ρ : Measure ℂ => ρ A)
   (cc f df S hS bY bM bb hdf)
 rw [bD f S hS hf bM A hA, withDensity_apply _ hA,
   Measure.restrict_restrict hA] at kW
 exact kW
theorem ky (p : ℂ[X]) (hn : 0 < p.natDegree)
   (f df : ℂ -> ℂ) (bM : Set.InjOn f (lemniscate p))
   (bb : ∀ z ∈ lemniscate p, HasStrictDerivAt f (df z) z)
   (hdf : ∀ z ∈ lemniscate p, df z ≠ 0) :
   μH[1] (f '' lemniscate p) =
     ∫⁻ z in lemniscate p, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) :=
 dw f df (lemniscate p)
   (isCompact_lemniscate p hn) (iX p hn) bM bb hdf
end EHP
end
section
open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology
namespace EHP
def cT (p : ℂ[X]) (w : ℂ) : ℝ≥0∞ :=
 ∑' z : p.eval ⁻¹' {w}, (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹
section Branches
variable {I : Type*} [TopologicalSpace I] (p : ℂ[X]) (e : Bundle.Trivialization I p.eval)
def aS (i : I) (w : ℂ) : ℂ := e.toOpenPartialHomeomorph.symm (w, i)
theorem cY (i : I) (w : ℂ) (hw : w ∈ e.baseSet) :
   p.eval (aS p e i w) = w := e.proj_symm_apply' hw
theorem jA (i : I) : Set.InjOn (aS p e i) e.baseSet := by
 intro w hw v hv heq
 simpa only [cY p e i w hw, cY p e i v hv]
   using congrArg p.eval heq
theorem iW (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
   (hregular : w ∉ aM p) :
   HasStrictDerivAt (aS p e i)
     (p.derivative.eval (aS p e i w))⁻¹ w := by
 apply (p.hasStrictDerivAt (aS p e i w)).of_local_left_inverse
   (e.continuousAt_symm_prodMk_left hw)
 · intro ch
   exact hregular ⟨aS p e i w, ch, cY p e i w hw⟩
 · filter_upwards [e.open_baseSet.mem_nhds hw] with v hv
   exact cY p e i v hv
theorem iv (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
   (hregular : w ∉ aM p) :
   (p.derivative.eval (aS p e i w))⁻¹ ≠ 0 := by
 apply inv_ne_zero
 intro ch
 exact hregular ⟨aS p e i w, ch, cY p e i w hw⟩
theorem il (S : Set ℂ) (hS : S ⊆ e.baseSet) :
   p.eval ⁻¹' S = ⋃ i : I, aS p e i '' S := by
 ext z
 constructor
 · intro hz
   refine Set.mem_iUnion.mpr ⟨(e z).2, p.eval z, hz, ?_⟩
   exact e.symm_apply_mk_proj (e.mem_source.mpr (hS hz))
 · intro hz
   obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
   simpa only [Set.mem_preimage, cY p e i w (hS hw)] using hw
theorem fZ (S : Set ℂ) (hS : S ⊆ e.baseSet) :
   Pairwise (fun i j : I => Disjoint (aS p e i '' S) (aS p e j '' S)) := by
 intro i j hij
 apply Set.disjoint_left.mpr
 rintro z ⟨w, hw, rfl⟩ ⟨v, hv, heq⟩
 have h := congrArg e heq
 change e (e.toOpenPartialHomeomorph.symm (v, j)) =
   e (e.toOpenPartialHomeomorph.symm (w, i)) at h
 rw [e.apply_symm_apply' (hS hv), e.apply_symm_apply' (hS hw)] at h
 exact hij (congrArg Prod.snd h).symm
theorem fo (w : ℂ) (hw : w ∈ e.baseSet) :
   cT p w =
     ∑' i : I, (‖p.derivative.eval (aS p e i w)‖₊ : ℝ≥0∞)⁻¹ := by
 exact ((e.preimageSingletonHomeomorph hw).toEquiv.symm.tsum_eq
   (fun z : p.eval ⁻¹' {w} => (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹)).symm
end Branches
theorem hO (f : ℂ -> ℂ) (S : Set ℂ)
   (hS : IsCompact S) (hf : ContinuousOn f S) (bM : Set.InjOn f S)
   (A : Set ℂ) (hA : MeasurableSet A) : MeasurableSet (f '' (A ∩ S)) := by
 let : CompactSpace S := isCompact_iff_compactSpace.mp hS
 have nK : MeasurableEmbedding (fun z : S => f z) :=
   (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp bM)).measurableEmbedding
 have iy : (fun z : S => f z) '' (Subtype.val ⁻¹' A) = f '' (A ∩ S) := by
   ext z
   constructor
   · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
     exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
   · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
     exact ⟨⟨w, hwS⟩, hwA, rfl⟩
 rw [← iy]
 exact nK.measurableSet_image' (measurable_subtype_coe hA)
theorem fS {I : Type*} [TopologicalSpace I] [Countable I]
   (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
   (hS : IsCompact S) (bY : μH[1] S < ⊤) (kD : S ⊆ e.baseSet)
   (hregular : S ⊆ (aM p)ᶜ) (A : Set ℂ) (hA : MeasurableSet A) :
   μH[1] (p.eval ⁻¹' (A ∩ S)) =
     ∫⁻ w in A ∩ S, cT p w ∂(μH[1] : Measure ℂ) := by
 have eQ (i : I) : ContinuousOn (aS p e i) S :=
   e.continuousOn_symm_prodMk_left.mono kD
 have nn (i : I) : μH[1] (aS p e i '' (A ∩ S)) =
     ∫⁻ w in A ∩ S, (‖p.derivative.eval (aS p e i w)‖₊ : ℝ≥0∞)⁻¹
       ∂(μH[1] : Measure ℂ) := by
   rw [cJ _
     (fun w => (p.derivative.eval (aS p e i w))⁻¹) S hS bY
     ((jA p e i).mono kD)
     (fun w hw => iW p e i w (kD hw) (hregular hw))
     (fun w hw => iv p e i w (kD hw) (hregular hw)) A hA]
   apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
   intro w hw
   have hd : p.derivative.eval (aS p e i w) ≠ 0 := by
     intro ch
     exact hregular hw.2 ⟨aS p e i w, ch, cY p e i w (kD hw.2)⟩
   dsimp only
   rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
 rw [il p e (A ∩ S) (Set.inter_subset_right.trans kD),
   measure_iUnion (fZ p e (A ∩ S)
     (Set.inter_subset_right.trans kD))
     (fun i => hO _ S hS (eQ i)
       ((jA p e i).mono kD) A hA)]
 simp_rw [nn]
 rw [← lintegral_tsum]
 · apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
   intro w hw
   exact (fo p e w (kD hw.2)).symm
 · intro i
   have hc : ContinuousOn (fun w => p.derivative.eval (aS p e i w)) (A ∩ S) :=
     p.derivative.continuous.comp_continuousOn ((eQ i).mono Set.inter_subset_right)
   exact hc.enorm.inv.aemeasurable (hA.inter hS.measurableSet)
end EHP
end
section
open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
def cA (p : ℂ[X]) (K : Set ℂ) : Measure ℂ :=
 Measure.map p.eval ((μH[1] : Measure ℂ).restrict (p.eval ⁻¹' K))
theorem dB (p : ℂ[X]) (K A : Set ℂ)
   (hA : MeasurableSet A) :
   cA p K A = μH[1] (p.eval ⁻¹' (A ∩ K)) := by
 rw [cA, Measure.map_apply p.continuous.measurable hA,
   Measure.restrict_apply (p.continuous.measurable hA), Set.preimage_inter]
theorem ho (μ ν : Measure ℂ) (S : Set ℂ)
   (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ⊆ S /\ μ.restrict U = ν.restrict U) :
   μ.restrict S = ν.restrict S := by
 choose U hU cK heq using h
 obtain ⟨T, hTcount, cN⟩ :=
   (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
 have nP : (⋃ x ∈ T, U x.1 x.2) = S := by
   apply Set.Subset.antisymm _ cN
   exact Set.iUnion₂_subset fun x _ => cK x.1 x.2
 rw [← nP]
 exact (Measure.restrict_biUnion_congr hTcount).mpr (fun x hx => heq x.1 x.2)
theorem el (p : ℂ[X]) (hn : 0 < p.natDegree) :
   (p.eval ⁻¹' aM p).Finite := by
 apply (dH p hn).preimage'
 intro w hw
 change Set.Finite {z : ℂ | p.eval z = w}
 exact jI p hn w
theorem kf (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
   (hw : w ∉ aM p) : ContinuousAt (cT p) w := by
 classical
 have hI : (p.eval ⁻¹' {w}).Finite := by
   change Set.Finite {z : ℂ | p.eval z = w}
   exact jI p hn w
 let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
 let : Nonempty (p.eval ⁻¹' {w}) := by
   obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
   exact ⟨⟨z, hz⟩⟩
 let hc := et p hn w hw
 let e := hc.toTrivialization
 have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
 have eQ (i : p.eval ⁻¹' {w}) : ContinuousAt
     (fun v => (‖p.derivative.eval (aS p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
   (p.derivative.continuous.continuousAt.comp (e.continuousAt_symm_prodMk_left he)).enorm.inv
 have lg : ContinuousAt
     (fun v => ∑ i : p.eval ⁻¹' {w},
       (‖p.derivative.eval (aS p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
   tendsto_finsetSum _ (fun i _ => eQ i)
 apply lg.congr_of_eventuallyEq
 filter_upwards [e.open_baseSet.mem_nhds he] with v hv
 simpa only [tsum_fintype] using fo p e v hv
theorem kz (p : ℂ[X]) (hn : 0 < p.natDegree) :
   Measurable (cT p) := by
 have hc : ContinuousOn (cT p) (aM p)ᶜ :=
   fun w hw => (kf p hn w hw).continuousWithinAt
 apply hc.measurable_of_countable_compl
 simpa only [compl_compl] using (dH p hn).countable
theorem ia (p : ℂ[X]) (hn : 0 < p.natDegree)
   (K : Set ℂ) (hK : IsCompact K) (bY : μH[1] K < ⊤) :
   (cA p K).restrict (aM p)ᶜ =
     (((μH[1] : Measure ℂ).restrict K).withDensity (cT p)).restrict
       (aM p)ᶜ := by
 apply ho
 intro w hw
 have hI : (p.eval ⁻¹' {w}).Finite := by
   change Set.Finite {z : ℂ | p.eval z = w}
   exact jI p hn w
 let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
 let : Nonempty (p.eval ⁻¹' {w}) := by
   obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
   exact ⟨⟨z, hz⟩⟩
 let hc := et p hn w hw
 let e := hc.toTrivialization
 have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
 have mS : e.baseSet ∩ (aM p)ᶜ ∈ 𝓝 w :=
   Filter.inter_mem (e.open_baseSet.mem_nhds he)
     ((dH p hn).isClosed.isOpen_compl.mem_nhds hw)
 obtain ⟨r, hr, jX⟩ := nhds_basis_closedBall.mem_iff.mp mS
 refine ⟨closedBall w r, closedBall_mem_nhds w hr,
   fun z hz => (jX hz).2, ?_⟩
 ext A hA
 rw [Measure.restrict_apply hA,
   dB p K (A ∩ closedBall w r)
     (hA.inter isClosed_closedBall.measurableSet),
   Measure.restrict_apply hA,
   withDensity_apply _ (hA.inter isClosed_closedBall.measurableSet),
   Measure.restrict_restrict (hA.inter isClosed_closedBall.measurableSet), Set.inter_assoc]
 exact fS p e (closedBall w r ∩ K)
   ((isCompact_closedBall w r).inter hK)
   ((measure_mono Set.inter_subset_right).trans_lt bY)
   (fun z hz => (jX hz.1).1) (fun z hz => (jX hz.1).2) A hA
theorem fA (p : ℂ[X]) (hn : 0 < p.natDegree)
   (K : Set ℂ) (hK : IsCompact K) (bY : μH[1] K < ⊤) :
   cA p K =
     ((μH[1] : Measure ℂ).restrict K).withDensity (cT p) := by
 let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
 let ν := cA p K
 let ρ := ((μH[1] : Measure ℂ).restrict K).withDensity (cT p)
 have hCV := (dH p hn).measurableSet
 have hnullν : ν (aM p) = 0 := by
   rw [dB p K _ hCV]
   exact measure_mono_null (Set.preimage_mono Set.inter_subset_left)
     ((el p hn).measure_zero _)
 have hnullρ : ρ (aM p) = 0 := by
   rw [withDensity_apply _ hCV, Measure.restrict_restrict hCV]
   have kB : μH[1] (aM p ∩ K) = 0 :=
     measure_mono_null Set.inter_subset_left ((dH p hn).measure_zero _)
   rw [Measure.restrict_zero_set kB, lintegral_zero_measure]
 calc
   ν = ν.restrict (aM p)ᶜ + ν.restrict (aM p) :=
     (Measure.restrict_compl_add_restrict hCV).symm
   _ = ρ.restrict (aM p)ᶜ + ρ.restrict (aM p) := by
     rw [Measure.restrict_zero_set hnullν, Measure.restrict_zero_set hnullρ]
     exact congrArg (fun μ : Measure ℂ => μ + 0)
       (ia p hn K hK bY)
   _ = ρ := Measure.restrict_compl_add_restrict hCV
theorem kJ (p : ℂ[X]) (hn : 0 < p.natDegree)
   (K : Set ℂ) (hK : IsCompact K) (bY : μH[1] K < ⊤) :
   μH[1] (p.eval ⁻¹' K) = ∫⁻ w in K, cT p w ∂(μH[1] : Measure ℂ) := by
 have h := congrArg (fun μ : Measure ℂ => μ Set.univ)
   (fA p hn K hK bY)
 simpa only [dB p K Set.univ MeasurableSet.univ,
   Set.univ_inter, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
theorem je (p : ℂ[X]) (hn : 0 < p.natDegree) :
   length p = ∫⁻ w in sphere (0 : ℂ) 1, cT p w ∂(μH[1] : Measure ℂ) := by
 unfold length
 rw [cH]
 exact kJ p hn _ (isCompact_sphere 0 1)
   (dJ.trans_lt ENNReal.ofReal_lt_top)
end EHP
end
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem ei (f : ℝ -> ℝ) (x d : ℝ)
   (hf : HasStrictDerivAt f d x) (hd : d ≠ 0) :
   ∃ U : Set ℝ, IsOpen U /\ x ∈ U /\ Set.InjOn f U := by
 obtain ⟨U, cK, hopen, hx⟩ := _root_.mem_nhds_iff.mp (hf.eventually_left_inverse hd)
 refine ⟨U, hopen, hx, ?_⟩
 intro a ha b hb heq
 calc
   a = hf.localInverse f d x hd (f a) := (cK ha).symm
   _ = hf.localInverse f d x hd (f b) := congrArg _ heq
   _ = b := cK hb
theorem ec (f : ℝ -> ℝ) (S : Set ℝ)
   (hS : MeasurableSet S)
   (mq : ∀ x ∈ S, ∃ U : Set ℝ, IsOpen U /\ x ∈ U /\ Set.InjOn f U) :
   ∃ T : ℕ -> Set ℝ, (∀ i, MeasurableSet (T i)) /\
     Pairwise (fun i j => Disjoint (T i) (T j)) /\
     (⋃ i, T i) = S /\ ∀ i, Set.InjOn f (T i) := by
 classical
 rcases S.eq_empty_or_nonempty with rfl | hne
 · exact ⟨fun _ => ∅, by simp, by simp [Pairwise], by simp, by simp⟩
 let : Nonempty S := hne.to_subtype
 choose U hopen kr bM using (fun x : S => mq x.1 x.2)
 have cN : S ⊆ ⋃ x : S, U x := by
   intro x hx
   exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, kr ⟨x, hx⟩⟩
 obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
   U hopen cN
 let V : ℕ -> Set ℝ := fun i => U (v i)
 refine ⟨fun i => S ∩ disjointed V i, ?_, ?_, ?_, ?_⟩
 · intro i
   exact hS.inter (MeasurableSet.disjointed (fun j => (hopen (v j)).measurableSet) i)
 · exact pairwise_disjoint_mono (disjoint_disjointed V) (fun _ => Set.inter_subset_right)
 · rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hv]
 · intro i
   exact (bM (v i)).mono (Set.inter_subset_right.trans (disjointed_subset V i))
def bP (f : ℝ -> ℝ) (S : Set ℝ) (y : ℝ) : ℝ≥0∞ :=
 ({x : ℝ | x ∈ S /\ f x = y}.encard : ℝ≥0∞)
theorem ii (f : ℝ -> ℝ) (S : Set ℝ) (T : ℕ -> Set ℝ)
   (kh : Pairwise (fun i j => Disjoint (T i) (T j)))
   (cN : (⋃ i, T i) = S) (bM : ∀ i, Set.InjOn f (T i)) (y : ℝ) :
   bP f S y = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
 classical
 let I : Set ℕ := {i | y ∈ f '' T i}
 let F : Set ℝ := {x | x ∈ S /\ f x = y}
 have hex : ∀ i : I, ∃ x : ℝ, x ∈ T i.1 /\ f x = y := fun i => i.2
 choose g kr lv using hex
 let e : I -> F := fun i => ⟨g i, ⟨cN ▸ Set.mem_iUnion.mpr ⟨i.1, kr i⟩, lv i⟩⟩
 have hei : Function.Injective e := by
   intro i j hij
   apply Subtype.ext
   by_contra hne
   have heq : g i = g j := congrArg Subtype.val hij
   exact Set.disjoint_left.mp (kh hne) (kr i) (heq ▸ kr j)
 have hes : Function.Surjective e := by
   intro x
   have hx : x.1 ∈ ⋃ i, T i := cN.symm ▸ x.2.1
   obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
   let k : I := ⟨i, ⟨x.1, hi, x.2.2⟩⟩
   refine ⟨k, Subtype.ext ?_⟩
   exact bM i (kr k) hi ((lv k).trans x.2.2.symm)
 calc
   bP f S y = (F.encard : ℝ≥0∞) := rfl
   _ = (I.encard : ℝ≥0∞) := by rw [Set.encard_congr (Equiv.ofBijective e ⟨hei, hes⟩)]
   _ = ∑' _ : I, (1 : ℝ≥0∞) := (ENNReal.tsum_set_one I).symm
   _ = ∑' i : ℕ, I.indicator (fun _ => (1 : ℝ≥0∞)) i :=
     tsum_subtype I (fun _ : ℕ => (1 : ℝ≥0∞))
   _ = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
     apply tsum_congr
     intro i
     simp only [Set.indicator, I, Set.mem_ofPred_eq]
theorem kc (f d : ℝ -> ℝ) (S : Set ℝ) (hS : MeasurableSet S)
   (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) (hd : ∀ x ∈ S, d x ≠ 0) :
   (∫⁻ y : ℝ, bP f S y) = ∫⁻ x in S, ENNReal.ofReal |d x| := by
 classical
 obtain ⟨T, hTm, kh, cN, bM⟩ := ec f S hS
   (fun x hx => ei f x (d x) (hf x hx) (hd x hx))
 have cK (i : ℕ) : T i ⊆ S := by
   rw [← cN]
   exact Set.subset_iUnion T i
 have eQ (i : ℕ) : ContinuousOn f (T i) :=
   fun x hx => (hf x (cK i hx)).hasDerivAt.continuousAt.continuousWithinAt
 have iy (i : ℕ) : MeasurableSet (f '' T i) :=
   (hTm i).image_of_continuousOn_injOn (eQ i) (bM i)
 have nz (i : ℕ) : volume (f '' T i) = ∫⁻ x in T i, ENNReal.ofReal |d x| := by
   simpa only [lintegral_one, Measure.restrict_apply_univ, mul_one] using
     (lintegral_image_eq_lintegral_abs_deriv_mul (hTm i)
       (fun x hx => (hf x (cK i hx)).hasDerivAt.hasDerivWithinAt) (bM i)
       (fun _ => (1 : ℝ≥0∞)))
 calc
   (∫⁻ y : ℝ, bP f S y) =
       ∫⁻ y : ℝ, ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
     apply lintegral_congr
     exact ii f S T kh cN bM
   _ = ∑' i, ∫⁻ y : ℝ, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
     lintegral_tsum (fun i => (measurable_const.indicator (iy i)).aemeasurable)
   _ = ∑' i, volume (f '' T i) := by
     apply tsum_congr
     intro i
     simp [lintegral_indicator (iy i)]
   _ = ∑' i, ∫⁻ x in T i, ENNReal.ofReal |d x| := by simp only [nz]
   _ = ∫⁻ x in S, ENNReal.ofReal |d x| := by
     rw [← cN, lintegral_iUnion hTm kh]
theorem gY (f d : ℝ -> ℝ) (S : Set ℝ) (hS : MeasurableSet S)
   (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) (hd : ∀ x ∈ S, d x ≠ 0) :
   Measurable (bP f S) := by
 classical
 obtain ⟨T, hTm, kh, cN, bM⟩ := ec f S hS
   (fun x hx => ei f x (d x) (hf x hx) (hd x hx))
 have iy (i : ℕ) : MeasurableSet (f '' T i) := by
   apply (hTm i).image_of_continuousOn_injOn _ (bM i)
   intro x hx
   have hxS : x ∈ S := cN ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
   exact (hf x hxS).hasDerivAt.continuousAt.continuousWithinAt
 have heq : bP f S =
     fun y => ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
   funext (ii f S T kh cN bM)
 rw [heq]
 exact Measurable.tsum (fun i => measurable_const.indicator (iy i))
theorem ew (f : ℝ -> ℝ) (S : Set ℝ)
   (hf : ∀ x ∈ S, HasDerivAt f 0 x) : volume (f '' S) = 0 := by
 apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
   (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt)
 intro x hx
 simp only [ContinuousLinearMap.det_toSpanSingleton]
theorem lq (f d : ℝ -> ℝ) (S : Set ℝ) (hS : MeasurableSet S)
   (hdm : Measurable d) (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) :
   (∫⁻ y : ℝ, bP f S y) = ∫⁻ x in S, ENNReal.ofReal |d x| := by
 classical
 let C : Set ℝ := {x | x ∈ S /\ d x = 0}
 let G : Set ℝ := S \ C
 have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
 have hGm : MeasurableSet G := hS.diff hCm
 have nQ : volume (f '' C) = 0 := by
   apply ew f C
   intro x hx
   simpa only [hx.2] using (hf x hx.1).hasDerivAt
 have mu : (fun y => bP f S y) =ᵐ[volume]
     (fun y => bP f G y) := by
   filter_upwards [compl_mem_ae_iff.mpr nQ] with y hy
   apply congrArg (fun A : Set ℝ => (A.encard : ℝ≥0∞))
   ext x
   constructor
   · rintro ⟨hx, heq⟩
     refine ⟨⟨hx, ?_⟩, heq⟩
     intro hxC
     exact hy ⟨x, hxC, heq⟩
   · rintro ⟨hx, heq⟩
     exact ⟨hx.1, heq⟩
 have ch : (∫⁻ x in C, ENNReal.ofReal |d x|) = 0 := by
   apply setLIntegral_eq_zero hCm
   intro x hx
   simp [hx.2]
 rw [lintegral_congr_ae mu, kc f d G hGm
   (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1, hdx⟩)]
 have mj : G ∪ C = S := by
   exact Set.sdiff_union_of_subset (fun x hx => hx.1)
 rw [← mj, lintegral_union hCm Set.disjoint_sdiff_left, ch, add_zero]
theorem jD (f d : ℝ -> ℝ) (S : Set ℝ) (hS : MeasurableSet S)
   (hdm : Measurable d) (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) :
   AEMeasurable (bP f S) volume := by
 classical
 let C : Set ℝ := {x | x ∈ S /\ d x = 0}
 let G : Set ℝ := S \ C
 have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
 have kB : volume (f '' C) = 0 := ew f C
   (fun x hx => by simpa only [hx.2] using (hf x hx.1).hasDerivAt)
 have hm := gY f d G (hS.diff hCm)
   (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1, hdx⟩)
 apply hm.aemeasurable.congr
 filter_upwards [compl_mem_ae_iff.mpr kB] with y hy
 apply congrArg (fun A : Set ℝ => (A.encard : ℝ≥0∞))
 ext x
 constructor
 · rintro ⟨hx, hxy⟩
   exact ⟨hx.1, hxy⟩
 · rintro ⟨hx, hxy⟩
   exact ⟨⟨hx, fun hxC => hy ⟨x, hxC, hxy⟩⟩, hxy⟩
end EHP
end
section
open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem jY (a b : ℝ) (hwidth : b - a < 2 * Real.pi) :
   μH[1] ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b) =
     ENNReal.ofReal (b - a) := by
 let S : Set ℂ := Complex.ofReal '' Set.Icc a b
 let f : ℂ -> ℂ := fun z => Complex.exp (z * Complex.I)
 let df : ℂ -> ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
 have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
 have lP : μH[1] S = ENNReal.ofReal (b - a) := by
   rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
   simp [hausdorffMeasure_real, Real.volume_Icc]
 have bb : ∀ z, HasStrictDerivAt f (df z) z := by
   intro z
   simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
 have ci : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
   rintro z ⟨t, ht, rfl⟩
   simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
 have bM : Set.InjOn f S := by
   rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
   have jW : |s - t| < 2 * Real.pi := by
     rw [abs_lt]
     constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
   have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
     simpa [circleMap, f] using heq
   exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero jW heq')
 have h := dw f df S hS
   (lP.trans_lt ENNReal.ofReal_lt_top) bM (fun z _ => bb z)
   (fun z hz => by simp [df])
 rw [setLIntegral_congr_fun hS.measurableSet ci] at h
 simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at h
 rw [lP] at h
 have iy : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
   dsimp only [S]
   rw [Set.image_image]
 rwa [iy] at h
theorem fF :
   μH[1] (Metric.sphere (0 : ℂ) 1) = ENNReal.ofReal (2 * Real.pi) := by
 apply le_antisymm dJ
 have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * r)) (𝓝[<] Real.pi)
     (𝓝 (ENNReal.ofReal (2 * Real.pi))) :=
   ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto _).mono_left
     nhdsWithin_le_nhds
 apply le_of_tendsto ht
 have mI : ∀ᶠ r : ℝ in 𝓝[<] Real.pi, 0 < r :=
   (show ∀ᶠ r : ℝ in 𝓝 Real.pi, 0 < r from Ioi_mem_nhds Real.pi_pos).filter_mono
     nhdsWithin_le_nhds
 filter_upwards [self_mem_nhdsWithin, mI] with r hr lW
 change r < Real.pi at hr
 have h := jY (-r) r (by linarith)
 rw [sub_neg_eq_add, ← two_mul] at h
 rw [← h]
 apply measure_mono
 rintro z ⟨t, ht, rfl⟩
 simp [Complex.norm_exp_ofReal_mul_I]
end EHP
end
section
open MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem it (f : ℂ -> ℂ) (S : Set ℂ) (hS : IsCompact S)
   (hf : ContinuousOn f S) (bM : Set.InjOn f S) (hfm : Measurable f) :
   Measure.map f (bh f S) = (μH[1] : Measure ℂ).restrict (f '' S) := by
 ext A hA
 rw [Measure.map_apply hfm hA,
   bD f S hS hf bM (f ⁻¹' A) (hfm hA),
   Measure.restrict_apply hA]
 congr 1
 ext y
 constructor
 · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩
   exact ⟨hxA, x, hxS, rfl⟩
 · rintro ⟨hyA, x, hxS, rfl⟩
   exact ⟨x, ⟨hyA, hxS⟩, rfl⟩
theorem kj (f df : ℂ -> ℂ) (S : Set ℂ)
   (hS : IsCompact S) (bY : μH[1] S < ⊤) (bM : Set.InjOn f S)
   (hfm : Measurable f) (md : ContinuousOn df S)
   (bb : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
   (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ -> ℝ≥0∞) (hg : Measurable g) :
   ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
     ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
 have hf : ContinuousOn f S := fun z hz =>
   (bb z hz).hasDerivAt.continuousAt.continuousWithinAt
 rw [← it f S hS hf bM hfm, lintegral_map hg hfm,
   cc f df S hS bY bM bb hdf]
 have mt : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
     ((μH[1] : Measure ℂ).restrict S) := md.enorm.aemeasurable hS.measurableSet
 exact lintegral_withDensity_eq_lintegral_mul₀ mt ((hg.comp hfm).aemeasurable)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem jy (S : Set ℝ) :
   Measure.map Complex.ofReal (volume.restrict S) =
     (μH[1] : Measure ℂ).restrict (Complex.ofReal '' S) := by
 ext A hA
 rw [Measure.map_apply Complex.continuous_ofReal.measurable hA,
   Measure.restrict_apply (Complex.continuous_ofReal.measurable hA),
   Measure.restrict_apply hA, ← hausdorffMeasure_real]
 rw [← Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
 congr 1
 ext z
 constructor
 · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
   exact ⟨hrA, r, hrS, rfl⟩
 · rintro ⟨hzA, r, hrS, rfl⟩
   exact ⟨r, ⟨hzA, hrS⟩, rfl⟩
theorem jz (a b : ℝ) (hwidth : b - a < 2 * Real.pi)
   (g : ℂ -> ℝ≥0∞) (hg : Measurable g) :
   ∫⁻ w in ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b),
     g w ∂(μH[1] : Measure ℂ) =
       ∫⁻ t in Set.Icc a b, g (Complex.exp (t * Complex.I)) := by
 let S : Set ℂ := Complex.ofReal '' Set.Icc a b
 let f : ℂ -> ℂ := fun z => Complex.exp (z * Complex.I)
 let df : ℂ -> ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
 have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
 have bY : μH[1] S < ⊤ := by
   rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
   simp [hausdorffMeasure_real, Real.volume_Icc]
 have bb : ∀ z, HasStrictDerivAt f (df z) z := by
   intro z
   simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
 have ci : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
   rintro z ⟨t, ht, rfl⟩
   simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
 have bM : Set.InjOn f S := by
   rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
   have jW : |s - t| < 2 * Real.pi := by
     rw [abs_lt]
     constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
   have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
     simpa [circleMap, f] using heq
   exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero jW heq')
 have hfm : Measurable f := by fun_prop
 have md : ContinuousOn df S := by fun_prop
 have h := kj f df S hS bY bM hfm md
   (fun z _ => bb z) (fun z _ => by simp [df]) g hg
 have nV : ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) =
     ∫⁻ z in S, g (f z) ∂(μH[1] : Measure ℂ) := by
   apply setLIntegral_congr_fun hS.measurableSet
   intro z hz
   simp [ci z hz]
 rw [nV, ← jy (Set.Icc a b)] at h
 have lO : (∫⁻ z : ℂ, g (f z) ∂Measure.map Complex.ofReal
     (volume.restrict (Set.Icc a b))) =
     ∫⁻ t in Set.Icc a b, g (f (t : ℂ)) :=
   lintegral_map (show Measurable (fun z => g (f z)) from hg.comp hfm)
     Complex.continuous_ofReal.measurable
 rw [lO] at h
 have iy : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
   dsimp only [S]
   rw [Set.image_image]
 rwa [iy] at h
theorem kk :
   ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc (-Real.pi) 0) ∩
     ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc 0 Real.pi) ⊆
       ({1, -1} : Set ℂ) := by
 rintro z ⟨⟨s, hs, rfl⟩, t, ht, heq⟩
 by_cases jW : |s - t| < 2 * Real.pi
 · have hst : s = t := eq_of_circleMap_eq (c := (0 : ℂ)) (by norm_num : (1 : ℝ) ≠ 0) jW
     (by simpa [circleMap] using heq.symm)
   have hs0 : s = 0 := by linarith [hs.2, ht.1]
   simp [hs0]
 · have hsπ : s = -Real.pi := by
     rw [abs_of_nonpos (by linarith [hs.2, ht.1])] at jW
     linarith [hs.1, ht.2]
   simp [hsπ, Complex.exp_neg, Complex.exp_pi_mul_I]
theorem kT (g : ℂ -> ℝ≥0∞) (hg : Measurable g) :
   ∫⁻ w in sphere (0 : ℂ) 1, g w ∂(μH[1] : Measure ℂ) =
     ∫⁻ t in Set.Icc (-Real.pi) Real.pi, g (Complex.exp (t * Complex.I)) := by
 let : NullSingletonClass (μH[1] : Measure ℂ) :=
   Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
 let c : ℝ -> ℂ := fun t => Complex.exp (t * Complex.I)
 have hc : Continuous c := by fun_prop
 have oa : c '' Set.Icc (-Real.pi) Real.pi = sphere 0 1 := by
   apply Set.Subset.antisymm
   · rintro z ⟨t, ht, rfl⟩
     simp [c]
   · rw [← Complex.image_exp_Ioc_eq_sphere]
     exact Set.image_mono Set.Ioc_subset_Icc_self
 have mj : c '' Set.Icc (-Real.pi) Real.pi =
     c '' Set.Icc (-Real.pi) 0 ∪ c '' Set.Icc 0 Real.pi := by
   rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos])
     Real.pi_pos.le]
 have kh : AEDisjoint (μH[1] : Measure ℂ)
     (c '' Set.Icc (-Real.pi) 0) (c '' Set.Icc 0 Real.pi) :=
   measure_mono_null kk (Set.toFinite ({1, -1} : Set ℂ) |>.measure_zero _)
 rw [← oa, mj, Measure.restrict_union₀ kh
   (isCompact_Icc.image hc).measurableSet.nullMeasurableSet, lintegral_add_measure]
 rw [jz _ _ (by linarith [Real.pi_pos]) g hg,
   jz _ _ (by linarith [Real.pi_pos]) g hg]
 have oe : AEDisjoint (volume : Measure ℝ)
     (Set.Icc (-Real.pi) 0) (Set.Icc 0 Real.pi) := by
   apply measure_mono_null (t := {0})
   · intro x hx
     exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2.1)
   · exact measure_singleton 0
 rw [← lintegral_add_measure, ← Measure.restrict_union₀ oe
   measurableSet_Icc.nullMeasurableSet,
   Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos]) Real.pi_pos.le]
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem lf : (∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ|) = 2 := by
 have heq : (∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ|) =
     ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ := by
   apply intervalIntegral.integral_congr
   intro θ hθ
   rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
   exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
 rw [heq, integral_sin]
 norm_num
theorem kU (a : ℝ) :
   (∫ θ in (0 : ℝ)..Real.pi, |Real.sin (a - θ)|) = 2 := by
 have op : Function.Periodic (fun θ : ℝ => |Real.sin θ|) Real.pi := by
   intro θ
   simp [Real.sin_add_pi]
 rw [intervalIntegral.integral_comp_sub_left (fun θ : ℝ => |Real.sin θ|) a]
 have h := op.intervalIntegral_add_eq (a - Real.pi) 0
 simpa only [sub_add_cancel, sub_zero, zero_add, lf] using h
theorem gA (v : ℂ) :
   (∫ θ in (0 : ℝ)..Real.pi,
     |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|) = 2 * ‖v‖ := by
 have heq (θ : ℝ) : |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im| =
     ‖v‖ * |Real.sin (v.arg - θ)| := by
   have hc : Complex.exp (-(θ : ℂ) * Complex.I) * v =
       (‖v‖ : ℂ) * Complex.exp (((v.arg - θ : ℝ) : ℂ) * Complex.I) := by
     calc
       Complex.exp (-(θ : ℂ) * Complex.I) * v =
           Complex.exp (-(θ : ℂ) * Complex.I) *
             ((‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I)) :=
         congrArg _ (Complex.norm_mul_exp_arg_mul_I v).symm
       _ = (‖v‖ : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) *
             Complex.exp ((v.arg : ℂ) * Complex.I)) := by ring
       _ = _ := by
         rw [← Complex.exp_add]
         congr 2
         push_cast
         ring
   rw [hc]
   simp [Complex.mul_im, Complex.exp_im, abs_mul, abs_of_nonneg (norm_nonneg v)]
 simp_rw [heq]
 rw [intervalIntegral.integral_const_mul, kU]
 ring
theorem go (v : ℂ) :
   (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi,
     ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|) =
       2 * (‖v‖₊ : ℝ≥0∞) := by
 have hc : Continuous (fun θ : ℝ => |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|) := by
   fun_prop
 have hi : IntegrableOn (fun θ : ℝ => |(Complex.exp (-(θ : ℂ) * Complex.I) * v).im|)
     (Set.Icc (0 : ℝ) Real.pi) volume := hc.continuousOn.integrableOn_Icc
 rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => abs_nonneg _)),
   integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
   gA, ENNReal.ofReal_mul (by norm_num)]
 simp [enorm_eq_nnnorm]
end EHP
end
section
open Polynomial
namespace EHP
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
   IsCentered p ↔ p.roots.sum = 0 := by
 rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
   (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]
theorem monic_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
   (p.comp (X + C a)).Monic := by
 change (p.comp (X + C a)).leadingCoeff = 1
 rw [← taylor_apply, leadingCoeff_taylor]
 exact hp
theorem natDegree_comp_translate (p : ℂ[X]) (a : ℂ) :
   (p.comp (X + C a)).natDegree = p.natDegree := by
 rw [← taylor_apply, natDegree_taylor]
theorem nextCoeff_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
   (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
 have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
   simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
 rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
   (monic_comp_translate p hp a), hr,
   (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
 simp only [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const',
   Multiset.sum_replicate, nsmul_eq_mul]
 rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
 ring
def la (p : ℂ[X]) : ℂ := -p.nextCoeff / p.natDegree
def dL (p : ℂ[X]) : ℂ[X] := p.comp (X + C (la p))
theorem centeredPolynomial_spec (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
   (dL p).Monic /\
     (dL p).natDegree = p.natDegree /\
     IsCentered (dL p) /\
     length (dL p) = length p := by
 have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
 refine ⟨monic_comp_translate p hp _, natDegree_comp_translate p _, ?_,
   kP p _⟩
 unfold IsCentered
 rw [← nextCoeff_of_natDegree_pos (by simpa [dL,
   natDegree_comp_translate] using hn)]
 rw [dL, nextCoeff_comp_translate p hp, la]
 field_simp
 ring
end EHP
end
section
open Polynomial Filter Metric
open scoped Topology
namespace EHP
theorem kL (p : ℂ[X]) (hn : 0 < p.natDegree)
   (f : ℂ -> ℂ) (R : ℝ) (hR : 0 < R)
   (bM : Set.InjOn f {w | R ≤ ‖w‖})
   (hpower : ∀ w, R ≤ ‖w‖ -> p.eval (f w) = w ^ p.natDegree)
   (w : ℂ) (hw : R ≤ ‖w‖) :
   {z : ℂ | p.eval z = w ^ p.natDegree} =
     (fun u => f (u * w)) '' (nthRootsFinset p.natDegree (1 : ℂ) : Set ℂ) := by
 classical
 let U := nthRootsFinset p.natDegree (1 : ℂ)
 let S := U.image (fun u => f (u * w))
 have hw0 : w ≠ 0 := norm_pos_iff.mp (hR.trans_le hw)
 have mM (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
   Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
 have aC (u : ℂ) (hu : u ∈ U) : R ≤ ‖u * w‖ := by
   simpa [norm_mul, mM u hu] using hw
 have lj : S.card = p.natDegree := by
   rw [Finset.card_image_of_injOn]
   · exact (Complex.isPrimitiveRoot_exp p.natDegree hn.ne').card_nthRootsFinset
   · intro u hu v hv heq
     exact mul_right_cancel₀ hw0 (bM (aC u hu) (aC v hv) heq)
 have lm : (p - C (w ^ p.natDegree)).roots = S.val := by
   apply roots_eq_of_natDegree_le_card_of_ne_zero
   · intro z hz
     obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
     rw [eval_sub, Polynomial.eval_C, hpower _ (aC u hu), mul_pow,
       (mem_nthRootsFinset hn 1).mp hu, one_mul, sub_self]
   · rw [natDegree_sub_C, lj]
   · exact bE p hn _
 ext z
 have kr : (p.eval z = w ^ p.natDegree) ↔ z ∈ (p - C (w ^ p.natDegree)).roots := by
   rw [mem_roots (bE p hn _)]
   simp only [IsRoot, eval_sub, Polynomial.eval_C, sub_eq_zero]
 change (p.eval z = w ^ p.natDegree) ↔ _
 rw [kr, lm]
 simp [S, U]
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def ak (θ : ℝ) (z : ℂ) : ℝ :=
 (Complex.exp (-(θ : ℂ) * Complex.I) * z).im
def ab (S : Set ℂ) (θ h : ℝ) : ℝ≥0∞ :=
 ({z : ℂ | z ∈ S /\ ak θ z = h}.encard : ℝ≥0∞)
theorem ik (g : ℝ -> ℂ) (S : Set ℝ) (hg : Set.InjOn g S) (θ h : ℝ) :
   ab (g '' S) θ h = bP (ak θ ∘ g) S h := by
 have heq : {z : ℂ | z ∈ g '' S /\ ak θ z = h} =
     g '' {x : ℝ | x ∈ S /\ ak θ (g x) = h} := by
   ext z
   constructor
   · rintro ⟨⟨x, hx, rfl⟩, hz⟩
     exact ⟨x, ⟨hx, hz⟩, rfl⟩
   · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
     exact ⟨⟨x, hx, rfl⟩, hz⟩
 unfold ab bP
 rw [heq, (hg.mono (fun x hx => hx.1)).encard_image]
 rfl
theorem dD {f : ℂ -> ℂ} {d : ℂ} {x : ℝ}
   (hf : HasStrictDerivAt f d (x : ℂ)) :
   HasStrictDerivAt (fun t : ℝ => (f t).im) d.im x := by
 have A : HasStrictFDerivAt ((↑) : ℝ -> ℂ) Complex.ofRealCLM x :=
   Complex.ofRealCLM.hasStrictFDerivAt
 have B : HasStrictFDerivAt f
     ((ContinuousLinearMap.smulRight 1 d : ℂ →L[ℂ] ℂ).restrictScalars ℝ)
     (Complex.ofRealCLM x) := hf.hasStrictFDerivAt.restrictScalars ℝ
 have C : HasStrictFDerivAt Complex.im Complex.imCLM (f (Complex.ofRealCLM x)) :=
   Complex.imCLM.hasStrictFDerivAt
 simpa using (C.comp x (B.comp x A)).hasStrictDerivAt
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem ee (f : ℂ -> ℂ) (S : Set ℝ) (hS : MeasurableSet S)
   (bM : Set.InjOn f (Complex.ofReal '' S))
   (ha : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z) (θ : ℝ) :
   (∫⁻ h : ℝ, ab ((fun t : ℝ => f t) '' S) θ h) =
     ∫⁻ t in S, ENNReal.ofReal |ak θ (deriv f t)| := by
 have hgi : Set.InjOn (fun t : ℝ => f t) S := by
   intro r hr s hs heq
   exact Complex.ofReal_injective (bM ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
 have hm : Measurable (fun t : ℝ => ak θ (deriv f t)) := by
   unfold ak
   exact Complex.continuous_im.measurable.comp
     (measurable_const.mul ((measurable_deriv f).comp Complex.continuous_ofReal.measurable))
 simp_rw [ik (fun t : ℝ => f t) S hgi]
 apply lq _ _ S hS hm
 intro t ht
 exact dD
   ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (Complex.exp (-(θ : ℂ) * Complex.I)))
theorem jc (f : ℂ -> ℂ) (S : Set ℝ) (hS : MeasurableSet S)
   (bM : Set.InjOn f (Complex.ofReal '' S))
   (ha : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z) (θ : ℝ) :
   AEMeasurable (ab ((fun t : ℝ => f t) '' S) θ) volume := by
 have hgi : Set.InjOn (fun t : ℝ => f t) S := by
   intro r hr s hs heq
   exact Complex.ofReal_injective (bM ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
 have hm : Measurable (fun t : ℝ => ak θ (deriv f t)) := by
   unfold ak
   exact Complex.continuous_im.measurable.comp
     (measurable_const.mul ((measurable_deriv f).comp Complex.continuous_ofReal.measurable))
 have heq : ab ((fun t : ℝ => f t) '' S) θ =
     bP (ak θ ∘ (fun t : ℝ => f t)) S :=
   funext (ik (fun t : ℝ => f t) S hgi θ)
 rw [heq]
 apply jD _ _ S hS hm
 intro t ht
 exact dD
   ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (Complex.exp (-(θ : ℂ) * Complex.I)))
theorem iS (f : ℂ -> ℂ) (S : Set ℝ) (hS : MeasurableSet S)
   (bM : Set.InjOn f (Complex.ofReal '' S))
   (ha : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z) :
   Measurable (fun θ : ℝ => ∫⁻ h : ℝ,
     ab ((fun t : ℝ => f t) '' S) θ h) := by
 simp_rw [ee f S hS bM ha]
 apply Measurable.lintegral_prod_right
 have nh : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
   (measurable_deriv f).comp (Complex.continuous_ofReal.measurable.comp measurable_snd)
 unfold ak Function.uncurry
 fun_prop
theorem gz (f : ℂ -> ℂ) (a b : ℝ) (S : Set ℝ)
   (hS : MeasurableSet S) (cK : S ⊆ Set.Icc a b)
   (bM : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
   (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z)
   (hd : ∀ z ∈ Complex.ofReal '' Set.Icc a b, deriv f z ≠ 0) :
   μH[1] ((fun t : ℝ => f t) '' S) = ∫⁻ t in S, (‖deriv f t‖₊ : ℝ≥0∞) := by
 let K : Set ℂ := Complex.ofReal '' Set.Icc a b
 let A : Set ℂ := Complex.ofReal '' S
 have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
 have bY : μH[1] K < ⊤ := by
   rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
   simp [hausdorffMeasure_real, Real.volume_Icc]
 have hA : MeasurableSet A := hS.image_of_continuousOn_injOn
   Complex.continuous_ofReal.continuousOn Complex.ofReal_injective.injOn
 have hAK : A ⊆ K := Set.image_mono cK
 have h := cJ f (deriv f) K hK bY bM
   (fun z hz => (ha z hz).hasStrictDerivAt) hd A hA
 rw [Set.inter_eq_self_of_subset_left hAK] at h
 have lO : (∫⁻ z : ℂ, (‖deriv f z‖₊ : ℝ≥0∞)
     ∂Measure.map Complex.ofReal (volume.restrict S)) =
       ∫⁻ t in S, (‖deriv f t‖₊ : ℝ≥0∞) :=
   lintegral_map (measurable_deriv f).enorm Complex.continuous_ofReal.measurable
 rw [← jy S, lO, Set.image_image] at h
 exact h
theorem jK (f : ℂ -> ℂ) (a b : ℝ) (S : Set ℝ)
   (hS : MeasurableSet S) (cK : S ⊆ Set.Icc a b)
   (bM : Set.InjOn f (Complex.ofReal '' Set.Icc a b))
   (ha : ∀ z ∈ Complex.ofReal '' Set.Icc a b, AnalyticAt ℂ f z)
   (hd : ∀ z ∈ Complex.ofReal '' Set.Icc a b, deriv f z ≠ 0) :
   (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
     ab ((fun t : ℝ => f t) '' S) θ h) =
       2 * μH[1] ((fun t : ℝ => f t) '' S) := by
 have hiS := bM.mono (Set.image_mono cK)
 have haS : ∀ z ∈ Complex.ofReal '' S, AnalyticAt ℂ f z :=
   fun z hz => ha z (Set.image_mono cK hz)
 have hm : Measurable (fun x : ℝ × ℝ =>
     ENNReal.ofReal |ak x.1 (deriv f (x.2 : ℂ))|) := by
   have nh : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
     (measurable_deriv f).comp (Complex.continuous_ofReal.measurable.comp measurable_snd)
   unfold ak
   fun_prop
 simp_rw [ee f S hS hiS haS]
 rw [lintegral_lintegral_swap hm.aemeasurable]
 simp_rw [ak, go]
 rw [lintegral_const_mul' _ _ (by norm_num), gz f a b S hS cK bM ha hd]
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem dW (S : ℕ -> Set ℂ)
   (kh : Pairwise (fun i j => Disjoint (S i) (S j))) (θ h : ℝ) :
   ab (⋃ i, S i) θ h = ∑' i, ab (S i) θ h := by
 let T : ℕ -> Set ℂ := fun i => {z | z ∈ S i /\ ak θ z = h}
 have heq : {z : ℂ | z ∈ ⋃ i, S i /\ ak θ z = h} = ⋃ i, T i := by
   ext z
   simp only [Set.mem_ofPred_eq, Set.mem_iUnion, T]
   aesop
 have nY : Set.univ.PairwiseDisjoint T := by
   intro i hi j hj hij
   exact (kh hij).mono (fun z hz => hz.1) (fun z hz => hz.1)
 unfold ab
 rw [heq, ← ENNReal.tsum_set_one,
   ENNReal.tsum_biUnion (f := fun _ : ℂ => (1 : ℝ≥0∞)) nY]
 simp only [ENNReal.tsum_set_one, T]
theorem kM (S : ℕ -> Set ℂ)
   (hS : ∀ i, MeasurableSet (S i))
   (kh : Pairwise (fun i j => Disjoint (S i) (S j)))
   (mu : ∀ i θ, AEMeasurable (ab (S i) θ) volume)
   (lF : ∀ i, Measurable (fun θ : ℝ => ∫⁻ h : ℝ, ab (S i) θ h))
   (hcrofton : ∀ i, (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
     ab (S i) θ h) = 2 * μH[1] (S i)) :
   (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
     ab (⋃ i, S i) θ h) = 2 * μH[1] (⋃ i, S i) := by
 simp_rw [dW S kh]
 have jV (θ : ℝ) : (∫⁻ h : ℝ, ∑' i, ab (S i) θ h) =
     ∑' i, ∫⁻ h : ℝ, ab (S i) θ h :=
   lintegral_tsum (fun i => mu i θ)
 simp_rw [jV]
 rw [lintegral_tsum (fun i => (lF i).aemeasurable)]
 simp_rw [hcrofton]
 rw [ENNReal.tsum_mul_left, measure_iUnion kh hS]
theorem gx (S D : Set ℂ) (hD : D.Countable) (θ : ℝ) :
   (∫⁻ h : ℝ, ab (S ∪ D) θ h) =
     ∫⁻ h : ℝ, ab S θ h := by
 apply lintegral_congr_ae
 have kB : volume (ak θ '' D) = 0 :=
   (hD.image _).measure_zero volume
 filter_upwards [compl_mem_ae_iff.mpr kB] with h hh
 unfold ab
 congr 2
 ext z
 constructor
 · rintro ⟨hz | hz, heq⟩
   · exact ⟨hz, heq⟩
   · exact (hh ⟨z, hz, heq⟩).elim
 · rintro ⟨hz, heq⟩
   exact ⟨Or.inl hz, heq⟩
theorem kE (S D : Set ℂ) (hD : D.Countable)
   (h : (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
     ab S θ h) = 2 * μH[1] S) :
   (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
     ab (S ∪ D) θ h) = 2 * μH[1] (S ∪ D) := by
 let : NullSingletonClass (μH[1] : Measure ℂ) :=
   Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
 simp_rw [gx S D hD]
 have kB := hD.measure_zero (μH[1] : Measure ℂ)
 have heq : μH[1] (S ∪ D) = μH[1] S :=
   le_antisymm ((measure_union_le S D).trans_eq (by rw [kB, add_zero]))
     (measure_mono Set.subset_union_left)
 rw [h, heq]
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
structure AnalyticArc where
 map : ℂ -> ℂ
 left : ℝ
 right : ℝ
 injective : Set.InjOn map (Complex.ofReal '' Set.Icc left right)
 analytic : ∀ z ∈ Complex.ofReal '' Set.Icc left right, AnalyticAt ℂ map z
 derivative_ne_zero : ∀ z ∈ Complex.ofReal '' Set.Icc left right, deriv map z ≠ 0
def AnalyticArc.param (A : AnalyticArc) (t : ℝ) : ℂ := A.map t
def AnalyticArc.trace (A : AnalyticArc) : Set ℂ := A.param '' Set.Icc A.left A.right
theorem AnalyticArc.continuousOn_param (A : AnalyticArc) :
   ContinuousOn A.param (Set.Icc A.left A.right) := by
 intro t ht
 have h : ContinuousAt (fun r : ℝ => A.map (r : ℂ)) t :=
   (A.analytic t ⟨t, ht, rfl⟩).continuousAt.comp
     (f := fun r : ℝ => (r : ℂ)) (x := t) Complex.continuous_ofReal.continuousAt
 exact h.continuousWithinAt
theorem AnalyticArc.isCompact_trace (A : AnalyticArc) : IsCompact A.trace :=
 isCompact_Icc.image_of_continuousOn A.continuousOn_param
theorem AnalyticArc.borel_subset_representation (A : AnalyticArc) (S : Set ℂ)
   (hS : MeasurableSet S) (cK : S ⊆ A.trace) :
   ∃ T : Set ℝ, MeasurableSet T /\ T ⊆ Set.Icc A.left A.right /\ A.param '' T = S := by
 classical
 let I := Set.Icc A.left A.right
 let g : ℝ -> ℂ := I.piecewise A.param (fun _ => 0)
 have hgm : Measurable g := A.continuousOn_param.measurable_piecewise
   continuous_const.continuousOn measurableSet_Icc
 let T := I ∩ g ⁻¹' S
 have hTm : MeasurableSet T := measurableSet_Icc.inter (hgm hS)
 refine ⟨T, hTm, Set.inter_subset_left, ?_⟩
 ext z
 constructor
 · rintro ⟨t, ht, rfl⟩
   have hh := ht.2
   simpa [g, Set.mem_preimage, ht.1] using hh
 · intro hz
   obtain ⟨t, ht, rfl⟩ := cK hz
   refine ⟨t, ⟨ht, ?_⟩, rfl⟩
   simpa [g, Set.mem_preimage, I, ht] using hz
theorem AnalyticArc.crofton_subset (A : AnalyticArc) (S : Set ℂ)
   (hS : MeasurableSet S) (cK : S ⊆ A.trace) :
   (∀ θ, AEMeasurable (ab S θ) volume) /\
     Measurable (fun θ : ℝ => ∫⁻ h : ℝ, ab S θ h) /\
     (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
       ab S θ h) = 2 * μH[1] S := by
 obtain ⟨T, hTm, hTI, hT⟩ := A.borel_subset_representation S hS cK
 have mF := A.injective.mono (Set.image_mono hTI)
 have np : ∀ z ∈ Complex.ofReal '' T, AnalyticAt ℂ A.map z :=
   fun z hz => A.analytic z (Set.image_mono hTI hz)
 rw [← hT]
 exact ⟨jc A.map T hTm mF np,
   iS A.map T hTm mF np,
   jK A.map A.left A.right T hTm hTI
     A.injective A.analytic A.derivative_ne_zero⟩
theorem gG (S : Set ℂ) (hS : MeasurableSet S)
   (A : ℕ -> AnalyticArc) (cN : S ⊆ ⋃ i, (A i).trace) :
   (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
     ab S θ h) = 2 * μH[1] S := by
 let T : ℕ -> Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
 have hTm (i : ℕ) : MeasurableSet (T i) :=
   hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
 have kh : Pairwise (fun i j => Disjoint (T i) (T j)) :=
   pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
     (fun _ => Set.inter_subset_right)
 have heq : (⋃ i, T i) = S := by
   rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left cN]
 have cK (i : ℕ) : T i ⊆ (A i).trace :=
   Set.inter_subset_right.trans (disjointed_subset _ i)
 have lR (i : ℕ) := (A i).crofton_subset (T i) (hTm i) (cK i)
 have h := kM T hTm kh (fun i => (lR i).1)
   (fun i => (lR i).2.1) (fun i => (lR i).2.2)
 simpa only [heq] using h
end EHP
end
section
open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal
namespace EHP
theorem gV (θ : ℝ) (z : ℂ) : |ak θ z| ≤ ‖z‖ := by
 have mM : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
   simpa only [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-θ)
 exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, mM, one_mul])
theorem AnalyticArc.projection_bound_subset (A : AnalyticArc) (S : Set ℂ)
   (hS : MeasurableSet S) (cK : S ⊆ A.trace) (θ : ℝ) :
   (∫⁻ h : ℝ, ab S θ h) ≤ μH[1] S := by
 obtain ⟨T, hTm, hTI, hT⟩ := A.borel_subset_representation S hS cK
 have mF := A.injective.mono (Set.image_mono hTI)
 have np : ∀ z ∈ Complex.ofReal '' T, AnalyticAt ℂ A.map z :=
   fun z hz => A.analytic z (Set.image_mono hTI hz)
 rw [← hT]
 change (∫⁻ h : ℝ, ab ((fun t : ℝ => A.map t) '' T) θ h) ≤
   μH[1] ((fun t : ℝ => A.map t) '' T)
 rw [ee A.map T hTm mF np,
   gz A.map A.left A.right T hTm hTI
     A.injective A.analytic A.derivative_ne_zero]
 apply lintegral_mono
 intro t
 exact (ENNReal.ofReal_le_ofReal (gV θ (deriv A.map t))).trans_eq
   (by simp [enorm_eq_nnnorm])
theorem eB
   (S : Set ℂ) (hS : MeasurableSet S) (A : ℕ -> AnalyticArc)
   (cN : S ⊆ ⋃ i, (A i).trace) :
   Measurable (fun θ : ℝ => ∫⁻ h : ℝ, ab S θ h) /\
     ∀ θ, (∫⁻ h : ℝ, ab S θ h) ≤ μH[1] S := by
 classical
 let T : ℕ -> Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
 have hTm (i : ℕ) : MeasurableSet (T i) :=
   hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
 have kh : Pairwise (fun i j => Disjoint (T i) (T j)) :=
   pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
     (fun _ => Set.inter_subset_right)
 have heq : (⋃ i, T i) = S := by
   rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left cN]
 have cK (i : ℕ) : T i ⊆ (A i).trace :=
   Set.inter_subset_right.trans (disjointed_subset _ i)
 have lR (i : ℕ) := (A i).crofton_subset (T i) (hTm i) (cK i)
 have lg (θ : ℝ) : (∫⁻ h : ℝ, ab S θ h) =
     ∑' i, ∫⁻ h : ℝ, ab (T i) θ h := by
   rw [← heq]
   simp_rw [dW T kh]
   exact lintegral_tsum (fun i => (lR i).1 θ)
 constructor
 · simp_rw [lg]
   exact Measurable.tsum (fun i => (lR i).2.1)
 · intro θ
   rw [lg, ← heq, measure_iUnion kh hTm]
   apply ENNReal.tsum_le_tsum
   intro i
   exact (A i).projection_bound_subset (T i) (hTm i) (cK i) θ
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem cG (θ h x : ℝ) :
   ak θ
     (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) = h := by
 unfold ak
 rw [← mul_assoc, ← Complex.exp_add]
 simp
theorem dT (θ h : ℝ) (z : ℂ)
   (hz : ak θ z = h) :
   ∃ x : ℝ, Complex.exp ((θ : ℂ) * Complex.I) *
     ((x : ℂ) + (h : ℂ) * Complex.I) = z := by
 let w := Complex.exp (-(θ : ℂ) * Complex.I) * z
 have him : w.im = h := hz
 refine ⟨w.re, ?_⟩
 rw [← him, Complex.re_add_im]
 dsimp [w]
 rw [← mul_assoc, ← Complex.exp_add]
 simp
theorem jJ {S T : Set ℂ} (hST : S ⊆ T) (θ h : ℝ) :
   ab S θ h ≤ ab T θ h := by
 apply ENat.toENNReal_mono
 exact Set.encard_mono (fun z hz => ⟨hST hz.1, hz.2⟩)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem kR (θ : ℝ) (z w : ℂ) :
   ak θ (z - w) = ak θ z - ak θ w := by
 simp [ak, mul_sub, Complex.sub_im]
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
def gw (p : ℂ[X]) : ℝ[X] :=
 Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.re (by simp)⟩
@[simp] theorem realPart_coeff (p : ℂ[X]) (j : ℕ) :
   (gw p).coeff j = (p.coeff j).re := rfl
theorem iL (p : ℂ[X]) : (gw p).natDegree ≤ p.natDegree := by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 simp [coeff_eq_zero_of_natDegree_lt hj]
theorem li (p : ℂ[X]) (x : ℝ) :
   (gw p).eval x = (p.eval (x : ℂ)).re := by
 rw [eval_eq_sum_range' ((iL p).trans_lt (Nat.lt_succ_self _)),
   eval_eq_sum_range]
 simp only [realPart_coeff, Complex.re_sum, ← Complex.ofReal_pow,
   Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero]
def aI (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
 let q := p.comp (C u * X + C (u * (h : ℂ) * Complex.I))
 gw q ^ 2 + dl q ^ 2 - 1
theorem fk (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
   (aI p u h).eval x =
     ‖p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2 - 1 := by
 simp only [aI, eval_sub, eval_add, eval_pow, eval_one, li, jU]
 have H := Complex.normSq_eq_norm_sq
   ((p.comp (C u * X + C (u * (h : ℂ) * Complex.I))).eval (x : ℂ))
 simp only [Complex.normSq_apply] at H
 have he : (p.comp (C u * X + C (u * (h : ℂ) * Complex.I))).eval (x : ℂ) =
     p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
   simp only [eval_comp, eval_add, eval_mul, Polynomial.eval_C, Polynomial.eval_X]
   congr 1
   ring
 rw [he] at H ⊢
 nlinarith
theorem aN (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
   (aI p u h).natDegree ≤ 2 * p.natDegree /\
     (aI p u h).coeff (2 * p.natDegree) = 1 := by
 let q := p.comp (C u * X + C (u * (h : ℂ) * Complex.I))
 have hq : q.natDegree ≤ p.natDegree := by
   refine natDegree_comp_le.trans ?_
   have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 := natDegree_linear_le
   simpa only [Nat.mul_one] using Nat.mul_le_mul_left p.natDegree hl
 have hre : (gw q).natDegree ≤ p.natDegree := (iL q).trans hq
 have him : (dl q).natDegree ≤ p.natDegree := (fT q).trans hq
 have hu0 : u ≠ 0 := by intro he; simp only [he, norm_zero, zero_ne_one] at hu
 have lV : q.coeff p.natDegree = u ^ p.natDegree := by
   have H := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
     (by rw [natDegree_linear (b := u * (h : ℂ) * Complex.I) hu0]; decide)
   simpa only [natDegree_linear (b := u * (h : ℂ) * Complex.I) hu0, Nat.mul_one,
     hp.leadingCoeff, leadingCoeff_linear hu0, one_mul] using H
 constructor
 · change (gw q ^ 2 + dl q ^ 2 - 1).natDegree ≤ 2 * p.natDegree
   apply (natDegree_sub_le _ _).trans
   apply max_le
   · apply (natDegree_add_le _ _).trans
     apply max_le <;> apply natDegree_pow_le.trans <;> omega
   · simp
 · change (gw q ^ 2 + dl q ^ 2 - 1).coeff _ = 1
   rw [coeff_sub, coeff_add, coeff_pow_of_natDegree_le hre,
     coeff_pow_of_natDegree_le him, realPart_coeff, imaginaryPart_coeff, lV,
     coeff_one, if_neg (by omega), sub_zero]
   have H := Complex.normSq_eq_norm_sq (u ^ p.natDegree)
   rw [norm_pow, hu, one_pow, one_pow] at H
   simpa only [Complex.normSq_apply, ← pow_two] using H
theorem kF (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
   {x : ℝ | ‖p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}.Finite /\
   {x : ℝ | ‖p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}.ncard ≤
     2 * p.natDegree := by
 classical
 obtain ⟨eC, lV⟩ := aN p hp hn u hu h
 have hne : aI p u h ≠ 0 := by
   intro he
   simp only [he, coeff_zero, zero_ne_one] at lV
 have on : {x : ℝ | ‖p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1} =
     ((aI p u h).roots.toFinset : Set ℝ) := by
   ext x
   simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne,
     IsRoot, fk]
   have H := norm_nonneg (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)))
   constructor <;> intro he <;> nlinarith
 rw [on]
 refine ⟨Finset.finite_toSet _, ?_⟩
 rw [Set.ncard_coe_finset]
 exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans eC)
theorem ds (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) (θ h : ℝ) :
   ab (lemniscate p) θ h ≤ 2 * p.natDegree := by
 let u := Complex.exp ((θ : ℂ) * Complex.I)
 let g : ℝ -> ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * Complex.I)
 let T := {x : ℝ | ‖p.eval (g x)‖ = 1}
 have hgi : Function.Injective g := by
   intro x y hxy
   exact Complex.ofReal_injective (add_right_cancel (mul_left_cancel₀ (Complex.exp_ne_zero _) hxy))
 have heq : {z | z ∈ lemniscate p /\ ak θ z = h} = g '' T := by
   ext z
   constructor
   · rintro ⟨hpz, lD⟩
     obtain ⟨x, hx⟩ := dT θ h z lD
     exact ⟨x, by simpa only [T, g, u, Set.mem_ofPred_eq, hx, lemniscate] using hpz, hx⟩
   · rintro ⟨x, hx, rfl⟩
     exact ⟨hx, cG θ h x⟩
 obtain ⟨bY, lj⟩ := kF p hp hn u
   (Complex.norm_exp_ofReal_mul_I θ) h
 unfold ab
 rw [heq, hgi.encard_image, ← bY.cast_ncard_eq]
 exact_mod_cast lj
end EHP
end
section
open Polynomial Complex
namespace EHP
theorem lh (p : ℂ[X]) :
   (gw p).derivative = gw p.derivative := by
 ext j
 simp [coeff_derivative, mul_re]
theorem kt (p : ℂ[X]) :
   (dl p).derivative = dl p.derivative := by
 ext j
 simp [coeff_derivative, mul_im]
theorem jM (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
   (aI p u h).derivative.eval x =
     2 * ((p.eval (u * ((x : ℂ) + (h : ℂ) * I))).re *
         (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u).re +
       (p.eval (u * ((x : ℂ) + (h : ℂ) * I))).im *
         (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u).im) := by
 let q := p.comp (C u * X + C (u * (h : ℂ) * I))
 have he : q.eval (x : ℂ) = p.eval (u * ((x : ℂ) + (h : ℂ) * I)) := by
   simp only [q, eval_comp, eval_add, eval_mul, Polynomial.eval_C, Polynomial.eval_X]
   congr 1
   ring
 have hd : q.derivative.eval (x : ℂ) =
     p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u := by
   simp only [q, derivative_comp, derivative_add, derivative_mul, derivative_C,
     derivative_X, zero_mul, mul_one, add_zero, eval_mul, eval_comp, eval_add, Polynomial.eval_C, Polynomial.eval_X,
     zero_add]
   rw [show u * (x : ℂ) + u * (h : ℂ) * I = u * ((x : ℂ) + (h : ℂ) * I) by ring]
   exact mul_comm _ _
 change (gw q ^ 2 + dl q ^ 2 - 1).derivative.eval x = _
 simp only [derivative_sub, derivative_add, derivative_pow, derivative_one,
   lh, kt, eval_sub, eval_add, eval_mul,
   Polynomial.eval_C, eval_pow, eval_zero, li, jU, he, hd]
 norm_num
 ring
theorem ku (p : ℂ[X]) (u : ℂ) (h x : ℝ)
   (hz : ‖p.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ = 1)
   (hd : (aI p u h).derivative.eval x = 0) :
   (I * (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) /
     p.eval (u * ((x : ℂ) + (h : ℂ) * I))) * u).im = 0 := by
 let v := p.eval (u * ((x : ℂ) + (h : ℂ) * I))
 let k := p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u
 have hn : normSq v = 1 := by rw [normSq_eq_norm_sq]; simp only [v, hz, one_pow]
 have he : I * (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) / v) * u =
     I * (k / v) := by dsimp [k]; ring
 change (I * (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) / v) * u).im = 0
 rw [he]
 simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_re, hn, div_one]
 rw [jM] at hd
 change 2 * (v.re * k.re + v.im * k.im) = 0 at hd
 nlinarith
theorem fX (θ : ℝ) (a b : ℂ)
   (hab : a * b = 1) (ha : (a * exp ((θ : ℂ) * I)).im = 0) :
   ak θ b = 0 := by
 have ha0 : a ≠ 0 := by intro h; simp [h] at hab
 have hb : b = a⁻¹ := by apply (mul_left_cancel₀ ha0); rw [hab, mul_inv_cancel₀ ha0]
 have he : exp (-(θ : ℂ) * I) = (exp ((θ : ℂ) * I))⁻¹ := by
   rw [neg_mul, exp_neg]
 rw [ak, hb, he, ← mul_inv_rev, inv_im, ha]
 simp
end EHP
end
section
open Polynomial
namespace EHP
theorem dI (p : ℂ[X]) (hp : p.Monic)
   (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (v : ℂ)
   (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ -> p.eval ζ = v) :
   p = X ^ p.natDegree + C v := by
 have lG : 0 < p.natDegree := by omega
 have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr lG.ne'
 obtain ⟨z₀, hz₀⟩ := fz p hp lG v hv
 have cK : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
 change p.coeff (p.natDegree - 1) = 0 at hc
 have lt : (p - C v).nextCoeff = 0 := by
   rw [nextCoeff_of_natDegree_pos (by simpa using lG), natDegree_sub_C,
     coeff_sub, coeff_C]
   simp [show p.natDegree - 1 ≠ 0 by omega, hc]
 have hh := congrArg Polynomial.nextCoeff cK
 rw [lt, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
   nsmul_eq_mul] at hh
 have hz : z₀ = 0 := by
   have lN : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
   exact neg_eq_zero.mp ((mul_eq_zero.mp lN).resolve_left hn₀)
 simpa [hz] using hz₀
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem cx (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hP : ∀ k, (P k).Monic)
   (eC : ∀ k, (P k).natDegree = p.natDegree)
   (dC : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   {a : ℂ} (ha : p.eval a = 0) :
   ∃ z : ℕ -> ℂ, (∀ k, (P k).eval (z k) = 0) /\ Tendsto z atTop (𝓝 a) := by
 classical
 let e : ℕ -> (Fin (p.natDegree + 1) -> ℂ) :=
   fun k j => (P k).coeff j - p.coeff j
 let δ : ℕ -> ℝ := fun k => ‖e k‖ + 1 / ((k : ℝ) + 1)
 have hδpos : ∀ k, 0 < δ k := by
   intro k
   dsimp [δ]
   positivity
 have he : Tendsto e atTop (𝓝 0) := by
   apply tendsto_pi_nhds.mpr
   intro j
   simpa [e] using (dC j).sub (tendsto_const_nhds (x := p.coeff j))
 have hδ : Tendsto δ atTop (𝓝 0) := by
   simpa [δ] using he.norm.add tendsto_one_div_add_atTop_nhds_zero_nat
 have mx : ∀ k j, ‖(P k).coeff j - p.coeff j‖ < δ k := by
   intro k j
   by_cases hj : j < p.natDegree + 1
   · have hle : ‖(P k).coeff j - p.coeff j‖ ≤ ‖e k‖ :=
       norm_le_pi_norm (e k) ⟨j, hj⟩
     exact hle.trans_lt (lt_add_of_pos_right _ (by positivity))
   · have hlt : p.natDegree < j := by omega
     rw [coeff_eq_zero_of_natDegree_lt (by rw [eC k]; exact hlt),
       coeff_eq_zero_of_natDegree_lt hlt, sub_self, norm_zero]
     exact hδpos k
 have hx : ∀ k, ∃ z ∈ (P k).roots,
     ‖a - z‖ < ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1 := by
   intro k
   exact exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hδpos k) ha hp (hP k)
     (eC k) (mx k) (IsAlgClosed.splits _)
 choose z hz hb using hx
 refine ⟨z, fun k => (mem_roots (hP k).ne_zero).mp (hz k), ?_⟩
 have hn : p.natDegree ≠ 0 := by
   intro h
   have hp1 := (hp.natDegree_eq_zero).mp h
   simp [hp1] at ha
 have fJ : 0 < (p.natDegree : ℝ)⁻¹ := by positivity
 have my : Tendsto
     (fun k => ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1)
     atTop (𝓝 0) := by
   have hm : Tendsto (fun k => ((p.natDegree : ℝ) + 1) * δ k) atTop (𝓝 0) := by
     simpa using (tendsto_const_nhds (x := (p.natDegree : ℝ) + 1)).mul hδ
   have h := (Real.continuousAt_rpow_const 0 (p.natDegree : ℝ)⁻¹
     (Or.inr fJ.le)).tendsto.comp hm
   simpa [Real.zero_rpow fJ.ne'] using h.mul_const (max ‖a‖ 1)
 apply tendsto_iff_norm_sub_tendsto_zero.mpr
 exact squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa [norm_sub_rev] using (hb k).le)
   my
theorem dP (P : ℕ -> ℂ[X]) (p : ℂ[X]) (n : ℕ)
   (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (z : ℕ -> ℂ) (a : ℂ) (hz : Tendsto z atTop (𝓝 a)) :
   Tendsto (fun k => (P k).eval (z k)) atTop (𝓝 (p.eval a)) := by
 have he : ∀ k, (P k).eval (z k) =
     ∑ j ∈ Finset.range (n + 1), (P k).coeff j * z k ^ j :=
   fun k => eval_eq_sum_range' ((hP k).trans_lt (Nat.lt_succ_self n)) _
 simp_rw [he, eval_eq_sum_range' (hp.trans_lt (Nat.lt_succ_self n))]
 exact tendsto_finsetSum _ fun j _ => (hc j).mul (hz.pow j)
def as (p : ℂ[X]) : ℂ[X] :=
 C (p.natDegree : ℂ)⁻¹ * p.derivative
theorem be (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
   (as p).Monic := by
 have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
 simp [as, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]
theorem aZ (p : ℂ[X]) (hn : 0 < p.natDegree) :
   (as p).natDegree = p.natDegree - 1 := by
 have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
 rw [as, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]
theorem bq (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
   (as p).eval ζ = 0 ↔ IsCriticalPoint p ζ := by
 have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
 simp [as, IsCriticalPoint, hnz]
theorem bF (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
   (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   {ζ : ℂ} (hζ : IsCriticalPoint p ζ) :
   ∃ z : ℕ -> ℂ, (∀ k, IsCriticalPoint (P k) (z k)) /\ Tendsto z atTop (𝓝 ζ) := by
 have hkn : ∀ k, 0 < (P k).natDegree := fun k => by rw [hd k]; exact hn
 obtain ⟨z, hz, gP⟩ := cx
   (as p) (fun k => as (P k))
   (be p hp hn)
   (fun k => be (P k) (hP k) (hkn k))
   (fun k => by rw [aZ _ (hkn k),
     aZ _ hn, hd k])
   (fun j => by
     simp only [as, coeff_C_mul, coeff_derivative, hd]
     exact tendsto_const_nhds.mul ((hc (j + 1)).mul tendsto_const_nhds))
   ((bq p hn ζ).mpr hζ)
 exact ⟨z, fun k => (bq (P k) (hkn k) (z k)).mp (hz k),
   gP⟩
theorem bG (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
   (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (M : ℕ -> ℝ) (m : ℝ) (hlimM : Tendsto M atTop (𝓝 m))
   (hM : ∀ k ζ, IsCriticalPoint (P k) ζ -> ‖(P k).eval ζ‖ ≤ M k)
   {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ m := by
 obtain ⟨z, hz, gP⟩ := bF
   p P hp hn hP hd hc hζ
 have he := dP P p p.natDegree
   (fun k => (hd k).le) le_rfl hc z ζ gP
 exact le_of_tendsto_of_tendsto he.norm hlimM
   (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))
theorem cZ (p : ℂ[X]) (P : ℕ -> ℂ[X])
   (hp : p.Monic) (hn : 2 ≤ p.natDegree) (bA : IsCentered p)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (M : ℕ -> ℝ) (hlimM : Tendsto M atTop (𝓝 0))
   (hM : ∀ k ζ, IsCriticalPoint (P k) ζ -> ‖(P k).eval ζ‖ ≤ M k) :
   p = X ^ p.natDegree := by
 have gf : ∀ ζ, IsCriticalPoint p ζ -> p.eval ζ = 0 := by
   intro ζ hζ
   exact norm_eq_zero.mp (le_antisymm
     (bG p P hp (by omega) hP hd hc M 0
       hlimM hM hζ) (norm_nonneg _))
 simpa using dI p hp hn bA 0 gf
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def aa (n : ℕ) (a : Fin n -> ℂ) : ℂ[X] :=
 X ^ n + Polynomial.ofFn n a
theorem az (n : ℕ) (a : Fin n -> ℂ) :
   (aa n a).Monic := by
 apply (monic_X_pow n).add_of_left
 simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem af (n : ℕ) (a : Fin n -> ℂ) :
   (aa n a).natDegree = n := by
 rw [aa, natDegree_add_eq_left_of_degree_lt]
 · simp
 · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem aq (n : ℕ) (a : Fin n -> ℂ) (j : Fin n) :
   (aa n a).coeff j = a j := by
 simp [aa, coeff_X_pow, j.isLt.ne, Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt]
theorem ay (n : ℕ) (a : Fin n -> ℂ) (j : ℕ)
   (hj : n ≤ j) :
   (aa n a).coeff j = if j = n then 1 else 0 := by
 simp [aa, Polynomial.ofFn_coeff_eq_zero_of_ge a hj, coeff_X_pow]
theorem continuous_monicFromCoefficients_coeff (n j : ℕ) :
   Continuous (fun a : Fin n -> ℂ => (aa n a).coeff j) := by
 by_cases hj : j < n
 · have he : (fun a : Fin n -> ℂ => (aa n a).coeff j) =
       fun a => a ⟨j, hj⟩ := by
     funext a
     exact aq n a ⟨j, hj⟩
   rw [he]
   exact continuous_apply _
 · have he : (fun a : Fin n -> ℂ => (aa n a).coeff j) =
       fun _ => if j = n then 1 else 0 := by
     funext a
     exact ay n a j (by omega)
   rw [he]
   exact continuous_const
theorem aG (n : ℕ) (hn : 0 < n) (a : Fin n -> ℂ) :
   IsCentered (aa n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
 rw [IsCentered, af]
 exact congrArg (fun z : ℂ => z = 0)
   (aq n a ⟨n - 1, by omega⟩) |>.to_iff
theorem cX (n : ℕ) (a : Fin n -> ℂ) :
   aa n a = X ^ n ↔ a = 0 := by
 constructor
 · intro h
   funext j
   have hc := congrArg (fun p : ℂ[X] => p.coeff j) h
   rw [aq] at hc
   simpa [coeff_X_pow, j.isLt.ne] using hc
 · rintro rfl
   simp [aa]
theorem ct (p : ℂ[X]) (hp : p.Monic) :
   aa p.natDegree (Polynomial.toFn p.natDegree p) = p := by
 ext j
 by_cases hj : j < p.natDegree
 · rw [aq _ _ ⟨j, hj⟩]
   rfl
 · rw [ay _ _ j (by omega)]
   by_cases h : j = p.natDegree
   · subst j
     simp [hp.coeff_natDegree]
   · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
     simp [h]
def em (n : ℕ) (M : ℝ) : Set (Fin n -> ℂ) :=
 {a | IsCentered (aa n a) /\
   ∀ ζ, IsCriticalPoint (aa n a) ζ ->
     ‖(aa n a).eval ζ‖ ≤ M}
theorem di (n : ℕ) (hn : 2 ≤ n) :
   ∃ ε : ℝ, 0 < ε /\ ∀ a : Fin n -> ℂ,
     IsCentered (aa n a) -> ‖a‖ = 1 ->
     ∃ ζ : ℂ, IsCriticalPoint (aa n a) ζ /\
       ε < ‖(aa n a).eval ζ‖ := by
 classical
 by_contra! h
 have hex : ∀ k : ℕ, ∃ a : Fin n -> ℂ,
     IsCentered (aa n a) /\ ‖a‖ = 1 /\
     ∀ ζ, IsCriticalPoint (aa n a) ζ ->
       ‖(aa n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
   intro k
   exact h (1 / ((k : ℝ) + 1)) (by positivity)
 choose a hac han hab using hex
 obtain ⟨v, hv, φ, hφ, gP⟩ := (isCompact_sphere (0 : Fin n -> ℂ) 1).tendsto_subseq
   (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
 have dC : ∀ j, Tendsto
     (fun k => (aa n (a (φ k))).coeff j) atTop
     (𝓝 ((aa n v).coeff j)) :=
   fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp gP
 have bA : IsCentered (aa n v) := by
   change (aa n v).coeff ((aa n v).natDegree - 1) = 0
   rw [af]
   have hz : ∀ k, (aa n (a (φ k))).coeff (n - 1) = 0 := by
     intro k
     simpa [IsCentered, af] using hac (φ k)
   exact tendsto_nhds_unique (dC (n - 1))
     (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
 have heq : aa n v = X ^ n := by
   have lT := cZ
     (aa n v) (fun k => aa n (a (φ k)))
     (az n v) (by simpa only [af])
     bA (fun k => az n (a (φ k)))
     (fun k => by simp only [af]) dC
     (fun k => 1 / ((φ k : ℝ) + 1))
     (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
     (fun k => hab (φ k))
   simpa only [af] using lT
 have mh := (cX n v).mp heq
 simp [mh] at hv
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def ao (n : ℕ) (s : ℝ) (a : Fin n -> ℂ) : Fin n -> ℂ :=
 fun j => (s : ℂ) ^ (n - j.val) * a j
@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n -> ℂ) :
   ao n 0 a = 0 := by
 funext j
 simp [ao, show n - j.val ≠ 0 by omega]
@[simp] theorem scaledCoefficients_one (n : ℕ) (a : Fin n -> ℂ) :
   ao n 1 a = a := by
 funext j
 simp [ao]
theorem dX (n : ℕ) (a : Fin n -> ℂ) :
   Continuous (fun s : ℝ => ao n s a) := by
 apply continuous_pi
 intro j
 exact (Complex.continuous_ofReal.pow _).mul continuous_const
theorem ej (n : ℕ) (hn : 0 < n) (s : ℝ) (a : Fin n -> ℂ)
   (hc : IsCentered (aa n a)) :
   IsCentered (aa n (ao n s a)) := by
 rw [aG n hn] at hc ⊢
 simp [ao, hc]
theorem cb (n : ℕ) (s : ℝ) (hs : s ≠ 0)
   (a : Fin n -> ℂ) :
   aa n (ao n s a) =
     C ((s : ℂ) ^ n) * (aa n a).comp (C (s : ℂ)⁻¹ * X) := by
 have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
 ext j
 rw [coeff_C_mul, comp_C_mul_X_coeff]
 by_cases hj : j < n
 · rw [aq n (ao n s a) ⟨j, hj⟩,
     aq n a ⟨j, hj⟩]
   simp only [ao, pow_sub₀ _ hsc hj.le, inv_pow]
   ring
 · rw [ay n _ j (by omega),
     ay n _ j (by omega)]
   split_ifs with h
   · subst j
     simp [inv_pow, pow_ne_zero n hsc]
   · simp
theorem de (n : ℕ) (s : ℝ) (hs : 0 < s)
   (a : Fin n -> ℂ) (M : ℝ)
   (hM : ∀ ζ, IsCriticalPoint (aa n a) ζ ->
     ‖(aa n a).eval ζ‖ ≤ M) :
   ∀ ζ, IsCriticalPoint (aa n (ao n s a)) ζ ->
     ‖(aa n (ao n s a)).eval ζ‖ ≤ s ^ n * M := by
 intro ζ hζ
 have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
 rw [IsCriticalPoint, cb n s hs.ne',
   derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp] at hζ
 have gf : IsCriticalPoint (aa n a) ((s : ℂ)⁻¹ * ζ) := by
   simpa [IsCriticalPoint, hsc] using hζ
 rw [cb n s hs.ne', eval_mul, Polynomial.eval_C, eval_comp,
   eval_mul, Polynomial.eval_C, Polynomial.eval_X, norm_mul, norm_pow,
   Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
 exact mul_le_mul_of_nonneg_left (hM _ gf) (pow_nonneg hs.le n)
theorem cE (n : ℕ) (a : Fin n -> ℂ) (ha : 1 < ‖a‖) :
   ∃ s : ℝ, 0 < s /\ s ≤ 1 /\ ‖ao n s a‖ = 1 := by
 have eQ := (dX n a).norm
 have hm : (1 : ℝ) ∈ Set.Icc (‖ao n 0 a‖) (‖ao n 1 a‖) := by
   simp only [scaledCoefficients_zero, norm_zero, scaledCoefficients_one, Set.mem_Icc]
   exact ⟨by norm_num, ha.le⟩
 obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
   eQ.continuousOn hm
 refine ⟨s, lt_of_le_of_ne hs.1 ?_, hs.2, he⟩
 intro hz
 simp [← hz] at he
theorem cW (n : ℕ) (s : ℝ) (hs : 0 < s)
   (hs1 : s ≤ 1) (a : Fin n -> ℂ) (ci : ‖ao n s a‖ = 1) :
   ‖a‖ ≤ (s ^ n)⁻¹ := by
 apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
 intro j
 have hle := norm_le_pi_norm (ao n s a) j
 rw [ci] at hle
 have hc : s ^ (n - j.val) * ‖a j‖ ≤ 1 := by
   simpa [ao, norm_mul, norm_pow, Complex.norm_real,
     Real.norm_eq_abs, abs_of_pos hs] using hle
 have hp : s ^ n ≤ s ^ (n - j.val) := pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le _ _)
 rw [inv_eq_one_div]
 apply (le_div_iff₀ (pow_pos hs n)).mpr
 nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (a j))]
theorem bN (n : ℕ) (hn : 2 ≤ n) (M : ℝ) :
   ∃ B : ℝ, ∀ a ∈ em n M, ‖a‖ ≤ B := by
 obtain ⟨ε, hε, hgap⟩ := di n hn
 refine ⟨max 1 (M / ε), ?_⟩
 intro a ha
 by_cases ha1 : ‖a‖ ≤ 1
 · exact ha1.trans (le_max_left _ _)
 · obtain ⟨s, hs, hs1, ci⟩ := cE n a (lt_of_not_ge ha1)
   obtain ⟨ζ, hζ, hζgap⟩ := hgap (ao n s a)
     (ej n (by omega) s a ha.1) ci
   have hb := de n s hs a M ha.2 ζ hζ
   have hεM : ε < s ^ n * M := hζgap.trans_le hb
   have lo : (s ^ n)⁻¹ ≤ M / ε := by
     apply (le_div_iff₀ hε).mpr
     apply (mul_le_mul_iff_right₀ (pow_pos hs n)).mp
     simpa [mul_assoc, mul_comm, mul_left_comm, pow_ne_zero n hs.ne'] using hεM.le
   exact (cW n s hs hs1 a ci).trans
     (lo.trans (le_max_right _ _))
end EHP
end
section
open Polynomial
namespace EHP
def deformationQuotient (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative
def ad (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative
theorem fV (p : ℂ[X]) :
   p ^ 2 = p.derivative * deformationQuotient p + ad p := by
 exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm
theorem dj (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
   (ad p).natDegree < p.natDegree - 1 := by
 have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
 simpa [ad, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd
end EHP
end
section
open Polynomial
namespace EHP
def aE (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
 X ^ n + Polynomial.ofFn n (fun j => MvPolynomial.X j)
theorem fM (n : ℕ) : (aE n).Monic := by
 apply (monic_X_pow n).add_of_left
 simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
   (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem eT (n : ℕ) : (aE n).natDegree = n := by
 rw [aE, natDegree_add_eq_left_of_degree_lt]
 · simp
 · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
     (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem aL (n : ℕ) (a : Fin n -> ℂ) :
   (aE n).map (MvPolynomial.eval a) = aa n a := by
 ext j
 by_cases hj : j < n
 · simp [aE, aa, coeff_X_pow, hj.ne,
     Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
 · simp [aE, aa,
     Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : n ≤ j)]
def ax (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
 C (MvPolynomial.C (n : ℂ)⁻¹) * (aE n).derivative
theorem aF (n : ℕ) (hn : 0 < n) :
   (ax n).Monic := by
 apply monic_C_mul_of_mul_leadingCoeff_eq_one
 rw [leadingCoeff_derivative, (fM n).leadingCoeff,
   eT, one_mul]
 have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
 simpa only [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ),
   ← map_mul, inv_mul_cancel₀ hnc, map_one]
theorem aw (n : ℕ) (a : Fin n -> ℂ) :
   (ax n).map (MvPolynomial.eval a) =
     C (n : ℂ)⁻¹ * (aa n a).derivative := by
 simp only [ax, Polynomial.map_mul, Polynomial.map_C,
   MvPolynomial.eval_C, ← derivative_map, aL]
theorem fO (p q : ℂ[X]) (a : ℂ) (ha : a ≠ 0) :
   p % (C a * q) = p % q := by
 rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div, div_C_mul]
 congr 1
 rw [mul_assoc, mul_left_comm q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
def bC (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
 (G.map MvPolynomial.C).comp (aE n) %ₘ ax n
theorem cL (n : ℕ) (hn : 0 < n)
   (G : ℂ[X]) (a : Fin n -> ℂ) :
   (bC n G).map (MvPolynomial.eval a) =
     G.comp (aa n a) % (aa n a).derivative := by
 rw [bC, map_modByMonic _ (aF n hn)]
 have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
   ext j
   simp
 rw [Polynomial.map_comp, hg, aL,
   aw]
 have mo : (C (n : ℂ)⁻¹ * (aa n a).derivative).Monic := by
   rw [← aw n a]
   exact (aF n hn).map (MvPolynomial.eval a)
 rw [modByMonic_eq_mod _ mo]
 exact fO _ _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
theorem dM (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
   AnalyticOnNhd ℂ
     (fun a : Fin n -> ℂ =>
       (G.comp (aa n a) % (aa n a).derivative).coeff j)
     Set.univ := by
 have h := AnalyticOnNhd.eval_mvPolynomial ((bC n G).coeff j)
 convert h using 1
 all_goals try with_reducible_and_instances rfl
 funext a
 have he := congrArg (fun p : ℂ[X] => p.coeff j)
   (cL n hn G a)
 simpa only [coeff_map] using he.symm
end EHP
end
section
open Polynomial
namespace EHP
def aX (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
 C (MvPolynomial.C (n : ℂ)⁻¹) *
   ((G.map MvPolynomial.C).comp (aE n) /ₘ ax n)
theorem aY (n : ℕ) (hn : 0 < n)
   (G : ℂ[X]) (a : Fin n -> ℂ) :
   (aX n G).map (MvPolynomial.eval a) =
     G.comp (aa n a) / (aa n a).derivative := by
 rw [aX, Polynomial.map_mul, Polynomial.map_C,
   MvPolynomial.eval_C, map_divByMonic _ (aF n hn)]
 have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
   ext j
   simp
 rw [Polynomial.map_comp, hg, aL,
   aw]
 have mo : (C (n : ℂ)⁻¹ * (aa n a).derivative).Monic := by
   rw [← aw n a]
   exact (aF n hn).map (MvPolynomial.eval a)
 rw [divByMonic_eq_div _ mo, div_C_mul, inv_inv, ← mul_assoc, ← C_mul,
   inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), C_1, one_mul]
theorem bS (n : ℕ) (Q : (MvPolynomial (Fin n) ℂ)[X]) :
   AnalyticOnNhd ℂ
     (fun x : (Fin n -> ℂ) × ℂ => (Q.map (MvPolynomial.eval x.1)).eval x.2)
     Set.univ := by
 induction Q using Polynomial.induction_on' with
 | add p q hp hq =>
     simpa only [Polynomial.map_add, eval_add, Pi.add_apply] using! hp.add hq
 | monomial j a =>
     have ha := AnalyticOnNhd.eval_continuousLinearMap
       (ContinuousLinearMap.fst ℂ (Fin n -> ℂ) ℂ) a
     have hz : AnalyticOnNhd ℂ (fun x : (Fin n -> ℂ) × ℂ => x.2) Set.univ :=
       fun x _ => (ContinuousLinearMap.snd ℂ (Fin n -> ℂ) ℂ).analyticAt x
     simpa only [map_monomial, eval_monomial, Pi.pow_apply] using! ha.mul (hz.pow j)
theorem cU (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
   AnalyticOnNhd ℂ
     (fun x : (Fin n -> ℂ) × ℂ =>
       (G.comp (aa n x.1) /
         (aa n x.1).derivative).eval x.2) Set.univ := by
 simpa only [aY n hn G] using
   bS n (aX n G)
end EHP
end
section
open MvPolynomial
open scoped BigOperators
namespace EHP
theorem jd {σ : Type*} [Fintype σ]
   (P : MvPolynomial σ ℂ) (f : ℂ -> σ -> ℂ) (f' : σ -> ℂ) (z : ℂ)
   (hf : ∀ i, HasDerivAt (fun t => f t i) (f' i) z) :
   HasDerivAt (fun t => MvPolynomial.eval (f t) P)
     (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z := by
 classical
 induction P using MvPolynomial.induction_on with
 | C a => simpa only [MvPolynomial.eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
     using hasDerivAt_const z a
 | add P Q hP hQ =>
   change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
     (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
   change HasDerivAt (fun t => MvPolynomial.eval (f t) Q)
     (∑ i, MvPolynomial.eval (f z) (pderiv i Q) * f' i) z at hQ
   simpa only [map_add, add_mul, Finset.sum_add_distrib] using! HasDerivAt.add hP hQ
 | mul_X P j hP =>
   change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
     (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
   have nT (i : σ) : MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i =
       MvPolynomial.eval (f z) (pderiv i P) * f' i * f z j +
         if i = j then MvPolynomial.eval (f z) P * f' j else 0 := by
     by_cases hij : i = j
     · subst i
       simp only [pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, pderiv_X_self, map_one,
         mul_one, ite_true, eq_self]
       ring
     · simp only [pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, pderiv_X_of_ne (Ne.symm hij),
         map_zero, mul_zero, add_zero, if_neg hij]
       ring
   have lg : (∑ i, MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i) =
       (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) * f z j +
         MvPolynomial.eval (f z) P * f' j := by
     simp_rw [nT]
     rw [Finset.sum_add_distrib, ← Finset.sum_mul]
     simp
   simpa only [map_mul, MvPolynomial.eval_X, lg] using! HasDerivAt.mul hP (hf j)
def ai (P : MvPolynomial (Fin 2) ℂ) (t y : ℂ) : ℂ :=
 MvPolynomial.eval ![t, y] P
theorem cR (P : MvPolynomial (Fin 2) ℂ)
   (t y : ℂ -> ℂ) (t' y' z : ℂ)
   (ht : HasDerivAt t t' z) (hy : HasDerivAt y y' z) :
   HasDerivAt (fun w => ai P (t w) (y w))
     (ai (pderiv 0 P) (t z) (y z) * t' +
       ai (pderiv 1 P) (t z) (y z) * y') z := by
 have H := jd P (fun w => ![t w, y w]) ![t', y'] z
   (fun i => by fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption)
 simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ai] using H
theorem bp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
   (P : MvPolynomial (Fin 2) ℂ) (t y : E -> ℂ) (z : E)
   (ht : AnalyticAt ℂ t z) (hy : AnalyticAt ℂ y z) :
   AnalyticAt ℂ (fun w => ai P (t w) (y w)) z := by
 apply AnalyticAt.aeval_mvPolynomial
 intro i
 fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption
theorem gK (P : MvPolynomial (Fin 2) ℂ) :
   Continuous (fun x : ℂ × ℂ => ai P x.1 x.2) := by
 apply continuous_iff_continuousAt.mpr
 intro x
 exact (bp P Prod.fst Prod.snd x
   ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x)
   ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x)).continuousAt
end EHP
end
section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
theorem fd (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) (w : ℂ) : (p - C w).Monic :=
 hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
theorem jr (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) (C₀ : ℝ) (hC : 0 ≤ C₀)
   (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ 1) :
   ‖z‖ ≤ C₀ + 2 := by
 let q := p - C (p.eval z)
 let B : ℝ≥0 := ⟨C₀ + 1, by positivity⟩
 have hq : q.Monic := fd p hp hn _
 have hd : q.natDegree = p.natDegree := natDegree_sub_C
 have dC (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
   apply NNReal.coe_le_coe.mp
   change ‖q.coeff j‖ ≤ C₀ + 1
   have H := hc j (by simpa only [hd] using hj)
   dsimp [q]
   rw [coeff_sub, coeff_C]
   split_ifs with hj0
   · exact (norm_sub_le _ _).trans (add_le_add H hz)
   · simpa only [sub_zero] using H.trans (by linarith)
 have hcb : q.cauchyBound ≤ B + 1 := by
   simp only [cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
   exact add_le_add (Finset.sup_le (fun j hj => dC j (Finset.mem_range.mp hj))) le_rfl
 have ll : q.IsRoot z := by simp [q, IsRoot]
 have H := (ll.norm_lt_cauchyBound hq.ne_zero).le.trans hcb
 have HR : ‖z‖ ≤ (B : ℝ) + 1 := by exact_mod_cast H
 change ‖z‖ ≤ (C₀ + 1) + 1 at HR
 linarith
theorem cp (P : ℕ -> ℂ[X]) (p : ℂ[X]) (n : ℕ)
   (hn : 0 < n) (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = n)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
   ∃ B : ℝ, 0 < B /\ ∀ k z, z ∈ lemniscate (P k) -> ‖z‖ ≤ B := by
 let a : ℕ -> Fin n -> ℂ := fun k j => (P k).coeff j
 have ha : Tendsto a atTop (𝓝 (fun j : Fin n => p.coeff j)) :=
   tendsto_pi_nhds.mpr (fun j => hc j)
 obtain ⟨C₀, hC, aC⟩ := ha.cauchySeq.isBounded_range.exists_pos_norm_le
 refine ⟨C₀ + 2, by linarith, ?_⟩
 intro k z hz
 apply jr (P k) (hP k) (by rw [hd k]; exact hn) C₀ hC.le
 · intro j hj
   have hjn : j < n := by rwa [hd k] at hj
   exact (norm_le_pi_norm (a k) ⟨j, hjn⟩).trans (aC (a k) ⟨k, rfl⟩)
 · exact le_of_eq hz
end EHP
end
section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
theorem kn (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) (C₀ R : ℝ) (hC : 0 ≤ C₀) (hR : 0 ≤ R)
   (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ R) :
   ‖z‖ ≤ C₀ + R + 1 := by
 let q := p - C (p.eval z)
 let B : ℝ≥0 := ⟨C₀ + R, by positivity⟩
 have hq : q.Monic := fd p hp hn _
 have hd : q.natDegree = p.natDegree := natDegree_sub_C
 have dC (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
   apply NNReal.coe_le_coe.mp
   change ‖q.coeff j‖ ≤ C₀ + R
   have H := hc j (by simpa only [hd] using hj)
   dsimp [q]
   rw [coeff_sub, coeff_C]
   split_ifs with hj0
   · exact (norm_sub_le _ _).trans (add_le_add H hz)
   · simpa only [sub_zero] using H.trans (by linarith)
 have hcb : q.cauchyBound ≤ B + 1 := by
   simp only [cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
   exact add_le_add (Finset.sup_le (fun j hj => dC j (Finset.mem_range.mp hj))) le_rfl
 have ll : q.IsRoot z := by simp [q, IsRoot]
 have H := (ll.norm_lt_cauchyBound hq.ne_zero).le.trans hcb
 exact_mod_cast H
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
def am (p : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
 ∑ j ∈ p.support, MvPolynomial.C (p.coeff j) *
   MvPolynomial.X 0 ^ (p.natDegree - j) * MvPolynomial.X 1 ^ j
theorem bQ (p : ℂ[X]) (t y : ℂ) :
   ai (am p) t y = (p.scaleRoots t).eval y := by
 simp only [am, ai, map_sum, map_mul, map_pow,
   MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
   scaleRoots, eval_finsetSum, eval_monomial]
theorem eY (p : ℂ[X]) (hp : p.Monic) (y : ℂ) :
   ai (am p) 0 y = y ^ p.natDegree := by
 rw [bQ, scaleRoots_zero, hp.leadingCoeff, one_smul, eval_pow, Polynomial.eval_X]
theorem iI (p : ℂ[X]) (t y : ℂ) :
   ai (MvPolynomial.pderiv 1 (am p)) t y =
     (p.scaleRoots t).derivative.eval y := by
 have H := cR (am p)
   (fun _ => t) (fun z => z) 0 1 y (hasDerivAt_const y t) (hasDerivAt_id y)
 simp only [bQ, mul_zero, mul_one, zero_add] at H
 exact H.unique ((p.scaleRoots t).hasDerivAt y)
theorem ex (p : ℂ[X]) (t y : ℂ) (ht : t ≠ 0) :
   ai (am p) t y = t ^ p.natDegree * p.eval (y / t) := by
 rw [bQ]
 have he : t * (y / t) = y := by field_simp
 conv_lhs => rw [← he, scaleRoots_eval_mul]
theorem iQ (p : ℂ[X]) (t y : ℂ) :
   (p.scaleRoots t).derivative.eval (t * y) * t =
     t ^ p.natDegree * p.derivative.eval y := by
 have H₁ := ((p.scaleRoots t).hasDerivAt (t * y)).comp y ((hasDerivAt_id y).const_mul t)
 have H₂ := (p.hasDerivAt y).const_mul (t ^ p.natDegree)
 simp only [mul_one, Function.comp_def] at H₁
 have he : (fun y => (p.scaleRoots t).eval (t * y)) =
     (fun y => t ^ p.natDegree * p.eval y) := funext (fun y => scaleRoots_eval_mul p y t)
 rw [he] at H₁
 exact H₁.unique H₂
theorem bJ (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1)
   (t y : ℂ) (ht : ‖t‖ < 1) (hy : ai (am p) t y = 1) :
   ai (MvPolynomial.pderiv 1 (am p)) t y ≠ 0 := by
 rw [iI]
 by_cases ht0 : t = 0
 · subst t
   rw [eY p hp] at hy
   have hy0 : y ≠ 0 := by intro he; rw [he, zero_pow hn.ne'] at hy; exact zero_ne_one hy
   rw [scaleRoots_zero, hp.leadingCoeff, one_smul, derivative_X_pow, eval_mul,
     Polynomial.eval_C, eval_pow, Polynomial.eval_X]
   exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hy0)
 · intro ch
   have he : t * (y / t) = y := by field_simp
   have H := iQ p t (y / t)
   rw [he, ch, zero_mul] at H
   have hd : p.derivative.eval (y / t) = 0 :=
     (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ ht0)
   have hv := hcv (y / t) hd
   rw [ex p t y ht0] at hy
   have ci := congrArg norm hy
   rw [norm_mul, norm_pow, norm_one] at ci
   have fJ : ‖t‖ ^ p.natDegree < 1 := pow_lt_one₀ (norm_nonneg t) ht hn.ne'
   have Hle := mul_le_mul_of_nonneg_left hv (pow_nonneg (norm_nonneg t) p.natDegree)
   rw [mul_one, ci] at Hle
   exact (not_lt_of_ge Hle) fJ
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
theorem gC (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (t y : ℂ) (ht : ‖t‖ ≤ 1) (hy : ai (am p) t y = 1) :
   ‖y‖ ≤ ‖Polynomial.toFn p.natDegree p‖ + 2 := by
 have H := kn (p.scaleRoots t) ((monic_scaleRoots_iff t).mpr hp)
   (by simpa only [natDegree_scaleRoots] using hn)
   ‖Polynomial.toFn p.natDegree p‖ 1 (norm_nonneg _) zero_le_one
   (fun j hj => ?_) y (by rw [← bQ, hy, norm_one])
 · linarith
 · rw [coeff_scaleRoots, norm_mul, norm_pow]
   apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg t) ht)).trans
   exact norm_le_pi_norm (Polynomial.toFn p.natDegree p)
     ⟨j, by simpa only [natDegree_scaleRoots] using hj⟩
theorem jH (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1)
   (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
   ∃ B : ℝ, 0 ≤ B /\ ∀ t y : ℂ, ‖t‖ ≤ R ->
     ai (am p) t y = 1 ->
     ‖y‖ ≤ B /\
     ‖(ai (MvPolynomial.pderiv 1 (am p)) t y)⁻¹‖ ≤ B := by
 let S : Set (ℂ × ℂ) := {x | ‖x.1‖ ≤ R /\ ai (am p) x.1 x.2 = 1}
 let C₀ : ℝ := ‖Polynomial.toFn p.natDegree p‖ + 2
 have mZ : IsClosed S :=
   (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
     (isClosed_eq (gK (am p)) continuous_const)
 have hS : IsCompact S :=
   ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) C₀)).of_isClosed_subset
     mZ (by
       intro x hx
       exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hx.1,
         by simpa only [mem_closedBall, dist_zero_right, C₀] using
           gC p hp hn x.1 x.2 (hx.1.trans hR1.le) hx.2⟩)
 have hne (x : ℂ × ℂ) (hx : x ∈ S) :
     ai (MvPolynomial.pderiv 1 (am p)) x.1 x.2 ≠ 0 :=
   bJ p hp hn hcv x.1 x.2 (hx.1.trans_lt hR1) hx.2
 have hc : ContinuousOn (fun x : ℂ × ℂ =>
     (ai (MvPolynomial.pderiv 1 (am p)) x.1 x.2)⁻¹) S :=
   (gK _).continuousOn.inv₀ hne
 obtain ⟨B, hB, aC⟩ := (hS.image_of_continuousOn hc).isBounded.exists_pos_norm_le
 refine ⟨max C₀ B, hB.le.trans (le_max_right _ _), ?_⟩
 intro t y ht hy
 refine ⟨(gC p hp hn t y (ht.trans hR1.le) hy).trans
   (le_max_left _ _), ?_⟩
 exact (aC _ ⟨(t, y), ⟨ht, hy⟩, rfl⟩).trans (le_max_right _ _)
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem dV (V : E -> E) (hV : Differentiable ℂ V) (a : E) :
   ∃ F : ℕ -> ℂ -> E,
     (∀ z, F 0 z = a) /\
     (∀ k, F k 0 = a) /\
     (∀ k, Differentiable ℂ (F k)) /\
     (∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z) := by
 let A := {f : ℂ -> E // Differentiable ℂ f}
 have hex (f : A) : ∃ g : ℂ -> E, g 0 = a /\ ∀ z, HasDerivAt g (V (f.val z)) z := by
   obtain ⟨g, hg0, hg⟩ := (hV.comp f.property).isExactOn_univ.with_val_at 0 a
   exact ⟨g, hg0, fun z => hg z (Set.mem_univ z)⟩
 choose g hg0 hg using hex
 let next (f : A) : A := ⟨g f, fun z => (hg f z).differentiableAt⟩
 let lr : A := ⟨fun _ => a, differentiable_const a⟩
 let F (k : ℕ) : A := next^[k] lr
 have lt (k : ℕ) : F (k + 1) = next (F k) := Function.iterate_succ_apply' next k lr
 refine ⟨fun k => (F k).val, (fun z => rfl), ?_, (fun k => (F k).property), ?_⟩
 · intro k
   cases k with
   | zero => rfl
   | succ k =>
     change (F (k + 1)).val 0 = a
     rw [lt]
     exact hg0 (F k)
 · intro k z
   change HasDerivAt (F (k + 1)).val (V ((F k).val z)) z
   rw [lt]
   exact hg (F k) z
theorem dG (V : E -> E) (a : E) (F : ℕ -> ℂ -> E)
   (bR : ∀ z, F 0 z = a) (ch : ∀ k, F k 0 = a)
   (bb : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
   (r R M : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (gB : M * r ≤ R)
   (aC : ∀ x, ‖x - a‖ ≤ R -> ‖V x‖ ≤ M) :
   ∀ k z, ‖z‖ ≤ r -> ‖F k z - a‖ ≤ R := by
 intro k
 induction k with
 | zero => simp [bR, hR]
 | succ k ih =>
   intro z hz
   have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
     (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (bb k w).hasDerivWithinAt)
     (fun w hw => aC (F k w) (ih w (by simpa using hw)))
     (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
     (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
   rw [ch, sub_zero] at H
   exact H.trans ((mul_le_mul_of_nonneg_left hz hM).trans gB)
theorem eu (V : E -> E) (a : E) (F : ℕ -> ℂ -> E)
   (bR : ∀ z, F 0 z = a) (ch : ∀ k, F k 0 = a)
   (bb : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
   (r R M L : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
   (gB : M * r ≤ R)
   (aC : ∀ x, ‖x - a‖ ≤ R -> ‖V x‖ ≤ M)
   (kY : ∀ x y, ‖x - a‖ ≤ R -> ‖y - a‖ ≤ R -> ‖V x - V y‖ ≤ L * ‖x - y‖) :
   ∀ k z, ‖z‖ ≤ r -> ‖F (k + 1) z - F k z‖ ≤ (M * r) * (L * r) ^ k := by
 have ln := dG V a F bR ch bb r R M hr hR hM gB aC
 intro k
 induction k with
 | zero =>
   intro z hz
   have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
     (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (bb 0 w).hasDerivWithinAt)
     (fun w hw => aC (F 0 w) (ln 0 w (by simpa using hw)))
     (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
     (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
   simp only [ch, sub_zero] at H
   simpa only [bR, pow_zero, mul_one] using
     H.trans (mul_le_mul_of_nonneg_left hz hM)
 | succ k ih =>
   intro z hz
   have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
     (fun w (_ : w ∈ closedBall (0 : ℂ) r) =>
       ((bb (k + 1) w).sub (bb k w)).hasDerivWithinAt)
     (fun w hw => (kY (F (k + 1) w) (F k w)
       (ln (k + 1) w (by simpa using hw)) (ln k w (by simpa using hw))).trans
       (mul_le_mul_of_nonneg_left (ih w (by simpa using hw)) hL))
     (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
     (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
   simp only [Pi.sub_apply, ch, sub_self, sub_zero] at H
   calc
     _ ≤ (L * ((M * r) * (L * r) ^ k)) * ‖z‖ := H
     _ ≤ (L * ((M * r) * (L * r) ^ k)) * r :=
       mul_le_mul_of_nonneg_left hz (by positivity)
     _ = (M * r) * (L * r) ^ (k + 1) := by ring
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem cr (F : ℕ -> ℂ -> E) (a : E)
   (bR : ∀ z, F 0 z = a) (s : Set ℂ) (C q : ℝ)
   (hq0 : 0 ≤ q) (hq1 : q < 1)
   (aC : ∀ k z, z ∈ s -> ‖F (k + 1) z - F k z‖ ≤ C * q ^ k) :
   ∃ f : ℂ -> E, TendstoUniformlyOn F f atTop s := by
 have lg : Summable (fun k : ℕ => C * q ^ k) :=
   (summable_geometric_of_lt_one hq0 hq1).mul_left C
 have HU := tendstoUniformlyOn_tsum_nat lg aC
 have HC : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a) (fun _ => a) atTop s :=
   tendsto_const_nhds.tendstoUniformlyOn_const s
 have H := HC.add HU
 refine ⟨fun z => a + ∑' k, (F (k + 1) z - F k z), ?_⟩
 convert H using 1
 case e'_6 => funext z; rfl
 funext k z
 simp only [Pi.add_apply]
 rw [Finset.sum_range_sub (fun i => F i z), bR]
 abel
theorem bB (V : E -> E) (hV : Differentiable ℂ V) (a : E)
   (r R M L : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
   (gB : M * r ≤ R) (fe : L * r < 1)
   (aC : ∀ x, ‖x - a‖ ≤ R -> ‖V x‖ ≤ M)
   (kY : ∀ x y, ‖x - a‖ ≤ R -> ‖y - a‖ ≤ R -> ‖V x - V y‖ ≤ L * ‖x - y‖) :
   ∃ f : ℂ -> E, f 0 = a /\
     (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) /\
     (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ R) := by
 obtain ⟨F, bR, ch, lX, bb⟩ := dV V hV a
 have lQ := eu V a F bR ch bb r R M L
   hr.le hR hM hL gB aC kY
 obtain ⟨f, HU⟩ := cr F a bR (closedBall (0 : ℂ) r)
   (M * r) (L * r) (mul_nonneg hL hr.le) fe
   (fun k z hz => lQ k z (by simpa using hz))
 have HL := (HU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
 have lX' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) :=
   Eventually.of_forall (fun k => (lX k).differentiableOn)
 have kZ := HL.differentiableOn lX' isOpen_ball
 refine ⟨f, ?_, ?_, ?_⟩
 · have H := HU.tendsto_at (mem_closedBall_self hr.le)
   exact tendsto_nhds_unique H (by simpa only [ch] using
     (tendsto_const_nhds (x := a) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
 · intro z hz
   have HD := (HL.deriv lX' isOpen_ball).tendsto_at hz
   have HD' := HD.comp (tendsto_add_atTop_nat 1)
   have HV := (hV.continuous.continuousAt.tendsto.comp (HL.tendsto_at hz))
   have he : (fun k : ℕ => deriv (F (k + 1)) z) = fun k => V (F k z) :=
     funext (fun k => (bb k z).deriv)
   change Tendsto (fun k : ℕ => deriv (F (k + 1)) z) atTop (𝓝 (deriv f z)) at HD'
   rw [he] at HD'
   have lv : deriv f z = V (f z) := tendsto_nhds_unique HD' HV
   rw [← lv]
   exact (kZ.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
 · intro z hz
   have H := (HU.tendsto_at hz).sub_const a |>.norm
   apply le_of_tendsto H
   exact Eventually.of_forall (fun k =>
     dG V a F bR ch bb r R M hr.le hR hM gB aC
       k z (by simpa using hz))
theorem bZ (V : E -> E) (hV : AnalyticOnNhd ℂ V Set.univ) (a : E) :
   ∃ r > (0 : ℝ), ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
 obtain ⟨L, s, hs, hLs⟩ := (hV a (Set.mem_univ a)).hasStrictFDerivAt.exists_lipschitzOnWith
 obtain ⟨R₀, hR₀, hRs⟩ := Metric.mem_nhds_iff.mp hs
 let R := R₀ / 2
 have hR : 0 < R := by dsimp [R]; positivity
 have ls : closedBall a R ⊆ s := by
   apply Set.Subset.trans _ hRs
   exact closedBall_subset_ball (by dsimp [R]; linarith)
 have kY : ∀ x y, ‖x - a‖ ≤ R -> ‖y - a‖ ≤ R ->
     ‖V x - V y‖ ≤ (L : ℝ) * ‖x - y‖ := by
   intro x y hx hy
   simpa only [dist_eq_norm] using hLs.dist_le_mul x
     (ls (by simpa [mem_closedBall, dist_eq_norm] using hx)) y
     (ls (by simpa [mem_closedBall, dist_eq_norm] using hy))
 let M : ℝ := L * R + ‖V a‖
 have hM : 0 ≤ M := by dsimp [M]; positivity
 have aC : ∀ x, ‖x - a‖ ≤ R -> ‖V x‖ ≤ M := by
   intro x hx
   calc
     ‖V x‖ ≤ ‖V x - V a‖ + ‖V a‖ := norm_le_norm_sub_add _ _
     _ ≤ (L : ℝ) * ‖x - a‖ + ‖V a‖ :=
       add_le_add (kY x a hx (by simpa using hR.le)) le_rfl
     _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx L.coe_nonneg) le_rfl
 let r : ℝ := min (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1)))
 have hr : 0 < r := by dsimp [r]; positivity
 have gB : M * r ≤ R := by
   have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_left
     (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
   change r * (M + 1) ≤ R at H
   nlinarith
 have fe : (L : ℝ) * r < 1 := by
   have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp (min_le_right
     (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
   change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
   nlinarith
 have hd : Differentiable ℂ V := differentiableOn_univ.mp hV.differentiableOn
 obtain ⟨f, hf0, hf, _⟩ := bB V hd a r R M L hr hR.le hM
   L.coe_nonneg gB fe aC kY
 exact ⟨r, hr, f, hf0, hf⟩
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem cD (V : ℂ -> E -> E) (f g : ℂ -> E)
   (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (lB : L * r < 1)
   (hf : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt f (V z (f z)) z)
   (hg : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt g (V z (g z)) z)
   (hfg : f 0 = g 0)
   (aC : ∀ z ∈ closedBall (0 : ℂ) r, ‖V z (f z) - V z (g z)‖ ≤ L * ‖f z - g z‖) :
   Set.EqOn f g (closedBall (0 : ℂ) r) := by
 have mw : ContinuousOn f (closedBall (0 : ℂ) r) :=
   fun z hz => (hf z hz).continuousAt.continuousWithinAt
 have mv : ContinuousOn g (closedBall (0 : ℂ) r) :=
   fun z hz => (hg z hz).continuousAt.continuousWithinAt
 have eQ : ContinuousOn (fun z => ‖f z - g z‖) (closedBall (0 : ℂ) r) :=
   (mw.sub mv).norm
 obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
   ⟨0, mem_closedBall_self hr⟩ eQ
 have mn : ‖c‖ ≤ r := by simpa using hc
 have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (fun z hz => ((hf z hz).sub (hg z hz)).hasDerivWithinAt)
   (fun z hz => (aC z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) hL))
   (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr) hc
 simp only [Pi.sub_apply, hfg, sub_self, sub_zero] at H
 have H' : ‖f c - g c‖ ≤ (L * r) * ‖f c - g c‖ := by
   calc
     _ ≤ (L * ‖f c - g c‖) * ‖c‖ := H
     _ ≤ (L * ‖f c - g c‖) * r := mul_le_mul_of_nonneg_left mn (by positivity)
     _ = _ := by ring
 have hz : ‖f c - g c‖ = 0 := by nlinarith [norm_nonneg (f c - g c)]
 intro z hzr
 have lM := hmax hzr
 change ‖f z - g z‖ ≤ ‖f c - g c‖ at lM
 rw [hz] at lM
 exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm lM (norm_nonneg _)))
theorem bw (V : E -> E) (a : E)
   (hV : AnalyticAt ℂ V a) (f g : ℂ -> E)
   (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (V (f z)) z)
   (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (V (g z)) z)
   (hf0 : f 0 = a) (hg0 : g 0 = a) : f =ᶠ[𝓝 (0 : ℂ)] g := by
 obtain ⟨L, U, hU, ks⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
 have hfr : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ U :=
   hf.self_of_nhds.continuousAt.tendsto.eventually (by
     change U ∈ 𝓝 (f 0)
     rw [hf0]
     exact hU)
 have hgr : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ U :=
   hg.self_of_nhds.continuousAt.tendsto.eventually (by
     change U ∈ 𝓝 (g 0)
     rw [hg0]
     exact hU)
 obtain ⟨ε, hε, jX⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hg).and (hfr.and hgr))
 let r : ℝ := min (ε / 2) (1 / (2 * ((L : ℝ) + 1)))
 have hr : 0 < r := by dsimp [r]; positivity
 have hre : r < ε := (min_le_left _ _).trans_lt (by linarith)
 have lB : (L : ℝ) * r < 1 := by
   have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp
     (min_le_right (ε / 2) (1 / (2 * ((L : ℝ) + 1))))
   change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
   nlinarith
 have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :=
   jX z (closedBall_subset_ball hre hz)
 have H := cD (fun _ => V) f g r L hr.le
   L.coe_nonneg lB (fun z hz => (hb z hz).1.1) (fun z hz => (hb z hz).1.2)
   (hf0.trans hg0.symm) (fun z hz => by
     simpa only [dist_eq_norm] using ks.dist_le_mul (f z) (hb z hz).2.1
       (g z) (hb z hz).2.2)
 exact Filter.mem_of_superset (closedBall_mem_nhds (0 : ℂ) hr) H
theorem aU (V : E -> E) (a : E) (hV : AnalyticAt ℂ V a)
   (f g : ℂ -> E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
   (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
   (hf0 : f 0 = a) (hg0 : g 0 = a) : Set.EqOn f g U := by
 have kZ : AnalyticOnNhd ℂ f U :=
   (show DifferentiableOn ℂ f U from
     fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have lJ : AnalyticOnNhd ℂ g U :=
   (show DifferentiableOn ℂ g U from
     fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 apply kZ.eqOn_of_preconnected_of_eventuallyEq lJ hUc h0
 exact bw V a hV f g
   (Filter.mem_of_superset (hU.mem_nhds h0) hf)
   (Filter.mem_of_superset (hU.mem_nhds h0) hg) hf0 hg0
end EHP
end
section
open Metric
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [CompleteSpace E] [ProperSpace E]
theorem bv (V : E -> E)
   (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
   ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ a : E, ‖a‖ ≤ B -> ∃ f : ℂ -> E, f 0 = a /\
     (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) /\
     (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ 1) /\
     (∀ z ∈ ball (0 : ℂ) r, ‖f z - a‖ ≤ M * ‖z‖) := by
 have hK := isCompact_closedBall (0 : E) (B + 1)
 obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
   (hV.continuousOn.mono (Set.subset_univ _))
 obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn
   (hV.fderiv.continuousOn.mono (Set.subset_univ _))
 let M : ℝ := max M₀ 0
 let L : ℝ := max L₀ 0
 have hM : 0 ≤ M := le_max_right _ _
 have hL : 0 ≤ L := le_max_right _ _
 let r : ℝ := min (1 / (M + 1)) (1 / (2 * (L + 1)))
 have hr : 0 < r := by dsimp [r]; positivity
 have gB : M * r ≤ 1 := by
   have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
     (min_le_left (1 / (M + 1)) (1 / (2 * (L + 1))))
   change r * (M + 1) ≤ 1 at H
   nlinarith
 have fe : L * r < 1 := by
   have H := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
     (min_le_right (1 / (M + 1)) (1 / (2 * (L + 1))))
   change r * (2 * (L + 1)) ≤ 1 at H
   nlinarith
 refine ⟨r, hr, M, hM, fun a ha => ?_⟩
 have cK (x : E) (hx : ‖x - a‖ ≤ 1) : x ∈ closedBall (0 : E) (B + 1) := by
   simp only [mem_closedBall, dist_zero_right]
   calc
     ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
     _ ≤ 1 + B := add_le_add hx ha
     _ = B + 1 := by ring
 have aC (x : E) (hx : ‖x - a‖ ≤ 1) : ‖V x‖ ≤ M :=
   (hM₀ x (cK x hx)).trans (le_max_left _ _)
 have kY (x y : E) (hx : ‖x - a‖ ≤ 1) (hy : ‖y - a‖ ≤ 1) :
     ‖V x - V y‖ ≤ L * ‖x - y‖ := by
   exact (convex_closedBall (0 : E) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
     (fun z _ => (hV z (Set.mem_univ _)).differentiableAt)
     (fun z hz => (hL₀ z hz).trans (le_max_left _ _)) (cK y hy) (cK x hx)
 obtain ⟨f, hf0, hf, hfb⟩ := bB V
   (differentiableOn_univ.mp hV.differentiableOn) a r 1 M L hr zero_le_one hM hL
   gB fe aC kY
 refine ⟨f, hf0, hf, hfb, ?_⟩
 intro z hz
 have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
   (fun t ht => (hf t ht).hasDerivWithinAt)
   (fun t ht => aC (f t) (hfb t (ball_subset_closedBall ht)))
   (convex_ball (0 : ℂ) r) (mem_ball_self hr) hz
 simpa only [hf0, sub_zero] using H
theorem bK (V : E -> E)
   (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
   ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ ≤ B -> ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
 obtain ⟨r, hr, _, _, H⟩ := bv V hV B hB
 refine ⟨r, hr, fun a ha => ?_⟩
 obtain ⟨f, h0, hf, _, _⟩ := H a ha
 exact ⟨f, h0, hf⟩
end EHP
end
section
open Metric Filter Set
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem bj (V : E -> E) (hV : AnalyticOnNhd ℂ V univ)
   (f g : ℂ -> E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
   (c : ℂ) (hc : c ∈ U)
   (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
   (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
   (hfg : f c = g c) : EqOn f g U := by
 have kZ : AnalyticOnNhd ℂ f U :=
   (show DifferentiableOn ℂ f U from
     fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have lJ : AnalyticOnNhd ℂ g U :=
   (show DifferentiableOn ℂ g U from
     fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have lH : ∀ᶠ z in 𝓝 (0 : ℂ), c + z ∈ U := by
   have ht : Tendsto (fun z : ℂ => c + z) (𝓝 0) (𝓝 c) := by
     have H : Continuous (fun z : ℂ => c + z) := by fun_prop
     simpa only [add_zero] using H.tendsto 0
   exact ht.eventually (hU.mem_nhds hc)
 have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => f (c + t)) (V (f (c + z))) z := by
   filter_upwards [lH] with z hz
   simpa only [one_smul, Function.comp_apply] using!
     (hf (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
 have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => g (c + t)) (V (g (c + z))) z := by
   filter_upwards [lH] with z hz
   simpa only [one_smul, Function.comp_apply] using!
     (hg (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
 have H := bw V (f c) (hV (f c) (mem_univ _))
   (fun t => f (c + t)) (fun t => g (c + t)) hf' hg'
   (by simp) (by simpa using hfg.symm)
 have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
   have H : Continuous (fun z : ℂ => z - c) := by fun_prop
   simpa only [sub_self] using H.tendsto c
 have H' : f =ᶠ[𝓝 c] g := by
   filter_upwards [H.comp_tendsto ht] with z hz
   change f (c + (z - c)) = g (c + (z - c)) at hz
   have he : c + (z - c) = z := by ring
   simpa only [he] using hz
 exact kZ.eqOn_of_preconnected_of_eventuallyEq lJ hUc hc H'
theorem dS {ι : Type*} (V : E -> E)
   (U : ι -> Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : ι -> ℂ -> E)
   (hf : ∀ i z, z ∈ U i -> HasDerivAt (f i) (V (f i z)) z)
   (iA : ∀ i j z, z ∈ U i -> z ∈ U j -> f i z = f j z) :
   ∃ g : ℂ -> E, (∀ i, EqOn g (f i) (U i)) /\
     ∀ z ∈ ⋃ i, U i, HasDerivAt g (V (g z)) z := by
 classical
 let g : ℂ -> E := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
 have heq (i : ι) (z : ℂ) (hz : z ∈ U i) : g z = f i z := by
   have H : ∃ j, z ∈ U j := ⟨i, hz⟩
   dsimp [g]
   rw [dif_pos H]
   exact iA H.choose i z H.choose_spec hz
 refine ⟨g, heq, ?_⟩
 intro z hz
 obtain ⟨i, hi⟩ := mem_iUnion.mp hz
 have H : g =ᶠ[𝓝 z] f i := Filter.mem_of_superset ((hU i).mem_nhds hi) (heq i)
 rw [heq i z hi]
 exact (hf i z hi).congr_of_eventuallyEq H
theorem ek (V : E -> E) (hV : AnalyticOnNhd ℂ V univ)
   (f : ℂ -> E) (r δ B : ℝ) (hr : 0 < r) (hδ : 0 < δ)
   (hf : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z)
   (aC : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
   (hex : ∀ a : E, ‖a‖ ≤ B -> ∃ g : ℂ -> E, g 0 = a /\
     ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt g (V (g z)) z) :
   ∃ g : ℂ -> E, EqOn g f (ball (0 : ℂ) r) /\
     ∀ z ∈ ball (0 : ℂ) (r + δ), HasDerivAt g (V (g z)) z := by
 classical
 choose G hG0 hG using fun c : ball (0 : ℂ) r => hex (f c) (aC c c.property)
 let H : ball (0 : ℂ) r -> ℂ -> E := fun c z => G c (z - c)
 have hH (c : ball (0 : ℂ) r) (z : ℂ) (hz : z ∈ ball (c : ℂ) δ) :
     HasDerivAt (H c) (V (H c z)) z := by
   have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa [dist_eq_norm] using hz
   simpa only [H, one_smul, Function.comp_apply] using!
     (hG c (z - c) hz').scomp z ((hasDerivAt_id z).sub_const (c : ℂ))
 have bA (c : ball (0 : ℂ) r) : H c c = f c := by simpa [H] using hG0 c
 have ix (c : ball (0 : ℂ) r) : EqOn (H c) f (ball (c : ℂ) δ ∩ ball 0 r) :=
   bj V hV (H c) f _ (isOpen_ball.inter isOpen_ball)
     ((convex_ball (c : ℂ) δ).inter (convex_ball 0 r)).isPreconnected c
     ⟨mem_ball_self hδ, c.property⟩
     (fun z hz => hH c z hz.1) (fun z hz => hf z hz.2) (bA c)
 have iA (c d : ball (0 : ℂ) r) (z : ℂ)
     (hc : z ∈ ball (c : ℂ) δ) (hd : z ∈ ball (d : ℂ) δ) : H c z = H d z := by
   let m : ℂ := midpoint ℝ (c : ℂ) (d : ℂ)
   have jW : dist (c : ℂ) (d : ℂ) < 2 * δ := by
     have := dist_triangle (c : ℂ) z (d : ℂ)
     rw [dist_comm (c : ℂ) z] at this
     simp only [mem_ball] at hc hd
     linarith
   have hmc : m ∈ ball (c : ℂ) δ := by
     simp only [mem_ball, m, dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
     norm_num
     linarith
   have hmd : m ∈ ball (d : ℂ) δ := by
     simp only [mem_ball, m, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
     norm_num
     linarith
   have hmr : m ∈ ball (0 : ℂ) r := (convex_ball (0 : ℂ) r).midpoint_mem c.property d.property
   have he := bj V hV (H c) (H d) _
     (isOpen_ball.inter isOpen_ball)
     ((convex_ball (c : ℂ) δ).inter (convex_ball (d : ℂ) δ)).isPreconnected m ⟨hmc, hmd⟩
     (fun w hw => hH c w hw.1) (fun w hw => hH d w hw.2)
     ((ix c ⟨hmc, hmr⟩).trans (ix d ⟨hmd, hmr⟩).symm)
   exact he ⟨hc, hd⟩
 obtain ⟨g, heq, hg⟩ := dS V (fun c : ball (0 : ℂ) r => ball (c : ℂ) δ)
   (fun _ => isOpen_ball) H hH iA
 refine ⟨g, ?_, ?_⟩
 · intro z hz
   exact (heq ⟨z, hz⟩ (mem_ball_self hδ)).trans (bA ⟨z, hz⟩)
 · intro z hz
   apply hg z
   obtain ⟨c, hc, hcz⟩ := exists_dist_lt_lt (x := (0 : ℂ)) (z := z) hr hδ (by
     simpa only [mem_ball, dist_comm, add_comm] using hz)
   exact mem_iUnion.mpr ⟨⟨c, by simpa only [mem_ball, dist_comm] using hc⟩,
     by simpa only [mem_ball, dist_comm] using hcz⟩
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [CompleteSpace E] [ProperSpace E]
theorem bx (V : E -> E)
   (hV : AnalyticOnNhd ℂ V univ) (a : E) (R B : ℝ) (hR : 0 < R)
   (aC : ∀ r : ℝ, 0 < r -> r ≤ R -> ∀ f : ℂ -> E, f 0 = a ->
     (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ->
     ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
   ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z := by
 obtain ⟨r₀, hr₀, f₀, hf₀0, hf₀⟩ := bZ V hV a
 have hab : ‖a‖ ≤ B := by
   have H := aC (min r₀ R) (lt_min hr₀ hR) (min_le_right _ _) f₀ hf₀0
     (fun z hz => hf₀ z (ball_subset_ball (min_le_left _ _) hz)) 0
     (mem_ball_self (lt_min hr₀ hR))
   simpa only [hf₀0] using H
 obtain ⟨δ, hδ, hex⟩ := bK V hV B
   ((norm_nonneg a).trans hab)
 have H (k : ℕ) : ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) (min (((k : ℝ) + 1) * δ) R), HasDerivAt f (V (f z)) z := by
   induction k with
   | zero =>
     obtain ⟨f, hf0, hf⟩ := hex a hab
     refine ⟨f, hf0, fun z hz => hf z ?_⟩
     apply ball_subset_ball (min_le_left δ R)
     simpa only [Nat.cast_zero, zero_add, one_mul] using hz
   | succ k ih =>
     obtain ⟨f, hf0, hf⟩ := ih
     let r : ℝ := min (((k : ℝ) + 1) * δ) R
     have hr : 0 < r := lt_min (mul_pos (by positivity) hδ) hR
     obtain ⟨g, hgf, hg⟩ := ek V hV f r δ B hr hδ hf
       (aC r hr (min_le_right _ _) f hf0 hf) hex
     refine ⟨g, (hgf (mem_ball_self hr)).trans hf0, fun z hz => hg z ?_⟩
     apply ball_subset_ball (show min (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R ≤ r + δ from ?_) hz
     dsimp [r]
     by_cases hk : ((k : ℝ) + 1) * δ ≤ R
     · rw [min_eq_left hk]
       have H := min_le_left (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R
       push_cast at H ⊢
       nlinarith
     · rw [min_eq_right (le_of_not_ge hk)]
       exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)
 obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
 have hkR : R ≤ ((k : ℝ) + 1) * δ := by
   have H := (div_lt_iff₀ hδ).mp hk
   nlinarith
 simpa only [min_eq_right hkR] using H k
theorem bU (V : E -> E)
   (hV : AnalyticOnNhd ℂ V univ) (a : E)
   (aC : ∀ R : ℝ, 0 < R -> R < 1 -> ∃ B : ℝ,
     ∀ r : ℝ, 0 < r -> r ≤ R -> ∀ f : ℂ -> E, f 0 = a ->
     (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ->
     ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
   ∃ f : ℂ -> E, f 0 = a /\
     ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (V (f z)) z := by
 classical
 have hex (R : {r : ℝ // 0 < r /\ r < 1}) :
     ∃ f : ℂ -> E, f 0 = a /\
       ∀ z ∈ ball (0 : ℂ) R.val, HasDerivAt f (V (f z)) z := by
   obtain ⟨B, hB⟩ := aC R R.property.1 R.property.2
   exact bx V hV a R B R.property.1 hB
 choose F hF0 hF using hex
 have iA (R S : {r : ℝ // 0 < r /\ r < 1}) (z : ℂ)
     (hRz : z ∈ ball (0 : ℂ) R.val) (hSz : z ∈ ball (0 : ℂ) S.val) : F R z = F S z := by
   have nC : 0 < min R.val S.val := lt_min R.property.1 S.property.1
   have heq := aU V a (hV a (mem_univ _)) (F R) (F S)
     (ball (0 : ℂ) (min R.val S.val)) isOpen_ball (convex_ball _ _).isPreconnected
     (mem_ball_self nC)
     (fun w hw => hF R w (ball_subset_ball (min_le_left _ _) hw))
     (fun w hw => hF S w (ball_subset_ball (min_le_right _ _) hw)) (hF0 R) (hF0 S)
   exact heq (by simpa only [mem_ball, lt_min_iff] using And.intro hRz hSz)
 obtain ⟨f, heq, hf⟩ := dS V
   (fun R : {r : ℝ // 0 < r /\ r < 1} => ball (0 : ℂ) R.val) (fun _ => isOpen_ball)
   F hF iA
 refine ⟨f, ?_, ?_⟩
 · let R : {r : ℝ // 0 < r /\ r < 1} := ⟨1 / 2, by norm_num⟩
   exact (heq R (mem_ball_self R.property.1)).trans (hF0 R)
 · intro z hz
   have hz1 : ‖z‖ < 1 := by simpa using hz
   let R : {r : ℝ // 0 < r /\ r < 1} :=
     ⟨(‖z‖ + 1) / 2, by constructor <;> linarith [norm_nonneg z]⟩
   exact hf z (mem_iUnion.mpr ⟨R, by simp only [mem_ball, dist_zero_right, R]; linarith⟩)
end EHP
end
section
namespace EHP
theorem dd (A f : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hA : AnalyticAt ℂ A 0)
   (hf : ∀ z ∈ U, HasDerivAt f (A z * f z) z) (hf0 : f 0 = 0) :
   ∀ z ∈ U, f z = 0 := by
 let V : ℂ × ℂ -> ℂ × ℂ := fun x => (1, A x.1 * x.2)
 have hV : AnalyticAt ℂ V (0, 0) := by
   have nb : AnalyticAt ℂ (fun x : ℂ × ℂ => A x.1) (0, 0) :=
     hA.comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)) rfl
   exact analyticAt_const.prod (nb.mul
     ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)))
 have H := aU V (0, 0) hV
   (fun z : ℂ => (z, f z)) (fun z : ℂ => (z, 0)) U hU hUc h0
   (fun z hz => (hasDerivAt_id z).prodMk (hf z hz))
   (fun z _ => by simpa only [V, mul_zero] using!
     (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ)))
   (by simp only [hf0]) rfl
 intro z hz
 exact congrArg Prod.snd (H hz)
end EHP
end
section
open MvPolynomial Metric Set
open scoped Topology
namespace EHP
def aA (P : MvPolynomial (Fin 2) ℂ) (x : Fin 3 -> ℂ) : Fin 3 -> ℂ :=
 let A := ai (pderiv 0 P) (x 0) (x 1)
 let B₀ := ai (pderiv 0 (pderiv 1 P)) (x 0) (x 1)
 let B₁ := ai (pderiv 1 (pderiv 1 P)) (x 0) (x 1)
 ![1, -A * x 2, -(x 2)^2 * (B₀ + B₁ * (-A * x 2))]
theorem dR (P : MvPolynomial (Fin 2) ℂ) :
   AnalyticOnNhd ℂ (aA P) univ := by
 intro x hx
 apply AnalyticAt.pi
 intro i
 have ht := (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 -> ℂ) →L[ℂ] ℂ).analyticAt x
 have hy := (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 -> ℂ) →L[ℂ] ℂ).analyticAt x
 have hq := (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 -> ℂ) →L[ℂ] ℂ).analyticAt x
 have hA := bp (pderiv 0 P) (fun x : Fin 3 -> ℂ => x 0)
   (fun x => x 1) x ht hy
 have hB₀ := bp (pderiv 0 (pderiv 1 P))
   (fun x : Fin 3 -> ℂ => x 0) (fun x => x 1) x ht hy
 have hB₁ := bp (pderiv 1 (pderiv 1 P))
   (fun x : Fin 3 -> ℂ => x 0) (fun x => x 1) x ht hy
 fin_cases i
 · exact analyticAt_const
 · exact hA.neg.mul hq
 · exact (hq.pow 2).neg.mul (hB₀.add (hB₁.mul (hA.neg.mul hq)))
theorem eE (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
   (kA : ai (pderiv 1 P) 0 a ≠ 0)
   (f : ℂ -> Fin 3 -> ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hf0 : f 0 = ![0, a, (ai (pderiv 1 P) 0 a)⁻¹])
   (hf : ∀ z ∈ U, HasDerivAt f (aA P (f z)) z) :
   ∀ z ∈ U, f z 0 = z /\ ai P z (f z 1) = ai P 0 a /\
     f z 2 * ai (pderiv 1 P) z (f z 1) = 1 := by
 have ft (i : Fin 3) (z : ℂ) (hz : z ∈ U) :
     HasDerivAt (fun t => f t i) (aA P (f z) i) z :=
   (ContinuousLinearMap.proj i : (Fin 3 -> ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z (hf z hz)
 have ht (z : ℂ) (hz : z ∈ U) : f z 0 = z := by
   have hd (w : ℂ) (hw : w ∈ U) : HasDerivAt (fun t => f t 0 - t) 0 w := by
     simpa only [aA, Matrix.cons_val_zero, sub_self] using!
       (ft 0 w hw).sub (hasDerivAt_id w)
   have H := hU.is_const_of_deriv_eq_zero hUc
     (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
     (fun w hw => (hd w hw).deriv) hz h0
   simpa only [hf0, Matrix.cons_val_zero, sub_zero, sub_eq_zero] using H
 let Q := pderiv 1 P
 let W : ℂ -> ℂ := fun z => ai (pderiv 0 Q) (f z 0) (f z 1) +
   ai (pderiv 1 Q) (f z 0) (f z 1) *
     (-ai (pderiv 0 P) (f z 0) (f z 1) * f z 2)
 have hQ (z : ℂ) (hz : z ∈ U) :
     HasDerivAt (fun z => ai Q (f z 0) (f z 1)) (W z) z := by
   simpa only [aA, Matrix.cons_val_zero, Matrix.cons_val_one,
     mul_one, W, Q] using
     cR Q (fun z => f z 0) (fun z => f z 1) _ _ z
       (ft 0 z hz) (ft 1 z hz)
 have mP (z : ℂ) (hz : z ∈ U) :
     HasDerivAt (fun z => f z 2 * ai Q (f z 0) (f z 1) - 1)
       ((-f z 2 * W z) * (f z 2 * ai Q (f z 0) (f z 1) - 1)) z := by
   convert! ((ft 2 z hz).mul (hQ z hz)).sub_const 1 using 1
   simp [aA, W, Q]
   ring
 have ha (i : Fin 3) : AnalyticAt ℂ (fun z => f z i) 0 :=
   ((show DifferentiableOn ℂ (fun z => f z i) U from
     fun z hz => (ft i z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU) 0 h0
 have hWa : AnalyticAt ℂ W 0 :=
   (bp (pderiv 0 Q) _ _ _ (ha 0) (ha 1)).add
     ((bp (pderiv 1 Q) _ _ _ (ha 0) (ha 1)).mul
       ((bp (pderiv 0 P) _ _ _ (ha 0) (ha 1)).neg.mul (ha 2)))
 have ch := dd (fun z => -f z 2 * W z)
   (fun z => f z 2 * ai Q (f z 0) (f z 1) - 1)
   U hU hUc h0 ((ha 2).neg.mul hWa) mP
   (by simp [hf0, Q, kA])
 have lN (z : ℂ) (hz : z ∈ U) :
     f z 2 * ai Q (f z 0) (f z 1) = 1 := sub_eq_zero.mp (ch z hz)
 have nv (z : ℂ) (hz : z ∈ U) :
     HasDerivAt (fun z => ai P (f z 0) (f z 1)) 0 z := by
   convert cR P (fun z => f z 0) (fun z => f z 1) _ _ z
     (ft 0 z hz) (ft 1 z hz) using 1
   simp only [aA, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
   have H := lN z hz
   dsimp only [Q] at H
   linear_combination ai (pderiv 0 P) (f z 0) (f z 1) * H
 intro z hz
 refine ⟨ht z hz, ?_, ?_⟩
 · have H := hU.is_const_of_deriv_eq_zero hUc
     (fun w hw => (nv w hw).differentiableAt.differentiableWithinAt)
     (fun w hw => (nv w hw).deriv) hz h0
   simpa only [hf0, Matrix.cons_val_zero, Matrix.cons_val_one, ht z hz] using H
 · simpa only [Q, ht z hz] using lN z hz
theorem fm (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
   (kA : ai (pderiv 1 P) 0 a ≠ 0)
   (aC : ∀ R : ℝ, 0 < R -> R < 1 -> ∃ B : ℝ, 0 ≤ B /\
     ∀ t y : ℂ, ‖t‖ ≤ R -> ai P t y = ai P 0 a ->
       ‖y‖ ≤ B /\ ‖(ai (pderiv 1 P) t y)⁻¹‖ ≤ B) :
   ∃ g : ℂ -> ℂ, g 0 = a /\ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) /\
     ∀ t ∈ ball (0 : ℂ) 1,
       ai P t (g t) = ai P 0 a /\
       ai (pderiv 1 P) t (g t) ≠ 0 := by
 let nR : Fin 3 -> ℂ := ![0, a, (ai (pderiv 1 P) 0 a)⁻¹]
 obtain ⟨f, hf0, hf⟩ := bU
   (aA P) (dR P) nR (by
     intro R hR hR1
     obtain ⟨B, hB, hBbound⟩ := aC R hR hR1
     refine ⟨max 1 B, ?_⟩
     intro r hr hrR f hf0 hf z hz
     have lo := eE P a kA f (ball (0 : ℂ) r)
       isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf0 hf z hz
     have hzR : ‖z‖ ≤ R := (show ‖z‖ < r by simpa only [mem_ball, dist_zero_right] using hz).le.trans hrR
     obtain ⟨hy, hq⟩ := hBbound z (f z 1) hzR lo.2.1
     have oo : f z 2 = (ai (pderiv 1 P) z (f z 1))⁻¹ := by
       have hne : ai (pderiv 1 P) z (f z 1) ≠ 0 := by
         intro he; rw [he, mul_zero] at lo; exact zero_ne_one lo.2.2
       apply (mul_eq_one_iff_eq_inv₀ hne).mp
       exact lo.2.2
     apply (pi_norm_le_iff_of_nonneg (le_max_left 1 B |>.trans' zero_le_one)).mpr
     intro i
     fin_cases i
     · change ‖f z 0‖ ≤ max 1 B
       rw [lo.1]
       exact (hzR.trans hR1.le).trans (le_max_left _ _)
     · exact hy.trans (le_max_right _ _)
     · change ‖f z 2‖ ≤ max 1 B
       rw [oo]
       exact hq.trans (le_max_right _ _))
 have hd (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) :=
   (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 -> ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
 refine ⟨fun t => f t 1, ?_, ?_, ?_⟩
 · simp [hf0, nR]
 · exact (show DifferentiableOn ℂ (fun t => f t 1) (ball (0 : ℂ) 1) from
     fun t ht => (hd t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
 · intro t ht
   have H := eE P a kA f (ball (0 : ℂ) 1)
     isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hf0 hf t ht
   refine ⟨H.2.1, ?_⟩
   intro he
   have heq := H.2.2
   rw [he, mul_zero] at heq
   exact zero_ne_one heq
end EHP
end
section
open MvPolynomial Metric Set Filter
open scoped Topology
namespace EHP
def cI (P : MvPolynomial (Fin 2) ℂ) (g : ℂ -> ℂ) (z : ℂ) : Fin 3 -> ℂ :=
 ![z, g z, (ai (pderiv 1 P) z (g z))⁻¹]
theorem ko (P : MvPolynomial (Fin 2) ℂ) (g : ℂ -> ℂ)
   (b z : ℂ) (hg : AnalyticAt ℂ g z)
   (heq : ∀ᶠ t in 𝓝 z, ai P t (g t) = b)
   (hne : ai (pderiv 1 P) z (g z) ≠ 0) :
   HasDerivAt g (-ai (pderiv 0 P) z (g z) *
     (ai (pderiv 1 P) z (g z))⁻¹) z := by
 have hd := cR P (fun t => t) g 1 (deriv g z) z
   (hasDerivAt_id z) hg.differentiableAt.hasDerivAt
 have hz := (hasDerivAt_const z b).congr_of_eventuallyEq heq
 have H := hd.unique hz
 simp only [mul_one] at H
 have aQ : deriv g z = -ai (pderiv 0 P) z (g z) *
     (ai (pderiv 1 P) z (g z))⁻¹ := by
   apply (mul_right_cancel₀ hne)
   rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
   linear_combination H
 rw [← aQ]
 exact hg.differentiableAt.hasDerivAt
theorem fy (P : MvPolynomial (Fin 2) ℂ) (g : ℂ -> ℂ)
   (b z : ℂ) (hg : AnalyticAt ℂ g z)
   (heq : ∀ᶠ t in 𝓝 z, ai P t (g t) = b)
   (hne : ai (pderiv 1 P) z (g z) ≠ 0) :
   HasDerivAt (cI P g)
     (aA P (cI P g z)) z := by
 have hd := ko P g b z hg heq hne
 have hQ := cR (pderiv 1 P) (fun t => t) g 1 _ z
   (hasDerivAt_id z) hd
 apply hasDerivAt_pi.mpr
 intro i
 fin_cases i
 · simpa [cI, aA] using! hasDerivAt_id z
 · simpa [cI, aA] using hd
 · convert! hQ.inv hne using 1
   simp [cI, aA, mul_one, inv_pow, div_eq_mul_inv]
   ring
theorem iH (P : MvPolynomial (Fin 2) ℂ)
   (g h : ℂ -> ℂ) (b : ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
   (hg : AnalyticOnNhd ℂ g U) (hh : AnalyticOnNhd ℂ h U)
   (hgP : ∀ z ∈ U, ai P z (g z) = b)
   (hhP : ∀ z ∈ U, ai P z (h z) = b)
   (hgQ : ∀ z ∈ U, ai (pderiv 1 P) z (g z) ≠ 0)
   (hhQ : ∀ z ∈ U, ai (pderiv 1 P) z (h z) ≠ 0)
   (c : ℂ) (hc : c ∈ U) (hgh : g c = h c) : EqOn g h U := by
 have H := bj (aA P)
   (dR P) (cI P g) (cI P h)
   U hU hUc c hc
   (fun z hz => fy P g b z (hg z hz)
     (Filter.mem_of_superset (hU.mem_nhds hz) hgP) (hgQ z hz))
   (fun z hz => fy P h b z (hh z hz)
     (Filter.mem_of_superset (hU.mem_nhds hz) hhP) (hhQ z hz))
   (by simp only [cI, hgh])
 intro z hz
 exact congrArg (fun x : Fin 3 -> ℂ => x 1) (H hz)
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
theorem fU (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1) :
   ∃ g : ℂ -> ℂ, g 0 = 1 /\ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) /\
     ∀ t ∈ ball (0 : ℂ) 1,
       ai (am p) t (g t) = 1 /\
       ai (MvPolynomial.pderiv 1 (am p)) t (g t) ≠ 0 := by
 have bR : ai (am p) 0 1 = 1 := by
   rw [eY p hp, one_pow]
 have kA := bJ p hp hn hcv 0 1
   (by norm_num) bR
 obtain ⟨g, hg0, hga, hg⟩ := fm
   (am p) 1 kA (by
     intro R hR hR1
     simpa only [bR] using jH p hp hn hcv R hR hR1)
 exact ⟨g, hg0, hga, by simpa only [bR] using hg⟩
theorem eF (p : ℂ[X]) (s t y : ℂ) :
   ai (am p) (s * t) (s * y) =
     s ^ p.natDegree * ai (am p) t y := by
 simp only [am, ai, map_sum, map_mul, map_pow,
   MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j hj
 have hjn : j ≤ p.natDegree := le_natDegree_of_ne_zero (mem_support_iff.mp hj)
 calc
   p.coeff j * (s * t) ^ (p.natDegree - j) * (s * y) ^ j =
       s ^ (p.natDegree - j + j) * (p.coeff j * t ^ (p.natDegree - j) * y ^ j) := by
     rw [pow_add, mul_pow, mul_pow]
     ring
   _ = _ := by rw [Nat.sub_add_cancel hjn]
theorem ga (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1)
   (g : ℂ -> ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
   (hg : ∀ t ∈ ball (0 : ℂ) 1, ai (am p) t (g t) = 1)
   (ω : ℂ) (hω : ω ^ p.natDegree = 1) (t : ℂ) (ht : ‖t‖ < 1)
   (he : g t = ω * g (t / ω)) : ω = 1 := by
 have hωnorm : ‖ω‖ = 1 := norm_eq_one_of_pow_eq_one hω hn.ne'
 have hω0 : ω ≠ 0 := by intro h; rw [h, zero_pow hn.ne'] at hω; exact zero_ne_one hω
 have od (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : z / ω ∈ ball (0 : ℂ) 1 := by
   simpa only [mem_ball, dist_zero_right, norm_div, hωnorm, div_one] using hz
 let h : ℂ -> ℂ := fun z => ω * g (z / ω)
 have hha : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := by
   intro z hz
   have hd : AnalyticAt ℂ (fun z : ℂ => z / ω) z :=
     analyticAt_id.div analyticAt_const hω0
   exact analyticAt_const.mul ((hga _ (od z hz)).comp
     (f := fun z : ℂ => z / ω) (x := z) hd)
 have hh (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
     ai (am p) z (h z) = 1 := by
   have H := eF p ω (z / ω) (g (z / ω))
   have hez : ω * (z / ω) = z := by field_simp
   rw [hez, hω, hg _ (od z hz), one_mul] at H
   exact H
 have H := iH (am p) g h 1
   (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hga hha hg hh
   (fun z hz => bJ p hp hn hcv z (g z)
     (by simpa only [mem_ball, dist_zero_right] using hz) (hg z hz))
   (fun z hz => bJ p hp hn hcv z (h z)
     (by simpa only [mem_ball, dist_zero_right] using hz) (hh z hz))
   t (by simpa only [mem_ball, dist_zero_right] using ht) he
 have H0 := H (mem_ball_self zero_lt_one : (0 : ℂ) ∈ ball 0 1)
 simpa only [h, hg0, zero_div, mul_one] using H0.symm
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
def bu (g : ℂ -> ℂ) (w : ℂ) : ℂ := w * g w⁻¹
theorem iu (g : ℂ -> ℂ) (w : ℂ) (hw : 1 < ‖w‖)
   (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
   AnalyticAt ℂ (bu g) w := by
 have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
 have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv hw0
 have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
   simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
 exact analyticAt_id.mul ((hg _ ht).comp hi)
theorem dc (p : ℂ[X]) (g : ℂ -> ℂ)
   (hg : ∀ t ∈ ball (0 : ℂ) 1, ai (am p) t (g t) = 1)
   (w : ℂ) (hw : 1 < ‖w‖) : p.eval (bu g w) = w ^ p.natDegree := by
 have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
 have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
   simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
 have H := hg w⁻¹ ht
 rw [ex p w⁻¹ (g w⁻¹) (inv_ne_zero hw0)] at H
 simp only [div_inv_eq_mul, inv_pow] at H
 have H' := ((inv_mul_eq_one₀ (pow_ne_zero p.natDegree hw0)).mp H).symm
 simpa only [bu, mul_comm] using H'
theorem jG (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1)
   (g : ℂ -> ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
   (hg : ∀ t ∈ ball (0 : ℂ) 1, ai (am p) t (g t) = 1) :
   InjOn (bu g) {w : ℂ | 1 < ‖w‖} := by
 intro w hw v hv heq
 have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
 have hv0 : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hv)
 have hpw := dc p g hg w hw
 have hpv := dc p g hg v hv
 have nf : v ^ p.natDegree = w ^ p.natDegree := by rw [← hpv, ← hpw, heq]
 have hω : (v / w) ^ p.natDegree = 1 := by
   rw [div_pow, nf, div_self (pow_ne_zero _ hw0)]
 have ht : ‖w⁻¹‖ < 1 := by
   rw [norm_inv]
   exact (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
 have he : g w⁻¹ = (v / w) * g (w⁻¹ / (v / w)) := by
   have hi : w⁻¹ / (v / w) = v⁻¹ := by field_simp
   rw [hi]
   apply mul_left_cancel₀ hw0
   calc
     w * g w⁻¹ = v * g v⁻¹ := heq
     _ = w * (v / w * g v⁻¹) := by field_simp
 have H := ga p hp hn hcv g hg0 hga hg
   (v / w) hω w⁻¹ ht he
 exact ((div_eq_one_iff_eq hw0).mp H).symm
end EHP
end
section
open Polynomial Complex Filter Metric Set Asymptotics
open scoped Topology
namespace EHP
theorem ju (p : ℂ[X]) (hn : 0 < p.natDegree)
   (f : ℂ -> ℂ) (bM : InjOn f {w : ℂ | 1 < ‖w‖})
   (hpower : ∀ w, 1 < ‖w‖ -> p.eval (f w) = w ^ p.natDegree)
   (r : ℝ) (hr : 1 < r) :
   {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} = f '' sphere (0 : ℂ) r := by
 have hr0 : 0 < r := zero_lt_one.trans hr
 have hi : InjOn f {w : ℂ | r ≤ ‖w‖} := bM.mono (fun _ hw => hr.trans_le hw)
 have hpw : ∀ w, r ≤ ‖w‖ -> p.eval (f w) = w ^ p.natDegree :=
   fun w hw => hpower w (hr.trans_le hw)
 ext z
 constructor
 · intro hz
   obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.eval z) hn
   have ci : ‖w‖ ^ p.natDegree = r ^ p.natDegree := by
     rw [← norm_pow, hw]
     exact hz
   have hwr : ‖w‖ = r := le_antisymm
     (le_of_pow_le_pow_left₀ hn.ne' hr0.le ci.le)
     (le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg w) ci.ge)
   have mB : z ∈ {z : ℂ | p.eval z = w ^ p.natDegree} := hw.symm
   rw [kL p hn f r hr0 hi hpw w hwr.ge] at mB
   obtain ⟨u, hu, hzu⟩ := mB
   have ny := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
   refine ⟨u * w, ?_, hzu⟩
   simp only [mem_sphere, dist_zero_right, norm_mul, ny, one_mul, hwr]
 · rintro ⟨w, hw, rfl⟩
   have hwr : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using hw
   change ‖p.eval (f w)‖ = r ^ p.natDegree
   rw [hpower w (by simpa only [hwr] using hr), norm_pow, hwr]
end EHP
end
section
open Metric Set Filter MeasureTheory Complex
open scoped Topology Real
namespace EHP
theorem fr
   (f g : ℂ -> ℂ -> ℂ) (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
   (hf : ∀ β ∈ U, AnalyticOnNhd ℂ (f β) V)
   (hg : ∀ β ∈ U, AnalyticOnNhd ℂ (g β) V)
   (aQ : ∀ β ∈ U, ∀ z ∈ V, HasDerivAt (fun t => f t z) (g β z) β)
   (aC : ∀ β ∈ U, ∃ s ∈ 𝓝 β, ∃ B : ℝ, ∀ t ∈ s, ∀ z ∈ V, ‖g t z‖ ≤ B)
   (β z : ℂ) (hβ : β ∈ U) (hz : z ∈ V) :
   HasDerivAt (fun t => deriv (f t) z) (deriv (g β) z) β := by
 obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hz)
 obtain ⟨s, hs, B, hB⟩ := aC β hβ
 let k : ℂ -> ℂ := fun w => 1 / (w - z) ^ 2
 have hks : ContinuousOn k (sphere z |ρ|) := by
   apply continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
   intro w hw
   apply pow_ne_zero _
   apply sub_ne_zero.mpr
   intro he
   change w = z at he
   subst w
   have hh : (0 : ℝ) = ρ := by
     simpa only [mem_sphere, dist_self, abs_of_pos hρ] using hw
   linarith
 have hsV : sphere z |ρ| ⊆ V := by
   rw [abs_of_pos hρ]
   exact sphere_subset_closedBall.trans hρV
 have hcf (t : ℂ) (ht : t ∈ U) : ContinuousOn (fun w => k w * f t w) (sphere z |ρ|) :=
   hks.mul ((hf t ht).continuousOn.mono hsV)
 have hcg (t : ℂ) (ht : t ∈ U) : ContinuousOn (fun w => k w * g t w) (sphere z |ρ|) :=
   hks.mul ((hg t ht).continuousOn.mono hsV)
 have hI := ef
   (F := fun t w => k w * f t w) (F' := fun t w => k w * g t w)
   (c := z) (R := ρ) (bound := fun _ => (1 / ρ ^ 2) * B)
   (s := s ∩ U) (inter_mem hs (hU.mem_nhds hβ)) (by
     filter_upwards [hU.mem_nhds hβ] with t ht
     exact ((hcf t ht).comp_continuous (continuous_circleMap z ρ)
       (circleMap_mem_sphere' z ρ)).aestronglyMeasurable)
   (hcf β hβ).circleIntegrable'
   (((hcg β hβ).comp_continuous (continuous_circleMap z ρ)
     (circleMap_mem_sphere' z ρ)).aestronglyMeasurable) (by
     intro w hw t ht
     have jW : ‖w - z‖ = ρ := by simpa only [mem_sphere, dist_eq_norm, abs_of_pos hρ] using hw
     simp only [norm_mul, k, norm_div, norm_one, norm_pow, jW]
     exact mul_le_mul_of_nonneg_left (hB t ht.1 w (hsV hw)) (by positivity))
   (circleIntegrable_const _ z ρ) (by
     intro w hw t ht
     exact (aQ t ht.2 w (hsV hw)).const_mul (k w))
 let C : ℂ := 2 * (Real.pi : ℂ) * I
 have hC : C ≠ 0 := by simp [C, Real.pi_ne_zero]
 have hIf (t : ℂ) (ht : t ∈ U) :
     (∮ w in C(z, ρ), k w * f t w) = C * deriv (f t) z := by
   simpa only [k, C, smul_eq_mul] using
     ((hf t ht).differentiableOn.mono hρV).deriv_eq_smul_circleIntegral hρ
 have hIg : (∮ w in C(z, ρ), k w * g β w) = C * deriv (g β) z := by
   simpa only [k, C, smul_eq_mul] using
     ((hg β hβ).differentiableOn.mono hρV).deriv_eq_smul_circleIntegral hρ
 have H := hI.2.const_mul C⁻¹
 rw [hIg, ← mul_assoc, inv_mul_cancel₀ hC, one_mul] at H
 apply H.congr_of_eventuallyEq
 filter_upwards [hU.mem_nhds hβ] with t ht
 rw [hIf t ht, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
end EHP
end
section
open Polynomial Metric
namespace EHP
def ar (G p : ℂ[X]) : ℂ[X] := G.comp p % p.derivative
def al (n : ℕ) (G : ℂ[X]) (a : Fin n -> ℂ) : Fin n -> ℂ :=
 fun j => (ar G (aa n a)).coeff j
theorem aJ (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
   AnalyticOnNhd ℂ (al n G) Set.univ :=
 AnalyticOnNhd.pi (fun j : Fin n => dM n hn G j)
theorem aP (G p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
   (ar G p).natDegree < p.natDegree - 1 := by
 have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
 simpa only [ar, natDegree_derivative] using natDegree_mod_lt (G.comp p) hd
theorem dF (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X]) (a : Fin n -> ℂ) :
   al n G a ⟨n - 1, by omega⟩ = 0 := by
 apply coeff_eq_zero_of_natDegree_lt
 simpa only [af] using aP G
   (aa n a) (by simpa only [af])
theorem eg (n : ℕ) (hn : 2 ≤ n) (G p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
   ∃ r > (0 : ℝ), ∃ F : ℂ -> ℂ[X], F 0 = p /\
     (∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) /\
     (∀ j β, β ∈ ball (0 : ℂ) r ->
       HasDerivAt (fun t => (F t).coeff j) ((ar G (F β)).coeff j) β) := by
 let a₀ : Fin n -> ℂ := Polynomial.toFn n p
 have ha₀ : aa n a₀ = p := by
   subst n
   exact ct p hp
 obtain ⟨r, hr, a, ha0, ha⟩ := bZ (al n G)
   (aJ n (by omega) G) a₀
 have ft (j : Fin n) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
     HasDerivAt (fun t => a t j) (al n G (a β) j) β := by
   exact (ContinuousLinearMap.proj j : (Fin n -> ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
 have lV (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) : a β ⟨n - 1, by omega⟩ = 0 := by
   have hd0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
       HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
     simpa only [dF n hn G] using ft ⟨n - 1, by omega⟩ t ht
   have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
     (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
     (fun t ht => (hd0 t ht).deriv) hβ (mem_ball_self hr)
   rw [ha0] at H
   have hc0 : a₀ ⟨n - 1, by omega⟩ = 0 := by
     change p.coeff (n - 1) = 0
     simpa only [IsCentered, hd] using hc
   exact H.trans hc0
 refine ⟨r, hr, (fun β => aa n (a β)), ?_, ?_, ?_⟩
 · simpa only [ha0] using ha₀
 · intro β hβ
   exact ⟨az n _, af n _,
     (aG n (by omega) _).mpr (lV β hβ)⟩
 · intro j β hβ
   by_cases hj : j < n
   · simpa only [aq n _ ⟨j, hj⟩, al] using
       ft ⟨j, hj⟩ β hβ
   · have hR : (ar G (aa n (a β))).coeff j = 0 := by
       apply coeff_eq_zero_of_natDegree_lt
       have H := aP G (aa n (a β))
         (by simpa only [af])
       rw [af] at H
       omega
     simp only [ay n _ j (by omega), hR]
     exact hasDerivAt_const β _
end EHP
end
section
open Polynomial
namespace EHP
theorem dm (n : ℕ) (a : Fin n -> ℂ) :
   Polynomial.toFn n (aa n a) = a := by
 funext j
 exact aq n a j
theorem cd (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
   (a : ℂ -> Fin n -> ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
   (h0 : 0 ∈ U) (bA : IsCentered (aa n (a 0)))
   (ha : ∀ β ∈ U, HasDerivAt a (al n G (a β)) β) :
   (∀ β ∈ U, IsCentered (aa n (a β))) /\
   (∀ j β, β ∈ U -> HasDerivAt (fun t => (aa n (a t)).coeff j)
     ((ar G (aa n (a β))).coeff j) β) := by
 have ft (j : Fin n) (β : ℂ) (hβ : β ∈ U) :
     HasDerivAt (fun t => a t j) (al n G (a β) j) β :=
   (ContinuousLinearMap.proj j : (Fin n -> ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
 constructor
 · intro β hβ
   apply (aG n (by omega) _).mpr
   have hd0 (t : ℂ) (ht : t ∈ U) : HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
     simpa only [dF n hn G] using ft ⟨n - 1, by omega⟩ t ht
   have H := hU.is_const_of_deriv_eq_zero hUc
     (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
     (fun t ht => (hd0 t ht).deriv) hβ h0
   exact H.trans ((aG n (by omega) _).mp bA)
 · intro j β hβ
   by_cases hj : j < n
   · simpa only [aq n _ ⟨j, hj⟩, al] using
       ft ⟨j, hj⟩ β hβ
   · have hR : (ar G (aa n (a β))).coeff j = 0 := by
       apply coeff_eq_zero_of_natDegree_lt
       have H := aP G (aa n (a β))
         (by simpa only [af])
       rw [af] at H
       omega
     simp only [ay n _ j (by omega), hR]
     exact hasDerivAt_const β _
end EHP
end
section
open Polynomial Metric
namespace EHP
def av (n : ℕ) (G : ℂ[X]) (x : (Fin n -> ℂ) × ℂ) :
   (Fin n -> ℂ) × ℂ :=
 (al n G x.1,
   (G.comp (aa n x.1) /
     (aa n x.1).derivative).eval x.2)
theorem bd (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
   AnalyticOnNhd ℂ (av n G) Set.univ := by
 have ha : AnalyticOnNhd ℂ
     (fun x : (Fin n -> ℂ) × ℂ => al n G x.1) Set.univ :=
   (aJ n hn G).comp
     (fun x _ => (ContinuousLinearMap.fst ℂ (Fin n -> ℂ) ℂ).analyticAt x)
     (Set.mapsTo_univ _ _)
 exact ha.prod (cU n hn G)
theorem monicFromCoefficients_toFn_of_degree (p : ℂ[X]) (n : ℕ)
   (hp : p.Monic) (hd : p.natDegree = n) :
   aa n (Polynomial.toFn n p) = p := by
 subst n
 exact ct p hp
theorem dK (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
   (F : ℂ -> ℂ[X]) (r : ℝ) (hr : 0 < r)
   (hF : ∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) r ->
     HasDerivAt (fun t => (F t).coeff j) ((ar G (F β)).coeff j) β)
   (z : ℂ) :
   ∃ ρ > (0 : ℝ), ρ ≤ r /\ ∃ φ : ℂ -> ℂ, φ 0 = z /\
     ∀ β ∈ ball (0 : ℂ) ρ,
       HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have iJ (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
     aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have ha (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
     HasDerivAt a (al n G (a β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, iJ β hβ] using! aQ j β hβ
 obtain ⟨s, hs, γ, hγ0, hγ⟩ := bZ (av n G)
   (bd n (by omega) G) (a 0, z)
 let ρ : ℝ := min r s
 have hρ : 0 < ρ := lt_min hr hs
 have hρr : ρ ≤ r := min_le_left _ _
 have hρs : ρ ≤ s := min_le_right _ _
 have heq : Set.EqOn a (fun β => (γ β).1) (ball (0 : ℂ) ρ) := by
   apply aU (al n G) (a 0)
     (aJ n (by omega) G (a 0) (Set.mem_univ _))
     a (fun β => (γ β).1) (ball (0 : ℂ) ρ) isOpen_ball
     (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
   · intro β hβ
     exact ha β (ball_subset_ball hρr hβ)
   · intro β hβ
     exact (hγ β (ball_subset_ball hρs hβ)).fst
   · rfl
   · simpa only [hγ0]
 refine ⟨ρ, hρ, hρr, (fun β => (γ β).2), ?_, ?_⟩
 · simpa only [hγ0]
 · intro β hβ
   have H := (hγ β (ball_subset_ball hρs hβ)).snd
   change HasDerivAt (fun β => (γ β).2)
     ((G.comp (aa n (γ β).1) /
       (aa n (γ β).1).derivative).eval (γ β).2) β at H
   have he : a β = (γ β).1 := heq hβ
   rwa [← he, iJ β (ball_subset_ball hρr hβ)] at H
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem bc (F : ℂ -> ℂ[X]) (R : ℂ[X])
   (φ : ℂ -> ℂ) (φ' β : ℂ) (N : ℕ)
   (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
   (hF : ∀ j < N, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
   (hφ : HasDerivAt φ φ' β) :
   HasDerivAt (fun t => (F t).eval (φ t))
     (R.eval (φ β) + (F β).derivative.eval (φ β) * φ') β := by
 have H := HasDerivAt.fun_sum (u := Finset.range N)
   (fun j hj => (hF j (Finset.mem_range.mp hj)).mul (hφ.pow j))
 simp only [Pi.mul_apply, Pi.pow_apply] at H
 have he : (∑ j ∈ Finset.range N,
     (R.coeff j * φ β ^ j + (F β).coeff j * ((j : ℂ) * φ β ^ (j - 1) * φ'))) =
     R.eval (φ β) + (F β).derivative.eval (φ β) * φ' := by
   rw [Finset.sum_add_distrib, ← eval_eq_sum_range' hR,
     Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) N hN.self_of_nhds,
     Finset.sum_mul]
   congr 1
   apply Finset.sum_congr rfl
   intro j hj
   ring
 rw [he] at H
 apply H.congr_of_eventuallyEq
 filter_upwards [hN] with t ht
 exact eval_eq_sum_range' ht (φ t)
theorem db (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (G : ℂ[X])
   (β : ℂ) (n : ℕ) (hn : 2 ≤ n)
   (fs : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
   (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
     ((ar G (F β)).coeff j) β)
   (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
   HasDerivAt (fun t => (F t).eval (φ t)) (G.eval ((F β).eval (φ β))) β := by
 have hd : (F β).natDegree = n := fs.self_of_nhds
 have hR : (ar G (F β)).natDegree < n + 1 := by
   have H := aP G (F β) (by omega)
   omega
 have H := bc F (ar G (F β)) φ _ β (n + 1)
   (fs.mono (fun t ht => by omega)) hR (fun j _ => hF j) hφ
 convert H using 1
 have he := congrArg (fun p : ℂ[X] => p.eval (φ β))
   (EuclideanDomain.div_add_mod (G.comp (F β)) (F β).derivative)
 simpa only [eval_add, eval_mul, eval_comp, ar, add_comm] using he.symm
end EHP
end
section
namespace EHP
def mobius (β w : ℂ) : ℂ := w / (1 - β * w)
theorem mobius_denominator_ne_zero {β w : ℂ} (hβ : ‖β‖ < 1) (hw : ‖w‖ ≤ 1) :
   1 - β * w ≠ 0 := by
 intro h
 have hm : β * w = 1 := (sub_eq_zero.mp h).symm
 have hlt : ‖β * w‖ < 1 := by
   rw [norm_mul]
   exact (mul_le_of_le_one_right (norm_nonneg β) hw).trans_lt hβ
 simp [hm] at hlt
theorem jS {β w : ℂ} (hw : 1 - β * w ≠ 0) :
   mobius (-β) (mobius β w) = w := by
 have hi : 1 - (-β) * mobius β w = (1 - β * w)⁻¹ := by
   dsimp [mobius]
   field_simp
   ring
 rw [mobius, hi, div_inv_eq_mul, mobius, div_mul_cancel₀ _ hw]
theorem bn {β w : ℂ} (hw : 1 - β * w ≠ 0) :
   HasDerivAt (fun t : ℂ => mobius t w) (mobius β w ^ 2) β := by
 have h := (hasDerivAt_const β w).div
   ((hasDerivAt_const β (1 : ℂ)).sub ((hasDerivAt_id β).mul_const w)) hw
 convert h using 1
 all_goals try with_reducible_and_instances rfl
 all_goals first | rfl | (simp only [mobius, Pi.sub_apply, Pi.div_apply, id]; field_simp [hw]; ring)
theorem jq (z : ℂ) :
   ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
 simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
   Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
 ring
theorem cf (β u : ℂ) :
   ‖u‖ = ‖1 + β * u‖ ↔
     (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 := by
 rw [← sq_eq_sq₀ (norm_nonneg u) (norm_nonneg (1 + β * u)),
   jq, norm_mul, mul_pow]
 constructor <;> intro h <;> nlinarith
theorem iV (β : ℂ) (hβ : ‖β‖ < 1) :
   mobius β '' {w : ℂ | ‖w‖ = 1} =
     {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} := by
 ext u
 constructor
 · rintro ⟨w, hw, rfl⟩
   apply (cf β (mobius β w)).mp
   have hd := mobius_denominator_ne_zero hβ hw.le
   have he : mobius β w = w * (1 + β * mobius β w) := by
     have kK : mobius β w * (1 - β * w) = w := by
       exact div_mul_cancel₀ w hd
     linear_combination kK
   calc
     ‖mobius β w‖ = ‖w * (1 + β * mobius β w)‖ := congrArg norm he
     _ = ‖1 + β * mobius β w‖ := by rw [norm_mul, hw, one_mul]
 · intro h
   have he := (cf β u).mpr h
   have hd : 1 + β * u ≠ 0 := by
     intro hz
     have hu : u = 0 := norm_eq_zero.mp (by simpa [hz] using he)
     simp [hu] at hz
   refine ⟨mobius (-β) u, ?_, ?_⟩
   · dsimp [mobius]
     rw [neg_mul, sub_neg_eq_add, norm_div, he, div_self (norm_ne_zero_iff.mpr hd)]
   · simpa using jS (β := -β) (w := u) (by simpa using hd)
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem cs (f : ℂ -> ℂ) (w : ℂ) (r : ℝ) (hr : 0 < r)
   (hf : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt f (f β ^ 2) β)
   (hf0 : f 0 = w) (eb : ∀ β ∈ ball (0 : ℂ) r, 1 - β * w ≠ 0) :
   Set.EqOn f (fun β => mobius β w) (ball (0 : ℂ) r) := by
 apply aU (fun u : ℂ => u ^ 2) w (analyticAt_id.pow 2)
   f (fun β => mobius β w) (ball (0 : ℂ) r) isOpen_ball
   (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf
 · intro β hβ
   exact bn (eb β hβ)
 · exact hf0
 · simp [mobius]
theorem cw (β w : ℂ)
   (hβ : ‖β‖ < 1 / (‖w‖ + 1)) : 1 - β * w ≠ 0 := by
 have H := (lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp hβ
 have ci : ‖β * w‖ < 1 := by
   rw [norm_mul]
   nlinarith [norm_nonneg β]
 intro he
 have hm : β * w = 1 := (sub_eq_zero.mp he).symm
 rw [hm, norm_one] at ci
 exact lt_irrefl _ ci
theorem eV (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
   ∃ r > (0 : ℝ), ∃ F : ℂ -> ℂ[X], F 0 = p /\
     (∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) /\
     (∀ j β, β ∈ ball (0 : ℂ) r -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β) /\
     ∀ z : ℂ, ∃ ρ > (0 : ℝ), ρ ≤ r /\ ∃ φ : ℂ -> ℂ, φ 0 = z /\
       (∀ β ∈ ball (0 : ℂ) ρ, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) /\
       (∀ β ∈ ball (0 : ℂ) ρ, (F β).eval (φ β) = mobius β (p.eval z)) := by
 obtain ⟨r, hr, F, hF0, hF, aQ⟩ := eg n hn (X ^ 2) p hp hd hc
 refine ⟨r, hr, F, hF0, hF, ?_, ?_⟩
 · simpa only [ar, pow_comp, X_comp, ad] using aQ
 · intro z
   obtain ⟨s, hs, hsr, φ, hφ0, hφ⟩ := dK n hn (X ^ 2) F r hr
     (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) aQ z
   let ρ : ℝ := min s (1 / (‖p.eval z‖ + 1))
   have hρ : 0 < ρ := by dsimp [ρ]; positivity
   have hρs : ρ ≤ s := min_le_left _ _
   have hρr : ρ ≤ r := hρs.trans hsr
   have iz (β : ℂ) (hβ : β ∈ ball (0 : ℂ) ρ) :
       HasDerivAt (fun t => (F t).eval (φ t)) ((F β).eval (φ β) ^ 2) β := by
     have hb : β ∈ ball (0 : ℂ) r := ball_subset_ball hρr hβ
     have eC : ∀ᶠ t in 𝓝 β, (F t).natDegree = n :=
       Filter.mem_of_superset (isOpen_ball.mem_nhds hb) (fun t ht => (hF t ht).2.1)
     simpa only [eval_pow, Polynomial.eval_X] using db F φ (X ^ 2) β n hn
       eC (fun j => aQ j β hb) (hφ β (ball_subset_ball hρs hβ))
   refine ⟨ρ, hρ, hρr, φ, hφ0, ?_, ?_⟩
   · intro β hβ
     simpa only [pow_comp, X_comp, deformationQuotient] using
       hφ β (ball_subset_ball hρs hβ)
   · apply cs (fun t => (F t).eval (φ t)) (p.eval z) ρ hρ iz
     · simp only [hF0, hφ0]
     · intro β hβ
       apply cw
       have H : ‖β‖ < ρ := by simpa using hβ
       exact H.trans_le (min_le_right _ _)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem co (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
   AnalyticOnNhd ℂ
     (fun x : (Fin n -> ℂ) × ℂ =>
       (G.comp (aa n x.1) /
         (aa n x.1).derivative).derivative.eval x.2) Set.univ := by
 have H := bS n (aX n G).derivative
 simpa only [← derivative_map, aY n hn G] using H
end EHP
end
section
open Polynomial
namespace EHP
theorem dg (m : ℕ) (p q : ℂ[X]) :
   Polynomial.derivative^[m] (p + q) =
     Polynomial.derivative^[m] p + Polynomial.derivative^[m] q := by
 induction m with
 | zero => rfl
 | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_add]
theorem dA (p q : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
   (hp : ∀ j < m - 1, (Polynomial.derivative^[j] p).eval z = 0) :
   (Polynomial.derivative^[m] (p * q)).eval z =
     (Polynomial.derivative^[m] p).eval z * q.eval z +
       (m : ℂ) * (Polynomial.derivative^[m - 1] p).eval z * q.derivative.eval z := by
 classical
 rw [iterate_derivative_mul]
 simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
 have hs : ({0, 1} : Fs ℕ) ⊆ Finset.range (m + 1) := by
   intro j hj
   simp only [Finset.mem_insert, Finset.mem_singleton] at hj
   rcases hj with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
 rw [← Finset.sum_subset hs]
 · simp [Function.iterate_zero_apply, Function.iterate_one, mul_assoc]
 · intro j hj hnot
   have hjm : j ≤ m := by simpa using hj
   have hj2 : 2 ≤ j := by
     simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
     omega
   rw [hp (m - j) (by omega)]
   simp
theorem ev (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
   (hp : ∀ j, 1 ≤ j -> j < m -> (Polynomial.derivative^[j] p).eval z = 0) :
   (Polynomial.derivative^[m] (p ^ 2)).eval z =
     2 * p.eval z * (Polynomial.derivative^[m] p).eval z := by
 classical
 rw [pow_two, iterate_derivative_mul]
 simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
 have hs : ({0, m} : Fs ℕ) ⊆ Finset.range (m + 1) := by
   intro j hj
   simp only [Finset.mem_insert, Finset.mem_singleton] at hj
   rcases hj with rfl | rfl <;> simp
 rw [← Finset.sum_subset hs]
 · simp only [Finset.sum_pair (by omega : (0 : ℕ) ≠ m), Nat.choose_zero_right,
     Nat.sub_zero, Function.iterate_zero_apply, Nat.cast_one, one_mul,
     Nat.choose_self, Nat.sub_self, eval_one]
   ring
 · intro j hj hnot
   have hjm : j ≤ m := by simpa using hj
   have hj0 : j ≠ 0 := by
     simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
     exact hnot.1
   have ot : j ≠ m := by
     simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
     exact hnot.2
   rw [hp j (by omega) (by omega)]
   simp
theorem fg (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
   (hp : ∀ j, 1 ≤ j -> j < m -> (Polynomial.derivative^[j] p).eval z = 0) :
   (Polynomial.derivative^[m] (ad p)).eval z +
       (Polynomial.derivative^[m + 1] p).eval z * (deformationQuotient p).eval z =
     (2 * p.eval z - (m : ℂ) * (deformationQuotient p).derivative.eval z) *
       (Polynomial.derivative^[m] p).eval z := by
 have H := congrArg (fun q : ℂ[X] => (Polynomial.derivative^[m] q).eval z)
   (fV p)
 rw [dg, eval_add,
   ev p z m hm hp,
   dA p.derivative (deformationQuotient p) z m hm] at H
 · have he (j : ℕ) : Polynomial.derivative^[j] p.derivative =
       Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
   rw [he m, he (m - 1), Nat.sub_add_cancel hm] at H
   linear_combination -H
 · intro j hj
   have he : Polynomial.derivative^[j] p.derivative =
       Polynomial.derivative^[j + 1] p := (Function.iterate_succ_apply _ j p).symm
   rw [he]
   exact hp (j + 1) (by omega) (by omega)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem dp (F : ℂ -> ℂ[X]) (R : ℂ[X])
   (φ : ℂ -> ℂ) (φ' β : ℂ) (N m : ℕ)
   (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
   (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
   (hφ : HasDerivAt φ φ' β) :
   HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
     ((Polynomial.derivative^[m] R).eval (φ β) +
       (Polynomial.derivative^[m + 1] (F β)).eval (φ β) * φ') β := by
 have hN' : ∀ᶠ t in 𝓝 β, (Polynomial.derivative^[m] (F t)).natDegree < N := by
   filter_upwards [hN] with t ht
   exact (natDegree_iterate_derivative (F t) m).trans_lt ((Nat.sub_le _ _).trans_lt ht)
 have hR' : (Polynomial.derivative^[m] R).natDegree < N :=
   (natDegree_iterate_derivative R m).trans_lt ((Nat.sub_le _ _).trans_lt hR)
 have dC (j : ℕ) : HasDerivAt
     (fun t => (Polynomial.derivative^[m] (F t)).coeff j)
     ((Polynomial.derivative^[m] R).coeff j) β := by
   simpa only [coeff_iterate_derivative, nsmul_eq_mul] using!
     (hF (j + m)).const_mul ((j + m).descFactorial m : ℂ)
 have H := bc (fun t => Polynomial.derivative^[m] (F t))
   (Polynomial.derivative^[m] R) φ φ' β N hN' hR' (fun j _ => dC j) hφ
 simpa only [Function.iterate_succ_apply'] using H
theorem ez (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (β : ℂ) (m : ℕ) (hm : 1 ≤ m)
   (fs : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
   (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
   (kX : ∀ j, 1 ≤ j -> j < m ->
     (Polynomial.derivative^[j] (F β)).eval (φ β) = 0) :
   HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
     ((2 * (F β).eval (φ β) - (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) *
       (Polynomial.derivative^[m] (F β)).eval (φ β)) β := by
 have hd : (F β).natDegree = n := fs.self_of_nhds
 have hR : (ad (F β)).natDegree < n + 1 := by
   have H := dj (F β) (by omega)
   omega
 have H := dp F (ad (F β)) φ _ β (n + 1) m
   (fs.mono (fun t ht => by omega)) hR hF hφ
 rwa [fg (F β) (φ β) m hm kX] at H
theorem cy (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
   (M : ℕ) (bR : ∀ j, 1 ≤ j -> j ≤ M ->
     (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0) :
   ∀ m, 1 ≤ m -> m ≤ M -> ∀ β ∈ U,
     (Polynomial.derivative^[m] (F β)).eval (φ β) = 0 := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have iJ (β : ℂ) (hβ : β ∈ U) : aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have ha : AnalyticOnNhd ℂ a U := by
   apply AnalyticOnNhd.pi
   intro j
   exact (show DifferentiableOn ℂ (fun t => a t j) U from
     fun β hβ => (aQ j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have hφa : AnalyticOnNhd ℂ φ U :=
   (show DifferentiableOn ℂ φ U from
     fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have iz : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
   have H := (bS n (aE n)).comp (ha.prod hφa)
     (Set.mapsTo_univ _ _)
   simp only [aL] at H
   apply AnalyticOnNhd.congr hU H
   intro β hβ
   change (aa n (a β)).eval (φ β) = (F β).eval (φ β)
   rw [iJ β hβ]
 have hQ : AnalyticOnNhd ℂ
     (fun β => (deformationQuotient (F β)).derivative.eval (φ β)) U := by
   have H := (co n (by omega) (X ^ 2)).comp
     (ha.prod hφa) (Set.mapsTo_univ _ _)
   apply AnalyticOnNhd.congr hU H
   intro β hβ
   change ((X ^ 2).comp (aa n (a β)) /
     (aa n (a β)).derivative).derivative.eval (φ β) = _
   simp only [iJ β hβ, pow_comp, X_comp, deformationQuotient]
 intro m
 induction m using Nat.strong_induction_on with
 | h m ih =>
   intro hm hMm
   have hA : AnalyticAt ℂ
       (fun β => 2 * (F β).eval (φ β) -
         (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) 0 :=
     ((analyticOnNhd_const.mul iz).sub (analyticOnNhd_const.mul hQ)) 0 h0
   apply dd _ _ U hU hUc h0 hA _ (bR m hm hMm)
   intro β hβ
   exact ez n hn F φ β m hm
     (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
     (fun j => aQ j β hβ) (hφ β hβ)
     (fun j hj hjm => ih j hjm hj (by omega) β hβ)
end EHP
end
section
open Polynomial
namespace EHP
theorem bg (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (φ : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
   ∀ β ∈ U, (F 0).derivative.rootMultiplicity (φ 0) ≤
     (F β).derivative.rootMultiplicity (φ β) := by
 let M := (F 0).derivative.rootMultiplicity (φ 0)
 have bR (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
     (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0 := by
   have H := isRoot_iterate_derivative_of_lt_rootMultiplicity
     (p := (F 0).derivative) (t := φ 0) (n := j - 1) (by dsimp [M] at hjM; omega)
   change (Polynomial.derivative^[j - 1] (F 0).derivative).eval (φ 0) = 0 at H
   rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj] at H
   exact H
 have H := cy n hn F φ U hU hUc h0 hF aQ hφ M bR
 intro β hβ
 by_cases hM : M = 0
 · change M ≤ _
   simp only [hM, Nat.zero_le]
 · have nB : (F β).derivative ≠ 0 := derivative_ne_zero.mpr (by
     rw [(hF β hβ).2]
     omega)
   have oj := lt_rootMultiplicity_of_isRoot_iterate_derivative
     (p := (F β).derivative) (t := φ β) (n := M - 1) nB (fun j hj => by
       change (Polynomial.derivative^[j] (F β).derivative).eval (φ β) = 0
       rw [← Function.iterate_succ_apply]
       exact H (j + 1) (by omega) (by omega) β hβ)
   change M ≤ _
   omega
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem ck (p q : ℂ[X]) (f : ℂ -> ℂ)
   (hd : p.natDegree = q.natDegree)
   (bM : Set.InjOn f {z | z ∈ p.roots})
   (hm : ∀ z ∈ p.roots, p.rootMultiplicity z ≤ q.rootMultiplicity (f z)) :
   p.roots.map f = q.roots := by
 classical
 apply Multiset.eq_of_le_of_card_le
 · apply Multiset.le_iff_count.mpr
   intro w
   by_cases hw : w ∈ p.roots.map f
   · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
     rw [Multiset.count_map_eq_count f p.roots bM z hz, count_roots, count_roots]
     exact hm z hz
   · simp only [Multiset.count_eq_zero_of_notMem hw, Nat.zero_le]
 · rw [Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
     ← (IsAlgClosed.splits q).natDegree_eq_card_roots, hd]
theorem cj (S : Fs ℂ) (φ : ℂ -> ℂ -> ℂ)
   (bR : ∀ z ∈ S, φ z 0 = z) (eQ : ∀ z ∈ S, ContinuousAt (φ z) 0) :
   ∀ᶠ β in 𝓝 (0 : ℂ), Set.InjOn (fun z => φ z β) (S : Set ℂ) := by
 classical
 have H : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, ∀ w ∈ S, φ z β = φ w β -> z = w := by
   apply (eventually_all_finset S).mpr
   intro z hz
   apply (eventually_all_finset S).mpr
   intro w hw
   by_cases hzw : z = w
   · exact Eventually.of_forall (fun _ _ => hzw)
   · have Hne := ((eQ z hz).ne_iff_eventually_ne (eQ w hw)).mp
       (by simpa only [bR z hz, bR w hw] using hzw)
     filter_upwards [Hne] with β hβ
     exact fun h => False.elim (hβ h)
 exact H
theorem cP (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
   ∃ r > (0 : ℝ), ∃ F : ℂ -> ℂ[X], F 0 = p /\
     (∀ β ∈ ball (0 : ℂ) r, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) /\
     (∀ j β, β ∈ ball (0 : ℂ) r -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β) /\
     ∀ᶠ β in 𝓝 (0 : ℂ),
       (F β).derivative.roots.map (F β).eval =
         p.derivative.roots.map (fun z => mobius β (p.eval z)) := by
 classical
 obtain ⟨r, hr, F, hF0, hF, aQ, hsource⟩ := eV n hn p hp hd hc
 choose ρ hρ hρr φ hφ0 hφ cB using hsource
 let S := p.derivative.roots.toFinset
 have eQ (z : ℂ) : ContinuousAt (φ z) 0 := (hφ z 0 (mem_ball_self (hρ z))).continuousAt
 have bM := cj S φ
   (fun z _ => hφ0 z) (fun z _ => eQ z)
 have mz : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, β ∈ ball (0 : ℂ) (ρ z) :=
   (eventually_all_finset S).mpr (fun z _ => ball_mem_nhds (0 : ℂ) (hρ z))
 refine ⟨r, hr, F, hF0, hF, aQ, ?_⟩
 filter_upwards [bM, mz, ball_mem_nhds (0 : ℂ) hr] with β hinjβ hballsβ hβ
 have hm (z : ℂ) (hz : z ∈ p.derivative.roots) :
     p.derivative.rootMultiplicity z ≤ (F β).derivative.rootMultiplicity (φ z β) := by
   have H := bg n hn F (φ z)
     (ball (0 : ℂ) (ρ z)) isOpen_ball (convex_ball (0 : ℂ) (ρ z)).isPreconnected
     (mem_ball_self (hρ z))
     (fun t ht => ⟨(hF t (ball_subset_ball (hρr z) ht)).1,
       (hF t (ball_subset_ball (hρr z) ht)).2.1⟩)
     (fun j t ht => aQ j t (ball_subset_ball (hρr z) ht)) (hφ z)
     β (hballsβ z (by simpa [S] using hz))
   simpa only [hF0, hφ0 z] using H
 have lO := ck p.derivative (F β).derivative
   (fun z => φ z β) (by rw [natDegree_derivative, natDegree_derivative, hd, (hF β hβ).2.1])
   (fun x hx y hy hxy => hinjβ (by simpa [S] using hx) (by simpa [S] using hy) hxy) hm
 rw [← lO, Multiset.map_map]
 apply Multiset.map_congr rfl
 intro z hz
 exact cB z β (hballsβ z (by simpa [S] using hz))
end EHP
end
section
open Polynomial
namespace EHP
def cq (n : ℕ) (w : ℂ) : MvPolynomial (Fin n) ℂ :=
 Polynomial.resultant (ax n)
   (aE n - C (MvPolynomial.C w)) (n - 1) n
def aK (n : ℕ) (p : ℂ[X]) (w : ℂ) : ℂ :=
 Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n
theorem cu (n : ℕ) (a : Fin n -> ℂ) (w : ℂ) :
   MvPolynomial.eval a (cq n w) =
     aK n (aa n a) w := by
 have h₁ := aw n a
 have h₂ : (aE n - C (MvPolynomial.C w)).map (MvPolynomial.eval a) =
     aa n a - C w := by
   rw [Polynomial.map_sub, aL, Polynomial.map_C, MvPolynomial.eval_C]
 exact (resultant_map_map (ax n)
   (aE n - C (MvPolynomial.C w)) (n - 1) n (MvPolynomial.eval a)).symm.trans
     (congrArg₂ (fun f g : ℂ[X] => Polynomial.resultant f g (n - 1) n) h₁ h₂)
theorem dt (n : ℕ) (w : ℂ) :
   AnalyticOnNhd ℂ (fun a : Fin n -> ℂ => aK n (aa n a) w)
     Set.univ := by
 simpa only [cu] using
   AnalyticOnNhd.eval_mvPolynomial (cq n w)
theorem criticalResultant_eq_product (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
   aK n p w =
     (p.derivative.roots.map (fun z => p.eval z - w)).prod := by
 have hn0 : 0 < p.natDegree := by omega
 have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
 have ci : C (n : ℂ)⁻¹ * p.derivative = as p := by
   simp only [as, hd]
 have fs : (p - C w).natDegree ≤ n := by
   simpa only [hd, natDegree_C, Nat.max_zero] using natDegree_sub_le p (C w)
 have H := resultant_eq_prod_eval (as p) (p - C w) n fs
   (IsAlgClosed.splits _)
 rw [aZ p hn0, hd,
   (be p hp hn0).leadingCoeff, one_pow, one_mul] at H
 change Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n = _
 rw [ci, H]
 simp only [as, hd, roots_C_mul _ (inv_ne_zero hnc),
   eval_sub, Polynomial.eval_C]
theorem bL (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (z : ℂ) (hz : IsCriticalPoint p z) :
   aK n p (p.eval z) = 0 := by
 rw [criticalResultant_eq_product n (by omega) p hp hd]
 apply Multiset.prod_eq_zero
 apply Multiset.mem_map.mpr
 exact ⟨z, (mem_roots (derivative_ne_zero.mpr (by omega))).mpr hz, sub_self _⟩
end EHP
end
section
open Polynomial
namespace EHP
theorem ea (n : ℕ) (hn : 1 ≤ n) (G : ℂ[X])
   (F H : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (hH : ∀ β ∈ U, (H β).Monic /\ (H β).natDegree = n)
   (hdF : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ar G (F β)).coeff j) β)
   (hdH : ∀ j β, β ∈ U -> HasDerivAt (fun t => (H t).coeff j)
     ((ar G (H β)).coeff j) β)
   (bR : F 0 = H 0) : Set.EqOn F H U := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 let b : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (H β)
 have iJ (β : ℂ) (hβ : β ∈ U) : aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have mX (β : ℂ) (hβ : β ∈ U) : aa n (b β) = H β :=
   monicFromCoefficients_toFn_of_degree (H β) n (hH β hβ).1 (hH β hβ).2
 have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (al n G (a β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, iJ β hβ] using! hdF j β hβ
 have hb (β : ℂ) (hβ : β ∈ U) : HasDerivAt b (al n G (b β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, mX β hβ] using! hdH j β hβ
 have hba : b 0 = a 0 := by simp only [a, b, bR]
 have heq := aU (al n G) (a 0)
   (aJ n (by omega) G (a 0) (Set.mem_univ _))
   a b U hU hUc h0 ha hb rfl hba
 intro β hβ
 rw [← iJ β hβ, ← mX β hβ, heq hβ]
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem eM (s : Ms ℂ) (f : ℂ -> ℂ -> ℂ) (U : Set ℂ)
   (hf : ∀ z ∈ s, AnalyticOnNhd ℂ (f z) U) :
   AnalyticOnNhd ℂ (fun β => (s.map (fun z => f z β)).prod) U := by
 induction s using Multiset.induction_on with
 | empty => simpa only [Multiset.map_zero, Multiset.prod_zero] using
     (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U)
 | @cons z s ih =>
   have hz := hf z (Multiset.mem_cons_self _ _)
   have hs := ih (fun w hw => hf w (Multiset.mem_cons_of_mem hw))
   simpa only [Multiset.map_cons, Multiset.prod_cons] using! hz.mul hs
theorem dh (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β) :
   ∀ᶠ β in 𝓝 (0 : ℂ), (F β).derivative.roots.map (F β).eval =
     (F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z)) := by
 obtain ⟨r, hr, H, hH0, hH, hdH, hcv⟩ := cP n hn
   (F 0) (hF 0 h0).1 (hF 0 h0).2 bA
 obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
 let ρ : ℝ := min r ε
 have hρ : 0 < ρ := lt_min hr hε
 have lA : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
 have ma : ball (0 : ℂ) ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
 have heq := ea n (by omega) (X ^ 2) F H
   (ball (0 : ℂ) ρ) isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
   (fun β hβ => hF β (ma hβ))
   (fun β hβ => ⟨(hH β (lA hβ)).1, (hH β (lA hβ)).2.1⟩)
   (fun j β hβ => by
     simpa only [ar, pow_comp, X_comp, ad]
       using (aQ j β (ma hβ)))
   (fun j β hβ => by
     simpa only [ar, pow_comp, X_comp, ad]
       using (hdH j β (lA hβ))) hH0.symm
 filter_upwards [hcv, ball_mem_nhds (0 : ℂ) hρ] with β hcvβ hβ
 rw [heq hβ]
 exact hcvβ
theorem cv (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (eb : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
   (w : ℂ) :
   ∀ β ∈ U, aK n (F β) w =
     ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have iJ (β : ℂ) (hβ : β ∈ U) : aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have ha : AnalyticOnNhd ℂ a U := by
   apply AnalyticOnNhd.pi
   intro j
   exact (show DifferentiableOn ℂ (fun t => a t j) U from
     fun β hβ => (aQ j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
 have hl : AnalyticOnNhd ℂ (fun β => aK n (F β) w) U := by
   have H := (dt n w).comp ha (Set.mapsTo_univ _ _)
   apply AnalyticOnNhd.congr hU H
   intro β hβ
   change aK n (aa n (a β)) w = _
   rw [iJ β hβ]
 have hr : AnalyticOnNhd ℂ
     (fun β => ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod) U := by
   apply eM
   intro z hz
   apply AnalyticOnNhd.sub _ analyticOnNhd_const
   exact (show DifferentiableOn ℂ (fun β => mobius β ((F 0).eval z)) U from
     fun β hβ => (bn (eb β hβ z hz)).differentiableAt.differentiableWithinAt
     ).analyticOnNhd hU
 apply hl.eqOn_of_preconnected_of_eventuallyEq hr hUc h0
 have hcv := dh n hn F U hU h0 hF bA aQ
 filter_upwards [hcv, hU.mem_nhds h0] with β hcvβ hβ
 rw [criticalResultant_eq_product n (by omega) (F β) (hF β hβ).1 (hF β hβ).2]
 have H := congrArg (fun s : Ms ℂ => (s.map (fun v => v - w)).prod) hcvβ
 simpa only [Multiset.map_map, Function.comp_apply] using H
theorem critical_value_of_mobius_flow (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (eb : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
   (β : ℂ) (hβ : β ∈ U) (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) :
   ∃ z, IsCriticalPoint (F 0) z /\ (F β).eval ζ = mobius β ((F 0).eval z) := by
 have H := cv n hn F U hU hUc h0 hF bA aQ eb
   ((F β).eval ζ) β hβ
 rw [bL n hn (F β) (hF β hβ).1 (hF β hβ).2 ζ hζ] at H
 obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
 refine ⟨z, (mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2]; omega))).mp hz, ?_⟩
 exact (sub_eq_zero.mp he).symm
end EHP
end
section
open Polynomial Metric
namespace EHP
theorem bV (β v : ℂ) (r : ℝ)
   (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
   1 - r ≤ ‖1 - β * v‖ := by
 have H : ‖β * v‖ ≤ r := by
   rw [norm_mul]
   exact (mul_le_mul_of_nonneg_left hv (norm_nonneg β)).trans (by simpa using hβ)
 have H' := norm_sub_norm_le (1 : ℂ) (β * v)
 simp only [norm_one] at H'
 linarith
theorem iq (β v : ℂ) (r : ℝ) (hr : r < 1)
   (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
   ‖mobius β v‖ ≤ 1 / (1 - r) := by
 have hd := bV β v r hβ hv
 have hp : 0 < 1 - r := by linarith
 have hdp : 0 < ‖1 - β * v‖ := hp.trans_le hd
 simp only [mobius, norm_div]
 exact div_le_div₀ zero_le_one hv hp hd
theorem dr (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (bA : IsCentered (F 0))
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (bR : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1)
   (r : ℝ) (hr : r < 1) (hUr : U ⊆ closedBall (0 : ℂ) r) :
   ∀ β ∈ U, ∀ ζ, IsCriticalPoint (F β) ζ -> ‖(F β).eval ζ‖ ≤ 1 / (1 - r) := by
 have eb (β : ℂ) (hβ : β ∈ U) (z : ℂ) (hz : z ∈ (F 0).derivative.roots) :
     1 - β * (F 0).eval z ≠ 0 := by
   have hcv := bR z ((mem_roots (derivative_ne_zero.mpr
     (by rw [(hF 0 h0).2]; omega))).mp hz)
   have H := bV β ((F 0).eval z) r
     (by simpa using hUr hβ) hcv
   exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - r) H)
 intro β hβ ζ hζ
 obtain ⟨z, hz, he⟩ := critical_value_of_mobius_flow n hn F U hU hUc h0 hF
   bA aQ eb β hβ ζ hζ
 rw [he]
 exact iq β ((F 0).eval z) r hr (by simpa using hUr hβ) (bR z hz)
theorem cF (n : ℕ) (hn : 2 ≤ n)
   (r : ℝ) (hr : r < 1) :
   ∃ B : ℝ, ∀ (F : ℂ -> ℂ[X]) (U : Set ℂ),
     IsOpen U -> IsPreconnected U -> 0 ∈ U ->
     (∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β)) ->
     (∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
       ((ad (F β)).coeff j) β) ->
     (∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1) ->
     U ⊆ closedBall (0 : ℂ) r -> ∀ β ∈ U, ‖Polynomial.toFn n (F β)‖ ≤ B := by
 obtain ⟨B, hB⟩ := bN n hn (1 / (1 - r))
 refine ⟨B, ?_⟩
 intro F U hU hUc h0 hF aQ bR hUr β hβ
 apply hB
 have heq := monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1
 change IsCentered (aa n (Polynomial.toFn n (F β))) /\ _
 rw [heq]
 exact ⟨(hF β hβ).2.2, dr n hn F U hU hUc h0
   (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 aQ bR r hr hUr β hβ⟩
end EHP
end
section
open Polynomial
namespace EHP
theorem dq (n : ℕ) (hn : 0 < n) (a : Fin n -> ℂ) (z : ℂ) :
   ‖z‖ ≤ ‖a‖ + ‖(aa n a).eval z‖ + 1 := by
 let p := aa n a
 let w := p.eval z
 let q := p - C w
 have hp : p.Monic := az n a
 have hd : p.natDegree = n := af n a
 have hq : q.Monic := hp.sub_of_left (degree_lt_degree (by simpa only [natDegree_C, hd]))
 have hqd : q.natDegree = n := by simp only [q, natDegree_sub_C, hd]
 have iw : q.IsRoot z := by simp [q, w]
 have hc (j : ℕ) (hj : j ∈ Finset.range q.natDegree) :
     ‖q.coeff j‖₊ ≤ ‖a‖₊ + ‖w‖₊ := by
   have hjn : j < n := by simpa only [Finset.mem_range, hqd] using hj
   have mT : p.coeff j = a ⟨j, hjn⟩ := aq n a ⟨j, hjn⟩
   have H : ‖q.coeff j‖ ≤ ‖a‖ + ‖w‖ := by
     calc
       ‖q.coeff j‖ = ‖a ⟨j, hjn⟩ - (C w).coeff j‖ := by simp only [q, coeff_sub, mT]
       _ ≤ ‖a ⟨j, hjn⟩‖ + ‖(C w).coeff j‖ := norm_sub_le _ _
       _ ≤ ‖a‖ + ‖w‖ := add_le_add (norm_le_pi_norm a ⟨j, hjn⟩) (by
         by_cases hj0 : j = 0
         · simp only [hj0, coeff_C_zero, le_refl]
         · simp only [coeff_C_of_ne_zero hj0, norm_zero, norm_nonneg])
   exact_mod_cast H
 have H : q.cauchyBound ≤ ‖a‖₊ + ‖w‖₊ + 1 := by
   simp only [Polynomial.cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
   exact add_le_add (Finset.sup_le hc) le_rfl
 have H' := iw.norm_lt_cauchyBound hq.ne_zero
 exact_mod_cast H'.le.trans H
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem fi (n : ℕ) (hn : 2 ≤ n)
   (γ : ℂ -> (Fin n -> ℂ) × ℂ) (r : ℝ) (hr : 0 < r)
   (hγ : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt γ (av n (X ^ 2) (γ β)) β)
   (hc : IsCentered (aa n (γ 0).1)) :
   (∀ β ∈ ball (0 : ℂ) r, IsCentered (aa n (γ β).1)) /\
   (∀ j β, β ∈ ball (0 : ℂ) r ->
     HasDerivAt (fun t => (aa n (γ t).1).coeff j)
       ((ad (aa n (γ β).1)).coeff j) β) /\
   (∀ β ∈ ball (0 : ℂ) r,
     HasDerivAt (fun t => (aa n (γ t).1).eval (γ t).2)
       (((aa n (γ β).1).eval (γ β).2) ^ 2) β) := by
 obtain ⟨hcen, aQ⟩ := cd n hn (X ^ 2) (fun t => (γ t).1)
   (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hc
   (fun β hβ => (hγ β hβ).fst)
 refine ⟨hcen, ?_, ?_⟩
 · simpa only [ar, pow_comp, X_comp, ad] using aQ
 · intro β hβ
   simpa only [eval_pow, Polynomial.eval_X] using
     db (fun t => aa n (γ t).1)
       (fun t => (γ t).2) (X ^ 2) β n hn
       (Eventually.of_forall (fun _ => af n _))
       (fun j => aQ j β hβ) (hγ β hβ).snd
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem iG (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X]) (φ ψ : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (hUc : IsPreconnected U)
   (hF : ∀ β ∈ U, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ U -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
   (hψ : ∀ β ∈ U, HasDerivAt ψ ((deformationQuotient (F β)).eval (ψ β)) β)
   (β₀ : ℂ) (hβ₀ : β₀ ∈ U) (heq : φ β₀ = ψ β₀) : EqOn φ ψ U := by
 let a : ℂ -> Fin n -> ℂ := fun β => Polynomial.toFn n (F β)
 have iJ (β : ℂ) (hβ : β ∈ U) : aa n (a β) = F β :=
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
 have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (al n (X ^ 2) (a β)) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, ar, pow_comp, X_comp,
     iJ β hβ, ad] using! aQ j β hβ
 have hφpair (β : ℂ) (hβ : β ∈ U) :
     HasDerivAt (fun t => (a t, φ t))
       (av n (X ^ 2) (a β, φ β)) β := by
   simpa only [av, pow_comp, X_comp, iJ β hβ, deformationQuotient]
     using! (ha β hβ).prodMk (hφ β hβ)
 have hψpair (β : ℂ) (hβ : β ∈ U) :
     HasDerivAt (fun t => (a t, ψ t))
       (av n (X ^ 2) (a β, ψ β)) β := by
   simpa only [av, pow_comp, X_comp, iJ β hβ, deformationQuotient]
     using! (ha β hβ).prodMk (hψ β hβ)
 have H := bj (av n (X ^ 2))
   (bd n (by omega) (X ^ 2))
   (fun t => (a t, φ t)) (fun t => (a t, ψ t)) U hU hUc β₀ hβ₀ hφpair hψpair
   (by rw [heq])
 intro β hβ
 exact congrArg Prod.snd (H hβ)
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem bI (β v : ℂ) (r : ℝ) (hβ : ‖β‖ ≤ r) :
   1 - r * ‖v‖ ≤ ‖1 - β * v‖ := by
 have H : ‖β * v‖ ≤ r * ‖v‖ := by
   rw [norm_mul]
   exact mul_le_mul_of_nonneg_right hβ (norm_nonneg v)
 have H' := norm_sub_norm_le (1 : ℂ) (β * v)
 simp only [norm_one] at H'
 linarith
theorem eK (β v : ℂ) (r : ℝ) (hr : r * ‖v‖ < 1)
   (hβ : ‖β‖ ≤ r) : ‖mobius β v‖ ≤ ‖v‖ / (1 - r * ‖v‖) := by
 have hd := bI β v r hβ
 simp only [mobius, norm_div]
 exact div_le_div₀ (norm_nonneg v) le_rfl (by linarith) hd
theorem gS (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
   (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1)
   (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (z : ℂ) (hz : R * ‖p.eval z‖ < 1) :
   ∃ γ : ℂ -> (Fin n -> ℂ) × ℂ, γ 0 = (Polynomial.toFn n p, z) /\
     ∀ β ∈ ball (0 : ℂ) R, HasDerivAt γ (av n (X ^ 2) (γ β)) β := by
 have mD := monicFromCoefficients_toFn_of_degree p n hp hd
 obtain ⟨B, hB⟩ := cF n hn R hR1
 let C : ℝ := ‖p.eval z‖ / (1 - R * ‖p.eval z‖)
 apply bx (av n (X ^ 2))
   (bd n (by omega) (X ^ 2)) (Polynomial.toFn n p, z)
   R (max B (B + C + 1)) hR
 intro r hr hrR γ hγ0 hγ
 let F : ℂ -> ℂ[X] := fun β => aa n (γ β).1
 have hF0 : F 0 = p := by simp only [F, hγ0, mD]
 have hφ0 : (γ 0).2 = z := by simp only [hγ0]
 obtain ⟨hcen, aQ, iz⟩ := fi n hn γ r hr hγ
   (by simpa only [hγ0, mD])
 have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
     (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β) :=
   ⟨az n _, af n _, hcen β hβ⟩
 have mf := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
   (mem_ball_self hr) hF aQ (by simpa only [hF0])
   ((ball_subset_ball hrR).trans ball_subset_closedBall)
 have hid := cs (fun t => (F t).eval (γ t).2) (p.eval z) r hr
   iz (by simp only [hF0, hφ0]) (by
     intro β hβ
     have hb : ‖β‖ ≤ R := (show ‖β‖ < r by simpa using hβ).le.trans hrR
     exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖p.eval z‖)
       (bI β (p.eval z) R hb)))
 intro β hβ
 have haB : ‖(γ β).1‖ ≤ B := by simpa only [F, dm] using mf β hβ
 have hvB : ‖(F β).eval (γ β).2‖ ≤ C := by
   have he : (F β).eval (γ β).2 = mobius β (p.eval z) := hid hβ
   rw [he]
   exact eK β (p.eval z) R hz
     ((show ‖β‖ < r by simpa using hβ).le.trans hrR)
 apply norm_prod_le_iff.mpr
 refine ⟨haB.trans (le_max_left _ _), ?_⟩
 exact (dq n (by omega) (γ β).1 (γ β).2).trans
   ((add_le_add (add_le_add haB hvB) le_rfl).trans (le_max_right _ _))
theorem ip (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X])
   (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β))
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) 1 -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1)
   (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
   ∃ φ : ℂ -> ℂ, φ 0 = z /\
     (∀ β ∈ ball (0 : ℂ) R, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) /\
     (∀ β ∈ ball (0 : ℂ) R, (F β).eval (φ β) = mobius β ((F 0).eval z)) := by
 have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
 have cK : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
 obtain ⟨γ, hγ0, hγ⟩ := gS n hn (F 0)
   (hF 0 h0).1 (hF 0 h0).2.1 (hF 0 h0).2.2 hcv R hR hR1 z hz
 let H : ℂ -> ℂ[X] := fun β => aa n (γ β).1
 have hH0 : H 0 = F 0 := by
   simp only [H, hγ0]
   exact monicFromCoefficients_toFn_of_degree (F 0) n (hF 0 h0).1 (hF 0 h0).2.1
 obtain ⟨_, hdH, mi⟩ := fi n hn γ R hR hγ
   (by change IsCentered (H 0); rw [hH0]; exact (hF 0 h0).2.2)
 have heq := ea n (by omega) (X ^ 2) F H (ball (0 : ℂ) R)
   isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR)
   (fun β hβ => ⟨(hF β (cK hβ)).1, (hF β (cK hβ)).2.1⟩)
   (fun _ _ => ⟨az n _, af n _⟩)
   (fun j β hβ => by
     simpa only [ar, pow_comp, X_comp, ad] using aQ j β (cK hβ))
   (by simpa only [ar, pow_comp, X_comp, ad, H] using hdH) hH0.symm
 have hid := cs (fun t => (H t).eval (γ t).2) ((F 0).eval z) R
   hR mi (by simp only [hH0, hγ0]) (by
     intro β hβ
     exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖(F 0).eval z‖)
       (bI β ((F 0).eval z) R
         (show ‖β‖ < R by simpa using hβ).le)))
 refine ⟨fun β => (γ β).2, by simp only [hγ0], ?_, ?_⟩
 · intro β hβ
   have oE : HasDerivAt (fun t => (γ t).2)
       ((deformationQuotient (H β)).eval (γ β).2) β := by
     simpa only [av, pow_comp, X_comp, deformationQuotient, H]
       using (show HasDerivAt (fun t => (γ t).2)
         (av n (X ^ 2) (γ β)).2 β from (hγ β hβ).snd)
   rwa [← heq hβ] at oE
 · intro β hβ
   rw [heq hβ]
   exact hid hβ
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
theorem kg (V : E -> E) (f g : ℂ -> E)
   (R L : ℝ) (hf : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z)
   (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt g (V (g z)) z)
   (hL : ∀ z ∈ ball (0 : ℂ) R, ‖V (f z) - V (g z)‖ ≤ L * ‖f z - g z‖)
   (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
   ‖f β - g β‖ ≤ ‖f 0 - g 0‖ * Real.exp (‖β‖ * L) := by
 have lE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * β ∈ ball (0 : ℂ) R := by
   simp only [mem_ball, dist_zero_right] at hβ ⊢
   rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
   exact (mul_le_of_le_one_left (norm_nonneg β) ht.2).trans_lt hβ
 let u : ℝ -> E := fun t => f ((t : ℂ) * β) - g ((t : ℂ) * β)
 have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
     HasDerivAt u (β • (V (f ((t : ℂ) * β)) - V (g ((t : ℂ) * β)))) t := by
   have mN : HasDerivAt (fun s : ℝ => (s : ℂ) * β) β t := by
     simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
       using Complex.ofRealCLM.hasDerivAt.mul_const β
   simpa only [Function.comp_def, u] using!
     ((hf _ (lE t ht)).sub (hg _ (lE t ht))).scomp t mN
 have H := norm_le_gronwallBound_of_norm_deriv_right_le
   (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
   (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
   (δ := ‖f 0 - g 0‖) (K := ‖β‖ * L) (ε := 0)
   (by simp [u]) (by
     intro t ht
     rw [norm_smul]
     have H := mul_le_mul_of_nonneg_left (hL _ (lE t ⟨ht.1, ht.2.le⟩)) (norm_nonneg β)
     simpa only [u, mul_assoc, add_zero] using H) 1 (by norm_num)
 simpa only [u, Complex.ofReal_one, one_mul, sub_zero, mul_one, gronwallBound_ε0] using H
theorem ib (V : E -> E) (f g : ℂ -> E)
   (R L : ℝ) (hf : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z)
   (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt g (V (g z)) z)
   (hL : ∀ z ∈ ball (0 : ℂ) R, ‖V (f z) - V (g z)‖ ≤ L * ‖f z - g z‖)
   (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
   ‖f 0 - g 0‖ ≤ ‖f β - g β‖ * Real.exp (‖β‖ * L) := by
 have lE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
     (1 - (t : ℂ)) * β ∈ ball (0 : ℂ) R := by
   simp only [mem_ball, dist_zero_right] at hβ ⊢
   rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
     Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
   exact (mul_le_of_le_one_left (norm_nonneg β) (by linarith [ht.1] : 1 - t ≤ 1)).trans_lt hβ
 let u : ℝ -> E := fun t => f ((1 - (t : ℂ)) * β) - g ((1 - (t : ℂ)) * β)
 have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
     HasDerivAt u ((-β) •
       (V (f ((1 - (t : ℂ)) * β)) - V (g ((1 - (t : ℂ)) * β)))) t := by
   have mN : HasDerivAt (fun s : ℝ => (1 - (s : ℂ)) * β) (-β) t := by
     simpa only [Pi.sub_apply, Complex.ofRealCLM_apply, Complex.ofReal_one,
       zero_sub, neg_mul, one_mul]
       using! ((hasDerivAt_const t (1 : ℂ)).sub Complex.ofRealCLM.hasDerivAt).mul_const β
   simpa only [Function.comp_def, u] using!
     ((hf _ (lE t ht)).sub (hg _ (lE t ht))).scomp t mN
 have H := norm_le_gronwallBound_of_norm_deriv_right_le
   (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
   (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
   (δ := ‖f β - g β‖) (K := ‖β‖ * L) (ε := 0)
   (by simp [u]) (by
     intro t ht
     rw [norm_smul, norm_neg]
     have H := mul_le_mul_of_nonneg_left (hL _ (lE t ⟨ht.1, ht.2.le⟩)) (norm_nonneg β)
     simpa only [u, mul_assoc, add_zero] using H) 1 (by norm_num)
 simpa only [u, Complex.ofReal_one, sub_self, zero_mul, sub_zero, mul_one,
   gronwallBound_ε0] using H
variable [CompleteSpace E] [ProperSpace E]
theorem fB (V : E -> E)
   (hV : AnalyticOnNhd ℂ V univ) (B : ℝ) :
   ∃ L ≥ (0 : ℝ), ∀ x y : E, ‖x‖ ≤ B -> ‖y‖ ≤ B ->
     ‖V x - V y‖ ≤ L * ‖x - y‖ := by
 obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn
   (hV.fderiv.continuousOn.mono (subset_univ _))
 refine ⟨max L₀ 0, le_max_right _ _, ?_⟩
 intro x y hx hy
 exact (convex_closedBall (0 : E) B).norm_image_sub_le_of_norm_fderiv_le
   (fun z _ => (hV z (mem_univ _)).differentiableAt)
   (fun z hz => (hL₀ z hz).trans (le_max_left _ _))
   (by simpa using hy) (by simpa using hx)
end EHP
end
section
open Polynomial Metric Set
open scoped NNReal
namespace EHP
theorem gU (n : ℕ) (F : ℂ -> ℂ[X])
   (φ : ℂ -> ℂ) (β : ℂ) (hF : (F β).Monic) (hd : (F β).natDegree = n)
   (aQ : ∀ j, HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
   HasDerivAt (fun t => (Polynomial.toFn n (F t), φ t))
     (av n (X ^ 2) (Polynomial.toFn n (F β), φ β)) β := by
 have iJ := monicFromCoefficients_toFn_of_degree (F β) n hF hd
 have ha : HasDerivAt (fun t => Polynomial.toFn n (F t))
     (al n (X ^ 2) (Polynomial.toFn n (F β))) β := by
   apply hasDerivAt_pi.mpr
   intro j
   simpa only [al, ar, pow_comp, X_comp,
     iJ, ad] using! aQ j
 simpa only [av, pow_comp, X_comp, iJ, deformationQuotient]
   using! ha.prodMk hφ
theorem gc (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
   ∃ K : ℝ≥0, LipschitzOnWith K (Φ β) {z | R * ‖(F 0).eval z‖ < 1} /\
     ∀ z w : ℂ, R * ‖(F 0).eval z‖ < 1 -> R * ‖(F 0).eval w‖ < 1 ->
       ‖z - w‖ ≤ K * ‖Φ β z - Φ β w‖ := by
 obtain ⟨r, hβr, hrR⟩ := exists_between (show ‖β‖ < R by simpa using hβ)
 have hr : 0 < r := (norm_nonneg β).trans_lt hβr
 have cK : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
 let a : ℂ -> Fin n -> ℂ := fun t => Polynomial.toFn n (F t)
 have ha (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
     ContinuousAt a t := by
   apply continuousAt_pi.mpr
   intro j
   exact (aQ j t ht).continuousAt
 obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
   (fun t ht => (ha t (cK ht)).continuousWithinAt)
 let C : ℝ := 1 / (R - r)
 let D : ℝ := max B (B + C + 1)
 let γ : ℂ -> ℂ -> (Fin n -> ℂ) × ℂ := fun z t => (a t, Φ t z)
 have hγ (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) (t : ℂ)
     (ht : t ∈ ball (0 : ℂ) r) :
     HasDerivAt (γ z) (av n (X ^ 2) (γ z t)) t := by
   have htR := (ball_subset_ball hrR.le) ht
   exact gU n F (fun t => Φ t z) t
     (hF t htR).1 (hF t htR).2 (fun j => aQ j t htR) (hΦ z hz t htR)
 have aC (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) (t : ℂ)
     (ht : t ∈ ball (0 : ℂ) r) : ‖γ z t‖ ≤ D := by
   have htR := (ball_subset_ball hrR.le) ht
   have haB : ‖a t‖ ≤ B := hB t (ball_subset_closedBall ht)
   have hv : r * ‖(F 0).eval z‖ < 1 :=
     (mul_le_mul_of_nonneg_right hrR.le (norm_nonneg _)).trans_lt hz
   have mi : ‖(F t).eval (Φ t z)‖ ≤ C := by
     rw [cB z hz t htR]
     refine (eK t ((F 0).eval z) r hv
       (show ‖t‖ < r by simpa using ht).le).trans ?_
     dsimp [C]
     apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
     nlinarith
   have lw := monicFromCoefficients_toFn_of_degree (F t) n (hF t htR).1 (hF t htR).2
   have hzB : ‖Φ t z‖ ≤ B + C + 1 := by
     have H := dq n (by omega) (a t) (Φ t z)
     change ‖Φ t z‖ ≤ ‖a t‖ + ‖(aa n (a t)).eval (Φ t z)‖ + 1 at H
     rw [show aa n (a t) = F t from lw] at H
     exact H.trans (add_le_add (add_le_add haB mi) le_rfl)
   exact norm_prod_le_iff.mpr ⟨haB.trans (le_max_left _ _), hzB.trans (le_max_right _ _)⟩
 obtain ⟨L, hL, ks⟩ := fB
   (av n (X ^ 2))
   (bd n (by omega) (X ^ 2)) D
 have mH (z w t : ℂ) : ‖γ z t - γ w t‖ = ‖Φ t z - Φ t w‖ := by
   simp only [γ, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
 refine ⟨⟨Real.exp (‖β‖ * L), (Real.exp_pos _).le⟩, ?_, ?_⟩
 · apply LipschitzOnWith.of_dist_le_mul
   intro z hz w hw
   have H := kg (av n (X ^ 2))
     (γ z) (γ w) r L (hγ z hz) (hγ w hw)
     (fun t ht => ks _ _ (aC z hz t ht) (aC w hw t ht)) β (by simpa using hβr)
   rw [mH z w β, mH z w 0, hΦ0 z hz, hΦ0 w hw] at H
   simp only [dist_eq_norm]
   change ‖Φ β z - Φ β w‖ ≤ Real.exp (‖β‖ * L) * ‖z - w‖
   simpa only [mul_comm] using H
 · intro z w hz hw
   have H := ib (av n (X ^ 2))
     (γ z) (γ w) r L (hγ z hz) (hγ w hw)
     (fun t ht => ks _ _ (aC z hz t ht) (aC w hw t ht)) β (by simpa using hβr)
   rw [mH z w β, mH z w 0, hΦ0 z hz, hΦ0 w hw] at H
   change ‖z - w‖ ≤ Real.exp (‖β‖ * L) * ‖Φ β z - Φ β w‖
   simpa only [mul_comm] using H
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem source_family_uniform_state_bound (n : ℕ) (hn : 1 ≤ n)
   (F : ℂ -> ℂ[X]) (R r : ℝ) (hrR : r < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (dC : ContinuousOn (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) R))
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z)) :
   ∃ D : ℝ, ∀ β ∈ closedBall (0 : ℂ) r, ∀ z, R * ‖(F 0).eval z‖ < 1 ->
     ‖(Polynomial.toFn n (F β), Φ β z)‖ ≤ D := by
 have cK : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
 obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
   (dC.mono cK)
 let C : ℝ := 1 / (R - r)
 refine ⟨max B (B + C + 1), ?_⟩
 intro β hβ z hz
 have hβR := cK hβ
 have haB := hB β hβ
 have hv : r * ‖(F 0).eval z‖ < 1 :=
   (mul_le_mul_of_nonneg_right hrR.le (norm_nonneg _)).trans_lt hz
 have mi : ‖(F β).eval (Φ β z)‖ ≤ C := by
   rw [cB z hz β hβR]
   refine (eK β ((F 0).eval z) r hv
     (by simpa using hβ)).trans ?_
   dsimp [C]
   apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
   nlinarith
 have hzB : ‖Φ β z‖ ≤ B + C + 1 := by
   have H := dq n (by omega) (Polynomial.toFn n (F β)) (Φ β z)
   rw [monicFromCoefficients_toFn_of_degree (F β) n (hF β hβR).1 (hF β hβR).2] at H
   exact H.trans (add_le_add (add_le_add haB mi) le_rfl)
 exact norm_prod_le_iff.mpr ⟨haB.trans (le_max_left _ _), hzB.trans (le_max_right _ _)⟩
theorem iZ (n : ℕ) (hn : 1 ≤ n)
   (F : ℂ -> ℂ[X]) (R r : ℝ) (hrR : r < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (dC : ContinuousOn (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) R))
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z)) :
   ∃ B : ℝ, ∀ β ∈ closedBall (0 : ℂ) r, ∀ z, R * ‖(F 0).eval z‖ < 1 ->
     ‖(deformationQuotient (F β)).eval (Φ β z)‖ ≤ B := by
 obtain ⟨D, hD⟩ := source_family_uniform_state_bound n hn F R r hrR Φ hF dC cB
 have ha := cU n (by omega) (X ^ 2)
 obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : (Fin n -> ℂ) × ℂ) D).exists_bound_of_continuousOn
   (ha.continuousOn.mono (subset_univ _))
 refine ⟨B, ?_⟩
 intro β hβ z hz
 have hβR := closedBall_subset_ball hrR hβ
 have H := hB (Polynomial.toFn n (F β), Φ β z) (by simpa using hD β hβ z hz)
 simpa only [pow_comp, X_comp, deformationQuotient,
   monicFromCoefficients_toFn_of_degree (F β) n (hF β hβR).1 (hF β hβR).2] using H
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology NNReal
namespace EHP
theorem dZ
   (f : ℂ -> ℂ) (U S : Set ℂ) (hU : IsOpen U) (hS : S.Countable)
   (hc : ContinuousOn f U) (hd : ∀ z ∈ U \ S, DifferentiableAt ℂ f z) :
   AnalyticOnNhd ℂ f U := by
 intro z hz
 obtain ⟨r, hr, cK⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
 exact (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
   (R := ⟨r, hr.le⟩) hS (hc.mono cK)
   (fun w hw => hd w ⟨cK (ball_subset_closedBall hw.1), hw.2⟩) hr).analyticAt
theorem kv (P : ℂ[X]) (hn : 0 < P.natDegree)
   (f g : ℂ -> ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
   (bM : InjOn f U) (hg : AnalyticOnNhd ℂ g U)
   (cB : ∀ z ∈ U, P.eval (f z) = g z) : AnalyticOnNhd ℂ f U := by
 let S : Set ℂ := {z | z ∈ U /\ P.derivative.eval (f z) = 0}
 have gf : {w : ℂ | P.derivative.eval w = 0}.Finite := by
   simpa only [IsRoot] using
     finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : P.derivative ≠ 0)
 have hS : S.Finite := gf.of_injOn (fun z hz => hz.2)
   (bM.mono (fun z hz => hz.1))
 apply dZ f U S hU hS.countable hf
 intro z hz
 have hne : P.derivative.eval (f z) ≠ 0 := fun H => hz.2 ⟨hz.1, H⟩
 have hp := P.hasStrictDerivAt (f z)
 let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) hne
 have lo : DifferentiableAt ℂ inv (g z) := by
   rw [← cB z hz.1]
   exact (hp.to_localInverse hne).hasDerivAt.differentiableAt
 have hce : f =ᶠ[𝓝 z] fun w => inv (g w) := by
   have H := (hf.continuousAt (hU.mem_nhds hz.1)).tendsto.eventually
     (hp.eventually_left_inverse hne)
   filter_upwards [H, hU.mem_nhds hz.1] with w hw hwU
   rw [cB w hwU] at hw
   exact hw.symm
 exact (lo.comp z (hg z hz.1).differentiableAt).congr_of_eventuallyEq hce
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem exists_univalent_source_flow_on_ball (n : ℕ) (hn : 2 ≤ n)
   (F : ℂ -> ℂ[X])
   (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic /\ (F β).natDegree = n /\ IsCentered (F β))
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) 1 -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ -> ‖(F 0).eval ζ‖ ≤ 1)
   (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
   ∃ Φ : ℂ -> ℂ -> ℂ,
     (∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z) /\
     (∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
       HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β) /\
     (∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
       (F β).eval (Φ β z) = mobius β ((F 0).eval z)) /\
     (∀ β ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1}) /\
     (∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1}) := by
 classical
 have hex (z : ℂ) : ∃ φ : ℂ -> ℂ, R * ‖(F 0).eval z‖ < 1 ->
     φ 0 = z /\
     (∀ β ∈ ball (0 : ℂ) R, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) /\
     (∀ β ∈ ball (0 : ℂ) R, (F β).eval (φ β) = mobius β ((F 0).eval z)) := by
   by_cases hz : R * ‖(F 0).eval z‖ < 1
   · obtain ⟨φ, hφ⟩ := ip n hn F hF aQ hcv R hR hR1 z hz
     exact ⟨φ, fun _ => hφ⟩
   · exact ⟨fun _ => z, fun H => (hz H).elim⟩
 choose φ hφ using hex
 let Φ : ℂ -> ℂ -> ℂ := fun β z => φ z β
 have cK : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
 have hF' : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n :=
   fun β hβ => ⟨(hF β (cK hβ)).1, (hF β (cK hβ)).2.1⟩
 have aQ' := fun j β hβ => aQ j β (cK hβ)
 have bM (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
     InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1} := by
   intro z hz w hw heq
   have H := iG n hn F (φ z) (φ w) (ball (0 : ℂ) R)
     isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hF' aQ'
     (hφ z hz).2.1 (hφ w hw).2.1 β hβ heq
   simpa only [(hφ z hz).1, (hφ w hw).1] using H (mem_ball_self hR)
 refine ⟨Φ, fun z hz => (hφ z hz).1, fun z hz => (hφ z hz).2.1,
   fun z hz => (hφ z hz).2.2, ?_, bM⟩
 intro β hβ
 obtain ⟨K, hK, _⟩ := gc n hn F R hR Φ hF' aQ'
   (fun z hz => (hφ z hz).1) (fun z hz => (hφ z hz).2.1)
   (fun z hz => (hφ z hz).2.2) β hβ
 have hU : IsOpen {z : ℂ | R * ‖(F 0).eval z‖ < 1} :=
   isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
 apply kv (F β) (by rw [(hF' β hβ).2]; omega)
   (Φ β) (fun z => mobius β ((F 0).eval z)) _ hU hK.continuousOn (bM β hβ)
   ?_ (fun z hz => (hφ z hz).2.2 β hβ)
 intro z hz
 change R * ‖(F 0).eval z‖ < 1 at hz
 have eb : 1 - β * (F 0).eval z ≠ 0 :=
   norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖(F 0).eval z‖)
     (bI β ((F 0).eval z) R
       (show ‖β‖ < R by simpa using hβ).le))
 exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (F 0) z (mem_univ _)).div
   (analyticAt_const.sub (analyticAt_const.mul
     (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (F 0) z (mem_univ _)))) eb
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem gg (p : ℂ[X]) (hn : 0 < p.natDegree) (z v : ℂ)
   (hz : p.eval z = v) :
   (p - C v).rootMultiplicity z = p.derivative.rootMultiplicity z + 1 := by
 have iw : (p - C v).IsRoot z := by simp only [IsRoot, eval_sub, Polynomial.eval_C, hz, sub_self]
 have lW := (rootMultiplicity_pos (bE p hn v)).mpr iw
 have H := derivative_rootMultiplicity_of_root iw
 simp only [derivative_sub, derivative_C, sub_zero] at H
 omega
theorem ke (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (bM : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (v : ℂ) (hv : R * ‖v‖ < 1) :
   (F 0 - C v).roots.map (Φ β) = (F β - C (mobius β v)).roots := by
 have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
 have hdeg₀ : 0 < (F 0).natDegree := by rw [(hF 0 h0).2]; omega
 have hdegβ : 0 < (F β).natDegree := by rw [(hF β hβ).2]; omega
 have iw (z : ℂ) (hz : z ∈ (F 0 - C v).roots) : (F 0).eval z = v := by
   have H := (mem_roots (bE (F 0) hdeg₀ v)).mp hz
   simpa only [IsRoot, eval_sub, Polynomial.eval_C, sub_eq_zero] using H
 have lK (z : ℂ) (hz : z ∈ (F 0 - C v).roots) : R * ‖(F 0).eval z‖ < 1 := by
   rw [iw z hz]
   exact hv
 apply ck
 · rw [natDegree_sub_C, natDegree_sub_C, (hF 0 h0).2, (hF β hβ).2]
 · exact (bM β hβ).mono (fun z hz => lK z hz)
 · intro z hz
   have iz : (F β).eval (Φ β z) = mobius β v := by
     rw [cB z (lK z hz) β hβ, iw z hz]
   rw [gg (F 0) hdeg₀ z v (iw z hz),
     gg (F β) hdegβ (Φ β z) (mobius β v) iz]
   have H := bg n hn F (fun t => Φ t z)
     (ball (0 : ℂ) R) isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected h0
     hF aQ (hΦ z (lK z hz)) β hβ
   rw [hΦ0 z (lK z hz)] at H
   omega
theorem kq (p q : ℂ[X]) (hp : 0 < p.natDegree)
   (hq : 0 < q.natDegree) (φ : ℂ -> ℂ) (v w : ℂ)
   (lO : (p - C v).roots.map φ = (q - C w).roots) :
   φ '' {z | p.eval z = v} = {z | q.eval z = w} := by
 ext y
 have hp' := bE p hp v
 have hq' := bE q hq w
 constructor
 · rintro ⟨z, hz, rfl⟩
   have ll : z ∈ (p - C v).roots := (mem_roots hp').mpr (by simpa [IsRoot, sub_eq_zero] using hz)
   have lS : φ z ∈ (q - C w).roots := lO ▸ Multiset.mem_map_of_mem φ ll
   simpa only [mem_setOf_eq, IsRoot, eval_sub, Polynomial.eval_C, sub_eq_zero] using (mem_roots hq').mp lS
 · intro hy
   have lS : y ∈ (q - C w).roots := (mem_roots hq').mpr (by simpa [IsRoot, sub_eq_zero] using hy)
   rw [← lO] at lS
   obtain ⟨z, hz, hzy⟩ := Multiset.mem_map.mp lS
   refine ⟨z, ?_, hzy⟩
   simpa only [mem_setOf_eq, IsRoot, eval_sub, Polynomial.eval_C, sub_eq_zero] using (mem_roots hp').mp hz
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology NNReal
namespace EHP
theorem gb (f : ℂ -> ℂ) (U : Set ℂ)
   (hU : IsOpen U) (K : ℝ) (z d : ℂ) (hz : z ∈ U) (hd : HasDerivAt f d z)
   (kX : ∀ w ∈ U, ‖w - z‖ ≤ K * ‖f w - f z‖) : d ≠ 0 := by
 have H : 1 ≤ K * ‖d‖ := by
   apply ge_of_tendsto (hd.tendsto_slope.norm.const_mul K)
   filter_upwards [show U ∈ 𝓝[≠] z from nhdsWithin_le_nhds (hU.mem_nhds hz),
     self_mem_nhdsWithin] with w hw hwz
   have lW : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
   rw [slope_def_field, norm_div, ← mul_div_assoc]
   apply (le_div_iff₀ lW).mpr
   simpa only [one_mul] using kX w hw
 intro hd0
 simp only [hd0, norm_zero, mul_zero] at H
 linarith
theorem dn (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (hanalytic : ∀ β ∈ ball (0 : ℂ) R,
     AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : R * ‖(F 0).eval z‖ < 1) :
   deriv (Φ β) z ≠ 0 := by
 obtain ⟨K, _, mT⟩ := gc n hn F R hR Φ hF aQ hΦ0 hΦ cB β hβ
 apply gb (Φ β) {z | R * ‖(F 0).eval z‖ < 1}
   (isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const)
   K z (deriv (Φ β) z) hz (hanalytic β hβ z hz).differentiableAt.hasDerivAt
 exact fun w hw => mT w z hw hz
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem ep (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (han : ∀ β ∈ ball (0 : ℂ) R,
     AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : R * ‖(F 0).eval z‖ < 1) :
   HasDerivAt (fun t => deriv (Φ t) z)
     ((deformationQuotient (F β)).derivative.eval (Φ β z) * deriv (Φ β) z) β := by
 let U := ball (0 : ℂ) R
 let V := {z | R * ‖(F 0).eval z‖ < 1}
 let g : ℂ -> ℂ -> ℂ := fun t w => (deformationQuotient (F t)).eval (Φ t w)
 have hU : IsOpen U := isOpen_ball
 have hV : IsOpen V := isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
 have hg (t : ℂ) (ht : t ∈ U) : AnalyticOnNhd ℂ (g t) V := by
   exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (deformationQuotient (F t))).comp
     (han t ht) (mapsTo_univ _ _)
 have dC : ContinuousOn (fun t => Polynomial.toFn n (F t)) U := by
   intro t ht
   apply ContinuousAt.continuousWithinAt
   apply continuousAt_pi.mpr
   intro j
   exact (aQ j t ht).continuousAt
 have hb (t : ℂ) (ht : t ∈ U) :
     ∃ s ∈ 𝓝 t, ∃ B : ℝ, ∀ u ∈ s, ∀ w ∈ V, ‖g u w‖ ≤ B := by
   obtain ⟨r, htr, hrR⟩ := exists_between (show ‖t‖ < R by simpa [U] using ht)
   obtain ⟨B, hB⟩ := iZ n (by omega) F R r hrR Φ hF dC cB
   refine ⟨ball (0 : ℂ) r, isOpen_ball.mem_nhds (by simpa using htr), B, ?_⟩
   exact fun u hu w hw => hB u (ball_subset_closedBall hu) w hw
 have H := fr Φ g U V hU hV han hg
   (fun t ht w hw => hΦ w hw t ht) hb β z hβ hz
 have nZ := ((deformationQuotient (F β)).hasDerivAt (Φ β z)).comp z
   (han β hβ z hz).differentiableAt.hasDerivAt
 simpa only [show deriv (g β) z =
   (deformationQuotient (F β)).derivative.eval (Φ β z) * deriv (Φ β) z from nZ.deriv] using H
theorem ja (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (han : ∀ β ∈ ball (0 : ℂ) R,
     AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
   AnalyticOnNhd ℂ (fun t => deriv (Φ t) z) (ball (0 : ℂ) R) := by
 apply DifferentiableOn.analyticOnNhd _ isOpen_ball
 intro β hβ
 exact (ep n hn F R Φ hF aQ hΦ cB han β z hβ hz
   ).differentiableAt.differentiableWithinAt
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem gL (P : ℂ[X]) (f g : ℂ -> ℂ)
   (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
   (hg : AnalyticOnNhd ℂ g U) (cB : ∀ z ∈ U, P.eval (f z) = g z)
   (hregular : ∀ z ∈ U, P.derivative.eval (f z) ≠ 0) : AnalyticOnNhd ℂ f U := by
 apply DifferentiableOn.analyticOnNhd _ hU
 intro z hz
 have hp := P.hasStrictDerivAt (f z)
 let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) (hregular z hz)
 have lo : DifferentiableAt ℂ inv (g z) := by
   rw [← cB z hz]
   exact (hp.to_localInverse (hregular z hz)).hasDerivAt.differentiableAt
 have he : f =ᶠ[𝓝 z] fun w => inv (g w) := by
   have H := (hf.continuousAt (hU.mem_nhds hz)).tendsto.eventually
     (hp.eventually_left_inverse (hregular z hz))
   filter_upwards [H, hU.mem_nhds hz] with w hw hwU
   rw [cB w hwU] at hw
   exact hw.symm
 exact ((lo.comp z (hg z hz).differentiableAt).congr_of_eventuallyEq he).differentiableWithinAt
theorem dU (J : ℂ -> ℂ) (R : ℝ) (hR : 0 < R)
   (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
   (hne : ∀ β ∈ ball (0 : ℂ) R, J β ≠ 0) (hJ0 : J 0 = 1) :
   ∃ H : ℂ -> ℂ, H 0 = 1 /\ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) /\
     ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β /\ H β ≠ 0 /\ ‖H β‖ ^ 2 = ‖J β‖ := by
 have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
 have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
   have : ContractibleSpace (ball (0 : ℂ) R) := contractibleSpace_ball hR
   change SimplyConnectedSpace (ball (0 : ℂ) R)
   exact inferInstance
 obtain ⟨g, hgc, hgp⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball hJ.continuousOn
   (by rintro ⟨β, hβ, he⟩; exact hne β hβ he) (by norm_num : (2 : ℕ) ≠ 0)
 have ov : g 0 ^ 2 = 1 := by rw [hgp, hJ0]
 have hgn (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : g β ≠ 0 := by
   intro he
   have H := hgp β
   simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at H
   exact hne β hβ H.symm
 have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := by
   apply gL (X ^ 2) g J _ isOpen_ball hgc hJ
   · intro β _
     simpa only [eval_pow, Polynomial.eval_X] using hgp β
   · intro β hβ
     simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hgn β hβ)
 refine ⟨fun β => g β / g 0, div_self (hgn 0 h0), hga.div_const (c := g 0), ?_⟩
 intro β hβ
 have hp : (g β / g 0) ^ 2 = J β := by rw [div_pow, hgp, ov, div_one]
 refine ⟨hp, div_ne_zero (hgn β hβ) (hgn 0 h0), ?_⟩
 rw [← norm_pow, hp]
theorem exists_source_jacobian_square_root (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (han : ∀ β ∈ ball (0 : ℂ) R,
     AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
   ∃ H : ℂ -> ℂ, H 0 = 1 /\ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) /\
     ∀ β ∈ ball (0 : ℂ) R,
       H β ^ 2 = deriv (Φ β) z /\ H β ≠ 0 /\ ‖H β‖ ^ 2 = ‖deriv (Φ β) z‖ := by
 apply dU (fun β => deriv (Φ β) z) R hR
   (ja n hn F R Φ hF aQ hΦ cB han z hz)
   (fun β hβ => dn n hn F R hR Φ hF aQ hΦ0 hΦ cB han β z hβ hz)
 have hV : IsOpen {w | R * ‖(F 0).eval w‖ < 1} :=
   isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
 have he : Φ 0 =ᶠ[𝓝 z] fun w => w := by
   filter_upwards [hV.mem_nhds hz] with w hw
   exact hΦ0 w hw
 simpa only [deriv_id''] using he.deriv_eq
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHP
def aH (g : ℂ -> ℂ) (t : ℂ) : ℂ := g t - t * deriv g t
theorem gh (g : ℂ -> ℂ)
   (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
   AnalyticOnNhd ℂ (aH g) (ball (0 : ℂ) 1) := by
 intro t ht
 exact (hg t ht).sub (analyticAt_id.mul (hg t ht).deriv)
theorem eP (g : ℂ -> ℂ)
   (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (w : ℂ) (hw : 1 < ‖w‖) :
   HasDerivAt (bu g) (aH g w⁻¹) w := by
 have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
 have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
   simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
 have hd := (hasDerivAt_id w).mul ((hg _ ht).differentiableAt.hasDerivAt.comp w
   (hasDerivAt_inv hw0))
 convert! hd using 1
 simp only [aH, Function.comp_apply, one_mul, id_eq]
 field_simp
 ring
theorem gE (p : ℂ[X]) (hn : 0 < p.natDegree)
   (g : ℂ -> ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
   (hg : ∀ t ∈ ball (0 : ℂ) 1, ai (am p) t (g t) = 1)
   (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : aH g t ≠ 0 := by
 by_cases ht0 : t = 0
 · simp [ht0, aH, hg0]
 have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
 have ol : ‖t‖ < 1 := by simpa only [mem_ball, dist_zero_right] using ht
 have hw : 1 < ‖t⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ htn).mpr ol
 have cB := (p.hasDerivAt (bu g t⁻¹)).comp t⁻¹
   (eP g hga t⁻¹ hw)
 have he : (fun w => p.eval (bu g w)) =ᶠ[𝓝 t⁻¹]
     (fun w : ℂ => w ^ p.natDegree) := by
   filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with w hw
   exact dc p g hg w hw
 have hd := cB.unique (((hasDerivAt_id t⁻¹).pow p.natDegree).congr_of_eventuallyEq he)
 simp only [Function.comp_def, inv_inv, mul_one] at hd
 intro ch
 rw [ch, mul_zero] at hd
 exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
   (pow_ne_zero (p.natDegree - 1) (inv_ne_zero ht0))) hd.symm
theorem iB (g : ℂ -> ℂ)
   (hg : AnalyticAt ℂ g 0) : HasDerivAt (aH g) 0 0 := by
 convert! hg.differentiableAt.hasDerivAt.sub
   ((hasDerivAt_id (0 : ℂ)).mul hg.deriv.differentiableAt.hasDerivAt) using 1
 simp
theorem gs (p : ℂ[X]) (hn : 0 < p.natDegree)
   (g : ℂ -> ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
   (hg : ∀ t ∈ ball (0 : ℂ) 1, ai (am p) t (g t) = 1) :
   ∃ H : ℂ -> ℂ, H 0 = 1 /\ deriv H 0 = 0 /\ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) /\
     ∀ t ∈ ball (0 : ℂ) 1,
       H t ^ 2 = aH g t /\ H t ≠ 0 /\ ‖H t‖ ^ 2 = ‖aH g t‖ := by
 obtain ⟨H, hH0, hHa, hH⟩ := dU (aH g) 1
   zero_lt_one (gh g hga)
   (gE p hn g hg0 hga hg) (by simp [aH, hg0])
 have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
 have he : (fun t => H t ^ 2) =ᶠ[𝓝 0] aH g := by
   filter_upwards [isOpen_ball.mem_nhds h0] with t ht
   exact (hH t ht).1
 have hd := ((hHa 0 h0).differentiableAt.hasDerivAt.pow 2).unique
   ((iB g (hga 0 h0)).congr_of_eventuallyEq he)
 have hH1 : deriv H 0 = 0 := by
   simp only [hH0, Nat.cast_ofNat, pow_one, mul_one] at hd
   linear_combination (1 / 2 : ℂ) * hd
 exact ⟨H, hH0, hH1, hHa, hH⟩
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real ENNReal NNReal
namespace EHP
theorem gn (f : ℂ -> ℂ)
   (hf : ContinuousOn f (sphere (0 : ℂ) 1)) :
   ∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖f w‖ ∂(μH[1] : Measure ℂ) =
     ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun w => ‖f w‖) 0 1) := by
 classical
 let F := (sphere (0 : ℂ) 1).piecewise f (fun _ => 0)
 have hFm : Measurable F := hf.measurable_piecewise continuous_const.continuousOn
   isClosed_sphere.measurableSet
 have hF (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : F w = f w := piecewise_eq_of_mem _ _ _ hw
 have mY (θ : ℝ) : Complex.exp (θ * Complex.I) ∈ sphere (0 : ℂ) 1 := by simp
 have hc : Continuous (fun θ : ℝ => f (Complex.exp (θ * Complex.I))) :=
   hf.comp_continuous (by fun_prop) mY
 have lZ := kT (fun w => ENNReal.ofReal ‖F w‖)
   hFm.norm.ennreal_ofReal
 have mc : (∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖F w‖ ∂(μH[1] : Measure ℂ)) =
     ∫⁻ w in sphere (0 : ℂ) 1, ENNReal.ofReal ‖f w‖ ∂(μH[1] : Measure ℂ) := by
   apply setLIntegral_congr_fun isClosed_sphere.measurableSet
   intro w hw
   dsimp only
   rw [hF w hw]
 rw [mc] at lZ
 have lC : (∫⁻ θ in Icc (-Real.pi) Real.pi, ENNReal.ofReal ‖F (Complex.exp (θ * Complex.I))‖) =
     ∫⁻ θ in Icc (-Real.pi) Real.pi, ENNReal.ofReal ‖f (Complex.exp (θ * Complex.I))‖ := by
   apply lintegral_congr
   intro θ
   rw [hF _ (mY θ)]
 rw [lC] at lZ
 have nO : Real.circleAverage (fun w => ‖f w‖) 0 1 =
     (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖f (Complex.exp (θ * Complex.I))‖ := by
   rw [Real.circleAverage_eq_integral_add (-Real.pi)]
   rw [intervalIntegral.integral_comp_add_right (fun θ : ℝ => ‖f (circleMap 0 1 θ)‖)]
   simp only [zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring,
     smul_eq_mul, circleMap, Complex.ofReal_one, one_mul]
 rw [lZ, nO, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul,
   intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
   ← integral_Icc_eq_integral_Ioc]
 exact (ofReal_integral_eq_lintegral_ofReal
   (hc.norm.integrableOn_Icc) (Filter.Eventually.of_forall fun θ => norm_nonneg _)).symm
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Real Topology BigOperators
namespace EHP
def bH (f : ℂ -> ℂ) (r : ℝ) (k : ℤ) : ℂ :=
 fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
   (fun θ => f (circleMap 0 r θ)) k
theorem lz (f : ℂ -> ℂ) (r : ℝ)
   (hf : ContinuousOn f (sphere (0 : ℂ) |r|)) :
   HasSum (fun k : ℤ => ‖bH f r k‖ ^ 2)
     (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
 have hc : Continuous (fun θ => f (circleMap 0 r θ)) :=
   hf.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
 obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
   hc.continuousOn
 have hlp : MemLp (fun θ => f (circleMap 0 r θ)) 2
     (volume.restrict (Ioc 0 (2 * Real.pi))) := by
   apply MemLp.of_bound hc.aestronglyMeasurable B
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
   exact hB θ ⟨hθ.1.le, hθ.2⟩
 simpa only [bH, Real.circleAverage, sub_zero]
   using hasSum_sq_fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hlp
theorem lp (θ : ℝ) :
   fourier 1 (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) := by
 rw [fourier_coe_apply]
 congr 1
 push_cast
 field_simp
 <;> ring
theorem jZ (k : ℕ) (θ : ℝ) :
   fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) ^ k := by
 induction k with
 | zero => simp [fourier_zero]
 | succ k hk =>
     rw [Nat.cast_add, Nat.cast_one, fourier_add, hk, lp, pow_succ]
theorem ig (f : ℂ -> ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
   bH f r k = (r : ℂ) ^ k *
     Real.circleAverage (fun z => f z / z ^ k) 0 r := by
 have mm (θ : ℝ) :
     fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) =
       (r : ℂ) ^ k / (circleMap 0 r θ) ^ k := by
   rw [fourier_neg, jZ, map_pow, ← Complex.exp_conj]
   simp only [map_mul, conj_ofReal, conj_I, circleMap, zero_add, smul_eq_mul]
   rw [mul_pow, mul_neg, Complex.exp_neg, inv_pow]
   field_simp [hr]
 calc
   bH f r k =
       Real.circleAverage (fun z => ((r : ℂ) ^ k / z ^ k) * f z) 0 r := by
     rw [bH, fourierCoeffOn_eq_integral, Real.circleAverage]
     simp only [sub_zero, one_div, smul_eq_mul]
     congr 1
     apply intervalIntegral.integral_congr
     intro θ _
     simpa only [fourier_coe_apply, sub_zero] using!
       congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (mm θ)
   _ = (r : ℂ) ^ k * Real.circleAverage (fun z => f z / z ^ k) 0 r := by
     rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
     apply Real.circleAverage_congr_sphere
     intro z _
     simp only [smul_eq_mul]
     ring
theorem gi (f : ℂ -> ℂ) (r : ℝ) (hr : 0 < r)
   (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
   Real.circleAverage (fun z => f z / z ^ k) 0 r =
     iteratedDeriv k f 0 / (k.factorial : ℂ) := by
 rw [Real.circleAverage_eq_circleIntegral hr.ne']
 have he : (∮ z in C(0, r), (z - 0)⁻¹ • (f z / z ^ k)) =
     ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • f z := by
   apply circleIntegral.integral_congr hr.le
   intro z hz
   have hz0 : z ≠ 0 := ne_of_mem_sphere hz hr.ne'
   simp only [sub_zero, smul_eq_mul, pow_succ]
   field_simp
 rw [he, hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hr k]
 simp only [smul_eq_mul]
 field_simp
theorem jw (f : ℂ -> ℂ) (r : ℝ) (hr : 0 < r)
   (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
   bH f r k = (r : ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ)) := by
 rw [ig f r hr.ne', gi f r hr hf]
theorem gI (f : ℂ -> ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
   bH f r (-(k : ℤ)) = ((r : ℂ) ^ k)⁻¹ *
     Real.circleAverage (fun z => z ^ k * f z) 0 r := by
 have mm (θ : ℝ) :
     fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) =
       ((r : ℂ) ^ k)⁻¹ * (circleMap 0 r θ) ^ k := by
   rw [jZ]
   simp only [circleMap, zero_add, mul_pow]
   field_simp [hr]
 calc
   bH f r (-(k : ℤ)) =
       Real.circleAverage (fun z => (((r : ℂ) ^ k)⁻¹ * z ^ k) * f z) 0 r := by
     rw [bH, fourierCoeffOn_eq_integral, Real.circleAverage]
     simp only [sub_zero, one_div, smul_eq_mul, neg_neg]
     congr 1
     apply intervalIntegral.integral_congr
     intro θ _
     simpa only [fourier_coe_apply, sub_zero] using!
       congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (mm θ)
   _ = ((r : ℂ) ^ k)⁻¹ * Real.circleAverage (fun z => z ^ k * f z) 0 r := by
     rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
     apply Real.circleAverage_congr_sphere
     intro z _
     simp only [smul_eq_mul]
     ring
theorem gJ (f : ℂ -> ℂ) (r : ℝ) (hr : 0 < r)
   (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) (hk : 0 < k) :
   bH f r (-(k : ℤ)) = 0 := by
 rw [gI f r hr.ne']
 have lx : AnalyticOnNhd ℂ (fun z => z ^ k * f z) (closedBall (0 : ℂ) r) :=
   (analyticOnNhd_id.pow k).mul hf
 have H : Real.circleAverage (fun z => z ^ k * f z) 0 r = 0 := by
   have H := circleAverage_of_differentiable_on_off_countable
     (f := fun z => z ^ k * f z) (c := (0 : ℂ)) (R := r)
     (s := (∅ : Set ℂ)) countable_empty
     (by simpa only [abs_of_pos hr] using lx.continuousOn)
     (by intro z hz; exact (lx z (ball_subset_closedBall (by simpa only [abs_of_pos hr] using hz.1))).differentiableAt)
   simpa only [zero_pow hk.ne', zero_mul] using H
 rw [H, mul_zero]
theorem gM (f : ℂ -> ℂ) (r : ℝ) (hr : 0 < r)
   (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) :
   HasSum (fun k : ℕ => ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
     (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
 have H := (lz f r (by
   rw [abs_of_pos hr]
   exact hf.continuousOn.mono sphere_subset_closedBall)).nat_add_neg_add_one
 apply H.congr
 intro S
 apply Finset.sum_congr rfl
 intro k _
 dsimp only
 rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by norm_cast,
   gJ f r hr hf (k + 1) (by omega),
   norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
   jw f r hr hf, norm_mul, norm_pow,
   Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
 rw [← pow_mul]
 ring
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology Real BigOperators
namespace EHP
theorem fC (J H : ℂ -> ℂ) (R r : ℝ) (hr : 0 < r)
   (hrR : r < R) (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) R))
   (fJ : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β) :
   HasSum (fun k : ℕ => ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
     (Real.circleAverage (fun β => ‖J β‖) 0 r) := by
 have cK : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
 have he : Real.circleAverage (fun β => ‖H β‖ ^ 2) 0 r =
     Real.circleAverage (fun β => ‖J β‖) 0 r := by
   apply Real.circleAverage_congr_sphere
   intro β hβ
   have hb : β ∈ ball (0 : ℂ) R :=
     cK (sphere_subset_closedBall (by simpa only [abs_of_pos hr] using hβ))
   dsimp only
   rw [← norm_pow, fJ β hb]
 rw [← he]
 exact gM H r hr (hH.mono cK)
theorem source_parameter_parseval (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (han : ∀ β ∈ ball (0 : ℂ) R,
     AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
   ∃ H : ℂ -> ℂ, H 0 = 1 /\ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) /\
     (∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = deriv (Φ β) z) /\
     (∀ r : ℝ, 0 < r -> r < R ->
       HasSum (fun k : ℕ => ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
         (Real.circleAverage (fun β => ‖deriv (Φ β) z‖) 0 r)) /\
     deriv H 0 = (deformationQuotient (F 0)).derivative.eval z / 2 := by
 obtain ⟨H, hH0, hHa, hH⟩ := exists_source_jacobian_square_root n hn F R hR Φ
   hF aQ hΦ0 hΦ cB han z hz
 have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
 refine ⟨H, hH0, hHa, fun β hβ => (hH β hβ).1,
   fun r hr hrR => fC (fun β => deriv (Φ β) z) H R r hr hrR hHa
     (fun β hβ => (hH β hβ).1), ?_⟩
 have hJ0 : deriv (Φ 0) z = 1 := by
   rw [← (hH 0 h0).1, hH0, one_pow]
 have hJ := ep n hn F R Φ hF aQ hΦ cB han 0 z h0 hz
 rw [hΦ0 z hz, hJ0, mul_one] at hJ
 have hsq := (hHa 0 h0).differentiableAt.hasDerivAt.pow 2
 have he : (fun β => H β ^ 2) =ᶠ[𝓝 (0 : ℂ)] fun β => deriv (Φ β) z := by
   filter_upwards [isOpen_ball.mem_nhds h0] with β hβ
   exact (hH β hβ).1
 have om := hsq.congr_of_eventuallyEq he.symm
 have hEq := om.unique hJ
 simp only [hH0, Nat.cast_ofNat, one_pow, mul_one] at hEq
 exact (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr (by simpa only [mul_comm] using hEq)
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real
namespace EHP
theorem kS (r : ℝ) (hr : 0 < r) :
   (fun z : ℂ => (r : ℂ) * z) '' sphere (0 : ℂ) 1 = sphere 0 r := by
 ext w
 constructor
 · rintro ⟨z, hz, rfl⟩
   have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
   simp only [mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
     Real.norm_eq_abs, abs_of_pos hr, hz1, mul_one]
 · intro hw
   have hw1 : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using hw
   refine ⟨w / (r : ℂ), ?_, ?_⟩
   · simp only [mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
       Real.norm_eq_abs, abs_of_pos hr, hw1, div_self hr.ne']
   · have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
     field_simp
end EHP
end
section
open Polynomial Filter Set
open scoped Topology
namespace EHP
theorem bX (P : ℕ -> ℝ[X]) (p : ℝ[X]) (d : ℕ)
   (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (x : ℕ -> ℝ) (a : ℝ) (hx : Tendsto x atTop (𝓝 a)) :
   Tendsto (fun k => (P k).eval (x k)) atTop (𝓝 (p.eval a)) := by
 have he : ∀ k, (P k).eval (x k) =
     ∑ j ∈ Finset.range (d + 1), (P k).coeff j * x k ^ j :=
   fun k => eval_eq_sum_range' ((hP k).trans_lt (Nat.lt_succ_self d)) _
 simp_rw [he, eval_eq_sum_range' (hp.trans_lt (Nat.lt_succ_self d))]
 exact tendsto_finsetSum _ fun j _ => (hc j).mul (hx.pow j)
theorem fK (P : ℕ -> ℝ[X]) (p : ℝ[X]) (d : ℕ)
   (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (x y : ℕ -> ℝ) (a : ℝ)
   (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 a))
   (ch : ∀ k, (P k).eval (x k) = 0 /\ (P k).eval (y k) = 0)
   (hne : ∀ k, x k ≠ y k) : p.derivative.eval a = 0 := by
 have hex (k : ℕ) : ∃ c ∈ Ioo (min (x k) (y k)) (max (x k) (y k)),
     (P k).derivative.eval c = 0 := by
   have hlt : min (x k) (y k) < max (x k) (y k) := min_lt_max.mpr (hne k)
   have he : (P k).eval (min (x k) (y k)) = (P k).eval (max (x k) (y k)) := by
     rcases le_total (x k) (y k) with h | h
     · rw [min_eq_left h, max_eq_right h, (ch k).1, (ch k).2]
     · rw [min_eq_right h, max_eq_left h, (ch k).1, (ch k).2]
   exact exists_hasDerivAt_eq_zero hlt (P k).continuous.continuousOn he
     (fun c _ => (P k).hasDerivAt c)
 choose c hcint hczero using hex
 have nN : Tendsto c atTop (𝓝 a) :=
   tendsto_of_tendsto_of_tendsto_of_le_of_le
     (by simpa using hx.min hy) (by simpa using hx.max hy)
     (fun k => (hcint k).1.le) (fun k => (hcint k).2.le)
 have hdP (k : ℕ) : (P k).derivative.natDegree ≤ d :=
   (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hP k))
 have hdp : p.derivative.natDegree ≤ d :=
   (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hp)
 have dC (j : ℕ) : Tendsto (fun k => (P k).derivative.coeff j) atTop
     (𝓝 (p.derivative.coeff j)) := by
   simp only [coeff_derivative]
   exact (hc (j + 1)).mul tendsto_const_nhds
 have H := bX (fun k => (P k).derivative)
   p.derivative d hdP hdp dC c a nN
 exact tendsto_nhds_unique H (by simpa only [hczero] using
   (tendsto_const_nhds (x := (0 : ℝ))))
end EHP
end
section
open Polynomial Filter Set Metric
open scoped Topology Classical
namespace EHP
theorem jo (p : ℝ[X]) (r : ℝ)
   (hr : p.eval r = 0) (hd : p.derivative.eval r ≠ 0)
   (ε : ℝ) (hε : 0 < ε) :
   ∃ a b : ℝ, r - ε < a /\ a < r /\ r < b /\ b < r + ε /\ p.eval a * p.eval b < 0 := by
 obtain ⟨q, hq⟩ := (dvd_iff_isRoot (p := p) (a := r)).mpr hr
 have hqr : q.eval r ≠ 0 := by
   have he : p.derivative.eval r = q.eval r := by
     rw [hq]
     simp
   rwa [he] at hd
 have eQ : ContinuousAt (fun x : ℝ => q.eval x * q.eval r) r :=
   q.continuous.continuousAt.mul continuousAt_const
 have lH : ∀ᶠ x in 𝓝 r, 0 < q.eval x * q.eval r :=
   eQ.eventually (Ioi_mem_nhds (by nlinarith [sq_pos_of_ne_zero hqr]))
 obtain ⟨δ, hδ, jX⟩ := Metric.mem_nhds_iff.mp lH
 let η := min δ ε / 2
 have hη : 0 < η := by dsimp [η]; positivity
 have hηδ : η < δ := by have := min_le_left δ ε; dsimp [η]; linarith
 have hηε : η < ε := by have := min_le_right δ ε; dsimp [η]; linarith
 have ha : 0 < q.eval (r - η) * q.eval r := jX (by
   rw [mem_ball, Real.dist_eq]
   have he : r - η - r = -η := by ring
   simpa only [he, abs_neg, abs_of_pos hη] using hηδ)
 have hb : 0 < q.eval (r + η) * q.eval r := jX (by
   simpa only [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hη] using hηδ)
 have hab : 0 < q.eval (r - η) * q.eval (r + η) := by
   rcases lt_or_gt_of_ne hqr with hs | hs
   · have ha' : q.eval (r - η) < 0 := by nlinarith
     have hb' : q.eval (r + η) < 0 := by nlinarith
     exact mul_pos_of_neg_of_neg ha' hb'
   · have ha' : 0 < q.eval (r - η) := by nlinarith
     have hb' : 0 < q.eval (r + η) := by nlinarith
     exact mul_pos ha' hb'
 refine ⟨r - η, r + η, by linarith, by linarith, by linarith, by linarith, ?_⟩
 have he : p.eval (r - η) * p.eval (r + η) =
     -(η ^ 2 * (q.eval (r - η) * q.eval (r + η))) := by
   rw [hq]
   simp only [eval_mul, eval_sub, Polynomial.eval_X, Polynomial.eval_C]
   ring
 rw [he]
 exact neg_neg_of_pos (mul_pos (sq_pos_of_pos hη) hab)
theorem iD
   (P : ℕ -> ℝ[X]) (p : ℝ[X]) (d : ℕ)
   (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (r : ℝ) (hr : p.eval r = 0) (hd : p.derivative.eval r ≠ 0)
   (U : Set ℝ) (hU : U ∈ 𝓝 r) :
   ∀ᶠ k in atTop, (P k) ≠ 0 /\ ∃ x ∈ U, (P k).eval x = 0 := by
 obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hU
 obtain ⟨a, b, ha, har, hrb, hb', hsign⟩ := jo p r hr hd ε hε
 have hab : a ≤ b := le_of_lt (har.trans hrb)
 have hca := bX P p d hP hp hc (fun _ => a) a tendsto_const_nhds
 have hcb := bX P p d hP hp hc (fun _ => b) b tendsto_const_nhds
 have or : ∀ᶠ k in atTop, (P k).eval a * (P k).eval b < 0 :=
   (hca.mul hcb).eventually (Iio_mem_nhds hsign)
 filter_upwards [or] with k hk
 have hpk : P k ≠ 0 := by intro he; simp [he] at hk
 have hx : ∃ x ∈ Icc a b, (P k).eval x = 0 := by
   rcases mul_neg_iff.mp hk with ⟨mc, lC⟩ | ⟨mc, lC⟩
   · exact intermediate_value_Icc' hab (P k).continuous.continuousOn ⟨lC.le, mc.le⟩
   · exact intermediate_value_Icc hab (P k).continuous.continuousOn ⟨mc.le, lC.le⟩
 obtain ⟨x, hx, hz⟩ := hx
 refine ⟨hpk, x, hb ?_, hz⟩
 rw [mem_ball, Real.dist_eq, abs_lt]
 constructor <;> linarith [hx.1, hx.2]
theorem ed
   (P : ℕ -> ℝ[X]) (p : ℝ[X]) (d : ℕ)
   (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (S : Fs ℝ) (hs : ∀ r ∈ S, p.eval r = 0 /\ p.derivative.eval r ≠ 0)
   (U : Set ℝ) (hU : IsOpen U) (hSU : (S : Set ℝ) ⊆ U) :
   ∀ᶠ k in atTop, S.card ≤ ((P k).roots.toFinset.filter (fun x => x ∈ U)).card := by
 classical
 rcases S.eq_empty_or_nonempty with he | ⟨r₀, hr₀⟩
 · simp only [he, Finset.card_empty]
   exact Eventually.of_forall (fun _ => Nat.zero_le _)
 obtain ⟨V, hV, kh⟩ := (Finset.finite_toSet S).t2_separation
 have H : ∀ᶠ k in atTop, ∀ r ∈ S, (P k) ≠ 0 /\
     ∃ x ∈ V r ∩ U, (P k).eval x = 0 := by
   apply (eventually_all_finset S).mpr
   intro r hr
   apply iD P p d hP hp hc r (hs r hr).1 (hs r hr).2
   exact inter_mem ((hV r).2.mem_nhds (hV r).1) (hU.mem_nhds (hSU hr))
 filter_upwards [H] with k hk
 have hpk := (hk r₀ hr₀).1
 choose f hf hz using (fun r : S => (hk r r.property).2)
 let T := (P k).roots.toFinset.filter (fun x => x ∈ U)
 let g : S -> T := fun r => ⟨f r, Finset.mem_filter.mpr
   ⟨Multiset.mem_toFinset.mpr ((mem_roots hpk).mpr (hz r)), (hf r).2⟩⟩
 have hgi : Function.Injective g := by
   intro r s he
   apply Subtype.ext
   by_contra hne
   have hfs : f r = f s := congrArg Subtype.val he
   have hd := kh r.property s.property hne
   exact Set.disjoint_left.mp hd (hf r).1 (by rw [hfs]; exact (hf s).1)
 have ok := Fintype.card_le_of_injective g hgi
 simpa only [Fintype.card_coe] using ok
end EHP
end
section
open Metric Set Filter
open scoped Topology
namespace EHP
theorem eo (f : ℂ -> ℂ) (z : ℂ)
   (hf : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) (hz : (f z).im = 0)
   (V : Set ℂ) (hV : IsOpen V) (hzV : z ∈ V) :
   ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U /\ z ∈ U /\
     {w : ℂ | w ∈ U /\ (f w).im = 0} ⊆ A.trace /\ A.trace ⊆ V /\
     ∀ t ∈ Icc A.left A.right, f (A.map (t : ℂ)) = t := by
 let H := hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
 let e := H.toOpenPartialHomeomorph f
 have he : (e : ℂ -> ℂ) = f := rfl
 have hzs : z ∈ e.source := H.mem_toOpenPartialHomeomorph_source
 have hzt : f z ∈ e.target := H.image_mem_toOpenPartialHomeomorph_target
 have hga : AnalyticAt ℂ e.symm (f z) := hf.analyticAt_localInverse hd
 have hgd : deriv e.symm (f z) ≠ 0 := by
   have h : HasDerivAt e.symm (deriv f z)⁻¹ (f z) :=
     (hf.hasStrictDerivAt.to_localInverse hd).hasDerivAt
   rw [h.deriv]
   exact inv_ne_zero hd
 have nw : e.symm (f z) = z := by simpa only [he] using e.left_inv hzs
 have oh : e.symm ⁻¹' V ∈ 𝓝 (f z) :=
   hga.continuousAt.preimage_mem_nhds (by rw [nw]; exact hV.mem_nhds hzV)
 have mS : (e.target ∩ {w | AnalyticAt ℂ e.symm w} ∩
     {w | deriv e.symm w ≠ 0}) ∩ e.symm ⁻¹' V ∈ 𝓝 (f z) :=
   inter_mem (inter_mem (inter_mem (e.open_target.mem_nhds hzt) hga.eventually_analyticAt)
     (hga.deriv.continuousAt.eventually_ne hgd)) oh
 obtain ⟨r, hr, jX⟩ := nhds_basis_closedBall.mem_iff.mp mS
 have mJ : (((f z).re : ℝ) : ℂ) = f z :=
   Complex.ext (by simp) (by simpa using hz.symm)
 let a := (f z).re - r
 let b := (f z).re + r
 have kC : Complex.ofReal '' Icc a b ⊆
     (e.target ∩ {w | AnalyticAt ℂ e.symm w} ∩ {w | deriv e.symm w ≠ 0}) ∩
       e.symm ⁻¹' V := by
   rintro w ⟨t, ht, rfl⟩
   apply jX
   change dist (t : ℂ) (f z) ≤ r
   rw [← mJ]
   simp only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
   apply abs_le.mpr
   constructor <;> linarith [ht.1, ht.2]
 let A : AnalyticArc := {
   map := e.symm
   left := a
   right := b
   injective := e.symm.injOn.mono (fun w hw => (kC hw).1.1.1)
   analytic := fun w hw => (kC hw).1.1.2
   derivative_ne_zero := fun w hw => (kC hw).1.2
 }
 have hN : e.source ∩ f ⁻¹' ball (f z) r ∈ 𝓝 z :=
   inter_mem (e.open_source.mem_nhds hzs)
     (hf.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr))
 obtain ⟨U, hUN, hU, hzU⟩ := _root_.mem_nhds_iff.mp hN
 refine ⟨A, U, hU, hzU, ?_, ?_, ?_⟩
 rotate_left
 · rintro w ⟨t, ht, rfl⟩
   exact (kC ⟨t, ht, rfl⟩).2
 · intro t ht
   exact e.right_inv (kC ⟨t, ht, rfl⟩).1.1.1
 intro w hw
 have hwN := hUN hw.1
 have mK : (((f w).re : ℝ) : ℂ) = f w :=
   Complex.ext (by simp) (by simpa using hw.2.symm)
 have jW : dist (f w) (f z) = |(f w).re - (f z).re| := by
   calc
     dist (f w) (f z) =
         dist (((f w).re : ℝ) : ℂ) (((f z).re : ℝ) : ℂ) :=
       congrArg₂ dist mK.symm mJ.symm
     _ = _ := by simp [dist_eq_norm, ← Complex.ofReal_sub]
 have hwr : |(f w).re - (f z).re| < r := by
   simpa only [mem_preimage, mem_ball, jW] using hwN.2
 refine ⟨(f w).re, ⟨?_, ?_⟩, ?_⟩
 · linarith [(abs_lt.mp hwr).1]
 · linarith [(abs_lt.mp hwr).2]
 · change e.symm (((f w).re : ℝ) : ℂ) = w
   rw [mK]
   simpa only [he] using e.left_inv hwN.1
theorem iC (f : ℂ -> ℂ) (z : ℂ)
   (hf : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) (hz : (f z).im = 0) :
   ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U /\ z ∈ U /\
     {w : ℂ | w ∈ U /\ (f w).im = 0} ⊆ A.trace := by
 obtain ⟨A, U, hU, hzU, cN, _, _⟩ :=
   eo f z hf hd hz univ isOpen_univ (mem_univ z)
 exact ⟨A, U, hU, hzU, cN⟩
end EHP
end
section
open Polynomial Metric Set Filter Complex
open scoped Topology
namespace EHP
theorem eG (p : ℂ[X]) (z : ℂ)
   (hz : z ∈ lemniscate p) (hd : p.derivative.eval z ≠ 0) :
   ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U /\ z ∈ U /\
     U ∩ lemniscate p ⊆ A.trace := by
 have hpz : p.eval z ≠ 0 := by
   intro he
   have H : ‖p.eval z‖ = 1 := hz
   simp only [he, norm_zero, zero_ne_one] at H
 let f : ℂ -> ℂ := fun w => I * log (p.eval w / p.eval z)
 have nu : p.eval z / p.eval z ∈ slitPlane := by simp [hpz, slitPlane]
 have hfa : AnalyticAt ℂ f z :=
   analyticAt_const.mul (((AnalyticOnNhd.eval_polynomial p) z (mem_univ _)).div_const.clog nu)
 have hfd : deriv f z ≠ 0 := by
   have H := (((p.hasDerivAt z).div_const (p.eval z)).clog nu).const_mul I
   have he : deriv f z = I * (p.derivative.eval z / p.eval z) := by
     simpa only [div_self hpz, div_one] using H.deriv
   rw [he]
   exact mul_ne_zero I_ne_zero (div_ne_zero hd hpz)
 have mb (w : ℂ) (hw : w ∈ lemniscate p) : (f w).im = 0 := by
   have hw1 : ‖p.eval w‖ = 1 := hw
   have hz1 : ‖p.eval z‖ = 1 := hz
   simp only [f, mul_im, I_re, I_im, zero_mul, one_mul, zero_add,
     log_re, norm_div, hw1, hz1, div_one, Real.log_one]
 obtain ⟨A, U, hU, hzU, cK⟩ := iC f z hfa hfd (mb z hz)
 exact ⟨A, U, hU, hzU, fun w hw => cK ⟨hw.1, mb w hw.2⟩⟩
end EHP
end
section
open Polynomial Metric Set Filter Complex
open scoped Topology
namespace EHP
theorem ie (p : ℂ[X]) (z : ℂ)
   (hz : z ∈ lemniscate p) (hd : p.derivative.eval z ≠ 0) :
   ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U /\ z ∈ U /\
     U ∩ lemniscate p ⊆ A.trace /\
     ∀ t ∈ Ioo A.left A.right,
       (I * (p.derivative.eval (A.map t) / p.eval (A.map t))) * deriv A.map t = 1 := by
 have hpz : p.eval z ≠ 0 := by
   intro he
   have H : ‖p.eval z‖ = 1 := hz
   simp only [he, norm_zero, zero_ne_one] at H
 let f : ℂ -> ℂ := fun w => I * log (p.eval w / p.eval z)
 let V := (fun w => p.eval w / p.eval z) ⁻¹' slitPlane
 have hV : IsOpen V := isOpen_slitPlane.preimage (p.continuous.div_const _)
 have hzV : z ∈ V := by simp [V, hpz, slitPlane]
 have hdf (w : ℂ) (hw : w ∈ V) :
     HasDerivAt f (I * (p.derivative.eval w / p.eval w)) w := by
   have hpw : p.eval w ≠ 0 := by
     have H := slitPlane_ne_zero hw
     exact fun he => H (by simp [he])
   have H := (((p.hasDerivAt w).div_const (p.eval z)).clog hw).const_mul I
   convert H using 1
   all_goals try with_reducible_and_instances rfl
   field_simp [hpw, hpz]
 have hfa : AnalyticAt ℂ f z := analyticAt_const.mul
   (((AnalyticOnNhd.eval_polynomial p) z (mem_univ _)).div_const.clog hzV)
 have hfd : deriv f z ≠ 0 := by
   rw [(hdf z hzV).deriv]
   exact mul_ne_zero I_ne_zero (div_ne_zero hd hpz)
 have mb (w : ℂ) (hw : w ∈ lemniscate p) : (f w).im = 0 := by
   have hw1 : ‖p.eval w‖ = 1 := hw
   have hz1 : ‖p.eval z‖ = 1 := hz
   simp only [f, mul_im, I_re, I_im, zero_mul, one_mul, zero_add,
     log_re, norm_div, hw1, hz1, div_one, Real.log_one]
 obtain ⟨A, U, hU, hzU, cN, hAV, hidentity⟩ :=
   eo f z hfa hfd (mb z hz) V hV hzV
 refine ⟨A, U, hU, hzU, fun w hw => cN ⟨hw.1, mb w hw.2⟩, ?_⟩
 intro t ht
 have nd : t ∈ Icc A.left A.right := ⟨ht.1.le, ht.2.le⟩
 have hAt : A.map (t : ℂ) ∈ V := hAV ⟨t, nd, rfl⟩
 have H := ((hdf _ hAt).comp (t : ℂ)
   (A.analytic (t : ℂ) ⟨t, nd, rfl⟩).hasStrictDerivAt.hasDerivAt).comp_ofReal
 have heq : (fun s : ℝ => f (A.map (s : ℂ))) =ᶠ[𝓝 t] (fun s : ℝ => (s : ℂ)) := by
   filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
   exact hidentity s ⟨hs.1.le, hs.2.le⟩
 have H' := H.congr_of_eventuallyEq heq.symm
 exact H'.unique Complex.ofRealCLM.hasDerivAt
end EHP
end
section
open Polynomial MeasureTheory Set Metric Filter Complex
open scoped Topology ENNReal
namespace EHP
theorem AnalyticArc.projection_tangent_values_null (A : AnalyticArc) (θ : ℝ)
   (a : ℂ -> ℂ)
   (ha : ∀ t ∈ Ioo A.left A.right, a (A.map t) * deriv A.map t = 1) :
   volume (ak θ '' {z | z ∈ A.trace /\
     (a z * exp ((θ : ℂ) * I)).im = 0}) = 0 := by
 let T := {t : ℝ | t ∈ Ioo A.left A.right /\ ak θ (deriv A.map t) = 0}
 let g : ℝ -> ℝ := fun t => ak θ (A.map t)
 have kB : volume (g '' T) = 0 := by
   apply ew g T
   intro t ht
   have nd : t ∈ Icc A.left A.right := ⟨ht.1.1.le, ht.1.2.le⟩
   have H := dD
     ((A.analytic (t : ℂ) ⟨t, nd, rfl⟩).hasStrictDerivAt.const_mul
       (exp (-(θ : ℂ) * I)))
   change HasStrictDerivAt g (ak θ (deriv A.map t)) t at H
   simpa only [ht.2] using H.hasDerivAt
 let E : Set ℝ := {g A.left, g A.right}
 have hE : volume E = 0 := (Set.toFinite E).countable.measure_zero volume
 apply measure_mono_null (t := E ∪ g '' T) ?_
   (measure_union_null hE kB)
 rintro h ⟨z, ⟨hz, htan⟩, rfl⟩
 obtain ⟨t, ht, rfl⟩ := hz
 by_cases hl : t = A.left
 · exact Or.inl (by simp [E, g, hl, AnalyticArc.param])
 by_cases hr : t = A.right
 · exact Or.inl (by simp [E, g, hr, AnalyticArc.param])
 have hti : t ∈ Ioo A.left A.right := ⟨lt_of_le_of_ne ht.1 (Ne.symm hl),
   lt_of_le_of_ne ht.2 hr⟩
 exact Or.inr ⟨t, ⟨hti, fX θ _ _ (ha t hti) htan⟩, rfl⟩
theorem jL (p : ℂ[X]) (hn : 0 < p.natDegree) (θ : ℝ) :
   volume (ak θ '' {z | z ∈ lemniscate p /\
     (I * (p.derivative.eval z / p.eval z) * exp ((θ : ℂ) * I)).im = 0}) = 0 := by
 classical
 let C := p.eval ⁻¹' aM p
 let G := lemniscate p \ C
 let a : ℂ -> ℂ := fun z => I * (p.derivative.eval z / p.eval z)
 have hC : C.Finite := el p hn
 have mR : volume (ak θ '' C) = 0 :=
   (hC.image _).countable.measure_zero volume
 rcases G.eq_empty_or_nonempty with he | hne
 · apply measure_mono_null (t := ak θ '' C) ?_ mR
   rintro h ⟨z, hz, rfl⟩
   refine ⟨z, ?_, rfl⟩
   by_contra hnot
   have H : z ∈ G := ⟨hz.1, hnot⟩
   simp only [he, mem_empty_iff_false] at H
 let : Nonempty G := hne.to_subtype
 have mq (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U /\ z.1 ∈ U /\
     U ∩ lemniscate p ⊆ A.trace /\
     ∀ t ∈ Ioo A.left A.right, a (A.map t) * deriv A.map t = 1 := by
   apply ie p z.1 z.2.1
   intro hz
   exact z.2.2 ⟨z.1, hz, rfl⟩
 choose A U hU hzU cN htan using mq
 have nq : G ⊆ ⋃ z : G, U z := by
   intro z hz
   exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
 obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
   U hU nq
 let S : ℕ -> Set ℝ := fun j => ak θ ''
   {z | z ∈ (A (v j)).trace /\ (a z * exp ((θ : ℂ) * I)).im = 0}
 have hSj (j : ℕ) : volume (S j) = 0 :=
   (A (v j)).projection_tangent_values_null θ a (htan (v j))
 have kB : volume (⋃ j, S j) = 0 := measure_iUnion_null hSj
 apply measure_mono_null (t := ak θ '' C ∪ ⋃ j, S j) ?_
   (measure_union_null mR kB)
 rintro h ⟨z, hz, rfl⟩
 by_cases hzC : z ∈ C
 · exact Or.inl ⟨z, hzC, rfl⟩
 obtain ⟨j, hj⟩ := mem_iUnion.mp (hv (show z ∈ G from ⟨hz.1, hzC⟩))
 exact Or.inr (mem_iUnion.mpr ⟨j, ⟨z, ⟨cN (v j) ⟨hj, hz.1⟩, hz.2⟩, rfl⟩⟩)
theorem dv (p : ℂ[X]) (hn : 0 < p.natDegree) (θ : ℝ) :
   ∀ᵐ h : ℝ, ∀ x : ℝ,
     (aI p (exp ((θ : ℂ) * I)) h).eval x = 0 ->
     (aI p (exp ((θ : ℂ) * I)) h).derivative.eval x ≠ 0 := by
 filter_upwards [compl_mem_ae_iff.mpr (jL p hn θ)] with h hh
 intro x hx hd
 let z := exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I)
 have hz : z ∈ lemniscate p := by
   rw [fk] at hx
   change ‖p.eval z‖ = 1
   have H := norm_nonneg (p.eval z)
   change ‖p.eval z‖ ^ 2 - 1 = 0 at hx
   nlinarith
 exact hh ⟨z, ⟨hz, ku p _ h x hz hd⟩,
   cG θ h x⟩
end EHP
end
section
open Polynomial Filter Set Metric
open scoped Topology
namespace EHP
theorem jg (P : ℕ -> ℝ[X]) (p : ℝ[X]) (d : ℕ)
   (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d) (hp0 : p ≠ 0)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (B : ℝ) (hB : 0 ≤ B)
   (aC : ∀ k x, (P k).eval x = 0 -> |x| ≤ B)
   (hsimple : ∀ x, p.eval x = 0 -> p.derivative.eval x ≠ 0) :
   ∀ᶠ k in atTop, (P k).roots.toFinset.card ≤ p.roots.toFinset.card := by
 classical
 by_contra hnot
 have ob : ∃ᶠ k in atTop, p.roots.toFinset.card < (P k).roots.toFinset.card := by
   simpa only [Filter.Frequently, not_lt] using hnot
 obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop ob
 let m := p.roots.toFinset.card + 1
 have hex (k : ℕ) : ∃ f : Fin m ↪ ℝ, Set.range f ⊆ (P (φ k)).roots.toFinset := by
   apply Function.Embedding.exists_of_card_le_finset
   simp only [Fintype.card_fin]
   exact hbad k
 choose f hf using hex
 have ch (k : ℕ) (i : Fin m) : (P (φ k)).eval (f k i) = 0 :=
   isRoot_of_mem_roots (Multiset.mem_toFinset.mp (hf k ⟨i, rfl⟩))
 have kr (k : ℕ) : (fun i : Fin m => f k i) ∈ closedBall 0 B := by
   rw [mem_closedBall, dist_zero_right]
   apply (pi_norm_le_iff_of_nonneg hB).mpr
   intro i
   simpa only [Real.norm_eq_abs] using aC (φ k) (f k i) (ch k i)
 obtain ⟨v, hv, ψ, hψ, gP⟩ :=
   (isCompact_closedBall (0 : Fin m -> ℝ) B).tendsto_subseq kr
 have mU (i : Fin m) : Tendsto (fun k => f (ψ k) i) atTop (𝓝 (v i)) :=
   (continuous_apply i).tendsto v |>.comp gP
 have dC (j : ℕ) : Tendsto (fun k => (P (φ (ψ k))).coeff j) atTop
     (𝓝 (p.coeff j)) := (hc j).comp (hφ.comp hψ).tendsto_atTop
 have mL (i : Fin m) : p.eval (v i) = 0 := by
   have H := bX (fun k => P (φ (ψ k))) p d
     (fun k => hP _) hp dC (fun k => f (ψ k) i) (v i) (mU i)
   exact tendsto_nhds_unique H (by simpa only [ch] using
     (tendsto_const_nhds (x := (0 : ℝ))))
 have bM : Function.Injective v := by
   intro i j hij
   by_contra hne
   have og := fK
     (fun k => P (φ (ψ k))) p d (fun k => hP _) hp dC
     (fun k => f (ψ k) i) (fun k => f (ψ k) j) (v i)
     (mU i) (by simpa only [hij] using mU j)
     (fun k => ⟨ch (ψ k) i, ch (ψ k) j⟩)
     (fun k he => hne ((f (ψ k)).injective he))
   exact hsimple (v i) (mL i) og
 let g : Fin m -> {x // x ∈ p.roots.toFinset} :=
   fun i => ⟨v i, Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr (mL i))⟩
 have hgi : Function.Injective g := by
   intro i j he
   exact bM (congrArg Subtype.val he)
 have lj := Fintype.card_le_of_injective g hgi
 simp only [Fintype.card_fin, Fintype.card_coe] at lj
 dsimp [m] at lj
 omega
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem fj (p q : ℂ[X]) (d j : ℕ) (hp : p.natDegree ≤ d) :
   (p.comp q).coeff j = ∑ i ∈ Finset.range (d + 1), p.coeff i * (q ^ i).coeff j := by
 conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (hp.trans_lt (Nat.lt_succ_self d))]
 simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul]
theorem gv (P : ℕ -> ℂ[X]) (p q : ℂ[X]) (d : ℕ)
   (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) (j : ℕ) :
   Tendsto (fun k => ((P k).comp q).coeff j) atTop (𝓝 ((p.comp q).coeff j)) := by
 simp_rw [fj _ q d j (hP _),
   fj p q d j hp]
 exact tendsto_finsetSum _ (fun i _ => (hc i).mul tendsto_const_nhds)
theorem eJ (P : ℕ -> ℂ[X]) (p : ℂ[X]) (d : ℕ)
   (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (u : ℂ) (h : ℝ) (j : ℕ) :
   Tendsto (fun k => (aI (P k) u h).coeff j) atTop
     (𝓝 ((aI p u h).coeff j)) := by
 let q := C u * X + C (u * (h : ℂ) * Complex.I)
 have hr (i : ℕ) := Complex.continuous_re.tendsto ((p.comp q).coeff i) |>.comp
   (gv P p q d hP hp hc i)
 have hi (i : ℕ) := Complex.continuous_im.tendsto ((p.comp q).coeff i) |>.comp
   (gv P p q d hP hp hc i)
 simp only [aI, pow_two, coeff_sub, coeff_add, coeff_mul,
   realPart_coeff, imaginaryPart_coeff]
 apply Filter.Tendsto.sub _ tendsto_const_nhds
 apply Filter.Tendsto.add
 · exact tendsto_finsetSum _ (fun k _ => (hr k.1).mul (hr k.2))
 · exact tendsto_finsetSum _ (fun k _ => (hi k.1).mul (hi k.2))
end EHP
end
section
open Polynomial MeasureTheory Set Filter Complex
open scoped Topology ENNReal
namespace EHP
theorem gu (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) : aI p u h ≠ 0 := by
 have H := (aN p hp hn u hu h).2
 intro he
 simp only [he, coeff_zero, zero_ne_one] at H
theorem ce (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) (θ h : ℝ) :
   ab (lemniscate p) θ h =
     ((aI p (exp ((θ : ℂ) * I)) h).roots.toFinset.card : ℝ≥0∞) := by
 classical
 let u := exp ((θ : ℂ) * I)
 let g : ℝ -> ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
 let T := ((aI p u h).roots.toFinset : Set ℝ)
 have hq0 := gu p hp hn u (norm_exp_ofReal_mul_I θ) h
 have kr (x : ℝ) : x ∈ T ↔ ‖p.eval (g x)‖ = 1 := by
   simp only [T, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq0, IsRoot, fk]
   have H := norm_nonneg (p.eval (g x))
   change ‖p.eval (g x)‖ ^ 2 - 1 = 0 ↔ ‖p.eval (g x)‖ = 1
   constructor <;> intro he <;> nlinarith
 have hgi : Function.Injective g := by
   intro x y hxy
   exact ofReal_injective (add_right_cancel (mul_left_cancel₀ (exp_ne_zero _) hxy))
 have heq : {z | z ∈ lemniscate p /\ ak θ z = h} = g '' T := by
   ext z
   constructor
   · rintro ⟨hz, lD⟩
     obtain ⟨x, hx⟩ := dT θ h z lD
     refine ⟨x, (kr x).mpr ?_, hx⟩
     change ‖p.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ = 1
     simpa only [u, hx, lemniscate, Set.mem_ofPred_eq] using hz
   · rintro ⟨x, hx, rfl⟩
     exact ⟨(kr x).mp hx, cG θ h x⟩
 unfold ab
 rw [heq, hgi.encard_image]
 rw [← (Finset.finite_toSet _).cast_ncard_eq]
 simp [Set.ncard_coe_finset, u]
theorem fv
   (P : ℕ -> ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) (θ : ℝ) :
   ∀ᵐ h : ℝ, ∀ᶠ k in atTop,
     ab (lemniscate (P k)) θ h ≤
       ab (lemniscate p) θ h := by
 obtain ⟨B, hB, aC⟩ := cp P p p.natDegree hn hP hd hc
 let u := exp ((θ : ℂ) * I)
 have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
 have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
 filter_upwards [dv p hn θ] with h hsimple
 have eC (k : ℕ) : (aI (P k) u h).natDegree ≤ 2 * p.natDegree := by
   simpa only [hd k] using (aN (P k) (hP k) (hnP k) u hu h).1
 have ml (k : ℕ) (x : ℝ) (hx : (aI (P k) u h).eval x = 0) : |x| ≤ B := by
   let z := u * ((x : ℂ) + (h : ℂ) * I)
   have hz : z ∈ lemniscate (P k) := by
     rw [fk] at hx
     change ‖(P k).eval z‖ = 1
     have H := norm_nonneg ((P k).eval z)
     change ‖(P k).eval z‖ ^ 2 - 1 = 0 at hx
     nlinarith
   have ci : ‖z‖ = ‖(x : ℂ) + (h : ℂ) * I‖ := by simp only [z, norm_mul, hu, one_mul]
   have H := abs_re_le_norm ((x : ℂ) + (h : ℂ) * I)
   have H' : |x| ≤ ‖z‖ := by simpa [ci] using H
   exact H'.trans (aC k z hz)
 have H := jg (fun k => aI (P k) u h)
   (aI p u h) (2 * p.natDegree) eC
   (aN p hp hn u hu h).1 (gu p hp hn u hu h)
   (fun j => eJ P p p.natDegree (fun k => (hd k).le) le_rfl hc u h j)
   B hB.le ml hsimple
 filter_upwards [H] with k hk
 rw [ce (P k) (hP k) (hnP k),
   ce p hp hn]
 exact_mod_cast hk
end EHP
end
section
open Polynomial MeasureTheory Set
open scoped ENNReal
namespace EHP
theorem cl (p : ℂ[X]) (hn : 0 < p.natDegree)
   (S : Set ℂ) (hS : MeasurableSet S) (fE : S ⊆ lemniscate p) :
   (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
     ab S θ h) = 2 * μH[1] S := by
 classical
 let C := p.eval ⁻¹' aM p
 let G := S \ C
 have hC : C.Finite := el p hn
 have hG : MeasurableSet G := hS.diff hC.measurableSet
 have mG : (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
     ab G θ h) = 2 * μH[1] G := by
   rcases G.eq_empty_or_nonempty with he | hne
   · simp [he, ab]
   let : Nonempty G := hne.to_subtype
   have mq (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U /\ z.1 ∈ U /\
       U ∩ lemniscate p ⊆ A.trace := by
     apply eG p z.1 (fE z.2.1)
     intro hz
     exact z.2.2 ⟨z.1, hz, rfl⟩
   choose A U hU hzU cK using mq
   have cN : G ⊆ ⋃ z : G, U z := by
     intro z hz
     exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
   obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover U hU cN
   apply gG G hG (fun i => A (v i))
   intro z hz
   obtain ⟨i, hi⟩ := mem_iUnion.mp (hv hz)
   exact mem_iUnion.mpr ⟨i, cK (v i) ⟨hi, fE hz.1⟩⟩
 have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
 have heq : G ∪ (S ∩ C) = S := by
   ext z
   simp only [G, mem_union, Set.mem_sdiff, mem_inter_iff]
   tauto
 simpa only [heq] using kE G (S ∩ C) hD mG
theorem fu (p : ℂ[X]) (hn : 0 < p.natDegree) :
   (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
     ab (lemniscate p) θ h) = 2 * length p := by
 exact cl p hn (lemniscate p)
   (ba p).measurableSet (Subset.refl _)
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem gy (S D : Set ℂ) (hD : D.Countable) (θ : ℝ) :
   ab (S ∪ D) θ =ᵐ[volume] ab S θ := by
 have kB : volume (ak θ '' D) = 0 :=
   (hD.image _).measure_zero volume
 filter_upwards [compl_mem_ae_iff.mpr kB] with h hh
 unfold ab
 congr 2
 ext z
 constructor
 · rintro ⟨hz | hz, heq⟩
   · exact ⟨hz, heq⟩
   · exact (hh ⟨z, hz, heq⟩).elim
 · rintro ⟨hz, heq⟩
   exact ⟨Or.inl hz, heq⟩
theorem eZ
   (S : Set ℂ) (hS : MeasurableSet S) (A : ℕ -> AnalyticArc)
   (cN : S ⊆ ⋃ i, (A i).trace) (θ : ℝ) :
   AEMeasurable (ab S θ) volume := by
 let T : ℕ -> Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
 have hTm (i : ℕ) : MeasurableSet (T i) :=
   hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
 have kh : Pairwise (fun i j => Disjoint (T i) (T j)) :=
   pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
     (fun _ => Set.inter_subset_right)
 have heq : (⋃ i, T i) = S := by
   rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left cN]
 have cK (i : ℕ) : T i ⊆ (A i).trace :=
   Set.inter_subset_right.trans (disjointed_subset _ i)
 have oy : ab S θ =
     (fun h => ∑' i, ab (T i) θ h) := by
   funext h
   rw [← heq, dW T kh]
 rw [oy]
 exact AEMeasurable.tsum (fun i => ((A i).crofton_subset (T i) (hTm i) (cK i)).1 θ)
end EHP
end
section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
theorem bl (p : ℂ[X]) (hn : 0 < p.natDegree)
   (S : Set ℂ) (hS : MeasurableSet S) (fE : S ⊆ lemniscate p) :
   (∀ θ : ℝ, AEMeasurable (ab S θ) volume) /\
     Measurable (fun θ : ℝ => ∫⁻ h : ℝ, ab S θ h) := by
 classical
 let C := p.eval ⁻¹' aM p
 let G := S \ C
 have hC : C.Finite := el p hn
 have hG : MeasurableSet G := hS.diff hC.measurableSet
 have mG : (∀ θ : ℝ, AEMeasurable (ab G θ) volume) /\
     Measurable (fun θ : ℝ => ∫⁻ h : ℝ, ab G θ h) := by
   rcases G.eq_empty_or_nonempty with he | hne
   · have hc : ab G = (fun (_θ _h : ℝ) => (0 : ℝ≥0∞)) := by
       funext θ h
       simp [he, ab]
     rw [hc]
     simp only [lintegral_zero]
     exact ⟨fun _ => aemeasurable_const, measurable_const⟩
   let : Nonempty G := hne.to_subtype
   have mq (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U /\ z.1 ∈ U /\
       U ∩ lemniscate p ⊆ A.trace := by
     apply eG p z.1 (fE z.2.1)
     intro hz
     exact z.2.2 ⟨z.1, hz, rfl⟩
   choose A U hU hzU cK using mq
   have cN : G ⊆ ⋃ z : G, U z := by
     intro z hz
     exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
   obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
     U hU cN
   have cN' : G ⊆ ⋃ j, (A (v j)).trace := by
     intro z hz
     obtain ⟨j, hj⟩ := mem_iUnion.mp (hv hz)
     exact mem_iUnion.mpr ⟨j, cK (v j) ⟨hj, fE hz.1⟩⟩
   exact ⟨eZ G hG _ cN',
     (eB G hG _ cN').1⟩
 have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
 have heq : G ∪ (S ∩ C) = S := by
   ext z
   simp only [G, mem_union, Set.mem_sdiff, mem_inter_iff]
   tauto
 have hae (θ : ℝ) : ab S θ =ᵐ[volume] ab G θ := by
   simpa only [heq] using gy G (S ∩ C) hD θ
 have lD (θ : ℝ) : (∫⁻ h : ℝ, ab S θ h) =
     ∫⁻ h : ℝ, ab G θ h := lintegral_congr_ae (hae θ)
 exact ⟨fun θ => (mG.1 θ).congr (hae θ).symm,
   by simpa only [funext lD] using mG.2⟩
end EHP
end
section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace EHP
theorem fh (S : Set ℂ) (θ h : ℝ)
   (hh : ∀ z ∈ S, ak θ z ≠ h) :
   ab S θ h = 0 := by
 have he : {z : ℂ | z ∈ S /\ ak θ z = h} = ∅ := by
   ext z
   simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
   exact hh z
 simp only [ab, he, Set.encard_empty, ENat.toENNReal_zero]
theorem cM (S : Set ℂ) (a : ℂ) (r θ : ℝ)
   (hS : S ⊆ closedBall a r) :
   Function.support (ab S θ) ⊆
     Icc (ak θ a - r) (ak θ a + r) := by
 intro h hh
 by_contra hnot
 apply hh
 apply fh
 intro z hz he
 have hb : ‖z - a‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hS hz
 have hp := (gV θ (z - a)).trans hb
 rw [kR, he] at hp
 exact hnot (by have := abs_le.mp hp; constructor <;> linarith)
theorem lemniscate_length_in_closedBall (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) (a : ℂ) (r : ℝ) (hr : 0 ≤ r) :
   μH[1] (lemniscate p ∩ closedBall a r) ≤
     ENNReal.ofReal (2 * Real.pi * p.natDegree * r) := by
 let S := lemniscate p ∩ closedBall a r
 have hS : MeasurableSet S := (ba p).measurableSet.inter
   isClosed_closedBall.measurableSet
 have jV (θ : ℝ) : (∫⁻ h : ℝ, ab S θ h) ≤
     (2 * p.natDegree : ℝ≥0∞) * ENNReal.ofReal (2 * r) := by
   have kV := cM S a r θ inter_subset_right
   rw [← setLIntegral_eq_of_support_subset kV]
   calc
     (∫⁻ h in Icc (ak θ a - r) (ak θ a + r),
         ab S θ h) ≤
         ∫⁻ _h in Icc (ak θ a - r) (ak θ a + r),
           (2 * p.natDegree : ℝ≥0∞) := by
       apply lintegral_mono
       intro h
       exact (jJ inter_subset_left θ h).trans
         (ds p hp hn θ h)
     _ = _ := by
       rw [setLIntegral_const, Real.volume_Icc]
       congr 2
       ring
 have lF := setLIntegral_mono' (μ := volume) (s := Icc (0 : ℝ) Real.pi)
   measurableSet_Icc (fun θ _ => jV θ)
 rw [cl p hn S hS inter_subset_left,
   setLIntegral_const, Real.volume_Icc, sub_zero] at lF
 have he : (2 * p.natDegree : ℝ≥0∞) * ENNReal.ofReal (2 * r) *
     ENNReal.ofReal Real.pi =
     2 * ENNReal.ofReal (2 * Real.pi * p.natDegree * r) := by
   rw [show (2 * p.natDegree : ℝ≥0∞) = ENNReal.ofReal (2 * (p.natDegree : ℝ)) by simp]
   rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
     show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
     ← ENNReal.ofReal_mul (by positivity)]
   congr 1
   ring
 rw [he] at lF
 have kK := mul_le_mul_of_nonneg_left lF
   (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
 simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
   (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using kK
end EHP
end
section
open MeasureTheory Filter
open scoped ENNReal
namespace EHP
theorem en {α : Type*} [MeasurableSpace α]
   (μ : Measure α) (F : ℕ -> α -> ℝ≥0∞) (f g : α -> ℝ≥0∞)
   (hF : ∀ k, AEMeasurable (F k) μ) (aC : ∀ k, F k ≤ᵐ[μ] g)
   (hfin : (∫⁻ x, g x ∂μ) ≠ ⊤)
   (gP : ∀ᵐ x ∂μ, limsup (fun k => F k x) atTop ≤ f x) :
   limsup (fun k => ∫⁻ x, F k x ∂μ) atTop ≤ ∫⁻ x, f x ∂μ := by
 let G : ℕ -> α -> ℝ≥0∞ := fun k => (hF k).mk (F k)
 have heq (k : ℕ) : F k =ᵐ[μ] G k := (hF k).ae_eq_mk
 have oB : ∀ᵐ x ∂μ, ∀ k, F k x = G k x := ae_all_iff.mpr heq
 have aC' (k : ℕ) : G k ≤ᵐ[μ] g := by
   filter_upwards [heq k, aC k] with x hx hb
   rwa [← hx]
 have ou (k : ℕ) : (∫⁻ x, F k x ∂μ) = ∫⁻ x, G k x ∂μ := lintegral_congr_ae (heq k)
 simp_rw [ou]
 apply (limsup_lintegral_le g (fun k => (hF k).measurable_mk) aC' hfin).trans
 apply lintegral_mono_ae
 filter_upwards [oB, gP] with x hx hl
 simpa only [hx] using hl
end EHP
end
section
open Polynomial MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace EHP
theorem ji (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) (B θ : ℝ)
   (hb : ∀ z ∈ lemniscate p, ‖z‖ ≤ B) :
   (∫⁻ h : ℝ, ab (lemniscate p) θ h) ≤
     (2 * p.natDegree : ℝ≥0∞) * ENNReal.ofReal (2 * B) := by
 have hs : lemniscate p ⊆ closedBall 0 B := by
   intro z hz
   simpa only [mem_closedBall, dist_zero_right] using hb z hz
 have kV := cM (lemniscate p) 0 B θ hs
 rw [← setLIntegral_eq_of_support_subset kV]
 calc
   _ ≤ ∫⁻ _h in Icc (ak θ 0 - B) (ak θ 0 + B),
       (2 * p.natDegree : ℝ≥0∞) :=
     lintegral_mono (fun h => ds p hp hn θ h)
   _ = _ := by
     rw [setLIntegral_const, Real.volume_Icc]
     congr 2
     ring
theorem hY
   (P : ℕ -> ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
   limsup (fun k => length (P k)) atTop ≤ length p := by
 obtain ⟨B, hB, hb⟩ := cp P p p.natDegree hn hP hd hc
 have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
 let C₀ : ℝ≥0∞ := 2 * p.natDegree
 have hC₀ : C₀ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (by simp)
 let T := Icc (-B) B
 let J (q : ℂ[X]) (θ : ℝ) := ∫⁻ h : ℝ, ab (lemniscate q) θ h
 have kV (k : ℕ) (θ : ℝ) :
     Function.support (ab (lemniscate (P k)) θ) ⊆ T := by
   have hs : lemniscate (P k) ⊆ closedBall 0 B := by
     intro z hz
     simpa only [mem_closedBall, dist_zero_right] using hb k z hz
   simpa only [ak, mul_zero, Complex.zero_im, zero_sub, zero_add] using
     cM (lemniscate (P k)) 0 B θ hs
 have hJ (k : ℕ) : Measurable (J (P k)) :=
   (bl (P k) (hnP k) _
     (ba _).measurableSet (Subset.refl _)).2
 have jV (θ : ℝ) : limsup (fun k => J (P k) θ) atTop ≤ J p θ := by
   have heq (k : ℕ) : J (P k) θ =
       ∫⁻ h in T, ab (lemniscate (P k)) θ h :=
     (setLIntegral_eq_of_support_subset (kV k θ)).symm
   simp_rw [heq]
   apply (en (volume.restrict T)
     (fun k h => ab (lemniscate (P k)) θ h)
     (ab (lemniscate p) θ) (fun _ => C₀) ?_ ?_ ?_ ?_).trans
   · exact lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
   · intro k
     exact ((bl (P k) (hnP k) _
       (ba _).measurableSet (Subset.refl _)).1 θ).restrict
   · intro k
     exact Eventually.of_forall (fun h => by
       simpa only [hd k] using ds (P k) (hP k) (hnP k) θ h)
   · simp only [lintegral_const, Measure.restrict_apply_univ, T, Real.volume_Icc]
     exact ENNReal.mul_ne_top hC₀ ENNReal.ofReal_ne_top
   · have H := ae_mono (Measure.restrict_le_self (μ := volume) (s := T))
       (fv P p hp hn hP hd hc θ)
     filter_upwards [H] with h hh
     exact limsup_le_of_le (by isBoundedDefault) hh
 have aC (k : ℕ) (θ : ℝ) : J (P k) θ ≤ C₀ * ENNReal.ofReal (2 * B) := by
   simpa only [hd k] using ji (P k) (hP k) (hnP k) B θ (hb k)
 have H := en
   (volume.restrict (Icc (0 : ℝ) Real.pi)) (fun k θ => J (P k) θ) (J p)
   (fun _ => C₀ * ENNReal.ofReal (2 * B))
   (fun k => (hJ k).aemeasurable)
   (fun k => Eventually.of_forall (aC k))
   (by
     rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
     exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC₀ ENNReal.ofReal_ne_top)
       ENNReal.ofReal_ne_top)
   (Eventually.of_forall jV)
 have ms (k : ℕ) : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J (P k) θ) = 2 * length (P k) :=
   fu (P k) (hnP k)
 have mr : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J p θ) = 2 * length p :=
   fu p hn
 simp_rw [ms, mr] at H
 rw [ENNReal.limsup_const_mul_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at H
 have H' := mul_le_mul_of_nonneg_left H
   (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
 simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
   (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using H'
end EHP
end
section
open Polynomial Filter Set MeasureTheory
open scoped Topology ENNReal Classical
namespace EHP
theorem fw
   (P : ℕ -> ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) (θ : ℝ) :
   ∀ᵐ h : ℝ, ∀ᶠ k in atTop,
     ab (lemniscate p) θ h ≤
       ab (lemniscate (P k)) θ h := by
 let u := Complex.exp ((θ : ℂ) * Complex.I)
 have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
 have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
 filter_upwards [dv p hn θ] with h hsimple
 have eC (k : ℕ) : (aI (P k) u h).natDegree ≤ 2 * p.natDegree := by
   simpa only [hd k] using (aN (P k) (hP k) (hnP k) u hu h).1
 have H := ed (fun k => aI (P k) u h)
   (aI p u h) (2 * p.natDegree) eC
   (aN p hp hn u hu h).1
   (fun j => eJ P p p.natDegree (fun k => (hd k).le) le_rfl hc u h j)
   (aI p u h).roots.toFinset (fun x hx => by
     have he := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
     exact ⟨he, hsimple x he⟩) univ isOpen_univ (subset_univ _)
 filter_upwards [H] with k hk
 rw [ce p hp hn,
   ce (P k) (hP k) (hnP k)]
 have hk' : (aI p u h).roots.toFinset.card ≤
     (aI (P k) u h).roots.toFinset.card := by
   simpa only [mem_univ, Finset.filter_true] using hk
 exact_mod_cast hk'
theorem hZ
   (P : ℕ -> ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
   length p ≤ liminf (fun k => length (P k)) atTop := by
 have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
 let J (q : ℂ[X]) (θ : ℝ) := ∫⁻ h : ℝ, ab (lemniscate q) θ h
 have hJ (k : ℕ) : Measurable (J (P k)) :=
   (bl (P k) (hnP k) _
     (ba _).measurableSet (Subset.refl _)).2
 have jV (θ : ℝ) : J p θ ≤ liminf (fun k => J (P k) θ) atTop := by
   apply le_trans ?_ (lintegral_liminf_le' (fun k =>
     (bl (P k) (hnP k) _
       (ba _).measurableSet (Subset.refl _)).1 θ))
   apply lintegral_mono_ae
   filter_upwards [fw P p hp hn hP hd hc θ] with h hh
   exact le_liminf_of_le (by isBoundedDefault) hh
 have H := (lintegral_mono (μ := volume.restrict (Icc (0 : ℝ) Real.pi)) jV).trans
   (lintegral_liminf_le hJ)
 have ms (k : ℕ) : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J (P k) θ) = 2 * length (P k) :=
   fu (P k) (hnP k)
 have mr : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J p θ) = 2 * length p :=
   fu p hn
 simp_rw [ms, mr] at H
 rw [ENNReal.liminf_const_mul_of_ne_zero_of_ne_top
   (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at H
 have H' := mul_le_mul_of_nonneg_left H
   (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
 simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
   (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using H'
theorem dy
   (P : ℕ -> ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
   Tendsto (fun k => length (P k)) atTop (𝓝 (length p)) :=
 tendsto_of_le_liminf_of_limsup_le
   (hZ P p hp hn hP hd hc)
   (hY P p hp hn hP hd hc)
theorem continuous_length_coefficients (n : ℕ) (hn : 0 < n) :
   Continuous (fun a : Fin n -> ℂ => length (aa n a)) := by
 apply continuous_iff_seqContinuous.mpr
 intro a v hv
 apply dy (fun k => aa n (a k))
   (aa n v) (az n v)
   (by rwa [af])
   (fun k => az n (a k))
   (fun k => by simp only [af])
 exact fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hv
end EHP
end
section
open Polynomial
namespace EHP
def ap (p : ℂ[X]) (a b : ℂ) : ℂ[X] :=
 C (a ^ p.natDegree)⁻¹ * p.comp (C a * X + C b)
theorem bk (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
   (ap p a b).natDegree = p.natDegree := by
 simp [ap, natDegree_C_mul (inv_ne_zero (pow_ne_zero _ ha)),
   natDegree_comp, natDegree_C_mul_X a ha]
theorem du (p : ℂ[X]) (hp : p.Monic)
   (a b : ℂ) (ha : a ≠ 0) : (ap p a b).Monic := by
 have hl : (C a * X + C b : ℂ[X]).leadingCoeff = a := by
   rw [add_comm, leadingCoeff_add_of_degree_lt
     (degree_C_le.trans_lt (by rw [degree_C_mul_X ha]; norm_num)), leadingCoeff_C_mul_X]
 apply monic_C_mul_of_mul_leadingCoeff_eq_one
 rw [leadingCoeff_comp (by simp [natDegree_C_mul_X a ha]), hp.leadingCoeff, hl,
   one_mul, inv_mul_cancel₀ (pow_ne_zero _ ha)]
theorem dE (p : ℂ[X]) (a b z : ℂ) :
   (ap p a b).eval z =
     (a ^ p.natDegree)⁻¹ * p.eval (a * z + b) := by
 simp [ap, eval_comp]
theorem ca (p : ℂ[X]) (a b z : ℂ) :
   (ap p a b).derivative.eval z =
     (a ^ p.natDegree)⁻¹ * a * p.derivative.eval (a * z + b) := by
 simp [ap, derivative_comp, eval_comp]
 ring
theorem cS (p : ℂ[X]) (a b z : ℂ) (ha : a ≠ 0) :
   IsCriticalPoint (ap p a b) z ↔
     IsCriticalPoint p (a * z + b) := by
 simp only [IsCriticalPoint, ca, mul_eq_zero,
   inv_eq_zero, pow_ne_zero _ ha, ha, false_or]
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal Pointwise ComplexConjugate
namespace EHP
theorem bm (β u : ℂ) (hβ : ‖β‖ < 1) :
   u ∈ mobius β '' sphere (0 : ℂ) 1 ↔
     ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ = 1 := by
 have hs : sphere (0 : ℂ) 1 = {w : ℂ | ‖w‖ = 1} := by
   ext w; simp only [mem_sphere, dist_zero_right, mem_ofPred_eq]
 rw [hs, iV β hβ]
 change (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 ↔ _
 have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
 have he : ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ ^ 2 - 1 =
     (1 - ‖β‖ ^ 2) * ((1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re - 1) := by
   change ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - conj β‖ ^ 2 - 1 = _
   simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
     Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
     Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, zero_add]
   ring
 rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), one_pow]
 constructor
 · intro h
   rw [h, sub_self, mul_zero] at he
   linarith
 · intro h
   rw [h, sub_self] at he
   have H := (mul_eq_zero.mp he.symm).resolve_left (ne_of_gt ht)
   linarith
def circleNormalizedPolynomial (p : ℂ[X]) (β : ℂ) (a : ℝ) : ℂ[X] :=
 ap p (a : ℂ)⁻¹ 0 - C (star β)
theorem circleNormalizedPolynomial_eval (p : ℂ[X]) (β z : ℂ) (a : ℝ) :
   (circleNormalizedPolynomial p β a).eval z =
     (a : ℂ) ^ p.natDegree * p.eval ((a : ℂ)⁻¹ * z) - star β := by
 simp only [circleNormalizedPolynomial, eval_sub, Polynomial.eval_C, dE,
   inv_pow, inv_inv, add_zero]
theorem circleNormalizedPolynomial_natDegree (p : ℂ[X]) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
   (circleNormalizedPolynomial p β a).natDegree = p.natDegree := by
 rw [circleNormalizedPolynomial, natDegree_sub_C,
   bk p _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))]
theorem circleNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
   (circleNormalizedPolynomial p β a).Monic := by
 have eC := bk p (a : ℂ)⁻¹ 0
   (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))
 change (ap p (a : ℂ)⁻¹ 0 - C (star β)).leadingCoeff = 1
 rw [leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt
   (natDegree_pos_iff_degree_pos.mp (by simpa only [eC] using hn)))]
 exact du p hp _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))
theorem gH (p : ℂ[X]) (hc : IsCentered p)
   (hn : 2 ≤ p.natDegree) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
   IsCentered (circleNormalizedPolynomial p β a) := by
 unfold IsCentered at hc ⊢
 rw [circleNormalizedPolynomial_natDegree p β a ha]
 simp only [circleNormalizedPolynomial, ap, map_zero, add_zero, coeff_sub,
   coeff_C_mul, comp_C_mul_X_coeff, hc, zero_mul, mul_zero, coeff_C,
   if_neg (by omega : p.natDegree - 1 ≠ 0), sub_zero]
theorem cz (p : ℂ[X]) (β : ℂ) (hβ : ‖β‖ < 1)
   (a : ℝ) (ha : 0 < a) (fJ : a ^ p.natDegree = 1 - ‖β‖ ^ 2) :
   lemniscate (circleNormalizedPolynomial p β a) =
     (fun z : ℂ => (a : ℂ) * z) '' (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
 have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
 have mQ : (a : ℂ) ^ p.natDegree = ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
   exact_mod_cast fJ
 ext z
 simp only [mem_lemniscate, circleNormalizedPolynomial_eval, mQ]
 constructor
 · intro hz
   refine ⟨(a : ℂ)⁻¹ * z, ?_, ?_⟩
   · exact (bm β _ hβ).mpr hz
   · simp only [← mul_assoc, mul_inv_cancel₀ hac, one_mul]
 · rintro ⟨w, hw, rfl⟩
   simpa only [← mul_assoc, inv_mul_cancel₀ hac, one_mul] using
     (bm β (p.eval w) hβ).mp hw
theorem circleNormalizedPolynomial_length (p : ℂ[X]) (β : ℂ) (hβ : ‖β‖ < 1)
   (a : ℝ) (ha : 0 < a) (fJ : a ^ p.natDegree = 1 - ‖β‖ ^ 2) :
   length (circleNormalizedPolynomial p β a) =
     ENNReal.ofReal a * μH[1] (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
 rw [length, cz p β hβ a ha fJ]
 have he : (fun z : ℂ => (a : ℂ) * z) ''
     (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) =
     (a : ℂ) • (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
   rfl
 rw [he, Measure.hausdorffMeasure_smul₀ zero_le_one (Complex.ofReal_ne_zero.mpr ha.ne')]
 simp only [NNReal.rpow_one, NNReal.smul_def, smul_eq_mul]
 congr 1
 apply NNReal.eq
 simp only [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
   Real.coe_toNNReal a ha.le]
theorem circleNormalizedPolynomial_critical (p : ℂ[X]) (β ζ : ℂ) (a : ℝ) (ha : a ≠ 0) :
   IsCriticalPoint (circleNormalizedPolynomial p β a) ζ ↔
     IsCriticalPoint p ((a : ℂ)⁻¹ * ζ) := by
 have he : IsCriticalPoint (circleNormalizedPolynomial p β a) ζ ↔
     IsCriticalPoint (ap p (a : ℂ)⁻¹ 0) ζ := by
   simp only [circleNormalizedPolynomial, IsCriticalPoint, derivative_sub,
     derivative_C, sub_zero]
 rw [he, cS p _ _ _
   (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha)), add_zero]
def aO (n : ℕ) (β : ℂ) : ℝ :=
 (1 - ‖β‖ ^ 2) ^ ((n : ℝ)⁻¹)
theorem dY (n : ℕ) (hn : 0 < n) (β : ℂ) (hβ : ‖β‖ < 1) :
   0 < aO n β /\
     aO n β ^ n = 1 - ‖β‖ ^ 2 := by
 have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
 exact ⟨Real.rpow_pos_of_pos ht _, Real.rpow_inv_natCast_pow ht.le hn.ne'⟩
theorem eA
   (p : ℂ[X]) (hn : 0 < p.natDegree) (β : ℂ) (hβ : ‖β‖ < 1)
   (hc : ∀ ζ, IsCriticalPoint p ζ -> p.eval ζ ∈ mobius β '' sphere (0 : ℂ) 1) :
   ∀ ζ, IsCriticalPoint
     (circleNormalizedPolynomial p β (aO p.natDegree β)) ζ ->
     ‖(circleNormalizedPolynomial p β (aO p.natDegree β)).eval ζ‖ = 1 := by
 obtain ⟨ha, lL⟩ := dY p.natDegree hn β hβ
 intro ζ hζ
 have hz := (circleNormalizedPolynomial_critical p β ζ _ ha.ne').mp hζ
 have H := (bm β _ hβ).mp (hc _ hz)
 rw [circleNormalizedPolynomial_eval]
 have mA : (aO p.natDegree β : ℂ) ^ p.natDegree =
     ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast lL
 rw [mA]
 exact H
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Pointwise
namespace EHP
theorem jC (p : ℂ[X]) (r : ℝ) (hr : 0 < r) :
   lemniscate (p.scaleRoots ((r : ℂ)⁻¹)) =
     (fun z : ℂ => (r : ℂ)⁻¹ * z) '' {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} := by
 have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
 have iz (w : ℂ) :
     ‖(p.scaleRoots ((r : ℂ)⁻¹)).eval ((r : ℂ)⁻¹ * w)‖ =
       (r ^ p.natDegree)⁻¹ * ‖p.eval w‖ := by
   rw [scaleRoots_eval_mul, norm_mul, norm_pow, norm_inv,
     Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, inv_pow]
 ext z
 constructor
 · intro hz
   refine ⟨(r : ℂ) * z, ?_, ?_⟩
   · have H := iz ((r : ℂ) * z)
     rw [← mul_assoc, inv_mul_cancel₀ hrc, one_mul, hz] at H
     exact ((inv_mul_eq_one₀ (pow_ne_zero p.natDegree hr.ne')).mp H.symm).symm
   · simp only [← mul_assoc, inv_mul_cancel₀ hrc, one_mul]
 · rintro ⟨w, hw, rfl⟩
   change ‖(p.scaleRoots ((r : ℂ)⁻¹)).eval ((r : ℂ)⁻¹ * w)‖ = 1
   rw [iz, hw, inv_mul_cancel₀ (pow_ne_zero p.natDegree hr.ne')]
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal
namespace EHP
def bs (g : ℂ -> ℂ) (t : ℝ) (z : ℂ) : ℂ :=
 (t : ℂ) * bu g (z / (t : ℂ))
theorem kl (g : ℂ -> ℂ) (t : ℝ) (ht : t ≠ 0) (z : ℂ) :
   bs g t z = z * g ((t : ℂ) / z) := by
 have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
 simp only [bs, bu, div_eq_mul_inv, mul_inv_rev, inv_inv]
 field_simp
theorem iP (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1)
   (g : ℂ -> ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
   (hg : ∀ t ∈ ball (0 : ℂ) 1, ai (am p) t (g t) = 1)
   (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
   bs g t '' sphere (0 : ℂ) 1 = lemniscate (p.scaleRoots (t : ℂ)) /\
   InjOn (bs g t) (sphere (0 : ℂ) 1) /\
   ContinuousOn (fun z => aH g ((t : ℂ) / z)) (sphere (0 : ℂ) 1) /\
   (∀ z ∈ sphere (0 : ℂ) 1,
     HasStrictDerivAt (bs g t) (aH g ((t : ℂ) / z)) z) /\
   (∀ z ∈ sphere (0 : ℂ) 1, aH g ((t : ℂ) / z) ≠ 0) := by
 have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
 have ci (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖z‖ = 1 := by
   simpa only [mem_sphere, dist_zero_right] using hz
 have ng (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : 1 < ‖z / (t : ℂ)‖ := by
   simp only [norm_div, ci z hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, one_div]
   exact (one_lt_inv₀ ht).mpr ht1
 have hin (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : (t : ℂ) / z ∈ ball (0 : ℂ) 1 := by
   simpa only [mem_ball, dist_zero_right, norm_div, ci z hz, div_one,
     Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using ht1
 have hi := jG p hp hn hcv g hg0 hga hg
 have hd (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) :
     HasDerivAt (bs g t) (aH g ((t : ℂ) / z)) z := by
   have H := ((eP g hga (z / (t : ℂ)) (ng z hz)).comp z
     ((hasDerivAt_id z).div_const (t : ℂ))).const_mul (t : ℂ)
   convert! H using 1
   simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
   field_simp
 have ha (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : AnalyticAt ℂ (bs g t) z := by
   exact analyticAt_const.mul ((iu g _ (ng z hz) hga).comp
     (f := fun z : ℂ => z / (t : ℂ)) analyticAt_id.div_const)
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 · have mO := jC p t⁻¹ (inv_pos.mpr ht)
   simp only [Complex.ofReal_inv, inv_inv] at mO
   rw [mO, ju p hn _ hi (dc p g hg)
     t⁻¹ ((one_lt_inv₀ ht).mpr ht1)]
   have hs : (fun z : ℂ => z / (t : ℂ)) '' sphere (0 : ℂ) 1 = sphere 0 t⁻¹ := by
     simpa only [Complex.ofReal_inv, div_eq_mul_inv, mul_comm] using
       kS t⁻¹ (inv_pos.mpr ht)
   rw [← hs, image_image, image_image]
   rfl
 · intro z hz w hw he
   have H := hi (ng z hz) (ng w hw) (mul_left_cancel₀ htc he)
   exact (div_left_inj' htc).mp H
 · intro z hz
   have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [ci z hz]; norm_num)
   exact ((gh g hga _ (hin z hz)).comp
     (f := fun z : ℂ => (t : ℂ) / z) (analyticAt_const.div analyticAt_id hz0)).continuousAt.continuousWithinAt
 · intro z hz
   rw [← (hd z hz).deriv]
   exact (ha z hz).hasStrictDerivAt
 · intro z hz
   exact gE p hn g hg0 hga hg _ (hin z hz)
end EHP
end
section
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHP
def aB (B : ℂ[X]) (g H : ℂ -> ℂ) (t : ℂ) : ℂ :=
 ai (am B) t (g t) * H t
theorem gW (B : ℂ[X]) (g H : ℂ -> ℂ)
   (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
   (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) :
   AnalyticOnNhd ℂ (aB B g H) (ball (0 : ℂ) 1) := by
 intro z hz
 exact (bp (am B) id g z analyticAt_id
   (hg z hz)).mul (hH z hz)
theorem iY (B : ℂ[X]) (g H : ℂ -> ℂ)
   (hg : g 0 = 1) (hH : H 0 = 1) :
   aB B g H 0 = B.leadingCoeff := by
 simp [aB, bQ, scaleRoots_zero, hg, hH]
theorem gl (B : ℂ[X]) (g H : ℂ -> ℂ)
   (hH : ∀ s ∈ ball (0 : ℂ) 1, H s ^ 2 = aH g s)
   (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) :
   ‖aB B g H ((t : ℂ) / z)‖ ^ 2 =
     ‖aH g ((t : ℂ) / z)‖ * ‖(B.scaleRoots (t : ℂ)).eval (bs g t z)‖ ^ 2 := by
 have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
 have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hz1]; norm_num)
 have hin : (t : ℂ) / z ∈ ball (0 : ℂ) 1 := by
   simpa only [mem_ball, dist_zero_right, norm_div, hz1, div_one,
     Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using ht1
 have he : (B.scaleRoots (t : ℂ)).eval (bs g t z) =
     z ^ B.natDegree * ai (am B) ((t : ℂ) / z) (g ((t : ℂ) / z)) := by
   rw [kl g t ht.ne', ← bQ]
   have hm : z * ((t : ℂ) / z) = t := by field_simp
   conv_lhs => arg 2; rw [← hm]
   exact eF B z ((t : ℂ) / z) (g ((t : ℂ) / z))
 have hs : ‖H ((t : ℂ) / z)‖ ^ 2 = ‖aH g ((t : ℂ) / z)‖ := by
   rw [← norm_pow, hH _ hin]
 rw [he]
 simp only [aB, norm_mul, norm_pow, hz1, one_pow, one_mul, mul_pow, hs]
 ring
end EHP
end
section
open Set MeasureTheory
open scoped ENNReal NNReal Classical
namespace EHP
theorem iM (f df : ℂ -> ℂ) (S : Set ℂ)
   (hS : IsCompact S) (bY : μH[1] S < ⊤) (bM : InjOn f S)
   (md : ContinuousOn df S)
   (bb : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
   (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ -> ℝ≥0∞) (hg : Measurable g) :
   ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
     ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
 have hf : ContinuousOn f S := fun z hz =>
   (bb z hz).hasDerivAt.continuousAt.continuousWithinAt
 let F := S.piecewise f (fun _ => 0)
 have hFm : Measurable F := hf.measurable_piecewise continuous_const.continuousOn hS.measurableSet
 have hF (z : ℂ) (hz : z ∈ S) : F z = f z := piecewise_eq_of_mem _ _ _ hz
 have hFc : ContinuousOn F S := hf.congr hF
 have hFi : InjOn F S := by
   intro z hz w hw he
   exact bM hz hw (by simpa only [hF z hz, hF w hw] using he)
 have him : F '' S = f '' S := image_congr hF
 have hμ : bh F S = bh f S := by
   unfold bh
   congr 2
   funext z
   exact hF z z.property
 rw [← him, ← it F S hS hFc hFi hFm, lintegral_map hg hFm,
   hμ, cc f df S hS bY bM bb hdf]
 have mt : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
     ((μH[1] : Measure ℂ).restrict S) := md.enorm.aemeasurable hS.measurableSet
 refine (lintegral_withDensity_eq_lintegral_mul₀ mt ((hg.comp hFm).aemeasurable)).trans ?_
 apply setLIntegral_congr_fun hS.measurableSet
 intro z hz
 dsimp only [Pi.mul_apply, Function.comp_def]
 rw [hF z hz]
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal
namespace EHP
theorem gj (f df : ℂ -> ℂ) (B : ℂ[X])
   (bM : InjOn f (sphere (0 : ℂ) 1))
   (md : ContinuousOn df (sphere (0 : ℂ) 1))
   (bb : ∀ z ∈ sphere (0 : ℂ) 1, HasStrictDerivAt f (df z) z)
   (hdf : ∀ z ∈ sphere (0 : ℂ) 1, df z ≠ 0) :
   (∫⁻ w in f '' sphere (0 : ℂ) 1, ENNReal.ofReal (‖B.eval w‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
     ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖df z‖ * ‖B.eval (f z)‖ ^ 2) 0 1) := by
 have hf : ContinuousOn f (sphere (0 : ℂ) 1) := fun z hz =>
   (bb z hz).hasDerivAt.continuousAt.continuousWithinAt
 have hw : ContinuousOn (fun z => df z * (B.eval (f z)) ^ 2) (sphere (0 : ℂ) 1) :=
   md.mul ((B.continuous.comp_continuousOn hf).pow 2)
 rw [iM f df (sphere (0 : ℂ) 1) (isCompact_sphere 0 1)
   (by rw [fF]; exact ENNReal.ofReal_lt_top)
   bM md bb hdf _ (by fun_prop)]
 have he : (∫⁻ z in sphere (0 : ℂ) 1,
     (‖df z‖₊ : ℝ≥0∞) * ENNReal.ofReal (‖B.eval (f z)‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
     ∫⁻ z in sphere (0 : ℂ) 1, ENNReal.ofReal ‖df z * (B.eval (f z)) ^ 2‖ ∂(μH[1] : Measure ℂ) := by
   apply lintegral_congr
   intro z
   rw [norm_mul, norm_pow, ENNReal.ofReal_mul (norm_nonneg _)]
   congr 1
   exact ENNReal.ofReal_coe_nnreal.symm
 rw [he, gn _ hw]
 congr 2
 apply Real.circleAverage_congr_sphere
 intro z _
 simp only [norm_mul, norm_pow]
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal Classical
namespace EHP
theorem dN (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) (U : Set ℂ) (θ h : ℝ) :
   ab (U ∩ lemniscate p) θ h =
     (((aI p (exp ((θ : ℂ) * I)) h).roots.toFinset.filter
       (fun x : ℝ => exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I) ∈ U)).card : ℝ≥0∞) := by
 let u := exp ((θ : ℂ) * I)
 let g : ℝ -> ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
 let T := (aI p u h).roots.toFinset.filter (fun x => g x ∈ U)
 have hq0 := gu p hp hn u (norm_exp_ofReal_mul_I θ) h
 have iw (x : ℝ) : x ∈ (aI p u h).roots.toFinset ↔ ‖p.eval (g x)‖ = 1 := by
   simp only [Multiset.mem_toFinset, mem_roots hq0, IsRoot, fk]
   have H := norm_nonneg (p.eval (g x))
   change ‖p.eval (g x)‖ ^ 2 - 1 = 0 ↔ ‖p.eval (g x)‖ = 1
   constructor <;> intro he <;> nlinarith
 have kr (x : ℝ) : x ∈ T ↔ g x ∈ U ∩ lemniscate p := by
   simp only [T, Finset.mem_filter, iw, mem_inter_iff, mem_lemniscate, and_comm]
 have hgi : Function.Injective g := by
   intro x y hxy
   exact ofReal_injective (add_right_cancel (mul_left_cancel₀ (exp_ne_zero _) hxy))
 have heq : {z | z ∈ U ∩ lemniscate p /\ ak θ z = h} = g '' (T : Set ℝ) := by
   ext z
   constructor
   · rintro ⟨hz, lD⟩
     obtain ⟨x, hx⟩ := dT θ h z lD
     refine ⟨x, (kr x).mpr ?_, hx⟩
     simpa only [g, u, hx] using hz
   · rintro ⟨x, hx, rfl⟩
     exact ⟨(kr x).mp hx, cG θ h x⟩
 unfold ab
 rw [heq, hgi.encard_image, ← (Finset.finite_toSet T).cast_ncard_eq]
 simp only [ncard_coe_finset]
 norm_cast
theorem eS
   (P : ℕ -> ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (U : Set ℂ) (hU : IsOpen U) (θ : ℝ) :
   ∀ᵐ h : ℝ, ∀ᶠ k in atTop,
     ab (U ∩ lemniscate p) θ h ≤
       ab (U ∩ lemniscate (P k)) θ h := by
 let u := exp ((θ : ℂ) * I)
 have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
 have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
 filter_upwards [dv p hn θ] with h hsimple
 let g : ℝ -> ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
 let V := g ⁻¹' U
 let S := (aI p u h).roots.toFinset.filter (fun x => x ∈ V)
 have hV : IsOpen V := hU.preimage (by dsimp [g]; fun_prop)
 have eC (k : ℕ) : (aI (P k) u h).natDegree ≤ 2 * p.natDegree := by
   simpa only [hd k] using (aN (P k) (hP k) (hnP k) u hu h).1
 have H := ed (fun k => aI (P k) u h)
   (aI p u h) (2 * p.natDegree) eC
   (aN p hp hn u hu h).1
   (fun j => eJ P p p.natDegree (fun k => (hd k).le) le_rfl hc u h j)
   S (fun x hx => by
     have he := isRoot_of_mem_roots (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
     exact ⟨he, hsimple x he⟩) V hV (fun x hx => (Finset.mem_filter.mp hx).2)
 filter_upwards [H] with k hk
 rw [dN p hp hn U,
   dN (P k) (hP k) (hnP k) U]
 exact_mod_cast hk
theorem jj
   (P : ℕ -> ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (U : Set ℂ) (hU : IsOpen U) :
   μH[1] (U ∩ lemniscate p) ≤ liminf (fun k => μH[1] (U ∩ lemniscate (P k))) atTop := by
 have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
 let J (q : ℂ[X]) (θ : ℝ) := ∫⁻ h : ℝ, ab (U ∩ lemniscate q) θ h
 have hS (q : ℂ[X]) : MeasurableSet (U ∩ lemniscate q) :=
   hU.measurableSet.inter (ba q).measurableSet
 have hJ (k : ℕ) : Measurable (J (P k)) :=
   (bl (P k) (hnP k) _ (hS (P k)) inter_subset_right).2
 have jV (θ : ℝ) : J p θ ≤ liminf (fun k => J (P k) θ) atTop := by
   apply le_trans ?_ (lintegral_liminf_le' (fun k =>
     (bl (P k) (hnP k) _ (hS (P k)) inter_subset_right).1 θ))
   apply lintegral_mono_ae
   filter_upwards [eS P p hp hn hP hd hc U hU θ]
     with h hh
   exact le_liminf_of_le (by isBoundedDefault) hh
 have H := (lintegral_mono (μ := volume.restrict (Icc (0 : ℝ) Real.pi)) jV).trans
   (lintegral_liminf_le hJ)
 have ms (k : ℕ) : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J (P k) θ) =
     2 * μH[1] (U ∩ lemniscate (P k)) :=
   cl (P k) (hnP k) _ (hS (P k)) inter_subset_right
 have mr : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J p θ) =
     2 * μH[1] (U ∩ lemniscate p) :=
   cl p hn _ (hS p) inter_subset_right
 simp_rw [ms, mr] at H
 rw [ENNReal.liminf_const_mul_of_ne_zero_of_ne_top
   (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at H
 have H' := mul_le_mul_of_nonneg_left H
   (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
 simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
   (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using H'
end EHP
end
section
open Polynomial MeasureTheory Set
open scoped ENNReal NNReal
namespace EHP
theorem lu (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
   0 < cT p w := by
 obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
 let ζ : p.eval ⁻¹' {w} := ⟨z, hz⟩
 have H : 0 < (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ := by
   exact ENNReal.inv_pos.mpr ENNReal.coe_ne_top
 change 0 < ∑' q : p.eval ⁻¹' {w}, (‖p.derivative.eval q.1‖₊ : ℝ≥0∞)⁻¹
 exact H.trans_le (ENNReal.le_tsum (f := fun q : p.eval ⁻¹' {w} =>
   (‖p.derivative.eval q.1‖₊ : ℝ≥0∞)⁻¹) ζ)
theorem mg (p : ℂ[X]) (hn : 0 < p.natDegree) : 0 < length p := by
 rw [je p hn,
   lintegral_pos_iff_support (kz p hn)]
 have H : Function.support (cT p) = univ := by
   ext w
   simp only [Function.mem_support, mem_univ, iff_true]
   exact (lu p hn w).ne'
 rw [H, Measure.restrict_apply_univ, fF]
 exact ENNReal.ofReal_pos.mpr (by positivity)
end EHP
end
section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical
namespace EHP
def bo (p : ℂ[X]) (hn : 0 < p.natDegree) : FiniteMeasure ℂ :=
 ⟨(μH[1] : Measure ℂ).restrict (lemniscate p), ⟨by
   simpa only [Measure.restrict_apply_univ, length] using iX p hn⟩⟩
theorem fG (p : ℂ[X]) (hn : 0 < p.natDegree) :
   ((bo p hn).mass : ℝ≥0∞) = length p := by
 rw [FiniteMeasure.ennreal_mass]
 exact Measure.restrict_apply_univ (lemniscate p)
theorem fl (p : ℂ[X]) (hn : 0 < p.natDegree) :
   bo p hn ≠ 0 := by
 intro he
 have h := fG p hn
 rw [he] at h
 simpa using (mg p hn).ne' h.symm
theorem fp (μ : FiniteMeasure ℂ) (hμ : μ ≠ 0) (U : Set ℂ) :
   (μ.normalize : Measure ℂ) U = ((μ : Measure ℂ) univ)⁻¹ * (μ : Measure ℂ) U := by
 rw [μ.toMeasure_normalize_eq_of_nonzero hμ]
 change (↑(μ.mass⁻¹) : ℝ≥0∞) * (μ : Measure ℂ) U = _
 rw [ENNReal.coe_inv (μ.mass_nonzero_iff.mpr hμ), FiniteMeasure.ennreal_mass]
theorem eN
   (P : ℕ -> ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
   Tendsto (fun k => bo (P k) (by rw [hd k]; exact hn)) atTop
     (𝓝 (bo p hn)) := by
 let μ := bo p hn
 let ν : ℕ -> FiniteMeasure ℂ := fun k => bo (P k) (by rw [hd k]; exact hn)
 have kW : Tendsto (fun k => ((ν k).mass : ℝ≥0∞)) atTop (𝓝 (μ.mass : ℝ≥0∞)) := by
   simp only [ν, μ, fG]
   exact dy P p hp hn hP hd hc
 have ni : Tendsto (fun k => (ν k).mass) atTop (𝓝 μ.mass) :=
   ENNReal.tendsto_coe.mp kW
 have ci : Tendsto (fun k => (ν k).normalize) atTop (𝓝 μ.normalize) := by
   apply tendsto_of_forall_isOpen_le_liminf_nat'
   intro U hU
   have kD : (μ : Measure ℂ) U ≤ liminf (fun k => (ν k : Measure ℂ) U) atTop := by
     simpa only [μ, ν, bo, FiniteMeasure.toMeasure,
       Measure.restrict_apply hU.measurableSet] using
       jj P p hp hn hP hd hc U hU
   have lo : Tendsto (fun k => ((ν k : Measure ℂ) univ)⁻¹) atTop
       (𝓝 ((μ : Measure ℂ) univ)⁻¹) := by
     simp only [← FiniteMeasure.ennreal_mass]
     exact tendsto_inv_iff.mpr kW
   rw [fp μ (fl p hn)]
   simp_rw [fp (ν _) (fl _ _)]
   calc
     ((μ : Measure ℂ) univ)⁻¹ * (μ : Measure ℂ) U
         ≤ ((μ : Measure ℂ) univ)⁻¹ * liminf (fun k => (ν k : Measure ℂ) U) atTop :=
           mul_le_mul_of_nonneg_left kD zero_le
     _ = liminf (fun k => ((ν k : Measure ℂ) univ)⁻¹) atTop *
         liminf (fun k => (ν k : Measure ℂ) U) atTop := by rw [lo.liminf_eq]
     _ ≤ liminf (fun k => ((ν k : Measure ℂ) univ)⁻¹ * (ν k : Measure ℂ) U) atTop :=
       ENNReal.le_liminf_mul
 exact FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass ci ni
end EHP
end
section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction
namespace EHP
theorem gX
   (P : ℕ -> ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (f : ℂ -> ℝ≥0) (hf : Continuous f) :
   Tendsto (fun k => ∫⁻ z in lemniscate (P k), (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ)) atTop
     (𝓝 (∫⁻ z in lemniscate p, (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ))) := by
 obtain ⟨R, hR, aC⟩ := cp P p p.natDegree hn hP hd hc
 let K := closedBall (0 : ℂ) R ∪ lemniscate p
 have hK : IsCompact K := (isCompact_closedBall 0 R).union (isCompact_lemniscate p hn)
 obtain ⟨C, hC⟩ := (hK.image hf).bddAbove
 let g : ℂ →ᵇ ℝ≥0 := ⟨⟨fun z => min (f z) C, hf.min continuous_const⟩,
   isBounded_range_iff.mp ((isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) C)).isBounded.subset (by
     rintro y ⟨z, rfl⟩
     exact ⟨zero_le, min_le_right _ _⟩))⟩
 have hg (z : ℂ) (hz : z ∈ K) : g z = f z :=
   min_eq_left (hC ⟨z, hz, rfl⟩)
 have mr : (∫⁻ z, (g z : ℝ≥0∞) ∂(bo p hn : Measure ℂ)) =
     ∫⁻ z in lemniscate p, (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
   apply setLIntegral_congr_fun (ba p).measurableSet
   intro z hz
   dsimp only
   rw [hg z (Or.inr hz)]
 have ms (k : ℕ) : (∫⁻ z, (g z : ℝ≥0∞)
     ∂(bo (P k) (by rw [hd k]; exact hn) : Measure ℂ)) =
     ∫⁻ z in lemniscate (P k), (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
   apply setLIntegral_congr_fun (ba (P k)).measurableSet
   intro z hz
   dsimp only
   rw [hg z (Or.inl (by simpa only [mem_closedBall, dist_zero_right] using aC k z hz))]
 have H := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp
   (eN P p hp hn hP hd hc) g
 simpa only [mr, ms] using H
theorem iN
   (P : ℕ -> ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (f : ℂ -> ℝ) (hf : Continuous f) :
   Tendsto (fun k => ∫⁻ z in lemniscate (P k), ENNReal.ofReal (f z) ∂(μH[1] : Measure ℂ)) atTop
     (𝓝 (∫⁻ z in lemniscate p, ENNReal.ofReal (f z) ∂(μH[1] : Measure ℂ))) := by
 exact gX P p hp hn hP hd hc
   (fun z => (f z).toNNReal) (continuous_real_toNNReal.comp hf)
end EHP
end
section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem jv (a b e : ℕ -> ℝ≥0∞) (L : ℝ≥0∞)
   (hb : Tendsto b atTop (𝓝 L)) (he : Tendsto e atTop (𝓝 0))
   (hab : ∀ k, a k ≤ b k + e k) (hba : ∀ k, b k ≤ a k + e k) :
   Tendsto a atTop (𝓝 L) := by
 refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
 · have h := liminf_le_liminf (f := atTop) (Filter.Eventually.of_forall hba)
   rw [hb.liminf_eq] at h
   exact h.trans_eq (ENNReal.liminf_add_of_right_tendsto_zero he a)
 · have h := limsup_le_limsup (f := atTop) (Filter.Eventually.of_forall hab)
   exact h.trans_eq ((ENNReal.limsup_add_of_right_tendsto_zero he b).trans hb.limsup_eq)
theorem fN {α : Type*} [MeasurableSpace α]
   (μ : ℕ -> Measure α) (f : ℕ -> α -> ℝ≥0∞) (g : α -> ℝ≥0∞)
   (L M : ℝ≥0∞) (e : ℕ -> ℝ≥0∞) (hM : M ≠ ⊤)
   (kW : Tendsto (fun k => μ k Set.univ) atTop (𝓝 M))
   (hg : Tendsto (fun k => ∫⁻ z, g z ∂μ k) atTop (𝓝 L))
   (he : Tendsto e atTop (𝓝 0))
   (hfg : ∀ k, ∀ᵐ z ∂μ k, f k z ≤ g z + e k)
   (hgf : ∀ k, ∀ᵐ z ∂μ k, g z ≤ f k z + e k) :
   Tendsto (fun k => ∫⁻ z, f k z ∂μ k) atTop (𝓝 L) := by
 have nk : Tendsto (fun k => e k * μ k Set.univ) atTop (𝓝 0) := by
   simpa only [zero_mul] using ENNReal.Tendsto.mul he (Or.inr hM) kW (Or.inr (by simp))
 apply jv _ _ _ L hg nk
 · intro k
   calc
     _ ≤ ∫⁻ z, g z + e k ∂μ k := lintegral_mono_ae (hfg k)
     _ = (∫⁻ z, g z ∂μ k) + e k * μ k Set.univ := by
       rw [lintegral_add_right _ measurable_const, lintegral_const]
 · intro k
   calc
     _ ≤ ∫⁻ z, f k z + e k ∂μ k := lintegral_mono_ae (hgf k)
     _ = (∫⁻ z, f k z ∂μ k) + e k * μ k Set.univ := by
       rw [lintegral_add_right _ measurable_const, lintegral_const]
end EHP
end
section
open Polynomial Filter Finset
open scoped Topology BigOperators
namespace EHP
def cC (B : ℂ[X]) (d : ℕ) (R : ℝ) : ℝ :=
 ∑ j ∈ range (d + 1), ‖B.coeff j‖ * R ^ j
theorem fQ (B : ℂ[X]) (d : ℕ) (R : ℝ) (hR : 0 ≤ R) :
   0 ≤ cC B d R := by
 apply sum_nonneg
 intro j _
 positivity
theorem eO (B : ℂ[X]) (d : ℕ) (hB : B.natDegree ≤ d)
   (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R) :
   ‖B.eval z‖ ≤ cC B d R := by
 rw [eval_eq_sum_range' (by omega : B.natDegree < d + 1) z]
 apply (norm_sum_le _ _).trans
 apply sum_le_sum
 intro j _
 rw [norm_mul, norm_pow]
 exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (norm_nonneg _)
theorem gm (A B : ℂ[X]) (d : ℕ)
   (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d)
   (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R) :
   ‖A.eval z - B.eval z‖ ≤ cC (A - B) d R := by
 rw [← eval_sub]
 exact eO (A - B) d
   ((natDegree_sub_le A B).trans (max_le hA hB)) R hR z hz
theorem kO (a b : ℂ) (C e : ℝ)
   (hC : 0 ≤ C) (he : 0 ≤ e) (hb : ‖b‖ ≤ C) (hab : ‖a - b‖ ≤ e) :
   |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ e * (2 * C + e) := by
 have lQ : |‖a‖ - ‖b‖| ≤ e := (abs_norm_sub_norm_le a b).trans hab
 have ha : ‖a‖ ≤ C + e := by
   have H := (abs_le.mp lQ).2
   linarith
 calc
   _ = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
     rw [← abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)), ← abs_mul]
     congr 1
     ring
   _ ≤ e * (2 * C + e) := mul_le_mul lQ (by linarith) (by positivity) he
theorem iF
   (B : ℕ -> ℂ[X]) (b : ℂ[X]) (d : ℕ) (R : ℝ)
   (hc : ∀ j, Tendsto (fun k => (B k).coeff j) atTop (𝓝 (b.coeff j))) :
   Tendsto (fun k => cC (B k - b) d R) atTop (𝓝 0) := by
 have H := tendsto_finsetSum (range (d + 1)) (fun j _ =>
   ((hc j).sub (tendsto_const_nhds (x := b.coeff j))).norm.mul_const (R ^ j))
 simpa only [cC, coeff_sub, sub_self, norm_zero, zero_mul,
   sum_const_zero] using H
end EHP
end
section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical
namespace EHP
theorem fx
   (P : ℕ -> ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
   (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
   (B : ℕ -> ℂ[X]) (b : ℂ[X]) (d : ℕ)
   (hB : ∀ k, (B k).natDegree ≤ d) (hb : b.natDegree ≤ d)
   (hBc : ∀ j, Tendsto (fun k => (B k).coeff j) atTop (𝓝 (b.coeff j))) :
   Tendsto (fun k => ∫⁻ z in lemniscate (P k), ENNReal.ofReal (‖(B k).eval z‖ ^ 2)
     ∂(μH[1] : Measure ℂ)) atTop
     (𝓝 (∫⁻ z in lemniscate p, ENNReal.ofReal (‖b.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ))) := by
 obtain ⟨R, hR, aC⟩ := cp P p p.natDegree hn hP hd hc
 let C := cC b d R
 let δ : ℕ -> ℝ := fun k => cC (B k - b) d R
 let e : ℕ -> ℝ := fun k => δ k * (2 * C + δ k)
 have hC : 0 ≤ C := fQ b d R hR.le
 have hδ (k : ℕ) : 0 ≤ δ k := fQ _ d R hR.le
 have he (k : ℕ) : 0 ≤ e k :=
   mul_nonneg (hδ k) (add_nonneg (mul_nonneg (by norm_num) hC) (hδ k))
 have hδlim : Tendsto δ atTop (𝓝 0) := iF B b d R hBc
 have oc : Tendsto e atTop (𝓝 0) := by
   simpa only [zero_mul] using hδlim.mul (tendsto_const_nhds.add hδlim)
 have nk (k : ℕ) (z : ℂ) (hz : z ∈ lemniscate (P k)) :
     |‖(B k).eval z‖ ^ 2 - ‖b.eval z‖ ^ 2| ≤ e k :=
   kO _ _ C (δ k) hC (hδ k)
     (eO b d hb R hR.le z (aC k z hz))
     (gm (B k) b d (hB k) hb R hR.le z (aC k z hz))
 apply fN
   (fun k => (μH[1] : Measure ℂ).restrict (lemniscate (P k)))
   (fun k z => ENNReal.ofReal (‖(B k).eval z‖ ^ 2))
   (fun z => ENNReal.ofReal (‖b.eval z‖ ^ 2)) _ (length p)
   (fun k => ENNReal.ofReal (e k)) (iX p hn).ne
 · simpa only [Measure.restrict_apply_univ, length] using
     dy P p hp hn hP hd hc
 · exact iN P p hp hn hP hd hc _ (by fun_prop)
 · simpa only [ENNReal.ofReal_zero, Function.comp_def] using ENNReal.continuous_ofReal.tendsto 0 |>.comp oc
 · intro k
   filter_upwards [ae_restrict_mem (ba (P k)).measurableSet] with z hz
   rw [← ENNReal.ofReal_add (sq_nonneg _) (he k)]
   exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (nk k z hz)).2])
 · intro k
   filter_upwards [ae_restrict_mem (ba (P k)).measurableSet] with z hz
   rw [← ENNReal.ofReal_add (sq_nonneg _) (he k)]
   exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (nk k z hz)).1])
theorem eL
   (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
   Continuous (fun t : ℂ => ∫⁻ z in lemniscate (p.scaleRoots t),
     ENNReal.ofReal (‖(B.scaleRoots t).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) := by
 apply continuous_iff_seqContinuous.mpr
 intro a t ht
 apply fx
   (fun k => p.scaleRoots (a k)) (p.scaleRoots t) ((monic_scaleRoots_iff t).mpr hp)
   (by simpa only [natDegree_scaleRoots] using hn)
   (fun k => (monic_scaleRoots_iff (a k)).mpr hp)
   (fun k => by simp only [natDegree_scaleRoots])
   (fun j => by simp only [coeff_scaleRoots]; exact tendsto_const_nhds.mul (ht.pow _))
   (fun k => B.scaleRoots (a k)) (B.scaleRoots t) B.natDegree
   (fun k => by simp only [natDegree_scaleRoots, le_refl]) (by simp only [natDegree_scaleRoots, le_refl])
 intro j
 simp only [coeff_scaleRoots]
 exact tendsto_const_nhds.mul (ht.pow _)
end EHP
end
section
open Filter Set
open scoped Topology BigOperators ENNReal
namespace EHP
theorem gF (a : ℕ -> ℝ) (ha : ∀ k, 0 ≤ a k)
   (L : ℝ -> ℝ≥0∞) (b : ℝ≥0∞) (gP : Tendsto L (𝓝[<] (1 : ℝ)) (𝓝 b))
   (heq : ∀ t : ℝ, 0 < t -> t < 1 ->
     L t = ∑' k : ℕ, ENNReal.ofReal (a k * t ^ (2 * k))) :
   b = ∑' k : ℕ, ENNReal.ofReal (a k) := by
 have lW : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 < t :=
   (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
 apply le_antisymm
 · apply le_of_tendsto gP
   filter_upwards [lW, self_mem_nhdsWithin] with t ht ht1
   rw [heq t ht ht1]
   apply ENNReal.tsum_le_tsum
   intro k
   apply ENNReal.ofReal_le_ofReal
   exact mul_le_of_le_one_right (ha k) (pow_le_one₀ ht.le (show t ≤ 1 from ht1.le))
 · rw [ENNReal.tsum_eq_iSup_sum]
   apply iSup_le
   intro S
   have hs : Tendsto (fun t : ℝ => ∑ k ∈ S, ENNReal.ofReal (a k * t ^ (2 * k)))
       (𝓝[<] (1 : ℝ)) (𝓝 (∑ k ∈ S, ENNReal.ofReal (a k))) := by
     have hc : Continuous (fun t : ℝ => ∑ k ∈ S, ENNReal.ofReal (a k * t ^ (2 * k))) :=
       continuous_finset_sum S (fun k _ =>
         ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow (2 * k))))
     simpa only [one_pow, mul_one] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
   apply le_of_tendsto_of_tendsto hs gP
   filter_upwards [lW, self_mem_nhdsWithin] with t ht ht1
   rw [heq t ht ht1]
   exact ENNReal.sum_le_tsum S
end EHP
end
section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real BigOperators
namespace EHP
theorem gk
   (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1)
   (g : ℂ -> ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
   (hg : ∀ t ∈ ball (0 : ℂ) 1, ai (am p) t (g t) = 1)
   (H : ℂ -> ℂ) (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = aH g t)
   (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
   (∫⁻ z in lemniscate (p.scaleRoots (t : ℂ)),
     ENNReal.ofReal (‖(B.scaleRoots (t : ℂ)).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
     ENNReal.ofReal (2 * Real.pi *
       Real.circleAverage (fun z => ‖aB B g H z‖ ^ 2) 0 t) := by
 obtain ⟨him, hi, hdc, hd, hne⟩ := iP p hp hn hcv g hg0 hga hg t ht ht1
 rw [← him, gj _ _ _ hi hdc hd hne]
 congr 1
 congr 1
 calc
   _ = Real.circleAverage (fun z => ‖aB B g H ((t : ℂ) / z)‖ ^ 2) 0 1 := by
     apply Real.circleAverage_congr_sphere
     intro z hz
     exact (gl B g H hH t ht ht1 z
       (by simpa only [abs_one] using hz)).symm
   _ = Real.circleAverage (fun z => ‖aB B g H ((t : ℂ) * z)‖ ^ 2) 0 1 := by
     simp only [div_eq_mul_inv]
     exact Real.circleAverage_zero_one_congr_inv
       (f := fun z => ‖aB B g H ((t : ℂ) * z)‖ ^ 2)
   _ = _ := by
     conv_rhs => rw [Real.circleAverage_eq_circleAverage_zero_one]
     simp only [add_zero]
theorem fL
   (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1)
   (g : ℂ -> ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
   (hg : ∀ t ∈ ball (0 : ℂ) 1, ai (am p) t (g t) = 1)
   (H : ℂ -> ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
   (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = aH g t)
   (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
   (∫⁻ z in lemniscate (p.scaleRoots (t : ℂ)),
     ENNReal.ofReal (‖(B.scaleRoots (t : ℂ)).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
     ∑' k : ℕ, ENNReal.ofReal
       ((2 * Real.pi * ‖iteratedDeriv k (aB B g H) 0 /
         (k.factorial : ℂ)‖ ^ 2) * t ^ (2 * k)) := by
 rw [gk p B hp hn hcv g hg0 hga hg H hH t ht ht1]
 have hs := (gM (aB B g H) t ht
   ((gW B g H hga hHa).mono (closedBall_subset_ball ht1))).mul_left
     (2 * Real.pi)
 have he : (∑' k : ℕ, ENNReal.ofReal
     (2 * Real.pi * (‖iteratedDeriv k (aB B g H) 0 /
       (k.factorial : ℂ)‖ ^ 2 * t ^ (2 * k)))) =
     ENNReal.ofReal (2 * Real.pi *
       Real.circleAverage (fun z => ‖aB B g H z‖ ^ 2) 0 t) := by
   rw [← hs.tsum_eq]
   exact (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable).symm
 simpa only [mul_assoc] using he.symm
theorem jN
   (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1)
   (g : ℂ -> ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
   (hg : ∀ t ∈ ball (0 : ℂ) 1, ai (am p) t (g t) = 1)
   (H : ℂ -> ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
   (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = aH g t) :
   (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
     ∑' k : ℕ, ENNReal.ofReal
       (2 * Real.pi * ‖iteratedDeriv k (aB B g H) 0 /
         (k.factorial : ℂ)‖ ^ 2) := by
 apply gF
   (fun k => 2 * Real.pi * ‖iteratedDeriv k (aB B g H) 0 /
     (k.factorial : ℂ)‖ ^ 2) (fun k => by positivity)
   (fun t : ℝ => ∫⁻ z in lemniscate (p.scaleRoots (t : ℂ)),
     ENNReal.ofReal (‖(B.scaleRoots (t : ℂ)).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) _
 · have hc := (eL p B hp hn).comp
     Complex.continuous_ofReal
   simpa only [Function.comp_def, Complex.ofReal_one, scaleRoots_one] using
     (hc.tendsto 1).mono_left nhdsWithin_le_nhds
 · exact fL p B hp hn hcv g hg0 hga hg H hHa hH
theorem fq
   (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1) :
   ENNReal.ofReal (2 * Real.pi * ‖B.leadingCoeff‖ ^ 2) ≤
     ∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ) := by
 obtain ⟨g, hg0, hga, hg⟩ := fU p hp hn hcv
 obtain ⟨H, hH0, hH1, hHa, hH⟩ := gs p hn g hg0 hga
   (fun t ht => (hg t ht).1)
 rw [jN p B hp hn hcv g hg0 hga (fun t ht => (hg t ht).1)
   H hHa (fun t ht => (hH t ht).1)]
 have h := ENNReal.le_tsum (f := fun k : ℕ => ENNReal.ofReal
   (2 * Real.pi * ‖iteratedDeriv k (aB B g H) 0 /
     (k.factorial : ℂ)‖ ^ 2)) 0
 simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
   iY B g H hg0 hH0] using h
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem jh (p : ℂ[X]) (hn : 0 < p.natDegree) :
   (deformationQuotient p).natDegree = p.natDegree + 1 := by
 have hpd : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
 have hl : p.derivative.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hpd
 rw [deformationQuotient, div_def, natDegree_C_mul (inv_ne_zero hl),
   natDegree_divByMonic _ (monic_mul_leadingCoeff_inv hpd),
   natDegree_mul_C (inv_ne_zero hl), natDegree_pow, natDegree_derivative]
 omega
theorem iE (p : ℂ[X]) (hp : p.Monic)
   (hn : 0 < p.natDegree) :
   (deformationQuotient p).leadingCoeff = (p.natDegree : ℂ)⁻¹ := by
 have hd : p.derivative.degree ≤ (p ^ 2).degree := by
   apply (degree_lt_degree ?_).le
   rw [natDegree_derivative, natDegree_pow]
   omega
 rw [deformationQuotient, leadingCoeff_div hd, leadingCoeff_pow, hp.leadingCoeff,
   leadingCoeff_derivative, hp.leadingCoeff, one_pow, one_mul, one_div]
end EHP
end
section
open Polynomial Set
namespace EHP
theorem jk (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
   AnalyticOnNhd ℂ
     (fun a : Fin n -> ℂ =>
       (G.comp (aa n a) / (aa n a).derivative).coeff j)
     univ := by
 have H := AnalyticOnNhd.eval_mvPolynomial ((aX n G).coeff j)
 convert H using 1
 all_goals try with_reducible_and_instances rfl
 funext a
 have he := congrArg (fun p : ℂ[X] => p.coeff j)
   (aY n hn G a)
 simpa only [coeff_map] using he.symm
theorem gT (n : ℕ) (hn : 0 < n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ) (hU : IsOpen U)
   (hF : ∀ t ∈ U, (F t).Monic /\ (F t).natDegree = n)
   (hFa : ∀ j, AnalyticOnNhd ℂ (fun t => (F t).coeff j) U) (j : ℕ) :
   AnalyticOnNhd ℂ (fun t => (deformationQuotient (F t)).coeff j) U := by
 let a : ℂ -> Fin n -> ℂ := fun t => Polynomial.toFn n (F t)
 have ha : AnalyticOnNhd ℂ a U := AnalyticOnNhd.pi (fun i => hFa i)
 have H := (jk n hn (X ^ 2) j).comp ha (mapsTo_univ _ _)
 apply AnalyticOnNhd.congr hU H
 intro t ht
 have he := monicFromCoefficients_toFn_of_degree (F t) n (hF t ht).1 (hF t ht).2
 change (((X ^ 2).comp (aa n (Polynomial.toFn n (F t)))) /
   (aa n (Polynomial.toFn n (F t))).derivative).coeff j = _
 simp only [he, pow_comp, X_comp, deformationQuotient]
theorem deformationQuotient_family_degree (n : ℕ) (hn : 0 < n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ)
   (hF : ∀ t ∈ U, (F t).Monic /\ (F t).natDegree = n) (t : ℂ) (ht : t ∈ U) :
   (deformationQuotient (F t)).natDegree = n + 1 := by
 rw [jh _ (by rw [(hF t ht).2]; exact hn), (hF t ht).2]
theorem deformationQuotient_family_top_coeff (n : ℕ) (hn : 0 < n)
   (F : ℂ -> ℂ[X]) (U : Set ℂ)
   (hF : ∀ t ∈ U, (F t).Monic /\ (F t).natDegree = n) (t : ℂ) (ht : t ∈ U) :
   (deformationQuotient (F t)).coeff (n + 1) = (n : ℂ)⁻¹ := by
 rw [← deformationQuotient_family_degree n hn F U hF t ht, coeff_natDegree,
   iE _ (hF t ht).1 (by rw [(hF t ht).2]; exact hn),
   (hF t ht).2]
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators
namespace EHP
theorem is {X : Type*} [MeasurableSpace X]
   (J : X -> ℂ -> ℂ) (R : ℝ) (hR : 0 < R)
   (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
   (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β)) (k : ℕ) :
   Measurable (fun x => iteratedDeriv k (J x) 0 / (k.factorial : ℂ)) := by
 let r := R / 2
 have hr : 0 < r := by dsimp [r]; positivity
 have hrR : r < R := by dsimp [r]; linarith
 have fE (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
   apply (closedBall_subset_ball hrR)
   exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
     (circleMap_mem_sphere' (0 : ℂ) r θ))
 have hnz (θ : ℝ) : circleMap 0 r θ ≠ 0 := by
   have H : ‖circleMap 0 r θ‖ = r := by
     simpa only [mem_sphere, dist_zero_right, abs_of_pos hr] using
       (circleMap_mem_sphere' (0 : ℂ) r θ)
   intro he
   rw [he, norm_zero] at H
   linarith
 let g : ℝ -> X -> ℂ := fun θ x => J x (circleMap 0 r θ) / circleMap 0 r θ ^ k
 have hg : Measurable (Function.uncurry g) := by
   apply measurable_uncurry_of_continuous_of_measurable
   · intro x
     exact ((ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) fE).div
       ((continuous_circleMap 0 r).pow k) (fun θ => pow_ne_zero k (hnz θ))
   · intro θ
     exact (hm _ (fE θ)).div_const _
 have nO : Measurable (fun x => Real.circleAverage (fun β => J x β / β ^ k) 0 r) := by
   simp only [Real.circleAverage, intervalIntegral.integral_of_le (le_of_lt Real.two_pi_pos)]
   have nU : StronglyMeasurable (Function.uncurry (fun x θ => g θ x)) := by
     exact (hg.comp measurable_swap).stronglyMeasurable
   exact nU.integral_prod_right.measurable.const_smul _
 have he (x : X) := gi (J x) r hr
   ((ha x).mono (closedBall_subset_ball hrR)) k
 convert nO using 1
 funext x
 exact (he x).symm
theorem gO {X : Type*} [MeasurableSpace X]
   (J : X -> ℂ -> ℂ) (R : ℝ) (hR : 0 < R)
   (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
   (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β)) (k : ℕ) :
   Measurable (fun x => iteratedDeriv k (J x) 0) := by
 have H := (is J R hR ha hm k).mul_const (k.factorial : ℂ)
 have ox : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
 simpa only [div_mul_cancel₀ _ ox] using H
theorem ir {X : Type*} [MeasurableSpace X]
   (J H : X -> ℂ -> ℂ) (R : ℝ) (hR : 0 < R)
   (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
   (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
   (hH : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
   (hH0 : ∀ x, H x 0 = 1)
   (fJ : ∀ x β, β ∈ ball (0 : ℂ) R -> H x β ^ 2 = J x β) (m : ℕ) :
   Measurable (fun x => iteratedDeriv m (H x) 0) := by
 have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
 induction m using Nat.strong_induction_on with
 | h m ih =>
   cases m with
   | zero => simpa only [iteratedDeriv_zero, hH0] using (measurable_const : Measurable (fun _ : X => (1 : ℂ)))
   | succ k =>
     have he (x : X) :
         iteratedDeriv (k + 1) (H x) 0 =
         (iteratedDeriv (k + 1) (J x) 0 -
           ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℂ) *
             iteratedDeriv (i + 1) (H x) 0 * iteratedDeriv (k + 1 - (i + 1)) (H x) 0) / 2 := by
       have heq : (H x * H x) =ᶠ[𝓝 (0 : ℂ)] J x := by
         filter_upwards [isOpen_ball.mem_nhds h0] with β hβ
         simpa only [Pi.mul_apply, ← pow_two] using fJ x β hβ
       have lN := iteratedDeriv_mul (n := k + 1)
         ((hH x 0 h0).contDiffAt) ((hH x 0 h0).contDiffAt)
       rw [heq.iteratedDeriv_eq (k + 1), Finset.sum_range_succ, Finset.sum_range_succ'] at lN
       simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, iteratedDeriv_zero,
         hH0, mul_one, one_mul, Nat.choose_zero_right, Nat.sub_zero] at lN
       apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
       linear_combination -lN
     have hm' : Measurable (fun x =>
         (iteratedDeriv (k + 1) (J x) 0 -
           ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℂ) *
             iteratedDeriv (i + 1) (H x) 0 * iteratedDeriv (k + 1 - (i + 1)) (H x) 0) / 2) := by
       apply Measurable.div_const
       apply (gO J R hR ha hm (k + 1)).sub
       apply Finset.measurable_sum
       intro i hi
       have hi' : i < k := Finset.mem_range.mp hi
       exact ((ih (i + 1) (by omega)).const_mul _).mul (ih (k + 1 - (i + 1)) (by omega))
     convert hm' using 1
     funext x
     exact he x
end EHP
end
section
open Polynomial Set Filter
open scoped Topology
namespace EHP
def bt (N : ℕ) (P : ℂ -> ℂ[X]) (t : ℂ) : ℂ[X] :=
 ∑ j ∈ Finset.range (N + 1), monomial j (deriv (fun u => (P u).coeff j) t)
theorem fD (N : ℕ) (P : ℂ -> ℂ[X]) (t : ℂ) (j : ℕ) :
   (bt N P t).coeff j =
     if j ≤ N then deriv (fun u => (P u).coeff j) t else 0 := by
 classical
 simp [bt, coeff_sum, coeff_monomial, Nat.lt_succ_iff]
theorem dz (N : ℕ) (P : ℂ -> ℂ[X]) (t : ℂ) :
   (bt N P t).natDegree ≤ N := by
 apply natDegree_sum_le_of_forall_le
 intro j hj
 exact (natDegree_monomial_le _).trans (by simpa only [Finset.mem_range,
   Nat.lt_succ_iff] using hj)
theorem iU (N : ℕ) (P : ℂ -> ℂ[X]) (U : Set ℂ)
   (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
   AnalyticOnNhd ℂ (fun t => (bt N P t).coeff j) U := by
 simp only [fD]
 split_ifs
 · exact (hP j).deriv
 · exact analyticOnNhd_const
theorem io (N : ℕ) (P : ℂ -> ℂ[X])
   (U : Set ℂ) (hU : IsOpen U)
   (eC : ∀ t ∈ U, (P t).natDegree ≤ N)
   (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
   (t : ℂ) (ht : t ∈ U) (j : ℕ) :
   HasDerivAt (fun u => (P u).coeff j) (bt N P t |>.coeff j) t := by
 rw [fD]
 split_ifs with hj
 · exact (hP j t ht).differentiableAt.hasDerivAt
 · apply (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
   filter_upwards [hU.mem_nhds ht] with u hu
   exact coeff_eq_zero_of_natDegree_lt ((eC u hu).trans_lt (by omega))
theorem fW (N : ℕ) (P : ℂ -> ℂ[X])
   (U : Set ℂ) (hU : IsOpen U)
   (eC : ∀ t ∈ U, (P t).natDegree ≤ N)
   (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
   (φ : ℂ -> ℂ) (φ' t : ℂ) (ht : t ∈ U) (hφ : HasDerivAt φ φ' t) :
   HasDerivAt (fun u => (P u).eval (φ u))
     ((bt N P t).eval (φ t) +
       (P t).derivative.eval (φ t) * φ') t := by
 apply bc P (bt N P t)
   φ φ' t (N + 1)
 · filter_upwards [hU.mem_nhds ht] with u hu
   exact Nat.lt_succ_of_le (eC u hu)
 · exact Nat.lt_succ_of_le (dz N P t)
 · intro j _
   exact io N P U hU eC hP t ht j
 · exact hφ
end EHP
end
section
open Polynomial Set
namespace EHP
def cg (Q P : ℂ[X]) : ℂ[X] :=
 Q * P.derivative + C (1 / 2 : ℂ) * Q.derivative * P
theorem jb (Q P : ℂ[X]) (n m : ℕ)
   (hQ : Q.natDegree ≤ n + 1) (hP : P.natDegree ≤ m) :
   (cg Q P).natDegree ≤ n + m := by
 have hQ' : Q.derivative.natDegree ≤ n := by
   have H := natDegree_derivative_le Q
   omega
 apply natDegree_add_le_of_degree_le
 · by_cases hm : m = 0
   · subst m
     rw [eq_C_of_natDegree_le_zero hP, derivative_C, mul_zero, natDegree_zero]
     omega
   · have H := natDegree_mul_le (p := Q) (q := P.derivative)
     have H' := natDegree_derivative_le P
     omega
 · exact (natDegree_mul_le (p := C (1 / 2 : ℂ) * Q.derivative) (q := P)).trans
     (by simpa only [natDegree_C_mul (by norm_num : (1 / 2 : ℂ) ≠ 0)] using
       Nat.add_le_add hQ' hP)
theorem ka (Q P : ℂ[X]) (n m : ℕ)
   (hQ : Q.natDegree ≤ n + 1) (hP : P.natDegree ≤ m) :
   (cg Q P).coeff (n + m) =
     Q.coeff (n + 1) * P.coeff m * ((m : ℂ) + ((n : ℂ) + 1) / 2) := by
 have nG : (Q * P.derivative).coeff (n + m) =
     Q.coeff (n + 1) * (P.coeff m * (m : ℂ)) := by
   by_cases hm : m = 0
   · subst m
     rw [eq_C_of_natDegree_le_zero hP, derivative_C]
     simp
   · have hPd : P.derivative.natDegree ≤ m - 1 :=
       (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
     rw [show n + m = (n + 1) + (m - 1) by omega,
       coeff_mul_add_eq_of_natDegree_le hQ hPd, coeff_derivative,
       Nat.sub_add_cancel (by omega : 1 ≤ m)]
     have nD : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
       exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
     rw [nD]
 have hQ' : Q.derivative.natDegree ≤ n := by
   have H := natDegree_derivative_le Q
   omega
 rw [cg, coeff_add, nG, mul_assoc, coeff_C_mul,
   coeff_mul_add_eq_of_natDegree_le hQ' hP, coeff_derivative]
 push_cast
 ring
theorem fn (P Q : ℂ -> ℂ[X]) (U : Set ℂ)
   (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
   (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U) (j : ℕ) :
   AnalyticOnNhd ℂ (fun t => (P t * Q t).coeff j) U := by
 simp only [coeff_mul]
 exact Finset.analyticOnNhd_fun_sum _ (fun k _ => (hP k.1).mul (hQ k.2))
theorem eh (P : ℂ -> ℂ[X]) (U : Set ℂ)
   (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
   AnalyticOnNhd ℂ (fun t => (P t).derivative.coeff j) U := by
 simp only [coeff_derivative]
 exact (hP (j + 1)).mul analyticOnNhd_const
theorem jm (Q P : ℂ -> ℂ[X]) (U : Set ℂ)
   (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
   (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
   AnalyticOnNhd ℂ (fun t => (cg (Q t) (P t)).coeff j) U := by
 have hPd := eh P U hP
 have hQd := eh Q U hQ
 simp only [cg, coeff_add, mul_assoc, coeff_C_mul]
 exact (fn Q (fun t => (P t).derivative) U hQ hPd j).add
   (analyticOnNhd_const.mul
     (fn (fun t => (Q t).derivative) P U hQd hP j))
def aR (n : ℕ) (Q : ℂ -> ℂ[X]) : ℕ -> ℂ -> ℂ[X]
 | 0, _ => 1
 | k + 1, t => bt (n * k) (aR n Q k) t +
     cg (Q t) (aR n Q k t)
theorem fa (n : ℕ) (Q : ℂ -> ℂ[X]) (U : Set ℂ)
   (hQ : ∀ t ∈ U, (Q t).natDegree ≤ n + 1) (k : ℕ) (t : ℂ) (ht : t ∈ U) :
   (aR n Q k t).natDegree ≤ n * k := by
 induction k with
 | zero => simp [aR]
 | succ k ih =>
   apply natDegree_add_le_of_degree_le
   · exact (dz (n * k) _ t).trans
       (by simp only [Nat.mul_succ]; omega)
   · simpa only [Nat.mul_succ, Nat.add_comm] using
       jb (Q t) (aR n Q k t) n (n * k) (hQ t ht) ih
theorem kH (n : ℕ) (Q : ℂ -> ℂ[X]) (U : Set ℂ)
   (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U) (k j : ℕ) :
   AnalyticOnNhd ℂ (fun t => (aR n Q k t).coeff j) U := by
 induction k generalizing j with
 | zero => exact analyticOnNhd_const
 | succ k ih =>
   simp only [aR, coeff_add]
   exact (iU (n * k) _ U ih j).add
     (jm Q (aR n Q k) U hQ ih j)
theorem kw (n : ℕ) (hn : 0 < n) (Q : ℂ -> ℂ[X]) (U : Set ℂ)
   (hQ : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
   (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹)
   (k : ℕ) (t : ℂ) (ht : t ∈ U) :
   (aR n Q k t).coeff (n * k) =
     (ascPochhammer ℂ k).eval (((n : ℂ) + 1) / (2 * n)) := by
 induction k with
 | zero => simp [aR]
 | succ k ih =>
   have hd : (aR n Q k t).natDegree ≤ n * k :=
     fa n Q U hQ k t ht
   rw [aR, coeff_add,
     coeff_eq_zero_of_natDegree_lt
       ((dz (n * k) _ t).trans_lt
         (by nlinarith : n * k < n * (k + 1))), zero_add,
     show n * (k + 1) = n + n * k by ring,
     ka _ _ n (n * k) (hQ t ht) hd,
     hlead t ht, ih, ascPochhammer_succ_eval]
   have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
   push_cast
   field_simp
   <;> ring
end EHP
end
section
open Polynomial Set Filter
open scoped Topology
namespace EHP
theorem jB (n : ℕ) (Q : ℂ -> ℂ[X]) (U : Set ℂ)
   (hU : IsOpen U) (eC : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
   (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
   (φ H : ℂ -> ℂ)
   (hφ : ∀ t ∈ U, HasDerivAt φ ((Q t).eval (φ t)) t)
   (hH : ∀ t ∈ U, HasDerivAt H ((Q t).derivative.eval (φ t) / 2 * H t) t)
   (k : ℕ) (t : ℂ) (ht : t ∈ U) :
   iteratedDeriv k H t = (aR n Q k t).eval (φ t) * H t := by
 induction k generalizing t with
 | zero => simp [aR]
 | succ k ih =>
   have he : iteratedDeriv k H =ᶠ[𝓝 t]
       fun u => (aR n Q k u).eval (φ u) * H u := by
     filter_upwards [hU.mem_nhds ht] with u hu
     exact ih u hu
   have hp := fW (n * k) (aR n Q k)
     U hU (fa n Q U eC k)
     (kH n Q U hQ k) φ ((Q t).eval (φ t)) t ht (hφ t ht)
   rw [iteratedDeriv_succ, he.deriv_eq]
   exact (hp.mul (hH t ht)).deriv.trans (by
     simp only [aR, cg, eval_add, eval_mul, Polynomial.eval_C]
     ring)
def sourceSqrtCoefficient (n : ℕ) (Q : ℂ -> ℂ[X]) (k : ℕ) : ℂ[X] :=
 C ((k.factorial : ℂ)⁻¹) * aR n Q k 0
theorem jQ (n : ℕ) (Q : ℂ -> ℂ[X]) (U : Set ℂ)
   (hU : IsOpen U) (h0 : 0 ∈ U) (eC : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
   (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
   (φ H : ℂ -> ℂ) (z : ℂ) (hφ0 : φ 0 = z) (hH0 : H 0 = 1)
   (hφ : ∀ t ∈ U, HasDerivAt φ ((Q t).eval (φ t)) t)
   (hH : ∀ t ∈ U, HasDerivAt H ((Q t).derivative.eval (φ t) / 2 * H t) t)
   (k : ℕ) :
   iteratedDeriv k H 0 / (k.factorial : ℂ) = (sourceSqrtCoefficient n Q k).eval z := by
 rw [jB n Q U hU eC hQ φ H hφ hH k 0 h0, hφ0, hH0, mul_one]
 simp only [sourceSqrtCoefficient, eval_mul, Polynomial.eval_C, div_eq_mul_inv, mul_comm]
theorem jx (k : ℕ) (a : ℝ) :
   (ascPochhammer ℂ k).eval (a : ℂ) = Complex.ofReal ((ascPochhammer ℝ k).eval a) := by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
   push_cast
   rfl
def aT (n k : ℕ) : ℝ :=
 (ascPochhammer ℝ k).eval (((n : ℝ) + 1) / (2 * n)) / (k.factorial : ℝ)
theorem fR (n k : ℕ) (hn : 0 < n) :
   0 < aT n k := by
 unfold aT
 exact div_pos (ascPochhammer_pos k _ (by positivity)) (by positivity)
theorem eW (n : ℕ) (hn : 0 < n)
   (Q : ℂ -> ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
   (eC : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
   (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
   (sourceSqrtCoefficient n Q k).coeff (n * k) = (aT n k : ℂ) := by
 rw [sourceSqrtCoefficient, coeff_C_mul, kw n hn Q U eC hlead k 0 h0]
 have ha : ((n : ℂ) + 1) / (2 * n) = ((((n : ℝ) + 1) / (2 * n) : ℝ) : ℂ) := by
   push_cast
   rfl
 rw [ha, jx]
 unfold aT
 push_cast
 ring
theorem sourceSqrtCoefficient_natDegree (n : ℕ) (hn : 0 < n)
   (Q : ℂ -> ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
   (eC : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
   (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
   (sourceSqrtCoefficient n Q k).natDegree = n * k := by
 apply natDegree_eq_of_le_of_coeff_ne_zero
 · exact (natDegree_C_mul_le _ _).trans (fa n Q U eC k 0 h0)
 · rw [eW n hn Q U h0 eC hlead k]
   exact Complex.ofReal_ne_zero.mpr (fR n k hn).ne'
theorem sourceSqrtCoefficient_leadingCoeff (n : ℕ) (hn : 0 < n)
   (Q : ℂ -> ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
   (eC : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
   (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
   (sourceSqrtCoefficient n Q k).leadingCoeff = (aT n k : ℂ) := by
 rw [← coeff_natDegree, sourceSqrtCoefficient_natDegree n hn Q U h0 eC hlead k]
 exact eW n hn Q U h0 eC hlead k
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem kG (J H A : ℂ -> ℂ) (U : Set ℂ) (hU : IsOpen U)
   (hHa : AnalyticOnNhd ℂ H U) (fJ : ∀ t ∈ U, H t ^ 2 = J t)
   (hne : ∀ t ∈ U, H t ≠ 0)
   (hJ : ∀ t ∈ U, HasDerivAt J (A t * J t) t) (t : ℂ) (ht : t ∈ U) :
   HasDerivAt H (A t / 2 * H t) t := by
 have hD := (hHa t ht).differentiableAt.hasDerivAt
 have he : (fun u => H u ^ 2) =ᶠ[𝓝 t] J := by
   filter_upwards [hU.mem_nhds ht] with u hu
   exact fJ u hu
 have hid := ((hD.pow 2).congr_of_eventuallyEq he.symm).unique (hJ t ht)
 rw [← fJ t ht] at hid
 simp only [Nat.cast_ofNat, pow_one] at hid
 have aQ : deriv H t = A t / 2 * H t := by
   apply mul_left_cancel₀ (hne t ht)
   linear_combination (1 / 2 : ℂ) * hid
 rwa [aQ] at hD
theorem source_square_root_coefficient (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (han : ∀ β ∈ ball (0 : ℂ) R,
     AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1)
   (H : ℂ -> ℂ) (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) R))
   (fJ : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = deriv (Φ β) z) (k : ℕ) :
   iteratedDeriv k H 0 / (k.factorial : ℂ) =
     (sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z := by
 have hn0 : 0 < n := by omega
 have hFa (j : ℕ) : AnalyticOnNhd ℂ (fun t => (F t).coeff j) (ball (0 : ℂ) R) :=
   (show DifferentiableOn ℂ (fun t => (F t).coeff j) (ball (0 : ℂ) R) from
     fun t ht => (aQ j t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
 have hQa := gT n hn0 F _ isOpen_ball hF hFa
 have hQd (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
     (deformationQuotient (F t)).natDegree ≤ n + 1 :=
   (deformationQuotient_family_degree n hn0 F _ hF t ht).le
 have oD (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : H t ≠ 0 := by
   intro he
   have oi := dn n hn F R hR Φ
     hF aQ hΦ0 hΦ cB han t z ht hz
   rw [← fJ t ht, he, zero_pow (by norm_num : 2 ≠ 0)] at oi
   exact oi rfl
 have hHd := kG (fun t => deriv (Φ t) z) H
   (fun t => (deformationQuotient (F t)).derivative.eval (Φ t z)) _
   isOpen_ball hHa fJ oD
   (fun t ht => ep n hn F R Φ hF aQ hΦ cB han t z ht hz)
 exact jQ n (fun β => deformationQuotient (F β)) _ isOpen_ball
   (mem_ball_self hR) hQd hQa (fun t => Φ t z) H z (hΦ0 z hz) hH0
   (hΦ z hz) hHd k
end EHP
end
section
open Polynomial MeasureTheory Set
open scoped ENNReal
namespace EHP
theorem gZ (p B : ℂ[X]) (hn : 0 < p.natDegree) :
   (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) < ∞ := by
 obtain ⟨C, hC⟩ := ((isCompact_lemniscate p hn).image (B.continuous.norm.pow 2)).bddAbove
 have hle : (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) ≤
     ∫⁻ _ in lemniscate p, ENNReal.ofReal C ∂(μH[1] : Measure ℂ) := by
   apply lintegral_mono_ae
   filter_upwards [ae_restrict_mem (ba p).measurableSet] with z hz
   exact ENNReal.ofReal_le_ofReal (hC ⟨z, hz, rfl⟩)
 apply hle.trans_lt
 rw [setLIntegral_const]
 exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (iX p hn)
end EHP
end
section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal
namespace EHP
theorem jn (p : ℂ[X]) (hp : p.Monic) (hnp : 0 < p.natDegree)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1)
   (n : ℕ) (hn : 0 < n) (Q : ℂ -> ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
   (eC : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
   (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
   ENNReal.ofReal (2 * Real.pi * aT n k ^ 2) ≤
     ∫⁻ z in lemniscate p, ENNReal.ofReal
       (‖(sourceSqrtCoefficient n Q k).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ) := by
 have H := fq p (sourceSqrtCoefficient n Q k)
   hp hnp hcv
 rwa [sourceSqrtCoefficient_leadingCoeff n hn Q U h0 eC hlead k,
   Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fR n k hn)] at H
def fb (p : ℂ[X]) (n : ℕ) (Q : ℂ -> ℂ[X]) (k : ℕ) : ℝ :=
 (∫⁻ z in lemniscate p, ENNReal.ofReal
   (‖(sourceSqrtCoefficient n Q k).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)).toReal -
     2 * Real.pi * aT n k ^ 2
theorem sourceCoefficientExcess_nonneg (p : ℂ[X]) (hp : p.Monic) (hnp : 0 < p.natDegree)
   (hcv : ∀ ζ, IsCriticalPoint p ζ -> ‖p.eval ζ‖ ≤ 1)
   (n : ℕ) (hn : 0 < n) (Q : ℂ -> ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
   (eC : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
   (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
   0 ≤ fb p n Q k := by
 apply sub_nonneg.mpr
 have H := ENNReal.toReal_mono (gZ p
   (sourceSqrtCoefficient n Q k) hnp).ne
   (jn p hp hnp hcv n hn Q U h0 eC hlead k)
 simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤
   2 * Real.pi * aT n k ^ 2)] using H
theorem sourceCoefficientExcess_zero (p : ℂ[X]) (n : ℕ) (Q : ℂ -> ℂ[X]) :
   fb p n Q 0 = (length p).toReal - 2 * Real.pi := by
 simp [fb, sourceSqrtCoefficient, aR,
   aT, length]
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal
namespace EHP
theorem kd (f : ℂ -> ℂ) (r : ℝ)
   (hc : Continuous (fun θ => f (circleMap 0 r θ))) :
   ENNReal.ofReal (Real.circleAverage (fun β => ‖f β‖) 0 r) =
     (ENNReal.ofReal (2 * Real.pi))⁻¹ *
       ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖f (circleMap 0 r θ)‖ := by
 rw [Real.circleAverage, smul_eq_mul,
   ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
   ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
   intervalIntegral.integral_of_le Real.two_pi_pos.le,
   ofReal_integral_eq_lintegral_ofReal (hc.norm.intervalIntegrable 0 (2 * Real.pi)).1]
 exact Filter.Eventually.of_forall (fun θ => norm_nonneg _)
theorem integrated_normalized_sqrt_parseval {X : Type*} [MeasurableSpace X]
   (μ : Measure X) [SFinite μ] (J H : X -> ℂ -> ℂ) (R r : ℝ)
   (hr : 0 < r) (hrR : r < R)
   (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
   (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
   (hH : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
   (hH0 : ∀ x, H x 0 = 1)
   (fJ : ∀ x β, β ∈ ball (0 : ℂ) R -> H x β ^ 2 = J x β) :
   (ENNReal.ofReal (2 * Real.pi))⁻¹ *
     ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, ENNReal.ofReal ‖J x (circleMap 0 r θ)‖ ∂μ =
   ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
     ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
 have hR : 0 < R := hr.trans hrR
 have fE (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
   apply (closedBall_subset_ball hrR)
   exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
     (circleMap_mem_sphere' (0 : ℂ) r θ))
 have eQ (x : X) : Continuous (fun θ => J x (circleMap 0 r θ)) :=
   (ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) fE
 have nE : Measurable (Function.uncurry (fun θ x => J x (circleMap 0 r θ))) :=
   measurable_uncurry_of_continuous_of_measurable eQ (fun θ => hm _ (fE θ))
 have mE (k : ℕ) : Measurable
     (fun x => ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2)) :=
   (((ir J H R hR ha hm hH hH0 fJ k).div_const _).norm.pow_const 2).ennreal_ofReal
 have lg (x : X) :
     ENNReal.ofReal (Real.circleAverage (fun β => ‖J x β‖) 0 r) =
       ∑' k : ℕ, ENNReal.ofReal
         (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k)) := by
   have hs := fC (J x) (H x) R r hr hrR (hH x) (fJ x)
   rw [← hs.tsum_eq]
   exact ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable
 rw [lintegral_lintegral_swap nE.norm.ennreal_ofReal.aemeasurable]
 rw [← lintegral_const_mul' _ _ (by
   exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)))]
 calc
   _ = ∫⁻ x, ENNReal.ofReal (Real.circleAverage (fun β => ‖J x β‖) 0 r) ∂μ := by
     apply lintegral_congr
     intro x
     exact (kd (J x) r (eQ x)).symm
   _ = ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
       ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
     apply lintegral_congr
     intro x
     rw [lg x]
     apply tsum_congr
     intro k
     rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
   _ = ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
       ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
     rw [lintegral_tsum (fun k => ((mE k).const_mul _).aemeasurable)]
     apply tsum_congr
     intro k
     exact lintegral_const_mul _ (mE k)
end EHP
end
section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem jl (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (bM : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
   Φ β '' lemniscate (F 0) = (F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1) := by
 have ow (v : ℂ) (hv : ‖v‖ = 1) :
     Φ β '' {z | (F 0).eval z = v} = {z | (F β).eval z = mobius β v} := by
   apply kq
   · rw [(hF 0 (mem_ball_self hR)).2]; omega
   · rw [(hF β hβ).2]; omega
   · exact ke n hn F R hR Φ hF aQ hΦ0 hΦ cB bM β hβ v
       (by simpa only [hv, mul_one] using hR1)
 ext w
 constructor
 · rintro ⟨z, hz, rfl⟩
   have hv : ‖(F 0).eval z‖ = 1 := hz
   refine ⟨(F 0).eval z, by simpa only [mem_sphere, dist_zero_right] using hv, ?_⟩
   exact (cB z (by simpa only [hv, mul_one] using hR1) β hβ).symm
 · rintro ⟨v, hv, heq⟩
   have hv' : ‖v‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hv
   have hw : w ∈ {z | (F β).eval z = mobius β v} := heq.symm
   rw [← ow v hv'] at hw
   obtain ⟨z, hz, rfl⟩ := hw
   refine ⟨z, ?_, rfl⟩
   change ‖(F 0).eval z‖ = 1
   rw [show (F 0).eval z = v from hz, hv']
theorem source_flow_length_formula (n : ℕ) (hn : 2 ≤ n) (F : ℂ -> ℂ[X])
   (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ -> ℂ -> ℂ)
   (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic /\ (F β).natDegree = n)
   (aQ : ∀ j β, β ∈ ball (0 : ℂ) R -> HasDerivAt (fun t => (F t).coeff j)
     ((ad (F β)).coeff j) β)
   (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 -> Φ 0 z = z)
   (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
   (cB : ∀ z, R * ‖(F 0).eval z‖ < 1 -> ∀ β ∈ ball (0 : ℂ) R,
     (F β).eval (Φ β z) = mobius β ((F 0).eval z))
   (hanalytic : ∀ β ∈ ball (0 : ℂ) R,
     AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (bM : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
   (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
   μH[1] ((F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) =
     ∫⁻ z in lemniscate (F 0), (‖deriv (Φ β) z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
 rw [← jl n hn F R hR hR1 Φ hF aQ hΦ0 hΦ cB bM β hβ]
 have lK (z : ℂ) (hz : z ∈ lemniscate (F 0)) : R * ‖(F 0).eval z‖ < 1 := by
   rw [show ‖(F 0).eval z‖ = 1 from hz, mul_one]
   exact hR1
 apply ky (F 0) (by rw [(hF 0 (mem_ball_self hR)).2]; omega)
   (Φ β) (deriv (Φ β)) ((bM β hβ).mono lK)
 · intro z hz
   exact (hanalytic β hβ z (lK z hz)).hasStrictDerivAt
 · intro z hz
   exact dn n hn F R hR Φ hF aQ hΦ0 hΦ cB
     hanalytic β z hβ (lK z hz)
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators
namespace EHP
theorem sourceSqrtCoefficient_one (n : ℕ) (Q : ℂ -> ℂ[X]) :
   sourceSqrtCoefficient n Q 1 = C (1 / 2 : ℂ) * (Q 0).derivative := by
 simp [sourceSqrtCoefficient, aR, bt, cg]
theorem sourceSqrtCoefficient_zero (n : ℕ) (Q : ℂ -> ℂ[X]) :
   sourceSqrtCoefficient n Q 0 = 1 := by
 simp [sourceSqrtCoefficient,aR]
theorem ki (f g : ℂ[X]) (hg : g.Monic) (c : ℂ) :
   (f.comp (X + C c)) /ₘ (g.comp (X + C c)) = (f /ₘ g).comp (X + C c) := by
 have hg' : (g.comp (X + C c)).Monic := by
   change (g.comp (X + C c)).leadingCoeff = 1
   rw [← taylor_apply, leadingCoeff_taylor]
   exact hg
 apply (div_modByMonic_unique ((f /ₘ g).comp (X + C c))
   ((f %ₘ g).comp (X + C c)) hg' ?_).1
 refine ⟨?_,?_⟩
 · simpa only [add_comp,mul_comp] using congrArg (fun P : ℂ[X] => P.comp (X + C c))
     (modByMonic_add_div f g)
 · rw [←taylor_apply, ←taylor_apply, degree_taylor, degree_taylor]
   exact degree_modByMonic_lt _ hg
theorem translate_quotient (q : ℂ[X]) (n : ℕ) (hq : q.Monic) (hd : q.natDegree = n)
   (hn : 0 < n) (c : ℂ) :
   deformationQuotient (q.comp (X + C c)) =
     (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).comp (X + C c) := by
 let p := q.comp (X + C c)
 let d := C ((n : ℂ)⁻¹) * q.derivative
 have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
 have hdm : d.Monic := by
   change (C ((n : ℂ)⁻¹) * q.derivative).Monic
   rw [←hd]
   exact be q hq (by omega)
 have hdm' : (d.comp (X + C c)).Monic := by
   change (d.comp (X + C c)).leadingCoeff = 1
   rw [←taylor_apply,leadingCoeff_taylor]
   exact hdm
 have hdp : d.comp (X + C c) = C ((n : ℂ)⁻¹) * p.derivative := by
   simp [p,d,derivative_comp,mul_comp]
 have H := ki (q^2) d hdm c
 rw [pow_comp,hdp,divByMonic_eq_div _ (hdp ▸ hdm'),
   div_C_mul,inv_inv] at H
 change C (n : ℂ) * (p^2 / p.derivative) = _ at H
 apply_fun (fun f : ℂ[X] => C ((n : ℂ)⁻¹) * f) at H
 change C ((n : ℂ)⁻¹) * (C (n : ℂ) * (p^2 / p.derivative)) =
   C ((n : ℂ)⁻¹) * ((q^2 /ₘ d).comp (X+C c)) at H
 rw [←mul_assoc,←C_mul,inv_mul_cancel₀ hn',C_1,one_mul] at H
 simpa only [p,d,deformationQuotient,mul_comp,C_comp] using H
theorem modelSourceCoefficient_prod (n k : ℕ) (hn : 0 < n) :
   aT n k =
     (∏ i ∈ Finset.range k, ((1 + 1 / (n : ℝ)) / 2 + (i : ℝ))) / (k.factorial : ℝ) := by
 unfold aT
 have he : (((n : ℝ) + 1) / (2 * n)) = (1 + 1 / (n : ℝ)) / 2 := by
   have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
   field_simp
   <;> ring
 rw [he]
 congr 1
 generalize (1 + 1 / (n : ℝ)) / 2 = a
 induction k with
 | zero => simp
 | succ k ih => rw [ascPochhammer_succ_eval,Finset.prod_range_succ,ih]
end EHP
theorem cm : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
 classical
 intro n hn q hq hd hc c G hG0 hG aQ
 have hn0 : 0 < n := by omega
 have hn2 : 2 ≤ n := by omega
 have hG' (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) :
     (G β).Monic /\ (G β).natDegree = n /\ EHP.IsCentered (G β) := by
   exact ⟨(hG β hb).1,(hG β hb).2.1,by
     simpa only [EHP.IsCentered,(hG β hb).2.1] using (hG β hb).2.2⟩
 have na (z : ℂ) (hz : EHP.IsCriticalPoint (G 0) z) : ‖(G 0).eval z‖ ≤ 1 := by
   have hz' : q.derivative.IsRoot (z+c) := by
     simpa [EHP.IsCriticalPoint,hG0,derivative_comp,IsRoot,eval_comp] using hz
   simpa [hG0,eval_comp] using (hc _ hz').le
 let E := {z : ℂ | ‖q.eval z‖ = 1}
 let E₀ := EHP.lemniscate (G 0)
 have hE (z : ℂ) : z ∈ E₀ ↔ z+c ∈ E := by
   simp [E,E₀,EHP.lemniscate,hG0,eval_comp]
 have hE' (z : ℂ) : z ∈ E ↔ z-c ∈ E₀ := by
   rw [hE]
   simp
 have hEc : IsClosed E := isClosed_eq q.continuous.norm continuous_const
 have hE₀c : IsCompact E₀ := EHP.isCompact_lemniscate (G 0)
   (by rw [(hG 0 (mem_ball_self zero_lt_one)).2.1]; exact hn0)
 let Q : ℂ -> ℂ[X] := fun β => EHP.deformationQuotient (G β)
 let D : ℕ -> ℂ[X] := EHP.sourceSqrtCoefficient n Q
 let A : ℕ -> ℂ[X] := fun k => (D k).comp (X + C (-c))
 let u : ℂ -> ℂ -> ℂ := fun β z => ∑' k : ℕ, (A k).eval z * β^k
 have hAe (k : ℕ) (z : ℂ) : (A k).eval z = (D k).eval (z-c) := by
   simp [A,eval_comp,sub_eq_add_neg]
 have hG'' (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) :
     (G β).Monic /\ (G β).natDegree = n := ⟨(hG β hb).1,(hG β hb).2.1⟩
 have hQd (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) : (Q β).natDegree ≤ n+1 :=
   (EHP.deformationQuotient_family_degree n hn0 G _ hG'' β hb).le
 have hQl (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) : (Q β).coeff (n+1) = (n : ℂ)⁻¹ :=
   EHP.deformationQuotient_family_top_coeff n hn0 G _ hG'' β hb
 have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
 have ix : ∀ s : ℝ, 0 < s -> s < 1 ->
     (∀ β ∈ ball (0 : ℂ) s,
       (μH[1] ((G β).eval ⁻¹' ((fun v : ℂ => v / (1 - β * v)) '' sphere (0 : ℂ) 1))).toReal =
         ∫ z in E, ‖u β z‖ ^ 2 ∂(μH[1])) /\
     ContinuousOn (Function.uncurry u) (ball (0 : ℂ) s ×ˢ E) /\
     (∀ z ∈ E, DifferentiableOn ℂ (fun β => u β z) (ball (0 : ℂ) s) /\
       ∀ k, iteratedDeriv k (fun β => u β z) 0 / (k.factorial : ℂ) = (A k).eval z) := by
   intro s hs hs1
   obtain ⟨r,hsr,hr1⟩ := exists_between hs1
   obtain ⟨R,hrR,hR1⟩ := exists_between hr1
   have hr : 0 < r := hs.trans hsr
   have hR : 0 < R := hr.trans hrR
   have cK : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
   have hsR : ball (0 : ℂ) s ⊆ ball 0 R := ball_subset_ball (hsr.trans hrR).le
   have nr (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) := hG'' β (cK hβ)
   have nl (j : ℕ) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) := aQ j β (cK hβ)
   obtain ⟨Φ,hΦ0,hΦ,cB,han,bM⟩ := EHP.exists_univalent_source_flow_on_ball
     n hn2 G hG' aQ na R hR hR1
   have lK (z : ℂ) (hz : z ∈ E) : R * ‖(G 0).eval (z-c)‖ < 1 := by
     rw [show ‖(G 0).eval (z-c)‖ = 1 from (hE' z).mp hz,mul_one]
     exact hR1
   choose H hH0 hHa fJ using (fun z : E =>
     EHP.exists_source_jacobian_square_root n hn2 G R hR Φ nr nl hΦ0 hΦ cB han
       ((z : ℂ)-c) (lK z z.property))
   have mf (z : E) (k : ℕ) :
       iteratedDeriv k (H z) 0 / (k.factorial : ℂ) = (A k).eval (z : ℂ) := by
     rw [hAe]
     exact EHP.source_square_root_coefficient n hn2 G R hR Φ nr nl hΦ0 hΦ cB han
       _ (lK z z.property) (H z) (hH0 z) (hHa z) (fun b hb => (fJ z b hb).1) k
   have hU (β : ℂ) (hb : β ∈ ball (0 : ℂ) R) (z : E) :
       u β z = H z β := by
     rw [← Complex.taylorSeries_eq_on_ball' hb (hHa z).differentiableOn]
     apply tsum_congr
     intro k
     rw [←mf z k,sub_zero,div_eq_mul_inv,mul_comm ((k.factorial : ℂ)⁻¹)]
   have me : ContinuousOn (fun b => Polynomial.toFn n (G b)) (ball (0 : ℂ) R) := by
     apply continuousOn_pi.mpr
     intro j
     exact fun b hb => (nl j b hb).continuousAt.continuousWithinAt
   obtain ⟨M,hM⟩ := EHP.source_family_uniform_state_bound n (by omega) G R r hrR Φ nr me cB
   let V := {w : ℂ | R * ‖(G 0).eval w‖ < 1}
   have hV : IsOpen V := isOpen_lt (continuous_const.mul (G 0).continuous.norm) continuous_const
   have hEV : E₀ ⊆ V := by
     intro w hw
     change R * ‖(G 0).eval w‖ < 1
     rw [show ‖(G 0).eval w‖ = 1 from hw,mul_one]
     exact hR1
   obtain ⟨δ,hδ,hbuf⟩ := hE₀c.exists_cthickening_subset_open hV hEV
   have aC (b : ℂ) (hb : b ∈ sphere (0 : ℂ) r) (z : E) : ‖H z b‖ ≤ max 1 (M / δ) := by
     have hzb : (z : ℂ)-c ∈ E₀ := (hE' z).mp z.property
     have jX : closedBall ((z : ℂ)-c) δ ⊆ V :=
       (closedBall_subset_cthickening hzb δ).trans hbuf
     have hbR : b ∈ ball (0 : ℂ) R := closedBall_subset_ball hrR (sphere_subset_closedBall hb)
     have hf : DifferentiableOn ℂ (Φ b) (closure (ball ((z : ℂ)-c) δ)) := by
       rw [closure_ball _ hδ.ne']
       exact (han b hbR).differentiableOn.mono jX
     have bb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
       hf.diffContOnCl (fun w hw =>
         (norm_prod_le_iff.mp (hM b (sphere_subset_closedBall hb) w
           (jX (sphere_subset_closedBall hw)))).2)
     have ci := (fJ z b hbR).2.2
     have hle : ‖H z b‖ ^ 2 ≤ M / δ := ci.trans_le bb
     by_contra! hn
     have h1 : 1 < ‖H z b‖ := (le_max_left _ _).trans_lt hn
     have h2 : M / δ < ‖H z b‖ := (le_max_right _ _).trans_lt hn
     nlinarith [mul_pos (sub_pos.mpr h1) (lt_trans zero_lt_one h1)]
   let Cc : ℝ := max 1 (M / δ)
   have nc (z : E) (k : ℕ) : ‖(A k).eval (z : ℂ)‖ ≤ Cc / r^k := by
     rw [←mf z k,norm_div,Complex.norm_natCast]
     have hf : DifferentiableOn ℂ (H z) (closure (ball (0 : ℂ) r)) := by
       rw [closure_ball _ hr.ne']
       exact (hHa z).differentiableOn.mono (closedBall_subset_ball hrR)
     have hD := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
       hf.diffContOnCl
       (fun b hb => aC b hb z)
     apply (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mpr
     calc
       _ ≤ (k.factorial : ℝ) * Cc / r^k := hD
       _ = Cc / r^k * (k.factorial : ℝ) := by ring
   have mC : ContinuousOn (Function.uncurry u) (ball (0 : ℂ) s ×ˢ E) := by
     change ContinuousOn (fun w : ℂ × ℂ => ∑' k : ℕ, (A k).eval w.2 * w.1^k) _
     apply continuousOn_tsum (u := fun k : ℕ => Cc * (s/r)^k)
     · intro k
       exact (((A k).continuous.comp continuous_snd).mul (continuous_fst.pow k)).continuousOn
     · apply Summable.mul_left
       apply summable_geometric_of_lt_one (by positivity)
       exact (div_lt_one hr).mpr hsr
     · intro k w hw
       rw [norm_mul,norm_pow]
       have hws : ‖w.1‖ ≤ s := (show ‖w.1‖ < s from by simpa using hw.1).le
       calc
         _ ≤ (Cc / r^k) * s^k := mul_le_mul (nc ⟨w.2,hw.2⟩ k)
           (pow_le_pow_left₀ (norm_nonneg _) hws _) (pow_nonneg (norm_nonneg _) _) (by positivity)
         _ = _ := by rw [div_pow]; ring
   refine ⟨?_,mC,?_⟩
   · intro b hb
     have hbR := hsR hb
     have os := EHP.source_flow_length_formula n hn2 G R hR hR1 Φ nr nl hΦ0 hΦ cB han bM b hbR
     have nF : Isometry (fun z : ℂ => z-c) := by
       intro x y
       rw [edist_dist,edist_dist]
       congr 1
       simp [dist_eq_norm]
     have ns : Function.Surjective (fun z : ℂ => z-c) := by
       intro w
       exact ⟨w+c,by ring⟩
     have iy : (fun z : ℂ => z-c) '' E = E₀ := by
       ext w
       constructor
       · rintro ⟨z,hz,rfl⟩
         exact (hE' z).mp hz
       · intro hw
         exact ⟨w+c,(hE w).mp hw,by ring⟩
     have nW : MeasurePreserving (fun z : ℂ => z-c) (μH[1] : Measure ℂ) μH[1] :=
       ⟨nF.continuous.measurable, by
         simpa only [ns.range_eq,Measure.restrict_univ] using
           (nF.map_hausdorffMeasure (d := 1) (Or.inr ns))⟩
     have hm : MeasurableEmbedding (fun z : ℂ => z-c) :=
       nF.isClosedEmbedding.measurableEmbedding
     let f : ℂ -> ℝ := fun w => ‖u b (w+c)‖^2
     have lU := nW.setIntegral_image_emb hm f E
     rw [iy] at lU
     have lU' : ∫ w in E₀, f w ∂(μH[1]) = ∫ z in E, ‖u b z‖^2 ∂(μH[1]) := by
       simpa only [f,sub_add_cancel] using lU
     rw [←lU']
     have nH : ContinuousOn f E₀ := by
       apply ContinuousOn.pow
       apply ContinuousOn.norm
       change ContinuousOn (Function.uncurry u ∘ (fun x : ℂ => (b,x+c))) E₀
       apply mC.comp
       · exact (continuous_const.prodMk (continuous_id.add continuous_const)).continuousOn
       · intro w hw
         exact ⟨hb,(hE w).mp hw⟩
     rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun w => sq_nonneg ‖u b (w+c)‖))
       (nH.aestronglyMeasurable hE₀c.measurableSet)]
     change (μH[1] ((G b).eval ⁻¹' (EHP.mobius b '' sphere (0 : ℂ) 1))).toReal = _
     rw [os]
     congr 1
     apply setLIntegral_congr_fun hE₀c.measurableSet
     intro w hw
     have hzw : w+c ∈ E := (hE w).mp hw
     have ci := (fJ ⟨w+c,hzw⟩ b hbR).2.2
     dsimp only [f]
     rw [hU b hbR ⟨w+c,hzw⟩,ci,add_sub_cancel_right,←coe_nnnorm,ENNReal.ofReal_coe_nnreal]
   · intro z hz
     have heq : EqOn (fun b => u b z) (H ⟨z,hz⟩) (ball (0 : ℂ) R) :=
       fun b hb => hU b hb ⟨z,hz⟩
     refine ⟨((hHa ⟨z,hz⟩).differentiableOn.congr (fun b hb => heq hb)).mono hsR,?_⟩
     intro k
     have heq' : (fun b => u b z) =ᶠ[𝓝 0] H ⟨z,hz⟩ :=
       eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR)) (fun b hb => heq hb)
     rw [heq'.iteratedDeriv_eq]
     exact mf ⟨z,hz⟩ k
 refine ⟨u,A,?_,?_,?_,?_,?_,?_⟩
 · intro b hb
   obtain ⟨s,hbs,hs1⟩ := exists_between (show ‖b‖<1 by simpa using hb)
   exact (ix s ((norm_nonneg _).trans_lt hbs) hs1).1 b (by simpa using hbs)
 · intro w hw
   obtain ⟨s,hbs,hs1⟩ := exists_between (show ‖w.1‖<1 by simpa using hw.1)
   have hs := (norm_nonneg _).trans_lt hbs
   apply ((ix s hs hs1).2.1 w ⟨by simpa using hbs,hw.2⟩).mono_of_mem_nhdsWithin
   have kr : ball (0 : ℂ) s ×ˢ (univ : Set ℂ) ∈ 𝓝 w :=
     (isOpen_ball.prod isOpen_univ).mem_nhds ⟨by simpa using hbs,mem_univ _⟩
   filter_upwards [nhdsWithin_le_nhds kr,self_mem_nhdsWithin] with x hx hx'
   exact ⟨hx.1,hx'.2⟩
 · intro z hz
   refine ⟨?_, (ix (1/2) (by norm_num) (by norm_num)).2.2 z hz |>.2⟩
   intro b hb
   obtain ⟨s,hbs,hs1⟩ := exists_between (show ‖b‖<1 by simpa using hb)
   have H := ((ix s ((norm_nonneg _).trans_lt hbs) hs1).2.2 z hz).1
   exact (H.differentiableAt (isOpen_ball.mem_nhds (by simpa using hbs))).differentiableWithinAt
 · simp [A,D,EHP.sourceSqrtCoefficient_zero]
 · dsimp only [A,D,Q]
   rw [EHP.sourceSqrtCoefficient_one,hG0,EHP.translate_quotient q n hq hd hn0 c]
   rw [derivative_comp]
   simp only [derivative_add, derivative_X, derivative_C,add_zero,mul_one]
   simp only [mul_comp,C_comp,comp_assoc]
   have hX : (X + C c : ℂ[X]).comp (X + C (-c)) = X := by simp
   rw [hX,comp_X,one_comp,one_mul]
 · intro k
   have eC := EHP.sourceSqrtCoefficient_natDegree n hn0 Q _ h0 hQd hQl k
   have hlc := EHP.sourceSqrtCoefficient_leadingCoeff n hn0 Q _ h0 hQd hQl k
   change ((D k).comp (X + C (-c))).natDegree = n*k /\
     ((D k).comp (X + C (-c))).leadingCoeff = _
   rw [←taylor_apply,natDegree_taylor,leadingCoeff_taylor]
   exact ⟨eC,hlc.trans (congrArg Complex.ofReal (EHP.modelSourceCoefficient_prod n k hn0))⟩
end
end
end OMACombCase2
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
 OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.main OMACombCase1.cn OMACombCase2.cm
