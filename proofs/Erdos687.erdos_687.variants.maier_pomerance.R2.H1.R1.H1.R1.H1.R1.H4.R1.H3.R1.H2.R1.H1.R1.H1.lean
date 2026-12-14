import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! # Delay estimates and the regenerative occupation limit -/
-- Credit: @carterleffen

open Filter Finset Real MeasureTheory Set
open scoped Classical Topology ENNReal
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ D : ℝ→ℕ→ℝ→ℝ, (∀ s u,D s 0 u=1) →
  (∀ s n x,D s (n+1) x=1+s*∫ t in (1:ℝ)..max 1 x,D s n (t-1)/max 1 t) →
  let d:=fun s u => D s ⌈u⌉₊ u;
  let p:=d (-1);
  let A:=2*exp eulerMascheroniConstant;
  let L:=fun s:ℝ=>1-(if s ≤ 2 then 0 else A*(d 1 (s-1)-p (s-1))/(2*s));
  let V:=fun s:ℝ=>A*(d 1 (s-1)+p (s-1))/(2*s)-1;
  (∃ δ:ℝ, 0 < δ ∧ δ < 1/2 ∧ ∀ s:ℝ, 1 ≤ s →
    δ*(L s+V s) < L s ∧ L s < (1-δ)*(L s+V s) ∧
    δ*(L s+V s) < V s ∧ V s < (1-δ)*(L s+V s)) ∧
  Tendsto L atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 0) ∧
  (∀ s,0 < p s) ∧ Antitone p ∧ Tendsto p atTop (𝓝 0) ∧
  (∀ c:ℝ,∃ T:ℝ, 2 ≤ T ∧ ∀ u:ℝ,T ≤ u → c ≤ p (u-1)/(u*p u)) ∧
  ∀ c:ℝ,∃ K:ℝ, 0 < K ∧ ∃ T:ℝ, 2 ≤ T ∧ ∀ u:ℝ,T ≤ u → p u ≤ K*exp (-c*u)

def H2 : Prop :=
  (∀ D : ℝ→ℕ→ℝ→ℝ, (∀ s u,D s 0 u=1) →
  (∀ s n x,D s (n+1) x=1+s*∫ t in (1:ℝ)..max 1 x,D s n (t-1)/max 1 t) →
  let d:=fun s u => D s ⌈u⌉₊ u;
  let p:=d (-1);
  let A:=2*exp eulerMascheroniConstant;
  let L:=fun s:ℝ=>1-(if s ≤ 2 then 0 else A*(d 1 (s-1)-p (s-1))/(2*s));
  let V:=fun s:ℝ=>A*(d 1 (s-1)+p (s-1))/(2*s)-1;
  (∃ δ:ℝ, 0 < δ ∧ δ < 1/2 ∧ ∀ s:ℝ, 1 ≤ s →
    δ*(L s+V s) < L s ∧ L s < (1-δ)*(L s+V s) ∧
    δ*(L s+V s) < V s ∧ V s < (1-δ)*(L s+V s)) ∧
  Tendsto L atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 0) ∧
  (∀ s,0 < p s) ∧ Antitone p ∧ Tendsto p atTop (𝓝 0) ∧
  (∀ c:ℝ,∃ T:ℝ, 2 ≤ T ∧ ∀ u:ℝ,T ≤ u → c ≤ p (u-1)/(u*p u)) ∧
  ∀ c:ℝ,∃ K:ℝ, 0 < K ∧ ∃ T:ℝ, 2 ≤ T ∧ ∀ u:ℝ,T ≤ u → p u ≤ K*exp (-c*u)) →
  (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
    P 0 = Measure.dirac 0 → (∀ n, P (n+1) = (P n).conv μ) →
    (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k*r} ≠ 1) →
    MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
    (∫⁻ x, ENNReal.ofReal (exp (-(1*x))) ∂μ) < 1 →
    ((∀ H : ℝ → ℝ, Continuous H →
      (∑' k : ℤ, ⨆ x ∈ Set.Icc (k:ℝ) (k+1), ‖H x‖ₑ) ≠ ∞ →
      Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y-s) ∂P n)
        atTop (𝓝 ((∫ x, H x)/(∫ x, x ∂μ)))) ∧
     ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y+ell)) ≤ ENNReal.ofReal C)) → ∃ M : ℝ, 0<M ∧ M≤8 ∧ ∀ i : Bool,
  ∀ h : ℕ → Prop, h=(fun n : ℕ => decide (Odd n)=i) →
  let K:=exp eulerMascheroniConstant/M
  let ρ:=fun r : ℝ => if i then K*(max 0 (r-2))^2/2 else K*(max 0 r)*(max 0 (r/2-2))
  ∀ U R : ℝ → ℝ, Tendsto U atTop atTop → Tendsto (fun z => R z/U z) atTop (𝓝 2) →
   ∀ a b : ℝ, a≤b → Tendsto (fun z => ENNReal.ofReal ((U z)^2)*(∑' n : ℕ, if h n then
    volume {y : Fin n → ℝ | Antitone y ∧ (∀ i, 2≤exp (y i) ∧ exp (y i)≤U z) ∧
     (∀ i : Fin n, Even (i.val+1) → 2*exp (y i)≤R z-∑ j ∈ Finset.univ.filter (· ≤ i),exp (y j)) ∧
     (R z-∑ i,exp (y i))∈Set.Icc a b} else 0)) atTop (𝓝 (ENNReal.ofReal (∫ t in a..b,ρ t)))

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := fun h hlim => hlim h

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1


namespace OMACombCase1


/-! # Pointwise comparison and decay of the normalized sieve deficits -/
-- Credit: @carterleffen
section
namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.PairedDeficitPositivity

open Filter Set
open scoped Topology

theorem mass_lower_bound {b : ℝ → ℝ} {l u m : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hc : ContinuousOn b (Set.Icc l u)) (hbl : m ≤ b l)
    (hd : ∀ t ∈ Ioo l u, ∃ v, HasDerivAt (fun s => s * b s) v t ∧ m ≤ v) :
    m ≤ b u := by
  have hcM : ContinuousOn (fun s => s * b s) (Set.Icc l u) := continuousOn_id.mul hc
  have hdM : DifferentiableOn ℝ (fun s => s * b s) (interior (Set.Icc l u)) := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v, hv, _⟩ := hd t ht
    exact hv.differentiableAt.differentiableWithinAt
  have hder : ∀ t ∈ interior (Set.Icc l u), m ≤ deriv (fun s => s * b s) t := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v, hv, hm⟩ := hd t ht
    simpa only [hv.deriv] using hm
  have h := (convex_Icc l u).mul_sub_le_image_sub_of_le_deriv hcM hdM hder
    l ⟨le_rfl, hlu⟩ u ⟨hlu, le_rfl⟩ hlu
  have hbase : l * m ≤ l * b l := mul_le_mul_of_nonneg_left hbl hl.le
  have hu : 0 < u := lt_of_lt_of_le hl hlu
  nlinarith

theorem feedback_lower_bound_upto {b : ℝ → ℝ} {r m : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r))
    (hi : ∀ s ∈ Set.Icc r (r + 1), m ≤ b s)
    (hd : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v)
    (n : ℕ) : ∀ s ∈ Set.Icc r (r + 1 + n), m ≤ b s := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    intro s hs
    by_cases hsn : s ≤ r + 1 + n
    · exact ih s ⟨hs.1, hsn⟩
    · have hbase : r + 1 + n < s := lt_of_not_ge hsn
      apply mass_lower_bound (l := r + 1 + n) (by positivity) hbase.le
      · exact hc.mono (fun t ht => by change r ≤ t; linarith [ht.1])
      · exact ih _ ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], le_rfl⟩
      · intro t ht
        obtain ⟨v, hv, hvb⟩ := hd t (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])
        refine ⟨v, hv, le_trans (ih (t - 1) ⟨?_, ?_⟩) hvb⟩
        · linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
        · push_cast at hs
          linarith [ht.2, hs.2]

theorem feedback_lower_bound {b : ℝ → ℝ} {r m : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r))
    (hi : ∀ s ∈ Set.Icc r (r + 1), m ≤ b s)
    (hd : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v)
    {s : ℝ} (hs : r ≤ s) : m ≤ b s := by
  obtain ⟨n, hn⟩ := exists_nat_ge (s - r - 1)
  exact feedback_lower_bound_upto hr hc hi hd n s ⟨hs, by linarith⟩

theorem feedback_not_tendsto_zero {b d : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r)) (hz : b r = 0)
    (hi : ∀ s ∈ Ioc r (r + 1), 0 < b s)
    (hp : ∀ s, r < s → 0 < d s)
    (hd : ∀ s, r + 1 < s →
      HasDerivAt (fun t => t * b t) (b (s - 1) + d (s - 1)) s) :
    ¬ Tendsto b atTop (𝓝 0) := by
  have hder : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v := by
    intro s hs
    exact ⟨_, hd s hs, by linarith [hp (s - 1) (by linarith)]⟩
  have hn : ∀ s, r ≤ s → 0 ≤ b s := by
    apply fun s hs => feedback_lower_bound hr hc ?_ hder hs
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h, hz]
    · exact (hi s ⟨h, hs.2⟩).le
  have hpos : ∀ s ∈ Set.Icc (r + 1) (r + 2), 0 < b s := by
    intro s hs
    have hmono : StrictMonoOn (fun t => t * b t) (Set.Icc (r + 1) s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hc.mono (by intro t ht; change r ≤ t; linarith [ht.1])))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t => t * b t) t
      rw [(hd t ht.1).deriv]
      exact add_pos_of_nonneg_of_pos (hn _ (by linarith [ht.1])) (hp _ (by linarith [ht.1]))
    have hmass : (r + 1) * b (r + 1) ≤ s * b s :=
      hmono.monotoneOn ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    have hfirst : 0 < b (r + 1) := hi _ ⟨by linarith, le_rfl⟩
    have hstart : 0 < (r + 1) * b (r + 1) := mul_pos (by linarith) hfirst
    have hspos : 0 < s := by linarith [hs.1]
    nlinarith
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_forall_le'
    (hc.mono (by intro t ht; change r ≤ t; linarith [ht.1])) hpos
  have htail : ∀ s, r + 1 ≤ s → m ≤ b s := by
    intro s hs
    apply feedback_lower_bound (r := r + 1) (by linarith)
      (hc.mono (by intro t ht; change r ≤ t; exact le_trans (by linarith) ht)) ?_ ?_ hs
    · simpa only [add_assoc, one_add_one_eq_two] using hmin
    · intro t ht
      exact hder t (by linarith)
  intro hlim
  have hevent : ∀ᶠ s in atTop, b s < m := (tendsto_order.mp hlim).2 m hm
  obtain ⟨s, hs, hsm⟩ := (hevent.and (eventually_ge_atTop (r + 1))).exists
  exact (not_lt_of_ge (htail s hsm)) hs

theorem first_zero_of_nonpos {z : ℝ → ℝ} (hc : ContinuousOn z (Ici 1))
    (hi : ∀ s ∈ Set.Icc 1 2, 0 < z s) {S : ℝ} (hS : 1 ≤ S) (hzS : z S ≤ 0) :
    ∃ r, 2 < r ∧ z r = 0 ∧ ∀ s ∈ Ico 1 r, 0 < z s := by
  have h2 : 0 < z 2 := hi _ ⟨by norm_num, le_rfl⟩
  have hS2 : 2 < S := by
    by_contra h
    exact (not_lt_of_ge hzS) (hi S ⟨hS, le_of_not_gt h⟩)
  let Z : Set ℝ := Set.Icc 2 S ∩ z ⁻¹' {0}
  have hcont : ContinuousOn z (Set.Icc 2 S) := hc.mono (by intro t ht; change 1 ≤ t; linarith [ht.1])
  have hcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc' hS2.le hcont ⟨hzS, h2.le⟩
  have hne : Z.Nonempty := ⟨t, ht, hzt⟩
  obtain ⟨r, hr⟩ := hcompact.exists_isLeast hne
  have hr2 : 2 ≤ r := hr.1.1.1
  have hrS : r ≤ S := hr.1.1.2
  have hzr : z r = 0 := hr.1.2
  have hr2' : 2 < r := lt_of_le_of_ne hr2 (by intro h; subst r; linarith)
  refine ⟨r, hr2', hzr, ?_⟩
  intro s hs
  by_cases hs2 : s ≤ 2
  · exact hi s ⟨hs.1, hs2⟩
  · by_contra h
    have hz : z s ≤ 0 := le_of_not_gt h
    have hcs : ContinuousOn z (Set.Icc 2 s) := hc.mono (by intro t ht; change 1 ≤ t; linarith [ht.1])
    obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc' (le_of_not_ge hs2) hcs ⟨hz, h2.le⟩
    have htr : r ≤ t := hr.2 ⟨⟨ht.1, by linarith [ht.2, hs.2]⟩, hzt⟩
    linarith [ht.2, hs.2]

theorem no_first_zero {a c : ℝ → ℝ} {r : ℝ} (hr : 2 < r)
    (ha : ContinuousOn a (Ici 1)) (har : a r = 0)
    (hcprev : ∀ s ∈ Ico 1 r, 0 < c s)
    (hsum : ∀ s, 1 ≤ s → 0 < a s + c s)
    (hd : ∀ s, 2 < s → HasDerivAt (fun t => t * a t) (-c (s - 1)) s)
    (hlim : Tendsto a atTop (𝓝 0)) : False := by
  let b : ℝ → ℝ := fun s => -a s
  have hbc : ContinuousOn b (Ici r) := ha.neg.mono (by intro t ht; change 1 ≤ t; exact le_trans (by linarith) ht)
  have hbder : ∀ s, 2 < s → HasDerivAt (fun t => t * b t) (c (s - 1)) s := by
    intro s hs
    convert! (hd s hs).neg using 1 <;> simp [b]
    rfl
  have hbi : ∀ s ∈ Ioc r (r + 1), 0 < b s := by
    intro s hs
    have hm : StrictMonoOn (fun t => t * b t) (Set.Icc r s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hbc.mono (fun _ ht => ht.1)))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t => t * b t) t
      rw [(hbder t (by linarith [ht.1])).deriv]
      exact hcprev _ ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩
    have hmass := hm ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1
    have hbr : b r = 0 := by simp [b, har]
    change r * b r < s * b s at hmass
    rw [hbr, mul_zero] at hmass
    exact (mul_pos_iff_of_pos_left (by linarith [hs.1] : 0 < s)).mp hmass
  apply feedback_not_tendsto_zero (d := fun s => a s + c s) (by linarith) hbc
    (by simp [b, har]) hbi (fun s hs => hsum s (by linarith)) ?_
  · simpa only [b, neg_zero] using hlim.neg
  · intro s hs
    convert! hbder s (by linarith) using 1
    dsimp [b]
    ring

theorem paired_pos {a c : ℝ → ℝ}
    (ha : ContinuousOn a (Ici 1)) (hc : ContinuousOn c (Ici 1))
    (hai : ∀ s ∈ Set.Icc 1 2, 0 < a s) (hci : ∀ s ∈ Set.Icc 1 2, 0 < c s)
    (hsum : ∀ s, 1 ≤ s → 0 < a s + c s)
    (hda : ∀ s, 2 < s → HasDerivAt (fun t => t * a t) (-c (s - 1)) s)
    (hdc : ∀ s, 2 < s → HasDerivAt (fun t => t * c t) (-a (s - 1)) s)
    (hla : Tendsto a atTop (𝓝 0)) (hlc : Tendsto c atTop (𝓝 0)) :
    ∀ s, 1 ≤ s → 0 < a s ∧ 0 < c s := by
  intro S hS
  by_contra h
  have hbad : min (a S) (c S) ≤ 0 := by
    exact le_of_not_gt (fun hpos => h (lt_min_iff.mp hpos))
  obtain ⟨r, hr, hzero, hpre⟩ := first_zero_of_nonpos (ha.inf hc)
    (fun s hs => lt_min (hai s hs) (hci s hs)) hS hbad
  by_cases harc : a r ≤ c r
  · have har : a r = 0 := by simpa only [min_eq_left harc] using hzero
    exact no_first_zero hr ha har (fun s hs => (lt_min_iff.mp (hpre s hs)).2) hsum hda hla
  · have hcr : c r = 0 := by simpa only [min_eq_right (le_of_not_ge harc)] using hzero
    exact no_first_zero hr hc hcr (fun s hs => (lt_min_iff.mp (hpre s hs)).1)
      (fun s hs => by simpa only [add_comm] using hsum s hs) hdc hlc

end NumberTheoryLean.PairedDeficitPositivity

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open scoped BigOperators

namespace ErdosAverageCertificates


end ErdosAverageCertificates

end

section

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

end

end ErdosAverageCertificates

end

end Erdos970

end OAI


/-
This file has been adapted from an external source.
An attribution header has been generated because the source file did not contain a copyright header.
The applicable license information is stated below.
-/

/-
Generated attribution header: the source file did not contain a copyright header.
This file is adapted from PrimeNumberTheoremAnd.IEANTN.PVIdentity.
Source: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/IEANTN/PVIdentity.lean
License: Apache License 2.0.

This code has been modified.
-/


namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal

lemma integrableOn_one_sub_exp_neg_div :
    IntegrableOn (fun t => (1 - exp (-t)) / t) (Ioc 0 1) := by

  have h_bound : ∀ t ∈ Set.Ioc 0 1, (1 - Real.exp (-t)) / t ≤ 1 := by
    exact fun t ht => by rw [ div_le_iff₀ ht.1 ] ; linarith [ Real.add_one_le_exp ( -t ) ] ;
  refine' MeasureTheory.Integrable.mono' _ _ _;
  exacts [ fun t => 1, by norm_num, by exact Measurable.aestronglyMeasurable ( by exact Measurable.div ( measurable_const.sub ( Real.continuous_exp.measurable.comp ( measurable_neg ) ) ) measurable_id' ), Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun t ht => by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ ht.1, ht.2 ] ) ht.1.le ) ] ; exact h_bound t ht ]

lemma integrableOn_exp_neg_div_Ioi :
    IntegrableOn (fun t => exp (-t) / t) (Ioi 1) := by

  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 1) := by
    exact MeasureTheory.IntegrableOn.mono_set ( by exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero ) ) ( Set.Ioi_subset_Ioi zero_le_one );
  refine' h_integrable.mono' _ _;
  · exact ContinuousOn.aestronglyMeasurable ( fun t ht => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.div ( ContinuousAt.rexp ( continuousAt_id.neg ) ) continuousAt_id ( by linarith [ ht.out ] ) ) ) measurableSet_Ioi;
  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( div_nonneg ( Real.exp_pos _ |> le_of_lt ) ( by linarith [ hx.out ] ) ) ] ; exact div_le_self ( Real.exp_pos _ |> le_of_lt ) ( by linarith [ hx.out ] ) ;

lemma tendsto_integral_one_sub_exp_neg_div :
    Tendsto (fun ε => ∫ t in ε..1, (1 - exp (-t)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0:ℝ)..1, (1 - exp (-t)) / t)) := by

  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => (1 - Real.exp (-t)) / t) (Set.Ioc 0 1) := by
    exact integrableOn_one_sub_exp_neg_div;

  have h_cont : ContinuousOn (fun ε => ∫ t in (ε)..1, (1 - Real.exp (-t)) / t) (Set.Icc 0 1) := by
    have h_cont : ContinuousOn (fun ε => ∫ t in (1 : ℝ)..ε, (1 - Real.exp (-t)) / t) (Set.Icc 0 1) := by
      intro ε hε; apply_rules [ intervalIntegral.continuousWithinAt_primitive ] ; aesop;
      rw [ intervalIntegrable_iff_integrableOn_Ioc_of_le ] <;> aesop;
    exact ContinuousOn.congr ( h_cont.fun_neg ) fun x hx => by rw [ ← intervalIntegral.integral_symm ] ;
  have := h_cont 0 ( by norm_num );
  convert this.tendsto.mono_left _ using 2 ; norm_num [ Set.Ioi_subset_Ici_self ];
  exact nhdsWithin_mono _ <| Set.Ioi_subset_Ici_self

lemma eulerMascheroni_eq_integral :
    eulerMascheroniConstant =
      (∫ t in (0:ℝ)..1, (1 - exp (-t)) / t) - ∫ t in Ioi (1:ℝ), exp (-t) / t := by

  have h_gamma_deriv : Real.eulerMascheroniConstant = -∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t := by
    have h_gamma_deriv : deriv Real.Gamma 1 = ∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t := by

      have h_gamma_deriv : deriv Real.Gamma 1 = ∫ t in Set.Ioi 0, t^0 * Real.exp (-t) * Real.log t := by
        have h_def : ∀ s > 0, Real.Gamma s = ∫ t in Set.Ioi 0, t^(s-1) * Real.exp (-t) := by
          exact fun s hs => by rw [ Real.Gamma_eq_integral hs ] ; congr; ext; ring;

        have h_dominated : Filter.Tendsto (fun h => ∫ t in Set.Ioi 0, (t^h - 1) / h * Real.exp (-t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in Set.Ioi 0, Real.log t * Real.exp (-t))) := by

          have h_dominate : ∀ h ∈ Set.Ioo 0 1, ∀ t ∈ Set.Ioi 0, abs ((t^h - 1) / h * Real.exp (-t)) ≤ abs (Real.log t) * Real.exp (-t) * (t + 1) := by
            intros h hh t ht
            have h_abs : abs ((t^h - 1) / h) ≤ abs (Real.log t) * (t + 1) := by

              obtain ⟨c, hc⟩ : ∃ c ∈ Set.Ioo 0 h, t^h - 1 = h * t^c * Real.log t := by

                have h_mean_value : ∃ c ∈ Set.Ioo 0 h, deriv (fun x => t^x) c = (t^h - 1) / h := by
                  have := exists_deriv_eq_slope ( f := fun x => t ^ x ) hh.1;
                  simpa using this ( continuousOn_of_forall_continuousAt fun x hx => by exact ContinuousAt.rpow continuousAt_const continuousAt_id <| Or.inl <| by linarith [ ht.out ] ) ( fun x hx => by exact DifferentiableAt.differentiableWithinAt <| by exact DifferentiableAt.rpow ( differentiableAt_const _ ) differentiableAt_id <| by linarith [ ht.out ] );
                norm_num [ Real.rpow_def_of_pos ht, mul_assoc, mul_comm, mul_left_comm ] at *;
                exact h_mean_value.imp fun x hx => ⟨ hx.1, by rw [ hx.2, mul_div_cancel₀ _ hh.1.ne' ] ⟩;
              by_cases h_zero : h = 0 <;> simp_all +decide [ abs_mul, mul_assoc, mul_comm ];
              by_cases h₂ : t ≤ 1;
              · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg ht.le _ ) ] ; exact le_trans ( Real.rpow_le_one ht.le h₂ ( by linarith ) ) ( by linarith ) ) ( abs_nonneg _ );
              · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg ht.le _ ) ] ; exact le_trans ( Real.rpow_le_rpow_of_exponent_le ( by linarith ) ( show c ≤ 1 by linarith ) ) ( by norm_num ) ) ( abs_nonneg _ );
            rw [ abs_mul, abs_of_nonneg ( Real.exp_pos _ |> LT.lt.le ) ] ; nlinarith [ Real.exp_pos ( -t ) ];

          have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t) * (t + 1)) (Set.Ioi 0) := by
            have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t) * t) (Set.Ioi 0) := by
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioi 0) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioc 0 1) := by
                  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * abs (Real.log t)) (Set.Ioc 0 1) := by
                    have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.log t) (Set.Ioc 0 1) := by
                      exact Continuous.integrableOn_Ioc ( Real.continuous_mul_log );
                    refine' h_integrable.norm.congr _;
                    filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by rw [ Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1.le ] ;
                  refine' h_integrable.mono' _ _;
                  · exact MeasureTheory.AEStronglyMeasurable.mul ( MeasureTheory.AEStronglyMeasurable.mul ( measurable_id.aestronglyMeasurable ) ( Real.continuous_exp.comp_aestronglyMeasurable ( measurable_neg.aestronglyMeasurable ) ) ) ( Real.measurable_log.norm.aestronglyMeasurable );
                  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by rw [ Real.norm_of_nonneg ( mul_nonneg ( mul_nonneg ht.1.le ( Real.exp_nonneg _ ) ) ( abs_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_right ( mul_le_of_le_one_right ht.1.le ( Real.exp_le_one_iff.mpr ( neg_nonpos.mpr ht.1.le ) ) ) ( abs_nonneg _ ) ;
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioi 1) := by
                  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * t) (Set.Ioi 1) := by
                    have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t^2 * Real.exp (-t)) (Set.Ioi 1) := by
                      have h_gamma : ∫ t in Set.Ioi 0, t^2 * Real.exp (-t) = Real.Gamma 3 := by
                        rw [ h_def ] <;> norm_num;
                      exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! h_gamma; rw [ MeasureTheory.integral_undef h_gamma ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                    exact h_integrable.congr_fun ( fun x hx => by ring ) measurableSet_Ioi;
                  refine' h_integrable.mono' _ _;
                  · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( measurable_id.mul ( Real.continuous_exp.measurable.comp measurable_neg ) ) ( Real.measurable_log.norm ) );
                  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_of_nonneg ( mul_nonneg ( mul_nonneg ( by linarith [ ht.out ] ) ( Real.exp_nonneg _ ) ) ( abs_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_left ( by rw [ abs_of_nonneg ( Real.log_nonneg ( by linarith [ ht.out ] ) ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ ht.out ] ) ) ( by linarith [ ht.out ] ) ) ( mul_nonneg ( by linarith [ ht.out ] ) ( Real.exp_nonneg _ ) ) ;
                convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun t : ℝ => t * Real.exp ( -t ) * |log t| ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun t : ℝ => t * Real.exp ( -t ) * |log t| ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
              exact h_integrable.congr_fun ( fun x hx => by ring ) measurableSet_Ioi;
            have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioi 0) := by
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioc 0 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t)) (Set.Ioc 0 1) := by
                  have h_integrable : ∫ t in Set.Ioc 0 1, abs (Real.log t) = 1 := by
                    rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => abs_of_nonpos ( Real.log_nonpos hx.1.le hx.2 ), ← intervalIntegral.integral_of_le ] <;> norm_num;
                  exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; norm_num );
                refine' h_integrable.mono' _ _;
                · exact MeasureTheory.AEStronglyMeasurable.mul ( h_integrable.aestronglyMeasurable ) ( Continuous.aestronglyMeasurable ( by continuity ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by simpa [ abs_mul ] using mul_le_mul_of_nonneg_left ( Real.exp_le_one_iff.mpr <| neg_nonpos.mpr ht.1.le ) <| abs_nonneg <| Real.log t;
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioi 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi 1) := by
                  have := @integral_rpow_mul_exp_neg_rpow 1;
                  specialize @this 1 ; norm_num at this;
                  exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact by contrapose! this; rw [ MeasureTheory.integral_undef this ] ; norm_num ) ) ) ) ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                refine' h_integrable.mono' _ _;
                · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Real.measurable_log.norm ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_of_nonneg ( by positivity ) ] ; exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.log_nonneg ht.out.le ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ ht.out ] ) ) ( by linarith [ ht.out ] ) ) ( by positivity ) ;
              convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun t : ℝ => |Real.log t| * Real.exp ( -t ) ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun t : ℝ => |Real.log t| * Real.exp ( -t ) ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
            simp_all +decide [ mul_add ];
            exact MeasureTheory.Integrable.add ‹_› ‹_›;
          refine' MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ _ _ _ _;
          refine' fun t => |Real.log t| * Real.exp ( -t ) * ( t + 1 );
          · filter_upwards [ self_mem_nhdsWithin ] with n hn using Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Measurable.div_const ( by exact Measurable.sub ( measurable_id.pow_const _ ) measurable_const ) _ ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
          · filter_upwards [ Ioo_mem_nhdsGT zero_lt_one ] with h hh using Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) fun t ht => h_dominate h hh t ht;
          · exact h_integrable;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht;
            refine' Filter.Tendsto.mul _ tendsto_const_nhds;
            simpa [ div_eq_inv_mul, Real.rpow_def_of_pos ht ] using HasDerivAt.tendsto_slope_zero_right ( HasDerivAt.sub ( HasDerivAt.exp ( HasDerivAt.const_mul ( Real.log t ) ( hasDerivAt_id 0 ) ) ) ( hasDerivAt_const 0 1 ) );

        have h_deriv : Filter.Tendsto (fun h => (Real.Gamma (1 + h) - Real.Gamma 1) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv Real.Gamma 1)) := by
          have h_deriv : HasDerivAt Real.Gamma (deriv Real.Gamma 1) 1 := by
            exact DifferentiableAt.hasDerivAt ( Real.differentiableAt_Gamma fun m => by linarith );
          simpa [ div_eq_inv_mul ] using h_deriv.tendsto_slope_zero_right;

        have h_gamma_def : ∀ h > 0, (Real.Gamma (1 + h) - Real.Gamma 1) / h = ∫ t in Set.Ioi 0, (t^h - 1) / h * Real.exp (-t) := by
          intro h hh; rw [ h_def ( 1 + h ) ( by linarith ), h_def 1 zero_lt_one ] ; simp +decide [ sub_mul, div_mul_eq_mul_div, MeasureTheory.integral_div ] ;
          rw [ MeasureTheory.integral_sub ] <;> norm_num [ integral_exp_Iic ];
          · have := @integral_rpow_mul_exp_neg_rpow 1;
            exact ( by have := @this h ( by norm_num ) ( by linarith ) ; exact ( by contrapose! this; rw [ MeasureTheory.integral_undef ( by aesop ) ] ; positivity ) );
          · exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero );
        simpa [ mul_assoc, mul_comm, mul_left_comm ] using tendsto_nhds_unique h_deriv ( h_dominated.congr' <| Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx => h_gamma_def x hx ▸ rfl );
      aesop;
    rw [ ← h_gamma_deriv, Real.eulerMascheroniConstant_eq_neg_deriv ];

  have h_split : ∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t = (∫ t in Set.Ioc 0 1, Real.exp (-t) * Real.log t) + (∫ t in Set.Ioi 1, Real.exp (-t) * Real.log t) := by
    rw [ ← MeasureTheory.setIntegral_union ] <;> norm_num;
    · have h_integrable : MeasureTheory.IntegrableOn (fun t => Real.log t) (Set.Ioc 0 1) := by
        rw [ ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one ];
        norm_num +zetaDelta at *;
      refine' h_integrable.norm.mono' _ _;
      · exact MeasureTheory.AEStronglyMeasurable.mul ( Continuous.aestronglyMeasurable ( by continuity ) ) h_integrable.aestronglyMeasurable;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ norm_mul, Real.norm_of_nonneg ( Real.exp_pos _ |> le_of_lt ) ] ; exact mul_le_of_le_one_left ( norm_nonneg _ ) ( Real.exp_le_one_iff.mpr <| by linarith [ hx.1, hx.2 ] ) ;
    ·
      have h_conv : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t) * t) (Set.Ioi 1) := by
        have h_integrable : ∫ t in Set.Ioi 0, Real.exp (-t) * t = Real.Gamma 2 := by
          rw [ Real.Gamma_eq_integral ] <;> norm_num;
        exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
      refine' h_conv.mono' _ _;
      · exact ContinuousOn.aestronglyMeasurable ( fun t ht => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.mul ( ContinuousAt.rexp ( continuousAt_id.neg ) ) ( Real.continuousAt_log ( by linarith [ ht.out ] ) ) ) ) measurableSet_Ioi;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_eq_abs, abs_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.log_nonneg ht.out.le ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans ht.out ) ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt ) ;

  have h_log_zero_one : ∫ t in Set.Ioc 0 1, Real.exp (-t) * Real.log t = -∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s := by
    have h_log_zero_one : ∀ t ∈ Set.Ioc 0 1, Real.log t = -∫ s in t..1, 1 / s := by
      intro t ht; rw [ integral_one_div_of_pos ] <;> aesop;
    rw [ ← MeasureTheory.integral_neg ] ; exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [ h_log_zero_one x hx ] ; simp +decide [ div_eq_mul_inv, mul_comm ] ;

  have h_fubini : ∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s = ∫ s in Set.Ioc 0 1, ∫ t in Set.Ioc 0 s, Real.exp (-t) / s := by
    have h_fubini : ∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s = ∫ t in Set.Ioc 0 1, ∫ s in Set.Ioc 0 1, (if t ≤ s then Real.exp (-t) / s else 0) := by
      refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => _;
      rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
      rw [ intervalIntegral.integral_of_le ht.2 ];
      rw [ ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
      grind;
    rw [ h_fubini, ← MeasureTheory.integral_integral_swap ];
    · norm_num [ ← MeasureTheory.integral_indicator, Set.indicator_apply ];
      grind +splitImp;
    · rw [ MeasureTheory.integrable_prod_iff ];
      · field_simp;
        constructor;
        · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx;
          refine' MeasureTheory.Integrable.indicator _ _;
          · exact Continuous.integrableOn_Ioc ( by exact Continuous.div_const ( Real.continuous_exp.comp <| ContinuousNeg.continuous_neg ) _ );
          · exact measurableSet_Iic;
        · refine' MeasureTheory.Integrable.congr _ _;
          use fun x => ∫ y in Set.Ioc 0 x, Real.exp ( -y ) / x;
          ·
            have h_inner : ∀ x ∈ Set.Ioc 0 1, ∫ y in Set.Ioc 0 x, Real.exp (-y) / x = (1 - Real.exp (-x)) / x := by
              intro x hx; rw [ ← intervalIntegral.integral_of_le hx.1.le ] ; norm_num [ intervalIntegral.integral_comp_neg ] ;
            rw [ MeasureTheory.integrable_congr ( Filter.eventuallyEq_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun x hx => h_inner x hx ) ];
            refine' MeasureTheory.Integrable.mono' _ _ _;
            refine' fun x => 1;
            · norm_num;
            · exact ContinuousOn.aestronglyMeasurable ( fun x hx => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.div ( continuousAt_const.sub ( Real.continuous_exp.continuousAt.comp ( ContinuousAt.neg continuousAt_id ) ) ) continuousAt_id ( ne_of_gt hx.1 ) ) ) measurableSet_Ioc;
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ hx.1, hx.2 ] ) hx.1.le ) ] ; exact div_le_one_of_le₀ ( by linarith [ hx.1, hx.2, Real.add_one_le_exp ( -x ) ] ) hx.1.le;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx;
            rw [ ← MeasureTheory.integral_indicator, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
            congr with y ; split_ifs <;> norm_num;
            · rw [ abs_of_nonneg ( div_nonneg ( Real.exp_nonneg _ ) hx.1.le ) ];
            · grind +revert;
            · grind;
            · aesop;
      · exact Measurable.aestronglyMeasurable ( by exact Measurable.ite ( measurableSet_le measurable_snd measurable_fst ) ( by exact Measurable.div ( Real.continuous_exp.measurable.comp ( measurable_neg.comp measurable_snd ) ) measurable_fst ) measurable_const );

  have h_log_one_infty : ∫ t in Set.Ioi 1, Real.exp (-t) * Real.log t = ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s := by
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => _;
    norm_num [ div_eq_mul_inv, ht.out.le ];

  have h_fubini_one_infty : ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s = ∫ s in Set.Ioi 1, ∫ t in Set.Ioi s, Real.exp (-t) / s := by
    have h_fubini_one_infty : ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s = ∫ s in Set.Ioi 1, ∫ t in Set.Ioi 1, Real.exp (-t) / s * (if s ≤ t then 1 else 0) := by
      rw [ ← MeasureTheory.integral_integral_swap ];
      · refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => _;
        rw [ intervalIntegral.integral_of_le ht.out.le, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
        rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
        simp only [ ← ite_and ];
      · rw [ MeasureTheory.integrable_prod_iff ];
        · constructor;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht;

            have h_integrable : MeasureTheory.IntegrableOn (fun y => Real.exp (-t) / y) (Set.Ioc 1 t) := by
              exact ContinuousOn.integrableOn_Icc ( by exact continuousOn_of_forall_continuousAt fun x hx => ContinuousAt.div continuousAt_const continuousAt_id <| by linarith [ hx.1 ] ) |> fun h => h.mono_set <| Set.Ioc_subset_Icc_self;
            rw [ ← MeasureTheory.integrable_indicator_iff ( measurableSet_Ioc ) ] at h_integrable;
            rw [ MeasureTheory.integrable_congr ];
            convert h_integrable.restrict;
            filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with y hy using by rw [ Set.indicator_apply ] ; aesop;
          · refine' MeasureTheory.Integrable.congr _ _;
            use fun x => ∫ y in Set.Ioc 1 x, Real.exp ( -x ) / y;
            ·
              have h_inner : ∀ x ∈ Set.Ioi 1, ∫ y in Set.Ioc 1 x, Real.exp (-x) / y = Real.exp (-x) * Real.log x := by
                intro x hx; rw [ ← intervalIntegral.integral_of_le hx.out.le ] ; norm_num [ div_eq_mul_inv, hx.out.le ] ;
              rw [ MeasureTheory.integrable_congr ( Filter.eventuallyEq_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) h_inner ) ];
              have h_integrable : MeasureTheory.IntegrableOn (fun x => Real.exp (-x) * x) (Set.Ioi 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun x => Real.exp (-x) * x) (Set.Ioi 0) := by
                  have h_integrable : ∫ x in Set.Ioi 0, Real.exp (-x) * x = Real.Gamma 2 := by
                    rw [ Real.Gamma_eq_integral ] <;> norm_num;
                  exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; positivity );
                exact h_integrable.mono_set <| Set.Ioi_subset_Ioi zero_le_one;
              refine' h_integrable.mono' _ _;
              · exact MeasureTheory.AEStronglyMeasurable.mul ( Continuous.aestronglyMeasurable ( by continuity ) ) ( Real.measurable_log.aestronglyMeasurable );
              · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.log_nonneg hx.out.le ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans hx.out ) ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt ) ;
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx;
              rw [ ← MeasureTheory.integral_indicator, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
              congr with y ; split_ifs <;> norm_num;
              · rw [ abs_of_nonneg ( div_nonneg ( Real.exp_nonneg _ ) ( by linarith ) ) ];
              · linarith;
              · grind +revert;
              · grind +qlia;
        · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( by exact Measurable.mul ( Real.continuous_exp.measurable.comp ( measurable_neg.comp measurable_fst ) ) ( measurable_snd.inv ) ) ( by exact Measurable.ite ( measurableSet_le measurable_snd measurable_fst ) measurable_const measurable_const ) );
    rw [ h_fubini_one_infty ];
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => _;
    rw [ ← MeasureTheory.integral_indicator ( measurableSet_Ioi ), ← MeasureTheory.integral_indicator ( measurableSet_Ioi ) ];
    simp +decide [ Set.indicator ];
    rw [ ← MeasureTheory.integral_congr_ae ];
    filter_upwards [ MeasureTheory.measure_eq_zero_iff_ae_notMem.mp ( MeasureTheory.measure_singleton s ) ] with x hx using by split_ifs <;> cases lt_or_gt_of_ne hx <;> linarith [ hs.out ] ;
  simp_all +decide [ div_eq_mul_inv, ← intervalIntegral.integral_of_le zero_le_one ];
  rw [ intervalIntegral.integral_of_le zero_le_one ] ; norm_num [ MeasureTheory.integral_mul_const, integral_exp_neg_Ioi ] ; ring_nf;
  norm_num [ integral_exp_Iic, ← intervalIntegral.integral_of_le zero_le_one ] ; ring_nf;
  rw [ intervalIntegral.integral_of_le zero_le_one ] ; rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [ ← intervalIntegral.integral_of_le hx.1.le ] ] ; norm_num [ intervalIntegral.integral_comp_neg ] ; ring_nf;
  rw [ intervalIntegral.integral_of_le zero_le_one ]

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology
open scoped Interval

namespace ErdosAverageCertificates

noncomputable section

theorem exponentialIntegral_log_limit :
    Tendsto
      (fun s : ℝ ↦ Real.log s +
        ∫ t in Set.Ioi s, Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-Real.eulerMascheroniConstant)) := by
  have hbase := tendsto_integral_one_sub_exp_neg_div
  have htail : Tendsto
      (fun _s : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t)) :=
    tendsto_const_nhds
  have hlim := hbase.neg.add htail
  have htarget :
      -(∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) / t) +
          ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t =
        -Real.eulerMascheroniConstant := by
    rw [eulerMascheroni_eq_integral]
    ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with s hs0 hs1
  have hs : 0 < s := hs0
  have hsle : s ≤ 1 := hs1.le
  have hfinite : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-t) / t) volume s 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · exact (continuous_exp.comp continuous_neg).continuousOn
    · exact continuousOn_id
    · intro t ht
      have ht' := Set.mem_uIcc.mp ht
      rcases ht' with ht' | ht'
      · change t ≠ 0
        linarith
      · change t ≠ 0
        linarith
  have hone : IntervalIntegrable (fun t : ℝ ↦ 1 / t) volume s 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro t ht
    have ht' := Set.mem_uIcc.mp ht
    rcases ht' with ht' | ht'
    · change t ≠ 0
      linarith
    · change t ≠ 0
      linarith
  have hsplitSet : Set.Ioi s = Set.Ioc s 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi hsle).symm
  have hdisj : Disjoint (Set.Ioc s 1) (Set.Ioi 1) :=
    Set.Ioc_disjoint_Ioi_same
  have htailInt : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioi 1) :=
    integrableOn_exp_neg_div_Ioi
  have hfiniteOn : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioc s 1) := by
    rwa [← intervalIntegrable_iff_integrableOn_Ioc_of_le hsle]
  rw [hsplitSet, setIntegral_union hdisj measurableSet_Ioi hfiniteOn htailInt]
  have hlog : (∫ t in s..1, (1 : ℝ) / t) = -Real.log s := by
    simp_rw [one_div]
    rw [integral_inv_of_pos hs one_pos]
    rw [Real.log_div one_ne_zero hs.ne']
    simp
  have hsub :
      (∫ t in s..1, (1 - Real.exp (-t)) / t) =
        (∫ t in s..1, (1 : ℝ) / t) -
          ∫ t in s..1, Real.exp (-t) / t := by
    rw [← intervalIntegral.integral_sub hone hfinite]
    congr 1
    funext t
    ring
  rw [hsub, hlog]
  rw [← intervalIntegral.integral_of_le hsle]
  ring

theorem exponentialIntegral_exp_limit :
    Tendsto
      (fun s : ℝ ↦ s * Real.exp
        (∫ t in Set.Ioi s, Real.exp (-t) / t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := (continuous_exp.tendsto
    (-Real.eulerMascheroniConstant)).comp exponentialIntegral_log_limit
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change Real.exp (Real.log s +
      ∫ t in Set.Ioi s, Real.exp (-t) / t) = _
  rw [Real.exp_add, Real.exp_log hs]

theorem laplace_final_value_of_tendsto
    (f : ℝ → ℝ) (L C : ℝ)
    (hf : Measurable f) (hC : 0 ≤ C)
    (hbound : ∀ u : ℝ, 1 ≤ u → |f u| ≤ C)
    (hlim : Tendsto f atTop (nhds L)) :
    Tendsto
      (fun s : ℝ ↦ s * ∫ u in Set.Ioi 1, f u * Real.exp (-s * u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  let F : ℝ → ℝ → ℝ := fun s t ↦
    (Set.Ioi s).indicator (fun t ↦ f (t / s) * Real.exp (-t)) t
  let G : ℝ → ℝ := fun t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ L * Real.exp (-t)) t
  let B : ℝ → ℝ := fun t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ C * Real.exp (-t)) t
  have hBint : Integrable B := by
    have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
      integrableOn_exp_neg_Ioi 0
    have hmul : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-t)) (Set.Ioi 0) :=
      hexp.const_mul C
    simpa [B, integrable_indicator_iff measurableSet_Ioi] using hmul
  have hFmeas : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      AEStronglyMeasurable (F s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hcomp : Measurable (fun t : ℝ ↦ f (t / s)) :=
      hf.comp (measurable_id.div_const s)
    have hprod : Measurable (fun t : ℝ ↦
        f (t / s) * Real.exp (-t)) :=
      hcomp.mul ((continuous_exp.comp continuous_neg).measurable)
    exact hprod.aestronglyMeasurable.indicator measurableSet_Ioi
  have hFbound : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ t : ℝ, ‖F s t‖ ≤ B t := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with t
    by_cases hst : s < t
    · have hs0 : 0 < s := hs
      have ht0 : 0 < t := hs0.trans hst
      have hratio : 1 ≤ t / s := by
        rw [le_div_iff₀ hs0]
        simpa using hst.le
      have hfC := hbound (t / s) hratio
      have hstmem : t ∈ Set.Ioi s := hst
      have htmem : t ∈ Set.Ioi (0 : ℝ) := ht0
      change ‖(Set.Ioi s).indicator
          (fun v ↦ f (v / s) * Real.exp (-v)) t‖ ≤
        (Set.Ioi 0).indicator (fun v ↦ C * Real.exp (-v)) t
      rw [Set.indicator_of_mem hstmem, Set.indicator_of_mem htmem]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hfC (Real.exp_pos _).le
    · have hnot : t ∉ Set.Ioi s := hst
      change ‖(Set.Ioi s).indicator
          (fun v ↦ f (v / s) * Real.exp (-v)) t‖ ≤
        (Set.Ioi 0).indicator (fun v ↦ C * Real.exp (-v)) t
      rw [Set.indicator_of_notMem hnot, norm_zero]
      by_cases ht0 : 0 < t
      · have htmem : t ∈ Set.Ioi (0 : ℝ) := ht0
        rw [Set.indicator_of_mem htmem]
        positivity
      · have htmem : t ∉ Set.Ioi (0 : ℝ) := ht0
        rw [Set.indicator_of_notMem htmem]
  have hFlim : ∀ᵐ t : ℝ,
      Tendsto (fun s : ℝ ↦ F s t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G t)) := by
    filter_upwards with t
    by_cases ht : 0 < t
    · have hevent : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), s < t :=
        nhdsWithin_le_nhds (Iio_mem_nhds ht)
      have hratio : Tendsto (fun s : ℝ ↦ t / s)
          (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        simpa [div_eq_mul_inv] using
          tendsto_const_nhds.pos_mul_atTop ht tendsto_inv_nhdsGT_zero
      have hfpart := hlim.comp hratio
      have hconst : Tendsto (fun _s : ℝ ↦ Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-t))) :=
        tendsto_const_nhds
      have hprod := hfpart.mul hconst
      have hprod' : Tendsto
          (fun s : ℝ ↦ f (t / s) * Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (L * Real.exp (-t))) := hprod
      have hG : G t = L * Real.exp (-t) := by simp [G, ht]
      rw [hG]
      apply hprod'.congr'
      filter_upwards [hevent] with s hst
      simp [F, hst]
    · have ht0 : t ≤ 0 := le_of_not_gt ht
      have hevent : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < s :=
        self_mem_nhdsWithin
      have hzero : Tendsto (fun _s : ℝ ↦ (0 : ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_const_nhds
      have hzero' : G t = 0 := by simp [G, ht]
      rw [hzero']
      apply hzero.congr'
      filter_upwards [hevent] with s hs
      have hnot : ¬s < t := by linarith
      simp [F, hnot]
  have hint := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    B hFmeas hFbound hBint hFlim
  have hGint : (∫ t : ℝ, G t) = L := by
    have hGset : (∫ t : ℝ, G t) =
        ∫ t in Set.Ioi (0 : ℝ), L * Real.exp (-t) := by
      rw [← integral_indicator measurableSet_Ioi]
    rw [hGset, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  rw [hGint] at hint
  refine hint.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  have hsne : s ≠ 0 := hs0.ne'
  have hscale := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ f (t / s) * Real.exp (-t)) 1 hs0
  have hscale' :
      (∫ u in Set.Ioi (1 : ℝ), f u * Real.exp (-s * u)) =
        s⁻¹ * ∫ t in Set.Ioi s, f (t / s) * Real.exp (-t) := by
    simpa [hsne, smul_eq_mul] using hscale
  have hFset : (∫ t : ℝ, F s t) =
      ∫ t in Set.Ioi s, f (t / s) * Real.exp (-t) := by
    rw [← integral_indicator measurableSet_Ioi]
  rw [hFset]
  rw [hscale']
  simp [hsne]

end

end ErdosAverageCertificates

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology

namespace ErdosAverageCertificates

noncomputable section

theorem laplace_ode_solution
    {F : ℝ → ℝ}
    (hF : DifferentiableOn ℝ F (Set.Ioi 0))
    (hpos : ∀ s : ℝ, 0 < s → 0 < 1 + F s)
    (hode : ∀ s : ℝ, 0 < s →
      s * deriv F s + Real.exp (-s) * (1 + F s) = 0)
    (hinfty : Tendsto F atTop (nhds 0)) :
    ∀ s : ℝ, 0 < s →
      1 + F s = Real.exp
        (∫ t in Set.Ioi s, Real.exp (-t) / t) := by
  intro s hs
  have hlogDeriv : ∀ x ∈ Set.Ici s,
      HasDerivAt (fun y : ℝ ↦ Real.log (1 + F y))
        (-Real.exp (-x) / x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hs hx
    have hFx : DifferentiableAt ℝ F x :=
      hF.differentiableAt (Ioi_mem_nhds hx0)
    have hinner : HasDerivAt (fun y : ℝ ↦ 1 + F y) (deriv F x) x :=
      hFx.hasDerivAt.const_add 1
    have hlog := (Real.hasDerivAt_log (hpos x hx0).ne').comp x hinner
    have hxne : x ≠ 0 := hx0.ne'
    have hHne : 1 + F x ≠ 0 := (hpos x hx0).ne'
    have hratio : (1 + F x)⁻¹ * deriv F x = -Real.exp (-x) / x := by
      rw [inv_mul_eq_div]
      field_simp [hxne, hHne]
      nlinarith [hode x hx0]
    exact hlog.congr_deriv hratio
  have hlogLim : Tendsto (fun x : ℝ ↦ Real.log (1 + F x))
      atTop (nhds 0) := by
    have hinner : Tendsto (fun x : ℝ ↦ 1 + F x) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.add hinfty)
    change Tendsto (Real.log ∘ fun x : ℝ ↦ 1 + F x) atTop (nhds 0)
    simpa only [Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
  have hneg : ∀ x ∈ Set.Ioi s, -Real.exp (-x) / x ≤ 0 := by
    intro x hx
    have hx0 : 0 < x := hs.trans hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hx0.le
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonpos'
    hlogDeriv hneg hlogLim
  have hlogEq : Real.log (1 + F s) =
      ∫ t in Set.Ioi s, Real.exp (-t) / t := by
    have hrewrite : (fun x : ℝ ↦ -Real.exp (-x) / x) =
        fun x : ℝ ↦ -(Real.exp (-x) / x) := by
      funext x
      ring
    rw [hrewrite, integral_neg] at hint
    linarith
  rw [← hlogEq, Real.exp_log (hpos s hs)]

end

end ErdosAverageCertificates

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.DelayConstruction

open MeasureTheory Filter
open scoped Topology

noncomputable def kernel (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t - 1) / max 1 t

theorem kernel_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (kernel f) := by
  apply Continuous.div (hf.comp (continuous_id.sub continuous_const)) (continuous_const.max continuous_id)
  intro t
  change max (1 : ℝ) t ≠ 0
  have h := le_max_left (1 : ℝ) t
  linarith

noncomputable def stepApprox (σ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun u => 1 + σ * ∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t

theorem stepApprox_continuous (σ : ℝ) (n : ℕ) : Continuous (stepApprox σ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      have hk := kernel_continuous ih
      have hInt : Continuous (fun u : ℝ => ∫ t in (1 : ℝ)..u, kernel (stepApprox σ n) t) :=
        (intervalIntegral.differentiable_integral_of_continuous hk).continuous
      exact continuous_const.add (continuous_const.mul (hInt.comp (continuous_const.max continuous_id)))

theorem stepApprox_succ_stable (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    stepApprox σ (n + 1) u = stepApprox σ n u := by
  induction n generalizing u with
  | zero => simp only [Nat.cast_zero, zero_add] at hu; simp [stepApprox, max_eq_left hu]
  | succ n ih =>
      change 1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ (n + 1)) t) =
        1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t)
      apply congrArg (fun I : ℝ => 1 + σ * I)
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
      have hmax : max 1 u ≤ (n : ℝ) + 2 := by
        apply max_le
        · have hn0 := Nat.cast_nonneg (α := ℝ) n
          linarith
        · push_cast at hu
          linarith
      have htbound : t - 1 ≤ (n : ℝ) + 1 := by linarith [ht.2]
      unfold kernel
      rw [ih htbound]

theorem stepApprox_stable (σ : ℝ) {n m : ℕ} (hnm : n ≤ m) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 1) : stepApprox σ m u = stepApprox σ n u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      rw [stepApprox_succ_stable σ m, ih]
      have hcast : (n : ℝ) ≤ m := by exact_mod_cast hm
      linarith

noncomputable def delay (σ u : ℝ) : ℝ := stepApprox σ ⌈u⌉₊ u

theorem delay_eq_stepApprox (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    delay σ u = stepApprox σ n u := by
  unfold delay
  have hceil : u ≤ (⌈u⌉₊ : ℝ) + 1 := by have h := Nat.le_ceil u; linarith
  rcases le_total n ⌈u⌉₊ with h | h
  · exact stepApprox_stable σ h hu
  · exact (stepApprox_stable σ h hceil).symm

theorem delay_continuous (σ : ℝ) : Continuous (delay σ) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let n := ⌈u⌉₊ + 1
  have hu : u < (n : ℝ) + 1 := by have h := Nat.le_ceil u; dsimp [n]; push_cast; linarith
  have heq : delay σ =ᶠ[𝓝 u] stepApprox σ n := by
    filter_upwards [Iio_mem_nhds hu] with x hx
    exact delay_eq_stepApprox σ n hx.le
  exact (continuousAt_congr heq).mpr (stepApprox_continuous σ n).continuousAt

theorem delay_initial (σ : ℝ) {u : ℝ} (hu : u ≤ 1) : delay σ u = 1 := by
  rw [delay_eq_stepApprox σ 0 (by simpa using hu)]
  rfl

theorem delay_integral (σ u : ℝ) :
    delay σ u = 1 + σ * ∫ t in (1 : ℝ)..max 1 u, kernel (delay σ) t := by
  let n := ⌈u⌉₊
  have hu : u ≤ (n : ℝ) := Nat.le_ceil u
  rw [delay_eq_stepApprox σ (n + 1) (by push_cast; linarith)]
  change 1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t) = _
  apply congrArg (fun I : ℝ => 1 + σ * I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
  have hmax : max 1 u ≤ (n : ℝ) + 1 := max_le (by have hn0 := Nat.cast_nonneg (α := ℝ) n; linarith) (by linarith)
  have htbound : t - 1 ≤ (n : ℝ) + 1 := by linarith [ht.2]
  unfold kernel
  rw [delay_eq_stepApprox σ n htbound]

theorem delay_integral_of_one_le (σ : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    delay σ u = 1 + σ * ∫ t in (1 : ℝ)..u, delay σ (t - 1) / t := by
  rw [delay_integral σ u, max_eq_right hu]
  apply congrArg (fun I : ℝ => 1 + σ * I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hu] at ht
  simp only [kernel, max_eq_right ht.1]

theorem delay_hasDerivAt (σ : ℝ) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (delay σ) (σ * delay σ (u - 1) / u) u := by
  have hk := kernel_continuous (delay_continuous σ)
  have hInt := intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 1 u)
    hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hPrim := (hInt.const_mul σ).const_add 1
  have heq : delay σ =ᶠ[𝓝 u] (fun x => 1 + σ * ∫ t in (1 : ℝ)..x, kernel (delay σ) t) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [delay_integral σ x, max_eq_right hx.le]
  have hD := hPrim.congr_of_eventuallyEq heq
  simpa only [kernel, max_eq_right hu.le, mul_div_assoc] using hD

end NumberTheoryLean.DelayConstruction

end

section

namespace NumberTheoryLean.DelayUniqueness

theorem shifted_unique_upto (σ : ℝ) (F G : ℝ → ℝ)
    (hFinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → F u = 1)
    (hGinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → G u = 1)
    (hFrec : ∀ u : ℝ, 2 < u → F u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, F t / t)
    (hGrec : ∀ u : ℝ, 2 < u → G u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, G t / t)
    (n : ℕ) : ∀ u : ℝ, 1 ≤ u → u ≤ (n : ℝ) + 2 → F u = G u := by
  induction n with
  | zero =>
      intro u hu1 hu2
      have hu : u ≤ 2 := by simpa only [Nat.cast_zero, zero_add] using hu2
      rw [hFinit u hu1 hu, hGinit u hu1 hu]
  | succ n ih =>
      intro u hu1 hun
      by_cases hu2 : u ≤ 2
      · rw [hFinit u hu1 hu2, hGinit u hu1 hu2]
      · have hu : 2 < u := lt_of_not_ge hu2
        rw [hFrec u hu, hGrec u hu]
        apply congrArg (fun I : ℝ => 1 + σ * I)
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at ht
        change F t / t = G t / t
        rw [ih t ht.1 (by push_cast at hun; linarith [ht.2])]

theorem shifted_unique (σ : ℝ) (F G : ℝ → ℝ)
    (hFinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → F u = 1)
    (hGinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → G u = 1)
    (hFrec : ∀ u : ℝ, 2 < u → F u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, F t / t)
    (hGrec : ∀ u : ℝ, 2 < u → G u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, G t / t)
    {u : ℝ} (hu : 1 ≤ u) : F u = G u := by
  apply shifted_unique_upto σ F G hFinit hGinit hFrec hGrec ⌈u⌉₊ u hu
  have h := Nat.le_ceil u
  linarith

end NumberTheoryLean.DelayUniqueness

end

section

namespace NumberTheoryLean.Dickman

open MeasureTheory Filter
open scoped Topology

noncomputable def rho : ℝ → ℝ := DelayConstruction.delay (-1)

theorem rho_continuous : Continuous rho := DelayConstruction.delay_continuous (-1)

theorem rho_initial {u : ℝ} (hu : u ≤ 1) : rho u = 1 := DelayConstruction.delay_initial (-1) hu

theorem rho_hasDerivAt {u : ℝ} (hu : 1 < u) :
    HasDerivAt rho (-rho (u - 1) / u) u := by
  simpa only [rho, neg_one_mul] using DelayConstruction.delay_hasDerivAt (-1) hu

theorem rho_integral {u : ℝ} (hu : 1 ≤ u) :
    rho u = 1 - ∫ t in (1 : ℝ)..u, rho (t - 1) / t := by
  simpa only [rho, neg_one_mul, sub_eq_add_neg] using DelayConstruction.delay_integral_of_one_le (-1) hu

theorem rho_first_interval {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) : rho u = 1 - Real.log u := by
  rw [rho_integral hu1]
  have hInt : (∫ t in (1 : ℝ)..u, rho (t - 1) / t) = ∫ t in (1 : ℝ)..u, 1 / t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu1] at ht
    change rho (t - 1) / t = 1 / t
    rw [rho_initial (by linarith [ht.2])]
  rw [hInt, integral_one_div_of_pos (by norm_num) (by linarith), div_one]

noncomputable def primitive (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, rho t

theorem primitive_continuous : Continuous primitive :=
  (intervalIntegral.differentiable_integral_of_continuous rho_continuous).continuous

theorem primitive_hasDerivAt (u : ℝ) : HasDerivAt primitive (rho u) u :=
  intervalIntegral.integral_hasDerivAt_right (rho_continuous.intervalIntegrable 0 u)
    rho_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter rho_continuous.continuousAt

noncomputable def identityDifference (u : ℝ) : ℝ := u * rho u - (primitive u - primitive (u - 1))

theorem identityDifference_continuous : Continuous identityDifference :=
  (continuous_id.mul rho_continuous).sub (primitive_continuous.sub
    (primitive_continuous.comp (continuous_id.sub continuous_const)))

theorem identityDifference_hasDerivAt {u : ℝ} (hu : 1 < u) :
    HasDerivAt identityDifference 0 u := by
  have hProd := (hasDerivAt_id u).mul (rho_hasDerivAt hu)
  have hShift := (primitive_hasDerivAt (u - 1)).comp u ((hasDerivAt_id u).sub_const 1)
  have hDiff := hProd.sub ((primitive_hasDerivAt u).sub hShift)
  have hvalue : (1 * rho u + id u * (-rho (u - 1) / u) - (rho u - rho (u - 1) * 1)) = 0 := by
    dsimp only [id_eq]
    field_simp
    ring
  rw [hvalue] at hDiff
  convert! hDiff using 1

theorem identityDifference_one : identityDifference 1 = 0 := by
  have hp1 : primitive 1 = 1 := by
    unfold primitive
    calc
      (∫ t in (0 : ℝ)..1, rho t) = ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact rho_initial ht.2
      _ = 1 := by simp
  have hp0 : primitive 0 = 0 := by simp [primitive]
  simp only [identityDifference, rho_initial (le_refl 1), one_mul, sub_self, hp1, hp0, sub_zero]

theorem rho_unit_integral {u : ℝ} (hu : 1 ≤ u) :
    u * rho u = ∫ t in u - 1..u, rho t := by
  have hzero : identityDifference u = 0 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
      identityDifference_continuous.continuousOn
      (fun x hx => identityDifference_hasDerivAt hx.1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 1 u)
    simpa only [intervalIntegral.integral_zero, identityDifference_one, sub_zero] using hFTC.symm
  have hInt := intervalIntegral.integral_add_adjacent_intervals
    (rho_continuous.intervalIntegrable (μ := volume) 0 (u - 1)) (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
  change primitive (u - 1) + (∫ t in u - 1..u, rho t) = primitive u at hInt
  unfold identityDifference at hzero
  linarith

theorem rho_antitone_segment (b : ℝ)
    (hprev : ∀ t : ℝ, 0 ≤ t → t ≤ b - 1 → 0 ≤ rho t) : AntitoneOn rho (Set.Icc 1 b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 1 b) rho_continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (rho_hasDerivAt hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(rho_hasDerivAt hx.1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hprev (x - 1) (by linarith [hx.1])
      (by linarith [hx.2]))) (by linarith [hx.1])

theorem rho_nonneg_upto (n : ℕ) : ∀ u : ℝ, 0 ≤ u → u ≤ (n : ℝ) + 1 → 0 ≤ rho u := by
  induction n with
  | zero =>
      intro u _ hu
      rw [rho_initial (by simpa only [Nat.cast_zero, zero_add] using hu)]
      norm_num
  | succ n ih =>
      intro u hu0 hu
      have hub : u ≤ (n : ℝ) + 2 := by push_cast at hu; linarith
      have hmono : AntitoneOn rho (Set.Icc 1 ((n : ℝ) + 2)) :=
        rho_antitone_segment _ (fun t ht0 htb => ih t ht0 (by linarith))
      by_cases hu1 : u ≤ 1
      · rw [rho_initial hu1]; norm_num
      · have hu1' : 1 < u := lt_of_not_ge hu1
        have hpoint : ∀ t ∈ Set.Icc (u - 1) u, rho u ≤ rho t := by
          intro t ht
          by_cases ht1 : 1 ≤ t
          · exact hmono ⟨ht1, ht.2.trans hub⟩ ⟨hu1'.le, hub⟩ ht.2
          · rw [rho_initial (le_of_not_ge ht1)]
            have h := hmono ⟨le_rfl, by linarith⟩ ⟨hu1'.le, hub⟩ hu1'.le
            simpa only [rho_initial (le_refl 1)] using h
        have hint := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho u) volume (u - 1) u)
          (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u) hpoint
        have hconst : (∫ _t in u - 1..u, rho u) = rho u := by simp
        rw [hconst, ← rho_unit_integral hu1'.le] at hint
        have hprod : 0 ≤ (u - 1) * rho u := by nlinarith
        exact nonneg_of_mul_nonneg_right hprod (by linarith)

theorem rho_nonneg (u : ℝ) : 0 ≤ rho u := by
  by_cases hu : u ≤ 1
  · rw [rho_initial hu]; norm_num
  · apply rho_nonneg_upto ⌈u⌉₊ u (by linarith)
    have h := Nat.le_ceil u
    linarith

theorem rho_antitone : Antitone rho := by
  intro x y hxy
  by_cases hy : y ≤ 1
  · rw [rho_initial hy, rho_initial (hxy.trans hy)]
  · have hy1 : 1 < y := lt_of_not_ge hy
    have hmono := rho_antitone_segment y (fun t _ _ => rho_nonneg t)
    by_cases hx : x ≤ 1
    · rw [rho_initial hx]
      have h := hmono ⟨le_rfl, hy1.le⟩ ⟨hy1.le, le_rfl⟩ hy1.le
      simpa only [rho_initial (le_refl 1)] using h
    · exact hmono ⟨le_of_not_ge hx, hxy⟩ ⟨hy1.le, le_rfl⟩ hxy

theorem rho_half_step {u : ℝ} (hu : 1 ≤ u) : rho (u - 1 / 2) ≤ 2 * u * rho u := by
  have hconst := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u - 1 / 2)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho (u - 1 / 2)) volume (u - 1) (u - 1 / 2))
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) (u - 1 / 2))
    (fun t ht => rho_antitone ht.2)
  have hvalue : (∫ _t in u - 1..u - 1 / 2, rho (u - 1 / 2)) = (1 / 2 : ℝ) * rho (u - 1 / 2) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hvalue] at hconst
  have hsub := intervalIntegral.integral_mono_interval (μ := volume)
    (a := u - 1) (b := u - 1 / 2) (c := u - 1) (d := u)
    le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall (fun t => rho_nonneg t))
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
  rw [← rho_unit_integral hu] at hsub
  nlinarith

theorem rho_lower_comparison {u : ℝ} (hu : 2 ≤ u) : rho (u - 1) ≤ 4 * u ^ 2 * rho u := by
  have h1 := rho_half_step (u := u) (by linarith)
  have h2 := rho_half_step (u := u - 1 / 2) (by linarith)
  have harg : u - 1 / 2 - 1 / 2 = u - 1 := by ring
  rw [harg] at h2
  calc
    rho (u - 1) ≤ 2 * (u - 1 / 2) * rho (u - 1 / 2) := h2
    _ ≤ 2 * (u - 1 / 2) * (2 * u * rho u) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (4 * u * (u - 1 / 2)) * rho u := by ring
    _ ≤ 4 * u ^ 2 * rho u := mul_le_mul_of_nonneg_right (by nlinarith) (rho_nonneg u)

theorem rho_pos_initial {u : ℝ} (hu : u ≤ 2) : 0 < rho u := by
  by_cases hu1 : u ≤ 1
  · rw [rho_initial hu1]; norm_num
  · have hu1' : 1 < u := lt_of_not_ge hu1
    rw [rho_first_interval hu1'.le hu]
    have hlog2 : Real.log 2 < 1 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
      simpa only [Real.log_exp] using h
    have hlogu := Real.log_le_log (show 0 < u by linarith) hu
    linarith

theorem rho_pos_upto (n : ℕ) : ∀ u : ℝ, u ≤ (n : ℝ) + 2 → 0 < rho u := by
  induction n with
  | zero => intro u hu; exact rho_pos_initial (by simpa only [Nat.cast_zero, zero_add] using hu)
  | succ n ih =>
      intro u hu
      by_cases hu2 : u ≤ 2
      · exact rho_pos_initial hu2
      · have hu2' : 2 < u := lt_of_not_ge hu2
        have hprev : 0 < rho (u - 1) := ih (u - 1) (by push_cast at hu; linarith)
        have hbound := rho_lower_comparison hu2'.le
        by_contra hnot
        have hnonpos : rho u ≤ 0 := le_of_not_gt hnot
        have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * u ^ 2 by positivity) hnonpos
        linarith

theorem rho_pos (u : ℝ) : 0 < rho u := by
  apply rho_pos_upto ⌈u⌉₊ u
  have h := Nat.le_ceil u
  linarith

theorem rho_upper_comparison {u : ℝ} (hu : 1 ≤ u) : u * rho u ≤ rho (u - 1) := by
  have hInt := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho (u - 1)) volume (u - 1) u)
    (fun t ht => rho_antitone ht.1)
  have hconst : (∫ _t in u - 1..u, rho (u - 1)) = rho (u - 1) := by simp
  rw [hconst, ← rho_unit_integral hu] at hInt
  exact hInt

end NumberTheoryLean.Dickman

end

section

namespace NumberTheoryLean.DickmanDecay

open MeasureTheory Filter
open scoped Topology
open Dickman

noncomputable def hazard (u : ℝ) : ℝ := rho (u - 1) / (u * rho u)

theorem hazard_eq_neg_deriv {u : ℝ} (hu : 1 < u) : hazard u = -deriv rho u / rho u := by
  rw [(rho_hasDerivAt hu).deriv]
  unfold hazard
  field_simp

theorem hazard_ge_one {u : ℝ} (hu : 2 ≤ u) : 1 ≤ hazard u := by
  unfold hazard
  apply (le_div_iff₀ (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  simpa only [one_mul] using rho_upper_comparison (u := u) (by linarith)

theorem deriv_le_of_hazard {u rate : ℝ} (hu : 1 < u) (hrate : rate ≤ hazard u) :
    deriv rho u ≤ -rate * rho u := by
  rw [hazard_eq_neg_deriv hu] at hrate
  have h := (le_div_iff₀ (rho_pos u)).mp hrate
  linarith

theorem rho_exponential_comparison (T rate a b : ℝ) (hT : 2 ≤ T)
    (htail : ∀ t : ℝ, T ≤ t → rate ≤ hazard t) (ha : T ≤ a) (hab : a ≤ b) :
    rho b ≤ rho a * Real.exp (-rate * (b - a)) := by
  let H : ℝ → ℝ := fun t => Real.exp (rate * t) * rho t
  have hCont : Continuous H :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul rho_continuous
  have hDeriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt H (Real.exp (rate * t) * (deriv rho t + rate * rho t)) t := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hExp := ((hasDerivAt_id t).const_mul rate).exp
    have hRho := (rho_hasDerivAt ht1).differentiableAt.hasDerivAt
    have hProd := hExp.mul hRho
    convert! hProd using 1
    simp only [id_eq, mul_one]
    ring
  have hMono : AntitoneOn H (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hCont.continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hDeriv t ht).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hd := deriv_le_of_hazard (u := t) (rate := rate) (by linarith [ht.1]) (htail t (by linarith [ht.1]))
      linarith
  have hHb : H b ≤ H a := hMono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hQ : rho b ≤ Real.exp (rate * a) * rho a / Real.exp (rate * b) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    dsimp [H] at hHb
    nlinarith
  calc
    rho b ≤ Real.exp (rate * a) * rho a / Real.exp (rate * b) := hQ
    _ = rho a * (Real.exp (rate * a) / Real.exp (rate * b)) := by ring
    _ = rho a * Real.exp (-rate * (b - a)) := by rw [← Real.exp_sub]; congr 1; congr 1; ring

theorem unit_exponential_integral (rate u : ℝ) (hrate : rate ≠ 0) :
    (∫ t in u - 1..u, Real.exp (-rate * (t - (u - 1)))) = (1 - Real.exp (-rate)) / rate := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => Real.exp (-rate * t)) (u - 1)]
  simp only [sub_self, sub_sub_cancel]
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hrate), integral_exp]
  simp only [mul_zero, mul_one, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

theorem hazard_bootstrap (T rate u : ℝ) (hT : 2 ≤ T) (hrate : 0 < rate)
    (htail : ∀ t : ℝ, T ≤ t → rate ≤ hazard t) (hu : T + 1 ≤ u) :
    rate / (1 - Real.exp (-rate)) ≤ hazard u := by
  have hu1 : 1 ≤ u := by linarith
  have hcomp : ∀ t ∈ Set.Icc (u - 1) u,
      rho t ≤ rho (u - 1) * Real.exp (-rate * (t - (u - 1))) := by
    intro t ht
    exact rho_exponential_comparison T rate (u - 1) t hT htail (by linarith) ht.1
  have hCont : Continuous (fun t : ℝ => rho (u - 1) * Real.exp (-rate * (t - (u - 1)))) := by fun_prop
  have hInt := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
    (hCont.intervalIntegrable (μ := volume) (u - 1) u) hcomp
  rw [← rho_unit_integral hu1, intervalIntegral.integral_const_mul,
    unit_exponential_integral rate u (ne_of_gt hrate)] at hInt
  have he : 0 < 1 - Real.exp (-rate) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold hazard
  apply (div_le_div_iff₀ he (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  rw [← mul_div_assoc] at hInt
  have hmul := (le_div_iff₀ hrate).mp hInt
  nlinarith

theorem bootstrap_uniform_gain (L rate : ℝ) (hrate1 : 1 ≤ rate) (hrateL : rate ≤ L) :
    rate + Real.exp (-L) ≤ rate / (1 - Real.exp (-rate)) := by
  have hrate0 : 0 < rate := by linarith
  have he0 : 0 < Real.exp (-rate) := Real.exp_pos _
  have hd0 : 0 < Real.exp (-L) := Real.exp_pos _
  have hle : Real.exp (-L) ≤ Real.exp (-rate) := Real.exp_le_exp.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-rate) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  apply (le_div_iff₀ hden).mpr
  nlinarith [mul_nonneg (show 0 ≤ rate - 1 by linarith) he0.le, mul_nonneg hd0.le he0.le]

theorem hazard_step_bound (L : ℝ) (hL : 1 ≤ L) (n : ℕ) :
    ∀ u : ℝ, (n : ℝ) + 2 ≤ u →
      min L (1 + (n : ℝ) * Real.exp (-L)) ≤ hazard u := by
  induction n with
  | zero =>
      intro u hu
      simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_right hL]
      exact hazard_ge_one (by simpa only [Nat.cast_zero, zero_add] using hu)
  | succ n ih =>
      intro u hu
      let d := Real.exp (-L)
      let rate := min L (1 + (n : ℝ) * d)
      have hd : 0 < d := Real.exp_pos _
      have hr1 : 1 ≤ rate := le_min hL (by have hn := Nat.cast_nonneg (α := ℝ) n; nlinarith)
      have hrL : rate ≤ L := min_le_left _ _
      have htail : ∀ t : ℝ, (n : ℝ) + 2 ≤ t → rate ≤ hazard t := fun t ht => ih t ht
      have hboost := hazard_bootstrap ((n : ℝ) + 2) rate u
        (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith) (by linarith) htail
        (by push_cast at hu; linarith)
      have hgain := bootstrap_uniform_gain L rate hr1 hrL
      have hstep : min L (1 + ((n + 1 : ℕ) : ℝ) * d) ≤ rate + d := by
        by_cases hcase : L ≤ 1 + (n : ℝ) * d
        · have hr : rate = L := min_eq_left hcase
          rw [hr]
          exact (min_le_left _ _).trans (by linarith)
        · have hr : rate = 1 + (n : ℝ) * d := min_eq_right (le_of_not_ge hcase)
          rw [hr]
          have hm := min_le_right L (1 + ((n + 1 : ℕ) : ℝ) * d)
          push_cast at hm ⊢
          linarith
      exact hstep.trans (hgain.trans hboost)

theorem exists_hazard_tail (rate : ℝ) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ u : ℝ, T ≤ u → rate ≤ hazard u := by
  let L := max 1 rate
  let d := Real.exp (-L)
  have hL : 1 ≤ L := le_max_left _ _
  have hd : 0 < d := Real.exp_pos _
  obtain ⟨n, hn⟩ := exists_nat_ge ((L - 1) / d)
  have hreach : L ≤ 1 + (n : ℝ) * d := by
    have h := (div_le_iff₀ hd).mp hn
    linarith
  refine ⟨(n : ℝ) + 2, by have h := Nat.cast_nonneg (α := ℝ) n; linarith, ?_⟩
  intro u hu
  have h := hazard_step_bound L hL n u hu
  rw [min_eq_left hreach] at h
  exact (le_max_right 1 rate).trans h

theorem rho_exponential_majorant (rate : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, 2 ≤ T ∧ ∀ u : ℝ, T ≤ u →
      rho u ≤ C * Real.exp (-rate * u) := by
  obtain ⟨T, hT, htail⟩ := exists_hazard_tail rate
  refine ⟨rho T * Real.exp (rate * T), mul_pos (rho_pos T) (Real.exp_pos _), T, hT, ?_⟩
  intro u hu
  have h := rho_exponential_comparison T rate T u hT htail le_rfl hu
  have heq : Real.exp (-rate * (u - T)) = Real.exp (rate * T) * Real.exp (-rate * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq] at h
  simpa only [mul_assoc] using h

theorem rho_faster_than_exponential (rate : ℝ) :
    Tendsto (fun u : ℝ => Real.exp (rate * u) * rho u) atTop (𝓝 0) := by
  obtain ⟨C, hC, T, _, hbound⟩ := rho_exponential_majorant (rate + 1)
  have hUpper : (fun u : ℝ => Real.exp (rate * u) * rho u) ≤ᶠ[atTop]
      (fun u => C * Real.exp (-u)) := by
    apply eventually_atTop.mpr
    refine ⟨T, ?_⟩
    intro u hu
    have h := mul_le_mul_of_nonneg_left (hbound u hu) (Real.exp_pos (rate * u)).le
    have heq : Real.exp (rate * u) * (C * Real.exp (-(rate + 1) * u)) = C * Real.exp (-u) := by
      calc
        _ = C * (Real.exp (rate * u) * Real.exp (-(rate + 1) * u)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 1; congr 1; ring
    rw [heq] at h
    exact h
  have hLower : (0 : ℝ → ℝ) ≤ᶠ[atTop] (fun u : ℝ => Real.exp (rate * u) * rho u) :=
    Filter.Eventually.of_forall (fun u => mul_nonneg (Real.exp_pos _).le (rho_nonneg u))
  have hLimit : Tendsto (fun u : ℝ => C * Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  exact squeeze_zero' hLower hUpper hLimit

theorem rho_tendsto_zero : Tendsto rho atTop (𝓝 0) := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using rho_faster_than_exponential 0

end NumberTheoryLean.DickmanDecay

end

section

namespace NumberTheoryLean.DickmanFiniteDecay

open Dickman

end NumberTheoryLean.DickmanFiniteDecay

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.LinearSieveFunctions

open MeasureTheory Filter
open scoped Topology

noncomputable def plus : ℝ → ℝ := DelayConstruction.delay 1

theorem plus_continuous : Continuous plus := DelayConstruction.delay_continuous 1

theorem plus_initial {u : ℝ} (hu : u ≤ 1) : plus u = 1 := DelayConstruction.delay_initial 1 hu

noncomputable def f (A s : ℝ) : ℝ :=
  if s ≤ 2 then 0 else A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s)

noncomputable def F (A s : ℝ) : ℝ :=
  A * (plus (s - 1) + Dickman.rho (s - 1)) / (2 * s)

theorem f_initial (A : ℝ) {s : ℝ} (hs : s ≤ 2) : f A s = 0 := by simp only [f, if_pos hs]

theorem f_eq_difference (A s : ℝ) :
    f A s = A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s) := by
  by_cases hs : s ≤ 2
  · rw [f_initial A hs, plus_initial (by linarith), Dickman.rho_initial (by linarith)]
    simp
  · simp only [f, if_neg hs]

theorem plus_add_rho_initial {u : ℝ} (hu : u ≤ 2) : plus u + Dickman.rho u = 2 := by
  change DelayConstruction.delay 1 u + DelayConstruction.delay (-1) u = 2
  rw [DelayConstruction.delay_eq_stepApprox 1 1 (by norm_num; exact hu),
    DelayConstruction.delay_eq_stepApprox (-1) 1 (by norm_num; exact hu)]
  simp only [DelayConstruction.stepApprox, DelayConstruction.kernel, one_mul, neg_one_mul]
  ring

theorem mass_f (A : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * f A s = (A / 2) * (plus (s - 1) - Dickman.rho (s - 1)) := by
  rw [f_eq_difference]
  field_simp

theorem mass_F (A : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * F A s = (A / 2) * (plus (s - 1) + Dickman.rho (s - 1)) := by
  unfold F
  field_simp

theorem F_initial (A : ℝ) {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) : F A s = A / s := by
  unfold F
  rw [plus_add_rho_initial (by linarith)]
  field_simp

theorem f_continuousAt_of_ne_zero (A : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (f A) s := by
  have hnum : Continuous (fun x : ℝ => A * (plus (x - 1) - Dickman.rho (x - 1))) :=
    continuous_const.mul ((plus_continuous.comp (continuous_id.sub continuous_const)).sub
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  have hraw : ContinuousAt (fun x : ℝ => A * (plus (x - 1) - Dickman.rho (x - 1)) / (2 * x)) s :=
    hnum.continuousAt.div (continuous_const.mul continuous_id).continuousAt (by exact mul_ne_zero (by norm_num) hs)
  exact (continuousAt_congr (Filter.Eventually.of_forall (f_eq_difference A))).mpr hraw

theorem f_continuous (A : ℝ) : Continuous (f A) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 0
  · subst s
    have heq : f A =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)] with x hx
      exact f_initial A hx.le
    exact (continuousAt_congr heq).mpr continuous_const.continuousAt
  · exact f_continuousAt_of_ne_zero A hs

theorem F_continuousAt (A : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (F A) s := by
  have hnum : Continuous (fun x : ℝ => A * (plus (x - 1) + Dickman.rho (x - 1))) :=
    continuous_const.mul ((plus_continuous.comp (continuous_id.sub continuous_const)).add
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  exact hnum.continuousAt.div (continuous_const.mul continuous_id).continuousAt (mul_ne_zero (by norm_num) hs)

theorem gap_identity (A : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    F A s - f A s = A * Dickman.rho (s - 1) / s := by
  rw [f_eq_difference]
  unfold F
  have hs0 : s ≠ 0 := by linarith
  field_simp
  ring

theorem mass_f_hasDerivAt (A : ℝ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * f A x) (F A (s - 1)) s := by
  have hp : HasDerivAt plus (plus (s - 1 - 1) / (s - 1)) (s - 1) := by
    simpa only [plus, one_mul] using DelayConstruction.delay_hasDerivAt 1 (u := s - 1) (by linarith)
  have hpShift := hp.comp s ((hasDerivAt_id s).sub_const 1)
  have hrShift := (Dickman.rho_hasDerivAt (u := s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have hraw := (hpShift.sub hrShift).const_mul (A / 2)
  have heq : (fun x => x * f A x) =ᶠ[𝓝 s]
      (fun x => (A / 2) * (plus (x - 1) - Dickman.rho (x - 1))) := by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mass_f A (ne_of_gt hx)
  have hd := hraw.congr_of_eventuallyEq heq
  convert! hd using 1
  unfold F
  field_simp
  ring

theorem mass_F_hasDerivAt (A : ℝ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * F A x) (f A (s - 1)) s := by
  have hp : HasDerivAt plus (plus (s - 1 - 1) / (s - 1)) (s - 1) := by
    simpa only [plus, one_mul] using DelayConstruction.delay_hasDerivAt 1 (u := s - 1) (by linarith)
  have hpShift := hp.comp s ((hasDerivAt_id s).sub_const 1)
  have hrShift := (Dickman.rho_hasDerivAt (u := s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have hraw := (hpShift.add hrShift).const_mul (A / 2)
  have heq : (fun x => x * F A x) =ᶠ[𝓝 s]
      (fun x => (A / 2) * (plus (x - 1) + Dickman.rho (x - 1))) := by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mass_F A (ne_of_gt hx)
  have hd := hraw.congr_of_eventuallyEq heq
  convert! hd using 1
  rw [f_eq_difference]
  field_simp
  ring

theorem F_continuousOn (A : ℝ) : ContinuousOn (F A) (Set.Ioi 0) := by
  intro s hs
  exact (F_continuousAt A (ne_of_gt hs)).continuousWithinAt



theorem gap_pos {A s : ℝ} (hA : 0 < A) (hs : 1 ≤ s) : 0 < F A s - f A s := by
  rw [gap_identity A hs]
  exact div_pos (mul_pos hA (Dickman.rho_pos _)) (by linarith)

end NumberTheoryLean.LinearSieveFunctions

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open scoped Interval
open MeasureTheory
open Filter

namespace ErdosAverageCertificates

noncomputable section

noncomputable def buchstabStage : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, u =>
      if u ≤ 2 then 1
      else 1 + ∫ t in 1..u - 1, buchstabStage n t / t

@[simp] theorem buchstabStage_zero (u : ℝ) : buchstabStage 0 u = 1 := rfl

theorem buchstabStage_succ_eq_integral {n : ℕ} {u : ℝ} (hu : 2 < u) :
    buchstabStage (n + 1) u =
      1 + ∫ t in 1..u - 1, buchstabStage n t / t := by
  rw [buchstabStage, if_neg (not_le_of_gt hu)]

theorem buchstabStage_succ_eq_stage {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    buchstabStage (n + 1) u = buchstabStage n u := by
  induction n generalizing u with
  | zero =>
      have hu2 : u ≤ 2 := by simpa using hun
      simp [buchstabStage, hu2]
  | succ n ih =>
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · have hu2' : 2 < u := lt_of_not_ge hu2
        rw [buchstabStage_succ_eq_integral hu2',
          buchstabStage_succ_eq_integral hu2']
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
          simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
        have htupper : t ≤ n + 2 := by
          norm_num at hun ⊢
          linarith [ht'.2]
        change buchstabStage (n + 1) t / t = buchstabStage n t / t
        rw [ih ht'.1 htupper]

theorem buchstabStage_eq_of_le {m n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hum : u ≤ m + 2) (hmn : m ≤ n) :
    buchstabStage n u = buchstabStage m u := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      have hun : u ≤ n + 2 := by
        exact hum.trans (by exact_mod_cast Nat.add_le_add_right hmn 2)
      rw [buchstabStage_succ_eq_stage hu1 hun, ih]

noncomputable def buchstabAux (u : ℝ) : ℝ :=
  if u < 1 then 0 else buchstabStage ⌈u⌉₊ u

noncomputable def buchstabFunction (u : ℝ) : ℝ :=
  if u < 1 then 0 else buchstabAux u / u

theorem buchstabAux_eq_stage {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    buchstabAux u = buchstabStage n u := by
  rw [buchstabAux, if_neg (not_lt_of_ge hu1)]
  let k : ℕ := max ⌈u⌉₊ n
  have huceil : u ≤ (⌈u⌉₊ : ℝ) + 2 :=
    (Nat.le_ceil u).trans (by norm_num)
  have hceilk : ⌈u⌉₊ ≤ k := le_max_left _ _
  have hnk : n ≤ k := le_max_right _ _
  calc
    buchstabStage ⌈u⌉₊ u = buchstabStage k u :=
      (buchstabStage_eq_of_le hu1 huceil hceilk).symm
    _ = buchstabStage n u := buchstabStage_eq_of_le hu1 hun hnk

theorem buchstabFunction_eq_aux_div {u : ℝ} (hu : 1 ≤ u) :
    buchstabFunction u = buchstabAux u / u := by
  rw [buchstabFunction, if_neg (not_lt_of_ge hu)]

theorem buchstabAux_eq_one {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    buchstabAux u = 1 := by
  simpa using buchstabAux_eq_stage (n := 0) hu1 (by simpa using hu2)

theorem buchstabFunction_eq_inv {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    buchstabFunction u = u⁻¹ := by
  rw [buchstabFunction_eq_aux_div hu1, buchstabAux_eq_one hu1 hu2]
  exact one_div u

theorem mul_buchstabFunction {u : ℝ} (hu : 1 ≤ u) :
    u * buchstabFunction u = buchstabAux u := by
  rw [buchstabFunction_eq_aux_div hu]
  field_simp [show u ≠ 0 by linarith]

theorem buchstabAux_eq_one_add_integral {u : ℝ} (hu : 2 < u) :
    buchstabAux u = 1 + ∫ t in 1..u - 1, buchstabFunction t := by
  let n : ℕ := ⌈u⌉₊
  have hu1 : 1 ≤ u := by linarith
  have hun : u ≤ ((n + 1 : ℕ) : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    norm_num at hceil ⊢
    linarith
  rw [buchstabAux_eq_stage hu1 hun,
    buchstabStage_succ_eq_integral hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  have htn : t ≤ (n : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    linarith [ht'.2]
  change buchstabStage n t / t = buchstabFunction t
  rw [← buchstabAux_eq_stage ht'.1 htn,
    ← buchstabFunction_eq_aux_div ht'.1]

private noncomputable def buchstabStageIntegrand (n : ℕ) (t : ℝ) : ℝ :=
  buchstabStage n (max t 1) / max t 1

private theorem integral_buchstabStageIntegrand_eq {n : ℕ} {u : ℝ}
    (hu : 2 ≤ u) :
    (∫ t in 1..u - 1, buchstabStageIntegrand n t) =
      ∫ t in 1..u - 1, buchstabStage n t / t := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  simp [buchstabStageIntegrand, max_eq_left ht'.1]

private theorem continuous_buchstabStage : ∀ n : ℕ,
    Continuous (buchstabStage n)
  | 0 => by exact continuous_const
  | n + 1 => by
      have hstage := continuous_buchstabStage n
      have hmax : Continuous (fun t : ℝ ↦ max t 1) :=
        continuous_id.max continuous_const
      have hmax0 : ∀ t : ℝ, max t 1 ≠ 0 := fun t ↦ by
        have : (1 : ℝ) ≤ max t 1 := le_max_right _ _
        linarith
      have hint : Continuous (buchstabStageIntegrand n) := by
        unfold buchstabStageIntegrand
        exact (hstage.comp hmax).div hmax (hmax0)
      have hright : Continuous (fun u : ℝ ↦
          1 + ∫ t in 1..u - 1, buchstabStageIntegrand n t) := by
        have hprimitive : Continuous (fun v : ℝ ↦
            ∫ t in 1..v, buchstabStageIntegrand n t) :=
          (intervalIntegral.differentiable_integral_of_continuous hint).continuous
        exact continuous_const.add
          (hprimitive.comp (continuous_id.sub continuous_const))
      rw [show buchstabStage (n + 1) = fun u : ℝ ↦
          if u ≤ 2 then 1
          else 1 + ∫ t in 1..u - 1, buchstabStageIntegrand n t by
        funext u
        by_cases hu : u ≤ 2
        · simp [buchstabStage, hu]
        · rw [buchstabStage, if_neg hu,
            integral_buchstabStageIntegrand_eq (le_of_not_ge hu)]
          simp [hu] ]
      apply continuous_if_le continuous_id continuous_const
      · exact continuous_const.continuousOn
      · exact hright.continuousOn
      · rintro u rfl
        norm_num

theorem continuousOn_buchstabAux : ContinuousOn buchstabAux (Set.Ici 1) := by
  intro u hu
  let n : ℕ := ⌈u⌉₊
  have huBound : u < (n : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    linarith
  have hlocal : ∀ᶠ v in nhdsWithin u (Set.Ici (1 : ℝ)),
      buchstabAux v = buchstabStage n v := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds huBound),
      eventually_mem_nhdsWithin] with v hvBound hv1
    exact buchstabAux_eq_stage hv1 hvBound.le
  exact (continuous_buchstabStage n).continuousAt.continuousWithinAt.congr_of_eventuallyEq
    hlocal (buchstabAux_eq_stage hu huBound.le)

theorem continuousOn_buchstabFunction :
    ContinuousOn buchstabFunction (Set.Ici 1) := by
  have hdiv : ContinuousOn (fun u ↦ buchstabAux u / u) (Set.Ici (1 : ℝ)) :=
    continuousOn_buchstabAux.div continuousOn_id fun u hu ↦ by
      change 1 ≤ u at hu
      linarith
  exact hdiv.congr fun u hu ↦ buchstabFunction_eq_aux_div hu

private noncomputable def buchstabContinuousExtension (t : ℝ) : ℝ :=
  buchstabFunction (max t 1)

private theorem continuous_buchstabContinuousExtension :
    Continuous buchstabContinuousExtension := by
  have hmax : Continuous (fun t : ℝ ↦ max t 1) :=
    continuous_id.max continuous_const
  unfold buchstabContinuousExtension
  simpa only [Function.comp_def] using
    continuousOn_buchstabFunction.comp_continuous hmax
      (fun t ↦ le_max_right t 1)

private theorem integral_buchstabContinuousExtension_eq {u : ℝ} (hu : 2 ≤ u) :
    (∫ t in 1..u - 1, buchstabContinuousExtension t) =
      ∫ t in 1..u - 1, buchstabFunction t := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  simp [buchstabContinuousExtension, max_eq_left ht'.1]

theorem hasDerivAt_buchstabAux {u : ℝ} (hu : 2 < u) :
    HasDerivAt buchstabAux (buchstabFunction (u - 1)) u := by
  have hext := continuous_buchstabContinuousExtension
  have hprim := intervalIntegral.integral_hasDerivAt_right
    (a := (1 : ℝ)) (b := u - 1)
    (hext.intervalIntegrable _ _)
    hext.aestronglyMeasurable.stronglyMeasurableAtFilter hext.continuousAt
  have hcomp := hprim.comp u ((hasDerivAt_id u).sub_const 1)
  have hright : HasDerivAt
      (fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t)
      (buchstabContinuousExtension (u - 1)) u := by
    have h := hcomp.const_add 1
    change HasDerivAt
      (fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t)
      (buchstabContinuousExtension (u - 1) * 1) u at h
    simpa only [mul_one] using h
  have heq : buchstabAux =ᶠ[nhds u]
      fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [buchstabAux_eq_one_add_integral hv,
      integral_buchstabContinuousExtension_eq hv.le]
  have h := hright.congr_of_eventuallyEq heq
  simpa [buchstabContinuousExtension, max_eq_left (by linarith : (1 : ℝ) ≤ u - 1)] using h

theorem hasDerivAt_mul_buchstabFunction {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun v ↦ v * buchstabFunction v)
      (buchstabFunction (u - 1)) u := by
  have heq : (fun v : ℝ ↦ v * buchstabFunction v) =ᶠ[nhds u] buchstabAux := by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact mul_buchstabFunction hv.le
  exact (hasDerivAt_buchstabAux hu).congr_of_eventuallyEq heq

theorem hasDerivAt_buchstabFunction {u : ℝ} (hu : 2 < u) :
    HasDerivAt buchstabFunction
      ((buchstabFunction (u - 1) - buchstabFunction u) / u) u := by
  have hu0 : u ≠ 0 := by linarith
  have hquot := (hasDerivAt_buchstabAux hu).div (hasDerivAt_id u) hu0
  have hEq : ∀ᶠ v in nhds u, buchstabFunction v = buchstabAux v / v := by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact buchstabFunction_eq_aux_div hv.le
  have h := hquot.congr_of_eventuallyEq hEq
  apply h.congr_deriv
  dsimp only [id_eq, one_mul]
  rw [← mul_buchstabFunction (show 1 ≤ u by linarith)]
  field_simp

private theorem buchstabStage_nonneg : ∀ n : ℕ, ∀ {u : ℝ}, 1 ≤ u →
    0 ≤ buchstabStage n u
  | 0, _, _ => by simp [buchstabStage]
  | n + 1, u, hu => by
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · rw [buchstabStage_succ_eq_integral (lt_of_not_ge hu2)]
        have hInt : 0 ≤ ∫ t in 1..u - 1, buchstabStage n t / t := by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1 : 1 ≤ t := by linarith [ht.1]
          exact div_nonneg (buchstabStage_nonneg n ht1) (by linarith)
        linarith

private theorem buchstabStage_one_le : ∀ n : ℕ, ∀ {u : ℝ}, 1 ≤ u →
    1 ≤ buchstabStage n u
  | 0, _, _ => by simp [buchstabStage]
  | n + 1, u, hu => by
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · rw [buchstabStage_succ_eq_integral (lt_of_not_ge hu2)]
        have hInt : 0 ≤ ∫ t in 1..u - 1, buchstabStage n t / t := by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1 : 1 ≤ t := by linarith [ht.1]
          exact div_nonneg (buchstabStage_nonneg n ht1) (by linarith)
        linarith

theorem buchstabAux_one_le {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ buchstabAux u := by
  rw [buchstabAux_eq_stage (n := ⌈u⌉₊) hu
    ((Nat.le_ceil u).trans (by norm_num))]
  exact buchstabStage_one_le _ hu

theorem buchstabFunction_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ buchstabFunction u := by
  rw [buchstabFunction_eq_aux_div hu]
  exact div_nonneg (buchstabAux_one_le hu |>.trans' zero_le_one) (by linarith)

private theorem buchstabFunction_le_one_induction : ∀ n : ℕ,
    ∀ {u : ℝ}, 1 ≤ u → u ≤ n + 2 → buchstabFunction u ≤ 1
  | 0, u, hu1, hu2 => by
      rw [buchstabFunction_eq_inv hu1 (by simpa using hu2)]
      exact inv_le_one_of_one_le₀ hu1
  | n + 1, u, hu1, huN => by
      by_cases hu2 : u ≤ 2
      · rw [buchstabFunction_eq_inv hu1 hu2]
        exact inv_le_one_of_one_le₀ hu1
      · have hu2' : 2 < u := lt_of_not_ge hu2
        rw [buchstabFunction_eq_aux_div hu1,
          buchstabAux_eq_one_add_integral hu2']
        rw [div_le_iff₀ (by linarith : 0 < u)]
        have hInt : (∫ t in 1..u - 1, buchstabFunction t) ≤ u - 2 := by
          have hcont : ContinuousOn buchstabFunction (Set.Icc (1 : ℝ) (u - 1)) :=
            continuousOn_buchstabFunction.mono (by
              intro t ht
              exact ht.1)
          calc
            (∫ t in 1..u - 1, buchstabFunction t) ≤
                ∫ _t in 1..u - 1, (1 : ℝ) := by
              apply intervalIntegral.integral_mono_on (by linarith)
              · exact ContinuousOn.intervalIntegrable (by
                  rwa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)])
              · exact continuousOn_const.intervalIntegrable
              · intro t ht
                have ht1 : 1 ≤ t := ht.1
                have htu : t ≤ n + 2 := by
                  norm_num at huN ⊢
                  linarith [ht.2]
                exact buchstabFunction_le_one_induction n ht1 htu
            _ = u - 2 := by simp; ring
        linarith

theorem buchstabFunction_le_one {u : ℝ} (hu : 1 ≤ u) :
    buchstabFunction u ≤ 1 := by
  let n : ℕ := ⌈u⌉₊
  apply buchstabFunction_le_one_induction n hu
  dsimp [n]
  exact (Nat.le_ceil u).trans (by norm_num)

theorem abs_buchstabFunction_le_one {u : ℝ} (hu : 1 ≤ u) :
    |buchstabFunction u| ≤ 1 := by
  rw [abs_of_nonneg (buchstabFunction_nonneg hu)]
  exact buchstabFunction_le_one hu

theorem abs_deriv_buchstabFunction_le_two_div {u : ℝ} (hu : 2 < u) :
    |deriv buchstabFunction u| ≤ 2 / u := by
  rw [(hasDerivAt_buchstabFunction hu).deriv, abs_div,
    abs_of_pos (by linarith : 0 < u)]
  have hnum : |buchstabFunction (u - 1) - buchstabFunction u| ≤ 2 := by
    calc
      |buchstabFunction (u - 1) - buchstabFunction u| ≤
          |buchstabFunction (u - 1)| + |buchstabFunction u| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add
        (abs_buchstabFunction_le_one (by linarith))
        (abs_buchstabFunction_le_one (by linarith))
      _ = 2 := by norm_num
  exact div_le_div_of_nonneg_right hnum (by linarith)

theorem abs_buchstabFunction_sub_shift_le_two_div {u : ℝ} (hu : 3 < u) :
    |buchstabFunction u - buchstabFunction (u - 1)| ≤ 2 / (u - 1) := by
  have hdiff : ∀ x ∈ Set.Icc (u - 1) u,
      DifferentiableAt ℝ buchstabFunction x := by
    intro x hx
    exact (hasDerivAt_buchstabFunction (by linarith [hx.1])).differentiableAt
  have hbound : ∀ x ∈ Set.Icc (u - 1) u,
      ‖deriv buchstabFunction x‖ ≤ 2 / (u - 1) := by
    intro x hx
    rw [Real.norm_eq_abs]
    calc
      |deriv buchstabFunction x| ≤ 2 / x :=
        abs_deriv_buchstabFunction_le_two_div (by linarith [hx.1])
      _ ≤ 2 / (u - 1) := by
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hx.1
  have hmv := (convex_Icc (u - 1) u).norm_image_sub_le_of_norm_deriv_le
    hdiff hbound (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith))
  simpa only [show u - (u - 1) = 1 by ring, norm_one, mul_one, Real.norm_eq_abs] using hmv

theorem abs_deriv_buchstabFunction_le_two_div_mul_sub_one {u : ℝ}
    (hu : 3 < u) :
    |deriv buchstabFunction u| ≤ 2 / (u * (u - 1)) := by
  rw [(hasDerivAt_buchstabFunction (by linarith)).deriv, abs_div,
    abs_of_pos (by linarith : 0 < u)]
  have h := abs_buchstabFunction_sub_shift_le_two_div hu
  rw [abs_sub_comm] at h
  calc
    |buchstabFunction (u - 1) - buchstabFunction u| / u ≤
        (2 / (u - 1)) / u :=
      div_le_div_of_nonneg_right h (by linarith)
    _ = 2 / (u * (u - 1)) := by
      field_simp [show u ≠ 0 by linarith, show u - 1 ≠ 0 by linarith]

theorem continuousOn_deriv_buchstabFunction :
    ContinuousOn (deriv buchstabFunction) (Set.Ioi 2) := by
  have hω : ContinuousOn buchstabFunction (Set.Ioi (2 : ℝ)) :=
    continuousOn_buchstabFunction.mono (Set.Ioi_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by norm_num)))
  have hshift : ContinuousOn (fun u : ℝ ↦ buchstabFunction (u - 1))
      (Set.Ioi 2) := by
    apply continuousOn_buchstabFunction.comp
      (continuousOn_id.sub continuousOn_const)
    intro u hu
    change 1 ≤ u - 1
    linarith [Set.mem_Ioi.mp hu]
  have hformula : ContinuousOn
      (fun u : ℝ ↦ (buchstabFunction (u - 1) - buchstabFunction u) / u)
      (Set.Ioi 2) :=
    (hshift.sub hω).div continuousOn_id fun u hu ↦ by
      exact ne_of_gt (by linarith [Set.mem_Ioi.mp hu])
  exact hformula.congr fun u hu ↦
    (hasDerivAt_buchstabFunction (Set.mem_Ioi.mp hu)).deriv

theorem integrableOn_deriv_buchstabFunction :
    IntegrableOn (deriv buchstabFunction) (Set.Ioi 3) := by
  have hmodel : IntegrableOn
      (fun x : ℝ ↦ 2 * (x + (-1)) ^ (-2 : ℝ)) (Set.Ioi 3) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := (3 : ℝ))
      (m := (-1 : ℝ)) (by norm_num) (by norm_num)).const_mul 2
  apply hmodel.mono'
  · exact (continuousOn_deriv_buchstabFunction.mono
      (Set.Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx3 : 3 < x := Set.mem_Ioi.mp hx
    rw [Real.norm_eq_abs]
    calc
      |deriv buchstabFunction x| ≤ 2 / (x * (x - 1)) :=
        abs_deriv_buchstabFunction_le_two_div_mul_sub_one hx3
      _ ≤ 2 / ((x - 1) * (x - 1)) := by
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      _ = 2 * (x + (-1)) ^ (-2 : ℝ) := by
        rw [show x + (-1) = x - 1 by ring,
          show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast]
        norm_num [div_eq_mul_inv, zpow_neg]
        field_simp [show x - 1 ≠ 0 by linarith]

noncomputable def buchstabLimit : ℝ :=
  limUnder atTop buchstabFunction

theorem tendsto_buchstabFunction_atTop :
    Tendsto buchstabFunction atTop (nhds buchstabLimit) := by
  exact tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (a := (3 : ℝ))
    (fun x hx ↦ ((hasDerivAt_buchstabFunction
      (by linarith [Set.mem_Ioi.mp hx])).differentiableAt).hasDerivAt)
    integrableOn_deriv_buchstabFunction

noncomputable def buchstabLaplace (s : ℝ) : ℝ :=
  ∫ u in Set.Ioi (1 : ℝ), buchstabFunction u * Real.exp (-s * u)

theorem measurable_buchstabFunction : Measurable buchstabFunction := by
  have hlow : ContinuousOn buchstabFunction (Set.Iio (1 : ℝ)) := by
    have hz : ∀ u ∈ Set.Iio (1 : ℝ), buchstabFunction u = 0 := by
      intro u hu
      rw [buchstabFunction, if_pos (Set.mem_Iio.mp hu)]
    exact continuousOn_const.congr fun u hu ↦ hz u hu
  have hhigh : ContinuousOn buchstabFunction (Set.Ici (1 : ℝ)) :=
    continuousOn_buchstabFunction
  have hpiece : buchstabFunction = (Set.Ici (1 : ℝ)).piecewise
      buchstabFunction (fun _ ↦ 0) := by
    funext u
    by_cases hu : 1 ≤ u
    · simp [hu]
    · simp [Set.piecewise, hu, buchstabFunction, lt_of_not_ge hu]
  rw [hpiece]
  exact hhigh.measurable_piecewise
    (continuousOn_const.mono (by
      intro u hu
      exact Set.mem_Iio.mpr (lt_of_not_ge hu))) measurableSet_Ici

theorem integrableOn_buchstabLaplace_integrand {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      buchstabFunction u * Real.exp (-s * u)) (Set.Ioi 1) := by
  have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 1) :=
    exp_neg_integrableOn_Ioi 1 hs
  apply hexp.mono'
  · have hprod : Measurable (fun u : ℝ ↦
        buchstabFunction u * Real.exp (-s * u)) :=
      measurable_buchstabFunction.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hprod.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_buchstabFunction_le_one (Set.mem_Ioi.mp hu).le)

private theorem integrableOn_id_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-s * u)) (Set.Ioi 1) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) * t
  have hf : IntegrableOn f (Set.Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num)
    convert h using 1
    funext u
    norm_num [f, Real.rpow_one, mul_comm]
  have hcomp : IntegrableOn (fun u : ℝ ↦ f (s * u)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff f 0 hs).mpr (by simpa using hf)
  have hscaled : IntegrableOn (fun u : ℝ ↦ s⁻¹ * f (s * u)) (Set.Ioi 0) :=
    Integrable.const_mul hcomp s⁻¹
  have htarget : IntegrableOn (fun u : ℝ ↦
      u * Real.exp (-s * u)) (Set.Ioi 0) := by
    apply hscaled.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [f]
    field_simp [hs.ne']
  exact htarget.mono_set (Set.Ioi_subset_Ioi (by norm_num))

private theorem integrableOn_buchstabLaplace_deriv_integrand {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      -u * buchstabFunction u * Real.exp (-s * u)) (Set.Ioi 1) := by
  have hmodel := integrableOn_id_mul_exp_neg_mul hs
  apply hmodel.mono'
  · have hm : Measurable (fun u : ℝ ↦
        -u * buchstabFunction u * Real.exp (-s * u)) :=
      (measurable_id.neg.mul measurable_buchstabFunction).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_neg, abs_of_pos (by linarith : 0 < u)]
    calc
      u * |buchstabFunction u| * Real.exp (-s * u) ≤
          u * 1 * Real.exp (-s * u) := by
        gcongr
        exact abs_buchstabFunction_le_one hu1
      _ = u * Real.exp (-s * u) := by ring

theorem hasDerivAt_buchstabLaplace {s : ℝ} (hs : 0 < s) :
    HasDerivAt buchstabLaplace
      (∫ u in Set.Ioi (1 : ℝ),
        -(u * buchstabFunction u * Real.exp (-s * u))) s := by
  let P : ℝ → ℝ → ℝ := fun x u ↦
    buchstabFunction u * Real.exp (-x * u)
  let P' : ℝ → ℝ → ℝ := fun x u ↦
    -u * buchstabFunction u * Real.exp (-x * u)
  let b : ℝ → ℝ := fun u ↦
    u * Real.exp (-(s / 2) * u)
  have hsHalf : 0 < s / 2 := by linarith
  have hnhds : Set.Ioi (s / 2) ∈ nhds s := Ioi_mem_nhds (by linarith)
  have hPmeas : ∀ᶠ x in nhds s,
      AEStronglyMeasurable (P x) (volume.restrict (Set.Ioi 1)) := by
    filter_upwards with x
    have hm : Measurable (P x) := by
      unfold P
      exact measurable_buchstabFunction.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -x * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have hPint : Integrable (P s) (volume.restrict (Set.Ioi 1)) := by
    change IntegrableOn (P s) (Set.Ioi 1)
    simpa [P] using integrableOn_buchstabLaplace_integrand hs
  have hP'meas : AEStronglyMeasurable (P' s)
      (volume.restrict (Set.Ioi 1)) := by
    have hm : Measurable (P' s) := by
      unfold P'
      exact (measurable_id.neg.mul measurable_buchstabFunction).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have hbint : Integrable b (volume.restrict (Set.Ioi 1)) := by
    change IntegrableOn b (Set.Ioi 1)
    simpa [b] using integrableOn_id_mul_exp_neg_mul hsHalf
  have hbound : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x ∈ Set.Ioi (s / 2), ‖P' x u‖ ≤ b u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro x hx
    have hu1 : 1 ≤ u := (Set.mem_Ioi.mp hu).le
    have hu0 : 0 ≤ u := zero_le_one.trans hu1
    have hexp : Real.exp (-x * u) ≤ Real.exp (-(s / 2) * u) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Set.mem_Ioi.mp hx]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg hu0, abs_of_pos (Real.exp_pos _)]
    dsimp [P', b]
    calc
      u * |buchstabFunction u| * Real.exp (-x * u) ≤
          u * 1 * Real.exp (-x * u) := by
        gcongr
        exact abs_buchstabFunction_le_one hu1
      _ ≤ u * Real.exp (-(s / 2) * u) := by
        simpa using mul_le_mul_of_nonneg_left hexp hu0
  have hdiff : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x ∈ Set.Ioi (s / 2), HasDerivAt (P · u) (P' x u) x := by
    filter_upwards with u
    intro x hx
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y * u))
        (-u * Real.exp (-x * u)) x := by
      have hinner : HasDerivAt (fun y : ℝ ↦ -y * u) (-u) x := by
        simpa [mul_neg, neg_mul] using (hasDerivAt_id x).mul_const (-u)
      apply hinner.exp.congr_deriv
      ring
    dsimp [P, P']
    have hc := hexp.const_mul (buchstabFunction u)
    apply hc.congr_deriv
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := P) (x₀ := s) (s := Set.Ioi (s / 2)) (bound := b)
    hnhds hPmeas hPint hP'meas hbound hbint hdiff
  change HasDerivAt
    (fun n : ℝ ↦ ∫ u in Set.Ioi (1 : ℝ),
      buchstabFunction u * Real.exp (-n * u))
    (∫ u in Set.Ioi (1 : ℝ),
      -(u * buchstabFunction u * Real.exp (-s * u))) s
  simpa [P, P'] using hmain.2

theorem differentiableOn_buchstabLaplace :
    DifferentiableOn ℝ buchstabLaplace (Set.Ioi 0) := by
  intro s hs
  exact DifferentiableAt.differentiableWithinAt
    (hasDerivAt_buchstabLaplace (Set.mem_Ioi.mp hs)).differentiableAt

private theorem integrableOn_buchstabShift_mul_exp {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      buchstabFunction (u - 1) * Real.exp (-s * u)) (Set.Ioi 2) := by
  have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 2) :=
    exp_neg_integrableOn_Ioi 2 hs
  apply hexp.mono'
  · have hm : Measurable (fun u : ℝ ↦
        buchstabFunction (u - 1) * Real.exp (-s * u)) :=
      (measurable_buchstabFunction.comp
        (measurable_id.sub measurable_const)).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u - 1 := by linarith [Set.mem_Ioi.mp hu]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_buchstabFunction_le_one hu1)

private theorem integrableOn_mul_buchstab_mul_exp_deriv {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 2) := by
  have hbase := integrableOn_buchstabLaplace_deriv_integrand hs
  have hscaled : IntegrableOn (fun u : ℝ ↦
      s * (-u * buchstabFunction u * Real.exp (-s * u))) (Set.Ioi 1) :=
    Integrable.const_mul hbase s
  have hcongr : IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 1) := by
    apply hscaled.congr_fun _ measurableSet_Ioi
    intro u hu
    ring
  exact hcongr.mono_set (Set.Ioi_subset_Ioi (by norm_num))

theorem integral_mul_buchstab_mul_exp_Ioi_two {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (2 : ℝ),
      (u * buchstabFunction u) * Real.exp (-s * u)) =
      Real.exp (-s * 2) / s +
        (1 / s) * ∫ u in Set.Ioi (2 : ℝ),
          buchstabFunction (u - 1) * Real.exp (-s * u) := by
  let g : ℝ → ℝ := fun u ↦ u * buchstabFunction u
  let g' : ℝ → ℝ := fun u ↦ buchstabFunction (u - 1)
  let e : ℝ → ℝ := fun u ↦ Real.exp (-s * u)
  let e' : ℝ → ℝ := fun u ↦ -s * Real.exp (-s * u)
  have hg : ∀ u ∈ Set.Ioi (2 : ℝ), HasDerivAt g (g' u) u := by
    intro u hu
    exact hasDerivAt_mul_buchstabFunction (Set.mem_Ioi.mp hu)
  have he : ∀ u ∈ Set.Ioi (2 : ℝ), HasDerivAt e (e' u) u := by
    intro u hu
    dsimp [e, e']
    have hinner : HasDerivAt (fun x : ℝ ↦ -s * x) (-s) u := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (-s)
    apply hinner.exp.congr_deriv
    ring
  have hge' : IntegrableOn (g * e') (Set.Ioi (2 : ℝ)) := by
    change IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 2)
    exact integrableOn_mul_buchstab_mul_exp_deriv hs
  have hg'e : IntegrableOn (g' * e) (Set.Ioi (2 : ℝ)) := by
    change IntegrableOn (fun u : ℝ ↦
      buchstabFunction (u - 1) * Real.exp (-s * u)) (Set.Ioi 2)
    exact integrableOn_buchstabShift_mul_exp hs
  have hzero : Tendsto (g * e) (nhdsWithin 2 (Set.Ioi 2))
      (nhds (Real.exp (-s * 2))) := by
    have hω2 : ContinuousAt buchstabFunction 2 :=
      continuousOn_buchstabFunction.continuousAt
        (Ici_mem_nhds (by norm_num))
    have hprod : ContinuousAt (fun u : ℝ ↦
        (u * buchstabFunction u) * Real.exp (-s * u)) 2 :=
      (continuousAt_id.mul hω2).mul
        (Real.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul continuousAt_id)))
    have ht : Tendsto (fun u : ℝ ↦
        (u * buchstabFunction u) * Real.exp (-s * u))
        (nhdsWithin 2 (Set.Ioi 2))
        (nhds ((2 * buchstabFunction 2) * Real.exp (-s * 2))) :=
      hprod.tendsto.mono_left inf_le_left
    change Tendsto (fun u : ℝ ↦
      (u * buchstabFunction u) * Real.exp (-s * u))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds (Real.exp (-s * 2)))
    simpa [buchstabFunction_eq_inv (u := (2 : ℝ))
      (by norm_num) (by norm_num)] using ht
  have hinfty : Tendsto (g * e) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun u : ℝ ↦
      u ^ (1 : ℝ) * Real.exp (-s * u))
    · filter_upwards with u
      exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu0 : 0 ≤ u := zero_le_one.trans hu
      change ‖(u * buchstabFunction u) * Real.exp (-s * u)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg hu0, abs_of_pos (Real.exp_pos _)]
      calc
        u * |buchstabFunction u| * Real.exp (-s * u) ≤
            u * 1 * Real.exp (-s * u) := by
          gcongr
          exact abs_buchstabFunction_le_one hu
        _ = u ^ (1 : ℝ) * Real.exp (-s * u) := by
          rw [Real.rpow_one, mul_one]
    · exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s hs
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul
    hg he hge' hg'e hzero hinfty
  have hleft : (∫ u in Set.Ioi (2 : ℝ), g u * e' u) =
      -s * ∫ u in Set.Ioi (2 : ℝ), g u * e u := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp [e']
    ring
  rw [hleft] at hibp
  dsimp [g, g', e] at hibp ⊢
  have hs0 : s ≠ 0 := hs.ne'
  let A := ∫ u in Set.Ioi (2 : ℝ),
    u * buchstabFunction u * Real.exp (-s * u)
  let B := ∫ u in Set.Ioi (2 : ℝ),
    buchstabFunction (u - 1) * Real.exp (-s * u)
  let E := Real.exp (-s * 2)
  have hAB : s * A = E + B := by
    dsimp [A, B, E]
    linarith [hibp]
  change A = E / s + (1 / s) * B
  calc
    A = (E + B) / s := (eq_div_iff hs0).2 (by simpa [mul_comm] using hAB)
    _ = E / s + (1 / s) * B := by field_simp [hs0]

theorem integral_buchstabShift_mul_exp_Ioi_two {s : ℝ} :
    (∫ u in Set.Ioi (2 : ℝ),
      buchstabFunction (u - 1) * Real.exp (-s * u)) =
      Real.exp (-s) * buchstabLaplace s := by
  let h : ℝ → ℝ := fun u ↦
    buchstabFunction (u - 1) * Real.exp (-s * u)
  calc
    (∫ u in Set.Ioi (2 : ℝ),
        buchstabFunction (u - 1) * Real.exp (-s * u)) =
        ∫ u : ℝ, (Set.Ioi (2 : ℝ)).indicator h u := by
      rw [integral_indicator measurableSet_Ioi]
    _ = ∫ v : ℝ, (Set.Ioi (2 : ℝ)).indicator h (v + 1) := by
      rw [integral_add_right_eq_self]
    _ = ∫ v : ℝ, (Set.Ioi (1 : ℝ)).indicator
        (fun v ↦ Real.exp (-s) *
          (buchstabFunction v * Real.exp (-s * v))) v := by
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : 1 < v
      · rw [Set.indicator_of_mem (show v + 1 ∈ Set.Ioi (2 : ℝ) by
            exact Set.mem_Ioi.mpr (by linarith)),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hv)]
        dsimp [h]
        rw [show v + 1 - 1 = v by ring,
          show -s * (v + 1) = -s + (-s * v) by ring, Real.exp_add]
        ring_nf
      · rw [Set.indicator_of_notMem (show v + 1 ∉ Set.Ioi (2 : ℝ) by
            intro hv'
            exact hv (by linarith [Set.mem_Ioi.mp hv'])),
          Set.indicator_of_notMem (show v ∉ Set.Ioi (1 : ℝ) by exact hv)]
    _ = ∫ v in Set.Ioi (1 : ℝ), Real.exp (-s) *
          (buchstabFunction v * Real.exp (-s * v)) := by
      rw [integral_indicator measurableSet_Ioi]
    _ = Real.exp (-s) * buchstabLaplace s := by
      rw [integral_const_mul]
      rfl

theorem integral_mul_buchstab_mul_exp_Ioi_one {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (1 : ℝ),
      (u * buchstabFunction u) * Real.exp (-s * u)) =
      (Real.exp (-s) / s) * (1 + buchstabLaplace s) := by
  let q : ℝ → ℝ := fun u ↦
    (u * buchstabFunction u) * Real.exp (-s * u)
  have hq1 : IntegrableOn q (Set.Ioi (1 : ℝ)) := by
    have h := (integrableOn_buchstabLaplace_deriv_integrand hs).neg
    apply h.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [q]
    ring
  have hq2 : IntegrableOn q (Set.Ioi (2 : ℝ)) :=
    hq1.mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have hsplit := intervalIntegral.integral_interval_add_Ioi hq1 hq2
  have hfinite : (∫ u in (1 : ℝ)..2, q u) =
      ∫ u in (1 : ℝ)..2, Real.exp (-s * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Set.Icc (1 : ℝ) 2 := by
      simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hu
    dsimp [q]
    rw [buchstabFunction_eq_inv hu'.1 hu'.2]
    have hu0 : u ≠ 0 := ne_of_gt (zero_lt_one.trans_le hu'.1)
    field_simp [hu0]
  have hexp1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
      (Set.Ioi 1) := exp_neg_integrableOn_Ioi 1 hs
  have hexp2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
      (Set.Ioi 2) := exp_neg_integrableOn_Ioi 2 hs
  have hexpSplit := intervalIntegral.integral_interval_add_Ioi hexp1 hexp2
  have hexpTail (c : ℝ) :
      (∫ u in Set.Ioi c, Real.exp (-s * u)) = Real.exp (-s * c) / s := by
    have h := integral_exp_mul_Ioi (a := -s) (by linarith) c
    rw [h]
    field_simp [hs.ne']
  rw [hexpTail 1, hexpTail 2] at hexpSplit
  rw [hfinite] at hsplit
  have htail := integral_mul_buchstab_mul_exp_Ioi_two hs
  rw [integral_buchstabShift_mul_exp_Ioi_two] at htail
  dsimp [q] at hsplit ⊢
  rw [htail] at hsplit
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hs0] at hexpSplit hsplit ⊢
  nlinarith [hsplit, hexpSplit]

theorem buchstabLaplace_nonneg {s : ℝ} : 0 ≤ buchstabLaplace s := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  exact mul_nonneg
    (buchstabFunction_nonneg (Set.mem_Ioi.mp hu).le)
    (Real.exp_pos _).le

theorem buchstabLaplace_ode {s : ℝ} (hs : 0 < s) :
    s * deriv buchstabLaplace s +
      Real.exp (-s) * (1 + buchstabLaplace s) = 0 := by
  have hd := (hasDerivAt_buchstabLaplace hs).deriv
  rw [integral_neg] at hd
  have htotal := integral_mul_buchstab_mul_exp_Ioi_one hs
  rw [hd, htotal]
  field_simp [hs.ne']
  ring

theorem tendsto_buchstabLaplace_atTop :
    Tendsto buchstabLaplace atTop (nhds 0) := by
  apply squeeze_zero' (g := fun s : ℝ ↦ Real.exp (-s))
  · filter_upwards with s
    exact buchstabLaplace_nonneg
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
    have hs : 0 < s := zero_lt_one.trans_le hs1
    have hFint := integrableOn_buchstabLaplace_integrand hs
    have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
        (Set.Ioi 1) := exp_neg_integrableOn_Ioi 1 hs
    have hle : buchstabLaplace s ≤
        ∫ u in Set.Ioi (1 : ℝ), Real.exp (-s * u) := by
      apply setIntegral_mono_on hFint hexp measurableSet_Ioi
      intro u hu
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (buchstabFunction_le_one (Set.mem_Ioi.mp hu).le)
    have heval : (∫ u in Set.Ioi (1 : ℝ), Real.exp (-s * u)) =
        Real.exp (-s) / s := by
      have h := integral_exp_mul_Ioi (a := -s) (by linarith) 1
      rw [h]
      field_simp [hs.ne']
    rw [heval] at hle
    exact hle.trans (div_le_self (Real.exp_pos _).le hs1)
  · exact Real.tendsto_exp_neg_atTop_nhds_zero

theorem one_add_buchstabLaplace_eq_exponentialIntegral {s : ℝ} (hs : 0 < s) :
    1 + buchstabLaplace s = Real.exp
      (∫ t in Set.Ioi s, Real.exp (-t) / t) := by
  exact laplace_ode_solution differentiableOn_buchstabLaplace
    (fun x hx ↦ by linarith [buchstabLaplace_nonneg (s := x)])
    (fun x hx ↦ buchstabLaplace_ode hx)
    tendsto_buchstabLaplace_atTop s hs

theorem buchstabLimit_eq_exp_neg_eulerMascheroniConstant :
    buchstabLimit = Real.exp (-Real.eulerMascheroniConstant) := by
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have hzero : Tendsto (fun s : ℝ ↦ s) l (nhds 0) :=
    tendsto_id.mono_left inf_le_left
  have hleft : Tendsto (fun s : ℝ ↦
      s * (1 + buchstabLaplace s)) l (nhds buchstabLimit) := by
    have hab : Tendsto (fun s : ℝ ↦ s * buchstabLaplace s) l
        (nhds buchstabLimit) :=
      laplace_final_value_of_tendsto buchstabFunction buchstabLimit 1
        measurable_buchstabFunction (by norm_num)
        (fun u hu ↦ abs_buchstabFunction_le_one hu)
        tendsto_buchstabFunction_atTop
    have hsum := hzero.add hab
    simpa [mul_add] using hsum
  have hright : Tendsto (fun s : ℝ ↦
      s * (1 + buchstabLaplace s)) l
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
    apply exponentialIntegral_exp_limit.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [one_add_buchstabLaplace_eq_exponentialIntegral hs]
  exact tendsto_nhds_unique hleft hright

end

end ErdosAverageCertificates

end

section

namespace NumberTheoryLean.BuchstabBridge

open MeasureTheory Filter
open scoped Topology
open LinearSieveFunctions

theorem plus_eq_buchstabAux {s : ℝ} (hs : 1 ≤ s) :
    plus (s - 1) = ErdosAverageCertificates.buchstabAux s := by
  apply DelayUniqueness.shifted_unique 1 (fun u => plus (u - 1)) ErdosAverageCertificates.buchstabAux
  · intro u _ hu2
    exact plus_initial (by linarith)
  · intro u hu1 hu2
    exact ErdosAverageCertificates.buchstabAux_eq_one hu1 hu2
  · intro u hu
    simpa only [plus, one_mul] using
      DelayConstruction.delay_integral_of_one_le 1 (u := u - 1) (by linarith)
  · intro u hu
    rw [ErdosAverageCertificates.buchstabAux_eq_one_add_integral hu, one_mul]
    apply congrArg (fun I : ℝ => 1 + I)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at ht
    exact ErdosAverageCertificates.buchstabFunction_eq_aux_div ht.1
  · exact hs

theorem plus_div_eq_buchstabFunction {s : ℝ} (hs : 1 ≤ s) :
    plus (s - 1) / s = ErdosAverageCertificates.buchstabFunction s := by
  rw [plus_eq_buchstabAux hs]
  exact (ErdosAverageCertificates.buchstabFunction_eq_aux_div hs).symm

theorem pair_sum_eq_buchstab (A : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    F A s + f A s = A * ErdosAverageCertificates.buchstabFunction s := by
  rw [← plus_div_eq_buchstabFunction hs, f_eq_difference]
  unfold F
  have hs0 : s ≠ 0 := by linarith
  field_simp
  ring

noncomputable def sieveA : ℝ := 2 * Real.exp Real.eulerMascheroniConstant

theorem sieveA_pos : 0 < sieveA := by unfold sieveA; positivity

theorem sieveA_gt_two : 2 < sieveA := by
  have hgamma : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hexp : 1 < Real.exp Real.eulerMascheroniConstant := Real.one_lt_exp_iff.mpr hgamma
  unfold sieveA
  linarith

theorem sieveA_normalization : sieveA * Real.exp (-Real.eulerMascheroniConstant) = 2 := by
  unfold sieveA
  rw [mul_assoc, ← Real.exp_add]
  simp

theorem normalized_pair_sum_tendsto_two :
    Tendsto (fun s : ℝ => F sieveA s + f sieveA s) atTop (𝓝 2) := by
  have hlim := ErdosAverageCertificates.tendsto_buchstabFunction_atTop.const_mul sieveA
  rw [ErdosAverageCertificates.buchstabLimit_eq_exp_neg_eulerMascheroniConstant,
    sieveA_normalization] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  exact (pair_sum_eq_buchstab sieveA hs).symm

theorem pair_gap_tendsto_zero (A : ℝ) :
    Tendsto (fun s : ℝ => F A s - f A s) atTop (𝓝 0) := by
  have hshift : Tendsto (fun s : ℝ => s - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b + 1, fun s hs => by linarith⟩
  have hrho := DickmanDecay.rho_tendsto_zero.comp hshift
  have hlim := (hrho.const_mul A).mul (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0))
  simp only [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  rw [gap_identity A hs, div_eq_mul_inv]
  rfl

theorem normalized_F_tendsto_one : Tendsto (F sieveA) atTop (𝓝 1) := by
  have hlim := (normalized_pair_sum_tendsto_two.add (pair_gap_tendsto_zero sieveA)).div_const 2
  norm_num at hlim
  apply hlim.congr
  intro s
  ring

theorem normalized_f_tendsto_one : Tendsto (f sieveA) atTop (𝓝 1) := by
  have hlim := (normalized_pair_sum_tendsto_two.sub (pair_gap_tendsto_zero sieveA)).div_const 2
  norm_num at hlim
  apply hlim.congr
  intro s
  ring

end NumberTheoryLean.BuchstabBridge

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.NormalizedDeficits

open Filter Set
open scoped Topology
open LinearSieveFunctions BuchstabBridge

noncomputable def lowerDeficit (s : ℝ) : ℝ := 1 - f sieveA s
noncomputable def upperDeficit (s : ℝ) : ℝ := F sieveA s - 1
noncomputable def gap (s : ℝ) : ℝ := F sieveA s - f sieveA s

theorem deficit_sum (s : ℝ) : lowerDeficit s + upperDeficit s = gap s := by
  unfold lowerDeficit upperDeficit gap
  ring


theorem lowerDeficit_continuous : Continuous lowerDeficit :=
  continuous_const.sub (f_continuous sieveA)

theorem upperDeficit_continuousOn : ContinuousOn upperDeficit (Ici 1) :=
  ((F_continuousOn sieveA).mono (by intro s hs; change 0 < s; exact lt_of_lt_of_le zero_lt_one hs)).sub continuousOn_const

theorem gap_continuousOn : ContinuousOn gap (Ici 1) := by
  have h := lowerDeficit_continuous.continuousOn.add upperDeficit_continuousOn
  have heq : gap = fun s => lowerDeficit s + upperDeficit s := funext (fun s => (deficit_sum s).symm)
  rw [heq]
  exact h

theorem gap_pos {s : ℝ} (hs : 1 ≤ s) : 0 < gap s :=
  LinearSieveFunctions.gap_pos sieveA_pos hs

theorem lowerDeficit_mass_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * lowerDeficit t) (-upperDeficit (s - 1)) s := by
  convert! (hasDerivAt_id s).sub (mass_f_hasDerivAt sieveA hs) using 1
  · ext t
    change t * (1 - f sieveA t) = t - t * f sieveA t
    ring
  · simp only [upperDeficit]
    ring

theorem upperDeficit_mass_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * upperDeficit t) (-lowerDeficit (s - 1)) s := by
  convert! (mass_F_hasDerivAt sieveA hs).sub (hasDerivAt_id s) using 1
  · ext t
    change t * (F sieveA t - 1) = t * F sieveA t - t
    ring
  · simp only [lowerDeficit]
    ring

theorem gap_mass_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * gap t) (-gap (s - 1)) s := by
  convert! (mass_F_hasDerivAt sieveA hs).sub (mass_f_hasDerivAt sieveA hs) using 1
  · ext t
    change t * (F sieveA t - f sieveA t) = t * F sieveA t - t * f sieveA t
    ring
  · simp only [gap]
    ring

theorem lowerDeficit_tendsto_zero : Tendsto lowerDeficit atTop (𝓝 0) := by
  convert! normalized_f_tendsto_one.const_sub 1 using 1
  simp

theorem upperDeficit_tendsto_zero : Tendsto upperDeficit atTop (𝓝 0) := by
  convert! normalized_F_tendsto_one.sub_const 1 using 1
  simp

theorem gap_tendsto_zero : Tendsto gap atTop (𝓝 0) := pair_gap_tendsto_zero sieveA


theorem deficit_offsets_pos {δ : ℝ} (hhalf : δ < 1 / 2)
    (hδA : δ * sieveA < 1) (hδA2 : δ * sieveA < sieveA - 2)
    {s : ℝ} (hs : 1 ≤ s) :
    0 < lowerDeficit s - δ * gap s ∧ 0 < upperDeficit s - δ * gap s := by
  let a : ℝ → ℝ := fun t => lowerDeficit t - δ * gap t
  let c : ℝ → ℝ := fun t => upperDeficit t - δ * gap t
  have ha : ContinuousOn a (Ici 1) :=
    lowerDeficit_continuous.continuousOn.sub (continuousOn_const.mul gap_continuousOn)
  have hc : ContinuousOn c (Ici 1) :=
    upperDeficit_continuousOn.sub (continuousOn_const.mul gap_continuousOn)
  have hginit : ∀ t ∈ Set.Icc 1 2, gap t = sieveA / t := by
    intro t ht
    simp only [gap, f_initial sieveA ht.2, sub_zero,
      F_initial sieveA (s := t) (by linarith [ht.1]) (by linarith [ht.2])]
  have hai : ∀ t ∈ Set.Icc 1 2, 0 < a t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hdiv : δ * sieveA / t < 1 := (div_lt_one ht0).mpr (lt_of_lt_of_le hδA ht.1)
    dsimp [a, lowerDeficit]
    rw [f_initial sieveA ht.2, hginit t ht]
    have heq : δ * (sieveA / t) = δ * sieveA / t := by ring
    rw [heq]
    linarith
  have hci : ∀ t ∈ Set.Icc 1 2, 0 < c t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hdiv : 0 < (sieveA - δ * sieveA - t) / t :=
      div_pos (by linarith [ht.2]) ht0
    dsimp [c, upperDeficit]
    rw [F_initial sieveA ht0 (by linarith [ht.2]), hginit t ht]
    convert! hdiv using 1
    field_simp
    ring
  have hsum : ∀ t, 1 ≤ t → 0 < a t + c t := by
    intro t ht
    have heq : a t + c t = (1 - 2 * δ) * gap t := by
      dsimp [a, c]
      rw [← deficit_sum t]
      ring
    rw [heq]
    exact mul_pos (by linarith) (gap_pos ht)
  have hda : ∀ t, 2 < t → HasDerivAt (fun u => u * a u) (-c (t - 1)) t := by
    intro t ht
    convert! (lowerDeficit_mass_deriv ht).sub ((gap_mass_deriv ht).const_mul δ) using 1
    · ext u
      change u * (lowerDeficit u - δ * gap u) = u * lowerDeficit u - δ * (u * gap u)
      ring
    · dsimp [c]
      ring
  have hdc : ∀ t, 2 < t → HasDerivAt (fun u => u * c u) (-a (t - 1)) t := by
    intro t ht
    convert! (upperDeficit_mass_deriv ht).sub ((gap_mass_deriv ht).const_mul δ) using 1
    · ext u
      change u * (upperDeficit u - δ * gap u) = u * upperDeficit u - δ * (u * gap u)
      ring
    · dsimp [a]
      ring
  have hla : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using lowerDeficit_tendsto_zero.sub (gap_tendsto_zero.const_mul δ)
  have hlc : Tendsto c atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using upperDeficit_tendsto_zero.sub (gap_tendsto_zero.const_mul δ)
  exact PairedDeficitPositivity.paired_pos ha hc hai hci hsum hda hdc hla hlc s hs

theorem deficits_uniform_comparison : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
    ∀ s : ℝ, 1 ≤ s →
      δ * gap s < lowerDeficit s ∧ lowerDeficit s < (1 - δ) * gap s ∧
      δ * gap s < upperDeficit s ∧ upperDeficit s < (1 - δ) * gap s := by
  let δ : ℝ := min 1 (sieveA - 2) / (4 * sieveA)
  have hδpos : 0 < δ := div_pos (lt_min zero_lt_one (sub_pos.mpr sieveA_gt_two))
    (mul_pos (by norm_num) sieveA_pos)
  have heq : δ * sieveA = min 1 (sieveA - 2) / 4 := by
    dsimp [δ]
    field_simp [ne_of_gt sieveA_pos]
  have hδA : δ * sieveA < 1 := by rw [heq]; linarith [min_le_left (1 : ℝ) (sieveA - 2)]
  have hδA2 : δ * sieveA < sieveA - 2 := by
    rw [heq]
    linarith [min_le_right (1 : ℝ) (sieveA - 2), sieveA_gt_two]
  have hhalf : δ < 1 / 2 := by nlinarith [sieveA_gt_two]
  refine ⟨δ, hδpos, hhalf, ?_⟩
  intro s hs
  obtain ⟨ha, hc⟩ := deficit_offsets_pos hhalf hδA hδA2 hs
  have hsum := deficit_sum s
  constructor
  · linarith
  constructor
  · nlinarith
  constructor
  · linarith
  · nlinarith

end NumberTheoryLean.NormalizedDeficits

end

section

namespace NumberTheoryLean.DeficitFutureIntegrals

open Filter Set MeasureTheory
open scoped Topology
open LinearSieveFunctions BuchstabBridge NormalizedDeficits









end NumberTheoryLean.DeficitFutureIntegrals

end

section

namespace NumberTheoryLean.DerivativeWeights

open Filter Set MeasureTheory
open scoped Topology
open LinearSieveFunctions BuchstabBridge NormalizedDeficits DeficitFutureIntegrals






















end NumberTheoryLean.DerivativeWeights

end

section

namespace NumberTheoryLean.WeightFutureIntegrals

open Filter Set MeasureTheory
open scoped Topology
open NormalizedDeficits DeficitFutureIntegrals DerivativeWeights







end NumberTheoryLean.WeightFutureIntegrals
end
end Erdos970
end OAI

end


open Real Filter MeasureTheory Set
open scoped Topology
namespace OAI.Erdos970
open NumberTheoryLean.Dickman NumberTheoryLean.LinearSieveFunctions NumberTheoryLean.DickmanDecay NumberTheoryLean.NormalizedDeficits
theorem literal_estimates :
  ∀ D : ℝ→ℕ→ℝ→ℝ, (∀ s u,D s 0 u=1) →
  (∀ s n x,D s (n+1) x=1+s*∫ t in (1:ℝ)..max 1 x,D s n (t-1)/max 1 t) →
  let d:=fun s u => D s ⌈u⌉₊ u;
  let p:=d (-1);
  let A:=2*exp eulerMascheroniConstant;
  let L:=fun s:ℝ=>1-(if s ≤ 2 then 0 else A*(d 1 (s-1)-p (s-1))/(2*s));
  let V:=fun s:ℝ=>A*(d 1 (s-1)+p (s-1))/(2*s)-1;
  (∃ δ:ℝ, 0 < δ ∧ δ < 1/2 ∧ ∀ s:ℝ, 1 ≤ s →
    δ*(L s+V s) < L s ∧ L s < (1-δ)*(L s+V s) ∧
    δ*(L s+V s) < V s ∧ V s < (1-δ)*(L s+V s)) ∧
  Tendsto L atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 0) ∧
  (∀ s,0 < p s) ∧ Antitone p ∧ Tendsto p atTop (𝓝 0) ∧
  (∀ c:ℝ,∃ T:ℝ, 2 ≤ T ∧ ∀ u:ℝ,T ≤ u → c ≤ p (u-1)/(u*p u)) ∧
  ∀ c:ℝ,∃ K:ℝ, 0 < K ∧ ∃ T:ℝ, 2 ≤ T ∧ ∀ u:ℝ,T ≤ u → p u ≤ K*exp (-c*u) := by
  intro D hz hstep
  have hD : D=NumberTheoryLean.DelayConstruction.stepApprox := by
    funext σ n u
    induction n generalizing u with
    | zero => exact hz σ u
    | succ n ih =>
      rw [hstep,NumberTheoryLean.DelayConstruction.stepApprox]
      simp only [NumberTheoryLean.DelayConstruction.kernel,ih]
  subst D
  have hcomp := deficits_uniform_comparison
  simp_rw [← deficit_sum] at hcomp
  exact ⟨hcomp,lowerDeficit_tendsto_zero,upperDeficit_tendsto_zero,rho_pos,rho_antitone,rho_tendsto_zero,exists_hazard_tail,rho_exponential_majorant⟩
end OAI.Erdos970

theorem Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_case1Proof : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := OAI.Erdos970.literal_estimates

end OMACombCase1


namespace OMACombCase2


/- Combined proof assembled from the merged child components. Credits to the original authors. -/

/-! # A scalar recurrence for the normalized shell occupation -/
-- Credit: @carterleffen

open Filter Finset Real MeasureTheory Set
open scoped Classical ENNReal Topology
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
 (∀ D : ℝ→ℕ→ℝ→ℝ, (∀ s u,D s 0 u=1) →
 (∀ s n x,D s (n+1) x=1+s*∫ t in (1:ℝ)..max 1 x,D s n (t-1)/max 1 t) →
 let d:=fun s u => D s ⌈u⌉₊ u;
 let p:=d (-1);
 let A:=2*exp eulerMascheroniConstant;
 let L:=fun s:ℝ=>1-(if s ≤ 2 then 0 else A*(d 1 (s-1)-p (s-1))/(2*s));
 let V:=fun s:ℝ=>A*(d 1 (s-1)+p (s-1))/(2*s)-1;
 (∃ δ:ℝ, 0 < δ ∧ δ < 1/2 ∧ ∀ s:ℝ, 1 ≤ s →
 δ*(L s+V s) < L s ∧ L s < (1-δ)*(L s+V s) ∧
 δ*(L s+V s) < V s ∧ V s < (1-δ)*(L s+V s)) ∧
 Tendsto L atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 0) ∧
 (∀ s,0 < p s) ∧ Antitone p ∧ Tendsto p atTop (𝓝 0) ∧
 (∀ c:ℝ,∃ T:ℝ, 2 ≤ T ∧ ∀ u:ℝ,T ≤ u → c ≤ p (u-1)/(u*p u)) ∧
 ∀ c:ℝ,∃ K:ℝ, 0 < K ∧ ∃ T:ℝ, 2 ≤ T ∧ ∀ u:ℝ,T ≤ u → p u ≤ K*exp (-c*u)) →
 (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
 P 0 = Measure.dirac 0 → (∀ n, P (n+1) = (P n).conv μ) →
 (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k*r} ≠ 1) →
 MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
 (∫⁻ x, ENNReal.ofReal (exp (-(1*x))) ∂μ) < 1 →
 ((∀ H : ℝ → ℝ, Continuous H →
 (∑' k : ℤ, ⨆ x ∈ Set.Icc (k:ℝ) (k+1), ‖H x‖ₑ) ≠ ∞ →
 Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y-s) ∂P n)
 atTop (𝓝 ((∫ x, H x)/(∫ x, x ∂μ)))) ∧
 ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y+ell)) ≤ ENNReal.ofReal C)) → let Q:=Bool → ℕ → Bool → ℝ → ℝ → ℝ≥0∞
 ∃ q : ℝ → ℝ → Q, ∃ M : ℝ, 0<M ∧ M≤8 ∧
 (∀ a b j n i s R, (if i = true then (95:ℝ)/100 else 198/100) ≤ s → 0 < R →
 q a b j 0 i s R = (if i=j ∧ R∈Set.Icc a b ∧ 2*s<R then 1 else 0) ∧
 q a b j (n+1) i s R =
 ∫⁻ t in Set.Ici (if i then max 2 (s-1) else s-1), ENNReal.ofReal (1/(t+1)) *
 q a b j n (!i) t (R*t/(t+1))) ∧
 ∀ a b : ℝ, a≤b → ∀ j : Bool, ∀ U R : ℝ → ℝ, Tendsto U atTop atTop →
 Tendsto (fun z => R z/U z) atTop (𝓝 2) →
 Tendsto (fun z => ENNReal.ofReal ((U z)^2)*(∑' n : ℕ, q a b j n false (R z/U z) (R z))) atTop
 (𝓝 (ENNReal.ofReal (∫ r in a..b, if j then exp eulerMascheroniConstant/M*(max 0 (r-2))^2/2
 else exp eulerMascheroniConstant/M*max 0 r*max 0 (r/2-2))))

def H2 : Prop :=
  ∀ (q : Bool →  ℕ → Bool → ℝ → ℝ → ℝ≥0∞) (a b : ℝ),
  (∀ j n i s R, (if i = true then (95:ℝ)/100 else 198/100) ≤ s → 0 < R →
   q j 0 i s R = (if i=j ∧ R∈Set.Icc a b ∧ 2*s<R then 1 else 0) ∧
   q j (n+1) i s R =
    ∫⁻ t in Set.Ici (if i then max 2 (s-1) else s-1), ENNReal.ofReal (1/(t+1)) *
      q j n (!i) t (R*t/(t+1))) →
  ∀ j : Bool, ∀ n : ℕ, ∀ R U : ℝ, 2<U → 0<R → 198/100≤R/U →
   q j n false (R/U) R =
    if decide (Odd n)=j then
     volume {y : Fin n → ℝ | Antitone y ∧ (∀ i, 2≤exp (y i) ∧ exp (y i)≤U) ∧
     (∀ i : Fin n, Even (i.val+1) → 2*exp (y i)≤R-∑ k ∈ Finset.univ.filter (· ≤ i),exp (y k)) ∧
     (R-∑ i,exp (y i))∈Set.Icc a b} else 0

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 conditions ren
  obtain ⟨q,M,hM,h8,rec,lim⟩ := h1 conditions ren
  refine ⟨M,hM,h8,?_⟩
  intro j h hh K ρ U R hU hR a b hab
  apply (lim a b hab j U R hU hR).congr'
  filter_upwards [hU.eventually_gt_atTop 2,hR.eventually (eventually_gt_nhds
    (show (198:ℝ)/100<2 by norm_num))] with z hz hs
  have hu : 0<U z := by linarith
  have hpos : 0<R z := by
    have := (lt_div_iff₀ hu).mp hs
    nlinarith
  congr 1
  apply tsum_congr
  intro n
  rw [h2 (q a b) a b (rec a b) j n (R z) (U z) hz hpos hs.le]
  subst h
  by_cases hn : decide (Odd n)=j <;> simp [hn]

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1


/-!
# Proof of `Erdos687...H1`: Regenerative renewal limit for the scalar recurrence

-- Credit: @longvvy
-/

open Filter Finset Real MeasureTheory Set
open scoped Classical ENNReal Topology

namespace OMA.Erdos687Renewal

/-! ## Section 1: Core Definitions and Elementary Integrals -/

noncomputable def q (a b : ℝ) (j : Bool) : ℕ → Bool → ℝ → ℝ → ℝ≥0∞
  | 0, i, s, R => if i = j ∧ R ∈ Set.Icc a b ∧ 2 * s < R then 1 else 0
  | n + 1, i, s, R =>
    ∫⁻ t in Set.Ici (if i then max 2 (s - 1) else s - 1),
      ENNReal.ofReal (1 / (t + 1)) * q a b j n (!i) t (R * t / (t + 1))

def lo (i : Bool) (s : ℝ) : ℝ :=
  if i then max 2 (s - 1) else s - 1

def tabDom (i : Bool) (s : ℝ) : Set ℝ :=
  if i then Set.Ici (s - 1) else Set.Ioi (max 3 (s - 1))

noncomputable def step (t : ℝ) : ℝ :=
  Real.log (1 + 1 / t)

noncomputable def kerW (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((t + 1) / t ^ 2)

noncomputable def psiT (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - 1 / s ^ 2)

lemma measurableSet_tabDom (i : Bool) (s : ℝ) : MeasurableSet (tabDom i s) := by
  cases i <;> simp [tabDom]

lemma measurable_step : Measurable step :=
  Real.measurable_log.comp (measurable_const.add (measurable_const.div measurable_id))

lemma measurable_kerW : Measurable kerW :=
  ENNReal.measurable_ofReal.comp
    ((measurable_id.add measurable_const).div (measurable_id.pow_const 2))

lemma measurable_psiT : Measurable psiT :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.sub (measurable_const.div (measurable_id.pow_const 2)))

lemma step_pos {t : ℝ} (ht : 0 < t) : 0 < step t := by
  unfold step
  apply Real.log_pos
  have : 0 < 1 / t := one_div_pos.mpr ht
  linarith

lemma step_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ step t := (step_pos ht).le

lemma step_le_inv {t : ℝ} (ht : 0 < t) : step t ≤ 1 / t := by
  unfold step
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / t by positivity)
  linarith

lemma step_le_log_two {t : ℝ} (ht : 1 ≤ t) : step t ≤ Real.log 2 := by
  unfold step
  apply Real.log_le_log (by positivity)
  have h1 : 1 / t ≤ 1 := (div_le_one (by linarith)).mpr ht
  linarith

lemma kerW_pos {t : ℝ} (ht : 0 < t) : 0 < kerW t := by
  unfold kerW
  rw [ENNReal.ofReal_pos]
  positivity

lemma kerW_ne_top (t : ℝ) : kerW t ≠ ∞ := ENNReal.ofReal_ne_top

lemma psiT_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ 1 - 1 / s ^ 2 := by
  have h1 : (1 : ℝ) ≤ s ^ 2 := by nlinarith
  have h2 : 1 / s ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr h1
  linarith

/-- Elementary antiderivative: `∫_{a}^{b} (1 - 1 / s^2) ds = (b + 1/b) - (a + 1/a)`. -/
lemma lintegral_psiT_Icc {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫⁻ s in Set.Icc a b, psiT s = ENNReal.ofReal ((b + b⁻¹) - (a + a⁻¹)) := by
  rw [← setLIntegral_congr Ioc_ae_eq_Icc]
  have hcont : ContinuousOn (fun s : ℝ => 1 - 1 / s ^ 2) (Set.Icc a b) := by
    refine continuousOn_const.sub (continuousOn_const.div (continuousOn_pow 2) ?_)
    intro s hs
    have : 0 < s := by linarith [hs.1]
    positivity
  have hnonneg : ∀ s ∈ Set.Ioc a b, 0 ≤ 1 - 1 / s ^ 2 := fun s hs =>
    psiT_nonneg (by linarith [hs.1])
  have hderiv : ∀ s ∈ Set.Icc a b, HasDerivAt (fun x : ℝ => x + x⁻¹) (1 - 1 / s ^ 2) s := by
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have h1 : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
    have h2 : HasDerivAt (fun x : ℝ => x⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs0
    have hval : 1 + -(s ^ 2)⁻¹ = 1 - 1 / s ^ 2 := by rw [one_div]; ring
    exact hval ▸ h1.add h2
  have hint : IntervalIntegrable (fun s : ℝ => 1 - 1 / s ^ 2) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hval : ∫ s in a..b, (1 - 1 / s ^ 2) = (b + b⁻¹) - (a + a⁻¹) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hderiv s (by rwa [Set.uIcc_of_le hab] at hs)) hint]
  rw [← hval, intervalIntegral.integral_of_le hab]
  unfold psiT
  rw [ofReal_integral_eq_lintegral_ofReal hint.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hnonneg s hs

lemma lintegral_psiT_Icc_one_three :
    ∫⁻ s in Set.Icc (1 : ℝ) 3, psiT s = ENNReal.ofReal (4 / 3) := by
  rw [lintegral_psiT_Icc (by norm_num) (by norm_num)]
  congr 1; norm_num

/-- Elementary antiderivative: `∫_{a}^{b} (t + 1) / t^2 dt = log(b / a) + 1/a - 1/b`. -/
lemma lintegral_kerW_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ t in Set.Icc a b, kerW t = ENNReal.ofReal (Real.log (b / a) + a⁻¹ - b⁻¹) := by
  rw [← setLIntegral_congr Ioc_ae_eq_Icc]
  have hcont : ContinuousOn (fun t : ℝ => (t + 1) / t ^ 2) (Set.Icc a b) := by
    refine (continuousOn_id.add continuousOn_const).div (continuousOn_pow 2) ?_
    intro t ht
    have : 0 < t := by linarith [ht.1]
    positivity
  have hnonneg : ∀ t ∈ Set.Ioc a b, 0 ≤ (t + 1) / t ^ 2 := fun t ht => by
    have : 0 < t := by linarith [ht.1]
    positivity
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun x : ℝ => Real.log x - x⁻¹) ((t + 1) / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have h2 : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
    have hval : t⁻¹ - -(t ^ 2)⁻¹ = (t + 1) / t ^ 2 := by field_simp; ring
    exact hval ▸ h1.sub h2
  have hint : IntervalIntegrable (fun t : ℝ => (t + 1) / t ^ 2) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hval : ∫ t in a..b, (t + 1) / t ^ 2 = Real.log (b / a) + a⁻¹ - b⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (by rwa [Set.uIcc_of_le hab] at ht)) hint]
    have hb : 0 < b := lt_of_lt_of_le ha hab
    rw [Real.log_div hb.ne' ha.ne']
    ring
  rw [← hval, intervalIntegral.integral_of_le hab]
  unfold kerW
  rw [ofReal_integral_eq_lintegral_ofReal hint.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hnonneg t ht

/-- Tail integral: `∫_{a}^{∞} ((t + 1) / t^2) * t^{-3} dt = 1/(3 a^3) + 1/(4 a^4)`. -/
lemma lintegral_kerW_mul_inv_cube {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Set.Ioi a, ENNReal.ofReal (((t + 1) / t ^ 2) * (1 / t ^ 3)) =
      ENNReal.ofReal (1 / (3 * a ^ 3) + 1 / (4 * a ^ 4)) := by
  let F : ℝ → ℝ := fun x => -(1 / (3 * x ^ 3) + 1 / (4 * x ^ 4))
  let f : ℝ → ℝ := fun t => ((t + 1) / t ^ 2) * (1 / t ^ 3)
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt F (f t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.out]
    have h1 : HasDerivAt (fun x : ℝ => (3 * x ^ 3)⁻¹) (-(3 * (3 * t ^ 2)) / (3 * t ^ 3) ^ 2) t := by
      have hpow : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (3 * (3 * t ^ 2)) t := by
        simpa using (hasDerivAt_pow 3 t).const_mul (3 : ℝ)
      exact hpow.inv (by positivity)
    have h2 : HasDerivAt (fun x : ℝ => (4 * x ^ 4)⁻¹) (-(4 * (4 * t ^ 3)) / (4 * t ^ 4) ^ 2) t := by
      have hpow : HasDerivAt (fun x : ℝ => 4 * x ^ 4) (4 * (4 * t ^ 3)) t := by
        simpa using (hasDerivAt_pow 4 t).const_mul (4 : ℝ)
      exact hpow.inv (by positivity)
    have h3 : HasDerivAt (fun x : ℝ => -((3 * x ^ 3)⁻¹ + (4 * x ^ 4)⁻¹))
        (-(-(3 * (3 * t ^ 2)) / (3 * t ^ 3) ^ 2 + -(4 * (4 * t ^ 3)) / (4 * t ^ 4) ^ 2)) t :=
      (h1.add h2).neg
    convert h3 using 1
    · ext x; simp [F, one_div]
    · simp only [f]; field_simp; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 / (3 * x ^ 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 3))
    have h2 : Tendsto (fun x : ℝ => 1 / (4 * x ^ 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    simpa [F] using (h1.add h2).neg
  have hnonneg : ∀ t ∈ Set.Ioi a, 0 ≤ f t := fun t ht => by
    have : 0 < t := lt_trans ha ht
    simp only [f]; positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun t ht => hnonneg t ht) hlim
  have hf_int := integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t ht => hnonneg t ht) hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int]
  · rw [hint]; simp [F]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hnonneg t ht

/-- Tail integral: `∫_{a}^{∞} c * t^{-3} dt = c / (2 a^2)`. -/
lemma lintegral_const_mul_inv_cube {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    ∫⁻ t in Set.Ioi a, ENNReal.ofReal (c / t ^ 3) = ENNReal.ofReal (c / (2 * a ^ 2)) := by
  let F : ℝ → ℝ := fun x => -(c / (2 * x ^ 2))
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt F (c / t ^ 3) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.out]
    have hpow : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
    have h1 : HasDerivAt (fun x : ℝ => (-c) * (2 * x ^ 2)⁻¹)
        ((-c) * (-(2 * (2 * t)) / (2 * t ^ 2) ^ 2)) t :=
      (hpow.inv (by positivity)).const_mul (-c)
    convert h1 using 1
    · ext x; simp [F, div_eq_mul_inv]
    · field_simp
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => c / (2 * x ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    simpa [F] using h1.neg
  have hnn : ∀ t ∈ Set.Ioi a, 0 ≤ c / t ^ 3 := fun t ht => by
    have : 0 < t := lt_trans ha ht
    positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim
  have hf_int := integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int]
  · rw [hint]; simp [F]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hnn t ht

lemma log_le_sq_sub_one_div_two {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x ^ 2 - 1) / (2 * x) := by
  let g : ℝ → ℝ := fun t => (t ^ 2 - 1) / (2 * t) - Real.log t
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g ((t - 1) ^ 2 / (2 * t ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.out]
    have h1 : HasDerivAt (fun u : ℝ => u / 2 - (2 * u)⁻¹) (1 / 2 - -(2 * 1) / (2 * t) ^ 2) t := by
      have ha : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      have hb : HasDerivAt (fun u : ℝ => (2 * u)⁻¹) (-(2 * 1) / (2 * t) ^ 2) t :=
        ((hasDerivAt_id t).const_mul (2 : ℝ)).inv (by positivity)
      exact ha.sub hb
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have h3 : HasDerivAt (fun u : ℝ => u / 2 - (2 * u)⁻¹ - Real.log u)
        ((1 / 2 - -(2 * 1) / (2 * t) ^ 2) - t⁻¹) t := h1.sub h2
    have hEq : (fun u : ℝ => u / 2 - (2 * u)⁻¹ - Real.log u) =ᶠ[𝓝 t] g := by
      filter_upwards [eventually_ne_nhds ht0] with u hu
      simp only [g]; field_simp
    have h4 := h3.congr_of_eventuallyEq hEq.symm
    have hval : 1 / 2 - -(2 * 1) / (2 * t) ^ 2 - t⁻¹ = (t - 1) ^ 2 / (2 * t ^ 2) := by
      field_simp; ring
    rwa [hval] at h4
  have hmono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv t (Set.mem_Ici.mpr (le_of_lt ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t (Set.mem_Ici.mpr (le_of_lt ht))).deriv]
      positivity
  have h0 : g 1 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, one_pow, sub_self, zero_div, Real.log_one] at h0
  linarith

/-! ## Section 2: Spatial Operators, Exact Left Invariant Density `ψ`, and Lyapunov Contraction -/

noncomputable def K (f : Bool → ℝ → ℝ≥0∞) (i : Bool) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (lo i s), kerW t * f (!i) t

noncomputable def Ktab (f : Bool → ℝ → ℝ≥0∞) (i : Bool) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in tabDom i s, kerW t * f (!i) t

noncomputable def Khit (f : Bool → ℝ → ℝ≥0∞) (i : Bool) (s : ℝ) : ℝ≥0∞ :=
  if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * f true t

noncomputable def pairPsiOut (f : Bool → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ s in Set.Ici (2 : ℝ), f false s) +
  (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * f true s)

noncomputable def pairPsiIn (f : Bool → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in Set.Icc (1 : ℝ) 3, psiT s * f true s

noncomputable def pairPsi (f : Bool → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ s in Set.Ici (2 : ℝ), f false s) +
  (∫⁻ s in Set.Ici (1 : ℝ), psiT s * f true s)

noncomputable def pairNu0 (f : Bool → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (2 : ℝ), kerW t * f false t

lemma Ici_one_eq_union : Set.Ici (1 : ℝ) = Set.Icc 1 3 ∪ Set.Ioi 3 := by
  ext x
  simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
  constructor
  · intro h
    by_cases h3 : x ≤ 3
    · exact Or.inl ⟨h, h3⟩
    · exact Or.inr (lt_of_not_ge h3)
  · rintro (⟨h, _⟩ | h)
    · exact h
    · linarith

lemma pairPsi_eq_add (f : Bool → ℝ → ℝ≥0∞) :
    pairPsi f = pairPsiOut f + pairPsiIn f := by
  unfold pairPsi pairPsiOut pairPsiIn
  have hdisj : Disjoint (Set.Icc (1 : ℝ) 3) (Set.Ioi 3) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  rw [Ici_one_eq_union, lintegral_union measurableSet_Ioi hdisj]
  abel

lemma Ktab_mono {f g : Bool → ℝ → ℝ≥0∞} (h : ∀ i s, f i s ≤ g i s) (i : Bool) (s : ℝ) :
    Ktab f i s ≤ Ktab g i s :=
  lintegral_mono fun t => by gcongr; exact h (!i) t

lemma Khit_mono {f g : Bool → ℝ → ℝ≥0∞} (h : ∀ i s, f i s ≤ g i s) (i : Bool) (s : ℝ) :
    Khit f i s ≤ Khit g i s := by
  cases i
  · exact lintegral_mono fun t => by gcongr; exact h true t
  · simp [Khit]

lemma Ktab_add (f g : Bool → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (i : Bool) (s : ℝ) :
    Ktab (fun b x => f b x + g b x) i s = Ktab f i s + Ktab g i s := by
  unfold Ktab
  simp_rw [mul_add]
  exact lintegral_add_left (measurable_kerW.mul (hf (!i))) _

lemma Ktab_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (f : Bool → ℝ → ℝ≥0∞) (i : Bool) (s : ℝ) :
    Ktab (fun b x => c * f b x) i s = c * Ktab f i s := by
  unfold Ktab
  have : ∀ t, kerW t * (c * f (!i) t) = c * (kerW t * f (!i) t) := fun t => by ring
  simp_rw [this]
  exact lintegral_const_mul' c _ hc

lemma measurable_Ktab {f : Bool → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (i : Bool) :
    Measurable (Ktab f i) := by
  have hEq : Ktab f i = fun s => ∫⁻ t, (if t ∈ tabDom i s then kerW t * f (!i) t else 0) ∂volume := by
    ext s
    unfold Ktab
    rw [← lintegral_indicator (measurableSet_tabDom i s)]
    rfl
  rw [hEq]
  refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
    (f := fun p : ℝ × ℝ => if p.2 ∈ tabDom i p.1 then kerW p.2 * f (!i) p.2 else 0) ?_
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ tabDom i p.1} := by
    cases i
    · change MeasurableSet {p : ℝ × ℝ | max 3 (p.1 - 1) < p.2}
      exact measurableSet_lt
        (measurable_const.max (measurable_fst.sub measurable_const)) measurable_snd
    · change MeasurableSet {p : ℝ × ℝ | p.1 - 1 ≤ p.2}
      exact measurableSet_le (measurable_fst.sub measurable_const) measurable_snd
  exact Measurable.ite hset
    ((measurable_kerW.comp measurable_snd).mul ((hf (!i)).comp measurable_snd))
    measurable_const

/-- Exact adjoint identity on `i = false` restricted to any measurable set `S ⊆ [1, ∞)`. -/
lemma lintegral_false_swap {g : ℝ → ℝ≥0∞} (hg : Measurable g) {S : Set ℝ}
    (hS : MeasurableSet S) (hS1 : S ⊆ Set.Ici (1 : ℝ)) :
    (∫⁻ s in Set.Ici (2 : ℝ), ∫⁻ t in S ∩ Set.Ici (s - 1), kerW t * g t) =
      ∫⁻ t in S, psiT t * g t := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun s t =>
    if t ∈ S ∧ s - 1 ≤ t then kerW t * g t else 0
  have h1 : ∀ s : ℝ, ∫⁻ t in S ∩ Set.Ici (s - 1), kerW t * g t = ∫⁻ t, F s t := by
    intro s
    rw [← lintegral_indicator (hS.inter measurableSet_Ici)]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ S ∧ s - 1 ≤ t
    · rw [Set.indicator_of_mem (show t ∈ S ∩ Set.Ici (s - 1) from ht)]; simp only [F, if_pos ht]
    · rw [Set.indicator_of_notMem (show t ∉ S ∩ Set.Ici (s - 1) from ht)]; simp only [F, if_neg ht]
  simp_rw [h1]
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ S ∧ p.1 - 1 ≤ p.2} :=
    (hS.preimage measurable_snd).inter
      (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd)
  have hmeas : Measurable (Function.uncurry F) :=
    Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul (hg.comp measurable_snd))
      measurable_const
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ S
  · simp only [Set.indicator_of_mem ht]
    have ht1 : 1 ≤ t := hS1 ht
    have ht0 : 0 < t := by linarith
    have hslice : (fun s => F s t) = Set.indicator (Set.Iic (t + 1)) (fun _ => kerW t * g t) := by
      ext s
      by_cases hs : s ≤ t + 1
      · have hs' : s - 1 ≤ t := by linarith
        rw [Set.indicator_of_mem (show s ∈ Set.Iic (t + 1) from hs)]
        simp only [F, if_pos (And.intro ht hs')]
      · have hs' : ¬ s - 1 ≤ t := by linarith
        rw [Set.indicator_of_notMem (show s ∉ Set.Iic (t + 1) from hs)]
        simp only [F, if_neg (show ¬(t ∈ S ∧ s - 1 ≤ t) from fun h => hs' h.2)]
    rw [hslice, lintegral_indicator measurableSet_Iic, setLIntegral_const]
    rw [Measure.restrict_apply measurableSet_Iic]
    have hinter : Set.Iic (t + 1) ∩ Set.Ici (2 : ℝ) = Set.Icc 2 (t + 1) := by
      ext s; simp [and_comm]
    rw [hinter, Real.volume_Icc, mul_right_comm]
    congr 1
    unfold kerW psiT
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  · simp only [Set.indicator_of_notMem ht]
    have hzero : ∀ s, F s t = 0 := fun s => by simp [F, ht]
    simp [hzero]

lemma pairPsiOut_Khit {f : Bool → ℝ → ℝ≥0∞} (hf : Measurable (f true)) :
    pairPsiOut (Khit f) = pairPsiIn f := by
  unfold pairPsiOut pairPsiIn Khit
  simp only [↓reduceIte, mul_zero, lintegral_zero, add_zero]
  rw [setLIntegral_congr_fun measurableSet_Ici (fun s hs => by
    have : Set.Icc (s - 1) 3 = Set.Icc (1 : ℝ) 3 ∩ Set.Ici (s - 1) := by
      ext t; simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Ici]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith [hs.out], h2⟩, h1⟩
      · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
    rw [this])]
  exact lintegral_false_swap hf measurableSet_Icc (fun _ ht => ht.1)

lemma pairPsiOut_eq_nu0_add_Ktab {f : Bool → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    pairPsiOut f = ENNReal.ofReal (4 / 3) * pairNu0 f + pairPsiOut (Ktab f) := by
  -- Part 1: ∫_{s ≥ 2} Ktab f false s = ∫_{t > 3} psiT t * f true t
  have hPart1 : (∫⁻ s in Set.Ici (2 : ℝ), Ktab f false s) =
      ∫⁻ t in Set.Ioi (3 : ℝ), psiT t * f true t := by
    have hEq : ∀ s ∈ Set.Ici (2 : ℝ), Ktab f false s =
        ∫⁻ t in Set.Ioi (3 : ℝ) ∩ Set.Ici (s - 1), kerW t * f true t := by
      intro s _
      unfold Ktab tabDom
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have hdiff : (Set.Ioi (max (3 : ℝ) (s - 1)) : Set ℝ) =ᵐ[volume]
          (Set.Ioi (3 : ℝ) ∩ Set.Ici (s - 1) : Set ℝ) := by
        have hsub1 : Set.Ioi (max (3 : ℝ) (s - 1)) \ (Set.Ioi (3 : ℝ) ∩ Set.Ici (s - 1)) = ∅ := by
          ext t
          simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_Ici, max_lt_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨h1, h2⟩, h3⟩
          exact h3 ⟨h1, h2.le⟩
        have hsub2 : (Set.Ioi (3 : ℝ) ∩ Set.Ici (s - 1)) \ Set.Ioi (max (3 : ℝ) (s - 1)) ⊆ {s - 1} := by
          intro t ht
          simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici, max_lt_iff,
            not_and, not_lt, Set.mem_singleton_iff] at ht ⊢
          exact le_antisymm (ht.2 ht.1.1) ht.1.2
        exact MeasureTheory.ae_eq_set.mpr
          ⟨by rw [hsub1]; simp, measure_mono_null hsub2 (Real.volume_singleton)⟩
      exact setLIntegral_congr hdiff
    rw [setLIntegral_congr_fun measurableSet_Ici hEq]
    exact lintegral_false_swap (hf true) measurableSet_Ioi (fun _ ht => by
      simp only [Set.mem_Ioi] at ht; simp only [Set.mem_Ici]; linarith)
  -- Part 2: (4/3) * pairNu0 f + ∫_{s > 3} psiT s * Ktab f true s = ∫_{t ≥ 2} f false t
  have hPart2 : ENNReal.ofReal (4 / 3) * pairNu0 f +
      (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * Ktab f true s) =
      ∫⁻ t in Set.Ici (2 : ℝ), f false t := by
    have hIn : ENNReal.ofReal (4 / 3) * pairNu0 f =
        ∫⁻ s in Set.Icc (1 : ℝ) 3, psiT s * pairNu0 f := by
      rw [lintegral_mul_const _ measurable_psiT, lintegral_psiT_Icc_one_three]
    rw [hIn]
    have hComb : (∫⁻ s in Set.Icc (1 : ℝ) 3, psiT s * pairNu0 f) +
        (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * Ktab f true s) =
        ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ∫⁻ t in Set.Ici (max 2 (s - 1)), kerW t * f false t := by
      have hdisj : Disjoint (Set.Icc (1 : ℝ) 3) (Set.Ioi 3) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
      rw [Ici_one_eq_union, lintegral_union measurableSet_Ioi hdisj]
      congr 1
      · refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        have hmax : max (2 : ℝ) (s - 1) = 2 := max_eq_left (by linarith [hs.2])
        rw [hmax]; rfl
      · refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hmax : max (2 : ℝ) (s - 1) = s - 1 := max_eq_right (by linarith [hs.out])
        rw [hmax]; rfl
    rw [hComb]
    let F : ℝ → ℝ → ℝ≥0∞ := fun s t =>
      if 2 ≤ t ∧ s - 1 ≤ t then psiT s * (kerW t * f false t) else 0
    have h1 : ∀ s : ℝ, psiT s * (∫⁻ t in Set.Ici (max 2 (s - 1)), kerW t * f false t) =
        ∫⁻ t, F s t := by
      intro s
      rw [← lintegral_const_mul (psiT s) (f := fun t => kerW t * f false t)
        (measurable_kerW.mul (hf false))]
      rw [← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun t => ?_
      by_cases ht : 2 ≤ t ∧ s - 1 ≤ t
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr (max_le ht.1 ht.2))]
        simp only [F, if_pos ht]
      · rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici, max_le_iff]; exact ht)]
        simp only [F, if_neg ht]
    simp_rw [h1]
    have hset : MeasurableSet {p : ℝ × ℝ | 2 ≤ p.2 ∧ p.1 - 1 ≤ p.2} :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd)
    have hmeas : Measurable (Function.uncurry F) :=
      Measurable.ite hset ((measurable_psiT.comp measurable_fst).mul
        ((measurable_kerW.comp measurable_snd).mul ((hf false).comp measurable_snd)))
        measurable_const
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases ht : 2 ≤ t
    · simp only [Set.indicator_of_mem (show t ∈ Set.Ici (2 : ℝ) from ht)]
      have hslice : (fun s => F s t) =
          Set.indicator (Set.Iic (t + 1)) (fun s => psiT s * (kerW t * f false t)) := by
        ext s
        by_cases hs : s ≤ t + 1
        · have hs' : s - 1 ≤ t := by linarith
          rw [Set.indicator_of_mem (show s ∈ Set.Iic (t + 1) from hs)]
          simp only [F, if_pos (And.intro ht hs')]
        · have hs' : ¬ s - 1 ≤ t := by linarith
          rw [Set.indicator_of_notMem (show s ∉ Set.Iic (t + 1) from hs)]
          simp only [F, if_neg (show ¬(2 ≤ t ∧ s - 1 ≤ t) from fun h => hs' h.2)]
      rw [hslice, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hinter : Set.Iic (t + 1) ∩ Set.Ici (1 : ℝ) = Set.Icc 1 (t + 1) := by
        ext s; simp [and_comm]
      rw [hinter, lintegral_mul_const _ measurable_psiT]
      rw [lintegral_psiT_Icc (by norm_num) (by linarith)]
      rw [← mul_assoc]
      have hcancel : ENNReal.ofReal ((t + 1 + (t + 1)⁻¹) - (1 + (1 : ℝ)⁻¹)) * kerW t = 1 := by
        unfold kerW
        have hpos1 : 0 ≤ (t + 1 + (t + 1)⁻¹) - (1 + (1 : ℝ)⁻¹) := by
          have : 0 < t + 1 := by linarith
          have : 0 ≤ (t + 1)⁻¹ := by positivity
          linarith
        rw [← ENNReal.ofReal_mul hpos1]
        have hval : ((t + 1 + (t + 1)⁻¹) - (1 + (1 : ℝ)⁻¹)) * ((t + 1) / t ^ 2) = 1 := by
          field_simp; ring
        rw [hval, ENNReal.ofReal_one]
      rw [hcancel, one_mul]
    · simp only [Set.indicator_of_notMem (show t ∉ Set.Ici (2 : ℝ) from ht)]
      have hzero : ∀ s, F s t = 0 := fun s => by simp [F, ht]
      simp [hzero]
  unfold pairPsiOut
  rw [← hPart2, ← hPart1]
  abel

/-! ### Elementary Lyapunov Function and Contraction of `Ktab` -/

noncomputable def lyapW (i : Bool) (s : ℝ) : ℝ≥0∞ :=
  if i then
    if 3 < s then ENNReal.ofReal ((21 / 10) * (3 / s) ^ 3) else 0
  else
    if s ≤ 4 then 1 else ENNReal.ofReal ((4 / s) ^ 3)

lemma measurable_lyapW (i : Bool) : Measurable (lyapW i) := by
  cases i
  · unfold lyapW; simp only [Bool.false_eq_true, ↓reduceIte]
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (ENNReal.measurable_ofReal.comp ((measurable_const.div measurable_id).pow_const 3))
  · unfold lyapW; simp only [↓reduceIte]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_const.div measurable_id).pow_const 3)))
      measurable_const

lemma Ktab_lyapW_le (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    Ktab lyapW i s ≤ ENNReal.ofReal (19 / 20) * lyapW i s := by
  cases i
  · -- Case i = false, s ≥ 2
    simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    unfold Ktab tabDom
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    set a := max (3 : ℝ) (s - 1)
    have ha3 : 3 ≤ a := le_max_left 3 (s - 1)
    have ha0 : 0 < a := by linarith
    have hfun : ∀ t ∈ Set.Ioi a, kerW t * lyapW true t =
        ENNReal.ofReal ((21 / 10) * 3 ^ 3) * ENNReal.ofReal (((t + 1) / t ^ 2) * (1 / t ^ 3)) := by
      intro t ht
      have ht3 : 3 < t := lt_of_le_of_lt ha3 ht
      have ht0 : 0 < t := by linarith
      unfold kerW lyapW
      simp only [ht3, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hfun]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_kerW_mul_inv_cube ha0]
    rw [← ENNReal.ofReal_mul (by positivity)]
    by_cases hs4 : s ≤ 4
    · have ha_eq : a = 3 := max_eq_left (by linarith)
      unfold lyapW
      simp only [Bool.false_eq_true, ↓reduceIte, hs4, mul_one]
      rw [ha_eq]
      apply ENNReal.ofReal_le_ofReal
      norm_num
    · replace hs4 : 4 < s := lt_of_not_ge hs4
      have ha_eq : a = s - 1 := max_eq_right (by linarith)
      unfold lyapW
      simp only [Bool.false_eq_true, ↓reduceIte, not_le.mpr hs4]
      rw [← ENNReal.ofReal_mul (by norm_num), ha_eq]
      apply ENNReal.ofReal_le_ofReal
      have hs1 : 3 < s - 1 := by linarith
      have hs0 : 0 < s := by linarith
      have hrat : s / (s - 1) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hpow : (s / (s - 1)) ^ 3 ≤ (4 / 3) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hrat 3
      have hmul : (21 / 10 : ℝ) * 3 ^ 3 * (1 / (3 * (s - 1) ^ 3) + 1 / (4 * (s - 1) ^ 4)) =
          (4 / s) ^ 3 * ((21 / 10) * (3 / 4) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1)))) := by
        field_simp
      rw [hmul]
      have hcoeff : (21 / 10 : ℝ) * (3 / 4) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1))) ≤ 19 / 20 := by
        have h1 : 1 / 3 + 1 / (4 * (s - 1)) ≤ 1 / 3 + 1 / (4 * 3) := by
          have : 1 / (4 * (s - 1)) ≤ 1 / (4 * 3) :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        calc (21 / 10 : ℝ) * (3 / 4) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1)))
            ≤ (21 / 10) * (3 / 4) ^ 3 * (4 / 3) ^ 3 * (1 / 3 + 1 / (4 * 3)) := by gcongr
          _ ≤ 19 / 20 := by norm_num
      have hpos4s : 0 ≤ (4 / s) ^ 3 := by positivity
      nlinarith
  · -- Case i = true, s > 3
    simp only [↓reduceIte] at hs ⊢
    unfold Ktab tabDom
    simp only [↓reduceIte, Bool.not_true]
    rw [← setLIntegral_congr Ioi_ae_eq_Ici]
    by_cases hs5 : 5 ≤ s
    · -- s ≥ 5: s - 1 ≥ 4
      have hs1 : 4 ≤ s - 1 := by linarith
      have hfun : ∀ t ∈ Set.Ioi (s - 1), kerW t * lyapW false t =
          ENNReal.ofReal (4 ^ 3) * ENNReal.ofReal (((t + 1) / t ^ 2) * (1 / t ^ 3)) := by
        intro t ht
        have ht4 : ¬ t ≤ 4 := not_le.mpr (lt_of_le_of_lt hs1 ht)
        have ht0 : 0 < t := by linarith [ht.out]
        unfold kerW lyapW
        simp only [Bool.false_eq_true, ↓reduceIte, ht4]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hfun]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [lintegral_kerW_mul_inv_cube (by linarith)]
      rw [← ENNReal.ofReal_mul (by positivity)]
      unfold lyapW
      simp only [hs, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hrat : s / (s - 1) ≤ 5 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hpow : (s / (s - 1)) ^ 3 ≤ (5 / 4) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hrat 3
      have hmul : (4 : ℝ) ^ 3 * (1 / (3 * (s - 1) ^ 3) + 1 / (4 * (s - 1) ^ 4)) =
          (3 / s) ^ 3 * ((4 / 3) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1)))) := by
        have hs0 : s ≠ 0 := by linarith
        have hs10 : s - 1 ≠ 0 := by linarith
        field_simp
      rw [hmul]
      have hcoeff : (4 / 3 : ℝ) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1))) ≤
          19 / 20 * (21 / 10) := by
        have h1 : 1 / 3 + 1 / (4 * (s - 1)) ≤ 1 / 3 + 1 / (4 * 4) := by
          have : 1 / (4 * (s - 1)) ≤ 1 / (4 * 4) :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        calc (4 / 3 : ℝ) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1)))
            ≤ (4 / 3) ^ 3 * (5 / 4) ^ 3 * (1 / 3 + 1 / (4 * 4)) := by gcongr
          _ ≤ 19 / 20 * (21 / 10) := by norm_num
      have hpos3s : 0 ≤ (3 / s) ^ 3 := by positivity
      nlinarith
    · -- 3 < s < 5: split Ioi (s - 1) = Ioc (s - 1) 4 ∪ Ioi 4
      replace hs5 : s < 5 := lt_of_not_ge hs5
      have hunion : Set.Ioi (s - 1) = Set.Ioc (s - 1) 4 ∪ Set.Ioi 4 := by
        ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro h
          by_cases h4 : t ≤ 4
          · exact Or.inl ⟨h, h4⟩
          · exact Or.inr (lt_of_not_ge h4)
        · rintro (⟨h, _⟩ | h)
          · exact h
          · linarith
      have hdisj : Disjoint (Set.Ioc (s - 1) 4) (Set.Ioi 4) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
      rw [hunion, lintegral_union measurableSet_Ioi hdisj]
      have hpiece1 : (∫⁻ t in Set.Ioc (s - 1) 4, kerW t * lyapW false t) =
          ENNReal.ofReal (Real.log (4 / (s - 1)) + (s - 1)⁻¹ - (4 : ℝ)⁻¹) := by
        have hEq : ∀ t ∈ Set.Ioc (s - 1) 4, kerW t * lyapW false t = kerW t := fun t ht => by
          unfold lyapW; simp [ht.2]
        rw [setLIntegral_congr_fun measurableSet_Ioc hEq]
        rw [setLIntegral_congr Ioc_ae_eq_Icc]
        exact lintegral_kerW_Icc (by linarith) (by linarith)
      have hpiece2 : (∫⁻ t in Set.Ioi (4 : ℝ), kerW t * lyapW false t) =
          ENNReal.ofReal (19 / 48) := by
        have hfun : ∀ t ∈ Set.Ioi (4 : ℝ), kerW t * lyapW false t =
            ENNReal.ofReal (4 ^ 3) * ENNReal.ofReal (((t + 1) / t ^ 2) * (1 / t ^ 3)) := by
          intro t ht
          have ht4 : ¬ t ≤ 4 := not_le.mpr ht
          have ht0 : 0 < t := by linarith [ht.out]
          unfold kerW lyapW
          simp only [Bool.false_eq_true, ↓reduceIte, ht4]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [setLIntegral_congr_fun measurableSet_Ioi hfun]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [lintegral_kerW_mul_inv_cube (by norm_num)]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; norm_num
      rw [hpiece1, hpiece2]
      have hnn1 : 0 ≤ Real.log (4 / (s - 1)) + (s - 1)⁻¹ - (4 : ℝ)⁻¹ := by
        have hlog : 0 ≤ Real.log (4 / (s - 1)) :=
          Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
        have hinv : (4 : ℝ)⁻¹ ≤ (s - 1)⁻¹ :=
          inv_anti₀ (by linarith) (by linarith)
        linarith
      rw [← ENNReal.ofReal_add hnn1 (by norm_num)]
      unfold lyapW
      simp only [hs, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hlog : Real.log (4 / (s - 1)) ≤ 2 / (s - 1) - (s - 1) / 8 := by
        have hx : 1 ≤ 4 / (s - 1) := (one_le_div (by linarith)).mpr (by linarith)
        have h := log_le_sq_sub_one_div_two hx
        have hEq : ((4 / (s - 1)) ^ 2 - 1) / (2 * (4 / (s - 1))) = 2 / (s - 1) - (s - 1) / 8 := by
          have : s - 1 ≠ 0 := by linarith
          field_simp; ring
        linarith
      have hpoly : 3 / (s - 1) - (s - 1) / 8 + 7 / 48 ≤ 19 / 20 * (21 / 10 * (3 / s) ^ 3) := by
        have hs0 : 0 < s := by linarith
        have hs10 : 0 < s - 1 := by linarith
        have hden : 0 < 9600 * (s - 1) * s ^ 3 := by positivity
        rw [← sub_nonneg]
        have hEq : 19 / 20 * (21 / 10 * (3 / s) ^ 3) - (3 / (s - 1) - (s - 1) / 8 + 7 / 48) =
            ((19413 / 2 : ℝ) * (5 - s) ^ 5 + 41364 * (s - 3) * (5 - s) ^ 4 +
              53766 * (s - 3) ^ 2 * (5 - s) ^ 3 + 19229 * (s - 3) ^ 3 * (5 - s) ^ 2 +
              (2367 / 2) * (s - 3) ^ 4 * (5 - s) + 5263 * (s - 3) ^ 5) /
              (9600 * (s - 1) * s ^ 3) := by
          field_simp; ring
        rw [hEq]
        have hu : 0 ≤ s - 3 := by linarith
        have hv : 0 ≤ 5 - s := by linarith
        positivity
      have hinv_eq : (s - 1)⁻¹ = 1 / (s - 1) := (one_div _).symm
      have h3 : 2 / (s - 1) + 1 / (s - 1) = 3 / (s - 1) := by ring
      linarith

lemma Ktab_iter_lyapW_le (n : ℕ) (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    (Ktab^[n] lyapW) i s ≤ (ENNReal.ofReal (19 / 20)) ^ n * lyapW i s := by
  induction n generalizing i s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hpow_ne : (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    calc Ktab (Ktab^[n] lyapW) i s
        ≤ Ktab (fun b t => (ENNReal.ofReal (19 / 20)) ^ n * lyapW b t) i s := by
          unfold Ktab
          refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
          gcongr
          apply ih (!i) t
          cases i
          · simp only [Bool.not_false, ↓reduceIte]
            simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
            exact ht.1
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
            simp only [↓reduceIte] at hs
            linarith
      _ = (ENNReal.ofReal (19 / 20)) ^ n * Ktab lyapW i s := Ktab_const_mul hpow_ne _ _ _
      _ ≤ (ENNReal.ofReal (19 / 20)) ^ n * (ENNReal.ofReal (19 / 20) * lyapW i s) := by
          gcongr; exact Ktab_lyapW_le i s hs
      _ = (ENNReal.ofReal (19 / 20)) ^ (n + 1) * lyapW i s := by rw [pow_succ]; ring

lemma pairPsiOut_lyapW_lt_top : pairPsiOut lyapW < ∞ := by
  unfold pairPsiOut
  apply ENNReal.add_lt_top.mpr
  constructor
  · have hunion : Set.Ici (2 : ℝ) = Set.Icc 2 4 ∪ Set.Ioi 4 := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
      constructor
      · intro h
        by_cases h4 : x ≤ 4
        · exact Or.inl ⟨h, h4⟩
        · exact Or.inr (lt_of_not_ge h4)
      · rintro (⟨h, _⟩ | h)
        · exact h
        · linarith
    have hdisj : Disjoint (Set.Icc (2 : ℝ) 4) (Set.Ioi 4) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    rw [hunion, lintegral_union measurableSet_Ioi hdisj]
    apply ENNReal.add_lt_top.mpr
    constructor
    · have h1 : ∀ s ∈ Set.Icc (2 : ℝ) 4, lyapW false s = 1 := fun s hs => by
        unfold lyapW; simp [hs.2]
      rw [setLIntegral_congr_fun measurableSet_Icc h1, setLIntegral_one, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    · have hEq : ∀ t ∈ Set.Ioi (4 : ℝ), lyapW false t = ENNReal.ofReal (64 / t ^ 3) := fun t ht => by
        unfold lyapW; simp only [Bool.false_eq_true, ↓reduceIte, not_le.mpr ht.out]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hEq]
      rw [lintegral_const_mul_inv_cube (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_lt_top
  · have hle : ∫⁻ s in Set.Ioi (3 : ℝ), psiT s * lyapW true s ≤
        ∫⁻ s in Set.Ioi (3 : ℝ), ENNReal.ofReal ((567 / 10 : ℝ) / s ^ 3) := by
      refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
      have hs3 : 3 < s := hs
      unfold lyapW psiT
      simp only [hs3, ↓reduceIte]
      have hpsi : ENNReal.ofReal (1 - 1 / s ^ 2) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have : 0 ≤ 1 / s ^ 2 := by positivity
        linarith
      have hEq : (21 / 10 : ℝ) * (3 / s) ^ 3 = (567 / 10 : ℝ) / s ^ 3 := by ring
      rw [hEq]
      calc ENNReal.ofReal (1 - 1 / s ^ 2) * ENNReal.ofReal ((567 / 10 : ℝ) / s ^ 3)
          ≤ 1 * ENNReal.ofReal ((567 / 10 : ℝ) / s ^ 3) := by gcongr
        _ = ENNReal.ofReal ((567 / 10 : ℝ) / s ^ 3) := one_mul _
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_const_mul_inv_cube (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_lt_top

lemma pairNu0_lyapW_lt_top : pairNu0 lyapW < ∞ := by
  have hle : pairNu0 lyapW ≤ pairPsiOut lyapW := by
    unfold pairNu0 pairPsiOut
    refine le_trans ?_ le_self_add
    refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
    have ht2 : 2 ≤ t := ht
    have hk : kerW t ≤ 1 := by
      unfold kerW
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_one (by positivity)]
      nlinarith
    calc kerW t * lyapW false t ≤ 1 * lyapW false t := by gcongr
      _ = lyapW false t := one_mul _
  exact lt_of_le_of_lt hle pairPsiOut_lyapW_lt_top

/-- Master Green's sum identity: for any measurable `f` dominated by `C * lyapW` outside `A`,
    `∑' m, pairNu0 (Ktab^[m] f) = (3 / 4) * pairPsiOut f`. -/
lemma tsum_pairNu0_Ktab {f : Bool → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hdom : ∀ i s, (if i then 3 < s else 2 ≤ s) → f i s ≤ C * lyapW i s) :
    (∑' m : ℕ, pairNu0 (Ktab^[m] f)) = ENNReal.ofReal (3 / 4) * pairPsiOut f := by
  have hmeas_iter : ∀ n i, Measurable ((Ktab^[n] f) i) := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact measurable_Ktab ih i
  have hdom_iter : ∀ n i s, (if i then 3 < s else 2 ≤ s) →
      (Ktab^[n] f) i s ≤ C * ((ENNReal.ofReal (19 / 20)) ^ n * lyapW i s) := by
    intro n
    induction n with
    | zero => intro i s hs; simpa using hdom i s hs
    | succ n ih =>
      intro i s hs
      rw [Function.iterate_succ_apply']
      have hpow_ne : (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
        ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      calc Ktab (Ktab^[n] f) i s
          ≤ Ktab (fun b t => C * ((ENNReal.ofReal (19 / 20)) ^ n * lyapW b t)) i s := by
            unfold Ktab
            refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
            gcongr
            apply ih (!i) t
            cases i
            · simp only [Bool.not_false, ↓reduceIte]
              simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
              exact ht.1
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
              simp only [↓reduceIte] at hs; linarith
        _ = C * ((ENNReal.ofReal (19 / 20)) ^ n * Ktab lyapW i s) := by
            rw [Ktab_const_mul hC, Ktab_const_mul hpow_ne]
        _ ≤ C * ((ENNReal.ofReal (19 / 20)) ^ n * (ENNReal.ofReal (19 / 20) * lyapW i s)) := by
            gcongr; exact Ktab_lyapW_le i s hs
        _ = C * ((ENNReal.ofReal (19 / 20)) ^ (n + 1) * lyapW i s) := by rw [pow_succ]; ring
  have htele : ∀ N : ℕ, pairPsiOut f =
      ENNReal.ofReal (4 / 3) * (∑ m ∈ Finset.range N, pairNu0 (Ktab^[m] f)) +
      pairPsiOut (Ktab^[N] f) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, add_assoc]
      have hstep := pairPsiOut_eq_nu0_add_Ktab (hmeas_iter N)
      rw [Function.iterate_succ_apply', ← hstep]
      exact ih
  have hrem_le : ∀ N : ℕ, pairPsiOut (Ktab^[N] f) ≤
      C * (ENNReal.ofReal (19 / 20)) ^ N * pairPsiOut lyapW := by
    intro N
    unfold pairPsiOut
    have hCN : C * (ENNReal.ofReal (19 / 20)) ^ N ≠ ∞ :=
      ENNReal.mul_ne_top hC (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    have h1 : (∫⁻ s in Set.Ici (2 : ℝ), (Ktab^[N] f) false s) ≤
        C * (ENNReal.ofReal (19 / 20)) ^ N * (∫⁻ s in Set.Ici (2 : ℝ), lyapW false s) := by
      rw [← lintegral_const_mul' _ _ hCN]
      refine setLIntegral_mono' measurableSet_Ici fun s hs => ?_
      simpa [mul_assoc] using hdom_iter N false s hs
    have h2 : (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * (Ktab^[N] f) true s) ≤
        C * (ENNReal.ofReal (19 / 20)) ^ N * (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * lyapW true s) := by
      rw [← lintegral_const_mul' _ _ hCN]
      refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
      have hdom' := hdom_iter N true s hs
      calc psiT s * (Ktab^[N] f) true s
          ≤ psiT s * (C * ((ENNReal.ofReal (19 / 20)) ^ N * lyapW true s)) := by gcongr
        _ = C * (ENNReal.ofReal (19 / 20)) ^ N * (psiT s * lyapW true s) := by ring
    rw [mul_add]
    exact add_le_add h1 h2
  have hrem_zero : Tendsto (fun N => pairPsiOut (Ktab^[N] f)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hrem_le
    have hpow : Tendsto (fun N : ℕ => (ENNReal.ofReal (19 / 20)) ^ N) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num))
    have h1 := ENNReal.Tendsto.const_mul hpow (Or.inr hC)
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr pairPsiOut_lyapW_lt_top.ne)
    simpa using h2
  have hsum_lim : Tendsto (fun N => ENNReal.ofReal (4 / 3) * (∑ m ∈ Finset.range N, pairNu0 (Ktab^[m] f)))
      atTop (𝓝 (ENNReal.ofReal (4 / 3) * (∑' m : ℕ, pairNu0 (Ktab^[m] f)))) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_nat_tsum _) (Or.inr ENNReal.ofReal_ne_top)
  have hboth : Tendsto (fun N => ENNReal.ofReal (4 / 3) * (∑ m ∈ Finset.range N, pairNu0 (Ktab^[m] f)) +
      pairPsiOut (Ktab^[N] f)) atTop (𝓝 (ENNReal.ofReal (4 / 3) * (∑' m : ℕ, pairNu0 (Ktab^[m] f)) + 0)) :=
    hsum_lim.add hrem_zero
  have hconst : Tendsto (fun _ : ℕ => pairPsiOut f) atTop (𝓝 (pairPsiOut f)) := tendsto_const_nhds
  have hEq43 : pairPsiOut f = ENNReal.ofReal (4 / 3) * (∑' m : ℕ, pairNu0 (Ktab^[m] f)) := by
    have := tendsto_nhds_unique hconst (hboth.congr fun N => (htele N).symm)
    simpa using this
  rw [hEq43, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-! ## Section 3: First-Hit Measures, Renewal Measure `μ`, `hRen` Hypotheses, and `M ≤ 8` -/

lemma ennreal_tsum_eq_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ', add_comm]
      exact le_iSup (fun k => f 0 + ∑ i ∈ Finset.range k, f (i + 1)) n
  · refine iSup_le fun n => ?_
    have h : f 0 + ∑ i ∈ Finset.range n, f (i + 1) = ∑ i ∈ Finset.range (n + 1), f i := by
      rw [Finset.sum_range_succ', add_comm]
    rw [h]
    exact le_iSup (fun k => ∑ i ∈ Finset.range k, f i) (n + 1)

/-- Recursive raw set-function for first-hit log-decrement distribution (before wrapping as Measure). -/
noncomputable def hitFun : ℕ → Bool → ℝ → Set ℝ → ℝ≥0∞
  | 0, true, _, _ => 0
  | 0, false, s, E => ∫⁻ t in Set.Icc (s - 1) 3, kerW t * E.indicator 1 (step t)
  | n + 1, i, s, E =>
    ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' E)

lemma measurable_hitFun_shift (n : ℕ) (i : Bool) {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable (fun p : ℝ × ℝ => hitFun n i p.1 ((fun x => x + p.2) ⁻¹' E)) := by
  induction n generalizing i with
  | zero =>
    cases i
    · have hEq : (fun p : ℝ × ℝ => hitFun 0 false p.1 ((fun x => x + p.2) ⁻¹' E)) =
          fun p => ∫⁻ t, (if p.1 - 1 ≤ t ∧ t ≤ 3 then kerW t * E.indicator 1 (step t + p.2) else 0) ∂volume := by
        ext p
        unfold hitFun
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun t => ?_
        by_cases ht : p.1 - 1 ≤ t ∧ t ≤ 3
        · rw [Set.indicator_of_mem (show t ∈ Set.Icc (p.1 - 1) 3 from ht), if_pos ht]
          simp [Set.indicator_apply]
        · rw [Set.indicator_of_notMem (show t ∉ Set.Icc (p.1 - 1) 3 from ht), if_neg ht]
      rw [hEq]
      refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
        (f := fun q : (ℝ × ℝ) × ℝ => if q.1.1 - 1 ≤ q.2 ∧ q.2 ≤ 3 then kerW q.2 * E.indicator 1 (step q.2 + q.1.2) else 0) ?_
      have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 - 1 ≤ q.2 ∧ q.2 ≤ 3} :=
        (measurableSet_le ((measurable_fst.comp measurable_fst).sub measurable_const) measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const)
      have hind : Measurable (fun q : (ℝ × ℝ) × ℝ => E.indicator (1 : ℝ → ℝ≥0∞) (step q.2 + q.1.2)) :=
        (measurable_const.indicator hE).comp
          ((measurable_step.comp measurable_snd).add (measurable_snd.comp measurable_fst))
      exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hind) measurable_const
    · simp [hitFun]
  | succ n ih =>
    have hEq : (fun p : ℝ × ℝ => hitFun (n + 1) i p.1 ((fun x => x + p.2) ⁻¹' E)) =
        fun p => ∫⁻ t, (if t ∈ tabDom i p.1 then
          kerW t * hitFun n (!i) t ((fun x => x + (step t + p.2)) ⁻¹' E) else 0) ∂volume := by
      ext p
      change ∫⁻ t in tabDom i p.1, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' ((fun x => x + p.2) ⁻¹' E)) = _
      rw [← lintegral_indicator (measurableSet_tabDom i p.1)]
      refine lintegral_congr fun t => ?_
      have hpre : (fun x => x + step t) ⁻¹' ((fun x => x + p.2) ⁻¹' E) =
          (fun x => x + (step t + p.2)) ⁻¹' E := by
        ext x; simp [add_assoc]
      by_cases ht : t ∈ tabDom i p.1
      · rw [Set.indicator_of_mem ht, if_pos ht, hpre]
      · rw [Set.indicator_of_notMem ht, if_neg ht]
    rw [hEq]
    refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      (f := fun q : (ℝ × ℝ) × ℝ => if q.2 ∈ tabDom i q.1.1 then
        kerW q.2 * hitFun n (!i) q.2 ((fun x => x + (step q.2 + q.1.2)) ⁻¹' E) else 0) ?_
    have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ tabDom i q.1.1} := by
      cases i
      · change MeasurableSet {q : (ℝ × ℝ) × ℝ | max 3 (q.1.1 - 1) < q.2}
        exact measurableSet_lt
          (measurable_const.max ((measurable_fst.comp measurable_fst).sub measurable_const))
          measurable_snd
      · change MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 - 1 ≤ q.2}
        exact measurableSet_le ((measurable_fst.comp measurable_fst).sub measurable_const) measurable_snd
    have hrec : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        hitFun n (!i) q.2 ((fun x => x + (step q.2 + q.1.2)) ⁻¹' E)) :=
      (ih (!i)).comp (measurable_snd.prodMk
        ((measurable_step.comp measurable_snd).add (measurable_snd.comp measurable_fst)))
    exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hrec) measurable_const

lemma measurable_hitFun_step (n : ℕ) (i : Bool) {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable (fun t : ℝ => hitFun n i t ((fun x => x + step t) ⁻¹' E)) :=
  (measurable_hitFun_shift n i hE).comp (measurable_id.prodMk measurable_step)

lemma hitFun_empty (n : ℕ) (i : Bool) (s : ℝ) : hitFun n i s ∅ = 0 := by
  induction n generalizing i s with
  | zero => cases i <;> simp [hitFun]
  | succ n ih =>
    unfold hitFun
    simp [Set.preimage_empty, ih]

lemma hitFun_iUnion (n : ℕ) (i : Bool) (s : ℝ) {f : ℕ → Set ℝ}
    (hf : ∀ k, MeasurableSet (f k)) (hd : Pairwise (Function.onFun Disjoint f)) :
    hitFun n i s (⋃ k, f k) = ∑' k, hitFun n i s (f k) := by
  induction n generalizing i s f with
  | zero =>
    cases i
    · unfold hitFun
      have h1 : ∀ t, kerW t * (⋃ k, f k).indicator (1 : ℝ → ℝ≥0∞) (step t) =
          ∑' k, kerW t * (f k).indicator 1 (step t) := by
        intro t
        have hind : (⋃ k, f k).indicator (1 : ℝ → ℝ≥0∞) (step t) =
            ∑' k, (f k).indicator (1 : ℝ → ℝ≥0∞) (step t) := by
          by_cases hmem : step t ∈ ⋃ k, f k
          · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hmem
            rw [Set.indicator_of_mem hmem, tsum_eq_single k₀]
            · simp [Set.indicator_of_mem hk₀]
            · intro k hk
              have hnot : step t ∉ f k := fun h =>
                Set.disjoint_left.mp (hd hk) h hk₀
              exact Set.indicator_of_notMem hnot _
          · rw [Set.indicator_of_notMem hmem]
            symm; refine ENNReal.tsum_eq_zero.mpr fun k => ?_
            exact Set.indicator_of_notMem (fun hk => hmem (Set.mem_iUnion.mpr ⟨k, hk⟩)) _
        rw [hind, ← ENNReal.tsum_mul_left]
      simp_rw [h1]
      exact lintegral_tsum fun k =>
        (measurable_kerW.mul ((measurable_const.indicator (hf k)).comp measurable_step)).aemeasurable
    · simp [hitFun]
  | succ n ih =>
    change ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (⋃ k, f k)) =
      ∑' k, ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (f k))
    have h1 : ∀ t, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (⋃ k, f k)) =
        ∑' k, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (f k)) := by
      intro t
      rw [Set.preimage_iUnion, ih (!i) t
        (fun k => (hf k).preimage (measurable_add_const (step t)))
        (fun k l hkl => (hd hkl).preimage _), ← ENNReal.tsum_mul_left]
    simp_rw [h1]
    exact lintegral_tsum fun k =>
      (measurable_kerW.mul (measurable_hitFun_step n (!i) (hf k))).aemeasurable

noncomputable def hitMeas (n : ℕ) (i : Bool) (s : ℝ) : Measure ℝ :=
  Measure.ofMeasurable (fun E _ => hitFun n i s E) (hitFun_empty n i s)
    (fun _ hf hd => hitFun_iUnion n i s hf hd)

lemma hitMeas_apply (n : ℕ) (i : Bool) (s : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    hitMeas n i s E = hitFun n i s E :=
  Measure.ofMeasurable_apply E hE

/-- General helper: if a measure `ν` satisfies `ν E = ∫⁻ t in S, w t * κ t E` on measurable sets,
    then `∫⁻ x, g x ∂ν = ∫⁻ t in S, w t * ∫⁻ x, g x ∂(κ t)` for all measurable `g`. -/
lemma lintegral_eq_setLIntegral_kernel {ν : Measure ℝ} {S : Set ℝ} {w : ℝ → ℝ≥0∞}
    {κ : ℝ → Measure ℝ} (hw : Measurable w)
    (hmeas : ∀ E, MeasurableSet E → Measurable (fun t => κ t E))
    (happly : ∀ E, MeasurableSet E → ν E = ∫⁻ t in S, w t * κ t E)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂ν = ∫⁻ t in S, w t * ∫⁻ x, g x ∂(κ t) := by
  have hsf : ∀ f : SimpleFunc ℝ ℝ≥0∞,
      ∫⁻ x, f x ∂ν = ∫⁻ t in S, w t * ∫⁻ x, f x ∂(κ t) := by
    intro f
    refine SimpleFunc.induction ?_ ?_ f
    · intro c E hE
      have hcoe : (SimpleFunc.piecewise E hE (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0) : ℝ → ℝ≥0∞) =
          E.indicator (fun _ => c) := by
        ext x; by_cases hx : x ∈ E <;> simp [hx]
      rw [hcoe, lintegral_indicator_const hE, happly E hE]
      have h2 : ∀ t, ∫⁻ x, E.indicator (fun _ => c) x ∂(κ t) = c * κ t E := fun t =>
        lintegral_indicator_const hE c
      simp_rw [h2]
      have h3 : ∀ t, w t * (c * κ t E) = c * (w t * κ t E) := fun t => by ring
      simp_rw [h3]
      rw [lintegral_const_mul c (f := fun t => w t * κ t E) (hw.mul (hmeas E hE))]
    · intro f1 f2 _ ih1 ih2
      simp only [SimpleFunc.coe_add, Pi.add_apply]
      rw [lintegral_add_left f1.measurable, ih1, ih2]
      have h2 : ∀ t, ∫⁻ x, (f1 x + f2 x) ∂(κ t) = (∫⁻ x, f1 x ∂(κ t)) + (∫⁻ x, f2 x ∂(κ t)) :=
        fun t => lintegral_add_left f1.measurable _
      simp_rw [h2, mul_add]
      have hf1_m : Measurable (fun t => ∫⁻ x, f1 x ∂(κ t)) := by
        have hsum : (fun t => ∫⁻ x, f1 x ∂(κ t)) =
            fun t => ∑ c ∈ f1.range, c * κ t (f1 ⁻¹' {c}) := by
          ext t; exact SimpleFunc.lintegral_eq_lintegral f1 (κ t)
        rw [hsum]
        exact Finset.measurable_sum _ fun c _ =>
          measurable_const.mul (hmeas _ (f1.measurableSet_fiber c))
      exact (lintegral_add_left (f := fun t => w t * ∫⁻ x, f1 x ∂(κ t)) (hw.mul hf1_m) _).symm
  have hsup := SimpleFunc.iSup_eapprox_apply hg
  have hmono := SimpleFunc.monotone_eapprox g
  calc ∫⁻ x, g x ∂ν
      = ∫⁻ x, ⨆ n, (SimpleFunc.eapprox g n : ℝ → ℝ≥0∞) x ∂ν := by
        refine lintegral_congr fun x => (hsup x).symm
    _ = ⨆ n, ∫⁻ x, SimpleFunc.eapprox g n x ∂ν :=
        lintegral_iSup (fun n => (SimpleFunc.eapprox g n).measurable) hmono
    _ = ⨆ n, ∫⁻ t in S, w t * ∫⁻ x, SimpleFunc.eapprox g n x ∂(κ t) := by
        simp_rw [hsf]
    _ = ∫⁻ t in S, ⨆ n, w t * ∫⁻ x, SimpleFunc.eapprox g n x ∂(κ t) := by
        symm
        refine lintegral_iSup ?_ (fun m n hmn t => by gcongr; exact hmono hmn _)
        intro n
        refine hw.mul ?_
        have hsum : (fun t => ∫⁻ x, SimpleFunc.eapprox g n x ∂(κ t)) =
            fun t => ∑ c ∈ (SimpleFunc.eapprox g n).range,
              c * κ t ((SimpleFunc.eapprox g n) ⁻¹' {c}) := by
          ext t; exact SimpleFunc.lintegral_eq_lintegral _ _
        rw [hsum]
        exact Finset.measurable_sum _ fun c _ =>
          measurable_const.mul (hmeas _ ((SimpleFunc.eapprox g n).measurableSet_fiber c))
    _ = ∫⁻ t in S, w t * ∫⁻ x, g x ∂(κ t) := by
        refine lintegral_congr fun t => ?_
        rw [← ENNReal.mul_iSup]
        congr 1
        rw [← lintegral_iSup (fun n => (SimpleFunc.eapprox g n).measurable) hmono]
        exact lintegral_congr fun x => hsup x

lemma lintegral_hitMeas_zero_false (s : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(hitMeas 0 false s) = ∫⁻ t in Set.Icc (s - 1) 3, kerW t * g (step t) := by
  have h1 := lintegral_eq_setLIntegral_kernel
    (ν := hitMeas 0 false s) (S := Set.Icc (s - 1) 3) (w := kerW)
    (κ := fun t => Measure.dirac (step t)) measurable_kerW
    (fun E hE => by
      have : (fun t => Measure.dirac (step t) E) = fun t => E.indicator 1 (step t) := by
        ext t; exact Measure.dirac_apply' _ hE
      rw [this]
      exact (measurable_const.indicator hE).comp measurable_step)
    (fun E hE => by
      rw [hitMeas_apply _ _ _ hE]
      unfold hitFun
      refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [Measure.dirac_apply' _ hE])
    hg
  rw [h1]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  rw [lintegral_dirac' _ hg]

lemma lintegral_hitMeas_zero_true (s : ℝ) {g : ℝ → ℝ≥0∞} :
    ∫⁻ x, g x ∂(hitMeas 0 true s) = 0 := by
  have h0 : hitMeas 0 true s = 0 := by
    ext E hE; rw [hitMeas_apply _ _ _ hE]; simp [hitFun]
  rw [h0, lintegral_zero_measure]

lemma lintegral_hitMeas_succ (n : ℕ) (i : Bool) (s : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(hitMeas (n + 1) i s) =
      ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, g (x + step t) ∂(hitMeas n (!i) t) := by
  have h1 := lintegral_eq_setLIntegral_kernel
    (ν := hitMeas (n + 1) i s) (S := tabDom i s) (w := kerW)
    (κ := fun t => (hitMeas n (!i) t).map (fun x => x + step t)) measurable_kerW
    (fun E hE => by
      have : (fun t => (hitMeas n (!i) t).map (fun x => x + step t) E) =
          fun t => hitFun n (!i) t ((fun x => x + step t) ⁻¹' E) := by
        ext t
        rw [Measure.map_apply (measurable_add_const (step t)) hE,
          hitMeas_apply _ _ _ (hE.preimage (measurable_add_const (step t)))]
      rw [this]
      exact measurable_hitFun_step n (!i) hE)
    (fun E hE => by
      rw [hitMeas_apply _ _ _ hE]
      change ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' E) = _
      refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
      rw [Measure.map_apply (measurable_add_const (step t)) hE,
        hitMeas_apply _ _ _ (hE.preimage (measurable_add_const (step t)))])
    hg
  rw [h1]
  refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
  rw [lintegral_map hg (measurable_add_const (step t))]

/-- The `(n + 2)`-step return measure to `A` starting from `A`. -/
noncomputable def muStep (n : ℕ) : Measure ℝ :=
  Measure.ofMeasurable
    (fun E _ => ∫⁻ t in Set.Ici (2 : ℝ), kerW t * hitFun n false t ((fun x => x + step t) ⁻¹' E))
    (by simp [hitFun_empty])
    (fun f hf hd => by
      have h1 : ∀ t, kerW t * hitFun n false t ((fun x => x + step t) ⁻¹' (⋃ k, f k)) =
          ∑' k, kerW t * hitFun n false t ((fun x => x + step t) ⁻¹' (f k)) := by
        intro t
        rw [Set.preimage_iUnion, hitFun_iUnion n false t
          (fun k => (hf k).preimage (measurable_add_const (step t)))
          (fun k l hkl => (hd hkl).preimage _), ← ENNReal.tsum_mul_left]
      simp_rw [h1]
      exact lintegral_tsum fun k =>
        (measurable_kerW.mul (measurable_hitFun_step n false (hf k))).aemeasurable)

lemma muStep_apply (n : ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    muStep n E = ∫⁻ t in Set.Ici (2 : ℝ), kerW t * hitMeas n false t ((fun x => x + step t) ⁻¹' E) := by
  unfold muStep
  rw [Measure.ofMeasurable_apply E hE]
  refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [hitMeas_apply _ _ _ (hE.preimage (measurable_add_const (step t)))]

lemma lintegral_muStep (n : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(muStep n) =
      ∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∫⁻ x, g (x + step t) ∂(hitMeas n false t) := by
  have h1 := lintegral_eq_setLIntegral_kernel
    (ν := muStep n) (S := Set.Ici (2 : ℝ)) (w := kerW)
    (κ := fun t => (hitMeas n false t).map (fun x => x + step t)) measurable_kerW
    (fun E hE => by
      have : (fun t => (hitMeas n false t).map (fun x => x + step t) E) =
          fun t => hitFun n false t ((fun x => x + step t) ⁻¹' E) := by
        ext t
        rw [Measure.map_apply (measurable_add_const (step t)) hE,
          hitMeas_apply _ _ _ (hE.preimage (measurable_add_const (step t)))]
      rw [this]
      exact measurable_hitFun_step n false hE)
    (fun E hE => by
      rw [muStep_apply n hE]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      rw [Measure.map_apply (measurable_add_const (step t)) hE])
    hg
  rw [h1]
  refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [lintegral_map hg (measurable_add_const (step t))]

/-- Total first-hit measure from `(i, s)` into `A`. -/
noncomputable def hitTotal (i : Bool) (s : ℝ) : Measure ℝ :=
  Measure.sum (fun n => hitMeas n i s)

/-- The renewal probability measure `μ` of log-decrements between visits to `A`. -/
noncomputable def muRen : Measure ℝ :=
  Measure.sum muStep

lemma hitMeas_univ (n : ℕ) (i : Bool) (s : ℝ) :
    hitMeas n i s Set.univ = (Ktab^[n] (Khit (fun _ _ => 1))) i s := by
  induction n generalizing i s with
  | zero =>
    rw [hitMeas_apply _ _ _ MeasurableSet.univ]
    cases i <;> simp [hitFun, Khit]
  | succ n ih =>
    rw [hitMeas_apply _ _ _ MeasurableSet.univ, Function.iterate_succ_apply']
    change ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' Set.univ) =
      ∫⁻ t in tabDom i s, kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t
    refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
    rw [Set.preimage_univ, ← hitMeas_apply _ _ _ MeasurableSet.univ, ih]

lemma muStep_univ (n : ℕ) :
    muStep n Set.univ = pairNu0 (Ktab^[n] (Khit (fun _ _ => 1))) := by
  rw [muStep_apply n MeasurableSet.univ]
  unfold pairNu0
  refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [Set.preimage_univ, hitMeas_univ]

lemma Khit_one_le_lyapW (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    Khit (fun _ _ => 1) i s ≤ ENNReal.ofReal (Real.log 3 + 2 / 3) * lyapW i s := by
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs
    unfold Khit
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    by_cases hs4 : s ≤ 4
    · unfold lyapW
      simp only [Bool.false_eq_true, ↓reduceIte, hs4, mul_one]
      have hsub : Set.Icc (s - 1) 3 ⊆ Set.Icc (1 : ℝ) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
      calc ∫⁻ t in Set.Icc (s - 1) 3, kerW t
          ≤ ∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t := lintegral_mono_set hsub
        _ = ENNReal.ofReal (Real.log 3 + 2 / 3) := by
            rw [lintegral_kerW_Icc (by norm_num) (by norm_num)]
            congr 1; norm_num; ring
    · have hempty : Set.Icc (s - 1) 3 = ∅ := Set.Icc_eq_empty (by linarith)
      rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
      exact bot_le
  · simp [Khit]

lemma measurable_Khit_one (i : Bool) : Measurable (Khit (fun _ _ => 1) i) := by
  cases i
  · have hEq : Khit (fun _ _ => 1) false =
        fun s => ∫⁻ t, (if s - 1 ≤ t ∧ t ≤ 3 then kerW t else 0) ∂volume := by
      ext s
      unfold Khit
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun t => ?_
      by_cases ht : s - 1 ≤ t ∧ t ≤ 3
      · rw [Set.indicator_of_mem (show t ∈ Set.Icc (s - 1) 3 from ht), if_pos ht]
      · rw [Set.indicator_of_notMem (show t ∉ Set.Icc (s - 1) 3 from ht), if_neg ht]
    rw [hEq]
    refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      (f := fun p : ℝ × ℝ => if p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3 then kerW p.2 else 0) ?_
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3} :=
      (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    exact Measurable.ite hset (measurable_kerW.comp measurable_snd) measurable_const
  · unfold Khit; simp only [↓reduceIte]; exact measurable_const

/-- `muRen` is a probability measure: `muRen Set.univ = 1`. -/
local instance isProbabilityMeasure_muRen : IsProbabilityMeasure muRen := by
  constructor
  unfold muRen
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [muStep_univ]
  rw [tsum_pairNu0_Ktab measurable_Khit_one ENNReal.ofReal_ne_top Khit_one_le_lyapW]
  rw [pairPsiOut_Khit measurable_const]
  unfold pairPsiIn
  simp only [mul_one]
  rw [lintegral_psiT_Icc_one_three, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma hitMeas_support (n : ℕ) (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    hitMeas n i s (Set.Ioc 0 ((n + 1 : ℝ) * Real.log 2))ᶜ = 0 := by
  induction n generalizing i s with
  | zero =>
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs
      have hmeas : MeasurableSet (Set.Ioc 0 ((↑(0 : ℕ) + 1 : ℝ) * Real.log 2))ᶜ :=
        measurableSet_Ioc.compl
      rw [hitMeas_apply _ _ _ hmeas]
      unfold hitFun
      have h0 : ∀ t ∈ Set.Icc (s - 1) 3,
          kerW t * (Set.Ioc 0 ((↑(0 : ℕ) + 1 : ℝ) * Real.log 2))ᶜ.indicator 1 (step t) = 0 := by
        intro t ht
        have ht1 : 1 ≤ t := by linarith [ht.1]
        have hmem : step t ∈ Set.Ioc 0 ((↑(0 : ℕ) + 1 : ℝ) * Real.log 2) :=
          ⟨step_pos (t := t) (by linarith), by simpa using step_le_log_two ht1⟩
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
    · rw [hitMeas_apply _ _ _ measurableSet_Ioc.compl]; simp [hitFun]
  | succ n ih =>
    have hmeas : MeasurableSet (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * Real.log 2))ᶜ :=
      measurableSet_Ioc.compl
    rw [hitMeas_apply _ _ _ hmeas]
    change ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * Real.log 2))ᶜ) = 0
    have h0 : ∀ t ∈ tabDom i s,
        kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * Real.log 2))ᶜ) = 0 := by
      intro t ht
      have hdom' : if !i then 3 < t else 2 ≤ t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte]
          simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
          exact ht.1
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
          simp only [↓reduceIte] at hs; linarith
      have ht1 : 1 ≤ t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte] at hdom'; linarith
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdom'; linarith
      have hsub : (fun x => x + step t) ⁻¹' (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * Real.log 2))ᶜ ⊆
          (Set.Ioc 0 ((n + 1 : ℝ) * Real.log 2))ᶜ := by
        intro x hx
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ioc] at hx ⊢
        intro hmem
        apply hx
        have hs1 := step_pos (t := t) (by linarith)
        have hs2 := step_le_log_two ht1
        refine ⟨by linarith [hmem.1], ?_⟩
        have hcast : ((↑(n + 1) + 1 : ℝ) * Real.log 2) = (↑n + 1 : ℝ) * Real.log 2 + Real.log 2 := by
          push_cast; ring
        linarith [hmem.2]
      rw [← hitMeas_apply _ _ _ (hmeas.preimage (measurable_add_const (step t)))]
      have hle : hitMeas n (!i) t ((fun x => x + step t) ⁻¹' (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * Real.log 2))ᶜ) ≤
          hitMeas n (!i) t (Set.Ioc 0 ((n + 1 : ℝ) * Real.log 2))ᶜ := measure_mono hsub
      rw [ih (!i) t hdom'] at hle
      rw [nonpos_iff_eq_zero.mp hle, mul_zero]
    rw [setLIntegral_congr_fun (measurableSet_tabDom i s) h0, lintegral_zero]

lemma muStep_support (n : ℕ) :
    muStep n (Set.Ioc 0 ((n + 2 : ℝ) * Real.log 2))ᶜ = 0 := by
  have hmeas : MeasurableSet (Set.Ioc 0 ((n + 2 : ℝ) * Real.log 2))ᶜ := measurableSet_Ioc.compl
  rw [muStep_apply n hmeas]
  have h0 : ∀ t ∈ Set.Ici (2 : ℝ),
      kerW t * hitMeas n false t ((fun x => x + step t) ⁻¹' (Set.Ioc 0 ((n + 2 : ℝ) * Real.log 2))ᶜ) = 0 := by
    intro t ht
    have ht2 : 2 ≤ t := ht
    have hsub : (fun x => x + step t) ⁻¹' (Set.Ioc 0 ((n + 2 : ℝ) * Real.log 2))ᶜ ⊆
        (Set.Ioc 0 ((n + 1 : ℝ) * Real.log 2))ᶜ := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ioc] at hx ⊢
      intro hmem
      apply hx
      have hs1 := step_pos (t := t) (by linarith)
      have hs2 := step_le_log_two (t := t) (by linarith)
      refine ⟨by linarith [hmem.1], ?_⟩
      have hcast : ((↑n + 2 : ℝ) * Real.log 2) = (↑n + 1 : ℝ) * Real.log 2 + Real.log 2 := by ring
      linarith [hmem.2]
    have hle := measure_mono (μ := hitMeas n false t) hsub
    rw [hitMeas_support n false t ht2] at hle
    rw [nonpos_iff_eq_zero.mp hle, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ici h0, lintegral_zero]

lemma muRen_Iic_zero : muRen (Set.Iic (0 : ℝ)) = 0 := by
  unfold muRen
  rw [Measure.sum_apply _ measurableSet_Iic]
  have h0 : ∀ n : ℕ, muStep n (Set.Iic (0 : ℝ)) = 0 := by
    intro n
    have hsub : Set.Iic (0 : ℝ) ⊆ (Set.Ioc 0 ((n + 2 : ℝ) * Real.log 2))ᶜ := by
      intro x hx hmem; exact not_lt_of_ge hx hmem.1
    exact measure_mono_null hsub (muStep_support n)
  simp [h0]

lemma muRen_ae_pos : ∀ᵐ x ∂muRen, 0 < x := by
  rw [ae_iff]
  have : {x : ℝ | ¬ 0 < x} = Set.Iic (0 : ℝ) := by ext x; simp
  rw [this]
  exact muRen_Iic_zero

lemma muStep_univ_le (n : ℕ) :
    muStep n Set.univ ≤ ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * pairNu0 lyapW := by
  rw [muStep_univ]
  have hdom : ∀ i s, (if i then 3 < s else 2 ≤ s) →
      (Ktab^[n] (Khit (fun _ _ => 1))) i s ≤
        ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * lyapW i s := by
    induction n with
    | zero => intro i s hs; simpa using Khit_one_le_lyapW i s hs
    | succ n ih =>
      intro i s hs
      rw [Function.iterate_succ_apply']
      have hc : ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      calc Ktab (Ktab^[n] (Khit (fun _ _ => 1))) i s
          ≤ Ktab (fun b t => (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) * lyapW b t) i s := by
            unfold Ktab
            refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
            gcongr
            apply ih (!i) t
            cases i
            · simp only [Bool.not_false, ↓reduceIte]
              simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
              exact ht.1
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
              simp only [↓reduceIte] at hs; linarith
        _ = (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) * Ktab lyapW i s :=
            Ktab_const_mul hc _ _ _
        _ ≤ (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) *
              (ENNReal.ofReal (19 / 20) * lyapW i s) := by gcongr; exact Ktab_lyapW_le i s hs
        _ = ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ (n + 1) * lyapW i s := by
            rw [pow_succ]; ring
  unfold pairNu0
  have hc : ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [← lintegral_const_mul' _ _ hc]
  refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
  calc kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) false t
      ≤ kerW t * (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * lyapW false t) := by
        gcongr; exact hdom false t ht
    _ = ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * (kerW t * lyapW false t) := by
        ring

/-- `id ∈ L²(muRen)` from geometric decay of `muStep n Set.univ` and `X ≤ (n + 2) * log 2`. -/
lemma memLp_id_two_muRen : MemLp (id : ℝ → ℝ) 2 muRen := by
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, id_eq]
  unfold muRen
  rw [lintegral_sum_measure]
  have hterm : ∀ n : ℕ, (∫⁻ x, ‖x‖ₑ ^ 2 ∂(muStep n)) ≤
      ENNReal.ofReal (((n + 2 : ℝ) * Real.log 2) ^ 2 * (Real.log 3 + 2 / 3)) *
        (ENNReal.ofReal (19 / 20)) ^ n * pairNu0 lyapW := by
    intro n
    have hae : ∀ᵐ x ∂(muStep n), ‖x‖ₑ ^ 2 ≤ ENNReal.ofReal (((n + 2 : ℝ) * Real.log 2) ^ 2) := by
      have h0 := muStep_support n
      rw [ae_iff]
      refine measure_mono_null ?_ h0
      intro x hx hmem
      apply hx
      have hnn : 0 ≤ x := hmem.1.le
      have hle : x ≤ (n + 2 : ℝ) * Real.log 2 := hmem.2
      rw [Real.enorm_eq_ofReal hnn, ← ENNReal.ofReal_pow hnn]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hnn hle 2)
    calc ∫⁻ x, ‖x‖ₑ ^ 2 ∂(muStep n)
        ≤ ∫⁻ _, ENNReal.ofReal (((n + 2 : ℝ) * Real.log 2) ^ 2) ∂(muStep n) :=
          lintegral_mono_ae hae
      _ = ENNReal.ofReal (((n + 2 : ℝ) * Real.log 2) ^ 2) * muStep n Set.univ :=
          lintegral_const _
      _ ≤ ENNReal.ofReal (((n + 2 : ℝ) * Real.log 2) ^ 2) *
            (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * pairNu0 lyapW) := by
          gcongr; exact muStep_univ_le n
      _ = ENNReal.ofReal (((n + 2 : ℝ) * Real.log 2) ^ 2 * (Real.log 3 + 2 / 3)) *
            (ENNReal.ofReal (19 / 20)) ^ n * pairNu0 lyapW := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ pairNu0_lyapW_lt_top
  -- Show ∑' n, ((n + 2) * log 2)^2 * (log 3 + 2/3) * (19/20)^n < ∞
  have hsum_real : Summable (fun n : ℕ =>
      (((n + 2 : ℝ) * Real.log 2) ^ 2 * (Real.log 3 + 2 / 3)) * (19 / 20 : ℝ) ^ n) := by
    have h2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * (19 / 20 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
    have h1 : Summable (fun n : ℕ => (n : ℝ) * (19 / 20 : ℝ) ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(19 / 20 : ℝ)‖ < 1)
    have h0 : Summable (fun n : ℕ => (19 / 20 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hcomb : Summable (fun n : ℕ => ((n + 2 : ℝ) ^ 2) * (19 / 20 : ℝ) ^ n) := by
      have := (h2.add (h1.mul_left 4)).add (h0.mul_left 4)
      refine this.congr fun n => ?_
      ring
    have hmul := hcomb.mul_left (Real.log 2 ^ 2 * (Real.log 3 + 2 / 3))
    refine hmul.congr fun n => ?_
    ring
  have htsum_eq : (∑' n : ℕ, ENNReal.ofReal (((n + 2 : ℝ) * Real.log 2) ^ 2 * (Real.log 3 + 2 / 3)) *
        (ENNReal.ofReal (19 / 20)) ^ n) =
      ENNReal.ofReal (∑' n : ℕ, (((n + 2 : ℝ) * Real.log 2) ^ 2 * (Real.log 3 + 2 / 3)) * (19 / 20 : ℝ) ^ n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by
      have hlog3 : 0 ≤ Real.log 3 + 2 / 3 := by
        have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num); linarith
      positivity) hsum_real]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by
      have hlog3 : 0 ≤ Real.log 3 + 2 / 3 := by
        have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num); linarith
      positivity)]
  rw [htsum_eq]
  exact ENNReal.ofReal_lt_top

lemma integrable_id_muRen : Integrable (fun x : ℝ => x) muRen :=
  memLp_id_two_muRen.integrable (by norm_num)

lemma integral_muRen_pos : 0 < ∫ x, x ∂muRen := by
  have h1 : 0 < ∫⁻ x, ENNReal.ofReal x ∂muRen := by
    have hne : ∫⁻ x, ENNReal.ofReal x ∂muRen ≠ 0 := by
      intro h0
      rw [lintegral_eq_zero_iff ENNReal.measurable_ofReal] at h0
      have hboth := muRen_ae_pos.and h0
      have hemp : (Set.univ : Set ℝ) =ᵐ[muRen] (∅ : Set ℝ) := by
        filter_upwards [hboth] with x ⟨hpos, hzero⟩
        have : 0 < ENNReal.ofReal x := ENNReal.ofReal_pos.mpr hpos
        simp [hzero] at this
      have h10 : muRen Set.univ = 0 := by rw [measure_congr hemp]; simp
      simp [measure_univ] at h10
    exact pos_iff_ne_zero.mpr hne
  have hEq : ENNReal.ofReal (∫ x, x ∂muRen) = ∫⁻ x, ENNReal.ofReal x ∂muRen :=
    ofReal_integral_eq_lintegral_ofReal integrable_id_muRen (muRen_ae_pos.mono fun _ h => h.le)
  rw [← hEq] at h1
  exact ENNReal.ofReal_pos.mp h1

lemma lintegral_exp_neg_muRen_lt_one :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂muRen) < 1 := by
  -- Use muStep 0 on t₀ ∈ [2, 3], t₁ ∈ [2, 3]: step t₀ + step t₁ ≥ 2 * log (4/3) > 0
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(1 * x)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)
  -- Split as ∫_{x ≤ 0} + ∫_{x > 0}; actually just note exp(-x) ≤ 1 a.e. and < 1 on a positive-measure set!
  have hae_lt : ∀ᵐ x ∂muRen, ENNReal.ofReal (Real.exp (-(1 * x))) < 1 := by
    filter_upwards [muRen_ae_pos] with x hx
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hae_le : ∀ᵐ x ∂muRen, ENNReal.ofReal (Real.exp (-(1 * x))) ≤ 1 :=
    hae_lt.mono fun _ h => h.le
  -- Check ∫⁻ (1 - exp(-x)) > 0!
  have hdiff_pos : 0 < ∫⁻ x, (1 - ENNReal.ofReal (Real.exp (-(1 * x)))) ∂muRen := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [lintegral_eq_zero_iff (f := fun x => 1 - ENNReal.ofReal (Real.exp (-(1 * x))))
      (measurable_const.sub hmeas)] at h0
    have hboth := hae_lt.and h0
    have hemp : (Set.univ : Set ℝ) =ᵐ[muRen] (∅ : Set ℝ) := by
      filter_upwards [hboth] with x ⟨hlt, hsub⟩
      have hpos : 0 < 1 - ENNReal.ofReal (Real.exp (-(1 * x))) := tsub_pos_of_lt hlt
      have hsub' : 1 - ENNReal.ofReal (Real.exp (-(1 * x))) = 0 := hsub
      rw [hsub'] at hpos
      exact absurd hpos (lt_irrefl _)
    have h10 : muRen Set.univ = 0 := by rw [measure_congr hemp]; simp
    simp [measure_univ] at h10
  have hsum : (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂muRen) +
      (∫⁻ x, (1 - ENNReal.ofReal (Real.exp (-(1 * x)))) ∂muRen) = 1 := by
    rw [← lintegral_add_left (f := fun x => ENNReal.ofReal (Real.exp (-(1 * x)))) hmeas]
    have hEq : (fun x => ENNReal.ofReal (Real.exp (-(1 * x))) +
        (1 - ENNReal.ofReal (Real.exp (-(1 * x))))) =ᵐ[muRen] fun _ => (1 : ℝ≥0∞) := by
      filter_upwards [hae_le] with x hx
      exact add_tsub_cancel_of_le hx
    rw [lintegral_congr_ae hEq, lintegral_const, one_mul, measure_univ]
  have hfin : (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂muRen) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂muRen
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂muRen := lintegral_mono_ae hae_le
      _ = 1 := by simp
  -- a + b = 1, b > 0 => a < 1
  by_contra hge
  push Not at hge
  have h1 : 1 < (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂muRen) +
      (∫⁻ x, (1 - ENNReal.ofReal (Real.exp (-(1 * x)))) ∂muRen) := by
    calc (1 : ℝ≥0∞) = 1 + 0 := (add_zero 1).symm
      _ < (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂muRen) +
          (∫⁻ x, (1 - ENNReal.ofReal (Real.exp (-(1 * x)))) ∂muRen) :=
        ENNReal.add_lt_add_of_le_of_lt ENNReal.one_ne_top hge hdiff_pos
  exact (ne_of_lt h1) hsum.symm

/-- Non-lattice condition: `muRen` puts mass `< 1` on any arithmetic progression `a + ℤ * r`. -/
lemma muRen_non_lattice (a r : ℝ) :
    muRen {x : ℝ | ∃ k : ℤ, x = a + (k : ℝ) * r} ≠ 1 := by
  let S : Set ℝ := {x : ℝ | ∃ k : ℤ, x = a + (k : ℝ) * r}
  have hS_cnt : S.Countable := by
    have : S = Set.range (fun k : ℤ => a + (k : ℝ) * r) := by
      ext x; simp [S, eq_comm]
    rw [this]; exact Set.countable_range _
  have hS_meas : MeasurableSet S := hS_cnt.measurableSet
  -- First, muStep 0 S = 0 because for fixed t₀, t₁ ↦ step t₀ + step t₁ is injective on (0, ∞)
  have h0 : muStep 0 S = 0 := by
    rw [muStep_apply 0 hS_meas]
    have hz : ∀ t₀ ∈ Set.Ici (2 : ℝ),
        kerW t₀ * hitMeas 0 false t₀ ((fun x => x + step t₀) ⁻¹' S) = 0 := by
      intro t₀ ht₀
      rw [hitMeas_apply _ _ _ (hS_meas.preimage (measurable_add_const (step t₀)))]
      unfold hitFun
      have hpre_cnt : (Set.Icc (t₀ - 1) 3 ∩ (fun t₁ => step t₁ + step t₀) ⁻¹' S).Countable := by
        refine (Set.countable_range (fun k : ℤ => 1 / (Real.exp (a + (k : ℝ) * r - step t₀) - 1))).mono ?_
        rintro t₁ ⟨ht₁_icc, k, hk⟩
        refine ⟨k, ?_⟩
        have ht₁_pos : 0 < t₁ := by linarith [ht₁_icc.1, ht₀.out]
        dsimp only at hk
        have hstep : Real.log (1 + 1 / t₁) = a + (k : ℝ) * r - step t₀ := by
          change step t₁ = _; linarith
        have hexp : 1 + 1 / t₁ = Real.exp (a + (k : ℝ) * r - step t₀) := by
          rw [← hstep, Real.exp_log (by positivity)]
        have hsub : Real.exp (a + (k : ℝ) * r - step t₀) - 1 = 1 / t₁ := by linarith
        dsimp only
        rw [hsub, one_div_one_div]
      have hnull : volume (Set.Icc (t₀ - 1) 3 ∩ (fun t₁ => step t₁ + step t₀) ⁻¹' S) = 0 :=
        hpre_cnt.measure_zero volume
      have hae : (fun t₁ => kerW t₁ * ((fun x => x + step t₀) ⁻¹' S).indicator 1 (step t₁))
          =ᵐ[volume.restrict (Set.Icc (t₀ - 1) 3)] fun _ => 0 := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
        have hcompl : ∀ᵐ t₁ ∂volume, t₁ ∉ Set.Icc (t₀ - 1) 3 ∩ (fun t₁ => step t₁ + step t₀) ⁻¹' S := by
          rw [ae_iff]
          convert hnull using 2
          ext x; simp [and_assoc]
        filter_upwards [hcompl] with t₁ ht₁ hmem
        have hnot : step t₁ + step t₀ ∉ S := fun h => ht₁ ⟨hmem, h⟩
        simp [Set.indicator_of_notMem (show step t₁ ∉ (fun x => x + step t₀) ⁻¹' S from hnot)]
      rw [lintegral_congr_ae hae, lintegral_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ici hz, lintegral_zero]
  -- Second, muStep 0 Set.univ > 0 (on t₀ ∈ [2, 3], t₁ ∈ [2, 3])
  have hpos : 0 < muStep 0 Set.univ := by
    rw [muStep_univ]
    unfold pairNu0 Khit
    simp only [Function.iterate_zero, id_eq, Bool.false_eq_true, ↓reduceIte, mul_one]
    have hlow : ∀ t₀ ∈ Set.Icc (2 : ℝ) 3,
        ENNReal.ofReal (4 / 9) * ENNReal.ofReal (4 / 9) ≤
          kerW t₀ * ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ := by
      intro t₀ ht₀
      have hk0 : ENNReal.ofReal (4 / 9) ≤ kerW t₀ := by
        unfold kerW; apply ENNReal.ofReal_le_ofReal
        have ht0_pos : 0 < t₀ := by linarith [ht₀.1]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [ht₀.1, ht₀.2]
      have hint : ENNReal.ofReal (4 / 9) ≤ ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ := by
        have hsub : Set.Icc (2 : ℝ) 3 ⊆ Set.Icc (t₀ - 1) 3 := fun t ht => ⟨by linarith [ht.1, ht₀.2], ht.2⟩
        calc ENNReal.ofReal (4 / 9)
            = ∫⁻ _ in Set.Icc (2 : ℝ) 3, ENNReal.ofReal (4 / 9) := by
              rw [setLIntegral_const, Real.volume_Icc]; norm_num
          _ ≤ ∫⁻ t₁ in Set.Icc (2 : ℝ) 3, kerW t₁ := by
              refine setLIntegral_mono' measurableSet_Icc fun t₁ ht₁ => ?_
              unfold kerW; apply ENNReal.ofReal_le_ofReal
              have ht1_pos : 0 < t₁ := by linarith [ht₁.1]
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]
              nlinarith [ht₁.1, ht₁.2]
          _ ≤ ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ := lintegral_mono_set hsub
      exact mul_le_mul' hk0 hint
    have hsub23 : Set.Icc (2 : ℝ) 3 ⊆ Set.Ici (2 : ℝ) := fun t ht => ht.1
    have hge : ENNReal.ofReal (4 / 9) * ENNReal.ofReal (4 / 9) ≤
        ∫⁻ t₀ in Set.Ici (2 : ℝ), kerW t₀ * ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ := by
      calc ENNReal.ofReal (4 / 9) * ENNReal.ofReal (4 / 9)
          = ∫⁻ _ in Set.Icc (2 : ℝ) 3, ENNReal.ofReal (4 / 9) * ENNReal.ofReal (4 / 9) := by
            rw [setLIntegral_const, Real.volume_Icc]; norm_num
        _ ≤ ∫⁻ t₀ in Set.Icc (2 : ℝ) 3, kerW t₀ * ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ :=
            setLIntegral_mono' measurableSet_Icc hlow
        _ ≤ ∫⁻ t₀ in Set.Ici (2 : ℝ), kerW t₀ * ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ :=
            lintegral_mono_set hsub23
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne') hge
  -- Therefore muRen S ≤ 1 - muStep 0 Set.univ < 1
  have hlt : muRen S < 1 := by
    unfold muRen
    rw [Measure.sum_apply _ hS_meas, ennreal_tsum_eq_zero_add, h0, zero_add]
    have hle : (∑' n : ℕ, muStep (n + 1) S) ≤ ∑' n : ℕ, muStep (n + 1) Set.univ :=
      ENNReal.tsum_le_tsum fun n => measure_mono (Set.subset_univ _)
    have htot : muStep 0 Set.univ + ∑' n : ℕ, muStep (n + 1) Set.univ = 1 := by
      rw [← ennreal_tsum_eq_zero_add (fun n => muStep n Set.univ), ← Measure.sum_apply _ MeasurableSet.univ]
      exact isProbabilityMeasure_muRen.measure_univ
    refine lt_of_le_of_lt hle ?_
    have hfin : (∑' n : ℕ, muStep (n + 1) Set.univ) ≠ ∞ := by
      intro hinf; rw [hinf, add_top] at htot; exact ENNReal.top_ne_one htot
    calc ∑' n : ℕ, muStep (n + 1) Set.univ
        = 0 + ∑' n : ℕ, muStep (n + 1) Set.univ := (zero_add _).symm
      _ < muStep 0 Set.univ + ∑' n : ℕ, muStep (n + 1) Set.univ :=
          ENNReal.add_lt_add_right hfin hpos
      _ = 1 := htot
  exact ne_of_lt hlt

/-! ### Kac Formula for `∫ x ∂muRen` and Elementary Proof of `0 < M ∧ M ≤ 8` -/

lemma hitTotal_univ_eq (i : Bool) (s : ℝ) :
    hitTotal i s Set.univ = ∑' n : ℕ, (Ktab^[n] (Khit (fun _ _ => 1))) i s := by
  unfold hitTotal
  rw [Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr fun n => hitMeas_univ n i s

lemma hitTotal_univ_le_lyapW (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    hitTotal i s Set.univ ≤ ENNReal.ofReal (20 * (Real.log 3 + 2 / 3)) * lyapW i s := by
  rw [hitTotal_univ_eq]
  have hterm : ∀ n : ℕ, (Ktab^[n] (Khit (fun _ _ => 1))) i s ≤
      ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * lyapW i s := by
    intro n
    induction n generalizing i s with
    | zero => simpa using Khit_one_le_lyapW i s hs
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hc : ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      calc Ktab (Ktab^[n] (Khit (fun _ _ => 1))) i s
          ≤ Ktab (fun b t => (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) * lyapW b t) i s := by
            unfold Ktab
            refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
            gcongr; apply ih (!i) t
            cases i
            · simp only [Bool.not_false, ↓reduceIte]
              simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
              exact ht.1
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
              simp only [↓reduceIte] at hs; linarith
        _ = (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) * Ktab lyapW i s :=
            Ktab_const_mul hc _ _ _
        _ ≤ (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) *
              (ENNReal.ofReal (19 / 20) * lyapW i s) := by gcongr; exact Ktab_lyapW_le i s hs
        _ = ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ (n + 1) * lyapW i s := by
            rw [pow_succ]; ring
  calc ∑' n : ℕ, (Ktab^[n] (Khit (fun _ _ => 1))) i s
      ≤ ∑' n : ℕ, (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) * lyapW i s :=
        ENNReal.tsum_le_tsum hterm
    _ = (ENNReal.ofReal (Real.log 3 + 2 / 3) * ∑' n : ℕ, (ENNReal.ofReal (19 / 20)) ^ n) * lyapW i s := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (20 * (Real.log 3 + 2 / 3)) * lyapW i s := by
        congr 1
        rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
        have h1 : (1 : ℝ) - 19 / 20 = 1 / 20 := by norm_num
        rw [h1, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by
          have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num); linarith)]
        congr 1; ring

lemma hitTotal_false_two_pos : 0 < hitTotal false 2 Set.univ := by
  rw [hitTotal_univ_eq]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum 0)
  simp only [Function.iterate_zero, id_eq, Khit, Bool.false_eq_true, ↓reduceIte, mul_one]
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h1, lintegral_kerW_Icc (by norm_num) (by norm_num)]
  rw [ENNReal.ofReal_pos]
  have : 0 < Real.log (3 / 1) := Real.log_pos (by norm_num)
  linarith

lemma hitTotal_false_two_ne_top : hitTotal false 2 Set.univ ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (hitTotal_univ_le_lyapW false 2 (by norm_num)) ?_)
  unfold lyapW; simp only [Bool.false_eq_true, ↓reduceIte, show (2 : ℝ) ≤ 4 by norm_num, mul_one]
  exact ENNReal.ofReal_lt_top

lemma hitTotal_false_two_decomp :
    hitTotal false 2 Set.univ =
      ENNReal.ofReal (Real.log 3 + 2 / 3) +
      ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t Set.univ := by
  rw [hitTotal_univ_eq, ennreal_tsum_eq_zero_add]
  congr 1
  · simp only [Function.iterate_zero, id_eq, Khit, Bool.false_eq_true, ↓reduceIte, mul_one]
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h1, lintegral_kerW_Icc (by norm_num) (by norm_num)]
    congr 1; norm_num; ring
  · have hstep : ∀ n : ℕ, (Ktab^[n + 1] (Khit (fun _ _ => 1))) false 2 =
        ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) true t := by
      intro n
      rw [Function.iterate_succ_apply']
      unfold Ktab tabDom
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have : max (3 : ℝ) (2 - 1) = 3 := max_eq_left (by norm_num)
      rw [this]
    simp_rw [hstep]
    have hmeas_iter : ∀ n i, Measurable ((Ktab^[n] (Khit (fun _ _ => 1))) i) := by
      intro n; induction n with
      | zero => exact measurable_Khit_one
      | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ktab ih i
    rw [← lintegral_tsum (f := fun n t => kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) true t)
      (fun n => (measurable_kerW.mul (hmeas_iter n true)).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [hitTotal_univ_eq, ← ENNReal.tsum_mul_left]

lemma measurable_hitTotal_univ (i : Bool) : Measurable (fun s => hitTotal i s Set.univ) := by
  have hEq : (fun s => hitTotal i s Set.univ) = fun s => ∑' n : ℕ, (Ktab^[n] (Khit (fun _ _ => 1))) i s := by
    ext s; exact hitTotal_univ_eq i s
  rw [hEq]
  clear hEq
  refine Measurable.tsum fun n => ?_
  induction n generalizing i with
  | zero => exact measurable_Khit_one i
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_Ktab ih i

/-- Exact Kac identity for the mean log-decrement `∫⁻ x, ENNReal.ofReal x ∂muRen`. -/
lemma kac_formula_muRen :
    ENNReal.ofReal (4 / 3) * (∫⁻ x, ENNReal.ofReal x ∂muRen) =
      pairPsiIn (fun _ t => ENNReal.ofReal (step t)) +
      pairPsiOut (fun i t => ENNReal.ofReal (step t) * hitTotal i t Set.univ) := by
  let m : ℕ → Bool → ℝ → ℝ≥0∞ := fun n i s => ∫⁻ x, ENNReal.ofReal x ∂(hitMeas n i s)
  let M_hit : Bool → ℝ → ℝ≥0∞ := fun i s => ∑' n : ℕ, m n i s
  let u : ℕ → Bool → ℝ → ℝ≥0∞ := fun n i s => hitMeas n i s Set.univ
  let U : Bool → ℝ → ℝ≥0∞ := fun i s => hitTotal i s Set.univ
  have hm0 : ∀ i s, m 0 i s = Khit (fun _ t => ENNReal.ofReal (step t)) i s := by
    intro i s
    cases i
    · exact lintegral_hitMeas_zero_false s ENNReal.measurable_ofReal
    · simp [m, Khit, lintegral_hitMeas_zero_true]
  have hm_succ : ∀ n i s, (if i then 3 < s else 2 ≤ s) →
      m (n + 1) i s = Ktab (fun b t => ENNReal.ofReal (step t) * u n b t) i s + Ktab (m n) i s := by
    intro n i s hs
    simp only [m]
    rw [lintegral_hitMeas_succ n i s ENNReal.measurable_ofReal]
    have hsplit : ∀ t ∈ tabDom i s,
        ∫⁻ x, ENNReal.ofReal (x + step t) ∂(hitMeas n (!i) t) =
          ENNReal.ofReal (step t) * u n (!i) t + m n (!i) t := by
      intro t ht
      have hdom' : if !i then 3 < t else 2 ≤ t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte]
          simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
          exact ht.1
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
          simp only [↓reduceIte] at hs; linarith
      have ht0 : 0 < t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte] at hdom'; linarith
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdom'; linarith
      have hae : ∀ᵐ x ∂(hitMeas n (!i) t), 0 ≤ x := by
        rw [ae_iff]
        have hsub : {x : ℝ | ¬ 0 ≤ x} ⊆ (Set.Ioc 0 ((n + 1 : ℝ) * Real.log 2))ᶜ := by
          intro x hx hmem; exact hx hmem.1.le
        exact measure_mono_null hsub (hitMeas_support n (!i) t hdom')
      have hEq : (fun x => ENNReal.ofReal (x + step t)) =ᵐ[hitMeas n (!i) t]
          fun x => ENNReal.ofReal (step t) + ENNReal.ofReal x := by
        filter_upwards [hae] with x hx
        rw [ENNReal.ofReal_add hx (step_nonneg ht0), add_comm]
      rw [lintegral_congr_ae hEq, lintegral_add_left measurable_const, lintegral_const]
    rw [setLIntegral_congr_fun (measurableSet_tabDom i s) (fun t ht => by rw [hsplit t ht, mul_add])]
    have hmi : ∀ k b, Measurable ((Ktab^[k] (Khit (fun _ _ => 1))) b) := by
      intro k; induction k with
      | zero => exact measurable_Khit_one
      | succ k ih => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ktab ih b
    have hm_u : Measurable (fun t => kerW t * (ENNReal.ofReal (step t) * u n (!i) t)) := by
      have hEq : (fun t => kerW t * (ENNReal.ofReal (step t) * u n (!i) t)) =
          fun t => kerW t * (ENNReal.ofReal (step t) * (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t) := by
        ext t; rw [show u n (!i) t = (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t from hitMeas_univ n (!i) t]
      rw [hEq]
      exact measurable_kerW.mul ((ENNReal.measurable_ofReal.comp measurable_step).mul (hmi n (!i)))
    exact lintegral_add_left (f := fun t => kerW t * (ENNReal.ofReal (step t) * u n (!i) t)) hm_u _
  -- Measurability of m n
  have hm_meas : ∀ n i, Measurable (m n i) := by
    intro n
    induction n with
    | zero =>
      intro i
      cases i
      · have hEq : m 0 false = fun s => ∫⁻ t, (if s - 1 ≤ t ∧ t ≤ 3 then kerW t * ENNReal.ofReal (step t) else 0) ∂volume := by
          ext s; rw [hm0]; unfold Khit; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun t => ?_
          by_cases ht : s - 1 ≤ t ∧ t ≤ 3
          · rw [Set.indicator_of_mem (show t ∈ Set.Icc (s - 1) 3 from ht), if_pos ht]
          · rw [Set.indicator_of_notMem (show t ∉ Set.Icc (s - 1) 3 from ht), if_neg ht]
        rw [hEq]
        refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
          (f := fun p : ℝ × ℝ => if p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3 then kerW p.2 * ENNReal.ofReal (step p.2) else 0) ?_
        have hset : MeasurableSet {p : ℝ × ℝ | p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3} :=
          (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
            (measurableSet_le measurable_snd measurable_const)
        exact Measurable.ite hset
          ((measurable_kerW.comp measurable_snd).mul ((ENNReal.measurable_ofReal.comp measurable_step).comp measurable_snd))
          measurable_const
      · have : m 0 true = fun _ => 0 := by ext s; simp [m, lintegral_hitMeas_zero_true]
        rw [this]; exact measurable_const
    | succ n ih =>
      -- On the full ℝ, use measurable_hitMeas directly via SimpleFunc eapprox?
      -- Even easier: m (n+1) i s = ∫⁻ t in tabDom i s, kerW t * (∫⁻ x, ofReal(x + step t) d(hitMeas n (!i) t))
      -- Actually we only need measurability of m (n+1) i on ℝ: express via eapprox of ENNReal.ofReal!
      intro i
      have hEq : m (n + 1) i = fun s => ⨆ k : ℕ,
          ∑ c ∈ (SimpleFunc.eapprox (fun x : ℝ => ENNReal.ofReal x) k).range,
            c * hitFun (n + 1) i s ((SimpleFunc.eapprox (fun x : ℝ => ENNReal.ofReal x) k) ⁻¹' {c}) := by
        ext s
        simp only [m]
        have hsup := SimpleFunc.iSup_eapprox_apply (ENNReal.measurable_ofReal.comp measurable_id)
        have hmono := SimpleFunc.monotone_eapprox (fun x : ℝ => ENNReal.ofReal x)
        calc ∫⁻ x, ENNReal.ofReal x ∂(hitMeas (n + 1) i s)
            = ∫⁻ x, ⨆ k, SimpleFunc.eapprox (fun x : ℝ => ENNReal.ofReal x) k x ∂(hitMeas (n + 1) i s) :=
              lintegral_congr fun x => (hsup x).symm
          _ = ⨆ k, ∫⁻ x, SimpleFunc.eapprox (fun x : ℝ => ENNReal.ofReal x) k x ∂(hitMeas (n + 1) i s) :=
              lintegral_iSup (fun k => (SimpleFunc.eapprox _ k).measurable) hmono
          _ = _ := by
              refine iSup_congr fun k => ?_
              rw [SimpleFunc.lintegral_eq_lintegral]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [hitMeas_apply _ _ _ ((SimpleFunc.eapprox _ k).measurableSet_fiber c)]
      rw [hEq]
      refine Measurable.iSup fun k => Finset.measurable_sum _ fun c _ => measurable_const.mul ?_
      have h0 := (measurable_hitFun_shift (n + 1) i
        ((SimpleFunc.eapprox (fun x : ℝ => ENNReal.ofReal x) k).measurableSet_fiber c)).comp
        (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
      convert h0 using 1
      ext s; simp
  have hM_meas : ∀ i, Measurable (M_hit i) := fun i => Measurable.tsum fun n => hm_meas n i
  -- Fixed-point equation for M_hit on domain
  have hM_eq : ∀ i s, (if i then 3 < s else 2 ≤ s) →
      M_hit i s = Khit (fun _ t => ENNReal.ofReal (step t)) i s +
        Ktab (fun b t => ENNReal.ofReal (step t) * U b t) i s + Ktab M_hit i s := by
    intro i s hs
    simp only [M_hit]
    rw [ennreal_tsum_eq_zero_add, hm0]
    have hsum : (∑' n : ℕ, m (n + 1) i s) =
        Ktab (fun b t => ENNReal.ofReal (step t) * U b t) i s + Ktab M_hit i s := by
      have h1 : (∑' n : ℕ, m (n + 1) i s) =
          (∑' n : ℕ, Ktab (fun b t => ENNReal.ofReal (step t) * u n b t) i s) +
          (∑' n : ℕ, Ktab (m n) i s) := by
        rw [← ENNReal.tsum_add]
        exact tsum_congr fun n => hm_succ n i s hs
      rw [h1]
      congr 1
      · unfold Ktab
        have hmi : ∀ k b, Measurable ((Ktab^[k] (Khit (fun _ _ => 1))) b) := by
          intro k; induction k with
          | zero => exact measurable_Khit_one
          | succ k ih => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ktab ih b
        have hm_u : ∀ n, Measurable (fun t => kerW t * (ENNReal.ofReal (step t) * u n (!i) t)) := fun n => by
          have hEq : (fun t => kerW t * (ENNReal.ofReal (step t) * u n (!i) t)) =
              fun t => kerW t * (ENNReal.ofReal (step t) * (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t) := by
            ext t; rw [show u n (!i) t = (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t from hitMeas_univ n (!i) t]
          rw [hEq]
          exact measurable_kerW.mul ((ENNReal.measurable_ofReal.comp measurable_step).mul (hmi n (!i)))
        rw [← lintegral_tsum (f := fun n t => kerW t * (ENNReal.ofReal (step t) * u n (!i) t))
          (fun n => (hm_u n).aemeasurable)]
        refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
        have hU : U (!i) t = ∑' n : ℕ, u n (!i) t := by
          simp only [U, u, hitTotal]; exact Measure.sum_apply _ MeasurableSet.univ
        dsimp only
        rw [hU, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      · unfold Ktab
        rw [← lintegral_tsum (f := fun n t => kerW t * m n (!i) t)
          (fun n => (measurable_kerW.mul (hm_meas n (!i))).aemeasurable)]
        refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
        rw [← ENNReal.tsum_mul_left]
    rw [hsum, add_assoc]
  -- Express ∫⁻ x, ofReal x ∂muRen = pairNu0 (step * U) + pairNu0 M_hit
  have hmu_eq : (∫⁻ x, ENNReal.ofReal x ∂muRen) =
      pairNu0 (fun b t => ENNReal.ofReal (step t) * U b t) + pairNu0 M_hit := by
    unfold muRen
    rw [lintegral_sum_measure]
    have hmi : ∀ k b, Measurable ((Ktab^[k] (Khit (fun _ _ => 1))) b) := by
      intro k; induction k with
      | zero => exact measurable_Khit_one
      | succ k ih => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ktab ih b
    have hstep : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal x ∂(muStep n)) =
        pairNu0 (fun b t => ENNReal.ofReal (step t) * u n b t) + pairNu0 (m n) := by
      intro n
      rw [lintegral_muStep n ENNReal.measurable_ofReal]
      have hsplit : ∀ t ∈ Set.Ici (2 : ℝ),
          ∫⁻ x, ENNReal.ofReal (x + step t) ∂(hitMeas n false t) =
            ENNReal.ofReal (step t) * u n false t + m n false t := by
        intro t ht
        have hae : ∀ᵐ x ∂(hitMeas n false t), 0 ≤ x := by
          rw [ae_iff]
          have hsub : {x : ℝ | ¬ 0 ≤ x} ⊆ (Set.Ioc 0 ((n + 1 : ℝ) * Real.log 2))ᶜ := by
            intro x hx hmem; exact hx hmem.1.le
          exact measure_mono_null hsub (hitMeas_support n false t ht)
        have hEq : (fun x => ENNReal.ofReal (x + step t)) =ᵐ[hitMeas n false t]
            fun x => ENNReal.ofReal (step t) + ENNReal.ofReal x := by
          filter_upwards [hae] with x hx
          rw [ENNReal.ofReal_add hx (step_nonneg (by linarith [ht.out])), add_comm]
        rw [lintegral_congr_ae hEq, lintegral_add_left measurable_const, lintegral_const]
      rw [setLIntegral_congr_fun measurableSet_Ici (fun t ht => by rw [hsplit t ht, mul_add])]
      have hm_u : Measurable (fun t => kerW t * (ENNReal.ofReal (step t) * u n false t)) := by
        have hEq : (fun t => kerW t * (ENNReal.ofReal (step t) * u n false t)) =
            fun t => kerW t * (ENNReal.ofReal (step t) * (Ktab^[n] (Khit (fun _ _ => 1))) false t) := by
          ext t; rw [show u n false t = (Ktab^[n] (Khit (fun _ _ => 1))) false t from hitMeas_univ n false t]
        rw [hEq]
        exact measurable_kerW.mul ((ENNReal.measurable_ofReal.comp measurable_step).mul (hmi n false))
      exact lintegral_add_left (f := fun t => kerW t * (ENNReal.ofReal (step t) * u n false t)) hm_u _
    have h1 : (∑' n : ℕ, ∫⁻ x, ENNReal.ofReal x ∂(muStep n)) =
        (∑' n : ℕ, pairNu0 (fun b t => ENNReal.ofReal (step t) * u n b t)) +
        (∑' n : ℕ, pairNu0 (m n)) := by
      rw [← ENNReal.tsum_add]
      exact tsum_congr hstep
    rw [h1]
    congr 1
    · unfold pairNu0
      have hm_u : ∀ n, Measurable (fun t => kerW t * (ENNReal.ofReal (step t) * u n false t)) := fun n => by
        have hEq : (fun t => kerW t * (ENNReal.ofReal (step t) * u n false t)) =
            fun t => kerW t * (ENNReal.ofReal (step t) * (Ktab^[n] (Khit (fun _ _ => 1))) false t) := by
          ext t; rw [show u n false t = (Ktab^[n] (Khit (fun _ _ => 1))) false t from hitMeas_univ n false t]
        rw [hEq]; exact measurable_kerW.mul ((ENNReal.measurable_ofReal.comp measurable_step).mul (hmi n false))
      rw [← lintegral_tsum (f := fun n t => kerW t * (ENNReal.ofReal (step t) * u n false t))
        (fun n => (hm_u n).aemeasurable)]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      have hU : U false t = ∑' n : ℕ, u n false t := by
        simp only [U, u, hitTotal]; exact Measure.sum_apply _ MeasurableSet.univ
      dsimp only
      rw [hU, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    · unfold pairNu0
      rw [← lintegral_tsum (f := fun n t => kerW t * m n false t)
        (fun n => (measurable_kerW.mul (hm_meas n false)).aemeasurable)]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      rw [← ENNReal.tsum_mul_left]
  -- Finiteness of pairPsiOut M_hit (using m n ≤ (n+1) * log 2 * u n)
  have hM_fin : pairPsiOut M_hit < ∞ := by
    have hbound : ∀ i s, (if i then 3 < s else 2 ≤ s) →
        M_hit i s ≤ ENNReal.ofReal (400 * Real.log 2 * (Real.log 3 + 2 / 3)) * lyapW i s := by
      intro i s hs
      have hterm : ∀ n : ℕ, m n i s ≤
          ENNReal.ofReal ((n + 1 : ℝ) * Real.log 2) * u n i s := by
        intro n
        have hae : ∀ᵐ x ∂(hitMeas n i s), ENNReal.ofReal x ≤ ENNReal.ofReal ((n + 1 : ℝ) * Real.log 2) := by
          rw [ae_iff]
          refine measure_mono_null ?_ (hitMeas_support n i s hs)
          intro x hx hmem; exact hx (ENNReal.ofReal_le_ofReal hmem.2)
        calc m n i s ≤ ∫⁻ _, ENNReal.ofReal ((n + 1 : ℝ) * Real.log 2) ∂(hitMeas n i s) :=
              lintegral_mono_ae hae
          _ = ENNReal.ofReal ((n + 1 : ℝ) * Real.log 2) * u n i s := lintegral_const _
      -- Bound (n+1) * (19/20)^n: ∑ (n+1) * r^n = 1/(1-r)^2 = 400!
      have hterm2 : ∀ n : ℕ, m n i s ≤
          ENNReal.ofReal (Real.log 2 * (Real.log 3 + 2 / 3)) *
            (ENNReal.ofReal ((n + 1 : ℝ) * (19 / 20 : ℝ) ^ n)) * lyapW i s := by
        intro n
        have hu_le : u n i s ≤ ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * lyapW i s := by
          rw [show u n i s = (Ktab^[n] (Khit (fun _ _ => 1))) i s from hitMeas_univ n i s]
          clear hterm
          induction n generalizing i s with
          | zero => simpa using Khit_one_le_lyapW i s hs
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            have hc : ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
            calc Ktab (Ktab^[n] (Khit (fun _ _ => 1))) i s
                ≤ Ktab (fun b t => (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) * lyapW b t) i s := by
                  unfold Ktab
                  refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
                  gcongr; apply ih (!i) t
                  cases i
                  · simp only [Bool.not_false, ↓reduceIte]
                    simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
                    exact ht.1
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
                    simp only [↓reduceIte] at hs; linarith
              _ = (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) * Ktab lyapW i s :=
                  Ktab_const_mul hc _ _ _
              _ ≤ (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) *
                    (ENNReal.ofReal (19 / 20) * lyapW i s) := by gcongr; exact Ktab_lyapW_le i s hs
              _ = ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ (n + 1) * lyapW i s := by
                  rw [pow_succ]; ring
        calc m n i s
            ≤ ENNReal.ofReal ((n + 1 : ℝ) * Real.log 2) *
                (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * lyapW i s) := by
              refine le_trans (hterm n) ?_; gcongr
          _ = ENNReal.ofReal (Real.log 2 * (Real.log 3 + 2 / 3)) *
                ENNReal.ofReal ((n + 1 : ℝ) * (19 / 20 : ℝ) ^ n) * lyapW i s := by
              rw [← ENNReal.ofReal_pow (by norm_num)]
              have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
              have hlog3 : 0 ≤ Real.log 3 + 2 / 3 := by
                have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num); linarith
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
      -- Wait: replace mul_le_mul_left' with gcongr, and sum (n+1)*(19/20)^n = 400!
      have hgeom2 : HasSum (fun n : ℕ => (n + 1 : ℝ) * (19 / 20 : ℝ) ^ n) 400 := by
        have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (19 / 20 : ℝ)) (by norm_num)
        have h0 := hasSum_geometric_of_lt_one (r := (19 / 20 : ℝ)) (by norm_num) (by norm_num)
        have hadd : HasSum (fun n : ℕ => (n : ℝ) * (19 / 20 : ℝ) ^ n + (19 / 20 : ℝ) ^ n)
            ((19 / 20 : ℝ) / (1 - 19 / 20) ^ 2 + (1 - 19 / 20)⁻¹) := h.add h0
        have hval : (19 / 20 : ℝ) / (1 - 19 / 20) ^ 2 + (1 - 19 / 20)⁻¹ = 400 := by norm_num
        rw [hval] at hadd
        exact hadd.congr_fun fun n => by ring
      calc M_hit i s
          ≤ ∑' n : ℕ, (ENNReal.ofReal (Real.log 2 * (Real.log 3 + 2 / 3)) *
              ENNReal.ofReal ((n + 1 : ℝ) * (19 / 20 : ℝ) ^ n)) * lyapW i s :=
            ENNReal.tsum_le_tsum hterm2
        _ = (ENNReal.ofReal (Real.log 2 * (Real.log 3 + 2 / 3)) *
              ∑' n : ℕ, ENNReal.ofReal ((n + 1 : ℝ) * (19 / 20 : ℝ) ^ n)) * lyapW i s := by
            rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        _ = ENNReal.ofReal (400 * Real.log 2 * (Real.log 3 + 2 / 3)) * lyapW i s := by
            congr 1
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeom2.summable, hgeom2.tsum_eq]
            have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            have hlog3 : 0 ≤ Real.log 3 + 2 / 3 := by
              have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num); linarith
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hle : pairPsiOut M_hit ≤
        ENNReal.ofReal (400 * Real.log 2 * (Real.log 3 + 2 / 3)) * pairPsiOut lyapW := by
      unfold pairPsiOut
      rw [mul_add]
      apply add_le_add
      · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_mono' measurableSet_Ici fun s hs => hbound false s hs
      · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
        calc psiT s * M_hit true s
            ≤ psiT s * (ENNReal.ofReal (400 * Real.log 2 * (Real.log 3 + 2 / 3)) * lyapW true s) := by
              gcongr; exact hbound true s hs
          _ = ENNReal.ofReal (400 * Real.log 2 * (Real.log 3 + 2 / 3)) * (psiT s * lyapW true s) := by ring
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top pairPsiOut_lyapW_lt_top)
  -- Now the 4-line Kac cancellation!
  have h1 := pairPsiOut_eq_nu0_add_Ktab hM_meas
  have h2 : pairPsiOut M_hit =
      pairPsiOut (Khit (fun _ t => ENNReal.ofReal (step t))) +
      pairPsiOut (Ktab (fun b t => ENNReal.ofReal (step t) * U b t)) +
      pairPsiOut (Ktab M_hit) := by
    unfold pairPsiOut
    have hf_eq : ∀ s ∈ Set.Ici (2 : ℝ), M_hit false s =
        Khit (fun _ t => ENNReal.ofReal (step t)) false s +
        Ktab (fun b t => ENNReal.ofReal (step t) * U b t) false s +
        Ktab M_hit false s := fun s hs => hM_eq false s hs
    have ht_eq : ∀ s ∈ Set.Ioi (3 : ℝ), psiT s * M_hit true s =
        psiT s * Khit (fun _ t => ENNReal.ofReal (step t)) true s +
        psiT s * Ktab (fun b t => ENNReal.ofReal (step t) * U b t) true s +
        psiT s * Ktab M_hit true s := fun s hs => by rw [hM_eq true s hs, mul_add, mul_add]
    rw [setLIntegral_congr_fun measurableSet_Ici hf_eq,
      setLIntegral_congr_fun measurableSet_Ioi ht_eq]
    have hm1 : Measurable (Khit (fun _ t => ENNReal.ofReal (step t)) false) := by
      have : Khit (fun _ t => ENNReal.ofReal (step t)) false = m 0 false := by ext s; rw [hm0]
      rw [this]; exact hm_meas 0 false
    have hm2 : Measurable (Ktab (fun b t => ENNReal.ofReal (step t) * U b t) false) :=
      measurable_Ktab (fun b => (ENNReal.measurable_ofReal.comp measurable_step).mul (measurable_hitTotal_univ b)) false
    have hm3 : Measurable (Khit (fun _ t => ENNReal.ofReal (step t)) true) := by
      unfold Khit; simp only [↓reduceIte]; exact measurable_const
    have hm4 : Measurable (Ktab (fun b t => ENNReal.ofReal (step t) * U b t) true) :=
      measurable_Ktab (fun b => (ENNReal.measurable_ofReal.comp measurable_step).mul (measurable_hitTotal_univ b)) true
    rw [lintegral_add_left (f := fun s => Khit (fun _ t => ENNReal.ofReal (step t)) false s +
        Ktab (fun b t => ENNReal.ofReal (step t) * U b t) false s) (hm1.add hm2),
      lintegral_add_left (f := fun s => Khit (fun _ t => ENNReal.ofReal (step t)) false s) hm1]
    rw [lintegral_add_left (f := fun s => psiT s * Khit (fun _ t => ENNReal.ofReal (step t)) true s +
        psiT s * Ktab (fun b t => ENNReal.ofReal (step t) * U b t) true s)
        ((measurable_psiT.mul hm3).add (measurable_psiT.mul hm4)),
      lintegral_add_left (f := fun s => psiT s * Khit (fun _ t => ENNReal.ofReal (step t)) true s)
        (measurable_psiT.mul hm3)]
    abel
  have hKtab_fin : pairPsiOut (Ktab M_hit) ≠ ∞ := by
    intro hinf; rw [hinf, add_top] at h1; exact hM_fin.ne h1
  have hcancel : ENNReal.ofReal (4 / 3) * pairNu0 M_hit =
      pairPsiOut (Khit (fun _ t => ENNReal.ofReal (step t))) +
      pairPsiOut (Ktab (fun b t => ENNReal.ofReal (step t) * U b t)) :=
    (ENNReal.add_left_inj hKtab_fin).mp (h1.symm.trans h2)
  rw [hmu_eq, mul_add, hcancel, pairPsiOut_Khit (ENNReal.measurable_ofReal.comp measurable_step)]
  have h3 : pairPsiOut (fun b t => ENNReal.ofReal (step t) * U b t) =
      ENNReal.ofReal (4 / 3) * pairNu0 (fun b t => ENNReal.ofReal (step t) * U b t) +
      pairPsiOut (Ktab (fun b t => ENNReal.ofReal (step t) * U b t)) :=
    pairPsiOut_eq_nu0_add_Ktab
      (fun b => (ENNReal.measurable_ofReal.comp measurable_step).mul (measurable_hitTotal_univ b))
  calc ENNReal.ofReal (4 / 3) * pairNu0 (fun b t => ENNReal.ofReal (step t) * U b t) +
        (pairPsiIn (fun _ t => ENNReal.ofReal (step t)) +
         pairPsiOut (Ktab (fun b t => ENNReal.ofReal (step t) * U b t)))
      = pairPsiIn (fun _ t => ENNReal.ofReal (step t)) +
        (ENNReal.ofReal (4 / 3) * pairNu0 (fun b t => ENNReal.ofReal (step t) * U b t) +
         pairPsiOut (Ktab (fun b t => ENNReal.ofReal (step t) * U b t))) := by abel
    _ = pairPsiIn (fun _ t => ENNReal.ofReal (step t)) +
        pairPsiOut (fun i t => ENNReal.ofReal (step t) * hitTotal i t Set.univ) := by rw [← h3]

/-- Elementary integral `∫_1^3 (1/t - 1/t^3) dt = log 3 - 4/9`. -/
lemma lintegral_inv_sub_inv_cube_one_three :
    ∫⁻ t in Set.Icc (1 : ℝ) 3, ENNReal.ofReal (1 / t - 1 / t ^ 3) =
      ENNReal.ofReal (Real.log 3 - 4 / 9) := by
  rw [← setLIntegral_congr Ioc_ae_eq_Icc]
  have hcont : ContinuousOn (fun t : ℝ => 1 / t - 1 / t ^ 3) (Set.Icc (1 : ℝ) 3) := by
    refine (continuousOn_const.div continuousOn_id fun t ht => ?_).sub
      (continuousOn_const.div (continuousOn_pow 3) fun t ht => ?_)
    · change t ≠ 0; linarith [ht.1]
    · have h0 : 0 < t := by linarith [ht.1]
      exact pow_ne_zero 3 h0.ne'
  have hderiv : ∀ t ∈ Set.Icc (1 : ℝ) 3,
      HasDerivAt (fun x : ℝ => Real.log x + (2 * x ^ 2)⁻¹) (1 / t - 1 / t ^ 3) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have hpow : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
    have h2 := hpow.inv (by positivity)
    have hval : t⁻¹ + -(2 * (2 * t)) / (2 * t ^ 2) ^ 2 = 1 / t - 1 / t ^ 3 := by
      field_simp; ring
    exact hval ▸ h1.add h2
  have hint : IntervalIntegrable (fun t : ℝ => 1 / t - 1 / t ^ 3) volume 1 3 :=
    hcont.intervalIntegrable_of_Icc (by norm_num : (1 : ℝ) ≤ 3)
  have hval : ∫ t in (1 : ℝ)..3, (1 / t - 1 / t ^ 3) = Real.log 3 - 4 / 9 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (by rwa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at ht)) hint]
    rw [Real.log_one]; norm_num; ring
  rw [← hval, intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3)]
  rw [ofReal_integral_eq_lintegral_ofReal hint.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht1 : 1 ≤ t := ht.1.le
  have ht_le_cube : t ≤ t ^ 3 := by nlinarith [sq_nonneg (t - 1)]
  have hinv : 1 / t ^ 3 ≤ 1 / t := one_div_le_one_div_of_le (by linarith) ht_le_cube
  show 0 ≤ 1 / t - 1 / t ^ 3
  linarith

/-- Key bound: `(4 / 3) * ∫ x ∂muRen ≤ (hitTotal false 2 Set.univ).toReal`. -/
lemma four_thirds_integral_muRen_le_u2 :
    (4 / 3 : ℝ) * (∫ x, x ∂muRen) ≤ (hitTotal false 2 Set.univ).toReal := by
  have hle_enn : ENNReal.ofReal (4 / 3) * (∫⁻ x, ENNReal.ofReal x ∂muRen) ≤
      hitTotal false 2 Set.univ := by
    rw [kac_formula_muRen]
    unfold pairPsiIn pairPsiOut
    -- Bound 1: ∫_{t ≥ 2} step t * U(false, t) ≤ ∫_{t ≥ 2} kerW t * U(false, t) = muRen Set.univ = 1
    have hB1 : (∫⁻ t in Set.Ici (2 : ℝ), ENNReal.ofReal (step t) * hitTotal false t Set.univ) ≤ 1 := by
      have h1 : (∫⁻ t in Set.Ici (2 : ℝ), ENNReal.ofReal (step t) * hitTotal false t Set.univ) ≤
          pairNu0 (fun i t => hitTotal i t Set.univ) := by
        unfold pairNu0
        refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
        gcongr
        unfold kerW
        apply ENNReal.ofReal_le_ofReal
        have ht0 : 0 < t := by linarith [ht.out]
        calc step t ≤ 1 / t := step_le_inv ht0
          _ ≤ (t + 1) / t ^ 2 := by rw [div_le_div_iff₀ ht0 (by positivity)]; nlinarith
      have h2 : pairNu0 (fun i t => hitTotal i t Set.univ) = 1 := by
        have hmu := isProbabilityMeasure_muRen.measure_univ
        unfold muRen at hmu
        rw [Measure.sum_apply _ MeasurableSet.univ] at hmu
        simp_rw [muStep_univ] at hmu
        rw [← hmu]
        unfold pairNu0
        have hmi : ∀ n b, Measurable ((Ktab^[n] (Khit (fun _ _ => 1))) b) := by
          intro n; induction n with
          | zero => exact measurable_Khit_one
          | succ n ih => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ktab ih b
        rw [← lintegral_tsum (f := fun n t => kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) false t)
          (fun n => (measurable_kerW.mul (hmi n false)).aemeasurable)]
        refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
        dsimp only
        rw [hitTotal_univ_eq, ← ENNReal.tsum_mul_left]
      exact h2 ▸ h1
    -- Bound 2: ∫_{1}^{3} psiT t * step t ≤ log 3 - 4/9
    have hB2 : (∫⁻ t in Set.Icc (1 : ℝ) 3, psiT t * ENNReal.ofReal (step t)) ≤
        ENNReal.ofReal (Real.log 3 - 4 / 9) := by
      rw [← lintegral_inv_sub_inv_cube_one_three]
      refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
      have ht1 : 1 ≤ t := ht.1
      have ht0 : 0 < t := by linarith
      unfold psiT
      rw [← ENNReal.ofReal_mul (psiT_nonneg ht1)]
      apply ENNReal.ofReal_le_ofReal
      calc (1 - 1 / t ^ 2) * step t
          ≤ (1 - 1 / t ^ 2) * (1 / t) := mul_le_mul_of_nonneg_left (step_le_inv ht0) (psiT_nonneg ht1)
        _ = 1 / t - 1 / t ^ 3 := by field_simp
    -- Bound 3: ∫_{t > 3} psiT t * (step t * U(true, t)) ≤ ∫_{t > 3} kerW t * U(true, t)
    have hB3 : (∫⁻ t in Set.Ioi (3 : ℝ), psiT t * (ENNReal.ofReal (step t) * hitTotal true t Set.univ)) ≤
        ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t Set.univ := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := by linarith [ht.out]
      have ht1 : 1 ≤ t := by linarith [ht.out]
      rw [← mul_assoc]
      gcongr
      unfold psiT kerW
      rw [← ENNReal.ofReal_mul (psiT_nonneg ht1)]
      apply ENNReal.ofReal_le_ofReal
      calc (1 - 1 / t ^ 2) * step t
          ≤ (1 - 1 / t ^ 2) * (1 / t) := mul_le_mul_of_nonneg_left (step_le_inv ht0) (psiT_nonneg ht1)
        _ ≤ (t + 1) / t ^ 2 := by
            have h1 : (1 - 1 / t ^ 2) * (1 / t) = ((t - 1) / t) * ((t + 1) / t ^ 2) := by
              field_simp; ring
            rw [h1]
            have h2 : (t - 1) / t ≤ 1 := (div_le_one ht0).mpr (by linarith)
            have h3 : 0 ≤ (t + 1) / t ^ 2 := by positivity
            nlinarith
    -- Combine: (log 3 - 4/9) + 1 + tail ≤ (log 3 + 2/3) + tail = hitTotal false 2 Set.univ!
    have hnum : ENNReal.ofReal (Real.log 3 - 4 / 9) + 1 ≤ ENNReal.ofReal (Real.log 3 + 2 / 3) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add ?_ (by norm_num)]
      · apply ENNReal.ofReal_le_ofReal; linarith
      · -- 4/9 < log 3 since exp(4/9) < 3 (actually (3/2) < 3 and log 3 > log 2 > 0.69 > 4/9)
        have h2 : (1 : ℝ) + 4 / 9 ≤ 3 := by norm_num
        -- Wait: log 3 = -log(1/3) ≥ 1 - 1/3 = 2/3 > 4/9!
        have hlog3 : 2 / 3 ≤ Real.log 3 := by
          have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)
          rw [one_div, Real.log_inv] at h
          linarith
        linarith
    rw [hitTotal_false_two_decomp]
    calc (∫⁻ t in Set.Icc (1 : ℝ) 3, psiT t * ENNReal.ofReal (step t)) +
          ((∫⁻ t in Set.Ici (2 : ℝ), ENNReal.ofReal (step t) * hitTotal false t Set.univ) +
           ∫⁻ t in Set.Ioi (3 : ℝ), psiT t * (ENNReal.ofReal (step t) * hitTotal true t Set.univ))
        ≤ ENNReal.ofReal (Real.log 3 - 4 / 9) + (1 + ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t Set.univ) :=
          add_le_add hB2 (add_le_add hB1 hB3)
      _ = (ENNReal.ofReal (Real.log 3 - 4 / 9) + 1) +
          ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t Set.univ := by rw [add_assoc]
      _ ≤ ENNReal.ofReal (Real.log 3 + 2 / 3) +
          ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t Set.univ := by gcongr
  have hEq : ENNReal.ofReal (∫ x, x ∂muRen) = ∫⁻ x, ENNReal.ofReal x ∂muRen :=
    ofReal_integral_eq_lintegral_ofReal integrable_id_muRen (muRen_ae_pos.mono fun _ h => h.le)
  rw [← hEq, ← ENNReal.ofReal_mul (by norm_num)] at hle_enn
  rw [← ENNReal.ofReal_toReal hitTotal_false_two_ne_top] at hle_enn
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_enn

noncomputable def M_val : ℝ :=
  Real.exp Real.eulerMascheroniConstant * (16 / 3) * (∫ x, x ∂muRen) /
    (hitTotal false 2 Set.univ).toReal

lemma M_val_pos : 0 < M_val := by
  unfold M_val
  have hu2 : 0 < (hitTotal false 2 Set.univ).toReal :=
    ENNReal.toReal_pos hitTotal_false_two_pos.ne' hitTotal_false_two_ne_top
  have hmu := integral_muRen_pos
  have hexp := Real.exp_pos Real.eulerMascheroniConstant
  positivity

lemma M_val_le_eight : M_val ≤ 8 := by
  unfold M_val
  have hu2 : 0 < (hitTotal false 2 Set.univ).toReal :=
    ENNReal.toReal_pos hitTotal_false_two_pos.ne' hitTotal_false_two_ne_top
  have hbound := four_thirds_integral_muRen_le_u2
  have hexp_lt : Real.exp Real.eulerMascheroniConstant < 2 := by
    have h1 : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
    have h2 : Real.exp Real.eulerMascheroniConstant < Real.exp (2 / 3) := Real.exp_lt_exp.mpr h1
    have h3 : Real.exp (2 / 3) ^ 3 < 2 ^ 3 := by
      have h23 : Real.exp (2 / 3) ^ 3 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; norm_num
      rw [h23]
      have he1 := Real.exp_one_lt_d9
      have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith
    have h4 : Real.exp (2 / 3) < 2 := by
      by_contra hge
      push Not at hge
      have : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    linarith
  rw [div_le_iff₀ hu2]
  have hexp0 : 0 ≤ Real.exp Real.eulerMascheroniConstant := (Real.exp_pos _).le
  have hstep : Real.exp Real.eulerMascheroniConstant * (16 / 3) * (∫ x, x ∂muRen) =
      4 * Real.exp Real.eulerMascheroniConstant * ((4 / 3) * (∫ x, x ∂muRen)) := by ring
  rw [hstep]
  calc 4 * Real.exp Real.eulerMascheroniConstant * ((4 / 3) * (∫ x, x ∂muRen))
      ≤ 4 * Real.exp Real.eulerMascheroniConstant * (hitTotal false 2 Set.univ).toReal := by gcongr
    _ ≤ 4 * 2 * (hitTotal false 2 Set.univ).toReal := by gcongr
    _ = 8 * (hitTotal false 2 Set.univ).toReal := by ring

/-! ## Section 4: Temporal-Spatial Renewal Decomposition and Smooth Limit Theorem -/

noncomputable def Tfull (f : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (lo i s), kerW t * f (!i) t (y - step t)

noncomputable def Ttab (f : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in tabDom i s, kerW t * f (!i) t (y - step t)

noncomputable def Thit (f : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * f true t (y - step t)

lemma Tfull_mono {f g : Bool → ℝ → ℝ → ℝ≥0∞} (h : ∀ i s y, f i s y ≤ g i s y) (i : Bool) (s y : ℝ) :
    Tfull f i s y ≤ Tfull g i s y :=
  lintegral_mono fun t => by gcongr; exact h (!i) t (y - step t)

lemma Ttab_mono {f g : Bool → ℝ → ℝ → ℝ≥0∞} (h : ∀ i s y, f i s y ≤ g i s y) (i : Bool) (s y : ℝ) :
    Ttab f i s y ≤ Ttab g i s y :=
  lintegral_mono fun t => by gcongr; exact h (!i) t (y - step t)

lemma Thit_mono {f g : Bool → ℝ → ℝ → ℝ≥0∞} (h : ∀ i s y, f i s y ≤ g i s y) (i : Bool) (s y : ℝ) :
    Thit f i s y ≤ Thit g i s y := by
  cases i
  · exact lintegral_mono fun t => by gcongr; exact h true t (y - step t)
  · simp [Thit]

lemma Tfull_split_false (f : Bool → ℝ → ℝ → ℝ≥0∞) (s y : ℝ) :
    Tfull f false s y = Thit f false s y + Ttab f false s y := by
  unfold Tfull Thit Ttab lo tabDom
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  by_cases hs : s - 1 ≤ 3
  · have hmax : max (3 : ℝ) (s - 1) = 3 := max_eq_left hs
    rw [hmax]
    have hunion : Set.Ici (s - 1) = Set.Icc (s - 1) 3 ∪ Set.Ioi 3 := by
      ext t; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
      constructor
      · intro h
        by_cases h3 : t ≤ 3
        · exact Or.inl ⟨h, h3⟩
        · exact Or.inr (lt_of_not_ge h3)
      · rintro (⟨h, _⟩ | h)
        · exact h
        · linarith
    have hdisj : Disjoint (Set.Icc (s - 1) 3) (Set.Ioi 3) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    rw [hunion, lintegral_union measurableSet_Ioi hdisj]
  · replace hs : 3 < s - 1 := lt_of_not_ge hs
    have hmax : max (3 : ℝ) (s - 1) = s - 1 := max_eq_right hs.le
    have hemp : Set.Icc (s - 1) 3 = ∅ := Set.Icc_eq_empty (by linarith)
    rw [hmax, hemp, Measure.restrict_empty, lintegral_zero_measure, zero_add]
    exact (setLIntegral_congr Ioi_ae_eq_Ici).symm

lemma Tfull_true_le_three (f : Bool → ℝ → ℝ → ℝ≥0∞) {s : ℝ} (hs : s ≤ 3) (y : ℝ) :
    Tfull f true s y = ∫⁻ t in Set.Ici (2 : ℝ), kerW t * f false t (y - step t) := by
  unfold Tfull lo
  simp only [↓reduceIte, Bool.not_true]
  rw [max_eq_left (by linarith)]

lemma Tfull_true_gt_three (f : Bool → ℝ → ℝ → ℝ≥0∞) {s : ℝ} (hs : 3 < s) (y : ℝ) :
    Tfull f true s y = Ttab f true s y := by
  unfold Tfull Ttab lo tabDom
  simp only [↓reduceIte, Bool.not_true]
  rw [max_eq_right (by linarith)]

lemma measurable_Tfull {f : Bool → ℝ → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (Function.uncurry (f i))) (i : Bool) :
    Measurable (Function.uncurry (Tfull f i)) := by
  have hEq : Function.uncurry (Tfull f i) =
      fun p : ℝ × ℝ => ∫⁻ t, (if lo i p.1 ≤ t then kerW t * f (!i) t (p.2 - step t) else 0) ∂volume := by
    ext ⟨s, y⟩
    change Tfull f i s y = _
    unfold Tfull
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases ht : lo i s ≤ t
    · rw [Set.indicator_of_mem (show t ∈ Set.Ici (lo i s) from ht), if_pos ht]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ici (lo i s) from ht), if_neg ht]
  rw [hEq]
  refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
    (f := fun q : (ℝ × ℝ) × ℝ => if lo i q.1.1 ≤ q.2 then kerW q.2 * f (!i) q.2 (q.1.2 - step q.2) else 0) ?_
  have hlo : Measurable (fun q : (ℝ × ℝ) × ℝ => lo i q.1.1) := by
    cases i
    · exact (measurable_fst.comp measurable_fst).sub measurable_const
    · exact measurable_const.max ((measurable_fst.comp measurable_fst).sub measurable_const)
  have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | lo i q.1.1 ≤ q.2} :=
    measurableSet_le hlo measurable_snd
  have hbody : Measurable (fun q : (ℝ × ℝ) × ℝ => f (!i) q.2 (q.1.2 - step q.2)) :=
    (hf (!i)).comp (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).sub (measurable_step.comp measurable_snd)))
  exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hbody) measurable_const

lemma measurable_Ttab {f : Bool → ℝ → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (Function.uncurry (f i))) (i : Bool) :
    Measurable (Function.uncurry (Ttab f i)) := by
  have hEq : Function.uncurry (Ttab f i) =
      fun p : ℝ × ℝ => ∫⁻ t, (if t ∈ tabDom i p.1 then kerW t * f (!i) t (p.2 - step t) else 0) ∂volume := by
    ext ⟨s, y⟩
    change Ttab f i s y = _
    unfold Ttab
    rw [← lintegral_indicator (measurableSet_tabDom i s)]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ tabDom i s
    · rw [Set.indicator_of_mem ht, if_pos ht]
    · rw [Set.indicator_of_notMem ht, if_neg ht]
  rw [hEq]
  refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
    (f := fun q : (ℝ × ℝ) × ℝ => if q.2 ∈ tabDom i q.1.1 then kerW q.2 * f (!i) q.2 (q.1.2 - step q.2) else 0) ?_
  have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ tabDom i q.1.1} := by
    cases i
    · change MeasurableSet {q : (ℝ × ℝ) × ℝ | max 3 (q.1.1 - 1) < q.2}
      exact measurableSet_lt
        (measurable_const.max ((measurable_fst.comp measurable_fst).sub measurable_const))
        measurable_snd
    · change MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 - 1 ≤ q.2}
      exact measurableSet_le ((measurable_fst.comp measurable_fst).sub measurable_const) measurable_snd
  have hbody : Measurable (fun q : (ℝ × ℝ) × ℝ => f (!i) q.2 (q.1.2 - step q.2)) :=
    (hf (!i)).comp (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).sub (measurable_step.comp measurable_snd)))
  exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hbody) measurable_const

lemma measurable_Thit {f : Bool → ℝ → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (Function.uncurry (f i))) (i : Bool) :
    Measurable (Function.uncurry (Thit f i)) := by
  cases i
  · have hEq : Function.uncurry (Thit f false) =
        fun p : ℝ × ℝ => ∫⁻ t, (if p.1 - 1 ≤ t ∧ t ≤ 3 then kerW t * f true t (p.2 - step t) else 0) ∂volume := by
      ext ⟨s, y⟩
      change Thit f false s y = _
      unfold Thit
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun t => ?_
      by_cases ht : s - 1 ≤ t ∧ t ≤ 3
      · rw [Set.indicator_of_mem (show t ∈ Set.Icc (s - 1) 3 from ht), if_pos ht]
      · rw [Set.indicator_of_notMem (show t ∉ Set.Icc (s - 1) 3 from ht), if_neg ht]
    rw [hEq]
    refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      (f := fun q : (ℝ × ℝ) × ℝ => if q.1.1 - 1 ≤ q.2 ∧ q.2 ≤ 3 then kerW q.2 * f true q.2 (q.1.2 - step q.2) else 0) ?_
    have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 - 1 ≤ q.2 ∧ q.2 ≤ 3} :=
      (measurableSet_le ((measurable_fst.comp measurable_fst).sub measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have hbody : Measurable (fun q : (ℝ × ℝ) × ℝ => f true q.2 (q.1.2 - step q.2)) :=
      (hf true).comp (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).sub (measurable_step.comp measurable_snd)))
    exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hbody) measurable_const
  · change Measurable (fun _ : ℝ × ℝ => (0 : ℝ≥0∞))
    exact measurable_const

/-- Link `q` to `Tfull` via `R = exp y` and scaling by `R^2 = exp (2 * y)`. -/
noncomputable def f0_ind (a b : ℝ) (j : Bool) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  if i = j ∧ Real.exp y ∈ Set.Icc a b ∧ 2 * s < Real.exp y then ENNReal.ofReal (Real.exp (2 * y)) else 0

lemma exp_sub_step {t y : ℝ} (ht : 0 < t) :
    Real.exp (y - step t) = Real.exp y * t / (t + 1) := by
  unfold step
  rw [Real.exp_sub, Real.exp_log (by positivity)]
  field_simp

lemma exp_two_sub_step {t y : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (Real.exp (2 * y)) * ENNReal.ofReal (1 / (t + 1)) =
      kerW t * ENNReal.ofReal (Real.exp (2 * (y - step t))) := by
  unfold kerW
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : Real.exp (2 * (y - step t)) = (Real.exp (y - step t)) ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast; rfl
  have h2 : Real.exp (2 * y) = (Real.exp y) ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast; rfl
  rw [h1, h2, exp_sub_step ht]
  field_simp

lemma q_scaled_eq_Tfull (a b : ℝ) (j : Bool) (n : ℕ) (i : Bool) (s y : ℝ)
    (hs : if i then (1 / 2 : ℝ) ≤ s else (3 / 2 : ℝ) ≤ s) :
    ENNReal.ofReal (Real.exp (2 * y)) * q a b j n i s (Real.exp y) =
      (Tfull^[n] (f0_ind a b j)) i s y := by
  induction n generalizing i s y with
  | zero =>
    simp only [Function.iterate_zero, id_eq, q, f0_ind]
    split_ifs <;> simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ENNReal.ofReal (Real.exp (2 * y)) *
      (∫⁻ t in Set.Ici (lo i s), ENNReal.ofReal (1 / (t + 1)) * q a b j n (!i) t (Real.exp y * t / (t + 1))) =
      ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[n] (f0_ind a b j)) (!i) t (y - step t)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
    have ht_dom : if !i then (1 / 2 : ℝ) ≤ t else (3 / 2 : ℝ) ≤ t := by
      cases i
      · simp only [Bool.not_false, ↓reduceIte]
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        simp only [lo, Bool.false_eq_true, ↓reduceIte, Set.mem_Ici] at ht
        linarith
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp only [lo, ↓reduceIte, Set.mem_Ici, max_le_iff] at ht
        linarith
    have ht0 : 0 < t := by
      cases i
      · simp only [Bool.not_false, ↓reduceIte] at ht_dom; linarith
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht_dom; linarith
    rw [← mul_assoc, exp_two_sub_step ht0, mul_assoc, ← exp_sub_step ht0, ih (!i) t (y - step t) ht_dom]

/-! ### Exact Renewal Decomposition for Arbitrary Measurable `f0` -/

noncomputable def F_total (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (Tfull^[n] f0) i s y

noncomputable def G_tot (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (2 : ℝ), kerW t * F_total f0 false t (y - step t)

noncomputable def R_tab (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (Ttab^[n] f0) i s y

noncomputable def H_hit (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (Ttab^[n] (Thit f0)) i s y

noncomputable def H_cyc (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (2 : ℝ), kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))

noncomputable def S_ren (P : ℕ → Measure ℝ) (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ∫⁻ x, H_cyc f0 (y - x) ∂(P k)

lemma measurable_H_cyc {f0 : Bool → ℝ → ℝ → ℝ≥0∞}
    (hf0 : ∀ i, Measurable (Function.uncurry (f0 i))) :
    Measurable (H_cyc f0) := by
  have hm_tab : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] f0) i)) := by
    intro n; induction n with
    | zero => exact hf0
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  have hm_hit : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] (Thit f0)) i)) := by
    intro n; induction n with
    | zero => exact measurable_Thit hf0
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  have hm_R : Measurable (Function.uncurry (R_tab f0 false)) :=
    Measurable.tsum fun n => hm_tab n false
  have hm_H : Measurable (Function.uncurry (H_hit f0 false)) :=
    Measurable.tsum fun n => hm_hit n false
  have hEq : H_cyc f0 = fun y => ∫⁻ t, (if (2 : ℝ) ≤ t then
      kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t)) else 0) ∂volume := by
    ext y; unfold H_cyc
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases ht : (2 : ℝ) ≤ t
    · rw [Set.indicator_of_mem (show t ∈ Set.Ici (2 : ℝ) from ht), if_pos ht]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ici (2 : ℝ) from ht), if_neg ht]
  rw [hEq]
  refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
    (f := fun q : ℝ × ℝ => if (2 : ℝ) ≤ q.2 then
      kerW q.2 * (R_tab f0 false q.2 (q.1 - step q.2) + H_hit f0 false q.2 (q.1 - step q.2)) else 0) ?_
  have hset : MeasurableSet {q : ℝ × ℝ | (2 : ℝ) ≤ q.2} :=
    measurableSet_le measurable_const measurable_snd
  have harg : Measurable (fun q : ℝ × ℝ => (q.2, q.1 - step q.2)) :=
    measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))
  exact Measurable.ite hset
    ((measurable_kerW.comp measurable_snd).mul ((hm_R.comp harg).add (hm_H.comp harg)))
    measurable_const

lemma isProbabilityMeasure_P (P : ℕ → Measure ℝ) (hP0 : P 0 = Measure.dirac 0)
    (hPsucc : ∀ k, P (k + 1) = (P k).conv muRen) (k : ℕ) :
    IsProbabilityMeasure (P k) := by
  induction k with
  | zero => rw [hP0]; infer_instance
  | succ k ih => rw [hPsucc k]; infer_instance

lemma measurable_S_ren (P : ℕ → Measure ℝ) (hP0 : P 0 = Measure.dirac 0)
    (hPsucc : ∀ k, P (k + 1) = (P k).conv muRen)
    {f0 : Bool → ℝ → ℝ → ℝ≥0∞} (hf0 : ∀ i, Measurable (Function.uncurry (f0 i))) :
    Measurable (S_ren P f0) := by
  have hmH := measurable_H_cyc hf0
  refine Measurable.tsum fun k => ?_
  have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
  exact Measurable.lintegral_prod_right' (ν := P k)
    (f := fun p : ℝ × ℝ => H_cyc f0 (p.1 - p.2))
    (hmH.comp (measurable_fst.sub measurable_snd))

lemma S_ren_eq (P : ℕ → Measure ℝ) (hP0 : P 0 = Measure.dirac 0)
    (hPsucc : ∀ k, P (k + 1) = (P k).conv muRen)
    {f0 : Bool → ℝ → ℝ → ℝ≥0∞} (hf0 : ∀ i, Measurable (Function.uncurry (f0 i))) (y : ℝ) :
    S_ren P f0 y = H_cyc f0 y + ∫⁻ x, S_ren P f0 (y - x) ∂muRen := by
  have hmH := measurable_H_cyc hf0
  unfold S_ren
  rw [ennreal_tsum_eq_zero_add]
  congr 1
  · rw [hP0, lintegral_dirac' (f := fun x => H_cyc f0 (y - x)) _ (hmH.comp (measurable_const_sub y)), sub_zero]
  · have hstep : ∀ k : ℕ, (∫⁻ x, H_cyc f0 (y - x) ∂(P (k + 1))) =
        ∫⁻ z, (∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) ∂muRen := by
      intro k
      have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
      rw [hPsucc k, Measure.lintegral_conv (f := fun x => H_cyc f0 (y - x)) (hmH.comp (measurable_const_sub y))]
      have hmeas2 : Measurable (Function.uncurry fun x z : ℝ => H_cyc f0 (y - (x + z))) :=
        hmH.comp (measurable_const.sub (measurable_fst.add measurable_snd))
      rw [lintegral_lintegral_swap hmeas2.aemeasurable]
      refine lintegral_congr fun z => lintegral_congr fun x => ?_
      congr 1; ring
    simp_rw [hstep]
    rw [← lintegral_tsum (f := fun k z => ∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k))]
    intro k
    have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
    exact (Measurable.lintegral_prod_right' (ν := P k)
      (f := fun p : ℝ × ℝ => H_cyc f0 ((y - p.1) - p.2))
      (hmH.comp ((measurable_const.sub measurable_fst).sub measurable_snd))).aemeasurable

/-- Exact fixed-point identity: `F_total f0 i s y = R_tab + H_hit + ∫ S_ren ∂(hitTotal i s)` outside `A`,
    and `G_tot f0 y = S_ren P f0 y` everywhere! -/
lemma F_total_renewal_eq (P : ℕ → Measure ℝ) (hP0 : P 0 = Measure.dirac 0)
    (hPsucc : ∀ k, P (k + 1) = (P k).conv muRen)
    {f0 : Bool → ℝ → ℝ → ℝ≥0∞} (hf0 : ∀ i, Measurable (Function.uncurry (f0 i))) :
    (∀ y : ℝ, G_tot f0 y = S_ren P f0 y) ∧
    (∀ i s y, (i = false ∨ 3 < s) →
      F_total f0 i s y = R_tab f0 i s y + H_hit f0 i s y + ∫⁻ x, S_ren P f0 (y - x) ∂(hitTotal i s)) := by
  have hmS := measurable_S_ren P hP0 hPsucc hf0
  have hm_full : ∀ n i, Measurable (Function.uncurry ((Tfull^[n] f0) i)) := by
    intro n; induction n with
    | zero => exact hf0
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Tfull ih i
  have hm_tab : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] f0) i)) := by
    intro n; induction n with
    | zero => exact hf0
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  have hm_hit : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] (Thit f0)) i)) := by
    intro n; induction n with
    | zero => exact measurable_Thit hf0
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  have hm_F : ∀ i, Measurable (Function.uncurry (F_total f0 i)) := fun i =>
    Measurable.tsum fun n => hm_full n i
  have hm_R : ∀ i, Measurable (Function.uncurry (R_tab f0 i)) := fun i =>
    Measurable.tsum fun n => hm_tab n i
  have hm_H : ∀ i, Measurable (Function.uncurry (H_hit f0 i)) := fun i =>
    Measurable.tsum fun n => hm_hit n i
  have hm_G : Measurable (G_tot f0) := by
    have hEq : G_tot f0 = fun y => ∫⁻ t, (if (2 : ℝ) ≤ t then kerW t * F_total f0 false t (y - step t) else 0) ∂volume := by
      ext y; unfold G_tot
      rw [← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun t => ?_
      by_cases ht : (2 : ℝ) ≤ t
      · rw [Set.indicator_of_mem (show t ∈ Set.Ici (2 : ℝ) from ht), if_pos ht]
      · rw [Set.indicator_of_notMem (show t ∉ Set.Ici (2 : ℝ) from ht), if_neg ht]
    rw [hEq]
    refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      (f := fun q : ℝ × ℝ => if (2 : ℝ) ≤ q.2 then kerW q.2 * F_total f0 false q.2 (q.1 - step q.2) else 0) ?_
    have hset : MeasurableSet {q : ℝ × ℝ | (2 : ℝ) ≤ q.2} := measurableSet_le measurable_const measurable_snd
    have harg : Measurable (fun q : ℝ × ℝ => (q.2, q.1 - step q.2)) :=
      measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))
    exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul ((hm_F false).comp harg)) measurable_const
  -- Helper: measurable (fun t => ∫⁻ x, g (y - step t - x) ∂(hitMeas n i t))
  have hm_int_hit : ∀ (g : ℝ → ℝ≥0∞), Measurable g → ∀ n i y,
      Measurable (fun t : ℝ => ∫⁻ x, g (y - step t - x) ∂(hitMeas n i t)) := by
    intro g hg n i y
    have hEq : (fun t : ℝ => ∫⁻ x, g (y - step t - x) ∂(hitMeas n i t)) = fun t =>
        ⨆ k : ℕ, ∑ c ∈ (SimpleFunc.eapprox g k).range,
          c * hitFun n i t ((fun x => x + step t) ⁻¹' ((fun z => y - z) ⁻¹' ((SimpleFunc.eapprox g k) ⁻¹' {c}))) := by
      ext t
      have hsup := SimpleFunc.iSup_eapprox_apply hg
      have hmono := SimpleFunc.monotone_eapprox g
      calc ∫⁻ x, g (y - step t - x) ∂(hitMeas n i t)
          = ∫⁻ x, ⨆ k, SimpleFunc.eapprox g k (y - step t - x) ∂(hitMeas n i t) :=
            lintegral_congr fun x => (hsup _).symm
        _ = ⨆ k, ∫⁻ x, SimpleFunc.eapprox g k (y - step t - x) ∂(hitMeas n i t) :=
            lintegral_iSup (fun k => (SimpleFunc.eapprox g k).measurable.comp
              (measurable_const.sub measurable_id)) (fun a b hab x => hmono hab _)
        _ = _ := by
            refine iSup_congr fun k => ?_
            have hmap : ∫⁻ x, SimpleFunc.eapprox g k (y - step t - x) ∂(hitMeas n i t) =
                ∫⁻ z, SimpleFunc.eapprox g k z ∂((hitMeas n i t).map (fun x => y - step t - x)) :=
              (lintegral_map (SimpleFunc.eapprox g k).measurable (measurable_const_sub (y - step t))).symm
            rw [hmap, SimpleFunc.lintegral_eq_lintegral]
            refine Finset.sum_congr rfl fun c _ => ?_
            congr 1
            have hfib := (SimpleFunc.eapprox g k).measurableSet_fiber c
            rw [Measure.map_apply (measurable_const_sub (y - step t)) hfib]
            have hpre : (fun x => y - step t - x) ⁻¹' ((SimpleFunc.eapprox g k) ⁻¹' {c}) =
                (fun x => x + step t) ⁻¹' ((fun z => y - z) ⁻¹' ((SimpleFunc.eapprox g k) ⁻¹' {c})) := by
              ext x; simp only [Set.mem_preimage]; rw [show y - step t - x = y - (x + step t) by ring]
            rw [hpre, hitMeas_apply _ _ _ ((hfib.preimage (measurable_const_sub y)).preimage (measurable_add_const (step t)))]
    rw [hEq]
    refine Measurable.iSup fun k => Finset.measurable_sum _ fun c _ => measurable_const.mul ?_
    exact measurable_hitFun_step n i (((SimpleFunc.eapprox g k).measurableSet_fiber c).preimage
      (measurable_const_sub y))
  -- Define candidate fixed point B
  let B : Bool → ℝ → ℝ → ℝ≥0∞ := fun i s y =>
    if i = true ∧ s ≤ 3 then f0 true s y + S_ren P f0 y
    else R_tab f0 i s y + H_hit f0 i s y + ∫⁻ x, S_ren P f0 (y - x) ∂(hitTotal i s)
  -- Helper: ∫⁻ x, S (y - x) ∂(hitTotal i s) satisfies the recurrence
  have hHitRec : ∀ (g : ℝ → ℝ≥0∞), Measurable g → ∀ i s y,
      (i = false ∨ 3 < s) →
      (∫⁻ x, g (y - x) ∂(hitTotal i s)) =
        (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * g (y - step t)) +
        ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, g (y - step t - x) ∂(hitTotal (!i) t) := by
    intro g hg i s y _
    unfold hitTotal
    rw [lintegral_sum_measure, ennreal_tsum_eq_zero_add]
    congr 1
    · cases i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact lintegral_hitMeas_zero_false (g := fun x => g (y - x)) s (hg.comp (measurable_const_sub y))
      · simp only [↓reduceIte, lintegral_hitMeas_zero_true]
    · have hstep : ∀ n : ℕ, (∫⁻ x, g (y - x) ∂(hitMeas (n + 1) i s)) =
          ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, g (y - step t - x) ∂(hitMeas n (!i) t) := by
        intro n
        rw [lintegral_hitMeas_succ (g := fun x => g (y - x)) n i s (hg.comp (measurable_const_sub y))]
        refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
        congr 1; refine lintegral_congr fun x => ?_; congr 1; ring
      simp_rw [hstep]
      rw [← lintegral_tsum (f := fun n t => kerW t * ∫⁻ x, g (y - step t - x) ∂(hitMeas n (!i) t))
        (fun n => (measurable_kerW.mul (hm_int_hit g hg n (!i) y)).aemeasurable)]
      refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
      rw [lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  -- Helper: ∫⁻ t in Ici 2, kerW t * ∫⁻ x, g (y - step t - x) ∂(hitTotal false t) = ∫⁻ x, g (y - x) ∂muRen
  have hMuRec : ∀ (g : ℝ → ℝ≥0∞), Measurable g → ∀ y,
      (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∫⁻ x, g (y - step t - x) ∂(hitTotal false t)) =
        ∫⁻ x, g (y - x) ∂muRen := by
    intro g hg y
    unfold muRen
    rw [lintegral_sum_measure]
    have hstep : ∀ n : ℕ, (∫⁻ x, g (y - x) ∂(muStep n)) =
        ∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∫⁻ x, g (y - step t - x) ∂(hitMeas n false t) := by
      intro n
      rw [lintegral_muStep (g := fun x => g (y - x)) n (hg.comp (measurable_const_sub y))]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      congr 1; refine lintegral_congr fun x => ?_; congr 1; ring
    simp_rw [hstep]
    rw [← lintegral_tsum (f := fun n t => kerW t * ∫⁻ x, g (y - step t - x) ∂(hitMeas n false t))
      (fun n => (measurable_kerW.mul (hm_int_hit g hg n false y)).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    unfold hitTotal
    rw [lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  -- Helper: R_tab and H_hit recurrences
  have hR_eq : ∀ i s y, R_tab f0 i s y = f0 i s y + Ttab (R_tab f0) i s y := by
    intro i s y
    unfold R_tab
    rw [ennreal_tsum_eq_zero_add]
    congr 1
    have hstep : ∀ n, (Ttab^[n + 1] f0) i s y =
        ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] f0) (!i) t (y - step t) := fun n => by
      rw [Function.iterate_succ_apply']; rfl
    simp_rw [hstep]
    change ∑' n : ℕ, ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] f0) (!i) t (y - step t) =
      ∫⁻ t in tabDom i s, kerW t * ∑' n : ℕ, (Ttab^[n] f0) (!i) t (y - step t)
    rw [← lintegral_tsum (f := fun n t => kerW t * (Ttab^[n] f0) (!i) t (y - step t))
      (fun n => (measurable_kerW.mul ((hm_tab n (!i)).comp
        (measurable_id.prodMk (measurable_const.sub measurable_step)))).aemeasurable)]
    refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
    rw [← ENNReal.tsum_mul_left]
  have hH_eq : ∀ i s y, H_hit f0 i s y = Thit f0 i s y + Ttab (H_hit f0) i s y := by
    intro i s y
    unfold H_hit
    rw [ennreal_tsum_eq_zero_add]
    congr 1
    have hstep : ∀ n, (Ttab^[n + 1] (Thit f0)) i s y =
        ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] (Thit f0)) (!i) t (y - step t) := fun n => by
      rw [Function.iterate_succ_apply']; rfl
    simp_rw [hstep]
    change ∑' n : ℕ, ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] (Thit f0)) (!i) t (y - step t) =
      ∫⁻ t in tabDom i s, kerW t * ∑' n : ℕ, (Ttab^[n] (Thit f0)) (!i) t (y - step t)
    rw [← lintegral_tsum (f := fun n t => kerW t * (Ttab^[n] (Thit f0)) (!i) t (y - step t))
      (fun n => (measurable_kerW.mul ((hm_hit n (!i)).comp
        (measurable_id.prodMk (measurable_const.sub measurable_step)))).aemeasurable)]
    refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
    rw [← ENNReal.tsum_mul_left]
  have hF_eq : ∀ i s y, F_total f0 i s y = f0 i s y + Tfull (F_total f0) i s y := by
    intro i s y
    unfold F_total
    rw [ennreal_tsum_eq_zero_add]
    congr 1
    have hstep : ∀ n, (Tfull^[n + 1] f0) i s y =
        ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[n] f0) (!i) t (y - step t) := fun n => by
      rw [Function.iterate_succ_apply']; rfl
    simp_rw [hstep]
    change ∑' n : ℕ, ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[n] f0) (!i) t (y - step t) =
      ∫⁻ t in Set.Ici (lo i s), kerW t * ∑' n : ℕ, (Tfull^[n] f0) (!i) t (y - step t)
    rw [← lintegral_tsum (f := fun n t => kerW t * (Tfull^[n] f0) (!i) t (y - step t))
      (fun n => (measurable_kerW.mul ((hm_full n (!i)).comp
        (measurable_id.prodMk (measurable_const.sub measurable_step)))).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    rw [← ENNReal.tsum_mul_left]
  -- Step A: Show f0 + Tfull B = B everywhere!
  have hB_fp : ∀ i s y, f0 i s y + Tfull B i s y = B i s y := by
    intro i s y
    by_cases hA : i = true ∧ s ≤ 3
    · rcases hA with ⟨rfl, hs3⟩
      simp only [B, hs3, and_self, ↓reduceIte]
      rw [Tfull_true_le_three B hs3]
      congr 1
      have harg : ∀ t ∈ Set.Ici (2 : ℝ), kerW t * B false t (y - step t) =
          kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t)) +
          kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal false t) := by
        intro t _; simp only [B, Bool.false_eq_true, false_and, ↓reduceIte, mul_add]
      rw [setLIntegral_congr_fun measurableSet_Ici harg]
      have hm1 : Measurable (fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) :=
        measurable_kerW.mul (((hm_R false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))).add
          ((hm_H false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))
      rw [lintegral_add_left (f := fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) hm1]
      rw [hMuRec (S_ren P f0) hmS y]
      exact (S_ren_eq P hP0 hPsucc hf0 y).symm
    · have hout : i = false ∨ 3 < s := by
        cases i
        · exact Or.inl rfl
        · exact Or.inr (lt_of_not_ge fun h => hA ⟨rfl, h⟩)
      simp only [B, hA, ↓reduceIte]
      -- Split Tfull B into Thit B + Ttab B
      have hT_eq : Tfull B i s y =
          (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * (f0 true t (y - step t) + S_ren P f0 (y - step t))) +
          ∫⁻ t in tabDom i s, kerW t * (R_tab f0 (!i) t (y - step t) + H_hit f0 (!i) t (y - step t) +
            ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t)) := by
        cases i
        · rw [Tfull_split_false B s y]
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          congr 1
          · unfold Thit; simp only [Bool.false_eq_true, ↓reduceIte]
            refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
            simp only [B, ht.2, and_self, ↓reduceIte]
          · unfold Ttab
            simp only [Bool.not_false]
            refine setLIntegral_congr_fun (measurableSet_tabDom false s) fun t ht => ?_
            simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi] at ht
            have ht3 : ¬ t ≤ 3 := not_le.mpr (lt_of_le_of_lt (le_max_left 3 (s - 1)) ht)
            simp only [B, ht3, and_false, ↓reduceIte]
        · have hs3 : 3 < s := hout.resolve_left (by simp)
          rw [Tfull_true_gt_three B hs3]
          simp only [↓reduceIte, zero_add, Bool.not_true]
          unfold Ttab
          simp only [Bool.not_true]
          refine setLIntegral_congr_fun (measurableSet_tabDom true s) fun t _ => ?_
          simp only [B, Bool.false_eq_true, false_and, ↓reduceIte]
      rw [hT_eq]
      -- Split both integrals into their 2 and 3 pieces!
      have h1 : (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * (f0 true t (y - step t) + S_ren P f0 (y - step t))) =
          Thit f0 i s y + (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * S_ren P f0 (y - step t)) := by
        cases i
        · simp only [Bool.false_eq_true, ↓reduceIte, Thit]
          simp_rw [mul_add]
          exact lintegral_add_left (f := fun t => kerW t * f0 true t (y - step t))
            (measurable_kerW.mul ((hf0 true).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))) _
        · simp [Thit]
      have h2 : (∫⁻ t in tabDom i s, kerW t * (R_tab f0 (!i) t (y - step t) + H_hit f0 (!i) t (y - step t) +
            ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t))) =
          Ttab (R_tab f0) i s y + Ttab (H_hit f0) i s y +
          ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t) := by
        simp_rw [mul_add]
        have hmR' : Measurable (fun t => kerW t * R_tab f0 (!i) t (y - step t)) :=
          measurable_kerW.mul ((hm_R (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))
        have hmH' : Measurable (fun t => kerW t * H_hit f0 (!i) t (y - step t)) :=
          measurable_kerW.mul ((hm_H (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))
        rw [lintegral_add_left (f := fun t => kerW t * R_tab f0 (!i) t (y - step t) + kerW t * H_hit f0 (!i) t (y - step t))
          (hmR'.add hmH'), lintegral_add_left (f := fun t => kerW t * R_tab f0 (!i) t (y - step t)) hmR']
        rfl
      rw [h1, h2]
      calc f0 i s y + ((Thit f0 i s y + (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * S_ren P f0 (y - step t))) +
            (Ttab (R_tab f0) i s y + Ttab (H_hit f0) i s y +
              ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t)))
          = (f0 i s y + Ttab (R_tab f0) i s y) + (Thit f0 i s y + Ttab (H_hit f0) i s y) +
            ((if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * S_ren P f0 (y - step t)) +
              ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t)) := by abel
        _ = R_tab f0 i s y + H_hit f0 i s y + ∫⁻ x, S_ren P f0 (y - x) ∂(hitTotal i s) := by
            rw [← hR_eq, ← hH_eq, ← hHitRec (S_ren P f0) hmS i s y hout]
  -- Step B: F_total ≤ B everywhere (by 3-line induction on partial sums!)
  have hF_le_B : ∀ i s y, F_total f0 i s y ≤ B i s y := by
    have hpart : ∀ N i s y, (∑ n ∈ Finset.range N, (Tfull^[n] f0) i s y) ≤ B i s y := by
      intro N
      induction N with
      | zero => intro i s y; simp
      | succ N ih =>
        intro i s y
        rw [Finset.sum_range_succ']
        simp only [Function.iterate_zero, id_eq]
        rw [add_comm]
        calc f0 i s y + ∑ k ∈ Finset.range N, (Tfull^[k + 1] f0) i s y
            = f0 i s y + Tfull (fun b t z => ∑ k ∈ Finset.range N, (Tfull^[k] f0) b t z) i s y := by
              congr 1
              have hstep : ∀ k, (Tfull^[k + 1] f0) i s y =
                  ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[k] f0) (!i) t (y - step t) := fun k => by
                rw [Function.iterate_succ_apply']; rfl
              simp_rw [hstep]
              change ∑ k ∈ Finset.range N, ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[k] f0) (!i) t (y - step t) =
                ∫⁻ t in Set.Ici (lo i s), kerW t * ∑ k ∈ Finset.range N, (Tfull^[k] f0) (!i) t (y - step t)
              rw [← lintegral_finsetSum (f := fun k t => kerW t * (Tfull^[k] f0) (!i) t (y - step t)) _
                (fun k _ => measurable_kerW.mul
                  ((hm_full k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))]
              refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
              rw [Finset.mul_sum]
          _ ≤ f0 i s y + Tfull B i s y := by gcongr; exact Tfull_mono ih i s y
          _ = B i s y := hB_fp i s y
    intro i s y
    unfold F_total
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun N => hpart N i s y
  -- Step C: Lower bound: S_ren ≤ G_tot and B ≤ F_total!
  have hG_A : ∀ s y, s ≤ 3 → F_total f0 true s y = f0 true s y + G_tot f0 y := by
    intro s y hs3
    rw [hF_eq, Tfull_true_le_three _ hs3]
    rfl
  have hLower_out : ∀ i s y, (i = false ∨ 3 < s) →
      R_tab f0 i s y + H_hit f0 i s y + ∫⁻ x, G_tot f0 (y - x) ∂(hitTotal i s) ≤ F_total f0 i s y := by
    have hpart : ∀ N i s y, (i = false ∨ 3 < s) →
        (∑ n ∈ Finset.range N, (Ttab^[n] f0) i s y) +
        (∑ n ∈ Finset.range N, (Ttab^[n] (Thit f0)) i s y) +
        (∑ n ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas n i s)) ≤ F_total f0 i s y := by
      intro N
      induction N with
      | zero => intro i s y _; simp
      | succ N ih =>
        intro i s y hout
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Function.iterate_zero, id_eq]
        -- Combine step-0 terms and step-(k+1) terms via Tfull!
        have hstepR : (∑ k ∈ Finset.range N, (Ttab^[k + 1] f0) i s y) =
            Ttab (fun b t z => ∑ k ∈ Finset.range N, (Ttab^[k] f0) b t z) i s y := by
          have hs' : ∀ k, (Ttab^[k + 1] f0) i s y =
              ∫⁻ t in tabDom i s, kerW t * (Ttab^[k] f0) (!i) t (y - step t) := fun k => by
            rw [Function.iterate_succ_apply']; rfl
          simp_rw [hs']
          change ∑ k ∈ Finset.range N, ∫⁻ t in tabDom i s, kerW t * (Ttab^[k] f0) (!i) t (y - step t) =
            ∫⁻ t in tabDom i s, kerW t * ∑ k ∈ Finset.range N, (Ttab^[k] f0) (!i) t (y - step t)
          rw [← lintegral_finsetSum (f := fun k t => kerW t * (Ttab^[k] f0) (!i) t (y - step t)) _
            (fun k _ => measurable_kerW.mul
              ((hm_tab k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))]
          refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => by rw [Finset.mul_sum]
        have hstepH : (∑ k ∈ Finset.range N, (Ttab^[k + 1] (Thit f0)) i s y) =
            Ttab (fun b t z => ∑ k ∈ Finset.range N, (Ttab^[k] (Thit f0)) b t z) i s y := by
          have hs' : ∀ k, (Ttab^[k + 1] (Thit f0)) i s y =
              ∫⁻ t in tabDom i s, kerW t * (Ttab^[k] (Thit f0)) (!i) t (y - step t) := fun k => by
            rw [Function.iterate_succ_apply']; rfl
          simp_rw [hs']
          change ∑ k ∈ Finset.range N, ∫⁻ t in tabDom i s, kerW t * (Ttab^[k] (Thit f0)) (!i) t (y - step t) =
            ∫⁻ t in tabDom i s, kerW t * ∑ k ∈ Finset.range N, (Ttab^[k] (Thit f0)) (!i) t (y - step t)
          rw [← lintegral_finsetSum (f := fun k t => kerW t * (Ttab^[k] (Thit f0)) (!i) t (y - step t)) _
            (fun k _ => measurable_kerW.mul
              ((hm_hit k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))]
          refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => by rw [Finset.mul_sum]
        have hstepG : (∑ k ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)) =
            ∫⁻ t in tabDom i s, kerW t * ∑ k ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - step t - x) ∂(hitMeas k (!i) t) := by
          have hs' : ∀ k, (∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)) =
              ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, G_tot f0 (y - step t - x) ∂(hitMeas k (!i) t) := by
            intro k
            rw [lintegral_hitMeas_succ (g := fun x => G_tot f0 (y - x)) k i s (hm_G.comp (measurable_const_sub y))]
            refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
            congr 1; refine lintegral_congr fun x => ?_; congr 1; ring
          simp_rw [hs']
          rw [← lintegral_finsetSum (f := fun k t => kerW t * ∫⁻ x, G_tot f0 (y - step t - x) ∂(hitMeas k (!i) t))
            _ (fun k _ => measurable_kerW.mul (hm_int_hit (G_tot f0) hm_G k (!i) y))]
          refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => by rw [Finset.mul_sum]
        have htab_le : (∑ k ∈ Finset.range N, (Ttab^[k + 1] f0) i s y) +
            (∑ k ∈ Finset.range N, (Ttab^[k + 1] (Thit f0)) i s y) +
            (∑ k ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)) ≤
            Ttab (F_total f0) i s y := by
          rw [hstepR, hstepH, hstepG]
          change (∫⁻ t in tabDom i s, kerW t * ∑ k ∈ Finset.range N, (Ttab^[k] f0) (!i) t (y - step t)) +
            (∫⁻ t in tabDom i s, kerW t * ∑ k ∈ Finset.range N, (Ttab^[k] (Thit f0)) (!i) t (y - step t)) +
            (∫⁻ t in tabDom i s, kerW t * ∑ k ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - step t - x) ∂(hitMeas k (!i) t)) ≤
            ∫⁻ t in tabDom i s, kerW t * F_total f0 (!i) t (y - step t)
          have hm1 : Measurable (fun t => kerW t * ∑ k ∈ Finset.range N, (Ttab^[k] f0) (!i) t (y - step t)) :=
            measurable_kerW.mul (Finset.measurable_sum _ fun k _ =>
              (hm_tab k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))
          have hm2 : Measurable (fun t => kerW t * ∑ k ∈ Finset.range N, (Ttab^[k] (Thit f0)) (!i) t (y - step t)) :=
            measurable_kerW.mul (Finset.measurable_sum _ fun k _ =>
              (hm_hit k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))
          rw [← lintegral_add_left (f := fun t => kerW t * ∑ k ∈ Finset.range N, (Ttab^[k] f0) (!i) t (y - step t)) hm1,
            ← lintegral_add_left (f := fun t => kerW t * (∑ k ∈ Finset.range N, (Ttab^[k] f0) (!i) t (y - step t)) +
              kerW t * (∑ k ∈ Finset.range N, (Ttab^[k] (Thit f0)) (!i) t (y - step t))) (hm1.add hm2)]
          refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
          rw [← mul_add, ← mul_add]
          gcongr
          apply ih (!i) t (y - step t)
          cases i
          · right; simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht; exact ht.1
          · left; rfl
        have hhit0 : Thit f0 i s y + (∫⁻ x, G_tot f0 (y - x) ∂(hitMeas 0 i s)) = Thit (F_total f0) i s y := by
          cases i
          · rw [lintegral_hitMeas_zero_false (g := fun x => G_tot f0 (y - x)) s (hm_G.comp (measurable_const_sub y))]
            unfold Thit; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← lintegral_add_left (f := fun t => kerW t * f0 true t (y - step t))
              (measurable_kerW.mul ((hf0 true).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))]
            refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
            rw [← mul_add, ← hG_A t (y - step t) ht.2]
          · simp [Thit, lintegral_hitMeas_zero_true]
        have hfull : f0 i s y + (Thit (F_total f0) i s y + Ttab (F_total f0) i s y) = F_total f0 i s y := by
          rw [hF_eq i s y]
          congr 1
          cases i
          · exact (Tfull_split_false (F_total f0) s y).symm
          · have hs3 : 3 < s := hout.resolve_left (by simp)
            simp [Thit, Tfull_true_gt_three _ hs3]
        calc (∑ k ∈ Finset.range N, (Ttab^[k + 1] f0) i s y) + f0 i s y +
              ((∑ k ∈ Finset.range N, (Ttab^[k + 1] (Thit f0)) i s y) + Thit f0 i s y) +
              ((∑ k ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)) +
                ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas 0 i s))
            = f0 i s y + ((Thit f0 i s y + ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas 0 i s)) +
                ((∑ k ∈ Finset.range N, (Ttab^[k + 1] f0) i s y) +
                 (∑ k ∈ Finset.range N, (Ttab^[k + 1] (Thit f0)) i s y) +
                 (∑ k ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)))) := by abel
          _ ≤ f0 i s y + (Thit (F_total f0) i s y + Ttab (F_total f0) i s y) := by
              rw [hhit0]; gcongr
          _ = F_total f0 i s y := hfull
    intro i s y hout
    unfold R_tab H_hit hitTotal
    rw [lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
    rw [ENNReal.add_iSup]
    refine iSup_le fun N3 => ?_
    rw [ENNReal.iSup_add, ENNReal.iSup_add]
    refine iSup_le fun N1 => ?_
    rw [ENNReal.add_iSup, ENNReal.iSup_add]
    refine iSup_le fun N2 => ?_
    let N := max N1 (max N2 N3)
    have hmono : ∀ (u : ℕ → ℝ≥0∞) {a b : ℕ}, a ≤ b → ∑ k ∈ Finset.range a, u k ≤ ∑ k ∈ Finset.range b, u k :=
      fun u _ _ hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)
    calc (∑ k ∈ Finset.range N1, (Ttab^[k] f0) i s y) +
          (∑ k ∈ Finset.range N2, (Ttab^[k] (Thit f0)) i s y) +
          (∑ k ∈ Finset.range N3, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas k i s))
        ≤ (∑ k ∈ Finset.range N, (Ttab^[k] f0) i s y) +
          (∑ k ∈ Finset.range N, (Ttab^[k] (Thit f0)) i s y) +
          (∑ k ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas k i s)) := by
          gcongr
          · exact le_max_left N1 (max N2 N3)
          · exact le_trans (le_max_left N2 N3) (le_max_right N1 (max N2 N3))
          · exact le_trans (le_max_right N2 N3) (le_max_right N1 (max N2 N3))
      _ ≤ F_total f0 i s y := hpart N i s y hout
  -- Integrate hLower_out over t ∈ Ici 2 to get H_cyc + G_tot * muRen ≤ G_tot
  have hG_super : ∀ y, H_cyc f0 y + ∫⁻ x, G_tot f0 (y - x) ∂muRen ≤ G_tot f0 y := by
    intro y
    rw [← hMuRec (G_tot f0) hm_G y]
    unfold H_cyc G_tot
    have hm1 : Measurable (fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) :=
      measurable_kerW.mul (((hm_R false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))).add
        ((hm_H false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))
    rw [← lintegral_add_left (f := fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) hm1]
    refine setLIntegral_mono' measurableSet_Ici fun t _ => ?_
    rw [← mul_add]
    gcongr
    exact hLower_out false t (y - step t) (Or.inl rfl)
  -- Hence S_ren ≤ G_tot
  have hS_le_G : ∀ y, S_ren P f0 y ≤ G_tot f0 y := by
    have hpart : ∀ N y, (∑ k ∈ Finset.range N, ∫⁻ x, H_cyc f0 (y - x) ∂(P k)) ≤ G_tot f0 y := by
      intro N
      induction N with
      | zero => intro y; simp
      | succ N ih =>
        intro y
        rw [Finset.sum_range_succ', add_comm, hP0,
          lintegral_dirac' (f := fun x => H_cyc f0 (y - x)) _
            ((measurable_H_cyc hf0).comp (measurable_const_sub y)), sub_zero]
        have hstep : (∑ k ∈ Finset.range N, ∫⁻ x, H_cyc f0 (y - x) ∂(P (k + 1))) =
            ∫⁻ z, (∑ k ∈ Finset.range N, ∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) ∂muRen := by
          have hmH := measurable_H_cyc hf0
          have hs' : ∀ k, (∫⁻ x, H_cyc f0 (y - x) ∂(P (k + 1))) =
              ∫⁻ z, (∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) ∂muRen := by
            intro k
            have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
            rw [hPsucc k, Measure.lintegral_conv (f := fun x => H_cyc f0 (y - x)) (hmH.comp (measurable_const_sub y))]
            have hmeas2 : Measurable (Function.uncurry fun x z : ℝ => H_cyc f0 (y - (x + z))) :=
              hmH.comp (measurable_const.sub (measurable_fst.add measurable_snd))
            rw [lintegral_lintegral_swap hmeas2.aemeasurable]
            refine lintegral_congr fun z => lintegral_congr fun x => ?_; congr 1; ring
          simp_rw [hs']
          rw [← lintegral_finsetSum (f := fun k z => ∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) _ (fun k _ => by
            have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
            exact Measurable.lintegral_prod_right' (ν := P k)
              (f := fun p : ℝ × ℝ => H_cyc f0 ((y - p.1) - p.2))
              (hmH.comp ((measurable_const.sub measurable_fst).sub measurable_snd)))]
        rw [hstep]
        calc H_cyc f0 y + ∫⁻ z, (∑ k ∈ Finset.range N, ∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) ∂muRen
            ≤ H_cyc f0 y + ∫⁻ z, G_tot f0 (y - z) ∂muRen := by
              gcongr with z; exact ih (y - z)
          _ ≤ G_tot f0 y := hG_super y
    intro y
    unfold S_ren
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun N => hpart N y
  -- And G_tot ≤ S_ren from hF_le_B!
  have hG_le_S : ∀ y, G_tot f0 y ≤ S_ren P f0 y := by
    intro y
    have hA : F_total f0 true 2 y ≤ B true 2 y := hF_le_B true 2 y
    -- Actually directly integrate hF_le_B false t over Ici 2!
    unfold G_tot
    calc ∫⁻ t in Set.Ici (2 : ℝ), kerW t * F_total f0 false t (y - step t)
        ≤ ∫⁻ t in Set.Ici (2 : ℝ), kerW t * B false t (y - step t) :=
          setLIntegral_mono' measurableSet_Ici fun t _ => by gcongr; exact hF_le_B false t (y - step t)
      _ = H_cyc f0 y + ∫⁻ x, S_ren P f0 (y - x) ∂muRen := by
          have harg : ∀ t ∈ Set.Ici (2 : ℝ), kerW t * B false t (y - step t) =
              kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t)) +
              kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal false t) := by
            intro t _; simp only [B, Bool.false_eq_true, false_and, ↓reduceIte, mul_add]
          rw [setLIntegral_congr_fun measurableSet_Ici harg]
          have hm1 : Measurable (fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) :=
            measurable_kerW.mul (((hm_R false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))).add
              ((hm_H false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))
          rw [lintegral_add_left (f := fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) hm1]
          rw [hMuRec (S_ren P f0) hmS y]
          rfl
      _ = S_ren P f0 y := (S_ren_eq P hP0 hPsucc hf0 y).symm
  have hGS : ∀ y, G_tot f0 y = S_ren P f0 y := fun y => le_antisymm (hG_le_S y) (hS_le_G y)
  refine ⟨hGS, fun i s y hout => ?_⟩
  apply le_antisymm
  · have h := hF_le_B i s y
    have hnotA : ¬ (i = true ∧ s ≤ 3) := by
      rintro ⟨rfl, hs3⟩; rcases hout with h | h <;> [simp at h; linarith]
    simpa [B, hnotA] using h
  · have h := hLower_out i s y hout
    simpa [hGS] using h

/-! ### Section 4B: Smooth Compactly-Supported Test Functions & Limit via `hRen` -/

structure SmoothF0 where
  g : Bool → ℝ → ℝ → ℝ
  hcont : ∀ i, Continuous (fun p : ℝ × ℝ => g i p.1 p.2)
  hnn : ∀ i s y, 0 ≤ g i s y
  y_lo : ℝ
  y_hi : ℝ
  S_hi : ℝ
  B0 : ℝ
  hB0 : 0 ≤ B0
  hylo_le : y_lo ≤ y_hi
  hS_hi : 4 ≤ S_hi
  hbound : ∀ i s y, g i s y ≤ B0
  hsupp_y : ∀ i s y, y ∉ Set.Icc y_lo y_hi → g i s y = 0
  hsupp_s : ∀ i s y, S_hi < s → g i s y = 0

noncomputable def SmoothF0.f (sf : SmoothF0) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (sf.g i s y)

noncomputable def SmoothF0.C0 (sf : SmoothF0) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * sf.B0 * (sf.S_hi / 3) ^ 3)

lemma SmoothF0.C0_ne_top (sf : SmoothF0) : sf.C0 ≠ ∞ := ENNReal.ofReal_ne_top

lemma SmoothF0.measurable_f (sf : SmoothF0) (i : Bool) :
    Measurable (Function.uncurry (sf.f i)) :=
  ENNReal.measurable_ofReal.comp (sf.hcont i).measurable

lemma SmoothF0.f_le_C0_lyapW (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) :
    sf.f i s y ≤ sf.C0 * lyapW i s := by
  by_cases hS : sf.S_hi < s
  · unfold SmoothF0.f; rw [sf.hsupp_s i s y hS, ENNReal.ofReal_zero]; exact bot_le
  · push Not at hS
    have hB0 := sf.hB0
    have hShi := sf.hS_hi
    have h4 : (1 : ℝ) ≤ sf.S_hi / 3 := by linarith
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs
      unfold SmoothF0.f SmoothF0.C0 lyapW
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hs4 : s ≤ 4
      · simp only [hs4, ↓reduceIte, mul_one]
        apply ENNReal.ofReal_le_ofReal
        have h1 : (1 : ℝ) ≤ (sf.S_hi / 3) ^ 3 := one_le_pow₀ h4
        calc sf.g false s y ≤ sf.B0 := sf.hbound _ _ _
          _ ≤ 4 * sf.B0 * (sf.S_hi / 3) ^ 3 := by nlinarith
      · simp only [hs4, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hs0 : 0 < s := by linarith
        have hrat : 1 ≤ (sf.S_hi / 3) * (4 / s) := by
          rw [mul_div_assoc', div_mul_eq_mul_div, one_le_div (by positivity)]
          nlinarith
        have hpow : (1 : ℝ) ≤ (sf.S_hi / 3) ^ 3 * (4 / s) ^ 3 := by
          rw [← mul_pow]; exact one_le_pow₀ hrat
        calc sf.g false s y ≤ sf.B0 := sf.hbound _ _ _
          _ ≤ 4 * sf.B0 * (sf.S_hi / 3) ^ 3 * (4 / s) ^ 3 := by nlinarith
    · simp only [↓reduceIte] at hs
      unfold SmoothF0.f SmoothF0.C0 lyapW
      simp only [hs, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hs0 : 0 < s := by linarith
      have hrat : 1 ≤ (sf.S_hi / 3) * (3 / s) := by
        have : (sf.S_hi / 3) * (3 / s) = sf.S_hi / s := by field_simp
        rw [this, one_le_div hs0]; exact hS
      have hpow : (1 : ℝ) ≤ (sf.S_hi / 3) ^ 3 * (3 / s) ^ 3 := by
        rw [← mul_pow]; exact one_le_pow₀ hrat
      calc sf.g true s y ≤ sf.B0 := sf.hbound _ _ _
        _ ≤ 4 * sf.B0 * (sf.S_hi / 3) ^ 3 * (21 / 10 * (3 / s) ^ 3) := by nlinarith

lemma SmoothF0.Thit_le_C0_lyapW (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) :
    Thit sf.f i s y ≤ sf.C0 * lyapW i s := by
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs
    unfold Thit
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hs4 : s ≤ 4
    · unfold SmoothF0.C0 lyapW
      simp only [Bool.false_eq_true, ↓reduceIte, hs4, mul_one]
      have hsub : Set.Icc (s - 1) 3 ⊆ Set.Icc (1 / 2 : ℝ) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
      calc ∫⁻ t in Set.Icc (s - 1) 3, kerW t * sf.f true t (y - step t)
          ≤ ∫⁻ t in Set.Icc (s - 1) 3, kerW t * ENNReal.ofReal sf.B0 := by
            refine setLIntegral_mono' measurableSet_Icc fun t _ => ?_
            gcongr; exact ENNReal.ofReal_le_ofReal (sf.hbound _ _ _)
        _ ≤ ∫⁻ t in Set.Icc (1 / 2 : ℝ) 3, kerW t * ENNReal.ofReal sf.B0 := lintegral_mono_set hsub
        _ = (∫⁻ t in Set.Icc (1 / 2 : ℝ) 3, kerW t) * ENNReal.ofReal sf.B0 :=
            lintegral_mul_const _ measurable_kerW
        _ = ENNReal.ofReal ((Real.log 6 + 5 / 3) * sf.B0) := by
            rw [lintegral_kerW_Icc (by norm_num) (by norm_num)]
            have h6 : (3 : ℝ) / (1 / 2) = 6 := by norm_num
            rw [h6, ← ENNReal.ofReal_mul (by
              have : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num); linarith)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (4 * sf.B0 * (sf.S_hi / 3) ^ 3) := by
            apply ENNReal.ofReal_le_ofReal
            have hlog6 : Real.log 6 ≤ 2 := by
              -- log 6 ≤ (6/e^2)? Simpler: 6 < 2.7^2 = 7.29 < exp(2)!
              rw [Real.log_le_iff_le_exp (by norm_num)]
              have he := Real.exp_one_gt_d9
              have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
              rw [h2]; nlinarith
            have hB0 := sf.hB0
            have hShi := sf.hS_hi
            have hpow : (1 : ℝ) ≤ (sf.S_hi / 3) ^ 3 := one_le_pow₀ (by linarith)
            nlinarith
    · have hemp : Set.Icc (s - 1) 3 = ∅ := Set.Icc_eq_empty (by linarith)
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure]; exact bot_le
  · simp [Thit]

lemma SmoothF0.Ttab_iter_le (sf : SmoothF0) {g0 : Bool → ℝ → ℝ → ℝ≥0∞}
    (hg0 : ∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → g0 i s y ≤ sf.C0 * lyapW i s)
    (n : ℕ) (i : Bool) (s y : ℝ) (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) :
    (Ttab^[n] g0) i s y ≤ sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n * lyapW i s := by
  induction n generalizing i s y with
  | zero => simpa using hg0 i s y hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hc : sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
      ENNReal.mul_ne_top sf.C0_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    calc Ttab (Ttab^[n] g0) i s y
        ≤ Ktab (fun b t => (sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n) * lyapW b t) i s := by
          unfold Ttab Ktab
          refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
          gcongr
          apply ih (!i) t (y - step t)
          cases i
          · simp only [Bool.not_false, ↓reduceIte]
            simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
            exact ht.1
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
            simp only [↓reduceIte] at hs; linarith
      _ = sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n * Ktab lyapW i s := Ktab_const_mul hc _ _ _
      _ ≤ sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n * (ENNReal.ofReal (19 / 20) * lyapW i s) := by
          gcongr
          cases i
          · -- Even for 3/2 ≤ s ≤ 2, tabDom false s = Ioi (max 3 (s - 1)) = Ioi 3 = tabDom false 2 and lyapW false s = 1 = lyapW false 2!
            by_cases hs2 : 2 ≤ s
            · exact Ktab_lyapW_le false s hs2
            · simp only [Bool.false_eq_true, ↓reduceIte] at hs
              have hEqK : Ktab lyapW false s = Ktab lyapW false 2 := by
                unfold Ktab tabDom
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
                rw [max_eq_left (by linarith), max_eq_left (by norm_num)]
              have hEqW : lyapW false s = lyapW false 2 := by
                unfold lyapW; simp [show s ≤ 4 by linarith, show (2 : ℝ) ≤ 4 by norm_num]
              rw [hEqK, hEqW]
              exact Ktab_lyapW_le false 2 (by norm_num)
          · exact Ktab_lyapW_le true s hs
      _ = sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (n + 1) * lyapW i s := by rw [pow_succ]; ring

lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.exp_one_gt_d9; linarith

lemma log_three_lt_two : Real.log 3 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]; nlinarith

lemma SmoothF0.Ttab_iter_eq_zero_of_lt (sf : SmoothF0) {g0 : Bool → ℝ → ℝ → ℝ≥0∞}
    (hlo : ∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → y < sf.y_lo → g0 i s y = 0)
    (n : ℕ) (i : Bool) (s y : ℝ) (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) (hy : y < sf.y_lo) :
    (Ttab^[n] g0) i s y = 0 := by
  induction n generalizing i s y with
  | zero => exact hlo i s y hs hy
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t) = 0
    have h0 : ∀ t ∈ tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t) = 0 := by
      intro t ht
      have hdom' : if !i then 3 < t else (3 / 2 : ℝ) ≤ t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte]
          simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht; exact ht.1
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
          simp only [↓reduceIte] at hs; linarith
      have ht0 : 0 < t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte] at hdom'; linarith
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdom'; linarith
      rw [ih (!i) t (y - step t) hdom' (by linarith [step_pos ht0]), mul_zero]
    rw [setLIntegral_congr_fun (measurableSet_tabDom i s) h0, lintegral_zero]

lemma SmoothF0.Ttab_iter_eq_zero_of_gt (sf : SmoothF0) {g0 : Bool → ℝ → ℝ → ℝ≥0∞} {c : ℝ}
    (hhi : ∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → sf.y_hi + c < y → g0 i s y = 0)
    (n : ℕ) (i : Bool) (s y : ℝ) (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s)
    (hy : sf.y_hi + c + (n : ℝ) < y) :
    (Ttab^[n] g0) i s y = 0 := by
  induction n generalizing i s y with
  | zero => exact hhi i s y hs (by simpa using hy)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t) = 0
    have h0 : ∀ t ∈ tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t) = 0 := by
      intro t ht
      have hdom' : if !i then 3 < t else (3 / 2 : ℝ) ≤ t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte]
          simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht; exact ht.1
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
          simp only [↓reduceIte] at hs; linarith
      have ht1 : 1 ≤ t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte] at hdom'; linarith
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdom'; linarith
      have hst : step t ≤ 1 := (step_le_log_two ht1).trans log_two_lt_one.le
      rw [ih (!i) t (y - step t) hdom' (by push_cast at hy; linarith), mul_zero]
    rw [setLIntegral_congr_fun (measurableSet_tabDom i s) h0, lintegral_zero]

lemma SmoothF0.Thit_eq_zero_of_lt (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) (hy : y < sf.y_lo) :
    Thit sf.f i s y = 0 := by
  cases i
  · unfold Thit; simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    have h0 : ∀ t ∈ Set.Icc (s - 1) 3, kerW t * sf.f true t (y - step t) = 0 := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hnot : y - step t ∉ Set.Icc sf.y_lo sf.y_hi := fun h => by linarith [h.1, step_pos ht0]
      unfold SmoothF0.f; rw [sf.hsupp_y true t (y - step t) hnot, ENNReal.ofReal_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
  · simp [Thit]

lemma SmoothF0.Thit_eq_zero_of_gt (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) (hy : sf.y_hi + 2 < y) :
    Thit sf.f i s y = 0 := by
  cases i
  · unfold Thit; simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    have h0 : ∀ t ∈ Set.Icc (s - 1) 3, kerW t * sf.f true t (y - step t) = 0 := by
      intro t ht
      have ht12 : (1 / 2 : ℝ) ≤ t := by linarith [ht.1]
      have hst : step t ≤ 2 := by
        have h1 : 1 + 1 / t ≤ 3 := by
          have : 1 / t ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          linarith
        exact (Real.log_le_log (by positivity) h1).trans log_three_lt_two.le
      have hnot : y - step t ∉ Set.Icc sf.y_lo sf.y_hi := fun h => by linarith [h.2]
      unfold SmoothF0.f; rw [sf.hsupp_y true t (y - step t) hnot, ENNReal.ofReal_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
  · simp [Thit]

lemma ennreal_tsum_shift (f : ℕ → ℝ≥0∞) (N : ℕ) (h0 : ∀ n < N, f n = 0) :
    (∑' n : ℕ, f n) = ∑' k : ℕ, f (k + N) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  apply le_antisymm
  · refine iSup_le fun m => ?_
    by_cases hm : m ≤ N
    · rw [Finset.sum_eq_zero (fun n hn => h0 n (lt_of_lt_of_le (Finset.mem_range.mp hn) hm))]; exact bot_le
    · push Not at hm
      have hsub : ∑ n ∈ Finset.range m, f n = ∑ k ∈ Finset.range (m - N), f (k + N) := by
        have hmk : m = N + (m - N) := by omega
        conv_lhs => rw [hmk]
        rw [Finset.sum_range_add,
          Finset.sum_eq_zero (fun n hn => h0 n (Finset.mem_range.mp hn)), zero_add]
        exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
      rw [hsub]
      exact le_iSup (fun r => ∑ k ∈ Finset.range r, f (k + N)) (m - N)
  · refine iSup_le fun m => ?_
    have hsub : ∑ k ∈ Finset.range m, f (k + N) = ∑ n ∈ Finset.range (m + N), f n := by
      rw [show m + N = N + m by omega, Finset.sum_range_add,
        Finset.sum_eq_zero (fun n hn => h0 n (Finset.mem_range.mp hn)), zero_add]
      exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
    rw [hsub]
    exact le_iSup (fun r => ∑ n ∈ Finset.range r, f n) (m + N)

/-- Exponential tail bound for `R_tab + H_hit` uniformly in `s`! -/
lemma SmoothF0.R_tab_add_H_hit_le (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) :
    R_tab sf.f i s y + H_hit sf.f i s y ≤
      ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 3)⌋₊) * lyapW i s := by
  set N := ⌊max 0 (y - sf.y_hi - 3)⌋₊
  have htail : ∀ (g0 : Bool → ℝ → ℝ → ℝ≥0∞),
      (∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → g0 i s y ≤ sf.C0 * lyapW i s) →
      (∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → sf.y_hi + 2 < y → g0 i s y = 0) →
      (∑' n : ℕ, (Ttab^[n] g0) i s y) ≤
        ENNReal.ofReal 20 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s := by
    intro g0 hg0 hhi
    have hsplit : (∑' n : ℕ, (Ttab^[n] g0) i s y) =
        ∑' k : ℕ, (Ttab^[k + N] g0) i s y := by
      refine ennreal_tsum_shift (fun n => (Ttab^[n] g0) i s y) N fun n hn => ?_
      apply sf.Ttab_iter_eq_zero_of_gt hhi n i s y hs
      have h1 : (n + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
      have hN : (N : ℝ) ≤ max 0 (y - sf.y_hi - 3) := Nat.floor_le (le_max_left _ _)
      have hpos : 0 < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hmax : max 0 (y - sf.y_hi - 3) = y - sf.y_hi - 3 := by
        rcases le_total 0 (y - sf.y_hi - 3) with h | h
        · exact max_eq_right h
        · rw [max_eq_left h] at hN; linarith
      linarith
    rw [hsplit]
    calc ∑' k : ℕ, (Ttab^[k + N] g0) i s y
        ≤ ∑' k : ℕ, (sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s) * (ENNReal.ofReal (19 / 20)) ^ k := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          calc (Ttab^[k + N] g0) i s y
              ≤ sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (k + N) * lyapW i s :=
                sf.Ttab_iter_le hg0 (k + N) i s y hs
            _ = (sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s) * (ENNReal.ofReal (19 / 20)) ^ k := by
                rw [pow_add]; ring
      _ = (sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s) * ∑' k : ℕ, (ENNReal.ofReal (19 / 20)) ^ k :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal 20 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s := by
          rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
          have h1 : (1 : ℝ) - 19 / 20 = 1 / 20 := by norm_num
          rw [h1, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
          have h20 : ((1 / 20 : ℝ)⁻¹) = 20 := by norm_num
          rw [h20]; ring
  have h1 := htail sf.f sf.f_le_C0_lyapW (fun i s y _ hy => by
    unfold SmoothF0.f; rw [sf.hsupp_y i s y (fun h => by linarith [h.2]), ENNReal.ofReal_zero])
  have h2 := htail (Thit sf.f) sf.Thit_le_C0_lyapW sf.Thit_eq_zero_of_gt
  calc R_tab sf.f i s y + H_hit sf.f i s y
      ≤ ENNReal.ofReal 20 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s +
        ENNReal.ofReal 20 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s := add_le_add h1 h2
    _ = (ENNReal.ofReal 20 + ENNReal.ofReal 20) * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s := by ring
    _ = ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

lemma SmoothF0.H_cyc_eq_zero_of_lt (sf : SmoothF0) {y : ℝ} (hy : y < sf.y_lo) :
    H_cyc sf.f y = 0 := by
  unfold H_cyc
  have h0 : ∀ t ∈ Set.Ici (2 : ℝ),
      kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t)) = 0 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.out]
    have ht32 : (3 / 2 : ℝ) ≤ t := by linarith [ht.out]
    have hy' : y - step t < sf.y_lo := by linarith [step_pos ht0]
    have hR : R_tab sf.f false t (y - step t) = 0 := by
      unfold R_tab; refine ENNReal.tsum_eq_zero.mpr fun n =>
        sf.Ttab_iter_eq_zero_of_lt (fun i s z _ hz => by
          unfold SmoothF0.f; rw [sf.hsupp_y i s z (fun h => by linarith [h.1]), ENNReal.ofReal_zero])
          n false t (y - step t) ht32 hy'
    have hH : H_hit sf.f false t (y - step t) = 0 := by
      unfold H_hit; refine ENNReal.tsum_eq_zero.mpr fun n =>
        sf.Ttab_iter_eq_zero_of_lt sf.Thit_eq_zero_of_lt n false t (y - step t) ht32 hy'
    rw [hR, hH, add_zero, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ici h0, lintegral_zero]

lemma SmoothF0.H_cyc_le (sf : SmoothF0) (y : ℝ) :
    H_cyc sf.f y ≤
      ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) * pairNu0 lyapW := by
  unfold H_cyc pairNu0
  have hc : ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top sf.C0_ne_top)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [← lintegral_const_mul' _ _ hc]
  refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
  have ht32 : (3 / 2 : ℝ) ≤ t := by linarith [ht.out]
  have hst : step t ≤ 1 := (step_le_log_two (by linarith [ht.out])).trans log_two_lt_one.le
  have hNle : ⌊max 0 (y - sf.y_hi - 4)⌋₊ ≤ ⌊max 0 ((y - step t) - sf.y_hi - 3)⌋₊ :=
    Nat.floor_mono (max_le_max_left 0 (by linarith))
  have hpow : (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 ((y - step t) - sf.y_hi - 3)⌋₊) ≤
      (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) :=
    pow_le_pow_of_le_one (bot_le) (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)) hNle
  calc kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t))
      ≤ kerW t * (ENNReal.ofReal 40 * sf.C0 *
          (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 ((y - step t) - sf.y_hi - 3)⌋₊) * lyapW false t) := by
        gcongr; exact sf.R_tab_add_H_hit_le false t (y - step t) ht32
    _ ≤ kerW t * (ENNReal.ofReal 40 * sf.C0 *
          (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) * lyapW false t) := by gcongr
    _ = ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) *
          (kerW t * lyapW false t) := by ring

lemma SmoothF0.H_cyc_ne_top (sf : SmoothF0) (y : ℝ) : H_cyc sf.f y ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (sf.H_cyc_le y) ?_)
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top sf.C0_ne_top.lt_top)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top)
    pairNu0_lyapW_lt_top

/-- Helper for proving continuity of `y ↦ (∫⁻ t in S, F y t).toReal` via dominated convergence. -/
lemma continuous_toReal_setLIntegral {S : Set ℝ} (hS : MeasurableSet S)
    {F : ℝ → ℝ → ℝ≥0∞} {bound : ℝ → ℝ≥0∞}
    (hb_meas : Measurable bound) (hb_int : ∫⁻ t in S, bound t < ∞)
    (hF_meas : ∀ y, Measurable (F y))
    (hF_le : ∀ y t, t ∈ S → F y t ≤ bound t)
    (hF_cont : ∀ t ∈ S, Continuous (fun y => (F y t).toReal)) :
    Continuous (fun y => (∫⁻ t in S, F y t).toReal) := by
  have hb_ae_ne_top : ∀ᵐ t ∂(volume.restrict S), bound t ≠ ∞ :=
    ae_lt_top hb_meas hb_int.ne |>.mono fun _ h => h.ne
  have hb_int_real : Integrable (fun t => (bound t).toReal) (volume.restrict S) :=
    integrable_toReal_of_lintegral_ne_top hb_meas.aemeasurable hb_int.ne
  have hEq : ∀ y, (∫⁻ t in S, F y t).toReal = ∫ t in S, (F y t).toReal := by
    intro y
    have hF_ae_ne_top : ∀ᵐ t ∂(volume.restrict S), F y t ≠ ∞ := by
      filter_upwards [ae_restrict_mem hS, hb_ae_ne_top] with t ht hbt
      exact ne_top_of_le_ne_top hbt (hF_le y t ht)
    have hF_int_real : Integrable (fun t => (F y t).toReal) (volume.restrict S) := by
      refine hb_int_real.mono' ((hF_meas y).ennreal_toReal.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hS, hb_ae_ne_top] with t ht hbt
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono hbt (hF_le y t ht)
    have hof : ∫⁻ t in S, F y t = ENNReal.ofReal (∫ t in S, (F y t).toReal) := by
      rw [ofReal_integral_eq_lintegral_ofReal hF_int_real (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
      refine lintegral_congr_ae ?_
      filter_upwards [hF_ae_ne_top] with t ht
      exact (ENNReal.ofReal_toReal ht).symm
    rw [hof, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  simp_rw [hEq]
  refine MeasureTheory.continuous_of_dominated (bound := fun t => (bound t).toReal)
    (fun y => (hF_meas y).ennreal_toReal.aestronglyMeasurable)
    (fun y => ?_) hb_int_real ?_
  · filter_upwards [ae_restrict_mem hS, hb_ae_ne_top] with t ht hbt
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hbt (hF_le y t ht)
  · filter_upwards [ae_restrict_mem hS] with t ht using hF_cont t ht

/-- Continuity of `y ↦ (H_cyc sf.f y).toReal`. -/
lemma SmoothF0.continuous_H_cyc_toReal (sf : SmoothF0) :
    Continuous (fun y : ℝ => (H_cyc sf.f y).toReal) := by
  have htab_cont : ∀ (g0 : Bool → ℝ → ℝ → ℝ≥0∞),
      (∀ i, Measurable (Function.uncurry (g0 i))) →
      (∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → g0 i s y ≤ sf.C0 * lyapW i s) →
      (∀ i s, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → Continuous (fun y => (g0 i s y).toReal)) →
      ∀ n i s, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) →
        Continuous (fun y => ((Ttab^[n] g0) i s y).toReal) := by
    intro g0 hg0_m hg0_le hg0_c n
    induction n with
    | zero => exact hg0_c
    | succ n ih =>
      intro i s hs
      have hEq : (fun y => ((Ttab^[n + 1] g0) i s y).toReal) =
          fun y => (∫⁻ t in tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t)).toReal := by
        ext y; rw [Function.iterate_succ_apply']; rfl
      rw [hEq]
      have hm_n : ∀ k b, Measurable (Function.uncurry ((Ttab^[k] g0) b)) := by
        intro k; induction k with
        | zero => exact hg0_m
        | succ k ihk => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ttab ihk b
      have hc_ne : sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
        ENNReal.mul_ne_top sf.C0_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      have hb_int : ∫⁻ t in tabDom i s, kerW t * (sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n * lyapW (!i) t) < ∞ := by
        have h1 : (∫⁻ t in tabDom i s, kerW t * (sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n * lyapW (!i) t)) =
            sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n * Ktab lyapW i s := by
          exact Ktab_const_mul hc_ne lyapW i s
        rw [h1]
        have hW_ne : lyapW i s ≠ ∞ := by
          cases i <;> unfold lyapW <;> split_ifs <;> simp
        refine ENNReal.mul_lt_top hc_ne.lt_top ?_
        cases i
        · by_cases hs2 : 2 ≤ s
          · exact lt_of_le_of_lt (Ktab_lyapW_le false s hs2) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW_ne.lt_top)
          · simp only [Bool.false_eq_true, ↓reduceIte] at hs
            have hEqK : Ktab lyapW false s = Ktab lyapW false 2 := by
              unfold Ktab tabDom; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
              rw [max_eq_left (by linarith), max_eq_left (by norm_num)]
            rw [hEqK]
            exact lt_of_le_of_lt (Ktab_lyapW_le false 2 (by norm_num))
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by unfold lyapW; norm_num))
        · exact lt_of_le_of_lt (Ktab_lyapW_le true s hs) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW_ne.lt_top)
      refine continuous_toReal_setLIntegral (measurableSet_tabDom i s)
        (measurable_kerW.mul (measurable_const.mul (measurable_lyapW (!i)))) hb_int
        (fun y => measurable_kerW.mul ((hm_n n (!i)).comp
          (measurable_id.prodMk (measurable_const.sub measurable_step))))
        (fun y t ht => mul_le_mul' le_rfl (by
          apply sf.Ttab_iter_le hg0_le n (!i) t (y - step t)
          cases i
          · simp only [Bool.not_false, ↓reduceIte]
            simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht; exact ht.1
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
            simp only [↓reduceIte] at hs; linarith))
        (fun t ht => by
          have hdom' : if !i then 3 < t else (3 / 2 : ℝ) ≤ t := by
            cases i
            · simp only [Bool.not_false, ↓reduceIte]
              simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht; exact ht.1
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
              simp only [↓reduceIte] at hs; linarith
          have hmul : (fun y => (kerW t * (Ttab^[n] g0) (!i) t (y - step t)).toReal) =
              fun y => (kerW t).toReal * ((Ttab^[n] g0) (!i) t (y - step t)).toReal := by
            ext y; exact ENNReal.toReal_mul
          rw [hmul]
          exact continuous_const.mul ((ih (!i) t hdom').comp (continuous_id.sub continuous_const)))
  -- Continuity of Thit sf.f
  have hThit_cont : ∀ i s, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) →
      Continuous (fun y => (Thit sf.f i s y).toReal) := by
    intro i s hs
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs
      have hEq : (fun y => (Thit sf.f false s y).toReal) =
          fun y => (∫⁻ t in Set.Icc (s - 1) 3, kerW t * sf.f true t (y - step t)).toReal := rfl
      rw [hEq]
      have hb_int : ∫⁻ t in Set.Icc (s - 1) 3, kerW t * ENNReal.ofReal sf.B0 < ∞ := by
        rw [lintegral_mul_const _ measurable_kerW]
        refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
        have hsub : Set.Icc (s - 1) 3 ⊆ Set.Icc (1 / 2 : ℝ) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
        refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
        rw [lintegral_kerW_Icc (by norm_num) (by norm_num)]; exact ENNReal.ofReal_lt_top
      refine continuous_toReal_setLIntegral measurableSet_Icc
        (measurable_kerW.mul measurable_const) hb_int
        (fun y => measurable_kerW.mul ((sf.measurable_f true).comp
          (measurable_id.prodMk (measurable_const.sub measurable_step))))
        (fun y t _ => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (sf.hbound _ _ _)))
        (fun t _ => by
          have hmul : (fun y => (kerW t * sf.f true t (y - step t)).toReal) =
              fun y => (kerW t).toReal * sf.g true t (y - step t) := by
            ext y; rw [ENNReal.toReal_mul]; unfold SmoothF0.f; rw [ENNReal.toReal_ofReal (sf.hnn _ _ _)]
          rw [hmul]
          exact continuous_const.mul ((sf.hcont true).comp
            (continuous_const.prodMk (continuous_id.sub continuous_const))))
    · simp [Thit]; exact continuous_const
  -- Continuity of R_tab + H_hit via Weierstrass M-test (`continuous_tsum`)!
  have hsum_cont : ∀ (g0 : Bool → ℝ → ℝ → ℝ≥0∞),
      (∀ i, Measurable (Function.uncurry (g0 i))) →
      (∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → g0 i s y ≤ sf.C0 * lyapW i s) →
      (∀ i s, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → Continuous (fun y => (g0 i s y).toReal)) →
      ∀ s, (2 : ℝ) ≤ s → Continuous (fun y => (∑' n : ℕ, (Ttab^[n] g0) false s y).toReal) := by
    intro g0 hg0_m hg0_le hg0_c s hs
    have hs32 : (3 / 2 : ℝ) ≤ s := by linarith
    have hW_ne : lyapW false s ≠ ∞ := by unfold lyapW; split_ifs <;> simp
    have htoReal : ∀ y, (∑' n : ℕ, (Ttab^[n] g0) false s y).toReal =
        ∑' n : ℕ, ((Ttab^[n] g0) false s y).toReal := by
      intro y
      refine ENNReal.tsum_toReal_eq fun n => ?_
      refine ne_of_lt (lt_of_le_of_lt (sf.Ttab_iter_le hg0_le n false s y hs32) ?_)
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top sf.C0_ne_top.lt_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top) hW_ne.lt_top
    simp_rw [htoReal]
    refine continuous_tsum (u := fun n => (sf.C0.toReal * (lyapW false s).toReal) * (19 / 20 : ℝ) ^ n)
      (fun n => htab_cont g0 hg0_m hg0_le hg0_c n false s hs32)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      (fun n y => ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hfin : sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n * lyapW false s ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top sf.C0_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hW_ne
    have hle := ENNReal.toReal_mono hfin (sf.Ttab_iter_le hg0_le n false s y hs32)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)] at hle
    linarith
  have hR_cont : ∀ t ∈ Set.Ici (2 : ℝ), Continuous (fun y => (R_tab sf.f false t y).toReal) :=
    fun t ht => hsum_cont sf.f sf.measurable_f sf.f_le_C0_lyapW (fun i s _ => by
      have : (fun y => (sf.f i s y).toReal) = fun y => sf.g i s y := by
        ext y; exact ENNReal.toReal_ofReal (sf.hnn _ _ _)
      rw [this]
      exact (sf.hcont i).comp (continuous_const.prodMk continuous_id)) t ht
  have hH_cont : ∀ t ∈ Set.Ici (2 : ℝ), Continuous (fun y => (H_hit sf.f false t y).toReal) :=
    fun t ht => hsum_cont (Thit sf.f) (measurable_Thit sf.measurable_f) sf.Thit_le_C0_lyapW hThit_cont t ht
  -- Finally integrate over t ∈ Ici 2!
  unfold H_cyc
  have hb_int : ∫⁻ t in Set.Ici (2 : ℝ), kerW t * (ENNReal.ofReal 40 * sf.C0 * lyapW false t) < ∞ := by
    have hc : ENNReal.ofReal 40 * sf.C0 ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top sf.C0_ne_top
    have h1 : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * (ENNReal.ofReal 40 * sf.C0 * lyapW false t)) =
        ENNReal.ofReal 40 * sf.C0 * pairNu0 lyapW := by
      unfold pairNu0
      rw [← lintegral_const_mul' _ _ hc]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => by ring
    rw [h1]
    exact ENNReal.mul_lt_top hc.lt_top pairNu0_lyapW_lt_top
  have hm_tab : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] sf.f) i)) := by
    intro n; induction n with
    | zero => exact sf.measurable_f
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  have hm_hit : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] (Thit sf.f)) i)) := by
    intro n; induction n with
    | zero => exact measurable_Thit sf.measurable_f
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  have hm_R : Measurable (Function.uncurry (R_tab sf.f false)) := Measurable.tsum fun n => hm_tab n false
  have hm_H : Measurable (Function.uncurry (H_hit sf.f false)) := Measurable.tsum fun n => hm_hit n false
  refine continuous_toReal_setLIntegral measurableSet_Ici
    (measurable_kerW.mul (measurable_const.mul (measurable_lyapW false))) hb_int
    (fun y => measurable_kerW.mul (((hm_R.comp (measurable_id.prodMk (measurable_const.sub measurable_step))).add
      (hm_H.comp (measurable_id.prodMk (measurable_const.sub measurable_step))))))
    (fun y t ht => mul_le_mul' le_rfl (by
      have ht32 : (3 / 2 : ℝ) ≤ t := by linarith [ht.out]
      have h1 := sf.R_tab_add_H_hit_le false t (y - step t) ht32
      have hpow : (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - step t - sf.y_hi - 3)⌋₊) ≤ 1 :=
        pow_le_one₀ bot_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
      calc R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t)
          ≤ ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - step t - sf.y_hi - 3)⌋₊) * lyapW false t := h1
        _ ≤ ENNReal.ofReal 40 * sf.C0 * 1 * lyapW false t := by gcongr
        _ = ENNReal.ofReal 40 * sf.C0 * lyapW false t := by rw [mul_one]))
    (fun t ht => by
      have ht32 : (3 / 2 : ℝ) ≤ t := by linarith [ht.out]
      have hW_ne : lyapW false t ≠ ∞ := by unfold lyapW; split_ifs <;> simp
      have hfinR : ∀ z, R_tab sf.f false t z ≠ ∞ := fun z => ne_of_lt (lt_of_le_of_lt
        (le_trans le_self_add (sf.R_tab_add_H_hit_le false t z ht32))
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top sf.C0_ne_top.lt_top)
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top) hW_ne.lt_top))
      have hfinH : ∀ z, H_hit sf.f false t z ≠ ∞ := fun z => ne_of_lt (lt_of_le_of_lt
        (le_trans le_add_self (sf.R_tab_add_H_hit_le false t z ht32))
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top sf.C0_ne_top.lt_top)
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top) hW_ne.lt_top))
      have hEq : (fun y => (kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t))).toReal) =
          fun y => (kerW t).toReal * ((R_tab sf.f false t (y - step t)).toReal + (H_hit sf.f false t (y - step t)).toReal) := by
        ext y; rw [ENNReal.toReal_mul, ENNReal.toReal_add (hfinR _) (hfinH _)]
      rw [hEq]
      exact continuous_const.mul
        (((hR_cont t ht).comp (continuous_id.sub continuous_const)).add
         ((hH_cont t ht).comp (continuous_id.sub continuous_const))))

/-- Direct Riemann Integrability (`∑' k : ℤ, ⨆ x ∈ [k, k+1], ‖(H_cyc sf.f x).toReal‖ₑ ≠ ∞`). -/
lemma SmoothF0.H_cyc_dri (sf : SmoothF0) :
    (∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖(H_cyc sf.f x).toReal‖ₑ) ≠ ∞ := by
  let M_const : ℝ≥0∞ := ENNReal.ofReal 40 * sf.C0 * pairNu0 lyapW
  have hM_lt : M_const < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top sf.C0_ne_top.lt_top) pairNu0_lyapW_lt_top
  let k0 : ℤ := ⌊sf.y_lo⌋ - 2
  let k1 : ℤ := ⌈sf.y_hi + 4⌉
  have hterm : ∀ k : ℤ,
      (⨆ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖(H_cyc sf.f x).toReal‖ₑ) ≤
        if k < k0 then 0
        else if k ≤ k1 then M_const
        else M_const * (ENNReal.ofReal (19 / 20)) ^ (k - k1).toNat := by
    intro k
    refine iSup_le fun x => iSup_le fun hx => ?_
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (sf.H_cyc_ne_top x)]
    split_ifs with hlt hle
    · have hx_lt : x < sf.y_lo := by
        have h1 : (k : ℝ) + 1 ≤ (⌊sf.y_lo⌋ : ℝ) - 1 := by
          exact_mod_cast (show k + 1 ≤ ⌊sf.y_lo⌋ - 1 by omega)
        have h2 : (⌊sf.y_lo⌋ : ℝ) ≤ sf.y_lo := Int.floor_le sf.y_lo
        linarith [hx.2]
      rw [sf.H_cyc_eq_zero_of_lt hx_lt]
    · calc H_cyc sf.f x
          ≤ ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (x - sf.y_hi - 4)⌋₊) * pairNu0 lyapW :=
            sf.H_cyc_le x
        _ ≤ ENNReal.ofReal 40 * sf.C0 * 1 * pairNu0 lyapW := by
            gcongr
            exact pow_le_one₀ bot_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
        _ = M_const := by simp [M_const]
    · push Not at hle
      have hN : (k - k1).toNat ≤ ⌊max 0 (x - sf.y_hi - 4)⌋₊ := by
        rw [Nat.le_floor_iff (le_max_left _ _)]
        refine le_trans ?_ (le_max_right 0 _)
        have hk1 : sf.y_hi + 4 ≤ (k1 : ℝ) := Int.le_ceil _
        have hdiff : ((k - k1).toNat : ℝ) = (k : ℝ) - (k1 : ℝ) := by
          have hnn : (0 : ℤ) ≤ k - k1 := by omega
          have := Int.toNat_of_nonneg hnn
          exact_mod_cast (by omega : ((k - k1).toNat : ℤ) = k - k1)
        linarith [hx.1]
      have h19 : ENNReal.ofReal (19 / 20) ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      calc H_cyc sf.f x
          ≤ ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (x - sf.y_hi - 4)⌋₊) * pairNu0 lyapW :=
            sf.H_cyc_le x
        _ ≤ ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (k - k1).toNat * pairNu0 lyapW :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_of_le_one bot_le h19 hN)) le_rfl
        _ = M_const * (ENNReal.ofReal (19 / 20)) ^ (k - k1).toNat := by simp only [M_const]; ring
  refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_)
  let Fset : Finset ℤ := Finset.Icc k0 k1
  have hsplit : (∑' k : ℤ, if k < k0 then (0 : ℝ≥0∞) else if k ≤ k1 then M_const
      else M_const * (ENNReal.ofReal (19 / 20)) ^ (k - k1).toNat) ≤
      (∑' k : ℤ, if k ∈ Fset then M_const else 0) +
      (∑' k : ℤ, if k1 < k then M_const * (ENNReal.ofReal (19 / 20)) ^ (k - k1).toNat else 0) := by
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun k => ?_
    by_cases h1 : k < k0
    · simp [h1]
    · by_cases h2 : k ≤ k1
      · have hmem : k ∈ Fset := Finset.mem_Icc.mpr ⟨not_lt.mp h1, h2⟩
        simp [h1, h2, hmem, not_lt.mpr h2]
      · have hgt : k1 < k := lt_of_not_ge h2
        have hnot : k ∉ Fset := fun hm => h2 (Finset.mem_Icc.mp hm).2
        simp [h1, h2, hgt, hnot]
  refine lt_of_le_of_lt hsplit (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · rw [tsum_eq_sum (s := Fset) (fun k hk => by simp [hk])]
    exact ENNReal.sum_lt_top.mpr fun k hk => by simp [hk, hM_lt]
  · let e : ℕ ↪ ℤ := ⟨fun n => k1 + 1 + (n : ℤ), fun a b hab => by dsimp only at hab; omega⟩
    have hle_nat : (∑' k : ℤ, if k1 < k then M_const * (ENNReal.ofReal (19 / 20)) ^ (k - k1).toNat else 0) ≤
        ∑' n : ℕ, M_const * (ENNReal.ofReal (19 / 20)) ^ (n + 1) := by
      have heq : (∑' n : ℕ, M_const * (ENNReal.ofReal (19 / 20)) ^ (n + 1)) =
          ∑' k : ℤ, if k1 < k then M_const * (ENNReal.ofReal (19 / 20)) ^ (k - k1).toNat else 0 := by
        symm
        refine tsum_eq_tsum_of_ne_zero_bij (fun ⟨n, _⟩ => e n) ?_ ?_ ?_
        · rintro ⟨a, _⟩ ⟨b, _⟩ hab; ext; exact e.injective hab
        · intro k hk
          simp only [Function.mem_support, ne_eq] at hk
          have hgt : k1 < k := by by_contra h; simp [h] at hk
          refine ⟨⟨(k - k1 - 1).toNat, ?_⟩, ?_⟩
          · simp only [Function.mem_support, ne_eq]
            have hEqk : (k - k1 - 1).toNat + 1 = (k - k1).toNat := by omega
            rw [if_pos hgt] at hk
            rwa [hEqk]
          · change k1 + 1 + ((k - k1 - 1).toNat : ℤ) = k; omega
        · rintro ⟨n, _⟩
          have hgt : k1 < e n := by change k1 < k1 + 1 + (n : ℤ); omega
          have hsub : (e n - k1).toNat = n + 1 := by change (k1 + 1 + (n : ℤ) - k1).toNat = n + 1; omega
          simp [hgt, hsub]
      rw [heq]
    refine lt_of_le_of_lt hle_nat ?_
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top hM_lt ?_
    calc ∑' n : ℕ, (ENNReal.ofReal (19 / 20)) ^ (n + 1)
        ≤ ∑' n : ℕ, (ENNReal.ofReal (19 / 20)) ^ n :=
          ENNReal.tsum_le_tsum fun n => pow_le_pow_of_le_one bot_le
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)) (Nat.le_succ n)
      _ < ∞ := by
          rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
          have h1 : (1 : ℝ) - 19 / 20 = 1 / 20 := by norm_num
          rw [h1, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
          exact ENNReal.ofReal_lt_top

/-- Exact `lintegral` of `H_cyc sf.f` over `ℝ`: equals `(3 / 4) * pairPsi (fun i s => ∫⁻ y, sf.f i s y)`. -/
lemma SmoothF0.lintegral_H_cyc (sf : SmoothF0) :
    (∫⁻ y, H_cyc sf.f y) = ENNReal.ofReal (3 / 4) * pairPsi (fun i s => ∫⁻ y, sf.f i s y) := by
  have hm_tab : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] sf.f) i)) := by
    intro n; induction n with
    | zero => exact sf.measurable_f
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  have hm_hit : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] (Thit sf.f)) i)) := by
    intro n; induction n with
    | zero => exact measurable_Thit sf.measurable_f
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  -- Step 1: ∫⁻ y, (Ttab^[n] g0) i s y = (Ktab^[n] (fun b t => ∫⁻ y, g0 b t y)) i s
  have hTtab_int : ∀ (g0 : Bool → ℝ → ℝ → ℝ≥0∞), (∀ i, Measurable (Function.uncurry (g0 i))) →
      ∀ n i s, (∫⁻ y, (Ttab^[n] g0) i s y) = (Ktab^[n] (fun b t => ∫⁻ y, g0 b t y)) i s := by
    intro g0 hg0 n
    have hm_n : ∀ k b, Measurable (Function.uncurry ((Ttab^[k] g0) b)) := by
      intro k; induction k with
      | zero => exact hg0
      | succ k ihk => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ttab ihk b
    induction n with
    | zero => intro i s; rfl
    | succ n ih =>
      intro i s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change (∫⁻ y, ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t)) =
        ∫⁻ t in tabDom i s, kerW t * (Ktab^[n] (fun b t => ∫⁻ y, g0 b t y)) (!i) t
      have hmeas2 : Measurable (Function.uncurry fun y t : ℝ => kerW t * (Ttab^[n] g0) (!i) t (y - step t)) :=
        (measurable_kerW.comp measurable_snd).mul
          ((hm_n n (!i)).comp (measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))))
      rw [lintegral_lintegral_swap hmeas2.aemeasurable]
      refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
      rw [lintegral_const_mul' _ _ (kerW_ne_top t), lintegral_sub_right_eq_self (f := (Ttab^[n] g0) (!i) t) (step t), ih]
  -- Step 2: ∫⁻ y, Thit sf.f i s y = Khit (fun b t => ∫⁻ y, sf.f b t y) i s
  have hThit_int : ∀ i s, (∫⁻ y, Thit sf.f i s y) = Khit (fun b t => ∫⁻ y, sf.f b t y) i s := by
    intro i s
    cases i
    · unfold Thit Khit; simp only [Bool.false_eq_true, ↓reduceIte]
      have hmeas2 : Measurable (Function.uncurry fun y t : ℝ => kerW t * sf.f true t (y - step t)) :=
        (measurable_kerW.comp measurable_snd).mul
          ((sf.measurable_f true).comp (measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))))
      rw [lintegral_lintegral_swap hmeas2.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [lintegral_const_mul' _ _ (kerW_ne_top t), lintegral_sub_right_eq_self (f := sf.f true t) (step t)]
    · simp [Thit, Khit]
  -- Step 3: Swap ∫⁻ y and H_cyc
  have hm_R : Measurable (Function.uncurry (R_tab sf.f false)) := Measurable.tsum fun n => hm_tab n false
  have hm_H : Measurable (Function.uncurry (H_hit sf.f false)) := Measurable.tsum fun n => hm_hit n false
  have hmeas_cyc : Measurable (Function.uncurry fun y t : ℝ =>
      kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t))) :=
    (measurable_kerW.comp measurable_snd).mul
      (((hm_R.comp (measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd)))).add
        (hm_H.comp (measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))))))
  unfold H_cyc
  rw [lintegral_lintegral_swap hmeas_cyc.aemeasurable]
  have hslice : ∀ t ∈ Set.Ici (2 : ℝ),
      (∫⁻ y, kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t))) =
        kerW t * (∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t) +
        kerW t * (∑' n, (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t) := by
    intro t _
    rw [lintegral_const_mul' _ _ (kerW_ne_top t)]
    rw [lintegral_add_left (f := fun y => R_tab sf.f false t (y - step t))
      (hm_R.comp (measurable_const.prodMk (measurable_id.sub measurable_const)))]
    rw [lintegral_sub_right_eq_self (f := R_tab sf.f false t) (step t),
      lintegral_sub_right_eq_self (f := H_hit sf.f false t) (step t), mul_add]
    congr 2
    · unfold R_tab
      rw [lintegral_tsum (f := fun n y => (Ttab^[n] sf.f) false t y)
        (fun n => ((hm_tab n false).comp (measurable_const.prodMk measurable_id)).aemeasurable)]
      exact tsum_congr fun n => hTtab_int sf.f sf.measurable_f n false t
    · unfold H_hit
      rw [lintegral_tsum (f := fun n y => (Ttab^[n] (Thit sf.f)) false t y)
        (fun n => ((hm_hit n false).comp (measurable_const.prodMk measurable_id)).aemeasurable)]
      refine tsum_congr fun n => ?_
      rw [hTtab_int (Thit sf.f) (measurable_Thit sf.measurable_f) n false t]
      have hfn : (fun b s => ∫⁻ y, Thit sf.f b s y) = Khit (fun b s => ∫⁻ y, sf.f b s y) := by
        ext b s; exact hThit_int b s
      rw [hfn]
  rw [setLIntegral_congr_fun measurableSet_Ici hslice]
  have hm_int_f : ∀ i, Measurable (fun s => ∫⁻ y, sf.f i s y) := fun i =>
    Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ)) (sf.measurable_f i)
  have hm_Khit_f : ∀ i, Measurable (Khit (fun b s => ∫⁻ y, sf.f b s y) i) := fun i => by
    have : Khit (fun b s => ∫⁻ y, sf.f b s y) i = fun s => ∫⁻ y, Thit sf.f i s y := by
      ext s; exact (hThit_int i s).symm
    rw [this]
    exact Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ)) (measurable_Thit sf.measurable_f i)
  have hmi1 : ∀ n b, Measurable ((Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) b) := by
    intro n; induction n with
    | zero => exact hm_int_f
    | succ n ih => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ktab ih b
  have hmi2 : ∀ n b, Measurable ((Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) b) := by
    intro n; induction n with
    | zero => exact hm_Khit_f
    | succ n ih => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ktab ih b
  rw [lintegral_add_left (f := fun t => kerW t * ∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t)
    (measurable_kerW.mul (Measurable.tsum fun n => hmi1 n false))]
  have hdom_f : ∀ i s, (if i then 3 < s else 2 ≤ s) →
      (∫⁻ y, sf.f i s y) ≤ (ENNReal.ofReal (sf.y_hi - sf.y_lo) * sf.C0) * lyapW i s := by
    intro i s hs
    have hhs : if i then 3 < s else (3 / 2 : ℝ) ≤ s := by
      cases i
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢; linarith
      · exact hs
    calc ∫⁻ y, sf.f i s y
        = ∫⁻ y in Set.Icc sf.y_lo sf.y_hi, sf.f i s y := by
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ Set.Icc sf.y_lo sf.y_hi
          · rw [Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy]; unfold SmoothF0.f; rw [sf.hsupp_y i s y hy, ENNReal.ofReal_zero]
      _ ≤ ∫⁻ _ in Set.Icc sf.y_lo sf.y_hi, sf.C0 * lyapW i s :=
          setLIntegral_mono' measurableSet_Icc fun y _ => sf.f_le_C0_lyapW i s y hhs
      _ = (ENNReal.ofReal (sf.y_hi - sf.y_lo) * sf.C0) * lyapW i s := by
          rw [setLIntegral_const, Real.volume_Icc]; ring
  have hdom_hit : ∀ i s, (if i then 3 < s else 2 ≤ s) →
      Khit (fun b s => ∫⁻ y, sf.f b s y) i s ≤
        (ENNReal.ofReal (sf.y_hi - sf.y_lo + 2) * sf.C0) * lyapW i s := by
    intro i s hs
    have hhs : if i then 3 < s else (3 / 2 : ℝ) ≤ s := by
      cases i
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢; linarith
      · exact hs
    rw [← hThit_int i s]
    calc ∫⁻ y, Thit sf.f i s y
        = ∫⁻ y in Set.Icc sf.y_lo (sf.y_hi + 2), Thit sf.f i s y := by
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ Set.Icc sf.y_lo (sf.y_hi + 2)
          · rw [Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy]
            simp only [Set.mem_Icc, not_and_or, not_le] at hy
            rcases hy with h | h
            · exact sf.Thit_eq_zero_of_lt i s y hhs h
            · exact sf.Thit_eq_zero_of_gt i s y hhs h
      _ ≤ ∫⁻ _ in Set.Icc sf.y_lo (sf.y_hi + 2), sf.C0 * lyapW i s :=
          setLIntegral_mono' measurableSet_Icc fun y _ => sf.Thit_le_C0_lyapW i s y hhs
      _ = (ENNReal.ofReal (sf.y_hi - sf.y_lo + 2) * sf.C0) * lyapW i s := by
          rw [setLIntegral_const, Real.volume_Icc]
          have hsub : sf.y_hi + 2 - sf.y_lo = sf.y_hi - sf.y_lo + 2 := by ring
          rw [hsub]; ring
  have h1 : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t) =
      ENNReal.ofReal (3 / 4) * pairPsiOut (fun i s => ∫⁻ y, sf.f i s y) := by
    have hswap : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t) =
        ∑' n, pairNu0 (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) := by
      have hmul : ∀ t, kerW t * ∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t =
          ∑' n, kerW t * (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t := fun t =>
        ENNReal.tsum_mul_left.symm
      simp_rw [hmul]
      exact lintegral_tsum (f := fun n t => kerW t * (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t)
        (fun n => (measurable_kerW.mul (hmi1 n false)).aemeasurable)
    rw [hswap]
    exact tsum_pairNu0_Ktab hm_int_f (ENNReal.mul_ne_top ENNReal.ofReal_ne_top sf.C0_ne_top) hdom_f
  have h2 : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∑' n, (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t) =
      ENNReal.ofReal (3 / 4) * pairPsiIn (fun i s => ∫⁻ y, sf.f i s y) := by
    have hswap : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∑' n, (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t) =
        ∑' n, pairNu0 (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) := by
      have hmul : ∀ t, kerW t * ∑' n, (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t =
          ∑' n, kerW t * (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t := fun t =>
        ENNReal.tsum_mul_left.symm
      simp_rw [hmul]
      exact lintegral_tsum (f := fun n t => kerW t * (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t)
        (fun n => (measurable_kerW.mul (hmi2 n false)).aemeasurable)
    rw [hswap, tsum_pairNu0_Ktab hm_Khit_f (ENNReal.mul_ne_top ENNReal.ofReal_ne_top sf.C0_ne_top) hdom_hit,
      pairPsiOut_Khit (hm_int_f true)]
  rw [h1, h2, ← mul_add, ← pairPsi_eq_add]

/-- For `s ≤ 4` and `n ≥ 1`, `hitMeas (n + 1) false s = hitMeas (n + 1) false 2` identically! -/
lemma hitMeas_succ_false_eq_two (n : ℕ) {s : ℝ} (hs : s ≤ 4) :
    hitMeas (n + 1) false s = hitMeas (n + 1) false 2 := by
  ext E hE
  rw [hitMeas_apply _ _ _ hE, hitMeas_apply _ _ _ hE]
  change ∫⁻ t in tabDom false s, kerW t * hitFun n true t ((fun x => x + step t) ⁻¹' E) =
    ∫⁻ t in tabDom false 2, kerW t * hitFun n true t ((fun x => x + step t) ⁻¹' E)
  unfold tabDom
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [max_eq_left (by linarith), max_eq_left (by norm_num)]

/-- The main smooth limit theorem: given the Key Renewal Theorem `hRen`, for any `sf : SmoothF0`,
    `F_total sf.f false (s z) (y z)` converges to `u(false, 2) * (3 / 4) * pairPsi(∫ sf.f) / E_X`! -/
lemma SmoothF0.tendsto_F_total
    (hRen : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
      P 0 = Measure.dirac 0 → (∀ n, P (n + 1) = (P n).conv μ) →
      (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k * r} ≠ 1) →
      MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂μ) < 1 →
      ((∀ H : ℝ → ℝ, Continuous H →
        (∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1), ‖H x‖ₑ) ≠ ∞ →
        Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y - s) ∂P n)
          atTop (𝓝 ((∫ x, H x) / (∫ x, x ∂μ)))) ∧
       ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y + ell)) ≤ ENNReal.ofReal C))
    (sf : SmoothF0) (s y : ℝ → ℝ) (hy : Tendsto y atTop atTop) (hs : Tendsto s atTop (𝓝 2)) :
    Tendsto (fun z => F_total sf.f false (s z) (y z)) atTop
      (𝓝 (hitTotal false 2 Set.univ *
        ENNReal.ofReal ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal / (∫ x, x ∂muRen)))) := by
  let P : ℕ → Measure ℝ := Nat.rec (Measure.dirac 0) (fun _ Q => Q.conv muRen)
  have hP0 : P 0 = Measure.dirac 0 := rfl
  have hPsucc : ∀ n, P (n + 1) = (P n).conv muRen := fun _ => rfl
  have hRen_app := hRen muRen P hP0 hPsucc muRen_non_lattice memLp_id_two_muRen
    integral_muRen_pos lintegral_exp_neg_muRen_lt_one
  rcases hRen_app with ⟨hKRT, hUnif⟩
  obtain ⟨hGS, hF_decomp⟩ := F_total_renewal_eq P hP0 hPsucc sf.measurable_f
  let H_real : ℝ → ℝ := fun x => (H_cyc sf.f x).toReal
  -- Step 1: Uniform bound on G_tot sf.f y using hUnif 1 and DRI!
  obtain ⟨C1, hC1⟩ := hUnif 1
  let D_sum : ℝ≥0∞ := ∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real x‖ₑ
  have hD_fin : D_sum ≠ ∞ := sf.H_cyc_dri
  let C_G : ℝ≥0∞ := ENNReal.ofReal C1 * D_sum
  have hCG_ne : C_G ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_fin
  have hG_le_CG : ∀ w : ℝ, G_tot sf.f w ≤ C_G := by
    intro w
    rw [hGS w]
    unfold S_ren
    rw [← lintegral_sum_measure]
    -- Cover ℝ by ⋃ k : ℤ, Set.Icc (w - (k + 1)) (w - k)
    have hcov : (Set.univ : Set ℝ) ⊆ ⋃ k : ℤ, Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)) := by
      intro x _
      refine Set.mem_iUnion.mpr ⟨⌊w - x⌋, ?_⟩
      have h1 : (⌊w - x⌋ : ℝ) ≤ w - x := Int.floor_le (w - x)
      have h2 : w - x < (⌊w - x⌋ : ℝ) + 1 := Int.lt_floor_add_one (w - x)
      exact ⟨by linarith, by linarith⟩
    calc ∫⁻ x, H_cyc sf.f (w - x) ∂(Measure.sum P)
        = ∫⁻ x in Set.univ, H_cyc sf.f (w - x) ∂(Measure.sum P) := by rw [Measure.restrict_univ]
      _ ≤ ∫⁻ x in ⋃ k : ℤ, Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)), H_cyc sf.f (w - x) ∂(Measure.sum P) :=
          lintegral_mono_set hcov
      _ ≤ ∑' k : ℤ, ∫⁻ x in Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)), H_cyc sf.f (w - x) ∂(Measure.sum P) :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℤ, (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) * ENNReal.ofReal C1 := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          calc ∫⁻ x in Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)), H_cyc sf.f (w - x) ∂(Measure.sum P)
              ≤ ∫⁻ _ in Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)),
                  (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) ∂(Measure.sum P) := by
                refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
                have hmem : w - x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
                have hEqH : H_cyc sf.f (w - x) = ‖H_real (w - x)‖ₑ := by
                  simp only [H_real, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (sf.H_cyc_ne_top _)]
                rw [hEqH]
                exact le_iSup₂_of_le (w - x) hmem le_rfl
            _ = (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) *
                  Measure.sum P (Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ))) :=
                setLIntegral_const _ _
            _ ≤ (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) * ENNReal.ofReal C1 := by
                gcongr
                have hEqI : Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)) =
                    Set.Icc (w - ((k : ℝ) + 1)) ((w - ((k : ℝ) + 1)) + 1) := by congr 1; ring
                rw [hEqI]
                exact hC1 (w - ((k : ℝ) + 1))
      _ = C_G := by rw [ENNReal.tsum_mul_right, mul_comm]
  -- Step 2: Limit of G_tot sf.f w as w → ∞ using hKRT!
  have hG_lim : Tendsto (fun w : ℝ => G_tot sf.f w) atTop
      (𝓝 (ENNReal.ofReal ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal / (∫ x, x ∂muRen)))) := by
    have hKRT_sf := hKRT H_real sf.continuous_H_cyc_toReal sf.H_cyc_dri
    -- Show G_tot sf.f w = ENNReal.ofReal (∑' n, ∫ x, H_real (w - x) ∂(P n))
    have hEqG : ∀ w : ℝ, G_tot sf.f w = ENNReal.ofReal (∑' n : ℕ, ∫ x, H_real (w - x) ∂(P n)) := by
      intro w
      rw [hGS w]
      unfold S_ren
      have hterm : ∀ n : ℕ, ∫⁻ x, H_cyc sf.f (w - x) ∂(P n) = ENNReal.ofReal (∫ x, H_real (w - x) ∂(P n)) := by
        intro n
        have : IsProbabilityMeasure (P n) := isProbabilityMeasure_P P hP0 hPsucc n
        have hint : Integrable (fun x => H_real (w - x)) (P n) := by
          refine integrable_toReal_of_lintegral_ne_top
            ((measurable_H_cyc sf.measurable_f).comp (measurable_const_sub w)).aemeasurable ?_
          have hfin : ENNReal.ofReal 40 * sf.C0 * pairNu0 lyapW ≠ ∞ :=
            ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top sf.C0_ne_top) pairNu0_lyapW_lt_top.ne
          refine ne_of_lt (lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hfin))
          calc ∫⁻ x, H_cyc sf.f (w - x) ∂(P n)
              ≤ ∫⁻ _, ENNReal.ofReal 40 * sf.C0 * pairNu0 lyapW ∂(P n) := by
                refine lintegral_mono fun x => ?_
                calc H_cyc sf.f (w - x)
                    ≤ ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 ((w - x) - sf.y_hi - 4)⌋₊) * pairNu0 lyapW :=
                      sf.H_cyc_le (w - x)
                  _ ≤ ENNReal.ofReal 40 * sf.C0 * 1 * pairNu0 lyapW := by
                      gcongr
                      exact pow_le_one₀ bot_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
                  _ = ENNReal.ofReal 40 * sf.C0 * pairNu0 lyapW := by rw [mul_one]
            _ = ENNReal.ofReal 40 * sf.C0 * pairNu0 lyapW := by rw [lintegral_const, measure_univ, mul_one]
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
        refine lintegral_congr fun x => (ENNReal.ofReal_toReal (sf.H_cyc_ne_top _)).symm
      have hsumm : Summable (fun n : ℕ => ∫ x, H_real (w - x) ∂(P n)) := by
        refine ENNReal.summable_toReal (f := fun n => ∫⁻ x, H_cyc sf.f (w - x) ∂(P n)) ?_ |>.congr fun n => ?_
        · change S_ren P sf.f w ≠ ∞
          rw [← hGS w]; exact ne_top_of_le_ne_top hCG_ne (hG_le_CG w)
        · rw [hterm n, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => ENNReal.toReal_nonneg) hsumm]
      exact tsum_congr hterm
    -- Show ∫ x, H_real x = (3 / 4) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal
    have hIntH : ∫ x, H_real x = (3 / 4 : ℝ) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal := by
      have hfin_int : ∫⁻ x, H_cyc sf.f x < ∞ := by
        -- From sf.H_cyc_dri: ∫⁻ x, H_cyc sf.f x ≤ D_sum < ∞!
        have hcov : (Set.univ : Set ℝ) ⊆ ⋃ k : ℤ, Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
          intro x _; exact Set.mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
        calc ∫⁻ x, H_cyc sf.f x
            = ∫⁻ x in Set.univ, H_cyc sf.f x := by rw [Measure.restrict_univ]
          _ ≤ ∫⁻ x in ⋃ k : ℤ, Set.Icc (k : ℝ) ((k : ℝ) + 1), H_cyc sf.f x := lintegral_mono_set hcov
          _ ≤ ∑' k : ℤ, ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), H_cyc sf.f x := lintegral_iUnion_le _ _
          _ ≤ D_sum := by
              refine ENNReal.tsum_le_tsum fun k => ?_
              calc ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), H_cyc sf.f x
                  ≤ ∫⁻ _ in Set.Icc (k : ℝ) ((k : ℝ) + 1),
                      (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) := by
                    refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
                    have hEqH : H_cyc sf.f x = ‖H_real x‖ₑ := by
                      simp only [H_real, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
                        ENNReal.ofReal_toReal (sf.H_cyc_ne_top _)]
                    rw [hEqH]; exact le_iSup₂_of_le x hx le_rfl
                _ = (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) * volume (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
                    setLIntegral_const _ _
                _ = ⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ := by
                    rw [Real.volume_Icc]; norm_num
          _ < ∞ := hD_fin.lt_top
      have hH_int : Integrable H_real volume :=
        integrable_toReal_of_lintegral_ne_top (measurable_H_cyc sf.measurable_f).aemeasurable hfin_int.ne
      have hof := ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
      have hEq1 : (∫⁻ x, ENNReal.ofReal (H_real x)) = ∫⁻ x, H_cyc sf.f x :=
        lintegral_congr fun x => ENNReal.ofReal_toReal (sf.H_cyc_ne_top x)
      rw [hEq1, sf.lintegral_H_cyc] at hof
      have hpsi_ne : pairPsi (fun i t => ∫⁻ u, sf.f i t u) ≠ ∞ := by
        intro hinf; rw [hinf, ENNReal.mul_top (by norm_num)] at hof
        exact ENNReal.ofReal_ne_top hof
      have hto := congrArg ENNReal.toReal hof
      rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hto
      exact hto
    simp_rw [hEqG]
    rw [← hIntH]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hKRT_sf
  -- Step 3: Dominated convergence on the fixed finite measure `hitTotal false 2`!
  let L_lim : ℝ≥0∞ :=
    ENNReal.ofReal ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal / (∫ x, x ∂muRen))
  have hMain_lim : Tendsto (fun z => ∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) atTop
      (𝓝 (hitTotal false 2 Set.univ * L_lim)) := by
    have hbound_int : (∫⁻ _ : ℝ, C_G ∂(hitTotal false 2)) ≠ ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top hCG_ne hitTotal_false_two_ne_top
    have hmeas_G : ∀ z, Measurable (fun x => G_tot sf.f (y z - x)) := fun z => by
      have hEq : (fun x => G_tot sf.f (y z - x)) = fun x => S_ren P sf.f (y z - x) := by
        ext x; exact hGS (y z - x)
      rw [hEq]
      exact (measurable_S_ren P hP0 hPsucc sf.measurable_f).comp (measurable_const_sub (y z))
    refine Filter.tendsto_of_seq_tendsto fun u hu => ?_
    have hconv := MeasureTheory.tendsto_lintegral_of_dominated_convergence
      (μ := hitTotal false 2) (F := fun n x => G_tot sf.f (y (u n) - x)) (f := fun _ => L_lim)
      (bound := fun _ => C_G)
      (fun n => hmeas_G (u n)) (fun n => ae_of_all _ fun x => hG_le_CG (y (u n) - x)) hbound_int
      (ae_of_all _ fun x => hG_lim.comp (by
        simpa [sub_eq_add_neg] using Filter.Tendsto.atTop_add (hy.comp hu) tendsto_const_nhds))
    simpa [Function.comp_def, lintegral_const, mul_comm] using hconv
  -- Step 4: Bound |F_total sf.f false (s z) (y z) - ∫ G ∂(hitTotal false 2)| by R_tab + H_hit + 10 * C_G * |s z - 2| → 0!
  have hErr_zero : Tendsto (fun z =>
      (R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)) +
      ENNReal.ofReal (10 * |s z - 2|) * C_G) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z => R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)) atTop (𝓝 0) := by
      have hub : Tendsto (fun z => ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y z - sf.y_hi - 3)⌋₊)) atTop (𝓝 0) := by
        have hsub_top : Tendsto (fun z => y z - sf.y_hi - 3) atTop atTop := by
          have : (fun z => y z - sf.y_hi - 3) = fun z => y z + (-sf.y_hi - 3) := by ext z; ring
          rw [this]; exact Filter.Tendsto.atTop_add hy tendsto_const_nhds
        have hfloor : Tendsto (fun z => ⌊max 0 (y z - sf.y_hi - 3)⌋₊) atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro N
          obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hsub_top (N : ℝ)
          refine ⟨M, fun z hz => Nat.le_floor (le_trans (hM z hz) (le_max_right 0 _))⟩
        have hpow : Tendsto (fun z => (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y z - sf.y_hi - 3)⌋₊)) atTop (𝓝 0) :=
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
            rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num))).comp hfloor
        have hmul := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 40 * sf.C0) hpow
          (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top sf.C0_ne_top))
        simpa [mul_zero] using hmul
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [hs.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num)),
          hs.eventually (eventually_lt_nhds (show (2 : ℝ) < 4 by norm_num))] with z hz1 hz2
      have h := sf.R_tab_add_H_hit_le false (s z) (y z) hz1.le
      have hW : lyapW false (s z) = 1 := by unfold lyapW; simp [hz2.le]
      simpa [hW] using h
    have h2 : Tendsto (fun z => ENNReal.ofReal (10 * |s z - 2|) * C_G) atTop (𝓝 0) := by
      have habs : Tendsto (fun z => 10 * |s z - 2|) atTop (𝓝 0) := by
        simpa using (hs.sub_const 2).abs.const_mul (10 : ℝ)
      have hof : Tendsto (fun z => ENNReal.ofReal (10 * |s z - 2|)) atTop (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.tendsto 0).comp habs
        simpa only [ENNReal.ofReal_zero, Function.comp_def] using this
      simpa using ENNReal.Tendsto.mul_const hof (Or.inr hCG_ne)
    simpa using h1.add h2
  -- Sandwich F_total between (Main - err) and (Main + err)!
  have hDiff : ∀ᶠ z in atTop,
      (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) ≤
        F_total sf.f false (s z) (y z) + ENNReal.ofReal (10 * |s z - 2|) * C_G ∧
      F_total sf.f false (s z) (y z) ≤
        (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) +
        ((R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)) +
          ENNReal.ofReal (10 * |s z - 2|) * C_G) := by
    filter_upwards [hs.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num)),
      hs.eventually (eventually_lt_nhds (show (2 : ℝ) < 5 / 2 by norm_num))] with z hz1 hz2
    have hdec := hF_decomp false (s z) (y z) (Or.inl rfl)
    simp_rw [← hGS] at hdec
    -- Split hitTotal = hitMeas 0 + ∑' n, hitMeas (n + 1)
    have htot_eq : ∀ u : ℝ, (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false u)) =
        (∫⁻ t in Set.Icc (u - 1) 3, kerW t * G_tot sf.f (y z - step t)) +
        ∑' n : ℕ, ∫⁻ x, G_tot sf.f (y z - x) ∂(hitMeas (n + 1) false u) := by
      intro u
      unfold hitTotal
      rw [lintegral_sum_measure, ennreal_tsum_eq_zero_add]
      congr 1
      have hmG : Measurable (G_tot sf.f) := by
        have : G_tot sf.f = S_ren P sf.f := funext hGS
        rw [this]; exact measurable_S_ren P hP0 hPsucc sf.measurable_f
      exact lintegral_hitMeas_zero_false (g := fun x => G_tot sf.f (y z - x)) u
        (hmG.comp (measurable_const_sub (y z)))
    have htail_eq : (∑' n : ℕ, ∫⁻ x, G_tot sf.f (y z - x) ∂(hitMeas (n + 1) false (s z))) =
        ∑' n : ℕ, ∫⁻ x, G_tot sf.f (y z - x) ∂(hitMeas (n + 1) false 2) :=
      tsum_congr fun n => by rw [hitMeas_succ_false_eq_two n (by linarith)]
    -- Compare ∫_{Set.Icc (s z - 1) 3} and ∫_{Set.Icc 1 3}
    have hker_le : ∀ t, (1 / 2 : ℝ) ≤ t → kerW t ≤ ENNReal.ofReal 10 := by
      intro t ht
      unfold kerW; apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h0_cmp :
        (∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)) ≤
          (∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)) +
          ENNReal.ofReal (10 * |s z - 2|) * C_G ∧
        (∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)) ≤
          (∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)) +
          ENNReal.ofReal (10 * |s z - 2|) * C_G := by
      by_cases hle2 : s z ≤ 2
      · have hsub : Set.Icc (1 : ℝ) 3 ⊆ Set.Icc (s z - 1) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
        have hunion : Set.Icc (s z - 1) 3 ⊆ Set.Icc (s z - 1) 1 ∪ Set.Icc (1 : ℝ) 3 := by
          intro t ht
          by_cases ht1 : t ≤ 1
          · exact Or.inl ⟨ht.1, ht1⟩
          · exact Or.inr ⟨le_of_not_ge ht1, ht.2⟩
        have hrem : (∫⁻ t in Set.Icc (s z - 1) 1, kerW t * G_tot sf.f (y z - step t)) ≤
            ENNReal.ofReal (10 * |s z - 2|) * C_G := by
          calc ∫⁻ t in Set.Icc (s z - 1) 1, kerW t * G_tot sf.f (y z - step t)
              ≤ ∫⁻ _ in Set.Icc (s z - 1) 1, ENNReal.ofReal 10 * C_G :=
                setLIntegral_mono' measurableSet_Icc fun t ht =>
                  mul_le_mul' (hker_le t (by linarith [ht.1])) (hG_le_CG _)
            _ = ENNReal.ofReal 10 * C_G * ENNReal.ofReal (1 - (s z - 1)) := by
                rw [setLIntegral_const, Real.volume_Icc]
            _ = ENNReal.ofReal (10 * |s z - 2|) * C_G := by
                rw [mul_right_comm, ← ENNReal.ofReal_mul (by norm_num)]
                congr 2; rw [abs_of_nonpos (by linarith)]; ring
        refine ⟨le_trans (lintegral_mono_set hsub) le_self_add, ?_⟩
        calc ∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)
            ≤ ∫⁻ t in Set.Icc (s z - 1) 1 ∪ Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t) :=
              lintegral_mono_set hunion
          _ ≤ (∫⁻ t in Set.Icc (s z - 1) 1, kerW t * G_tot sf.f (y z - step t)) +
              (∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)) :=
              lintegral_union_le _ _ _
          _ ≤ (∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)) +
              ENNReal.ofReal (10 * |s z - 2|) * C_G := by rw [add_comm]; gcongr
      · have hge2 : 2 ≤ s z := le_of_not_ge hle2
        have hsub : Set.Icc (s z - 1) 3 ⊆ Set.Icc (1 : ℝ) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
        have hunion : Set.Icc (1 : ℝ) 3 ⊆ Set.Icc 1 (s z - 1) ∪ Set.Icc (s z - 1) 3 := by
          intro t ht
          by_cases ht1 : t ≤ s z - 1
          · exact Or.inl ⟨ht.1, ht1⟩
          · exact Or.inr ⟨le_of_not_ge ht1, ht.2⟩
        have hrem : (∫⁻ t in Set.Icc 1 (s z - 1), kerW t * G_tot sf.f (y z - step t)) ≤
            ENNReal.ofReal (10 * |s z - 2|) * C_G := by
          calc ∫⁻ t in Set.Icc 1 (s z - 1), kerW t * G_tot sf.f (y z - step t)
              ≤ ∫⁻ _ in Set.Icc 1 (s z - 1), ENNReal.ofReal 10 * C_G :=
                setLIntegral_mono' measurableSet_Icc fun t ht =>
                  mul_le_mul' (hker_le t (by linarith [ht.1])) (hG_le_CG _)
            _ = ENNReal.ofReal 10 * C_G * ENNReal.ofReal ((s z - 1) - 1) := by
                rw [setLIntegral_const, Real.volume_Icc]
            _ = ENNReal.ofReal (10 * |s z - 2|) * C_G := by
                rw [mul_right_comm, ← ENNReal.ofReal_mul (by norm_num)]
                congr 2; rw [abs_of_nonneg (by linarith)]; ring
        refine ⟨?_, le_trans (lintegral_mono_set hsub) le_self_add⟩
        calc ∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)
            ≤ ∫⁻ t in Set.Icc 1 (s z - 1) ∪ Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t) :=
              lintegral_mono_set hunion
          _ ≤ (∫⁻ t in Set.Icc 1 (s z - 1), kerW t * G_tot sf.f (y z - step t)) +
              (∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)) :=
              lintegral_union_le _ _ _
          _ ≤ (∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)) +
              ENNReal.ofReal (10 * |s z - 2|) * C_G := by rw [add_comm]; gcongr
    rw [hdec, htot_eq (s z), htot_eq 2, htail_eq, show (2 : ℝ) - 1 = 1 by norm_num]
    set I0 := ∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)
    set Is := ∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)
    set It := ∑' n : ℕ, ∫⁻ x, G_tot sf.f (y z - x) ∂(hitMeas (n + 1) false 2)
    set RH := R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)
    set E := ENNReal.ofReal (10 * |s z - 2|) * C_G
    constructor
    · calc I0 + It
          ≤ (Is + E) + It := add_le_add_left h0_cmp.1 It
        _ = (Is + It) + E := by abel
        _ ≤ (RH + (Is + It)) + E := add_le_add_left le_add_self E
    · calc RH + (Is + It)
          ≤ RH + ((I0 + E) + It) := add_le_add_right (add_le_add_left h0_cmp.2 It) RH
        _ = (I0 + It) + (RH + E) := by abel
  -- Conclude Tendsto using squeeze in ℝ≥0∞!
  have hLower_lim : Tendsto (fun z => (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) -
      ENNReal.ofReal (10 * |s z - 2|) * C_G) atTop (𝓝 (hitTotal false 2 Set.univ * L_lim)) := by
    have h2 : Tendsto (fun z => ENNReal.ofReal (10 * |s z - 2|) * C_G) atTop (𝓝 0) := by
      have habs : Tendsto (fun z => 10 * |s z - 2|) atTop (𝓝 0) := by
        simpa using (hs.sub_const 2).abs.const_mul (10 : ℝ)
      have hof : Tendsto (fun z => ENNReal.ofReal (10 * |s z - 2|)) atTop (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.tendsto 0).comp habs
        simpa only [ENNReal.ofReal_zero, Function.comp_def] using this
      simpa using ENNReal.Tendsto.mul_const hof (Or.inr hCG_ne)
    simpa using ENNReal.Tendsto.sub hMain_lim h2 (Or.inr ENNReal.zero_ne_top)
  have hUpper_lim : Tendsto (fun z => (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) +
      ((R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)) +
        ENNReal.ofReal (10 * |s z - 2|) * C_G)) atTop (𝓝 (hitTotal false 2 Set.univ * L_lim)) := by
    simpa using hMain_lim.add hErr_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower_lim hUpper_lim ?_ ?_
  · filter_upwards [hDiff] with z hz
    exact tsub_le_iff_right.mpr hz.1
  · filter_upwards [hDiff] with z hz
    exact hz.2

/-! ## Section 5: Smooth Sandwiching, Boundary Cases, and Final Theorem -/

lemma F_total_mono {f0 g0 : Bool → ℝ → ℝ → ℝ≥0∞} (h : ∀ i s y, f0 i s y ≤ g0 i s y)
    (i : Bool) (s y : ℝ) : F_total f0 i s y ≤ F_total g0 i s y := by
  unfold F_total
  refine ENNReal.tsum_le_tsum fun n => ?_
  induction n generalizing i s y with
  | zero => exact h i s y
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Tfull_mono ih i s y

/-! ### Section 5.1: Reduction of `b ≤ 2` and `a ≤ 2 ≤ b` -/

lemma q_eq_zero_of_domain {a b : ℝ} (hb : b ≤ 2) (j : Bool) (n : ℕ) (i : Bool) (s R : ℝ)
    (hs : if i then (1 : ℝ) ≤ s else (2 : ℝ) ≤ s) :
    q a b j n i s R = 0 := by
  induction n generalizing i s R with
  | zero =>
    unfold q
    rw [if_neg]
    rintro ⟨_, ⟨_, hRb⟩, h2s⟩
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs; linarith
    · simp only [↓reduceIte] at hs; linarith
  | succ n ih =>
    unfold q
    have hzero : ∀ t ∈ Set.Ici (if i then max 2 (s - 1) else s - 1),
        ENNReal.ofReal (1 / (t + 1)) * q a b j n (!i) t (R * t / (t + 1)) = 0 := by
      intro t ht
      rw [Set.mem_Ici] at ht
      have ht_dom : if !i then (1 : ℝ) ≤ t else (2 : ℝ) ≤ t := by
        cases i
        · simp only [Bool.false_eq_true, ↓reduceIte] at hs ht
          simp only [Bool.not_false, ↓reduceIte]; linarith
        · simp only [↓reduceIte, max_le_iff] at ht
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; linarith
      rw [ih (!i) t (R * t / (t + 1)) ht_dom, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero]

lemma q_eq_zero_of_le_two {a b : ℝ} (hb : b ≤ 2) (j : Bool) (n : ℕ) {s R : ℝ}
    (hs : (3 / 2 : ℝ) ≤ s) (hR : 6 < R) :
    q a b j n false s R = 0 := by
  cases n with
  | zero =>
    unfold q; rw [if_neg]; rintro ⟨_, ⟨_, hRb⟩, _⟩; linarith
  | succ n =>
    cases n with
    | zero =>
      simp only [q, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have hzero : ∀ t ∈ Set.Ici (s - 1),
          ENNReal.ofReal (1 / (t + 1)) *
            (if true = j ∧ R * t / (t + 1) ∈ Set.Icc a b ∧ 2 * t < R * t / (t + 1) then 1 else 0) = 0 := by
        intro t ht
        rw [Set.mem_Ici] at ht
        have ht12 : (1 / 2 : ℝ) ≤ t := by linarith
        have hgt2 : 2 < R * t / (t + 1) := by
          rw [lt_div_iff₀ (by linarith)]
          nlinarith
        rw [if_neg (by rintro ⟨_, ⟨_, hRb⟩, _⟩; linarith), mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero]
    | succ n =>
      simp only [q, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
      have hzero : ∀ t ∈ Set.Ici (s - 1),
          ENNReal.ofReal (1 / (t + 1)) *
            ∫⁻ u in Set.Ici (max 2 (t - 1)), ENNReal.ofReal (1 / (u + 1)) *
              q a b j n false u (R * t / (t + 1) * u / (u + 1)) = 0 := by
        intro t _
        have hinner : ∀ u ∈ Set.Ici (max 2 (t - 1)),
            ENNReal.ofReal (1 / (u + 1)) * q a b j n false u (R * t / (t + 1) * u / (u + 1)) = 0 := by
          intro u hu
          rw [Set.mem_Ici, max_le_iff] at hu
          rw [q_eq_zero_of_domain hb j n false u _ (by simpa using hu.1), mul_zero]
        rw [setLIntegral_congr_fun measurableSet_Ici hinner, lintegral_zero, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero]

lemma q_eq_of_domain {a b : ℝ} (ha : a ≤ 2) (j : Bool) (n : ℕ) (i : Bool) (s R : ℝ)
    (hs : if i then (1 : ℝ) ≤ s else (2 : ℝ) ≤ s) :
    q a b j n i s R = q 2 b j n i s R := by
  induction n generalizing i s R with
  | zero =>
    unfold q
    have hiff : (i = j ∧ R ∈ Set.Icc a b ∧ 2 * s < R) ↔ (i = j ∧ R ∈ Set.Icc 2 b ∧ 2 * s < R) := by
      have hs1 : (1 : ℝ) ≤ s := by
        cases i
        · simp only [Bool.false_eq_true, ↓reduceIte] at hs; linarith
        · simp only [↓reduceIte] at hs; exact hs
      constructor
      · rintro ⟨hij, ⟨_, hRb⟩, h2s⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2s⟩
      · rintro ⟨hij, ⟨h2R, hRb⟩, h2s⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2s⟩
    simp only [hiff]
  | succ n ih =>
    unfold q
    refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
    rw [Set.mem_Ici] at ht
    have ht_dom : if !i then (1 : ℝ) ≤ t else (2 : ℝ) ≤ t := by
      cases i
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs ht
        simp only [Bool.not_false, ↓reduceIte]; linarith
      · simp only [↓reduceIte, max_le_iff] at ht
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; linarith
    rw [ih (!i) t (R * t / (t + 1)) ht_dom]

lemma q_eq_of_le_two {a b : ℝ} (ha : a ≤ 2) (j : Bool) (n : ℕ) {s R : ℝ}
    (hs : (3 / 2 : ℝ) ≤ s) (hR : 6 < R) :
    q a b j n false s R = q 2 b j n false s R := by
  cases n with
  | zero =>
    unfold q
    have hiff : (false = j ∧ R ∈ Set.Icc a b ∧ 2 * s < R) ↔ (false = j ∧ R ∈ Set.Icc 2 b ∧ 2 * s < R) := by
      constructor
      · rintro ⟨hij, ⟨_, hRb⟩, h2s⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2s⟩
      · rintro ⟨hij, ⟨h2R, hRb⟩, h2s⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2s⟩
    simp only [hiff]
  | succ n =>
    cases n with
    | zero =>
      simp only [q, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      rw [Set.mem_Ici] at ht
      have ht12 : (1 / 2 : ℝ) ≤ t := by linarith
      have hgt2 : 2 < R * t / (t + 1) := by
        rw [lt_div_iff₀ (by linarith)]
        nlinarith
      have hiff : (true = j ∧ R * t / (t + 1) ∈ Set.Icc a b ∧ 2 * t < R * t / (t + 1)) ↔
          (true = j ∧ R * t / (t + 1) ∈ Set.Icc 2 b ∧ 2 * t < R * t / (t + 1)) := by
        constructor
        · rintro ⟨hij, ⟨_, hRb⟩, h2t⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2t⟩
        · rintro ⟨hij, ⟨_, hRb⟩, h2t⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2t⟩
      simp only [hiff]
    | succ n =>
      simp only [q, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ici fun u hu => ?_
      rw [Set.mem_Ici, max_le_iff] at hu
      rw [q_eq_of_domain ha j n false u _ (by simpa using hu.1)]

/-! ### Section 5.2: Piecewise-Linear Ramp Functions & Smooth Sandwiches `sfHi` / `sfLo` -/

noncomputable def rampUp (u v x : ℝ) : ℝ :=
  max 0 (min 1 ((x - u) / (v - u)))

noncomputable def rampDown (u v x : ℝ) : ℝ :=
  max 0 (min 1 ((v - x) / (v - u)))

lemma continuous_rampUp (u v : ℝ) : Continuous (rampUp u v) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const (v - u)))

lemma continuous_rampDown (u v : ℝ) : Continuous (rampDown u v) :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const (v - u)))

lemma rampUp_nonneg (u v x : ℝ) : 0 ≤ rampUp u v x := le_max_left 0 _
lemma rampDown_nonneg (u v x : ℝ) : 0 ≤ rampDown u v x := le_max_left 0 _

lemma rampUp_le_one (u v x : ℝ) : rampUp u v x ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 _)

lemma rampDown_le_one (u v x : ℝ) : rampDown u v x ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 _)

lemma rampUp_eq_zero {u v x : ℝ} (huv : u < v) (hx : x ≤ u) : rampUp u v x = 0 := by
  unfold rampUp
  have h1 : (x - u) / (v - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (by linarith), max_eq_left h1]

lemma rampUp_eq_one {u v x : ℝ} (huv : u < v) (hx : v ≤ x) : rampUp u v x = 1 := by
  unfold rampUp
  have h1 : 1 ≤ (x - u) / (v - u) := (one_le_div (by linarith)).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right (by norm_num)]

lemma rampDown_eq_one {u v x : ℝ} (huv : u < v) (hx : x ≤ u) : rampDown u v x = 1 := by
  unfold rampDown
  have h1 : 1 ≤ (v - x) / (v - u) := (one_le_div (by linarith)).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right (by norm_num)]

lemma rampDown_eq_zero {u v x : ℝ} (huv : u < v) (hx : v ≤ x) : rampDown u v x = 0 := by
  unfold rampDown
  have h1 : (v - x) / (v - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (by linarith), max_eq_left h1]

noncomputable def phiHi (a b ε r : ℝ) : ℝ :=
  rampUp (a - ε) a r * rampDown b (b + ε) r

noncomputable def chiHi (ε d : ℝ) : ℝ :=
  rampUp (-ε) 0 d

noncomputable def phiLo (a b ε r : ℝ) : ℝ :=
  if a + 2 * ε < b then rampUp a (a + ε) r * rampDown (b - ε) b r else 0

noncomputable def chiLo (ε d : ℝ) : ℝ :=
  rampUp 0 ε d

noncomputable def sfHi (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) : SmoothF0 where
  g := fun i s y => if i = j then Real.exp (2 * y) * phiHi a b ε (Real.exp y) * chiHi ε (Real.exp y - 2 * s) else 0
  hcont := fun i => by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      have h1 : Continuous (fun p : ℝ × ℝ => Real.exp (2 * p.2)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_snd)
      have h2 : Continuous (fun p : ℝ × ℝ => phiHi a b ε (Real.exp p.2)) :=
        ((continuous_rampUp (a - ε) a).mul (continuous_rampDown b (b + ε))).comp
          (Real.continuous_exp.comp continuous_snd)
      have h3 : Continuous (fun p : ℝ × ℝ => chiHi ε (Real.exp p.2 - 2 * p.1)) :=
        (continuous_rampUp (-ε) 0).comp ((Real.continuous_exp.comp continuous_snd).sub (continuous_const.mul continuous_fst))
      exact (h1.mul h2).mul h3
    · simp only [hij, ↓reduceIte]; exact continuous_const
  hnn := fun i s y => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _)))
        (rampUp_nonneg _ _ _)
    · exact le_rfl
  y_lo := Real.log (3 / 2)
  y_hi := Real.log (b + 1)
  S_hi := max 4 (b + 4)
  B0 := (b + 1) ^ 2
  hB0 := by positivity
  hylo_le := Real.log_le_log (by norm_num) (by linarith)
  hS_hi := le_max_left 4 _
  hbound := fun i s y => by
    split_ifs
    · by_cases hy : Real.exp y ≤ b + 1
      · have hphi : phiHi a b ε (Real.exp y) ≤ 1 := by
          unfold phiHi; nlinarith [rampUp_nonneg (a - ε) a (Real.exp y), rampUp_le_one (a - ε) a (Real.exp y),
            rampDown_nonneg b (b + ε) (Real.exp y), rampDown_le_one b (b + ε) (Real.exp y)]
        have hchi : chiHi ε (Real.exp y - 2 * s) ≤ 1 := rampUp_le_one _ _ _
        have hexp2 : Real.exp (2 * y) = (Real.exp y) ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; rfl
        have hsq : Real.exp (2 * y) ≤ (b + 1) ^ 2 := by
          rw [hexp2]; exact pow_le_pow_left₀ (Real.exp_pos y).le hy 2
        have hnn1 : 0 ≤ Real.exp (2 * y) * phiHi a b ε (Real.exp y) :=
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _))
        calc Real.exp (2 * y) * phiHi a b ε (Real.exp y) * chiHi ε (Real.exp y - 2 * s)
            ≤ Real.exp (2 * y) * phiHi a b ε (Real.exp y) * 1 := by gcongr
          _ ≤ Real.exp (2 * y) * 1 * 1 := by gcongr
          _ = Real.exp (2 * y) := by ring
          _ ≤ (b + 1) ^ 2 := hsq
      · push Not at hy
        have hzero : rampDown b (b + ε) (Real.exp y) = 0 := rampDown_eq_zero (by linarith) (by linarith)
        simp only [phiHi, hzero, mul_zero, zero_mul]
        positivity
    · positivity
  hsupp_y := fun i s y hy => by
    split_ifs
    · rw [Set.mem_Icc, not_and_or] at hy
      rcases hy with hlt | hgt
      · push Not at hlt
        have hexp : Real.exp y < 3 / 2 := by
          have := Real.exp_lt_exp.mpr hlt; rwa [Real.exp_log (by norm_num)] at this
        have hz : rampUp (a - ε) a (Real.exp y) = 0 := rampUp_eq_zero (by linarith) (by linarith)
        simp [phiHi, hz]
      · push Not at hgt
        have hexp : b + 1 < Real.exp y := by
          have := Real.exp_lt_exp.mpr hgt; rwa [Real.exp_log (by linarith)] at this
        have hz : rampDown b (b + ε) (Real.exp y) = 0 := rampDown_eq_zero (by linarith) (by linarith)
        simp [phiHi, hz]
    · rfl
  hsupp_s := fun i s y hs => by
    split_ifs
    · by_cases hy : Real.exp y ≤ b + 1
      · have hs' : b + 4 < s := lt_of_le_of_lt (le_max_right 4 (b + 4)) hs
        have hz : chiHi ε (Real.exp y - 2 * s) = 0 := rampUp_eq_zero (by linarith) (by linarith)
        simp [hz]
      · push Not at hy
        have hz : rampDown b (b + ε) (Real.exp y) = 0 := rampDown_eq_zero (by linarith) (by linarith)
        simp [phiHi, hz]
    · rfl

noncomputable def sfLo (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) : SmoothF0 where
  g := fun i s y => if i = j then Real.exp (2 * y) * phiLo a b ε (Real.exp y) * chiLo ε (Real.exp y - 2 * s) else 0
  hcont := fun i => by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      have h1 : Continuous (fun p : ℝ × ℝ => Real.exp (2 * p.2)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_snd)
      have h2 : Continuous (fun p : ℝ × ℝ => phiLo a b ε (Real.exp p.2)) := by
        unfold phiLo
        by_cases hgap : a + 2 * ε < b
        · simp only [hgap, ↓reduceIte]
          exact ((continuous_rampUp a (a + ε)).mul (continuous_rampDown (b - ε) b)).comp
            (Real.continuous_exp.comp continuous_snd)
        · simp only [hgap, ↓reduceIte]; exact continuous_const
      have h3 : Continuous (fun p : ℝ × ℝ => chiLo ε (Real.exp p.2 - 2 * p.1)) :=
        (continuous_rampUp 0 ε).comp ((Real.continuous_exp.comp continuous_snd).sub (continuous_const.mul continuous_fst))
      exact (h1.mul h2).mul h3
    · simp only [hij, ↓reduceIte]; exact continuous_const
  hnn := fun i s y => by
    split_ifs
    · have hphi_nn : 0 ≤ phiLo a b ε (Real.exp y) := by
        unfold phiLo; split_ifs
        · exact mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _)
        · exact le_rfl
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hphi_nn) (rampUp_nonneg _ _ _)
    · exact le_rfl
  y_lo := Real.log (3 / 2)
  y_hi := Real.log (b + 1)
  S_hi := max 4 (b + 4)
  B0 := (b + 1) ^ 2
  hB0 := by positivity
  hylo_le := Real.log_le_log (by norm_num) (by linarith)
  hS_hi := le_max_left 4 _
  hbound := fun i s y => by
    split_ifs
    · by_cases hy : Real.exp y ≤ b + 1
      · have hphi_nn : 0 ≤ phiLo a b ε (Real.exp y) := by
          unfold phiLo; split_ifs
          · exact mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _)
          · exact le_rfl
        have hphi : phiLo a b ε (Real.exp y) ≤ 1 := by
          unfold phiLo; split_ifs
          · nlinarith [rampUp_nonneg a (a + ε) (Real.exp y), rampUp_le_one a (a + ε) (Real.exp y),
              rampDown_nonneg (b - ε) b (Real.exp y), rampDown_le_one (b - ε) b (Real.exp y)]
          · norm_num
        have hchi : chiLo ε (Real.exp y - 2 * s) ≤ 1 := rampUp_le_one _ _ _
        have hexp2 : Real.exp (2 * y) = (Real.exp y) ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; rfl
        have hsq : Real.exp (2 * y) ≤ (b + 1) ^ 2 := by
          rw [hexp2]; exact pow_le_pow_left₀ (Real.exp_pos y).le hy 2
        have hnn1 : 0 ≤ Real.exp (2 * y) * phiLo a b ε (Real.exp y) := mul_nonneg (Real.exp_pos _).le hphi_nn
        calc Real.exp (2 * y) * phiLo a b ε (Real.exp y) * chiLo ε (Real.exp y - 2 * s)
            ≤ Real.exp (2 * y) * phiLo a b ε (Real.exp y) * 1 := by gcongr
          _ ≤ Real.exp (2 * y) * 1 * 1 := by gcongr
          _ = Real.exp (2 * y) := by ring
          _ ≤ (b + 1) ^ 2 := hsq
      · push Not at hy
        have hzero : phiLo a b ε (Real.exp y) = 0 := by
          unfold phiLo; split_ifs
          · rw [rampDown_eq_zero (by linarith) (by linarith), mul_zero]
          · rfl
        simp only [hzero, mul_zero, zero_mul]
        positivity
    · positivity
  hsupp_y := fun i s y hy => by
    split_ifs
    · rw [Set.mem_Icc, not_and_or] at hy
      rcases hy with hlt | hgt
      · push Not at hlt
        have hexp : Real.exp y < 3 / 2 := by
          have := Real.exp_lt_exp.mpr hlt; rwa [Real.exp_log (by norm_num)] at this
        have hz : phiLo a b ε (Real.exp y) = 0 := by
          unfold phiLo; split_ifs
          · rw [rampUp_eq_zero (by linarith) (by linarith), zero_mul]
          · rfl
        simp [hz]
      · push Not at hgt
        have hexp : b + 1 < Real.exp y := by
          have := Real.exp_lt_exp.mpr hgt; rwa [Real.exp_log (by linarith)] at this
        have hz : phiLo a b ε (Real.exp y) = 0 := by
          unfold phiLo; split_ifs
          · rw [rampDown_eq_zero (by linarith) (by linarith), mul_zero]
          · rfl
        simp [hz]
    · rfl
  hsupp_s := fun i s y hs => by
    split_ifs
    · by_cases hy : Real.exp y ≤ b + 1
      · have hs' : b + 4 < s := lt_of_le_of_lt (le_max_right 4 (b + 4)) hs
        have hz : chiLo ε (Real.exp y - 2 * s) = 0 := rampUp_eq_zero hε0 (by linarith)
        simp [hz]
      · push Not at hy
        have hz : phiLo a b ε (Real.exp y) = 0 := by
          unfold phiLo; split_ifs
          · rw [rampDown_eq_zero (by linarith) (by linarith), mul_zero]
          · rfl
        simp [hz]
    · rfl

lemma f0_ind_le_sfHi {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (i : Bool) (s y : ℝ) :
    f0_ind a b j i s y ≤ (sfHi a b ha hab j ε hε0 hε).f i s y := by
  unfold f0_ind SmoothF0.f sfHi
  dsimp only
  split_ifs with h1 h2
  · apply ENNReal.ofReal_le_ofReal
    have hp1 : rampUp (a - ε) a (Real.exp y) = 1 := rampUp_eq_one (by linarith) h1.2.1.1
    have hp2 : rampDown b (b + ε) (Real.exp y) = 1 := rampDown_eq_one (by linarith) h1.2.1.2
    have hc : chiHi ε (Real.exp y - 2 * s) = 1 := rampUp_eq_one (by linarith) (by linarith [h1.2.2])
    simp [phiHi, hp1, hp2, hc]
  · exfalso; exact h2 h1.1
  · exact bot_le
  · exact bot_le

lemma sfLo_le_f0_ind {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (i : Bool) (s y : ℝ) :
    (sfLo a b ha hab j ε hε0 hε).f i s y ≤ f0_ind a b j i s y := by
  unfold f0_ind SmoothF0.f sfLo
  dsimp only
  by_cases hcond : i = j ∧ Real.exp y ∈ Set.Icc a b ∧ 2 * s < Real.exp y
  · rw [if_pos hcond.1, if_pos hcond]
    apply ENNReal.ofReal_le_ofReal
    have hphi_nn : 0 ≤ phiLo a b ε (Real.exp y) := by
      unfold phiLo; split_ifs
      · exact mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _)
      · exact le_rfl
    have hphi_le : phiLo a b ε (Real.exp y) ≤ 1 := by
      unfold phiLo; split_ifs
      · nlinarith [rampUp_nonneg a (a + ε) (Real.exp y), rampUp_le_one a (a + ε) (Real.exp y),
          rampDown_nonneg (b - ε) b (Real.exp y), rampDown_le_one (b - ε) b (Real.exp y)]
      · norm_num
    have hchi_le : chiLo ε (Real.exp y - 2 * s) ≤ 1 := rampUp_le_one _ _ _
    have hnn1 : 0 ≤ Real.exp (2 * y) * phiLo a b ε (Real.exp y) := mul_nonneg (Real.exp_pos _).le hphi_nn
    calc Real.exp (2 * y) * phiLo a b ε (Real.exp y) * chiLo ε (Real.exp y - 2 * s)
        ≤ Real.exp (2 * y) * phiLo a b ε (Real.exp y) * 1 := by gcongr
      _ ≤ Real.exp (2 * y) * 1 * 1 := by gcongr
      _ = Real.exp (2 * y) := by ring
  · rw [if_neg hcond]
    by_cases hij : i = j
    · rw [if_pos hij]
      have hzero : Real.exp (2 * y) * phiLo a b ε (Real.exp y) * chiLo ε (Real.exp y - 2 * s) = 0 := by
        by_cases hmem : Real.exp y ∈ Set.Icc a b
        · have h2s : Real.exp y ≤ 2 * s := by
            by_contra hlt; push Not at hlt; exact hcond ⟨hij, hmem, hlt⟩
          have hc : chiLo ε (Real.exp y - 2 * s) = 0 := rampUp_eq_zero hε0 (by linarith)
          rw [hc, mul_zero]
        · rw [Set.mem_Icc, not_and_or] at hmem
          have hp : phiLo a b ε (Real.exp y) = 0 := by
            unfold phiLo; split_ifs
            · rcases hmem with hlt | hgt
              · push Not at hlt; rw [rampUp_eq_zero (by linarith) hlt.le, zero_mul]
              · push Not at hgt; rw [rampDown_eq_zero (by linarith) hgt.le, mul_zero]
            · rfl
          rw [hp, mul_zero, zero_mul]
      rw [hzero, ENNReal.ofReal_zero]
    · rw [if_neg hij, ENNReal.ofReal_zero]

/-! ### Section 5.3: Change of Variables `r = exp y` and `pairPsi` Limit -/

lemma lintegral_exp_subst (φ χ : ℝ → ℝ) (s : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (2 * y) * φ (Real.exp y) * χ (Real.exp y - 2 * s)) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * φ r * χ (r - 2 * s)) := by
  have himg : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := Set.image_univ.trans Real.range_exp
  rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn]
  rw [Measure.restrict_univ]
  refine lintegral_congr fun y => ?_
  rw [abs_of_pos (Real.exp_pos y), ← ENNReal.ofReal_mul (Real.exp_pos y).le]
  congr 1
  have hexp2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by rw [two_mul, Real.exp_add]
  rw [hexp2]; ring

noncomputable def targetInt (a b : ℝ) (j : Bool) : ℝ :=
  ∫ r in a..b, if j then (max 0 (r - 2)) ^ 2 / 2 else max 0 r * max 0 (r / 2 - 2)

lemma psiT_le_one (s : ℝ) : psiT s ≤ 1 := by
  unfold psiT
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have : 0 ≤ 1 / s ^ 2 := by positivity
  linarith

lemma tendsto_pairPsi_approx {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool)
    (φ χ : ℕ → ℝ → ℝ)
    (hφ_cont : ∀ k, Continuous (φ k)) (hχ_cont : ∀ k, Continuous (χ k))
    (hφ_nn : ∀ k r, 0 ≤ φ k r) (hφ_le : ∀ k r, φ k r ≤ 1)
    (_hχ_nn : ∀ k d, 0 ≤ χ k d) (hχ_le : ∀ k d, χ k d ≤ 1)
    (hφ_supp : ∀ k r, r ∉ Set.Icc (3 / 2 : ℝ) (b + 1) → φ k r = 0)
    (hχ_supp : ∀ k d, d ≤ -1 → χ k d = 0)
    (hφ_lim : ∀ r, r ≠ a → r ≠ b →
      Tendsto (fun k => φ k r) atTop (𝓝 (if r ∈ Set.Icc a b then (1 : ℝ) else 0)))
    (hχ_lim : ∀ d, d ≠ 0 →
      Tendsto (fun k => χ k d) atTop (𝓝 (if 0 < d then (1 : ℝ) else 0))) :
    Tendsto (fun k => pairPsi (fun i s =>
      ∫⁻ y : ℝ, if i = j then ENNReal.ofReal (Real.exp (2 * y) * φ k (Real.exp y) * χ k (Real.exp y - 2 * s)) else 0))
      atTop (𝓝 (ENNReal.ofReal (targetInt a b j))) := by
  have hae_ab : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), r ≠ a ∧ r ≠ b := by
    refine ae_restrict_of_ae ?_
    have hzero : volume ({a, b} : Set ℝ) = 0 := by
      rw [Set.insert_eq]
      exact measure_union_null Real.volume_singleton Real.volume_singleton
    have hcomp : ({r : ℝ | r ≠ a ∧ r ≠ b}ᶜ : Set ℝ) = {a, b} := by
      ext r; simp [or_iff_not_imp_left]
    exact MeasureTheory.mem_ae_iff.mpr (by rw [hcomp]; exact hzero)
  have hS_bd : ∀ k r, r ∈ Set.Icc (3 / 2 : ℝ) (b + 1) → ∀ s, b + 2 < s → χ k (r - 2 * s) = 0 := by
    intro k r hr s hs
    exact hχ_supp k (r - 2 * s) (by linarith [hr.2])
  cases j
  · -- Case `j = false`
    have hsimp : ∀ k, pairPsi (fun i s =>
        ∫⁻ y : ℝ, if i = false then ENNReal.ofReal (Real.exp (2 * y) * φ k (Real.exp y) * χ k (Real.exp y - 2 * s)) else 0) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * φ k r) *
          ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s)) := by
      intro k
      unfold pairPsi
      simp only [↓reduceIte, Bool.true_eq_false, lintegral_zero, mul_zero, add_zero]
      have h1 : ∀ s : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (2 * y) * φ k (Real.exp y) * χ k (Real.exp y - 2 * s))) =
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * φ k r * χ k (r - 2 * s)) :=
        fun s => lintegral_exp_subst (φ k) (χ k) s
      simp_rw [h1]
      have hmeas2 : Measurable (Function.uncurry fun s r : ℝ => ENNReal.ofReal (r * φ k r * χ k (r - 2 * s))) :=
        ENNReal.measurable_ofReal.comp
          (((measurable_snd.mul ((hφ_cont k).measurable.comp measurable_snd)).mul
            ((hχ_cont k).measurable.comp (measurable_snd.sub (measurable_const.mul measurable_fst)))))
      rw [MeasureTheory.lintegral_lintegral_swap hmeas2.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ici fun s _ => ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (le_of_lt hr) (hφ_nn k r))]
    simp_rw [hsimp]
    -- Outer DCT over `Set.Ioi 0`
    let bd : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (3 / 2 : ℝ) (b + 1)) (fun _ => ENNReal.ofReal ((b + 1) * b))
    have hbd_ne : (∫⁻ r in Set.Ioi (0 : ℝ), bd r) ≠ ∞ := ne_of_lt <|
      calc ∫⁻ r in Set.Ioi (0 : ℝ), bd r
          ≤ ∫⁻ r, bd r := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ENNReal.ofReal ((b + 1) * b) * volume (Set.Icc (3 / 2 : ℝ) (b + 1)) :=
            lintegral_indicator_const measurableSet_Icc _
        _ < ∞ := by
            rw [Real.volume_Icc]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hmeas_out : ∀ k, Measurable (fun r : ℝ =>
        ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))) := fun k => by
      refine (ENNReal.measurable_ofReal.comp (measurable_id.mul (hφ_cont k).measurable)).mul ?_
      exact Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ici (2 : ℝ)))
        (f := fun p : ℝ × ℝ => ENNReal.ofReal (χ k (p.1 - 2 * p.2)))
        (ENNReal.measurable_ofReal.comp ((hχ_cont k).measurable.comp (measurable_fst.sub (measurable_const.mul measurable_snd))))
    have hle_bd : ∀ k, ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal (r * φ k r) * (∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))) ≤ bd r := by
      intro k
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
      by_cases hmem : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1)
      · dsimp only [bd]; rw [Set.indicator_of_mem hmem]
        have hinner : (∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))) ≤ ENNReal.ofReal b := by
          have hsub : (∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))) ≤
              ∫⁻ s in Set.Icc (2 : ℝ) (b + 2), 1 := by
            rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Icc]
            refine lintegral_mono fun s => ?_
            by_cases hs2 : (2 : ℝ) ≤ s
            · rw [Set.indicator_of_mem (show s ∈ Set.Ici (2 : ℝ) from hs2)]
              by_cases hsb : s ≤ b + 2
              · rw [Set.indicator_of_mem (show s ∈ Set.Icc (2 : ℝ) (b + 2) from ⟨hs2, hsb⟩)]
                rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hχ_le k _)
              · push Not at hsb
                rw [hS_bd k r hmem s hsb, ENNReal.ofReal_zero]; exact bot_le
            · rw [Set.indicator_of_notMem (show s ∉ Set.Ici (2 : ℝ) from hs2)]; exact bot_le
          calc ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))
              ≤ ∫⁻ _ in Set.Icc (2 : ℝ) (b + 2), (1 : ℝ≥0∞) := hsub
            _ = ENNReal.ofReal b := by rw [setLIntegral_const, one_mul, Real.volume_Icc]; congr 1; ring
        have h1 : ENNReal.ofReal (r * φ k r) ≤ ENNReal.ofReal (b + 1) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [hmem.1, hmem.2, hφ_nn k r, hφ_le k r]
        calc ENNReal.ofReal (r * φ k r) * (∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s)))
            ≤ ENNReal.ofReal (b + 1) * ENNReal.ofReal b := mul_le_mul' h1 hinner
          _ = ENNReal.ofReal ((b + 1) * b) := (ENNReal.ofReal_mul (by linarith)).symm
      · rw [hφ_supp k r hmem, mul_zero, ENNReal.ofReal_zero, zero_mul]; exact bot_le
    have hpt : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Tendsto (fun k => ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s)))
          atTop (𝓝 (if r ∈ Set.Icc a b then ENNReal.ofReal (max 0 r * max 0 (r / 2 - 2)) else 0)) := by
      filter_upwards [hae_ab, ae_restrict_mem measurableSet_Ioi] with r ⟨hra, hrb⟩ hr0
      rw [Set.mem_Ioi] at hr0
      by_cases hmem : r ∈ Set.Icc a b
      · rw [if_pos hmem]
        have hφ1 : Tendsto (fun k => ENNReal.ofReal (r * φ k r)) atTop (𝓝 (ENNReal.ofReal r)) := by
          have h1 := ((hφ_lim r hra hrb).const_mul r)
          simp only [hmem, ↓reduceIte, mul_one] at h1
          exact (ENNReal.continuous_ofReal.tendsto r).comp h1
        -- Inner DCT over `Set.Ici 2`
        have hmem_big : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        have hinner_lim : Tendsto (fun k => ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s)))
            atTop (𝓝 (ENNReal.ofReal (max 0 (r / 2 - 2)))) := by
          let bdi : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (2 : ℝ) (b + 2)) (fun _ => 1)
          have hbdi_ne : (∫⁻ s in Set.Ici (2 : ℝ), bdi s) ≠ ∞ := ne_of_lt <|
            calc ∫⁻ s in Set.Ici (2 : ℝ), bdi s
                ≤ ∫⁻ s, bdi s := lintegral_mono' Measure.restrict_le_self le_rfl
              _ = 1 * volume (Set.Icc (2 : ℝ) (b + 2)) := lintegral_indicator_const measurableSet_Icc 1
              _ < ∞ := by rw [one_mul, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
          have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Ici (2 : ℝ))), s ≠ r / 2 := by
            refine ae_restrict_of_ae ?_
            exact MeasureTheory.mem_ae_iff.mpr (by simp [Real.volume_singleton])
          have hconv := MeasureTheory.tendsto_lintegral_of_dominated_convergence
            (μ := volume.restrict (Set.Ici (2 : ℝ)))
            (F := fun k s => ENNReal.ofReal (χ k (r - 2 * s)))
            (f := fun s => if 2 * s < r then (1 : ℝ≥0∞) else 0)
            (bound := bdi)
            (fun k => ENNReal.measurable_ofReal.comp ((hχ_cont k).measurable.comp (measurable_const.sub (measurable_const.mul measurable_id))))
            (fun k => ae_restrict_of_forall_mem measurableSet_Ici fun s hs => by
              dsimp only [bdi]
              by_cases hsb : s ≤ b + 2
              · rw [Set.indicator_of_mem (show s ∈ Set.Icc (2 : ℝ) (b + 2) from ⟨hs, hsb⟩)]
                rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hχ_le k _)
              · push Not at hsb
                rw [hS_bd k r hmem_big s hsb, ENNReal.ofReal_zero]; exact bot_le)
            hbdi_ne
            (by
              filter_upwards [hae_s] with s hs
              have hne : r - 2 * s ≠ 0 := by intro heq; apply hs; linarith
              have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (hχ_lim (r - 2 * s) hne)
              have hiff : (0 < r - 2 * s) ↔ (2 * s < r) := by constructor <;> intro h <;> linarith
              simpa [Function.comp_def, hiff, apply_ite ENNReal.ofReal] using hlim)
          have hval : (∫⁻ s in Set.Ici (2 : ℝ), if 2 * s < r then (1 : ℝ≥0∞) else 0) =
              ENNReal.ofReal (max 0 (r / 2 - 2)) := by
            have hEq : (∫⁻ s in Set.Ici (2 : ℝ), if 2 * s < r then (1 : ℝ≥0∞) else 0) =
                volume (Set.Ico (2 : ℝ) (r / 2)) := by
              rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator_one measurableSet_Ico]
              refine lintegral_congr fun s => ?_
              by_cases hs : (2 : ℝ) ≤ s
              · rw [Set.indicator_of_mem (show s ∈ Set.Ici (2 : ℝ) from hs)]
                by_cases hlt : 2 * s < r
                · rw [if_pos hlt, Set.indicator_of_mem (show s ∈ Set.Ico (2 : ℝ) (r / 2) from ⟨hs, by linarith⟩)]; rfl
                · rw [if_neg hlt, Set.indicator_of_notMem (by simp only [Set.mem_Ico, not_and_or]; right; linarith)]
              · rw [Set.indicator_of_notMem (show s ∉ Set.Ici (2 : ℝ) from hs),
                  Set.indicator_of_notMem (by simp only [Set.mem_Ico, not_and_or]; left; exact hs)]
            rw [hEq, Real.volume_Ico]
            by_cases hr4 : 0 ≤ r / 2 - 2
            · rw [max_eq_right hr4]
            · push Not at hr4; rw [max_eq_left hr4.le, ENNReal.ofReal_of_nonpos hr4.le, ENNReal.ofReal_zero]
          rwa [hval] at hconv
        have hmul := ENNReal.Tendsto.mul hφ1 (Or.inr ENNReal.ofReal_ne_top) hinner_lim (Or.inr ENNReal.ofReal_ne_top)
        have heq : ENNReal.ofReal r * ENNReal.ofReal (max 0 (r / 2 - 2)) =
            ENNReal.ofReal (max 0 r * max 0 (r / 2 - 2)) := by
          rw [← ENNReal.ofReal_mul (le_of_lt hr0), max_eq_right (le_of_lt hr0)]
        rwa [heq] at hmul
      · rw [if_neg hmem]
        by_cases hmem_big : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1)
        · have hφ0 : Tendsto (fun k => ENNReal.ofReal (r * φ k r)) atTop (𝓝 0) := by
            have h1 := ((hφ_lim r hra hrb).const_mul r)
            simp only [hmem, ↓reduceIte, mul_zero] at h1
            simpa [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
          have hbd_in : ∀ k, (∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))) ≤ ENNReal.ofReal b := fun k => by
            have hsub : (∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))) ≤
                ∫⁻ _ in Set.Icc (2 : ℝ) (b + 2), (1 : ℝ≥0∞) := by
              rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Icc]
              refine lintegral_mono fun s => ?_
              by_cases hs2 : (2 : ℝ) ≤ s
              · rw [Set.indicator_of_mem (show s ∈ Set.Ici (2 : ℝ) from hs2)]
                by_cases hsb : s ≤ b + 2
                · rw [Set.indicator_of_mem (show s ∈ Set.Icc (2 : ℝ) (b + 2) from ⟨hs2, hsb⟩)]
                  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hχ_le k _)
                · push Not at hsb
                  rw [hS_bd k r hmem_big s hsb, ENNReal.ofReal_zero]; exact bot_le
              · rw [Set.indicator_of_notMem (show s ∉ Set.Ici (2 : ℝ) from hs2)]; exact bot_le
            calc ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))
                ≤ ∫⁻ _ in Set.Icc (2 : ℝ) (b + 2), (1 : ℝ≥0∞) := hsub
              _ = ENNReal.ofReal b := by rw [setLIntegral_const, one_mul, Real.volume_Icc]; congr 1; ring
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using ENNReal.Tendsto.mul_const (b := ENNReal.ofReal b) hφ0 (Or.inr ENNReal.ofReal_ne_top))
            (fun _ => bot_le) (fun k => mul_le_mul' le_rfl (hbd_in k))
        · have hconst0 : (fun k => ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))) =
              fun _ => 0 := by ext k; rw [hφ_supp k r hmem_big, mul_zero, ENNReal.ofReal_zero, zero_mul]
          rw [hconst0]; exact tendsto_const_nhds
    have hlim := MeasureTheory.tendsto_lintegral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun k r => ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s)))
      (f := fun r => if r ∈ Set.Icc a b then ENNReal.ofReal (max 0 r * max 0 (r / 2 - 2)) else 0)
      (bound := bd) hmeas_out hle_bd hbd_ne hpt
    -- Compute the limit integral
    have hval : (∫⁻ r in Set.Ioi (0 : ℝ), if r ∈ Set.Icc a b then ENNReal.ofReal (max 0 r * max 0 (r / 2 - 2)) else 0) =
        ENNReal.ofReal (targetInt a b false) := by
      have hEq1 : (∫⁻ r in Set.Ioi (0 : ℝ), if r ∈ Set.Icc a b then ENNReal.ofReal (max 0 r * max 0 (r / 2 - 2)) else 0) =
          ∫⁻ r in Set.Icc a b, ENNReal.ofReal (max 0 r * max 0 (r / 2 - 2)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun r => ?_
        by_cases hmem : r ∈ Set.Icc a b
        · have hr0 : r ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith [hmem.1]
          rw [Set.indicator_of_mem hr0, if_pos hmem, Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          by_cases hr0 : r ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hr0, if_neg hmem]
          · rw [Set.indicator_of_notMem hr0]
      rw [hEq1, ← setLIntegral_congr Ioc_ae_eq_Icc]
      unfold targetInt
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [intervalIntegral.integral_of_le hab]
      have hcont : Continuous (fun r : ℝ => max 0 r * max 0 (r / 2 - 2)) :=
        (continuous_const.max continuous_id).mul (continuous_const.max ((continuous_id.div_const 2).sub continuous_const))
      have hint : IntegrableOn (fun r : ℝ => max 0 r * max 0 (r / 2 - 2)) (Set.Ioc a b) volume :=
        (hcont.integrableOn_Icc (a := a) (b := b)).mono_set Set.Ioc_subset_Icc_self
      exact (ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun r => mul_nonneg (le_max_left 0 r) (le_max_left 0 _))).symm
    rwa [hval] at hlim
  · -- Case `j = true`
    have hsimp : ∀ k, pairPsi (fun i s =>
        ∫⁻ y : ℝ, if i = true then ENNReal.ofReal (Real.exp (2 * y) * φ k (Real.exp y) * χ k (Real.exp y - 2 * s)) else 0) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * φ k r) *
          ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s)) := by
      intro k
      unfold pairPsi
      simp only [Bool.false_eq_true, ↓reduceIte, lintegral_zero, zero_add]
      have h1 : ∀ s : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (2 * y) * φ k (Real.exp y) * χ k (Real.exp y - 2 * s))) =
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * φ k r * χ k (r - 2 * s)) :=
        fun s => lintegral_exp_subst (φ k) (χ k) s
      simp_rw [h1]
      have h2 : ∀ s : ℝ, psiT s * (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * φ k r * χ k (r - 2 * s))) =
          ∫⁻ r in Set.Ioi (0 : ℝ), psiT s * ENNReal.ofReal (r * φ k r * χ k (r - 2 * s)) :=
        fun s => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      simp_rw [h2]
      have hmeas2 : Measurable (Function.uncurry fun s r : ℝ => psiT s * ENNReal.ofReal (r * φ k r * χ k (r - 2 * s))) :=
        (measurable_psiT.comp measurable_fst).mul
          (ENNReal.measurable_ofReal.comp
            ((measurable_snd.mul ((hφ_cont k).measurable.comp measurable_snd)).mul
              ((hχ_cont k).measurable.comp (measurable_snd.sub (measurable_const.mul measurable_fst)))))
      rw [MeasureTheory.lintegral_lintegral_swap hmeas2.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ici fun s _ => ?_
      rw [mul_left_comm, ← ENNReal.ofReal_mul (mul_nonneg (le_of_lt hr) (hφ_nn k r))]
    simp_rw [hsimp]
    -- Outer DCT over `Set.Ioi 0`
    let bd : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (3 / 2 : ℝ) (b + 1)) (fun _ => ENNReal.ofReal ((b + 1) ^ 2))
    have hbd_ne : (∫⁻ r in Set.Ioi (0 : ℝ), bd r) ≠ ∞ := ne_of_lt <|
      calc ∫⁻ r in Set.Ioi (0 : ℝ), bd r
          ≤ ∫⁻ r, bd r := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ENNReal.ofReal ((b + 1) ^ 2) * volume (Set.Icc (3 / 2 : ℝ) (b + 1)) :=
            lintegral_indicator_const measurableSet_Icc _
        _ < ∞ := by
            rw [Real.volume_Icc]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hmeas_out : ∀ k, Measurable (fun r : ℝ =>
        ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s))) := fun k => by
      refine (ENNReal.measurable_ofReal.comp (measurable_id.mul (hφ_cont k).measurable)).mul ?_
      exact Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ici (1 : ℝ)))
        (f := fun p : ℝ × ℝ => psiT p.2 * ENNReal.ofReal (χ k (p.1 - 2 * p.2)))
        ((measurable_psiT.comp measurable_snd).mul
          (ENNReal.measurable_ofReal.comp ((hχ_cont k).measurable.comp (measurable_fst.sub (measurable_const.mul measurable_snd)))))
    have hinner_bd : ∀ k r, r ∈ Set.Icc (3 / 2 : ℝ) (b + 1) →
        (∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s))) ≤ ENNReal.ofReal (b + 1) := by
      intro k r hmem
      have hsub : (∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s))) ≤
          ∫⁻ _ in Set.Icc (1 : ℝ) (b + 2), (1 : ℝ≥0∞) := by
        rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun s => ?_
        by_cases hs1 : (1 : ℝ) ≤ s
        · rw [Set.indicator_of_mem (show s ∈ Set.Ici (1 : ℝ) from hs1)]
          by_cases hsb : s ≤ b + 2
          · rw [Set.indicator_of_mem (show s ∈ Set.Icc (1 : ℝ) (b + 2) from ⟨hs1, hsb⟩)]
            calc psiT s * ENNReal.ofReal (χ k (r - 2 * s))
                ≤ 1 * ENNReal.ofReal 1 := mul_le_mul' (psiT_le_one s) (ENNReal.ofReal_le_ofReal (hχ_le k _))
              _ = 1 := by simp
          · push Not at hsb
            rw [hS_bd k r hmem s hsb, ENNReal.ofReal_zero, mul_zero]; exact bot_le
        · rw [Set.indicator_of_notMem (show s ∉ Set.Ici (1 : ℝ) from hs1)]; exact bot_le
      calc ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s))
          ≤ ∫⁻ _ in Set.Icc (1 : ℝ) (b + 2), (1 : ℝ≥0∞) := hsub
        _ = ENNReal.ofReal (b + 1) := by rw [setLIntegral_const, one_mul, Real.volume_Icc]; congr 1; ring
    have hle_bd : ∀ k, ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal (r * φ k r) * (∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s))) ≤ bd r := by
      intro k
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_
      by_cases hmem : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1)
      · dsimp only [bd]; rw [Set.indicator_of_mem hmem]
        have h1 : ENNReal.ofReal (r * φ k r) ≤ ENNReal.ofReal (b + 1) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [hmem.1, hmem.2, hφ_nn k r, hφ_le k r]
        calc ENNReal.ofReal (r * φ k r) * (∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s)))
            ≤ ENNReal.ofReal (b + 1) * ENNReal.ofReal (b + 1) := mul_le_mul' h1 (hinner_bd k r hmem)
          _ = ENNReal.ofReal ((b + 1) ^ 2) := by rw [← ENNReal.ofReal_mul (by linarith), sq]
      · rw [hφ_supp k r hmem, mul_zero, ENNReal.ofReal_zero, zero_mul]; exact bot_le
    have hpt : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Tendsto (fun k => ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s)))
          atTop (𝓝 (if r ∈ Set.Icc a b then ENNReal.ofReal ((max 0 (r - 2)) ^ 2 / 2) else 0)) := by
      filter_upwards [hae_ab, ae_restrict_mem measurableSet_Ioi] with r ⟨hra, hrb⟩ hr0
      rw [Set.mem_Ioi] at hr0
      by_cases hmem : r ∈ Set.Icc a b
      · rw [if_pos hmem]
        have hr2 : (2 : ℝ) ≤ r := le_trans ha hmem.1
        have hφ1 : Tendsto (fun k => ENNReal.ofReal (r * φ k r)) atTop (𝓝 (ENNReal.ofReal r)) := by
          have h1 := ((hφ_lim r hra hrb).const_mul r)
          simp only [hmem, ↓reduceIte, mul_one] at h1
          exact (ENNReal.continuous_ofReal.tendsto r).comp h1
        have hmem_big : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1) := ⟨by linarith, by linarith [hmem.2]⟩
        have hinner_lim : Tendsto (fun k => ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s)))
            atTop (𝓝 (ENNReal.ofReal ((r / 2 + (r / 2)⁻¹) - (1 + 1⁻¹)))) := by
          let bdi : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (1 : ℝ) (b + 2)) (fun _ => 1)
          have hbdi_ne : (∫⁻ s in Set.Ici (1 : ℝ), bdi s) ≠ ∞ := ne_of_lt <|
            calc ∫⁻ s in Set.Ici (1 : ℝ), bdi s
                ≤ ∫⁻ s, bdi s := lintegral_mono' Measure.restrict_le_self le_rfl
              _ = 1 * volume (Set.Icc (1 : ℝ) (b + 2)) := lintegral_indicator_const measurableSet_Icc 1
              _ < ∞ := by rw [one_mul, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
          have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Ici (1 : ℝ))), s ≠ r / 2 := by
            refine ae_restrict_of_ae ?_
            exact MeasureTheory.mem_ae_iff.mpr (by simp [Real.volume_singleton])
          have hconv := MeasureTheory.tendsto_lintegral_of_dominated_convergence
            (μ := volume.restrict (Set.Ici (1 : ℝ)))
            (F := fun k s => psiT s * ENNReal.ofReal (χ k (r - 2 * s)))
            (f := fun s => psiT s * (if 2 * s < r then (1 : ℝ≥0∞) else 0))
            (bound := bdi)
            (fun k => measurable_psiT.mul
              (ENNReal.measurable_ofReal.comp ((hχ_cont k).measurable.comp (measurable_const.sub (measurable_const.mul measurable_id)))))
            (fun k => ae_restrict_of_forall_mem measurableSet_Ici fun s hs => by
              dsimp only [bdi]
              by_cases hsb : s ≤ b + 2
              · rw [Set.indicator_of_mem (show s ∈ Set.Icc (1 : ℝ) (b + 2) from ⟨hs, hsb⟩)]
                calc psiT s * ENNReal.ofReal (χ k (r - 2 * s))
                    ≤ 1 * ENNReal.ofReal 1 := mul_le_mul' (psiT_le_one s) (ENNReal.ofReal_le_ofReal (hχ_le k _))
                  _ = 1 := by simp
              · push Not at hsb
                rw [hS_bd k r hmem_big s hsb, ENNReal.ofReal_zero, mul_zero]; exact bot_le)
            hbdi_ne
            (by
              filter_upwards [hae_s] with s hs
              have hne : r - 2 * s ≠ 0 := by intro heq; apply hs; linarith
              have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (hχ_lim (r - 2 * s) hne)
              have hiff : (0 < r - 2 * s) ↔ (2 * s < r) := by constructor <;> intro h <;> linarith
              have hlim' : Tendsto (fun k => ENNReal.ofReal (χ k (r - 2 * s))) atTop (𝓝 (if 2 * s < r then (1 : ℝ≥0∞) else 0)) := by
                simpa [Function.comp_def, hiff, apply_ite ENNReal.ofReal] using hlim
              exact ENNReal.Tendsto.const_mul hlim' (Or.inr ENNReal.ofReal_ne_top))
          have hval : (∫⁻ s in Set.Ici (1 : ℝ), psiT s * (if 2 * s < r then (1 : ℝ≥0∞) else 0)) =
              ENNReal.ofReal ((r / 2 + (r / 2)⁻¹) - (1 + 1⁻¹)) := by
            have hEq : (∫⁻ s in Set.Ici (1 : ℝ), psiT s * (if 2 * s < r then (1 : ℝ≥0∞) else 0)) =
                ∫⁻ s in Set.Ico (1 : ℝ) (r / 2), psiT s := by
              rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ico]
              refine lintegral_congr fun s => ?_
              by_cases hs : (1 : ℝ) ≤ s
              · rw [Set.indicator_of_mem (show s ∈ Set.Ici (1 : ℝ) from hs)]
                by_cases hlt : 2 * s < r
                · rw [if_pos hlt, mul_one, Set.indicator_of_mem (show s ∈ Set.Ico (1 : ℝ) (r / 2) from ⟨hs, by linarith⟩)]
                · rw [if_neg hlt, mul_zero, Set.indicator_of_notMem (by simp only [Set.mem_Ico, not_and_or]; right; linarith)]
              · rw [Set.indicator_of_notMem (show s ∉ Set.Ici (1 : ℝ) from hs),
                  Set.indicator_of_notMem (by simp only [Set.mem_Ico, not_and_or]; left; exact hs)]
            rw [hEq, setLIntegral_congr Ico_ae_eq_Icc, lintegral_psiT_Icc le_rfl (by linarith)]
          rwa [hval] at hconv
        have hmul := ENNReal.Tendsto.mul hφ1 (Or.inr ENNReal.ofReal_ne_top) hinner_lim (Or.inr ENNReal.ofReal_ne_top)
        have heq : ENNReal.ofReal r * ENNReal.ofReal ((r / 2 + (r / 2)⁻¹) - (1 + 1⁻¹)) =
            ENNReal.ofReal ((max 0 (r - 2)) ^ 2 / 2) := by
          rw [← ENNReal.ofReal_mul (le_of_lt hr0), max_eq_right (by linarith)]
          congr 1; field_simp; ring
        rwa [heq] at hmul
      · rw [if_neg hmem]
        by_cases hmem_big : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1)
        · have hφ0 : Tendsto (fun k => ENNReal.ofReal (r * φ k r)) atTop (𝓝 0) := by
            have h1 := ((hφ_lim r hra hrb).const_mul r)
            simp only [hmem, ↓reduceIte, mul_zero] at h1
            simpa [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (b + 1)) hφ0 (Or.inr ENNReal.ofReal_ne_top))
            (fun _ => bot_le) (fun k => mul_le_mul' le_rfl (hinner_bd k r hmem_big))
        · have hconst0 : (fun k => ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s))) =
              fun _ => 0 := by ext k; rw [hφ_supp k r hmem_big, mul_zero, ENNReal.ofReal_zero, zero_mul]
          rw [hconst0]; exact tendsto_const_nhds
    have hlim := MeasureTheory.tendsto_lintegral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun k r => ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s)))
      (f := fun r => if r ∈ Set.Icc a b then ENNReal.ofReal ((max 0 (r - 2)) ^ 2 / 2) else 0)
      (bound := bd) hmeas_out hle_bd hbd_ne hpt
    have hval : (∫⁻ r in Set.Ioi (0 : ℝ), if r ∈ Set.Icc a b then ENNReal.ofReal ((max 0 (r - 2)) ^ 2 / 2) else 0) =
        ENNReal.ofReal (targetInt a b true) := by
      have hEq1 : (∫⁻ r in Set.Ioi (0 : ℝ), if r ∈ Set.Icc a b then ENNReal.ofReal ((max 0 (r - 2)) ^ 2 / 2) else 0) =
          ∫⁻ r in Set.Icc a b, ENNReal.ofReal ((max 0 (r - 2)) ^ 2 / 2) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun r => ?_
        by_cases hmem : r ∈ Set.Icc a b
        · have hr0 : r ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith [hmem.1]
          rw [Set.indicator_of_mem hr0, if_pos hmem, Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          by_cases hr0 : r ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hr0, if_neg hmem]
          · rw [Set.indicator_of_notMem hr0]
      rw [hEq1, ← setLIntegral_congr Ioc_ae_eq_Icc]
      unfold targetInt
      simp only [↓reduceIte]
      rw [intervalIntegral.integral_of_le hab]
      have hcont : Continuous (fun r : ℝ => (max 0 (r - 2)) ^ 2 / 2) :=
        (((continuous_const.max (continuous_id.sub continuous_const)).pow 2).div_const 2)
      have hint : IntegrableOn (fun r : ℝ => (max 0 (r - 2)) ^ 2 / 2) (Set.Ioc a b) volume :=
        (hcont.integrableOn_Icc (a := a) (b := b)).mono_set Set.Ioc_subset_Icc_self
      exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun r => by positivity)).symm
    rwa [hval] at hlim

/-! ### Section 5.4: Final Limit Theorem for All `a ≤ b` -/

lemma exp_gamma_div_M_val :
    Real.exp Real.eulerMascheroniConstant / M_val =
      (3 / 16) * (hitTotal false 2 Set.univ).toReal / (∫ x, x ∂muRen) := by
  unfold M_val
  have hu2 : (hitTotal false 2 Set.univ).toReal ≠ 0 :=
    (ENNReal.toReal_pos hitTotal_false_two_pos.ne' hitTotal_false_two_ne_top).ne'
  have hmu : (∫ x, x ∂muRen) ≠ 0 := integral_muRen_pos.ne'
  have hexp : Real.exp Real.eulerMascheroniConstant ≠ 0 := (Real.exp_pos _).ne'
  field_simp

lemma tendsto_main_ge_two
    (hRen : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
      P 0 = Measure.dirac 0 → (∀ n, P (n + 1) = (P n).conv μ) →
      (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k * r} ≠ 1) →
      MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂μ) < 1 →
      ((∀ H : ℝ → ℝ, Continuous H →
        (∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1), ‖H x‖ₑ) ≠ ∞ →
        Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y - s) ∂P n)
          atTop (𝓝 ((∫ x, H x) / (∫ x, x ∂μ)))) ∧
       ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y + ell)) ≤ ENNReal.ofReal C))
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) (U R : ℝ → ℝ)
    (hU : Tendsto U atTop atTop) (hRU : Tendsto (fun z => R z / U z) atTop (𝓝 2)) :
    Tendsto (fun z => ENNReal.ofReal ((U z) ^ 2) * (∑' n : ℕ, q a b j n false (R z / U z) (R z))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant / M_val * targetInt a b j))) := by
  have hR_top : Tendsto R atTop atTop := by
    have hmul : Tendsto (fun z => (R z / U z) * U z) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop (by norm_num) hRU hU
    refine hmul.congr' ?_
    filter_upwards [hU.eventually_gt_atTop 0] with z hz
    exact div_mul_cancel₀ (R z) hz.ne'
  have hlogR_top : Tendsto (fun z => Real.log (R z)) atTop atTop :=
    Real.tendsto_log_atTop.comp hR_top
  have hUR_sq : Tendsto (fun z => ENNReal.ofReal ((U z / R z) ^ 2)) atTop (𝓝 (ENNReal.ofReal (1 / 4))) := by
    have hinv : Tendsto (fun z => (R z / U z)⁻¹) atTop (𝓝 (2 : ℝ)⁻¹) := hRU.inv₀ (by norm_num)
    have hsq : Tendsto (fun z => (U z / R z) ^ 2) atTop (𝓝 (1 / 4 : ℝ)) := by
      have h1 := hinv.pow 2
      have hEq : (fun z => ((R z / U z)⁻¹) ^ 2) = fun z => (U z / R z) ^ 2 := by
        ext z; rw [inv_div]
      rw [hEq] at h1
      simpa [show ((2 : ℝ)⁻¹) ^ 2 = 1 / 4 by norm_num] using h1
    exact (ENNReal.continuous_ofReal.tendsto (1 / 4)).comp hsq
  -- Rewrite LHS eventually as `ENNReal.ofReal ((U z / R z) ^ 2) * F_total (f0_ind a b j) false (R z / U z) (log (R z))`
  let g : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal ((U z) ^ 2) * (∑' n : ℕ, q a b j n false (R z / U z) (R z))
  have hg_ev : ∀ᶠ z in atTop,
      g z = ENNReal.ofReal ((U z / R z) ^ 2) * F_total (f0_ind a b j) false (R z / U z) (Real.log (R z)) := by
    filter_upwards [hR_top.eventually_gt_atTop 0,
      hRU.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num))] with z hRz hs
    dsimp only [g, F_total]
    have hR2 : (R z) ^ 2 = Real.exp (2 * Real.log (R z)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hRz, Real.rpow_two]
    have hfactor : ENNReal.ofReal ((U z) ^ 2) = ENNReal.ofReal ((U z / R z) ^ 2) * ENNReal.ofReal (Real.exp (2 * Real.log (R z))) := by
      rw [← hR2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    rw [hfactor, mul_assoc, ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun n => ?_
    have hq := q_scaled_eq_Tfull a b j n false (R z / U z) (Real.log (R z)) (by simpa using hs.le)
    rwa [Real.exp_log hRz] at hq
  -- Sequence ε_k = 1 / (4 * (k + 1)) → 0
  let ε : ℕ → ℝ := fun k => 1 / (4 * ((k : ℝ) + 1))
  have hε0 : ∀ k, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have hε_le : ∀ k, ε k ≤ 1 / 4 := fun k => by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ => 4 * ((k : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) h1
    exact tendsto_const_nhds.div_atTop h2
  -- Define L_lo k, L_hi k and the target limit L
  let L_hi : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (1 / 4) * (hitTotal false 2 Set.univ *
      ENNReal.ofReal ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, (sfHi a b ha hab j (ε k) (hε0 k) (hε_le k)).f i t u)).toReal /
        (∫ x, x ∂muRen)))
  let L_lo : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (1 / 4) * (hitTotal false 2 Set.univ *
      ENNReal.ofReal ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, (sfLo a b ha hab j (ε k) (hε0 k) (hε_le k)).f i t u)).toReal /
        (∫ x, x ∂muRen)))
  let L : ℝ≥0∞ := ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant / M_val * targetInt a b j)
  -- For each k, L_lo k ≤ liminf g and limsup g ≤ L_hi k
  have hlo_le : ∀ k, L_lo k ≤ Filter.liminf g atTop := fun k => by
    have hlim_lo := ENNReal.Tendsto.mul hUR_sq (Or.inr (ENNReal.mul_ne_top hitTotal_false_two_ne_top ENNReal.ofReal_ne_top))
      ((sfLo a b ha hab j (ε k) (hε0 k) (hε_le k)).tendsto_F_total hRen (fun z => R z / U z) (fun z => Real.log (R z))
        hlogR_top hRU) (Or.inr ENNReal.ofReal_ne_top)
    dsimp only [L_lo]
    rw [← hlim_lo.liminf_eq]
    refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hg_ev] with z hz
    rw [hz]
    exact mul_le_mul' le_rfl (F_total_mono (sfLo_le_f0_ind ha hab j (hε0 k) (hε_le k)) false _ _)
  have hle_hi : ∀ k, Filter.limsup g atTop ≤ L_hi k := fun k => by
    have hlim_hi := ENNReal.Tendsto.mul hUR_sq (Or.inr (ENNReal.mul_ne_top hitTotal_false_two_ne_top ENNReal.ofReal_ne_top))
      ((sfHi a b ha hab j (ε k) (hε0 k) (hε_le k)).tendsto_F_total hRen (fun z => R z / U z) (fun z => Real.log (R z))
        hlogR_top hRU) (Or.inr ENNReal.ofReal_ne_top)
    dsimp only [L_hi]
    rw [← hlim_hi.limsup_eq]
    refine Filter.limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hg_ev] with z hz
    rw [hz]
    exact mul_le_mul' le_rfl (F_total_mono (f0_ind_le_sfHi ha hab j (hε0 k) (hε_le k)) false _ _)
  -- Check L_lo k → L and L_hi k → L
  have hTarget_nn : 0 ≤ targetInt a b j := by
    unfold targetInt
    refine intervalIntegral.integral_nonneg hab fun r _ => ?_
    cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact mul_nonneg (le_max_left 0 r) (le_max_left 0 _)
    · positivity
  have hL_eq : L = ENNReal.ofReal (1 / 4) * (hitTotal false 2 Set.univ *
      ENNReal.ofReal ((3 / 4) * targetInt a b j / (∫ x, x ∂muRen))) := by
    dsimp only [L]
    rw [← ENNReal.ofReal_toReal hitTotal_false_two_ne_top,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [exp_gamma_div_M_val]
    ring
  have hconv_scale : ∀ (Pseq : ℕ → ℝ≥0∞), Tendsto Pseq atTop (𝓝 (ENNReal.ofReal (targetInt a b j))) →
      Tendsto (fun k => ENNReal.ofReal (1 / 4) * (hitTotal false 2 Set.univ *
        ENNReal.ofReal ((3 / 4) * (Pseq k).toReal / (∫ x, x ∂muRen)))) atTop (𝓝 L) := by
    intro Pseq hPseq
    rw [hL_eq]
    have htoReal : Tendsto (fun k => (Pseq k).toReal) atTop (𝓝 (targetInt a b j)) := by
      have h1 := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hPseq
      simpa [Function.comp_def, ENNReal.toReal_ofReal hTarget_nn] using h1
    have hsc : Tendsto (fun k => (3 / 4 : ℝ) * (Pseq k).toReal / (∫ x, x ∂muRen)) atTop
        (𝓝 ((3 / 4 : ℝ) * targetInt a b j / (∫ x, x ∂muRen))) :=
      (htoReal.const_mul (3 / 4)).div_const (∫ x, x ∂muRen)
    have hof : Tendsto (fun k => ENNReal.ofReal ((3 / 4) * (Pseq k).toReal / (∫ x, x ∂muRen))) atTop
        (𝓝 (ENNReal.ofReal ((3 / 4) * targetInt a b j / (∫ x, x ∂muRen)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hsc
    exact ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul hof (Or.inr hitTotal_false_two_ne_top))
      (Or.inr ENNReal.ofReal_ne_top)
  have hL_hi_lim : Tendsto L_hi atTop (𝓝 L) := by
    refine hconv_scale _ ?_
    have hpair := tendsto_pairPsi_approx ha hab j
      (fun k => phiHi a b (ε k)) (fun k => chiHi (ε k))
      (fun k => (continuous_rampUp (a - ε k) a).mul (continuous_rampDown b (b + ε k)))
      (fun k => continuous_rampUp (-ε k) 0)
      (fun k r => mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _))
      (fun k r => by
        unfold phiHi
        nlinarith [rampUp_nonneg (a - ε k) a r, rampUp_le_one (a - ε k) a r,
          rampDown_nonneg b (b + ε k) r, rampDown_le_one b (b + ε k) r])
      (fun k d => rampUp_nonneg _ _ _)
      (fun k d => rampUp_le_one _ _ _)
      (fun k r hr => by
        rw [Set.mem_Icc, not_and_or] at hr
        unfold phiHi
        rcases hr with hlt | hgt
        · push Not at hlt; rw [rampUp_eq_zero (by linarith [hε0 k]) (by linarith [hε_le k]), zero_mul]
        · push Not at hgt; rw [rampDown_eq_zero (by linarith [hε0 k]) (by linarith [hε_le k]), mul_zero])
      (fun k d hd => rampUp_eq_zero (by linarith [hε0 k]) (by linarith [hε_le k]))
      (fun r hra hrb => by
        by_cases hmem : r ∈ Set.Icc a b
        · rw [if_pos hmem]
          have h1 : (fun k => phiHi a b (ε k) r) = fun _ => 1 := by
            ext k; unfold phiHi
            rw [rampUp_eq_one (by linarith [hε0 k]) hmem.1, rampDown_eq_one (by linarith [hε0 k]) hmem.2, mul_one]
          rw [h1]; exact tendsto_const_nhds
        · rw [if_neg hmem]
          rw [Set.mem_Icc, not_and_or] at hmem
          refine tendsto_const_nhds.congr' ?_
          rcases hmem with hlt | hgt
          · push Not at hlt
            filter_upwards [hε_lim.eventually (eventually_lt_nhds (show (0 : ℝ) < a - r by linarith))] with k hk
            unfold phiHi; rw [rampUp_eq_zero (by linarith [hε0 k]) (by linarith), zero_mul]
          · push Not at hgt
            filter_upwards [hε_lim.eventually (eventually_lt_nhds (show (0 : ℝ) < r - b by linarith))] with k hk
            unfold phiHi; rw [rampDown_eq_zero (by linarith [hε0 k]) (by linarith), mul_zero])
      (fun d hd => by
        by_cases hpos : 0 < d
        · rw [if_pos hpos]
          have h1 : (fun k => chiHi (ε k) d) = fun _ => 1 := by
            ext k; exact rampUp_eq_one (by linarith [hε0 k]) hpos.le
          rw [h1]; exact tendsto_const_nhds
        · rw [if_neg hpos]
          have hneg : d < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hε_lim.eventually (eventually_lt_nhds (show (0 : ℝ) < -d by linarith))] with k hk
          exact (rampUp_eq_zero (by linarith [hε0 k]) (by linarith)).symm)
    refine hpair.congr fun k => ?_
    congr 1; ext i s; refine lintegral_congr fun y => ?_
    unfold SmoothF0.f sfHi; dsimp only; split_ifs <;> simp
  have hL_lo_lim : Tendsto L_lo atTop (𝓝 L) := by
    refine hconv_scale _ ?_
    have hpair := tendsto_pairPsi_approx ha hab j
      (fun k => phiLo a b (ε k)) (fun k => chiLo (ε k))
      (fun k => by
        unfold phiLo; by_cases hgap : a + 2 * ε k < b
        · simp only [hgap, ↓reduceIte]; exact (continuous_rampUp a (a + ε k)).mul (continuous_rampDown (b - ε k) b)
        · simp only [hgap, ↓reduceIte]; exact continuous_const)
      (fun k => continuous_rampUp 0 (ε k))
      (fun k r => by unfold phiLo; split_ifs; exact mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _); exact le_rfl)
      (fun k r => by
        unfold phiLo; split_ifs
        · nlinarith [rampUp_nonneg a (a + ε k) r, rampUp_le_one a (a + ε k) r,
            rampDown_nonneg (b - ε k) b r, rampDown_le_one (b - ε k) b r]
        · norm_num)
      (fun k d => rampUp_nonneg _ _ _)
      (fun k d => rampUp_le_one _ _ _)
      (fun k r hr => by
        rw [Set.mem_Icc, not_and_or] at hr
        unfold phiLo; split_ifs
        · rcases hr with hlt | hgt
          · push Not at hlt; rw [rampUp_eq_zero (by linarith [hε0 k]) (by linarith), zero_mul]
          · push Not at hgt; rw [rampDown_eq_zero (by linarith [hε0 k]) (by linarith), mul_zero]
        · rfl)
      (fun k d hd => rampUp_eq_zero (hε0 k) (by linarith))
      (fun r hra hrb => by
        by_cases hmem : r ∈ Set.Icc a b
        · rw [if_pos hmem]
          have ha_lt : a < r := lt_of_le_of_ne hmem.1 hra.symm
          have hr_lt : r < b := lt_of_le_of_ne hmem.2 hrb
          have hmin_pos : 0 < min (r - a) (b - r) := lt_min (by linarith) (by linarith)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hε_lim.eventually (eventually_lt_nhds hmin_pos)] with k hk
          have h1 : ε k < r - a := lt_of_lt_of_le hk (min_le_left _ _)
          have h2 : ε k < b - r := lt_of_lt_of_le hk (min_le_right _ _)
          unfold phiLo
          rw [if_pos (by linarith), rampUp_eq_one (by linarith [hε0 k]) (by linarith),
            rampDown_eq_one (by linarith [hε0 k]) (by linarith), mul_one]
        · rw [if_neg hmem]
          rw [Set.mem_Icc, not_and_or] at hmem
          have h0 : (fun k => phiLo a b (ε k) r) = fun _ => 0 := by
            ext k; unfold phiLo; split_ifs
            · rcases hmem with hlt | hgt
              · push Not at hlt; rw [rampUp_eq_zero (by linarith [hε0 k]) hlt.le, zero_mul]
              · push Not at hgt; rw [rampDown_eq_zero (by linarith [hε0 k]) hgt.le, mul_zero]
            · rfl
          rw [h0]; exact tendsto_const_nhds)
      (fun d hd => by
        by_cases hpos : 0 < d
        · rw [if_pos hpos]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hε_lim.eventually (eventually_lt_nhds hpos)] with k hk
          exact (rampUp_eq_one (hε0 k) hk.le).symm
        · rw [if_neg hpos]
          have h0 : (fun k => chiLo (ε k) d) = fun _ => 0 := by
            ext k; exact rampUp_eq_zero (hε0 k) (not_lt.mp hpos)
          rw [h0]; exact tendsto_const_nhds)
    refine hpair.congr fun k => ?_
    congr 1; ext i s; refine lintegral_congr fun y => ?_
    unfold SmoothF0.f sfLo; dsimp only; split_ifs <;> simp
  -- Conclude via liminf / limsup squeeze in ℝ≥0∞!
  have hL_le_liminf : L ≤ Filter.liminf g atTop :=
    le_of_tendsto hL_lo_lim (Eventually.of_forall hlo_le)
  have hlimsup_le_L : Filter.limsup g atTop ≤ L :=
    ge_of_tendsto hL_hi_lim (Eventually.of_forall hle_hi)
  exact tendsto_of_le_liminf_of_limsup_le hL_le_liminf hlimsup_le_L

lemma targetInt_eq_zero_of_le_two {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 2) (j : Bool) :
    targetInt a b j = 0 := by
  unfold targetInt
  rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
  have hr2 : r ≤ 2 := le_trans hr.2 hb
  cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [max_eq_left (by linarith : r / 2 - 2 ≤ 0), mul_zero]
  · rw [max_eq_left (by linarith : r - 2 ≤ 0)]; ring

lemma targetInt_eq_of_le_two {a b : ℝ} (ha : a ≤ 2) (j : Bool) :
    targetInt a b j = targetInt 2 b j := by
  have hcont : Continuous (fun r : ℝ =>
      if j then (max 0 (r - 2)) ^ 2 / 2 else max 0 r * max 0 (r / 2 - 2)) := by
    cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (continuous_const.max continuous_id).mul (continuous_const.max ((continuous_id.div_const 2).sub continuous_const))
    · exact ((continuous_const.max (continuous_id.sub continuous_const)).pow 2).div_const 2
  unfold targetInt
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a 2) (hcont.intervalIntegrable 2 b)]
  have h0 : (∫ r in a..2, if j then (max 0 (r - 2)) ^ 2 / 2 else max 0 r * max 0 (r / 2 - 2)) = 0 :=
    targetInt_eq_zero_of_le_two ha le_rfl j
  rw [h0, zero_add]

lemma tendsto_main_all
    (hRen : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
      P 0 = Measure.dirac 0 → (∀ n, P (n + 1) = (P n).conv μ) →
      (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k * r} ≠ 1) →
      MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂μ) < 1 →
      ((∀ H : ℝ → ℝ, Continuous H →
        (∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1), ‖H x‖ₑ) ≠ ∞ →
        Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y - s) ∂P n)
          atTop (𝓝 ((∫ x, H x) / (∫ x, x ∂μ)))) ∧
       ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y + ell)) ≤ ENNReal.ofReal C))
    (a b : ℝ) (hab : a ≤ b) (j : Bool) (U R : ℝ → ℝ)
    (hU : Tendsto U atTop atTop) (hRU : Tendsto (fun z => R z / U z) atTop (𝓝 2)) :
    Tendsto (fun z => ENNReal.ofReal ((U z) ^ 2) * (∑' n : ℕ, q a b j n false (R z / U z) (R z))) atTop
      (𝓝 (ENNReal.ofReal (∫ r in a..b, if j then Real.exp Real.eulerMascheroniConstant / M_val * (max 0 (r - 2)) ^ 2 / 2
        else Real.exp Real.eulerMascheroniConstant / M_val * max 0 r * max 0 (r / 2 - 2)))) := by
  have hInt_eq : (∫ r in a..b, if j then Real.exp Real.eulerMascheroniConstant / M_val * (max 0 (r - 2)) ^ 2 / 2
        else Real.exp Real.eulerMascheroniConstant / M_val * max 0 r * max 0 (r / 2 - 2)) =
      Real.exp Real.eulerMascheroniConstant / M_val * targetInt a b j := by
    unfold targetInt
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext r; cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [hInt_eq]
  have hR_top : Tendsto R atTop atTop := by
    have hmul : Tendsto (fun z => (R z / U z) * U z) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop (by norm_num) hRU hU
    refine hmul.congr' ?_
    filter_upwards [hU.eventually_gt_atTop 0] with z hz
    exact div_mul_cancel₀ (R z) hz.ne'
  by_cases hb2 : b ≤ 2
  · rw [targetInt_eq_zero_of_le_two hab hb2 j, mul_zero, ENNReal.ofReal_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR_top.eventually_gt_atTop 6,
      hRU.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num))] with z hRz hs
    have h0 : ∀ n, q a b j n false (R z / U z) (R z) = 0 := fun n => q_eq_zero_of_le_two hb2 j n hs.le hRz
    simp [h0]
  · push Not at hb2
    by_cases ha2 : 2 ≤ a
    · exact tendsto_main_ge_two hRen ha2 hab j U R hU hRU
    · push Not at ha2
      rw [targetInt_eq_of_le_two ha2.le j]
      refine (tendsto_main_ge_two hRen le_rfl hb2.le j U R hU hRU).congr' ?_
      filter_upwards [hR_top.eventually_gt_atTop 6,
        hRU.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num))] with z hRz hs
      congr 1
      refine tsum_congr fun n => (q_eq_of_le_two ha2.le j n hs.le hRz).symm

end OMA.Erdos687Renewal

theorem Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_case1Proof :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro _ hRen
  refine ⟨OMA.Erdos687Renewal.q, OMA.Erdos687Renewal.M_val,
    OMA.Erdos687Renewal.M_val_pos, OMA.Erdos687Renewal.M_val_le_eight, ?_, ?_⟩
  · intro a b j n i s R _ _
    exact ⟨rfl, rfl⟩
  · intro a b hab j U R hU hRU
    exact OMA.Erdos687Renewal.tendsto_main_all hRen a b hab j U R hU hRU


/-!
# Proof of `Erdos687...H2`: Shell occupation volume via scalar recurrence

We prove by induction on `n` (strengthened to arbitrary parity bit `i : Bool` and `0 < U`)
that the scalar integral recurrence `q j n i (R / U) R` equals the `n`-dimensional Lebesgue
volume of the antitone shell-occupation polytope in log-coordinates when `target n i = j ∧ 2 < U`,
and `0` otherwise. Each induction step uses Tonelli (`Measure.prod_apply` via
`volume_preserving_piFinSuccAbove`) and the 1D change of variables `t = R * exp (-y₀) - 1`
(`lintegral_image_eq_lintegral_abs_deriv_mul`), whose Jacobian `R * exp (-y₀) = t + 1` cancels
the weight `1 / (t + 1)` exactly.
-/

open Filter Finset Real MeasureTheory Set
open scoped Classical ENNReal Topology

namespace OMA.Erdos687ShellVolume

private def goodSet (a b : ℝ) (n : ℕ) (i : Bool) (R U : ℝ) : Set (Fin n → ℝ) :=
  {y | Antitone y ∧ (∀ k : Fin n, 2 ≤ exp (y k) ∧ exp (y k) ≤ U) ∧
    (∀ k : Fin n, decide (Odd k.val) = !i →
      2 * exp (y k) ≤ R - ∑ m ∈ Finset.univ.filter (· ≤ k), exp (y m)) ∧
    (R - ∑ k : Fin n, exp (y k)) ∈ Set.Icc a b}

private def target (n : ℕ) (i : Bool) : Bool :=
  if decide (Odd n) then !i else i

private lemma target_zero (i : Bool) : target 0 i = i := by
  simp [target]

private lemma target_succ (n : ℕ) (i : Bool) : target (n + 1) i = target n (!i) := by
  simp only [target]
  by_cases h : Odd n
  · have h' : ¬ Odd (n + 1) := by rwa [Nat.odd_add_one, not_not]
    simp [h, h']
  · have h' : Odd (n + 1) := by rwa [Nat.odd_add_one]
    simp [h, h']

private lemma target_false (n : ℕ) : target n false = decide (Odd n) := by
  simp only [target]
  by_cases h : Odd n <;> simp [h]

private lemma measurableSet_goodSet (a b : ℝ) (n : ℕ) (i : Bool) (R U : ℝ) :
    MeasurableSet (goodSet a b n i R U) := by
  have hAnti : MeasurableSet {y : Fin n → ℝ | Antitone y} := by
    have : {y : Fin n → ℝ | Antitone y} =
        ⋂ p : Fin n × Fin n, if p.1 ≤ p.2 then {y : Fin n → ℝ | y p.2 ≤ y p.1} else Set.univ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hy p
        split_ifs with hle
        · exact hy hle
        · trivial
      · intro hy k l hkl
        have := hy (k, l)
        simpa [hkl] using this
    rw [this]
    refine MeasurableSet.iInter fun p => ?_
    split_ifs
    · exact isClosed_le (continuous_apply p.2) (continuous_apply p.1) |>.measurableSet
    · exact MeasurableSet.univ
  have hBnd : MeasurableSet {y : Fin n → ℝ | ∀ k : Fin n, 2 ≤ exp (y k) ∧ exp (y k) ≤ U} := by
    have : {y : Fin n → ℝ | ∀ k : Fin n, 2 ≤ exp (y k) ∧ exp (y k) ≤ U} =
        ⋂ k : Fin n, ({y : Fin n → ℝ | 2 ≤ exp (y k)} ∩ {y : Fin n → ℝ | exp (y k) ≤ U}) := by
      ext y; simp
    rw [this]
    refine MeasurableSet.iInter fun k => MeasurableSet.inter ?_ ?_
    · exact (isClosed_le continuous_const (continuous_exp.comp (continuous_apply k))).measurableSet
    · exact (isClosed_le (continuous_exp.comp (continuous_apply k)) continuous_const).measurableSet
  have hEven : MeasurableSet {y : Fin n → ℝ | ∀ k : Fin n, decide (Odd k.val) = !i →
      2 * exp (y k) ≤ R - ∑ m ∈ Finset.univ.filter (· ≤ k), exp (y m)} := by
    have : {y : Fin n → ℝ | ∀ k : Fin n, decide (Odd k.val) = !i →
        2 * exp (y k) ≤ R - ∑ m ∈ Finset.univ.filter (· ≤ k), exp (y m)} =
        ⋂ k : Fin n, if decide (Odd k.val) = !i then
          {y : Fin n → ℝ | 2 * exp (y k) ≤ R - ∑ m ∈ Finset.univ.filter (· ≤ k), exp (y m)}
        else Set.univ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hy k; split_ifs with hk; exact hy k hk; trivial
      · intro hy k hk; have := hy k; simpa [hk] using this
    rw [this]
    refine MeasurableSet.iInter fun k => ?_
    split_ifs
    · refine (isClosed_le ?_ ?_).measurableSet
      · exact continuous_const.mul (continuous_exp.comp (continuous_apply k))
      · exact continuous_const.sub (continuous_finset_sum _ fun m _ => continuous_exp.comp (continuous_apply m))
    · exact MeasurableSet.univ
  have hIcc : MeasurableSet {y : Fin n → ℝ | (R - ∑ k : Fin n, exp (y k)) ∈ Set.Icc a b} := by
    have hcont : Continuous (fun y : Fin n → ℝ => R - ∑ k : Fin n, exp (y k)) :=
      continuous_const.sub (continuous_finset_sum _ fun k _ => continuous_exp.comp (continuous_apply k))
    exact measurableSet_Icc.preimage hcont.measurable
  exact hAnti.inter (hBnd.inter (hEven.inter hIcc))

private lemma sum_filter_le_succ {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin n) :
    ∑ m ∈ Finset.univ.filter (· ≤ k.succ), f m =
      f 0 + ∑ m ∈ Finset.univ.filter (· ≤ k), f m.succ := by
  have h1 : ∑ m ∈ Finset.univ.filter (· ≤ k.succ), f m =
      ∑ m : Fin (n + 1), if m ≤ k.succ then f m else 0 := by
    rw [Finset.sum_filter]
  have h2 : ∑ m ∈ Finset.univ.filter (· ≤ k), f m.succ =
      ∑ m : Fin n, if m ≤ k then f m.succ else 0 := by
    rw [Finset.sum_filter]
  rw [h1, h2, Fin.sum_univ_succ]
  simp only [Fin.zero_le, ↓reduceIte, Fin.succ_le_succ_iff]

private lemma sum_filter_le_zero {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ m ∈ Finset.univ.filter (· ≤ (0 : Fin (n + 1))), f m = f 0 := by
  have : Finset.univ.filter (· ≤ (0 : Fin (n + 1))) = {0} := by
    ext m
    simp [Fin.le_zero_iff]
  rw [this, Finset.sum_singleton]

private lemma antitone_cons_iff {n : ℕ} (y0 : ℝ) (y' : Fin n → ℝ) :
    Antitone (Fin.cons y0 y' : Fin (n + 1) → ℝ) ↔ Antitone y' ∧ ∀ k : Fin n, y' k ≤ y0 := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun k => ?_⟩
    · simpa using h (Fin.succ_le_succ_iff.mpr hab)
    · simpa using h (Fin.zero_le k.succ)
  · rintro ⟨h', htop⟩ a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases ?_ (fun b' => ?_) b
      · intro _; simp
      · intro _; simpa using htop b'
    · refine Fin.cases ?_ (fun b' => ?_) b
      · intro hab; exfalso; exact (Fin.succ_ne_zero a') (Fin.le_zero_iff.mp hab)
      · intro hab; exact h' (Fin.succ_le_succ_iff.mp hab)

private lemma fiber_goodSet (a b : ℝ) (n : ℕ) (i : Bool) (R U y0 : ℝ) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    {y' : Fin n → ℝ | e.symm (y0, y') ∈ goodSet a b (n + 1) i R U} =
      if 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0) then
        goodSet a b n (!i) (R - exp y0) (exp y0)
      else ∅ := by
  intro e
  have he_eq : ∀ y' : Fin n → ℝ, e.symm (y0, y') = Fin.cons (α := fun _ => ℝ) y0 y' := by
    intro y'
    funext k
    change (Fin.insertNth (α := fun _ => ℝ) 0 y0 y') k = Fin.cons (α := fun _ => ℝ) y0 y' k
    rw [Fin.insertNth_zero]
    rfl
  split_ifs with hy0
  · obtain ⟨h2, hU, hcond⟩ := hy0
    ext y'
    simp only [Set.mem_setOf_eq, he_eq, goodSet]
    constructor
    · rintro ⟨hAnti, hBnd, hEven, hIcc⟩
      rw [antitone_cons_iff] at hAnti
      refine ⟨hAnti.1, ?_, ?_, ?_⟩
      · intro k
        have hk := hBnd k.succ
        simp only [Fin.cons_succ] at hk
        exact ⟨hk.1, Real.exp_le_exp.mpr (hAnti.2 k)⟩
      · intro k hk
        have hk' : decide (Odd k.succ.val) = !i := by
          simp only [Fin.val_succ, Nat.odd_add_one]
          cases hi : i <;> simp_all
        have hE := hEven k.succ hk'
        simp only [Fin.cons_succ] at hE
        rw [sum_filter_le_succ] at hE
        simp only [Fin.cons_zero, Fin.cons_succ] at hE
        linarith
      · rw [Fin.sum_univ_succ] at hIcc
        simp only [Fin.cons_zero, Fin.cons_succ] at hIcc
        simpa [sub_sub] using hIcc
    · rintro ⟨hAnti', hBnd', hEven', hIcc'⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [antitone_cons_iff]
        exact ⟨hAnti', fun k => Real.exp_le_exp.mp (hBnd' k).2⟩
      · intro k
        refine Fin.cases ?_ (fun k' => ?_) k
        · simpa using ⟨h2, hU⟩
        · simp only [Fin.cons_succ]
          exact ⟨(hBnd' k').1, (hBnd' k').2.trans hU⟩
      · intro k
        refine Fin.cases ?_ (fun k' => ?_) k
        · intro hk
          have hi : i = true := by
            cases i
            · exfalso; simp at hk
            · rfl
          rw [sum_filter_le_zero]
          simpa using hcond hi
        · intro hk
          simp only [Fin.cons_succ]
          rw [sum_filter_le_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hk' : decide (Odd k'.val) = !(!i) := by
            simp only [Fin.val_succ, Nat.odd_add_one] at hk
            cases hi : i <;> simp_all
          have hE := hEven' k' hk'
          linarith
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        simpa [sub_sub] using hIcc'
  · ext y'
    simp only [Set.mem_setOf_eq, he_eq, Set.mem_empty_iff_false, iff_false, goodSet]
    rintro ⟨_, hBnd, hEven, _⟩
    apply hy0
    refine ⟨?_, ?_, ?_⟩
    · exact (hBnd 0).1
    · exact (hBnd 0).2
    · intro hi
      have hk : decide (Odd (0 : Fin (n + 1)).val) = !i := by simp [hi]
      have hE := hEven 0 hk
      rw [sum_filter_le_zero] at hE
      simpa using hE

private lemma volume_goodSet_succ (a b : ℝ) (n : ℕ) (i : Bool) (R U : ℝ) :
    volume (goodSet a b (n + 1) i R U) =
      ∫⁻ y0 in {y0 : ℝ | 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)},
        volume (goodSet a b n (!i) (R - exp y0) (exp y0)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hE : MeasurableSet (goodSet a b (n + 1) i R U) :=
    measurableSet_goodSet a b (n + 1) i R U
  have hpre : MeasurableSet (e.symm ⁻¹' goodSet a b (n + 1) i R U) :=
    hE.preimage e.symm.measurable
  have hvol : volume (goodSet a b (n + 1) i R U) =
      (volume.prod volume) (e.symm ⁻¹' goodSet a b (n + 1) i R U) := by
    rw [← hmp.symm.measure_preimage hE.nullMeasurableSet]
  rw [hvol, Measure.prod_apply hpre]
  let S : Set ℝ := {y0 : ℝ | 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {y0 : ℝ | 2 ≤ exp y0} :=
      (isClosed_le continuous_const continuous_exp).measurableSet
    have h2 : MeasurableSet {y0 : ℝ | exp y0 ≤ U} :=
      (isClosed_le continuous_exp continuous_const).measurableSet
    have h3 : MeasurableSet {y0 : ℝ | i = true → 2 * exp y0 ≤ R - exp y0} := by
      cases i
      · simp [MeasurableSet.univ]
      · simp only [true_implies]
        exact (isClosed_le (continuous_const.mul continuous_exp)
          (continuous_const.sub continuous_exp)).measurableSet
    exact h1.inter (h2.inter h3)
  rw [← lintegral_indicator hS]
  congr 1
  funext y0
  change volume {y' : Fin n → ℝ | e.symm (y0, y') ∈ goodSet a b (n + 1) i R U} = _
  rw [fiber_goodSet]
  by_cases hy0 : y0 ∈ S
  · rw [Set.indicator_of_mem hy0,
      if_pos (show 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0) from hy0)]
  · rw [Set.indicator_of_notMem hy0,
      if_neg (show ¬ (2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)) from hy0),
      measure_empty]

private lemma main_ind (q : Bool → ℕ → Bool → ℝ → ℝ → ℝ≥0∞) (a b : ℝ)
    (hrec : ∀ j n i s R, (if i = true then (95 : ℝ) / 100 else 198 / 100) ≤ s → 0 < R →
      q j 0 i s R = (if i = j ∧ R ∈ Set.Icc a b ∧ 2 * s < R then 1 else 0) ∧
      q j (n + 1) i s R =
        ∫⁻ t in Set.Ici (if i then max 2 (s - 1) else s - 1), ENNReal.ofReal (1 / (t + 1)) *
          q j n (!i) t (R * t / (t + 1)))
    (j : Bool) :
    ∀ n : ℕ, ∀ (i : Bool) (R U : ℝ),
      0 < U → 0 < R → (if i = true then (95 : ℝ) / 100 else 198 / 100) ≤ R / U →
      q j n i (R / U) R =
        if target n i = j ∧ 2 < U then volume (goodSet a b n i R U) else 0 := by
  intro n
  induction n with
  | zero =>
    intro i R U hU hR hs
    rw [(hrec j 0 i (R / U) R hs hR).1, target_zero]
    have h2 : (2 * (R / U) < R) ↔ (2 < U) := by
      rw [mul_div_assoc', div_lt_iff₀ hU]
      constructor <;> intro h <;> nlinarith
    simp only [h2]
    by_cases hcond : i = j ∧ 2 < U
    · rcases hcond with ⟨rfl, h2U⟩
      simp only [h2U, and_true, true_and, ↓reduceIte]
      by_cases hIcc : R ∈ Set.Icc a b
      · simp only [hIcc, ↓reduceIte]
        have hgs : goodSet a b 0 i R U = Set.univ := by
          ext y
          simp only [goodSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          refine ⟨fun x _ _ => Fin.elim0 x, fun k => Fin.elim0 k, fun k => Fin.elim0 k, ?_⟩
          simpa using hIcc
        rw [hgs]
        change (1 : ℝ≥0∞) = (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ
        simp [Measure.pi_univ]
      · simp only [hIcc, ↓reduceIte]
        have hgs : goodSet a b 0 i R U = ∅ := by
          ext y
          simp [goodSet, hIcc]
        rw [hgs, measure_empty]
    · have hcond' : ¬ (i = j ∧ R ∈ Set.Icc a b ∧ 2 < U) := fun h => hcond ⟨h.1, h.2.2⟩
      rw [if_neg hcond', if_neg hcond]
  | succ n ih =>
    intro i R U hU hR hs
    rw [(hrec j n i (R / U) R hs hR).2]
    let L : ℝ := if i then max 2 (R / U - 1) else R / U - 1
    have ht_dom : ∀ t ∈ Set.Ici L,
        (if (!i) = true then (95 : ℝ) / 100 else 198 / 100) ≤ t ∧ 0 < t ∧ 0 < t + 1 := by
      intro t ht
      simp only [Set.mem_Ici, L] at ht
      cases i
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hs ht ⊢
        exact ⟨by linarith, by linarith, by linarith⟩
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hs ht ⊢
        have h2 : (2 : ℝ) ≤ t := (le_max_left 2 _).trans ht
        exact ⟨by linarith, by linarith, by linarith⟩
    have hstep : ∫⁻ t in Set.Ici L, ENNReal.ofReal (1 / (t + 1)) *
        q j n (!i) t (R * t / (t + 1)) =
      ∫⁻ t in Set.Ici L, ENNReal.ofReal (1 / (t + 1)) *
        (if target n (!i) = j ∧ 2 < R / (t + 1) then
          volume (goodSet a b n (!i) (R * t / (t + 1)) (R / (t + 1))) else 0) := by
      refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      obtain ⟨ht_lo, ht_pos, ht1_pos⟩ := ht_dom t ht
      have hU' : 0 < R / (t + 1) := div_pos hR ht1_pos
      have hR' : 0 < R * t / (t + 1) := div_pos (mul_pos hR ht_pos) ht1_pos
      have hratio : (R * t / (t + 1)) / (R / (t + 1)) = t := by
        field_simp [hR.ne', ht1_pos.ne']
      have hih := ih (!i) (R * t / (t + 1)) (R / (t + 1)) hU' hR' (by rwa [hratio])
      rw [hratio] at hih
      rw [hih]
    rw [hstep, target_succ]
    by_cases htj : target n (!i) = j
    · by_cases h2U : 2 < U
      · simp only [htj, h2U, and_self, true_and, ↓reduceIte]
        have hT_eq : {t : ℝ | t ∈ Set.Ici L ∧ 2 < R / (t + 1)} = Set.Ico L (R / 2 - 1) := by
          ext t
          simp only [Set.mem_setOf_eq, Set.mem_Ici, Set.mem_Ico]
          constructor
          · rintro ⟨htL, h2t⟩
            have ht1 : 0 < t + 1 := (ht_dom t htL).2.2
            rw [lt_div_iff₀ ht1] at h2t
            exact ⟨htL, by linarith⟩
          · rintro ⟨htL, htR⟩
            have ht1 : 0 < t + 1 := (ht_dom t htL).2.2
            refine ⟨htL, ?_⟩
            rw [lt_div_iff₀ ht1]
            linarith
        have hcut : ∫⁻ t in Set.Ici L, ENNReal.ofReal (1 / (t + 1)) *
            (if 2 < R / (t + 1) then volume (goodSet a b n (!i) (R * t / (t + 1)) (R / (t + 1))) else 0) =
          ∫⁻ t in Set.Ico L (R / 2 - 1), ENNReal.ofReal (1 / (t + 1)) *
            volume (goodSet a b n (!i) (R * t / (t + 1)) (R / (t + 1))) := by
          rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ico]
          congr 1
          funext t
          by_cases htL : t ∈ Set.Ici L
          · by_cases h2t : 2 < R / (t + 1)
            · have htmem : t ∈ Set.Ico L (R / 2 - 1) := by
                rw [← hT_eq]; exact ⟨htL, h2t⟩
              simp [Set.indicator_of_mem htL, Set.indicator_of_mem htmem, h2t]
            · have htmem : t ∉ Set.Ico L (R / 2 - 1) := by
                rw [← hT_eq]; intro h; exact h2t h.2
              simp [Set.indicator_of_mem htL, Set.indicator_of_notMem htmem, h2t]
          · have htmem : t ∉ Set.Ico L (R / 2 - 1) := fun h => htL h.1
            simp [Set.indicator_of_notMem htL, Set.indicator_of_notMem htmem]
        rw [hcut]
        -- Change of variables: φ(y0) = R * exp (-y0) - 1
        let φ : ℝ → ℝ := fun y0 => R * exp (-y0) - 1
        let S₀ : Set ℝ := {y0 : ℝ | 2 < exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)}
        let S : Set ℝ := {y0 : ℝ | 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)}
        have hS₀_meas : MeasurableSet S₀ := by
          have h1 : MeasurableSet {y0 : ℝ | 2 < exp y0} :=
            (isOpen_lt continuous_const continuous_exp).measurableSet
          have h2 : MeasurableSet {y0 : ℝ | exp y0 ≤ U} :=
            (isClosed_le continuous_exp continuous_const).measurableSet
          have h3 : MeasurableSet {y0 : ℝ | i = true → 2 * exp y0 ≤ R - exp y0} := by
            cases i
            · simp [MeasurableSet.univ]
            · simp only [true_implies]
              exact (isClosed_le (continuous_const.mul continuous_exp)
                (continuous_const.sub continuous_exp)).measurableSet
          exact h1.inter (h2.inter h3)
        have himg : φ '' S₀ = Set.Ico L (R / 2 - 1) := by
          ext t
          simp only [Set.mem_image, Set.mem_Ico, S₀, Set.mem_setOf_eq, φ]
          constructor
          · rintro ⟨y0, ⟨h2y, hyU, hyi⟩, rfl⟩
            have hexp : 0 < exp y0 := exp_pos y0
            have hinv : R * exp (-y0) = R / exp y0 := by rw [exp_neg, div_eq_mul_inv]
            refine ⟨?_, ?_⟩
            · simp only [L]
              cases i
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have : R / U ≤ R / exp y0 := div_le_div_of_nonneg_left hR.le hexp hyU
                linarith
              · simp only [↓reduceIte]
                have h1 : R / U ≤ R / exp y0 := div_le_div_of_nonneg_left hR.le hexp hyU
                have h2 : (3 : ℝ) ≤ R / exp y0 := by
                  rw [le_div_iff₀ hexp]; linarith [hyi rfl]
                exact max_le (by linarith) (by linarith)
            · have : R / exp y0 < R / 2 := div_lt_div_of_pos_left hR (by norm_num) h2y
              linarith
          · rintro ⟨htL, htR⟩
            have ht1 : 0 < t + 1 := (ht_dom t htL).2.2
            have hxpos : 0 < R / (t + 1) := div_pos hR ht1
            refine ⟨Real.log (R / (t + 1)), ?_, ?_⟩
            · rw [Real.exp_log hxpos]
              refine ⟨?_, ?_, ?_⟩
              · rw [lt_div_iff₀ ht1]; linarith
              · rw [div_le_iff₀ ht1]
                have hRU : R / U - 1 ≤ t := by
                  simp only [L] at htL
                  cases i
                  · simpa using htL
                  · exact (le_max_right 2 _).trans htL
                have hRU' : R / U ≤ t + 1 := by linarith
                have := (div_le_iff₀ hU).mp hRU'
                linarith
              · intro hi
                subst hi
                simp only [L, ↓reduceIte] at htL
                have h2t : (2 : ℝ) ≤ t := (le_max_left 2 _).trans htL
                have : 3 * (R / (t + 1)) ≤ R := by
                  rw [mul_div_assoc', div_le_iff₀ ht1]
                  nlinarith
                linarith
            · rw [Real.exp_neg, Real.exp_log hxpos]
              field_simp [hR.ne', ht1.ne']
              ring
        have hderiv : ∀ y0 ∈ S₀, HasDerivWithinAt φ (-(R * exp (-y0))) S₀ y0 := by
          intro y0 _
          have h1 : HasDerivAt (fun x : ℝ => -x) (-1) y0 := (hasDerivAt_id y0).neg
          have h2 : HasDerivAt (fun x : ℝ => exp (-x)) (exp (-y0) * (-1)) y0 :=
            (hasDerivAt_exp (-y0)).comp y0 h1
          have h3 : HasDerivAt (fun x : ℝ => R * exp (-x) - 1) (R * (exp (-y0) * (-1))) y0 :=
            (h2.const_mul R).sub_const 1
          have h4 : R * (exp (-y0) * (-1)) = -(R * exp (-y0)) := by ring
          rw [h4] at h3
          exact h3.hasDerivWithinAt
        have hinj : Set.InjOn φ S₀ := by
          intro x _ y _ hxy
          dsimp [φ] at hxy
          have h1 : R * exp (-x) = R * exp (-y) := by linarith
          have h2 : exp (-x) = exp (-y) := mul_left_cancel₀ hR.ne' h1
          have h3 : -x = -y := Real.exp_injective h2
          linarith
        rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul hS₀_meas hderiv hinj]
        have hsimp : ∫⁻ y0 in S₀, ENNReal.ofReal |-(R * exp (-y0))| *
            (ENNReal.ofReal (1 / (φ y0 + 1)) *
              volume (goodSet a b n (!i) (R * φ y0 / (φ y0 + 1)) (R / (φ y0 + 1)))) =
          ∫⁻ y0 in S₀, volume (goodSet a b n (!i) (R - exp y0) (exp y0)) := by
          refine setLIntegral_congr_fun hS₀_meas fun y0 _ => ?_
          have hpos : 0 < R * exp (-y0) := mul_pos hR (exp_pos (-y0))
          have hφ1 : φ y0 + 1 = R * exp (-y0) := by dsimp [φ]; ring
          have hR' : R * φ y0 / (φ y0 + 1) = R - exp y0 := by
            rw [hφ1]
            dsimp [φ]
            have hexp : exp (-y0) * exp y0 = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
            field_simp [hR.ne', (exp_pos (-y0)).ne']
            nlinarith [hexp]
          have hU' : R / (φ y0 + 1) = exp y0 := by
            rw [hφ1, exp_neg]
            field_simp [hR.ne', (exp_pos y0).ne']
          rw [hR', hU', abs_neg, abs_of_pos hpos, hφ1, ← mul_assoc,
            ← ENNReal.ofReal_mul hpos.le, mul_one_div_cancel hpos.ne',
            ENNReal.ofReal_one, one_mul]
        rw [hsimp, volume_goodSet_succ]
        -- S and S₀ differ only at {Real.log 2}, which has measure 0!
        have hdiff : S =ᵐ[volume] S₀ := by
          refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr (measure_singleton (Real.log 2))) ?_
          intro y0 hy0
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy0
          have hne : exp y0 ≠ 2 := by
            intro heq
            apply hy0
            rw [← Real.log_exp y0, heq]
          change (y0 ∈ S) = (y0 ∈ S₀)
          apply propext
          simp only [S, S₀, Set.mem_setOf_eq]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨lt_of_le_of_ne h1 hne.symm, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1.le, h2, h3⟩
        exact setLIntegral_congr hdiff.symm
      · simp only [htj, h2U, true_and, and_false, ↓reduceIte]
        have hzero : ∀ t ∈ Set.Ici L, ENNReal.ofReal (1 / (t + 1)) *
            (if 2 < R / (t + 1) then
              volume (goodSet a b n (!i) (R * t / (t + 1)) (R / (t + 1))) else 0) = 0 := by
          intro t ht
          have ht1 : 0 < t + 1 := (ht_dom t ht).2.2
          have hRU : R / U - 1 ≤ t := by
            simp only [Set.mem_Ici, L] at ht
            cases i
            · simpa using ht
            · exact (le_max_right 2 _).trans ht
          have hle : R / (t + 1) ≤ U := by
            rw [div_le_iff₀ ht1]
            have := (div_le_iff₀ hU).mp (show R / U ≤ t + 1 by linarith)
            linarith
          have hnot : ¬ (2 < R / (t + 1)) := by linarith
          simp [hnot]
        rw [setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero]
    · simp only [htj, false_and, ↓reduceIte, mul_zero, lintegral_zero]

end OMA.Erdos687ShellVolume

theorem Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_case2Proof :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro q a b hrec j n R U h2U hR hs
  have hU : 0 < U := by linarith
  have h := OMA.Erdos687ShellVolume.main_ind q a b hrec j n false R U hU hR (by simpa using hs)
  rw [OMA.Erdos687ShellVolume.target_false] at h
  rw [h]
  simp only [h2U, and_true]
  congr 2
  ext y
  simp only [OMA.Erdos687ShellVolume.goodSet, Set.mem_setOf_eq, Bool.not_false]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun k hk => h3 k ?_, h4⟩
    have : Odd k.val := by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at hk
    simp [this]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun k hk => h3 k ?_, h4⟩
    have : Odd k.val := by simpa using hk
    rwa [Nat.even_add_one, Nat.not_even_iff_odd]


theorem Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_case2Proof : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.main Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_case1Proof Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_case2Proof

end OMACombCase2


theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 :=
  OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.main OMACombCase1.Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_case1Proof OMACombCase2.Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_case2Proof
