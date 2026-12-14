import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 (the Möbius polynomial flow).

This ports Zhang's Lean development `EHP` (arXiv:2611.12830, written for Lean 4.35.0) to Lean 4.33.1
and the pinned Mathlib. Only the declarations in the dependency closure of the cited theorems are
kept, in the import order of `EHP`, with comments removed. The cited theorem is
`q116`: the coefficient vector of a centered monic polynomial of
degree n with critical values in the closed unit disk is the initial value of a holomorphic
ODE on the unit disk whose solution stays centered and monic of degree n.
The final theorem `OMA.solution` restates the result with Mathlib notions only.
-/
noncomputable section
section
open Polynomial
namespace EHP
def q0 (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
theorem q1 (p : ℂ[X]) (hp : p ≠ 0) (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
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
      exact hζ ((mem_roots hp).mpr (hcrit ζ ((mem_roots hp').mp h)))
    simp [hζ, hζ']
theorem q2 (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
  classical
  have hsum := q1 p hp.ne_zero hn hcrit
  have hcard := congrArg Multiset.card hsum
  rw [Multiset.card_add,
    ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    natDegree_derivative] at hcard
  have hone : p.roots.dedup.card = 1 := by omega
  obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hone
  have hroots : p.roots = Multiset.replicate p.roots.card z₀ := by
    apply Multiset.eq_replicate_card.mpr
    intro z hz
    have hd : z ∈ p.roots.dedup := Multiset.mem_dedup.mpr hz
    rw [hz₀] at hd
    exact Multiset.mem_singleton.mp hd
  refine ⟨z₀, ?_⟩
  calc
    p = (p.roots.map fun z => X - C z).prod :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = (X - C z₀) ^ p.roots.card := by rw [hroots]; simp
    _ = (X - C z₀) ^ p.natDegree := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
theorem q3 (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (v : ℂ) (hv : ∀ ζ : ℂ, q0 p ζ → p.eval ζ = v) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
  have hq : (p - C v).Monic := by
    exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
  have hnq : 0 < (p - C v).natDegree := by simpa using hn
  have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ → (p - C v).IsRoot ζ := by
    intro ζ hζ
    have hpc : q0 p ζ := by simpa [q0, IsRoot.def] using hζ
    simp [IsRoot.def, hv ζ hpc]
  obtain ⟨z₀, hz₀⟩ := q2 (p - C v) hq hnq hc
  refine ⟨z₀, ?_⟩
  simpa using (sub_eq_iff_eq_add.mp hz₀)
end EHP
end
section
open Polynomial
namespace EHP
def q4 (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
end EHP
end
section
open Polynomial
namespace EHP
theorem q5 (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : q4 p) (v : ℂ)
    (hv : ∀ ζ : ℂ, q0 p ζ → p.eval ζ = v) :
    p = X ^ p.natDegree + C v := by
  have hnpos : 0 < p.natDegree := by omega
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  obtain ⟨z₀, hz₀⟩ := q3 p hp hnpos v hv
  have hsub : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
  change p.coeff (p.natDegree - 1) = 0 at hc
  have hnext : (p - C v).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simpa using hnpos), natDegree_sub_C,
      coeff_sub, coeff_C]
    simp [show p.natDegree - 1 ≠ 0 by omega, hc]
  have hh := congrArg Polynomial.nextCoeff hsub
  rw [hnext, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
    nsmul_eq_mul] at hh
  have hz : z₀ = 0 := by
    have hmul : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
    exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn₀)
  simpa [hz] using hz₀
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem q6 (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hP : ∀ k, (P k).Monic)
    (hdeg : ∀ k, (P k).natDegree = p.natDegree)
    (hcoeff : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {a : ℂ} (ha : p.eval a = 0) :
    ∃ z : ℕ → ℂ, (∀ k, (P k).eval (z k) = 0) ∧ Tendsto z atTop (𝓝 a) := by
  classical
  let e : ℕ → (Fin (p.natDegree + 1) → ℂ) :=
    fun k j => (P k).coeff j - p.coeff j
  let δ : ℕ → ℝ := fun k => ‖e k‖ + 1 / ((k : ℝ) + 1)
  have hδpos : ∀ k, 0 < δ k := by
    intro k
    dsimp [δ]
    positivity
  have he : Tendsto e atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [e] using (hcoeff j).sub (tendsto_const_nhds (x := p.coeff j))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using he.norm.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hclose : ∀ k j, ‖(P k).coeff j - p.coeff j‖ < δ k := by
    intro k j
    by_cases hj : j < p.natDegree + 1
    · have hle : ‖(P k).coeff j - p.coeff j‖ ≤ ‖e k‖ :=
        norm_le_pi_norm (e k) ⟨j, hj⟩
      exact hle.trans_lt (lt_add_of_pos_right _ (by positivity))
    · have hlt : p.natDegree < j := by omega
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg k]; exact hlt),
        coeff_eq_zero_of_natDegree_lt hlt, sub_self, norm_zero]
      exact hδpos k
  have hx : ∀ k, ∃ z ∈ (P k).roots,
      ‖a - z‖ < ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1 := by
    intro k
    exact exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hδpos k) ha hp (hP k)
      (hdeg k) (hclose k) (IsAlgClosed.splits _)
  choose z hz hb using hx
  refine ⟨z, fun k => (mem_roots (hP k).ne_zero).mp (hz k), ?_⟩
  have hn : p.natDegree ≠ 0 := by
    intro h
    have hp1 := (hp.natDegree_eq_zero).mp h
    simp [hp1] at ha
  have hpow : 0 < (p.natDegree : ℝ)⁻¹ := by positivity
  have hbzero : Tendsto
      (fun k => ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1)
      atTop (𝓝 0) := by
    have hm : Tendsto (fun k => ((p.natDegree : ℝ) + 1) * δ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (p.natDegree : ℝ) + 1)).mul hδ
    have h := (Real.continuousAt_rpow_const 0 (p.natDegree : ℝ)⁻¹
      (Or.inr hpow.le)).tendsto.comp hm
    simpa [Real.zero_rpow hpow.ne'] using h.mul_const (max ‖a‖ 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa [norm_sub_rev] using (hb k).le)
    hbzero
theorem q7 (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (z : ℕ → ℂ) (a : ℂ) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun k => (P k).eval (z k)) atTop (𝓝 (p.eval a)) := by
  have he : ∀ k, (P k).eval (z k) =
      ∑ j ∈ Finset.range (n + 1), (P k).coeff j * z k ^ j :=
    fun k => eval_eq_sum_range' ((hP k).trans_lt (Nat.lt_succ_self n)) _
  simp_rw [he, eval_eq_sum_range' (hp.trans_lt (Nat.lt_succ_self n))]
  exact tendsto_finsetSum _ fun j _ => (hc j).mul (hz.pow j)
def q8 (p : ℂ[X]) : ℂ[X] :=
  C (p.natDegree : ℂ)⁻¹ * p.derivative
theorem q9 (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (q8 p).Monic := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [q8, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]
theorem q10 (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (q8 p).natDegree = p.natDegree - 1 := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [q8, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]
theorem q11 (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    (q8 p).eval ζ = 0 ↔ q0 p ζ := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [q8, q0, hnz]
theorem q12 (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {ζ : ℂ} (hζ : q0 p ζ) :
    ∃ z : ℕ → ℂ, (∀ k, q0 (P k) (z k)) ∧ Tendsto z atTop (𝓝 ζ) := by
  have hkn : ∀ k, 0 < (P k).natDegree := fun k => by rw [hd k]; exact hn
  obtain ⟨z, hz, hlim⟩ := q6
    (q8 p) (fun k => q8 (P k))
    (q9 p hp hn)
    (fun k => q9 (P k) (hP k) (hkn k))
    (fun k => by rw [q10 _ (hkn k),
      q10 _ hn, hd k])
    (fun j => by
      simp only [q8, coeff_C_mul, coeff_derivative, hd]
      exact tendsto_const_nhds.mul ((hc (j + 1)).mul tendsto_const_nhds))
    ((q11 p hn ζ).mpr hζ)
  exact ⟨z, fun k => (q11 (P k) (hkn k) (z k)).mp (hz k),
    hlim⟩
theorem q13 (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (m : ℝ) (hlimM : Tendsto M atTop (𝓝 m))
    (hM : ∀ k ζ, q0 (P k) ζ → ‖(P k).eval ζ‖ ≤ M k)
    {ζ : ℂ} (hζ : q0 p ζ) : ‖p.eval ζ‖ ≤ m := by
  obtain ⟨z, hz, hlim⟩ := q12
    p P hp hn hP hd hc hζ
  have he := q7 P p p.natDegree
    (fun k => (hd k).le) le_rfl hc z ζ hlim
  exact le_of_tendsto_of_tendsto he.norm hlimM
    (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))
theorem q14 (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 2 ≤ p.natDegree) (hcenter : q4 p)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (hlimM : Tendsto M atTop (𝓝 0))
    (hM : ∀ k ζ, q0 (P k) ζ → ‖(P k).eval ζ‖ ≤ M k) :
    p = X ^ p.natDegree := by
  have hcrit : ∀ ζ, q0 p ζ → p.eval ζ = 0 := by
    intro ζ hζ
    exact norm_eq_zero.mp (le_antisymm
      (q13 p P hp (by omega) hP hd hc M 0
        hlimM hM hζ) (norm_nonneg _))
  simpa using q5 p hp hn hcenter 0 hcrit
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def q15 (n : ℕ) (a : Fin n → ℂ) : ℂ[X] :=
  X ^ n + Polynomial.ofFn n a
theorem q16 (n : ℕ) (a : Fin n → ℂ) :
    (q15 n a).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem q17 (n : ℕ) (a : Fin n → ℂ) :
    (q15 n a).natDegree = n := by
  rw [q15, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem q18 (n : ℕ) (a : Fin n → ℂ) (j : Fin n) :
    (q15 n a).coeff j = a j := by
  simp [q15, coeff_X_pow, j.isLt.ne, Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt]
theorem q19 (n : ℕ) (a : Fin n → ℂ) (j : ℕ)
    (hj : n ≤ j) :
    (q15 n a).coeff j = if j = n then 1 else 0 := by
  simp [q15, Polynomial.ofFn_coeff_eq_zero_of_ge a hj, coeff_X_pow]
theorem q20 (n j : ℕ) :
    Continuous (fun a : Fin n → ℂ => (q15 n a).coeff j) := by
  by_cases hj : j < n
  · have he : (fun a : Fin n → ℂ => (q15 n a).coeff j) =
        fun a => a ⟨j, hj⟩ := by
      funext a
      exact q18 n a ⟨j, hj⟩
    rw [he]
    exact continuous_apply _
  · have he : (fun a : Fin n → ℂ => (q15 n a).coeff j) =
        fun _ => if j = n then 1 else 0 := by
      funext a
      exact q19 n a j (by omega)
    rw [he]
    exact continuous_const
theorem q21 (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) :
    q4 (q15 n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
  rw [q4, q17]
  exact congrArg (fun z : ℂ => z = 0)
    (q18 n a ⟨n - 1, by omega⟩) |>.to_iff
theorem q22 (n : ℕ) (a : Fin n → ℂ) :
    q15 n a = X ^ n ↔ a = 0 := by
  constructor
  · intro h
    funext j
    have hc := congrArg (fun p : ℂ[X] => p.coeff j) h
    rw [q18] at hc
    simpa [coeff_X_pow, j.isLt.ne] using hc
  · rintro rfl
    simp [q15]
theorem q23 (p : ℂ[X]) (hp : p.Monic) :
    q15 p.natDegree (Polynomial.toFn p.natDegree p) = p := by
  ext j
  by_cases hj : j < p.natDegree
  · rw [q18 _ _ ⟨j, hj⟩]
    rfl
  · rw [q19 _ _ j (by omega)]
    by_cases h : j = p.natDegree
    · subst j
      simp [hp.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [h]
def q24 (n : ℕ) (M : ℝ) : Set (Fin n → ℂ) :=
  {a | q4 (q15 n a) ∧
    ∀ ζ, q0 (q15 n a) ζ →
      ‖(q15 n a).eval ζ‖ ≤ M}
theorem q25 (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin n → ℂ,
      q4 (q15 n a) → ‖a‖ = 1 →
      ∃ ζ : ℂ, q0 (q15 n a) ζ ∧
        ε < ‖(q15 n a).eval ζ‖ := by
  classical
  by_contra! h
  have hex : ∀ k : ℕ, ∃ a : Fin n → ℂ,
      q4 (q15 n a) ∧ ‖a‖ = 1 ∧
      ∀ ζ, q0 (q15 n a) ζ →
        ‖(q15 n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    exact h (1 / ((k : ℝ) + 1)) (by positivity)
  choose a hac han hab using hex
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).tendsto_subseq
    (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
  have hcoeff : ∀ j, Tendsto
      (fun k => (q15 n (a (φ k))).coeff j) atTop
      (𝓝 ((q15 n v).coeff j)) :=
    fun j => (q20 n j).tendsto v |>.comp hlim
  have hcenter : q4 (q15 n v) := by
    change (q15 n v).coeff ((q15 n v).natDegree - 1) = 0
    rw [q17]
    have hz : ∀ k, (q15 n (a (φ k))).coeff (n - 1) = 0 := by
      intro k
      simpa [q4, q17] using hac (φ k)
    exact tendsto_nhds_unique (hcoeff (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  have heq : q15 n v = X ^ n := by
    have hvanish := q14
      (q15 n v) (fun k => q15 n (a (φ k)))
      (q16 n v) (by simpa only [q17])
      hcenter (fun k => q16 n (a (φ k)))
      (fun k => by simp only [q17]) hcoeff
      (fun k => 1 / ((φ k : ℝ) + 1))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (fun k => hab (φ k))
    simpa only [q17] using hvanish
  have hvzero := (q22 n v).mp heq
  simp [hvzero] at hv
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def q26 (n : ℕ) (s : ℝ) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (s : ℂ) ^ (n - j.val) * a j
@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n → ℂ) :
    q26 n 0 a = 0 := by
  funext j
  simp [q26, show n - j.val ≠ 0 by omega]
@[simp] theorem scaledCoefficients_one (n : ℕ) (a : Fin n → ℂ) :
    q26 n 1 a = a := by
  funext j
  simp [q26]
theorem q27 (n : ℕ) (a : Fin n → ℂ) :
    Continuous (fun s : ℝ => q26 n s a) := by
  apply continuous_pi
  intro j
  exact (Complex.continuous_ofReal.pow _).mul continuous_const
theorem q28 (n : ℕ) (hn : 0 < n) (s : ℝ) (a : Fin n → ℂ)
    (hc : q4 (q15 n a)) :
    q4 (q15 n (q26 n s a)) := by
  rw [q21 n hn] at hc ⊢
  simp [q26, hc]
theorem q29 (n : ℕ) (s : ℝ) (hs : s ≠ 0)
    (a : Fin n → ℂ) :
    q15 n (q26 n s a) =
      C ((s : ℂ) ^ n) * (q15 n a).comp (C (s : ℂ)⁻¹ * X) := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  ext j
  rw [coeff_C_mul, comp_C_mul_X_coeff]
  by_cases hj : j < n
  · rw [q18 n (q26 n s a) ⟨j, hj⟩,
      q18 n a ⟨j, hj⟩]
    simp only [q26, pow_sub₀ _ hsc hj.le, inv_pow]
    ring
  · rw [q19 n _ j (by omega),
      q19 n _ j (by omega)]
    split_ifs with h
    · subst j
      simp [inv_pow, pow_ne_zero n hsc]
    · simp
theorem q30 (n : ℕ) (s : ℝ) (hs : 0 < s)
    (a : Fin n → ℂ) (M : ℝ)
    (hM : ∀ ζ, q0 (q15 n a) ζ →
      ‖(q15 n a).eval ζ‖ ≤ M) :
    ∀ ζ, q0 (q15 n (q26 n s a)) ζ →
      ‖(q15 n (q26 n s a)).eval ζ‖ ≤ s ^ n * M := by
  intro ζ hζ
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [q0, q29 n s hs.ne',
    derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp] at hζ
  have hcrit : q0 (q15 n a) ((s : ℂ)⁻¹ * ζ) := by
    simpa [q0, hsc] using hζ
  rw [q29 n s hs.ne', eval_mul, eval_C, eval_comp,
    eval_mul, eval_C, eval_X, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (hM _ hcrit) (pow_nonneg hs.le n)
theorem q31 (n : ℕ) (a : Fin n → ℂ) (ha : 1 < ‖a‖) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ‖q26 n s a‖ = 1 := by
  have hcont := (q27 n a).norm
  have hm : (1 : ℝ) ∈ Set.Icc (‖q26 n 0 a‖) (‖q26 n 1 a‖) := by
    simp only [scaledCoefficients_zero, norm_zero, scaledCoefficients_one, Set.mem_Icc]
    exact ⟨by norm_num, ha.le⟩
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hcont.continuousOn hm
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, hs.2, he⟩
  intro hz
  simp [← hz] at he
theorem q32 (n : ℕ) (s : ℝ) (hs : 0 < s)
    (hs1 : s ≤ 1) (a : Fin n → ℂ) (hnorm : ‖q26 n s a‖ = 1) :
    ‖a‖ ≤ (s ^ n)⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hle := norm_le_pi_norm (q26 n s a) j
  rw [hnorm] at hle
  have hc : s ^ (n - j.val) * ‖a j‖ ≤ 1 := by
    simpa [q26, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs] using hle
  have hp : s ^ n ≤ s ^ (n - j.val) := pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le _ _)
  rw [inv_eq_one_div]
  apply (le_div_iff₀ (pow_pos hs n)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (a j))]
theorem q33 (n : ℕ) (hn : 2 ≤ n) (M : ℝ) :
    ∃ B : ℝ, ∀ a ∈ q24 n M, ‖a‖ ≤ B := by
  obtain ⟨ε, hε, hgap⟩ := q25 n hn
  refine ⟨max 1 (M / ε), ?_⟩
  intro a ha
  by_cases ha1 : ‖a‖ ≤ 1
  · exact ha1.trans (le_max_left _ _)
  · obtain ⟨s, hs, hs1, hnorm⟩ := q31 n a (lt_of_not_ge ha1)
    obtain ⟨ζ, hζ, hζgap⟩ := hgap (q26 n s a)
      (q28 n (by omega) s a ha.1) hnorm
    have hb := q30 n s hs a M ha.2 ζ hζ
    have hεM : ε < s ^ n * M := hζgap.trans_le hb
    have hinv : (s ^ n)⁻¹ ≤ M / ε := by
      apply (le_div_iff₀ hε).mpr
      apply (mul_le_mul_iff_right₀ (pow_pos hs n)).mp
      simpa [mul_assoc, mul_comm, mul_left_comm, pow_ne_zero n hs.ne'] using hεM.le
    exact (q32 n s hs hs1 a hnorm).trans
      (hinv.trans (le_max_right _ _))
end EHP
end
section
open Polynomial
namespace EHP
def q34 (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative
def q35 (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative
theorem q36 (p : ℂ[X]) :
    p ^ 2 = p.derivative * q34 p + q35 p := by
  exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm
theorem q37 (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (q35 p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa [q35, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd
end EHP
end
section
open Polynomial
namespace EHP
def q38 (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  X ^ n + Polynomial.ofFn n (fun j => MvPolynomial.X j)
theorem q39 (n : ℕ) : (q38 n).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
    (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem q40 (n : ℕ) : (q38 n).natDegree = n := by
  rw [q38, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt (fun j : Fin n =>
      (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
theorem q41 (n : ℕ) (a : Fin n → ℂ) :
    (q38 n).map (MvPolynomial.eval a) = q15 n a := by
  ext j
  by_cases hj : j < n
  · simp [q38, q15, coeff_X_pow, hj.ne,
      Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
  · simp [q38, q15,
      Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : n ≤ j)]
def q42 (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) * (q38 n).derivative
theorem q43 (n : ℕ) (hn : 0 < n) :
    (q42 n).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_derivative, (q39 n).leadingCoeff,
    q40, one_mul]
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ),
    ← map_mul, inv_mul_cancel₀ hnc, map_one]
theorem q44 (n : ℕ) (a : Fin n → ℂ) :
    (q42 n).map (MvPolynomial.eval a) =
      C (n : ℂ)⁻¹ * (q15 n a).derivative := by
  simp only [q42, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, ← derivative_map, q41]
theorem q45 (p q : ℂ[X]) (a : ℂ) (ha : a ≠ 0) :
    p % (C a * q) = p % q := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div, div_C_mul]
  congr 1
  rw [mul_assoc, mul_left_comm q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
def q46 (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  (G.map MvPolynomial.C).comp (q38 n) %ₘ q42 n
theorem q47 (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (q46 n G).map (MvPolynomial.eval a) =
      G.comp (q15 n a) % (q15 n a).derivative := by
  rw [q46, map_modByMonic _ (q43 n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, q41,
    q44]
  have hmon : (C (n : ℂ)⁻¹ * (q15 n a).derivative).Monic := by
    rw [← q44 n a]
    exact (q43 n hn).map (MvPolynomial.eval a)
  rw [modByMonic_eq_mod _ hmon]
  exact q45 _ _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
theorem q48 (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun a : Fin n → ℂ =>
        (G.comp (q15 n a) % (q15 n a).derivative).coeff j)
      Set.univ := by
  have h := AnalyticOnNhd.eval_mvPolynomial ((q46 n G).coeff j)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext a
  have he := congrArg (fun p : ℂ[X] => p.coeff j)
    (q47 n hn G a)
  simpa only [coeff_map] using he.symm
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem q49 (V : E → E) (hV : Differentiable ℂ V) (a : E) :
    ∃ F : ℕ → ℂ → E,
      (∀ z, F 0 z = a) ∧
      (∀ k, F k 0 = a) ∧
      (∀ k, Differentiable ℂ (F k)) ∧
      (∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z) := by
  let A := {f : ℂ → E // Differentiable ℂ f}
  have hex (f : A) : ∃ g : ℂ → E, g 0 = a ∧ ∀ z, HasDerivAt g (V (f.val z)) z := by
    obtain ⟨g, hg0, hg⟩ := (hV.comp f.property).isExactOn_univ.with_val_at 0 a
    exact ⟨g, hg0, fun z => hg z (Set.mem_univ z)⟩
  choose g hg0 hg using hex
  let next (f : A) : A := ⟨g f, fun z => (hg f z).differentiableAt⟩
  let initial : A := ⟨fun _ => a, differentiable_const a⟩
  let F (k : ℕ) : A := next^[k] initial
  have hnext (k : ℕ) : F (k + 1) = next (F k) := Function.iterate_succ_apply' next k initial
  refine ⟨fun k => (F k).val, (fun z => rfl), ?_, (fun k => (F k).property), ?_⟩
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      change (F (k + 1)).val 0 = a
      rw [hnext]
      exact hg0 (F k)
  · intro k z
    change HasDerivAt (F (k + 1)).val (V ((F k).val z)) z
    rw [hnext]
    exact hg (F k) z
theorem q50 (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M) :
    ∀ k z, ‖z‖ ≤ r → ‖F k z - a‖ ≤ R := by
  intro k
  induction k with
  | zero => simp [hinit, hR]
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv k w).hasDerivWithinAt)
      (fun w hw => hbound (F k w) (ih w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    rw [hzero, sub_zero] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hz hM).trans hsize)
theorem q51 (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M L : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∀ k z, ‖z‖ ≤ r → ‖F (k + 1) z - F k z‖ ≤ (M * r) * (L * r) ^ k := by
  have hrange := q50 V a F hinit hzero hderiv r R M hr hR hM hsize hbound
  intro k
  induction k with
  | zero =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv 0 w).hasDerivWithinAt)
      (fun w hw => hbound (F 0 w) (hrange 0 w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [hzero, sub_zero] at H
    simpa only [hinit, pow_zero, mul_one] using
      H.trans (mul_le_mul_of_nonneg_left hz hM)
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) =>
        ((hderiv (k + 1) w).sub (hderiv k w)).hasDerivWithinAt)
      (fun w hw => (hlip (F (k + 1) w) (F k w)
        (hrange (k + 1) w (by simpa using hw)) (hrange k w (by simpa using hw))).trans
        (mul_le_mul_of_nonneg_left (ih w (by simpa using hw)) hL))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [Pi.sub_apply, hzero, sub_self, sub_zero] at H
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
theorem q52 (F : ℕ → ℂ → E) (a : E)
    (hinit : ∀ z, F 0 z = a) (s : Set ℂ) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ k z, z ∈ s → ‖F (k + 1) z - F k z‖ ≤ C * q ^ k) :
    ∃ f : ℂ → E, TendstoUniformlyOn F f atTop s := by
  have hsum : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have HU := tendstoUniformlyOn_tsum_nat hsum hbound
  have HC : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a) (fun _ => a) atTop s :=
    tendsto_const_nhds.tendstoUniformlyOn_const s
  have H := HC.add HU
  refine ⟨fun z => a + ∑' k, (F (k + 1) z - F k z), ?_⟩
  convert H using 1
  case e'_6 => funext z; rfl
  funext k z
  simp only [Pi.add_apply]
  rw [Finset.sum_range_sub (fun i => F i z), hinit]
  abel
theorem q53 (V : E → E) (hV : Differentiable ℂ V) (a : E)
    (r R M L : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R) (hcontract : L * r < 1)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ R) := by
  obtain ⟨F, hinit, hzero, hhol, hderiv⟩ := q49 V hV a
  have hdiff := q51 V a F hinit hzero hderiv r R M L
    hr.le hR hM hL hsize hbound hlip
  obtain ⟨f, HU⟩ := q52 F a hinit (closedBall (0 : ℂ) r)
    (M * r) (L * r) (mul_nonneg hL hr.le) hcontract
    (fun k z hz => hdiff k z (by simpa using hz))
  have HL := (HU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hhol' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) :=
    Eventually.of_forall (fun k => (hhol k).differentiableOn)
  have hfhol := HL.differentiableOn hhol' isOpen_ball
  refine ⟨f, ?_, ?_, ?_⟩
  · have H := HU.tendsto_at (mem_closedBall_self hr.le)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := a) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
  · intro z hz
    have HD := (HL.deriv hhol' isOpen_ball).tendsto_at hz
    have HD' := HD.comp (tendsto_add_atTop_nat 1)
    have HV := (hV.continuous.continuousAt.tendsto.comp (HL.tendsto_at hz))
    have he : (fun k : ℕ => deriv (F (k + 1)) z) = fun k => V (F k z) :=
      funext (fun k => (hderiv k z).deriv)
    change Tendsto (fun k : ℕ => deriv (F (k + 1)) z) atTop (𝓝 (deriv f z)) at HD'
    rw [he] at HD'
    have hvalue : deriv f z = V (f z) := tendsto_nhds_unique HD' HV
    rw [← hvalue]
    exact (hfhol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  · intro z hz
    have H := (HU.tendsto_at hz).sub_const a |>.norm
    apply le_of_tendsto H
    exact Eventually.of_forall (fun k =>
      q50 V a F hinit hzero hderiv r R M hr.le hR hM hsize hbound
        k z (by simpa using hz))
theorem q54 (V : E → E) (hV : AnalyticOnNhd ℂ V Set.univ) (a : E) :
    ∃ r > (0 : ℝ), ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨L, s, hs, hLs⟩ := (hV a (Set.mem_univ a)).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨R₀, hR₀, hRs⟩ := Metric.mem_nhds_iff.mp hs
  let R := R₀ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hsubset : closedBall a R ⊆ s := by
    apply Set.Subset.trans _ hRs
    exact closedBall_subset_ball (by dsimp [R]; linarith)
  have hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R →
      ‖V x - V y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    simpa only [dist_eq_norm] using hLs.dist_le_mul x
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hx)) y
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hy))
  let M : ℝ := L * R + ‖V a‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M := by
    intro x hx
    calc
      ‖V x‖ ≤ ‖V x - V a‖ + ‖V a‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ) * ‖x - a‖ + ‖V a‖ :=
        add_le_add (hlip x a hx (by simpa using hR.le)) le_rfl
      _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx L.coe_nonneg) le_rfl
  let r : ℝ := min (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ R := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_left
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (M + 1) ≤ R at H
    nlinarith
  have hcontract : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp (min_le_right
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hd : Differentiable ℂ V := differentiableOn_univ.mp hV.differentiableOn
  obtain ⟨f, hf0, hf, _⟩ := q53 V hd a r R M L hr hR.le hM
    L.coe_nonneg hsize hcontract hbound hlip
  exact ⟨r, hr, f, hf0, hf⟩
end EHP
end
section
open Polynomial Metric
namespace EHP
def q55 (G p : ℂ[X]) : ℂ[X] := G.comp p % p.derivative
def q56 (n : ℕ) (G : ℂ[X]) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (q55 G (q15 n a)).coeff j
theorem q57 (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (q56 n G) Set.univ :=
  AnalyticOnNhd.pi (fun j : Fin n => q48 n hn G j)
theorem q58 (G p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (q55 G p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa only [q55, natDegree_derivative] using natDegree_mod_lt (G.comp p) hd
theorem q59 (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X]) (a : Fin n → ℂ) :
    q56 n G a ⟨n - 1, by omega⟩ = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  simpa only [q17] using q58 G
    (q15 n a) (by simpa only [q17])
theorem q60 (n : ℕ) (hn : 2 ≤ n) (G p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : q4 p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ q4 (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r →
        HasDerivAt (fun t => (F t).coeff j) ((q55 G (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : q15 n a₀ = p := by
    subst n
    exact q23 p hp
  obtain ⟨r, hr, a, ha0, ha⟩ := q54 (q56 n G)
    (q57 n (by omega) G) a₀
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt (fun t => a t j) (q56 n G (a β) j) β := by
    exact (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  have htop (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) : a β ⟨n - 1, by omega⟩ = 0 := by
    have hd0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
        HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [q59 n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ (mem_ball_self hr)
    rw [ha0] at H
    have hc0 : a₀ ⟨n - 1, by omega⟩ = 0 := by
      change p.coeff (n - 1) = 0
      simpa only [q4, hd] using hc
    exact H.trans hc0
  refine ⟨r, hr, (fun β => q15 n (a β)), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨q16 n _, q17 n _,
      (q21 n (by omega) _).mpr (htop β hβ)⟩
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [q18 n _ ⟨j, hj⟩, q56] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (q55 G (q15 n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := q58 G (q15 n (a β))
          (by simpa only [q17])
        rw [q17] at H
        omega
      simp only [q19 n _ j (by omega), hR]
      exact hasDerivAt_const β _
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem q61 (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N : ℕ)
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
theorem q62 (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X])
    (β : ℂ) (n : ℕ) (hn : 2 ≤ n)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((q55 G (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
    HasDerivAt (fun t => (F t).eval (φ t)) (G.eval ((F β).eval (φ β))) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (q55 G (F β)).natDegree < n + 1 := by
    have H := q58 G (F β) (by omega)
    omega
  have H := q61 F (q55 G (F β)) φ _ β (n + 1)
    (hdegree.mono (fun t ht => by omega)) hR (fun j _ => hF j) hφ
  convert H using 1
  have he := congrArg (fun p : ℂ[X] => p.eval (φ β))
    (EuclideanDomain.div_add_mod (G.comp (F β)) (F β).derivative)
  simpa only [eval_add, eval_mul, eval_comp, q55, add_comm] using he.symm
end EHP
end
section
open Polynomial
namespace EHP
def q63 (n : ℕ) (w : ℂ) : MvPolynomial (Fin n) ℂ :=
  Polynomial.resultant (q42 n)
    (q38 n - C (MvPolynomial.C w)) (n - 1) n
def q64 (n : ℕ) (p : ℂ[X]) (w : ℂ) : ℂ :=
  Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n
theorem q65 (n : ℕ) (a : Fin n → ℂ) (w : ℂ) :
    MvPolynomial.eval a (q63 n w) =
      q64 n (q15 n a) w := by
  have h₁ := q44 n a
  have h₂ : (q38 n - C (MvPolynomial.C w)).map (MvPolynomial.eval a) =
      q15 n a - C w := by
    rw [Polynomial.map_sub, q41, Polynomial.map_C, MvPolynomial.eval_C]
  exact (resultant_map_map (q42 n)
    (q38 n - C (MvPolynomial.C w)) (n - 1) n (MvPolynomial.eval a)).symm.trans
      (congrArg₂ (fun f g : ℂ[X] => Polynomial.resultant f g (n - 1) n) h₁ h₂)
theorem q66 (n : ℕ) (w : ℂ) :
    AnalyticOnNhd ℂ (fun a : Fin n → ℂ => q64 n (q15 n a) w)
      Set.univ := by
  simpa only [q65] using
    AnalyticOnNhd.eval_mvPolynomial (q63 n w)
theorem q67 (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
    q64 n p w =
      (p.derivative.roots.map (fun z => p.eval z - w)).prod := by
  have hn0 : 0 < p.natDegree := by omega
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm : C (n : ℂ)⁻¹ * p.derivative = q8 p := by
    simp only [q8, hd]
  have hdegree : (p - C w).natDegree ≤ n := by
    simpa only [hd, natDegree_C, Nat.max_zero] using natDegree_sub_le p (C w)
  have H := resultant_eq_prod_eval (q8 p) (p - C w) n hdegree
    (IsAlgClosed.splits _)
  rw [q10 p hn0, hd,
    (q9 p hp hn0).leadingCoeff, one_pow, one_mul] at H
  change Polynomial.resultant (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n = _
  rw [hnorm, H]
  simp only [q8, hd, roots_C_mul _ (inv_ne_zero hnc),
    eval_sub, eval_C]
theorem q68 (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (z : ℂ) (hz : q0 p z) :
    q64 n p (p.eval z) = 0 := by
  rw [q67 n (by omega) p hp hd]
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
theorem q69 (V : ℂ → E → E) (f g : ℂ → E)
    (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (hsmall : L * r < 1)
    (hf : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt f (V z (f z)) z)
    (hg : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt g (V z (g z)) z)
    (hfg : f 0 = g 0)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) r, ‖V z (f z) - V z (g z)‖ ≤ L * ‖f z - g z‖) :
    Set.EqOn f g (closedBall (0 : ℂ) r) := by
  have hcontf : ContinuousOn f (closedBall (0 : ℂ) r) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hcontg : ContinuousOn g (closedBall (0 : ℂ) r) :=
    fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ‖f z - g z‖) (closedBall (0 : ℂ) r) :=
    (hcontf.sub hcontg).norm
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hcont
  have hnormc : ‖c‖ ≤ r := by simpa using hc
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => ((hf z hz).sub (hg z hz)).hasDerivWithinAt)
    (fun z hz => (hbound z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) hL))
    (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr) hc
  simp only [Pi.sub_apply, hfg, sub_self, sub_zero] at H
  have H' : ‖f c - g c‖ ≤ (L * r) * ‖f c - g c‖ := by
    calc
      _ ≤ (L * ‖f c - g c‖) * ‖c‖ := H
      _ ≤ (L * ‖f c - g c‖) * r := mul_le_mul_of_nonneg_left hnormc (by positivity)
      _ = _ := by ring
  have hz : ‖f c - g c‖ = 0 := by nlinarith [norm_nonneg (f c - g c)]
  intro z hzr
  have Hlast := hmax hzr
  change ‖f z - g z‖ ≤ ‖f c - g c‖ at Hlast
  rw [hz] at Hlast
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm Hlast (norm_nonneg _)))
theorem q70 (V : E → E) (a : E)
    (hV : AnalyticAt ℂ V a) (f g : ℂ → E)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (V (f z)) z)
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  obtain ⟨L, U, hU, hLip⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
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
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hg).and (hfr.and hgr))
  let r : ℝ := min (ε / 2) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp
      (min_le_right (ε / 2) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :=
    hball z (closedBall_subset_ball hre hz)
  have H := q69 (fun _ => V) f g r L hr.le
    L.coe_nonneg hsmall (fun z hz => (hb z hz).1.1) (fun z hz => (hb z hz).1.2)
    (hf0.trans hg0.symm) (fun z hz => by
      simpa only [dist_eq_norm] using hLip.dist_le_mul (f z) (hb z hz).2.1
        (g z) (hb z hz).2.2)
  exact Filter.mem_of_superset (closedBall_mem_nhds (0 : ℂ) hr) H
theorem q71 (V : E → E) (a : E) (hV : AnalyticAt ℂ V a)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : Set.EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  apply hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc h0
  exact q70 V a hV f g
    (Filter.mem_of_superset (hU.mem_nhds h0) hf)
    (Filter.mem_of_superset (hU.mem_nhds h0) hg) hf0 hg0
end EHP
end
section
open Metric
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
theorem q72 (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ 1) ∧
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
  have hsize : M * r ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
      (min_le_left (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (M + 1) ≤ 1 at H
    nlinarith
  have hcontract : L * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
      (min_le_right (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (2 * (L + 1)) ≤ 1 at H
    nlinarith
  refine ⟨r, hr, M, hM, fun a ha => ?_⟩
  have hsub (x : E) (hx : ‖x - a‖ ≤ 1) : x ∈ closedBall (0 : E) (B + 1) := by
    simp only [mem_closedBall, dist_zero_right]
    calc
      ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + B := add_le_add hx ha
      _ = B + 1 := by ring
  have hbound (x : E) (hx : ‖x - a‖ ≤ 1) : ‖V x‖ ≤ M :=
    (hM₀ x (hsub x hx)).trans (le_max_left _ _)
  have hlip (x y : E) (hx : ‖x - a‖ ≤ 1) (hy : ‖y - a‖ ≤ 1) :
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
    exact (convex_closedBall (0 : E) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hV z (Set.mem_univ _)).differentiableAt)
      (fun z hz => (hL₀ z hz).trans (le_max_left _ _)) (hsub y hy) (hsub x hx)
  obtain ⟨f, hf0, hf, hfb⟩ := q53 V
    (differentiableOn_univ.mp hV.differentiableOn) a r 1 M L hr zero_le_one hM hL
    hsize hcontract hbound hlip
  refine ⟨f, hf0, hf, hfb, ?_⟩
  intro z hz
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => hbound (f t) (hfb t (ball_subset_closedBall ht)))
    (convex_ball (0 : ℂ) r) (mem_ball_self hr) hz
  simpa only [hf0, sub_zero] using H
theorem q73 (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨r, hr, _, _, H⟩ := q72 V hV B hB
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
theorem q74 (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (c : ℂ) (hc : c ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hfg : f c = g c) : EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), c + z ∈ U := by
    have ht : Tendsto (fun z : ℂ => c + z) (𝓝 0) (𝓝 c) := by
      have H : Continuous (fun z : ℂ => c + z) := by fun_prop
      simpa only [add_zero] using H.tendsto 0
    exact ht.eventually (hU.mem_nhds hc)
  have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => f (c + t)) (V (f (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hf (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => g (c + t)) (V (g (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hg (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have H := q70 V (f c) (hV (f c) (mem_univ _))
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
  exact hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc hc H'
theorem q75 {ι : Type*} (V : E → E)
    (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : ι → ℂ → E)
    (hf : ∀ i z, z ∈ U i → HasDerivAt (f i) (V (f i z)) z)
    (hcompat : ∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z) :
    ∃ g : ℂ → E, (∀ i, EqOn g (f i) (U i)) ∧
      ∀ z ∈ ⋃ i, U i, HasDerivAt g (V (g z)) z := by
  classical
  let g : ℂ → E := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
  have heq (i : ι) (z : ℂ) (hz : z ∈ U i) : g z = f i z := by
    have H : ∃ j, z ∈ U j := ⟨i, hz⟩
    dsimp [g]
    rw [dif_pos H]
    exact hcompat H.choose i z H.choose_spec hz
  refine ⟨g, heq, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have H : g =ᶠ[𝓝 z] f i := Filter.mem_of_superset ((hU i).mem_nhds hi) (heq i)
  rw [heq i z hi]
  exact (hf i z hi).congr_of_eventuallyEq H
theorem q76 (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f : ℂ → E) (r δ B : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hf : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z)
    (hbound : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hex : ∀ a : E, ‖a‖ ≤ B → ∃ g : ℂ → E, g 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt g (V (g z)) z) :
    ∃ g : ℂ → E, EqOn g f (ball (0 : ℂ) r) ∧
      ∀ z ∈ ball (0 : ℂ) (r + δ), HasDerivAt g (V (g z)) z := by
  classical
  choose G hG0 hG using fun c : ball (0 : ℂ) r => hex (f c) (hbound c c.property)
  let H : ball (0 : ℂ) r → ℂ → E := fun c z => G c (z - c)
  have hH (c : ball (0 : ℂ) r) (z : ℂ) (hz : z ∈ ball (c : ℂ) δ) :
      HasDerivAt (H c) (V (H c z)) z := by
    have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa [dist_eq_norm] using hz
    simpa only [H, one_smul, Function.comp_apply] using!
      (hG c (z - c) hz').scomp z ((hasDerivAt_id z).sub_const (c : ℂ))
  have hcenter (c : ball (0 : ℂ) r) : H c c = f c := by simpa [H] using hG0 c
  have hlocal (c : ball (0 : ℂ) r) : EqOn (H c) f (ball (c : ℂ) δ ∩ ball 0 r) :=
    q74 V hV (H c) f _ (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball 0 r)).isPreconnected c
      ⟨mem_ball_self hδ, c.property⟩
      (fun z hz => hH c z hz.1) (fun z hz => hf z hz.2) (hcenter c)
  have hcompat (c d : ball (0 : ℂ) r) (z : ℂ)
      (hc : z ∈ ball (c : ℂ) δ) (hd : z ∈ ball (d : ℂ) δ) : H c z = H d z := by
    let m : ℂ := midpoint ℝ (c : ℂ) (d : ℂ)
    have hdist : dist (c : ℂ) (d : ℂ) < 2 * δ := by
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
    have he := q74 V hV (H c) (H d) _
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball (d : ℂ) δ)).isPreconnected m ⟨hmc, hmd⟩
      (fun w hw => hH c w hw.1) (fun w hw => hH d w hw.2)
      ((hlocal c ⟨hmc, hmr⟩).trans (hlocal d ⟨hmd, hmr⟩).symm)
    exact he ⟨hc, hd⟩
  obtain ⟨g, heq, hg⟩ := q75 V (fun c : ball (0 : ℂ) r => ball (c : ℂ) δ)
    (fun _ => isOpen_ball) H hH hcompat
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    exact (heq ⟨z, hz⟩ (mem_ball_self hδ)).trans (hcenter ⟨z, hz⟩)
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
theorem q77 (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E) (R B : ℝ) (hR : 0 < R)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z := by
  obtain ⟨r₀, hr₀, f₀, hf₀0, hf₀⟩ := q54 V hV a
  have hab : ‖a‖ ≤ B := by
    have H := hbound (min r₀ R) (lt_min hr₀ hR) (min_le_right _ _) f₀ hf₀0
      (fun z hz => hf₀ z (ball_subset_ball (min_le_left _ _) hz)) 0
      (mem_ball_self (lt_min hr₀ hR))
    simpa only [hf₀0] using H
  obtain ⟨δ, hδ, hex⟩ := q73 V hV B
    ((norm_nonneg a).trans hab)
  have H (k : ℕ) : ∃ f : ℂ → E, f 0 = a ∧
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
      obtain ⟨g, hgf, hg⟩ := q76 V hV f r δ B hr hδ hf
        (hbound r hr (min_le_right _ _) f hf0 hf) hex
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
theorem q78 (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ,
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (V (f z)) z := by
  classical
  have hex (R : {r : ℝ // 0 < r ∧ r < 1}) :
      ∃ f : ℂ → E, f 0 = a ∧
        ∀ z ∈ ball (0 : ℂ) R.val, HasDerivAt f (V (f z)) z := by
    obtain ⟨B, hB⟩ := hbound R R.property.1 R.property.2
    exact q77 V hV a R B R.property.1 hB
  choose F hF0 hF using hex
  have hcompat (R S : {r : ℝ // 0 < r ∧ r < 1}) (z : ℂ)
      (hRz : z ∈ ball (0 : ℂ) R.val) (hSz : z ∈ ball (0 : ℂ) S.val) : F R z = F S z := by
    have hmin : 0 < min R.val S.val := lt_min R.property.1 S.property.1
    have heq := q71 V a (hV a (mem_univ _)) (F R) (F S)
      (ball (0 : ℂ) (min R.val S.val)) isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self hmin)
      (fun w hw => hF R w (ball_subset_ball (min_le_left _ _) hw))
      (fun w hw => hF S w (ball_subset_ball (min_le_right _ _) hw)) (hF0 R) (hF0 S)
    exact heq (by simpa only [mem_ball, lt_min_iff] using And.intro hRz hSz)
  obtain ⟨f, heq, hf⟩ := q75 V
    (fun R : {r : ℝ // 0 < r ∧ r < 1} => ball (0 : ℂ) R.val) (fun _ => isOpen_ball)
    F hF hcompat
  refine ⟨f, ?_, ?_⟩
  · let R : {r : ℝ // 0 < r ∧ r < 1} := ⟨1 / 2, by norm_num⟩
    exact (heq R (mem_ball_self R.property.1)).trans (hF0 R)
  · intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    let R : {r : ℝ // 0 < r ∧ r < 1} :=
      ⟨(‖z‖ + 1) / 2, by constructor <;> linarith [norm_nonneg z]⟩
    exact hf z (mem_iUnion.mpr ⟨R, by simp only [mem_ball, dist_zero_right, R]; linarith⟩)
end EHP
end
section
open Polynomial
namespace EHP
def q79 (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (MvPolynomial.C (n : ℂ)⁻¹) *
    ((G.map MvPolynomial.C).comp (q38 n) /ₘ q42 n)
theorem q80 (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (q79 n G).map (MvPolynomial.eval a) =
      G.comp (q15 n a) / (q15 n a).derivative := by
  rw [q79, Polynomial.map_mul, Polynomial.map_C,
    MvPolynomial.eval_C, map_divByMonic _ (q43 n hn)]
  have hg : (G.map MvPolynomial.C).map (MvPolynomial.eval a) = G := by
    ext j
    simp
  rw [Polynomial.map_comp, hg, q41,
    q44]
  have hmon : (C (n : ℂ)⁻¹ * (q15 n a).derivative).Monic := by
    rw [← q44 n a]
    exact (q43 n hn).map (MvPolynomial.eval a)
  rw [divByMonic_eq_div _ hmon, div_C_mul, inv_inv, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), C_1, one_mul]
theorem q81 (n : ℕ) (Q : (MvPolynomial (Fin n) ℂ)[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => (Q.map (MvPolynomial.eval x.1)).eval x.2)
      Set.univ := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.map_add, eval_add, Pi.add_apply] using! hp.add hq
  | monomial j a =>
      have ha := AnalyticOnNhd.eval_continuousLinearMap
        (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ) a
      have hz : AnalyticOnNhd ℂ (fun x : (Fin n → ℂ) × ℂ => x.2) Set.univ :=
        fun x _ => (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).analyticAt x
      simpa only [map_monomial, eval_monomial, Pi.pow_apply] using! ha.mul (hz.pow j)
theorem q82 (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (q15 n x.1) /
          (q15 n x.1).derivative).eval x.2) Set.univ := by
  simpa only [q80 n hn G] using
    q81 n (q79 n G)
end EHP
end
section
open Polynomial Metric
namespace EHP
def q83 (n : ℕ) (G : ℂ[X]) (x : (Fin n → ℂ) × ℂ) :
    (Fin n → ℂ) × ℂ :=
  (q56 n G x.1,
    (G.comp (q15 n x.1) /
      (q15 n x.1).derivative).eval x.2)
theorem q84 (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (q83 n G) Set.univ := by
  have ha : AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => q56 n G x.1) Set.univ :=
    (q57 n hn G).comp
      (fun x _ => (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).analyticAt x)
      (Set.mapsTo_univ _ _)
  exact ha.prod (q82 n hn G)
theorem q85 (p : ℂ[X]) (n : ℕ)
    (hp : p.Monic) (hd : p.natDegree = n) :
    q15 n (Polynomial.toFn n p) = p := by
  subst n
  exact q23 p hp
theorem q86 (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (r : ℝ) (hr : 0 < r)
    (hF : ∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) r →
      HasDerivAt (fun t => (F t).coeff j) ((q55 G (F β)).coeff j) β)
    (z : ℂ) :
    ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
      ∀ β ∈ ball (0 : ℂ) ρ,
        HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      q15 n (a β) = F β :=
    q85 (F β) n (hF β hβ).1 (hF β hβ).2
  have ha (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt a (q56 n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [q56, haeq β hβ] using! hder j β hβ
  obtain ⟨s, hs, γ, hγ0, hγ⟩ := q54 (q83 n G)
    (q84 n (by omega) G) (a 0, z)
  let ρ : ℝ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  have hρr : ρ ≤ r := min_le_left _ _
  have hρs : ρ ≤ s := min_le_right _ _
  have heq : Set.EqOn a (fun β => (γ β).1) (ball (0 : ℂ) ρ) := by
    apply q71 (q56 n G) (a 0)
      (q57 n (by omega) G (a 0) (Set.mem_univ _))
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
      ((G.comp (q15 n (γ β).1) /
        (q15 n (γ β).1).derivative).eval (γ β).2) β at H
    have he : a β = (γ β).1 := heq hβ
    rwa [← he, haeq β (ball_subset_ball hρr hβ)] at H
end EHP
end
section
open Polynomial
namespace EHP
theorem q87 (n : ℕ) (hn : 1 ≤ n) (G : ℂ[X])
    (F H : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hH : ∀ β ∈ U, (H β).Monic ∧ (H β).natDegree = n)
    (hdF : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((q55 G (F β)).coeff j) β)
    (hdH : ∀ j β, β ∈ U → HasDerivAt (fun t => (H t).coeff j)
      ((q55 G (H β)).coeff j) β)
    (hinit : F 0 = H 0) : Set.EqOn F H U := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  let b : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (H β)
  have haeq (β : ℂ) (hβ : β ∈ U) : q15 n (a β) = F β :=
    q85 (F β) n (hF β hβ).1 (hF β hβ).2
  have hbeq (β : ℂ) (hβ : β ∈ U) : q15 n (b β) = H β :=
    q85 (H β) n (hH β hβ).1 (hH β hβ).2
  have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (q56 n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [q56, haeq β hβ] using! hdF j β hβ
  have hb (β : ℂ) (hβ : β ∈ U) : HasDerivAt b (q56 n G (b β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [q56, hbeq β hβ] using! hdH j β hβ
  have hba : b 0 = a 0 := by simp only [a, b, hinit]
  have heq := q71 (q56 n G) (a 0)
    (q57 n (by omega) G (a 0) (Set.mem_univ _))
    a b U hU hUc h0 ha hb rfl hba
  intro β hβ
  rw [← haeq β hβ, ← hbeq β hβ, heq hβ]
end EHP
end
section
open Polynomial
namespace EHP
theorem q88 (n : ℕ) (a : Fin n → ℂ) :
    Polynomial.toFn n (q15 n a) = a := by
  funext j
  exact q18 n a j
theorem q89 (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (a : ℂ → Fin n → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (h0 : 0 ∈ U) (hcenter : q4 (q15 n (a 0)))
    (ha : ∀ β ∈ U, HasDerivAt a (q56 n G (a β)) β) :
    (∀ β ∈ U, q4 (q15 n (a β))) ∧
    (∀ j β, β ∈ U → HasDerivAt (fun t => (q15 n (a t)).coeff j)
      ((q55 G (q15 n (a β))).coeff j) β) := by
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => a t j) (q56 n G (a β) j) β :=
    (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  constructor
  · intro β hβ
    apply (q21 n (by omega) _).mpr
    have hd0 (t : ℂ) (ht : t ∈ U) : HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [q59 n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ h0
    exact H.trans ((q21 n (by omega) _).mp hcenter)
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [q18 n _ ⟨j, hj⟩, q56] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (q55 G (q15 n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := q58 G (q15 n (a β))
          (by simpa only [q17])
        rw [q17] at H
        omega
      simp only [q19 n _ j (by omega), hR]
      exact hasDerivAt_const β _
end EHP
end
section
namespace EHP
def q90 (β w : ℂ) : ℂ := w / (1 - β * w)
theorem q91 {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    HasDerivAt (fun t : ℂ => q90 t w) (q90 β w ^ 2) β := by
  have h := (hasDerivAt_const β w).div
    ((hasDerivAt_const β (1 : ℂ)).sub ((hasDerivAt_id β).mul_const w)) hw
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals first | rfl | (simp only [q90, Pi.sub_apply, Pi.div_apply, id]; field_simp [hw]; ring)
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem q92 (f : ℂ → ℂ) (w : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt f (f β ^ 2) β)
    (hf0 : f 0 = w) (hpole : ∀ β ∈ ball (0 : ℂ) r, 1 - β * w ≠ 0) :
    Set.EqOn f (fun β => q90 β w) (ball (0 : ℂ) r) := by
  apply q71 (fun u : ℂ => u ^ 2) w (analyticAt_id.pow 2)
    f (fun β => q90 β w) (ball (0 : ℂ) r) isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf
  · intro β hβ
    exact q91 (hpole β hβ)
  · exact hf0
  · simp [q90]
theorem q93 (β w : ℂ)
    (hβ : ‖β‖ < 1 / (‖w‖ + 1)) : 1 - β * w ≠ 0 := by
  have H := (lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp hβ
  have hnorm : ‖β * w‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg β]
  intro he
  have hm : β * w = 1 := (sub_eq_zero.mp he).symm
  rw [hm, norm_one] at hnorm
  exact lt_irrefl _ hnorm
theorem q94 (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : q4 p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ q4 (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((q35 (F β)).coeff j) β) ∧
      ∀ z : ℂ, ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
        (∀ β ∈ ball (0 : ℂ) ρ, HasDerivAt φ ((q34 (F β)).eval (φ β)) β) ∧
        (∀ β ∈ ball (0 : ℂ) ρ, (F β).eval (φ β) = q90 β (p.eval z)) := by
  obtain ⟨r, hr, F, hF0, hF, hder⟩ := q60 n hn (X ^ 2) p hp hd hc
  refine ⟨r, hr, F, hF0, hF, ?_, ?_⟩
  · simpa only [q55, pow_comp, X_comp, q35] using hder
  · intro z
    obtain ⟨s, hs, hsr, φ, hφ0, hφ⟩ := q86 n hn (X ^ 2) F r hr
      (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) hder z
    let ρ : ℝ := min s (1 / (‖p.eval z‖ + 1))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hρs : ρ ≤ s := min_le_left _ _
    have hρr : ρ ≤ r := hρs.trans hsr
    have heval (β : ℂ) (hβ : β ∈ ball (0 : ℂ) ρ) :
        HasDerivAt (fun t => (F t).eval (φ t)) ((F β).eval (φ β) ^ 2) β := by
      have hb : β ∈ ball (0 : ℂ) r := ball_subset_ball hρr hβ
      have hdeg : ∀ᶠ t in 𝓝 β, (F t).natDegree = n :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hb) (fun t ht => (hF t ht).2.1)
      simpa only [eval_pow, eval_X] using q62 F φ (X ^ 2) β n hn
        hdeg (fun j => hder j β hb) (hφ β (ball_subset_ball hρs hβ))
    refine ⟨ρ, hρ, hρr, φ, hφ0, ?_, ?_⟩
    · intro β hβ
      simpa only [pow_comp, X_comp, q34] using
        hφ β (ball_subset_ball hρs hβ)
    · apply q92 (fun t => (F t).eval (φ t)) (p.eval z) ρ hρ heval
      · simp only [hF0, hφ0]
      · intro β hβ
        apply q93
        have H : ‖β‖ < ρ := by simpa using hβ
        exact H.trans_le (min_le_right _ _)
end EHP
end
section
namespace EHP
theorem q95 (A f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hA : AnalyticAt ℂ A 0)
    (hf : ∀ z ∈ U, HasDerivAt f (A z * f z) z) (hf0 : f 0 = 0) :
    ∀ z ∈ U, f z = 0 := by
  let V : ℂ × ℂ → ℂ × ℂ := fun x => (1, A x.1 * x.2)
  have hV : AnalyticAt ℂ V (0, 0) := by
    have hAfst : AnalyticAt ℂ (fun x : ℂ × ℂ => A x.1) (0, 0) :=
      hA.comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)) rfl
    exact analyticAt_const.prod (hAfst.mul
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)))
  have H := q71 V (0, 0) hV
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
theorem q96 (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (q15 n x.1) /
          (q15 n x.1).derivative).derivative.eval x.2) Set.univ := by
  have H := q81 n (q79 n G).derivative
  simpa only [← derivative_map, q80 n hn G] using H
end EHP
end
section
open Polynomial
namespace EHP
theorem q97 (m : ℕ) (p q : ℂ[X]) :
    Polynomial.derivative^[m] (p + q) =
      Polynomial.derivative^[m] p + Polynomial.derivative^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_add]
theorem q98 (p q : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j < m - 1, (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p * q)).eval z =
      (Polynomial.derivative^[m] p).eval z * q.eval z +
        (m : ℂ) * (Polynomial.derivative^[m - 1] p).eval z * q.derivative.eval z := by
  classical
  rw [iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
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
theorem q99 (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (p ^ 2)).eval z =
      2 * p.eval z * (Polynomial.derivative^[m] p).eval z := by
  classical
  rw [pow_two, iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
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
    have hjne : j ≠ m := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot.2
    rw [hp j (by omega) (by omega)]
    simp
theorem q100 (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (Polynomial.derivative^[j] p).eval z = 0) :
    (Polynomial.derivative^[m] (q35 p)).eval z +
        (Polynomial.derivative^[m + 1] p).eval z * (q34 p).eval z =
      (2 * p.eval z - (m : ℂ) * (q34 p).derivative.eval z) *
        (Polynomial.derivative^[m] p).eval z := by
  have H := congrArg (fun q : ℂ[X] => (Polynomial.derivative^[m] q).eval z)
    (q36 p)
  rw [q97, eval_add,
    q99 p z m hm hp,
    q98 p.derivative (q34 p) z m hm] at H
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
theorem q101 (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N m : ℕ)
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
  have hcoeff (j : ℕ) : HasDerivAt
      (fun t => (Polynomial.derivative^[m] (F t)).coeff j)
      ((Polynomial.derivative^[m] R).coeff j) β := by
    simpa only [coeff_iterate_derivative, nsmul_eq_mul] using!
      (hF (j + m)).const_mul ((j + m).descFactorial m : ℂ)
  have H := q61 (fun t => Polynomial.derivative^[m] (F t))
    (Polynomial.derivative^[m] R) φ φ' β N hN' hR' (fun j _ => hcoeff j) hφ
  simpa only [Function.iterate_succ_apply'] using H
theorem q102 (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (β : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((q35 (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((q34 (F β)).eval (φ β)) β)
    (hlower : ∀ j, 1 ≤ j → j < m →
      (Polynomial.derivative^[j] (F β)).eval (φ β) = 0) :
    HasDerivAt (fun t => (Polynomial.derivative^[m] (F t)).eval (φ t))
      ((2 * (F β).eval (φ β) - (m : ℂ) * (q34 (F β)).derivative.eval (φ β)) *
        (Polynomial.derivative^[m] (F β)).eval (φ β)) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (q35 (F β)).natDegree < n + 1 := by
    have H := q37 (F β) (by omega)
    omega
  have H := q101 F (q35 (F β)) φ _ β (n + 1) m
    (hdegree.mono (fun t ht => by omega)) hR hF hφ
  rwa [q100 (F β) (φ β) m hm hlower] at H
theorem q103 (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((q35 (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((q34 (F β)).eval (φ β)) β)
    (M : ℕ) (hinit : ∀ j, 1 ≤ j → j ≤ M →
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0) :
    ∀ m, 1 ≤ m → m ≤ M → ∀ β ∈ U,
      (Polynomial.derivative^[m] (F β)).eval (φ β) = 0 := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : q15 n (a β) = F β :=
    q85 (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hφa : AnalyticOnNhd ℂ φ U :=
    (show DifferentiableOn ℂ φ U from
      fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have heval : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
    have H := (q81 n (q38 n)).comp (ha.prod hφa)
      (Set.mapsTo_univ _ _)
    simp only [q41] at H
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (q15 n (a β)).eval (φ β) = (F β).eval (φ β)
    rw [haeq β hβ]
  have hQ : AnalyticOnNhd ℂ
      (fun β => (q34 (F β)).derivative.eval (φ β)) U := by
    have H := (q96 n (by omega) (X ^ 2)).comp
      (ha.prod hφa) (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change ((X ^ 2).comp (q15 n (a β)) /
      (q15 n (a β)).derivative).derivative.eval (φ β) = _
    simp only [haeq β hβ, pow_comp, X_comp, q34]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hMm
    have hA : AnalyticAt ℂ
        (fun β => 2 * (F β).eval (φ β) -
          (m : ℂ) * (q34 (F β)).derivative.eval (φ β)) 0 :=
      ((analyticOnNhd_const.mul heval).sub (analyticOnNhd_const.mul hQ)) 0 h0
    apply q95 _ _ U hU hUc h0 hA _ (hinit m hm hMm)
    intro β hβ
    exact q102 n hn F φ β m hm
      (Filter.mem_of_superset (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
      (fun j => hder j β hβ) (hφ β hβ)
      (fun j hj hjm => ih j hjm hj (by omega) β hβ)
end EHP
end
section
open Polynomial
namespace EHP
theorem q104 (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((q35 (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((q34 (F β)).eval (φ β)) β) :
    ∀ β ∈ U, (F 0).derivative.rootMultiplicity (φ 0) ≤
      (F β).derivative.rootMultiplicity (φ β) := by
  let M := (F 0).derivative.rootMultiplicity (φ 0)
  have hinit (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
      (Polynomial.derivative^[j] (F 0)).eval (φ 0) = 0 := by
    have H := isRoot_iterate_derivative_of_lt_rootMultiplicity
      (p := (F 0).derivative) (t := φ 0) (n := j - 1) (by dsimp [M] at hjM; omega)
    change (Polynomial.derivative^[j - 1] (F 0).derivative).eval (φ 0) = 0 at H
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hj] at H
    exact H
  have H := q103 n hn F φ U hU hUc h0 hF hder hφ M hinit
  intro β hβ
  by_cases hM : M = 0
  · change M ≤ _
    simp only [hM, Nat.zero_le]
  · have hneq : (F β).derivative ≠ 0 := derivative_ne_zero.mpr (by
      rw [(hF β hβ).2]
      omega)
    have Hmult := lt_rootMultiplicity_of_isRoot_iterate_derivative
      (p := (F β).derivative) (t := φ β) (n := M - 1) hneq (fun j hj => by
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
theorem q105 (p q : ℂ[X]) (f : ℂ → ℂ)
    (hd : p.natDegree = q.natDegree)
    (hinj : Set.InjOn f {z | z ∈ p.roots})
    (hm : ∀ z ∈ p.roots, p.rootMultiplicity z ≤ q.rootMultiplicity (f z)) :
    p.roots.map f = q.roots := by
  classical
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_iff_count.mpr
    intro w
    by_cases hw : w ∈ p.roots.map f
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      rw [Multiset.count_map_eq_count f p.roots hinj z hz, count_roots, count_roots]
      exact hm z hz
    · simp only [Multiset.count_eq_zero_of_notMem hw, Nat.zero_le]
  · rw [Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits q).natDegree_eq_card_roots, hd]
theorem q106 (S : Finset ℂ) (φ : ℂ → ℂ → ℂ)
    (hinit : ∀ z ∈ S, φ z 0 = z) (hcont : ∀ z ∈ S, ContinuousAt (φ z) 0) :
    ∀ᶠ β in 𝓝 (0 : ℂ), Set.InjOn (fun z => φ z β) (S : Set ℂ) := by
  classical
  have H : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, ∀ w ∈ S, φ z β = φ w β → z = w := by
    apply (eventually_all_finset S).mpr
    intro z hz
    apply (eventually_all_finset S).mpr
    intro w hw
    by_cases hzw : z = w
    · exact Eventually.of_forall (fun _ _ => hzw)
    · have Hne := ((hcont z hz).ne_iff_eventually_ne (hcont w hw)).mp
        (by simpa only [hinit z hz, hinit w hw] using hzw)
      filter_upwards [Hne] with β hβ
      exact fun h => False.elim (hβ h)
  exact H
theorem q107 (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : q4 p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ q4 (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((q35 (F β)).coeff j) β) ∧
      ∀ᶠ β in 𝓝 (0 : ℂ),
        (F β).derivative.roots.map (F β).eval =
          p.derivative.roots.map (fun z => q90 β (p.eval z)) := by
  classical
  obtain ⟨r, hr, F, hF0, hF, hder, hsource⟩ := q94 n hn p hp hd hc
  choose ρ hρ hρr φ hφ0 hφ hcomp using hsource
  let S := p.derivative.roots.toFinset
  have hcont (z : ℂ) : ContinuousAt (φ z) 0 := (hφ z 0 (mem_ball_self (hρ z))).continuousAt
  have hinj := q106 S φ
    (fun z _ => hφ0 z) (fun z _ => hcont z)
  have hballs : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, β ∈ ball (0 : ℂ) (ρ z) :=
    (eventually_all_finset S).mpr (fun z _ => ball_mem_nhds (0 : ℂ) (hρ z))
  refine ⟨r, hr, F, hF0, hF, hder, ?_⟩
  filter_upwards [hinj, hballs, ball_mem_nhds (0 : ℂ) hr] with β hinjβ hballsβ hβ
  have hm (z : ℂ) (hz : z ∈ p.derivative.roots) :
      p.derivative.rootMultiplicity z ≤ (F β).derivative.rootMultiplicity (φ z β) := by
    have H := q104 n hn F (φ z)
      (ball (0 : ℂ) (ρ z)) isOpen_ball (convex_ball (0 : ℂ) (ρ z)).isPreconnected
      (mem_ball_self (hρ z))
      (fun t ht => ⟨(hF t (ball_subset_ball (hρr z) ht)).1,
        (hF t (ball_subset_ball (hρr z) ht)).2.1⟩)
      (fun j t ht => hder j t (ball_subset_ball (hρr z) ht)) (hφ z)
      β (hballsβ z (by simpa [S] using hz))
    simpa only [hF0, hφ0 z] using H
  have hmap := q105 p.derivative (F β).derivative
    (fun z => φ z β) (by rw [natDegree_derivative, natDegree_derivative, hd, (hF β hβ).2.1])
    (fun x hx y hy hxy => hinjβ (by simpa [S] using hx) (by simpa [S] using hy) hxy) hm
  rw [← hmap, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro z hz
  exact hcomp z β (hballsβ z (by simpa [S] using hz))
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem q108 (s : Multiset ℂ) (f : ℂ → ℂ → ℂ) (U : Set ℂ)
    (hf : ∀ z ∈ s, AnalyticOnNhd ℂ (f z) U) :
    AnalyticOnNhd ℂ (fun β => (s.map (fun z => f z β)).prod) U := by
  induction s using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.prod_zero] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U)
  | @cons z s ih =>
    have hz := hf z (Multiset.mem_cons_self _ _)
    have hs := ih (fun w hw => hf w (Multiset.mem_cons_of_mem hw))
    simpa only [Multiset.map_cons, Multiset.prod_cons] using! hz.mul hs
theorem q109 (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : q4 (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((q35 (F β)).coeff j) β) :
    ∀ᶠ β in 𝓝 (0 : ℂ), (F β).derivative.roots.map (F β).eval =
      (F 0).derivative.roots.map (fun z => q90 β ((F 0).eval z)) := by
  obtain ⟨r, hr, H, hH0, hH, hdH, hcv⟩ := q107 n hn
    (F 0) (hF 0 h0).1 (hF 0 h0).2 hcenter
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let ρ : ℝ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  have hsubr : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hsubU : ball (0 : ℂ) ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
  have heq := q87 n (by omega) (X ^ 2) F H
    (ball (0 : ℂ) ρ) isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    (fun β hβ => hF β (hsubU hβ))
    (fun β hβ => ⟨(hH β (hsubr hβ)).1, (hH β (hsubr hβ)).2.1⟩)
    (fun j β hβ => by
      simpa only [q55, pow_comp, X_comp, q35]
        using (hder j β (hsubU hβ)))
    (fun j β hβ => by
      simpa only [q55, pow_comp, X_comp, q35]
        using (hdH j β (hsubr hβ))) hH0.symm
  filter_upwards [hcv, ball_mem_nhds (0 : ℂ) hρ] with β hcvβ hβ
  rw [heq hβ]
  exact hcvβ
theorem q110 (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : q4 (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((q35 (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (w : ℂ) :
    ∀ β ∈ U, q64 n (F β) w =
      ((F 0).derivative.roots.map (fun z => q90 β ((F 0).eval z) - w)).prod := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : q15 n (a β) = F β :=
    q85 (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hl : AnalyticOnNhd ℂ (fun β => q64 n (F β) w) U := by
    have H := (q66 n w).comp ha (Set.mapsTo_univ _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change q64 n (q15 n (a β)) w = _
    rw [haeq β hβ]
  have hr : AnalyticOnNhd ℂ
      (fun β => ((F 0).derivative.roots.map (fun z => q90 β ((F 0).eval z) - w)).prod) U := by
    apply q108
    intro z hz
    apply AnalyticOnNhd.sub _ analyticOnNhd_const
    exact (show DifferentiableOn ℂ (fun β => q90 β ((F 0).eval z)) U from
      fun β hβ => (q91 (hpole β hβ z hz)).differentiableAt.differentiableWithinAt
      ).analyticOnNhd hU
  apply hl.eqOn_of_preconnected_of_eventuallyEq hr hUc h0
  have hcv := q109 n hn F U hU h0 hF hcenter hder
  filter_upwards [hcv, hU.mem_nhds h0] with β hcvβ hβ
  rw [q67 n (by omega) (F β) (hF β hβ).1 (hF β hβ).2]
  have H := congrArg (fun s : Multiset ℂ => (s.map (fun v => v - w)).prod) hcvβ
  simpa only [Multiset.map_map, Function.comp_apply] using H
theorem q111 (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : q4 (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((q35 (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (β : ℂ) (hβ : β ∈ U) (ζ : ℂ) (hζ : q0 (F β) ζ) :
    ∃ z, q0 (F 0) z ∧ (F β).eval ζ = q90 β ((F 0).eval z) := by
  have H := q110 n hn F U hU hUc h0 hF hcenter hder hpole
    ((F β).eval ζ) β hβ
  rw [q68 n hn (F β) (hF β hβ).1 (hF β hβ).2 ζ hζ] at H
  obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
  refine ⟨z, (mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2]; omega))).mp hz, ?_⟩
  exact (sub_eq_zero.mp he).symm
end EHP
end
section
open Polynomial Metric
namespace EHP
theorem q112 (β v : ℂ) (r : ℝ)
    (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    1 - r ≤ ‖1 - β * v‖ := by
  have H : ‖β * v‖ ≤ r := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg β)).trans (by simpa using hβ)
  have H' := norm_sub_norm_le (1 : ℂ) (β * v)
  simp only [norm_one] at H'
  linarith
theorem q113 (β v : ℂ) (r : ℝ) (hr : r < 1)
    (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    ‖q90 β v‖ ≤ 1 / (1 - r) := by
  have hd := q112 β v r hβ hv
  have hp : 0 < 1 - r := by linarith
  have hdp : 0 < ‖1 - β * v‖ := hp.trans_le hd
  simp only [q90, norm_div]
  exact div_le_div₀ zero_le_one hv hp hd
theorem q114 (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : q4 (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((q35 (F β)).coeff j) β)
    (hinit : ∀ ζ, q0 (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (r : ℝ) (hr : r < 1) (hUr : U ⊆ closedBall (0 : ℂ) r) :
    ∀ β ∈ U, ∀ ζ, q0 (F β) ζ → ‖(F β).eval ζ‖ ≤ 1 / (1 - r) := by
  have hpole (β : ℂ) (hβ : β ∈ U) (z : ℂ) (hz : z ∈ (F 0).derivative.roots) :
      1 - β * (F 0).eval z ≠ 0 := by
    have hcv := hinit z ((mem_roots (derivative_ne_zero.mpr
      (by rw [(hF 0 h0).2]; omega))).mp hz)
    have H := q112 β ((F 0).eval z) r
      (by simpa using hUr hβ) hcv
    exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - r) H)
  intro β hβ ζ hζ
  obtain ⟨z, hz, he⟩ := q111 n hn F U hU hUc h0 hF
    hcenter hder hpole β hβ ζ hζ
  rw [he]
  exact q113 β ((F 0).eval z) r hr (by simpa using hUr hβ) (hinit z hz)
theorem q115 (n : ℕ) (hn : 2 ≤ n)
    (r : ℝ) (hr : r < 1) :
    ∃ B : ℝ, ∀ (F : ℂ → ℂ[X]) (U : Set ℂ),
      IsOpen U → IsPreconnected U → 0 ∈ U →
      (∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n ∧ q4 (F β)) →
      (∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
        ((q35 (F β)).coeff j) β) →
      (∀ ζ, q0 (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1) →
      U ⊆ closedBall (0 : ℂ) r → ∀ β ∈ U, ‖Polynomial.toFn n (F β)‖ ≤ B := by
  obtain ⟨B, hB⟩ := q33 n hn (1 / (1 - r))
  refine ⟨B, ?_⟩
  intro F U hU hUc h0 hF hder hinit hUr β hβ
  apply hB
  have heq := q85 (F β) n (hF β hβ).1 (hF β hβ).2.1
  change q4 (q15 n (Polynomial.toFn n (F β))) ∧ _
  rw [heq]
  exact ⟨(hF β hβ).2.2, q114 n hn F U hU hUc h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder hinit r hr hUr β hβ⟩
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem q116 (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : q4 p)
    (hcv : ∀ ζ, q0 p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ q4 (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((q35 (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : q15 n a₀ = p :=
    q85 p n hp hd
  have hex := q78 (q56 n (X ^ 2))
    (q57 n (by omega) (X ^ 2)) a₀
  obtain ⟨a, ha0, ha⟩ := hex (by
    intro R hR hR1
    obtain ⟨B, hB⟩ := q115 n hn R hR1
    refine ⟨B, ?_⟩
    intro r hr hrR f hf0 hf
    let F : ℂ → ℂ[X] := fun β => q15 n (f β)
    have hinit : F 0 = p := by simp only [F, hf0, ha₀]
    obtain ⟨hcen, hder⟩ := q89 n hn (X ^ 2) f
      (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr)
      (by simpa only [hf0, ha₀]) hf
    have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
        (F β).Monic ∧ (F β).natDegree = n ∧ q4 (F β) :=
      ⟨q16 n _, q17 n _, hcen β hβ⟩
    have hder' : ∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((q35 (F β)).coeff j) β := by
      simpa only [F, q55, pow_comp, X_comp, q35] using hder
    have H := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
      (mem_ball_self hr) hF hder' (by simpa only [hinit])
      ((ball_subset_ball hrR).trans ball_subset_closedBall)
    simpa only [F, q88] using H)
  obtain ⟨hcenter, hder⟩ := q89 n hn (X ^ 2) a
    (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_self zero_lt_one) (by simpa only [ha0, ha₀]) ha
  refine ⟨fun β => q15 n (a β), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨q16 n _, q17 n _, hcenter β hβ⟩
  · simpa only [q55, pow_comp, X_comp, q35] using hder
end EHP
end

end


section

/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite q118 is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/


noncomputable section

open Polynomial
open scoped MeasureTheory ENNReal

namespace EHP

/-- The polynomial q117, as a set without traversal multiplicities. -/
def q117 (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

/-- Geometric q118, including the possibility of infinity. -/
def q118 (p : ℂ[X]) : ℝ≥0∞ := μH[1] (q117 p)

/-- The q119 of degree `n` appearing in the manuscript. -/
def q119 (n : ℕ) : ℂ[X] := X ^ n - 1

/-- The proposed equality family, with its unit constant written explicitly. -/
def q120 (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v

/-- Exact algebraic description of the equality family. -/
def q121 (n : ℕ) (p : ℂ[X]) : Prop :=
  ∃ z₀ v : ℂ, ‖v‖ = 1 ∧ p = q120 n z₀ v

/-- Finite q118 must be proved separately; it is not an implicit convention. -/
def q122 : Prop :=
  ∀ p : ℂ[X], 1 ≤ p.natDegree → q118 p < ⊤

/-- This definition records the open main inequality; it is not a proof. -/
def q123 : Prop :=
  ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
    q118 p ≤ q118 (q119 n)

/-- This definition records the open equality classification. -/
def q124 : Prop :=
  ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
    (q118 p = q118 (q119 n) ↔ q121 n p)

@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ q117 p ↔ ‖p.eval z‖ = 1 := Iff.rfl

@[simp] theorem model_eval (n : ℕ) (z : ℂ) :
    (q119 n).eval z = z ^ n - 1 := by simp [q119]

@[simp] theorem extremalPolynomial_eval (n : ℕ) (z₀ v z : ℂ) :
    (q120 n z₀ v).eval z = (z - z₀) ^ n - v := by
  simp [q120]

/-- The unit-modulus formulation is exactly the exponential formulation
in the paper; it does not enlarge the proposed equality family. -/
theorem q125 (n : ℕ) (p : ℂ[X]) :
    q121 n p ↔
      ∃ (z₀ : ℂ) (θ : ℝ), p = (X - C z₀) ^ n - C (Complex.exp (θ * Complex.I)) := by
  constructor
  · rintro ⟨z₀, v, hv, hp⟩
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff v).mp hv
    exact ⟨z₀, θ, by simpa [q120, hθ] using hp⟩
  · rintro ⟨z₀, θ, hp⟩
    exact ⟨z₀, Complex.exp (θ * Complex.I), Complex.norm_exp_ofReal_mul_I θ, hp⟩

end EHP

end

section
open Polynomial
namespace EHP
theorem q126 (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).Monic := by
  change (p.comp (X + C a)).leadingCoeff = 1
  rw [← taylor_apply, leadingCoeff_taylor]
  exact hp

theorem q127 (p : ℂ[X]) (a : ℂ) :
    (p.comp (X + C a)).natDegree = p.natDegree := by
  rw [← taylor_apply, natDegree_taylor]

theorem q128 (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
  have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
    simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
  rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
    (q126 p hp a), hr,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
  simp only [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const',
    Multiset.sum_replicate, nsmul_eq_mul]
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  ring

end EHP
end

section
namespace EHP
theorem q129 {β w : ℂ} (hβ : ‖β‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - β * w ≠ 0 := by
  intro h
  have hm : β * w = 1 := (sub_eq_zero.mp h).symm
  have hlt : ‖β * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg β) hw).trans_lt hβ
  simp [hm] at hlt

theorem q130 {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    q90 (-β) (q90 β w) = w := by
  have hi : 1 - (-β) * q90 β w = (1 - β * w)⁻¹ := by
    dsimp [q90]
    field_simp
    ring
  rw [q90, hi, div_inv_eq_mul, q90, div_mul_cancel₀ _ hw]

theorem q131 (z : ℂ) :
    ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  ring

theorem q132 (β u : ℂ) :
    ‖u‖ = ‖1 + β * u‖ ↔
      (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg u) (norm_nonneg (1 + β * u)),
    q131, norm_mul, mul_pow]
  constructor <;> intro h <;> nlinarith

theorem q133 (β : ℂ) (hβ : ‖β‖ < 1) :
    q90 β '' {w : ℂ | ‖w‖ = 1} =
      {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    apply (q132 β (q90 β w)).mp
    have hd := q129 hβ hw.le
    have he : q90 β w = w * (1 + β * q90 β w) := by
      have hcancel : q90 β w * (1 - β * w) = w := by
        exact div_mul_cancel₀ w hd
      linear_combination hcancel
    calc
      ‖q90 β w‖ = ‖w * (1 + β * q90 β w)‖ := congrArg norm he
      _ = ‖1 + β * q90 β w‖ := by rw [norm_mul, hw, one_mul]
  · intro h
    have he := (q132 β u).mpr h
    have hd : 1 + β * u ≠ 0 := by
      intro hz
      have hu : u = 0 := norm_eq_zero.mp (by simpa [hz] using he)
      simp [hu] at hz
    refine ⟨q90 (-β) u, ?_, ?_⟩
    · dsimp [q90]
      rw [neg_mul, sub_neg_eq_add, norm_div, he, div_self (norm_ne_zero_iff.mpr hd)]
    · simpa using q130 (β := -β) (w := u) (by simpa using hd)

theorem q134 {β : ℂ} (hβ : ‖β‖ = 1) :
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

/-- A bounded holomorphic ODE solution on a convex domain extends across
a boundary point whenever its states remain bounded near that point. -/
theorem q135 (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (f : ℂ → E) (U : Set ℂ)
    (hU : IsOpen U) (hconv : Convex ℝ U) (ξ : ℂ) (hξ : ξ ∈ closure U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (ε B : ℝ) (hε : 0 < ε)
    (hbound : ∀ z ∈ U ∩ ball ξ ε, ‖f z‖ ≤ B) :
    ∃ W : Set ℂ, ∃ g : ℂ → E, IsOpen W ∧ ξ ∈ W ∧
      EqOn g f (U ∩ W) ∧ ∀ z ∈ W, HasDerivAt g (V (g z)) z := by
  obtain ⟨δ, hδ, hex⟩ := q73 V hV (max B 0) (le_max_right _ _)
  obtain ⟨c, hcU, hdist⟩ := Metric.mem_closure_iff.mp hξ (min ε δ) (lt_min hε hδ)
  have hcε : c ∈ ball ξ ε := by
    rw [mem_ball, dist_comm]
    exact hdist.trans_le (min_le_left _ _)
  obtain ⟨G, hG0, hG⟩ := hex (f c) ((hbound c ⟨hcU, hcε⟩).trans (le_max_left _ _))
  let g : ℂ → E := fun z => G (z - c)
  have hg (z : ℂ) (hz : z ∈ ball c δ) : HasDerivAt g (V (g z)) z := by
    have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa only [mem_ball, dist_eq_norm, sub_zero] using hz
    simpa only [g, Function.comp_def, one_smul] using!
      (hG (z - c) hz').scomp z ((hasDerivAt_id z).sub_const c)
  refine ⟨ball c δ, g, isOpen_ball, hdist.trans_le (min_le_right _ _), ?_, hg⟩
  apply q74 V hV g f (U ∩ ball c δ)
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

theorem q136 (S : Finset ℂ) (v : ℂ → ℂ) (ξ : ℂ)
    (hpole : ∀ ζ ∈ S, 1 - ξ * v ζ ≠ 0) :
    ∃ M : ℝ, ∀ᶠ β in 𝓝 ξ, ∀ ζ ∈ S, ‖q90 β (v ζ)‖ ≤ M := by
  let M : ℝ := ∑ ζ ∈ S, (‖q90 ξ (v ζ)‖ + 1)
  refine ⟨M, (eventually_all_finset S).mpr ?_⟩
  intro ζ hζ
  have hc := (q91 (hpole ζ hζ)).continuousAt.norm
  have H := hc.eventually_lt_const (by linarith : ‖q90 ξ (v ζ)‖ < ‖q90 ξ (v ζ)‖ + 1)
  filter_upwards [H] with β hβ
  exact hβ.le.trans (Finset.single_le_sum (f := fun η => ‖q90 ξ (v η)‖ + 1)
    (fun η _ => by positivity) hζ)

/-- At a unit parameter which is not a pole of any initial critical
value, all coefficient functions have a holomorphic extension. -/
theorem q137 (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ q4 (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((q35 (F β)).coeff j) β)
    (hcv : ∀ ζ, q0 (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, q0 (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0) :
    ∃ W : Set ℂ, ∃ a : ℂ → Fin n → ℂ, IsOpen W ∧ ξ ∈ W ∧
      EqOn a (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) 1 ∩ W) ∧
      AnalyticOnNhd ℂ a W ∧
      ∀ β ∈ W, HasDerivAt a (q56 n (X ^ 2) (a β)) β := by
  classical
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hne : (F 0).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega)
  let S := (F 0).derivative.roots.toFinset
  have hroot (ζ : ℂ) : ζ ∈ S ↔ q0 (F 0) ζ := by
    simp only [S, Multiset.mem_toFinset, mem_roots hne, IsRoot, q0]
  obtain ⟨M, hM⟩ := q136 S (F 0).eval ξ
    (fun ζ hζ => hpole ζ ((hroot ζ).mp hζ))
  obtain ⟨ε, hε, hεM⟩ := Metric.mem_nhds_iff.mp hM
  obtain ⟨B, hB⟩ := q33 n hn M
  let a₀ : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have hrecon (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) : q15 n (a₀ β) = F β :=
    q85 (F β) n (hF β hβ).1 (hF β hβ).2.1
  have hode (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) :
      HasDerivAt a₀ (q56 n (X ^ 2) (a₀ β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [q56, q55, pow_comp, X_comp,
      hrecon β hβ, q35] using! hder j β hβ
  have hbound (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1 ∩ ball ξ ε) : ‖a₀ β‖ ≤ B := by
    apply hB
    change q4 (q15 n (a₀ β)) ∧ _
    rw [hrecon β hβ.1]
    refine ⟨(hF β hβ.1).2.2, ?_⟩
    intro ζ hζ
    obtain ⟨η, hη, heq⟩ := q111 n hn F (ball (0 : ℂ) 1)
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected h0
      (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder
      (fun t ht η hη => q129 (by simpa using ht)
        (hcv η ((mem_roots hne).mp hη))) β hβ.1 ζ hζ
    rw [heq]
    exact hεM hβ.2 η ((hroot η).mpr hη)
  have hclosure : ξ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    simp only [mem_closedBall, dist_zero_right, hξ, le_refl]
  obtain ⟨W, a, hW, hξW, heq, ha⟩ := q135
    (q56 n (X ^ 2)) (q57 n (by omega) (X ^ 2))
    a₀ (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1) ξ hclosure hode ε B hε hbound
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

/-- The boundary polynomial is a genuine coefficient limit from inside
the unit disk. It is independent of arbitrary outside-domain values
of the family chosen by the ODE existence theorem. -/
theorem q138 (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ q4 (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((q35 (F β)).coeff j) β)
    (hcv : ∀ ζ, q0 (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, q0 (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ q4 p ∧
      Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
        (𝓝 (Polynomial.toFn n p)) := by
  obtain ⟨W, a, hW, hξW, heq, han, _⟩ :=
    q137 n hn F hF hder hcv ξ hξ hpole
  have hevent : (fun β => Polynomial.toFn n (F β)) =ᶠ[𝓝[ball (0 : ℂ) 1] ξ] a := by
    filter_upwards [show W ∈ 𝓝[ball (0 : ℂ) 1] ξ from nhdsWithin_le_nhds (hW.mem_nhds hξW),
      self_mem_nhdsWithin] with β hβW hβ
    exact (heq ⟨hβ, hβW⟩).symm
  have hlim : Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 (a ξ)) :=
    ((han ξ hξW).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hevent.symm
  haveI : NeBot (𝓝[ball (0 : ℂ) 1] ξ) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    simp only [mem_closedBall, dist_zero_right, hξ, le_refl])
  have htop : a ξ ⟨n - 1, by omega⟩ = 0 := by
    apply tendsto_nhds_unique ((continuous_apply ⟨n - 1, by omega⟩).tendsto (a ξ) |>.comp hlim)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with β hβ
    change 0 = (F β).coeff (n - 1)
    have H := (hF β hβ).2.2
    simpa only [q4, (hF β hβ).2.1] using H.symm
  refine ⟨q15 n (a ξ), q16 n _,
    q17 n _, (q21 n (by omega) _).mpr htop, ?_⟩
  simpa only [q88] using hlim

end EHP

end

section


noncomputable section

open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

/-- The critical resultant identity persists at a pole-free boundary
parameter. The boundary polynomial is specified by its coefficient
limit, not by evaluating an arbitrarily extended total family. -/
theorem q139 (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ q4 (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((q35 (F β)).coeff j) β)
    (hcv : ∀ ζ, q0 (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, q0 (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hlim : Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
      (𝓝 (Polynomial.toFn n p))) (w : ℂ) :
    q64 n p w =
      ((F 0).derivative.roots.map (fun ζ => q90 ξ ((F 0).eval ζ) - w)).prod := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hne : (F 0).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega)
  have hnb : NeBot (𝓝[ball (0 : ℂ) 1] ξ) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    simp only [mem_closedBall, dist_zero_right, hξ, le_refl])
  have hrecon := q85 p n hp hd
  have hl₀ := ((q66 n w) (Polynomial.toFn n p)
    (mem_univ _)).continuousAt.tendsto.comp hlim
  simp only [hrecon] at hl₀
  have hl : Tendsto (fun β => q64 n (F β) w)
      (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 (q64 n p w)) := by
    apply hl₀.congr'
    filter_upwards [self_mem_nhdsWithin] with β hβ
    simp only [Function.comp_apply,
      q85 (F β) n (hF β hβ).1 (hF β hβ).2.1]
  have hr : Tendsto
      (fun β => ((F 0).derivative.roots.map (fun ζ => q90 β ((F 0).eval ζ) - w)).prod)
      (𝓝[ball (0 : ℂ) 1] ξ)
      (𝓝 (((F 0).derivative.roots.map (fun ζ => q90 ξ ((F 0).eval ζ) - w)).prod)) := by
    apply tendsto_multiset_prod
    intro ζ hζ
    exact ((q91 (hpole ζ ((mem_roots hne).mp hζ))).continuousAt.sub
      continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique (hl.congr' ?_) hr
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact q110 n hn F (ball (0 : ℂ) 1) isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder
    (fun t ht ζ hζ => q129 (by simpa using ht)
      (hcv ζ ((mem_roots hne).mp hζ))) w β hβ

theorem q140 (ξ v : ℂ) (hξ : ‖ξ‖ = 1)
    (hv : ‖v‖ = 1) (hpole : 1 - ξ * v ≠ 0) :
    (ξ * q90 ξ v).re = -(1 / 2 : ℝ) := by
  have hcancel : q90 ξ v * (1 - ξ * v) = v := div_mul_cancel₀ v hpole
  have he : q90 ξ v = v * (1 + ξ * q90 ξ v) := by
    linear_combination hcancel
  have hnorm : ‖q90 ξ v‖ = ‖1 + ξ * q90 ξ v‖ := by
    calc
      ‖q90 ξ v‖ = ‖v * (1 + ξ * q90 ξ v)‖ := congrArg norm he
      _ = ‖1 + ξ * q90 ξ v‖ := by rw [norm_mul, hv, one_mul]
  have H := (q132 ξ (q90 ξ v)).mp hnorm
  rw [hξ] at H
  nlinarith

/-- All critical values of the limiting polynomial lie on the limiting
affine line when the original critical values lie on the unit circle. -/
theorem q141 (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ q4 (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((q35 (F β)).coeff j) β)
    (hcv : ∀ ζ, q0 (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, q0 (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ q4 p ∧
      Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
        (𝓝 (Polynomial.toFn n p)) ∧
      ∀ ζ, q0 p ζ → (ξ * p.eval ζ).re = -(1 / 2 : ℝ) := by
  obtain ⟨p, hp, hd, hc, hlim⟩ := q138 n hn F hF hder
    (fun ζ hζ => (hcv ζ hζ).le) ξ hξ hpole
  refine ⟨p, hp, hd, hc, hlim, ?_⟩
  intro ζ hζ
  have H := q139 n hn F hF hder (fun η hη => (hcv η hη).le)
    ξ hξ hpole p hp hd hlim (p.eval ζ)
  rw [q68 n hn p hp hd ζ hζ] at H
  obtain ⟨η, hη, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hη' : q0 (F 0) η := (mem_roots (derivative_ne_zero.mpr
    (by rw [(hF 0 h0).2.1]; omega))).mp hη
  rw [← sub_eq_zero.mp he]
  exact q140 ξ ((F 0).eval η) hξ (hcv η hη') (hpole η hη')

end EHP

end

section


noncomputable section

open Polynomial

namespace EHP

def q142 (p : ℂ[X]) (a b : ℂ) : ℂ[X] :=
  C (a ^ p.natDegree)⁻¹ * p.comp (C a * X + C b)

theorem q143 (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    (q142 p a b).natDegree = p.natDegree := by
  simp [q142, natDegree_C_mul (inv_ne_zero (pow_ne_zero _ ha)),
    natDegree_comp, natDegree_C_mul_X a ha]

theorem q144 (p : ℂ[X]) (hp : p.Monic)
    (a b : ℂ) (ha : a ≠ 0) : (q142 p a b).Monic := by
  have hl : (C a * X + C b : ℂ[X]).leadingCoeff = a := by
    rw [add_comm, leadingCoeff_add_of_degree_lt
      (degree_C_le.trans_lt (by rw [degree_C_mul_X ha]; norm_num)), leadingCoeff_C_mul_X]
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_comp (by simp [natDegree_C_mul_X a ha]), hp.leadingCoeff, hl,
    one_mul, inv_mul_cancel₀ (pow_ne_zero _ ha)]

theorem q145 (p : ℂ[X]) (a b z : ℂ) :
    (q142 p a b).eval z =
      (a ^ p.natDegree)⁻¹ * p.eval (a * z + b) := by
  simp [q142, eval_comp]

theorem q146 (p : ℂ[X]) (a b z : ℂ) :
    (q142 p a b).derivative.eval z =
      (a ^ p.natDegree)⁻¹ * a * p.derivative.eval (a * z + b) := by
  simp [q142, derivative_comp, eval_comp]
  ring

theorem q147 (p : ℂ[X]) (a b z : ℂ) (ha : a ≠ 0) :
    q0 (q142 p a b) z ↔
      q0 p (a * z + b) := by
  simp only [q0, q146, mul_eq_zero,
    inv_eq_zero, pow_ne_zero _ ha, ha, false_or]

end EHP

end

section


noncomputable section

open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal Pointwise ComplexConjugate

namespace EHP

theorem q148 (β u : ℂ) (hβ : ‖β‖ < 1) :
    u ∈ q90 β '' sphere (0 : ℂ) 1 ↔
      ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ = 1 := by
  have hs : sphere (0 : ℂ) 1 = {w : ℂ | ‖w‖ = 1} := by
    ext w; simp only [mem_sphere, dist_zero_right, mem_ofPred_eq]
  rw [hs, q133 β hβ]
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

/-- Positive source dilation and affine target normalization of the
moving circle. The scale is kept explicit to separate the algebraic
normalization from the choice of a real nth root. -/
def q149 (p : ℂ[X]) (β : ℂ) (a : ℝ) : ℂ[X] :=
  q142 p (a : ℂ)⁻¹ 0 - C (star β)

theorem q150 (p : ℂ[X]) (β z : ℂ) (a : ℝ) :
    (q149 p β a).eval z =
      (a : ℂ) ^ p.natDegree * p.eval ((a : ℂ)⁻¹ * z) - star β := by
  simp only [q149, eval_sub, eval_C, q145,
    inv_pow, inv_inv, add_zero]

theorem q151 (p : ℂ[X]) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
    (q149 p β a).natDegree = p.natDegree := by
  rw [q149, natDegree_sub_C,
    q143 p _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))]

theorem q152 (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
    (q149 p β a).Monic := by
  have hdeg := q143 p (a : ℂ)⁻¹ 0
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))
  change (q142 p (a : ℂ)⁻¹ 0 - C (star β)).leadingCoeff = 1
  rw [leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt
    (natDegree_pos_iff_degree_pos.mp (by simpa only [hdeg] using hn)))]
  exact q144 p hp _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha))

theorem q153 (p : ℂ[X]) (hc : q4 p)
    (hn : 2 ≤ p.natDegree) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
    q4 (q149 p β a) := by
  unfold q4 at hc ⊢
  rw [q151 p β a ha]
  simp only [q149, q142, map_zero, add_zero, coeff_sub,
    coeff_C_mul, comp_C_mul_X_coeff, hc, zero_mul, mul_zero, coeff_C,
    if_neg (by omega : p.natDegree - 1 ≠ 0), sub_zero]

theorem q154 (p : ℂ[X]) (β : ℂ) (hβ : ‖β‖ < 1)
    (a : ℝ) (ha : 0 < a) (hpow : a ^ p.natDegree = 1 - ‖β‖ ^ 2) :
    q117 (q149 p β a) =
      (fun z : ℂ => (a : ℂ) * z) '' (p.eval ⁻¹' (q90 β '' sphere (0 : ℂ) 1)) := by
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpowc : (a : ℂ) ^ p.natDegree = ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hpow
  ext z
  simp only [mem_lemniscate, q150, hpowc]
  constructor
  · intro hz
    refine ⟨(a : ℂ)⁻¹ * z, ?_, ?_⟩
    · exact (q148 β _ hβ).mpr hz
    · simp only [← mul_assoc, mul_inv_cancel₀ hac, one_mul]
  · rintro ⟨w, hw, rfl⟩
    simpa only [← mul_assoc, inv_mul_cancel₀ hac, one_mul] using
      (q148 β (p.eval w) hβ).mp hw

theorem q155 (p : ℂ[X]) (β : ℂ) (hβ : ‖β‖ < 1)
    (a : ℝ) (ha : 0 < a) (hpow : a ^ p.natDegree = 1 - ‖β‖ ^ 2) :
    q118 (q149 p β a) =
      ENNReal.ofReal a * μH[1] (p.eval ⁻¹' (q90 β '' sphere (0 : ℂ) 1)) := by
  rw [q118, q154 p β hβ a ha hpow]
  have he : (fun z : ℂ => (a : ℂ) * z) ''
      (p.eval ⁻¹' (q90 β '' sphere (0 : ℂ) 1)) =
      (a : ℂ) • (p.eval ⁻¹' (q90 β '' sphere (0 : ℂ) 1)) := by
    rfl
  rw [he, Measure.hausdorffMeasure_smul₀ zero_le_one (Complex.ofReal_ne_zero.mpr ha.ne')]
  simp only [NNReal.rpow_one, NNReal.smul_def, smul_eq_mul]
  congr 1
  apply NNReal.eq
  simp only [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
    Real.coe_toNNReal a ha.le]

theorem q156 (p : ℂ[X]) (β ζ : ℂ) (a : ℝ) (ha : a ≠ 0) :
    q0 (q149 p β a) ζ ↔
      q0 p ((a : ℂ)⁻¹ * ζ) := by
  have he : q0 (q149 p β a) ζ ↔
      q0 (q142 p (a : ℂ)⁻¹ 0) ζ := by
    simp only [q149, q0, derivative_sub,
      derivative_C, sub_zero]
  rw [he, q147 p _ _ _
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha)), add_zero]

def q157 (n : ℕ) (β : ℂ) : ℝ :=
  (1 - ‖β‖ ^ 2) ^ ((n : ℝ)⁻¹)

theorem q158 (n : ℕ) (hn : 0 < n) (β : ℂ) (hβ : ‖β‖ < 1) :
    0 < q157 n β ∧
      q157 n β ^ n = 1 - ‖β‖ ^ 2 := by
  have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  exact ⟨Real.rpow_pos_of_pos ht _, Real.rpow_inv_natCast_pow ht.le hn.ne'⟩

theorem q159
    (p : ℂ[X]) (hn : 0 < p.natDegree) (β : ℂ) (hβ : ‖β‖ < 1)
    (hc : ∀ ζ, q0 p ζ → p.eval ζ ∈ q90 β '' sphere (0 : ℂ) 1) :
    ∀ ζ, q0
      (q149 p β (q157 p.natDegree β)) ζ →
      ‖(q149 p β (q157 p.natDegree β)).eval ζ‖ = 1 := by
  obtain ⟨ha, hapow⟩ := q158 p.natDegree hn β hβ
  intro ζ hζ
  have hz := (q156 p β ζ _ ha.ne').mp hζ
  have H := (q148 β _ hβ).mp (hc _ hz)
  rw [q150]
  have hapowc : (q157 p.natDegree β : ℂ) ^ p.natDegree =
      ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hapow
  rw [hapowc]
  exact H

end EHP

end

open Polynomial Complex Metric Set MeasureTheory Filter Erdos114
open scoped Topology ENNReal NNReal ComplexConjugate

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro n hn q hq hd hcv
  have hn2 : 2 ≤ n := by omega
  let c : ℂ := -q.nextCoeff / q.natDegree
  let p := q.comp (X + C c)
  have hp : p.Monic := EHP.q126 q hq c
  have hpd : p.natDegree = n := (EHP.q127 q c).trans hd
  have hpc : EHP.q4 p := by
    unfold EHP.q4
    rw [← nextCoeff_of_natDegree_pos (by omega)]
    dsimp only [p]
    rw [EHP.q128 q hq c]
    dsimp only [c]
    field_simp [show (q.natDegree : ℂ) ≠ 0 by exact_mod_cast (show q.natDegree ≠ 0 by omega)]
    <;> ring
  have heval (z : ℂ) : p.eval z = q.eval (z + c) := by simp [p, eval_comp]
  have hcrit (z : ℂ) : p.derivative.IsRoot z ↔ q.derivative.IsRoot (z + c) := by
    simp [p, derivative_comp, IsRoot, eval_comp]
  have hpcv (z : ℂ) (hz : EHP.q0 p z) : ‖p.eval z‖ = 1 := by
    rw [heval]
    exact hcv _ ((hcrit z).mp hz)
  obtain ⟨G,hG0,hG,hder⟩ := EHP.q116 n hn2 p hp hpd hpc
    (fun z hz => (hpcv z hz).le)
  have hGcv (z : ℂ) (hz : EHP.q0 (G 0) z) : ‖(G 0).eval z‖ = 1 := by
    rw [hG0] at hz ⊢
    exact hpcv z hz
  let ξ : ℝ → ℂ := fun t => cexp ((t : ℂ) * I)
  have hξ (t : ℝ) : ‖ξ t‖ = 1 := by simp [ξ, Complex.norm_exp, Complex.mul_re]
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hcpole (β : ℂ) (hb : β ∈ ball (0 : ℂ) 1) (z : ℂ)
      (hz : z ∈ (G 0).derivative.roots) : 1 - β * (G 0).eval z ≠ 0 :=
    EHP.q129 (by simpa using hb) (hGcv z ((mem_roots
      (derivative_ne_zero.mpr (by rw [(hG 0 hzero).2.1]; omega))).mp hz)).le
  have hpole (t : ℝ) (ht : ∀ z, q.derivative.IsRoot z → ξ t * q.eval z ≠ 1) :
      ∀ z, EHP.q0 (G 0) z → 1 - ξ t * (G 0).eval z ≠ 0 := by
    intro z hz
    rw [hG0] at hz ⊢
    rw [heval]
    exact sub_ne_zero.mpr (Ne.symm (ht _ ((hcrit z).mp hz)))
  have hex (t : ℝ) : ∃ f : ℂ[X],
      (∀ z, q.derivative.IsRoot z → ξ t * q.eval z ≠ 1) →
      f.Monic ∧ f.natDegree = n ∧
      Tendsto (fun β => Polynomial.toFn n (G β)) (𝓝[ball (0 : ℂ) 1] (ξ t))
        (𝓝 (Polynomial.toFn n f)) := by
    by_cases ht : ∀ z, q.derivative.IsRoot z → ξ t * q.eval z ≠ 1
    · obtain ⟨f,hf,hfd,_,hl⟩ := EHP.q138 n hn2 G hG hder
        (fun z hz => (hGcv z hz).le) (ξ t) (hξ t) (hpole t ht)
      exact ⟨f,fun _ => ⟨hf,hfd,hl⟩⟩
    · exact ⟨0,fun H => (ht H).elim⟩
  choose F hF using hex
  let β : ℝ → ℝ → ℂ := fun r t => (r : ℂ) * ξ t
  let a : ℝ → ℝ := fun r => (1-r^2) ^ (1 / (n : ℝ))
  let P : ℝ → ℝ → ℂ[X] := fun r t =>
    EHP.q149 (G (β r t)) (β r t) (a r)
  have hβnorm (r t : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : ‖β r t‖ = r := by
    simp [β, hξ t, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
  have hβ (r t : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : β r t ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball, dist_zero_right, hβnorm r t hr] using hr.2
  have ha (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < a r :=
    Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _
  have hapow (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : a r ^ n = 1 - r ^ 2 := by
    dsimp only [a]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (by nlinarith [hr.1, hr.2]) (by omega)
  have hstar (r t : ℝ) : star (β r t) = (r : ℂ) * cexp (-(t : ℂ) * I) := by
    simp only [β, ξ, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_I, mul_neg, neg_mul]
    ring
  refine ⟨c,G,F,P,hG0,fun b hb => ⟨(hG b hb).1,(hG b hb).2.1,by
    simpa only [EHP.q4,(hG b hb).2.1] using (hG b hb).2.2⟩,hder,?_,?_,?_⟩
  · intro t ht
    obtain ⟨hf,hfd,hl⟩ := hF t ht
    refine ⟨hf,hfd,?_,?_⟩
    · intro z hz
      let w := z-c
      have hw : EHP.q0 (G 0) w := by
        rw [hG0]
        apply (hcrit w).mpr
        simpa [w] using hz
      have he : (G 0).eval w = q.eval z := by
        rw [hG0,heval]; simp [w]
      have H := EHP.q139 n hn2 G hG hder (fun z hz => (hGcv z hz).le)
        (ξ t) (hξ t) (hpole t ht) (F t) hf hfd hl (EHP.q90 (ξ t) ((G 0).eval w))
      have hzroot : w ∈ (G 0).derivative.roots :=
        (mem_roots (derivative_ne_zero.mpr (by rw [(hG 0 hzero).2.1]; omega))).mpr hw
      have hprod : ((G 0).derivative.roots.map (fun z =>
          EHP.q90 (ξ t) ((G 0).eval z) - EHP.q90 (ξ t) ((G 0).eval w))).prod = 0 :=
        Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨w,hzroot,sub_self _⟩)
      rw [hprod,EHP.q67 n (by omega) (F t) hf hfd] at H
      obtain ⟨y,hy,hval⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H)
      exact ⟨y,(mem_roots (derivative_ne_zero.mpr (by omega))).mp hy,by
        simpa [EHP.q90,he,ξ] using sub_eq_zero.mp hval⟩
    · intro k
      have hlim : Tendsto (fun b => (G b).coeff k) (𝓝[ball (0 : ℂ) 1] (ξ t))
          (𝓝 ((F t).coeff k)) := by
        have H := ((EHP.q20 n k).tendsto
          (Polynomial.toFn n (F t))).comp hl
        rw [EHP.q85 (F t) n hf hfd] at H
        apply H.congr'
        filter_upwards [self_mem_nhdsWithin] with b hb
        simp only [Function.comp_apply, EHP.q85 (G b) n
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
      apply (hlim.comp hbT).congr'
      filter_upwards [self_mem_nhdsWithin,
        (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with r hr hr0
      have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨hr0,hr⟩
      have hac : (a r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha r hr').ne'
      have hapc : (a r : ℂ)^n = (1 - r^2 : ℂ) := by exact_mod_cast hapow r hr'
      have hpoly : C ((1-r^2 : ℂ)⁻¹) *
          ((P r t).comp (C (a r : ℂ) * X) + C (r * cexp (-(t : ℂ) * I))) = G (β r t) := by
        apply Polynomial.funext
        intro z
        simp only [eval_mul,eval_C,eval_add,eval_comp,eval_X,P,EHP.q150]
        rw [(hG _ (hβ r t hr')).2.1,hapc,hstar r t,←mul_assoc,inv_mul_cancel₀ hac,one_mul,sub_add_cancel]
        rw [←mul_assoc,inv_mul_cancel₀ (by rw [←hapc]; exact pow_ne_zero _ hac),one_mul]
      simpa only [Function.comp_apply,a,hpoly]
  · intro r hr t
    have hb := hβ r t hr
    have hab := (ha r hr).ne'
    refine ⟨EHP.q152 (G (β r t)) (hG _ hb).1 (by rw [(hG _ hb).2.1]; omega) _ _ hab,
      (EHP.q151 _ _ _ hab).trans (hG _ hb).2.1,?_⟩
    intro y hy
    have hy' := (EHP.q156 (G (β r t)) (β r t) y _ hab).mp hy
    obtain ⟨z,hz,he⟩ := EHP.q111 n hn2 G (ball (0 : ℂ) 1)
      isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected hzero
      (fun b hb => ⟨(hG b hb).1,(hG b hb).2.1⟩) (hG 0 hzero).2.2 hder hcpole _ hb _ hy'
    have hz' : q.derivative.IsRoot (z+c) := (hcrit z).mp (by simpa only [hG0, EHP.q0, IsRoot] using hz)
    have he' : (G 0).eval z = q.eval (z+c) := by rw [hG0,heval]
    refine ⟨z+c,hz',?_⟩
    change (EHP.q149 (G (β r t)) (β r t) (a r)).eval y = _
    rw [EHP.q150,(hG _ hb).2.1,he,he',hstar]
    have hapc : (a r : ℂ)^n = (1 - r^2 : ℂ) := by exact_mod_cast hapow r hr
    rw [hapc]
    have hden : 1 - β r t * q.eval (z+c) ≠ 0 :=
      EHP.q129 (by simpa using hb) (hcv _ hz').le
    have hexp : ξ t * cexp (-(t : ℂ)*I) = 1 := by
      dsimp only [ξ]
      rw [←Complex.exp_add]
      simp
    dsimp only [EHP.q90]
    simp only [β,ξ] at hden ⊢
    have hexp' : cexp ((t : ℂ)*I) * cexp (-(t : ℂ)*I) = 1 := hexp
    apply (eq_div_iff hden).mpr
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hden]
    linear_combination (r : ℂ)^2 * q.eval (z+c) * (hexp'-1)
  · intro r hr t
    dsimp only
    have hb := hβ r t hr
    have H := EHP.q155 (G (β r t)) (β r t)
      (by simpa using hb) (a r) (ha r hr)
      (by rw [(hG _ hb).2.1,hapow r hr,hβnorm r t hr])
    change (1-r^2)^(-(1/(n:ℝ))) * (EHP.q118 (P r t)).toReal = _
    rw [show EHP.q118 (P r t) = _ from H,ENNReal.toReal_mul,ENNReal.toReal_ofReal (ha r hr).le]
    rw [←mul_assoc,Real.rpow_neg (by nlinarith [hr.1,hr.2] : 0 ≤ 1-r^2)]
    change (a r)⁻¹ * a r * _ = _
    rw [inv_mul_cancel₀ (ha r hr).ne',one_mul]
    rfl
