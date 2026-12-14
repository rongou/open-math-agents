import OMAReductions.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1
import Mathlib

-- Parent proof proofs/LatinSquare.growthRateZn.R1.H1.R1.H2.lean by @frank-embleton reused below (OMA.solution renamed
-- OMA.reusedParent; its own modified copy of namespace OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1 renamed
-- OMA.ParentCopyLSQ, since this file imports that reduction).

/-!
# Absolute minor-arc estimate for cyclic Latin squares

We strengthen the signed estimate from PR #121320 to an absolute third-moment estimate.
The spectral estimates and decomposition adapt PR #113170; the sparse and medium bounds
below are extracted from PR #121320.
-/
-- Credit: @frank-embleton, pi / gpt-6.2-astra
section

/-!
# Balanced sparse and medium characters for the minor arcs

For the unnormalized permutation Fourier transform on a cyclic group, translation of the range
annihilates every character whose coordinates have nonzero sum. Parseval and invariance under
permuting coordinates give a finite bound on any union or subset of large frequency orbits.
Their normalized cubic contribution has norm at most 1/n. The remaining two estimates concern
balanced, small-orbit characters, divided at one percent defect from a constant.

The Parseval and orbit argument follows Section 2 of Eberhard, Manners and Mrazović,
*Additive triples of bijections, or the toroidal semiqueens problem*.
https://arxiv.org/abs/1510.05987
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace OMA.ParentCopyLSQ.Estimates

theorem castFinEquiv {n : ℕ} [NeZero n] (i : Fin n) :
    (i.val:ZMod n) = ZMod.finEquiv n i := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact ZMod.natCast_zmod_val (n := n+1) i

theorem characterFormula {n : ℕ} [NeZero n] (a : ZMod n) : ZMod.stdAddChar a =
    Complex.exp (2*Real.pi*Complex.I*(a.val:ℂ)/(n:ℂ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

set_option maxHeartbeats 1600000 in
/-- The nonzero-sum frequencies vanish. For any collection of the remaining frequencies whose
coordinate orbits satisfy the stated threshold, Parseval bounds the normalized cubic sum. -/
theorem spectralEstimates (n : ℕ) [NeZero n] :
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    (∀ r : Fin n → ZMod n, (∑ i, r i) ≠ 0 → F r = 0) ∧
    (∀ s : Finset (Fin n → ZMod n), (∀ r ∈ s, (n^n)^3 ≤ n.factorial^3*(orbit r).card) →
      (∑ r ∈ s, ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) ≤ 1/(n:ℝ)) := by
  classical
  let phase (r v : Fin n → ZMod n) : ℂ := ∏ i, ZMod.stdAddChar (r i*v i)
  let coefficient (r : Fin n → ZMod n) : ℂ :=
    ∑ π : Equiv.Perm (Fin n), phase r (fun i => ((π i).val:ZMod n))
  let frequencyOrbit (r : Fin n → ZMod n) : Finset (Fin n → ZMod n) :=
    univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
  have phaseSub (r v w : Fin n → ZMod n) :
      phase r v * starRingEnd ℂ (phase r w) = phase r (fun i => v i-w i) := by
    unfold phase
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change ZMod.stdAddChar (r i*v i)*starRingEnd ℂ (ZMod.stdAddChar (r i*w i)) = ZMod.stdAddChar (r i*(v i-w i))
    rw [sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have phaseOrthogonal (v : Fin n → ZMod n) :
      (∑ r : Fin n → ZMod n, phase r v) = if ∀ i, v i=0 then (n:ℂ)^n else 0 := by
    unfold phase
    rw [← Fintype.prod_sum (fun i x => ZMod.stdAddChar (x*v i))]
    have scalar (d : ZMod n) : (∑ a : ZMod n, ZMod.stdAddChar (a*d)) = if d=0 then (n:ℂ) else 0 := by
      by_cases h : d = 0
      · simp [h, ZMod.card]
      · rw [if_neg h]
        simpa only [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)
    simp_rw [scalar]
    split_ifs with hv
    · simp [hv]
    · push Not at hv
      obtain ⟨i,hi⟩ := hv
      exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)
  have permutationParseval :
      (∑ r : Fin n → ZMod n, ‖coefficient r‖^2) = (n:ℝ)^n*(n.factorial:ℝ) := by
    classical
    let V (π : Equiv.Perm (Fin n)) (i : Fin n) : ZMod n := (π i).val
    have hterm (r : Fin n → ZMod n) : coefficient r * starRingEnd ℂ (coefficient r) =
        ∑ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), phase r (fun i => V t.1 i - V t.2 i) := by
      change (∑ π, phase r (V π)) * starRingEnd ℂ (∑ π, phase r (V π)) = _
      rw [map_sum, Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => phaseSub r (V π) (V τ)
    have equal (π τ : Equiv.Perm (Fin n)) : (∀ i, V π i-V τ i = 0) ↔ π=τ := by
      constructor
      · intro hh
        ext i
        have val := congrArg ZMod.val (sub_eq_zero.mp (hh i))
        simpa only [V, ZMod.val_natCast_of_lt (π i).isLt, ZMod.val_natCast_of_lt (τ i).isLt] using val
      · rintro rfl i
        simp
    have hc : (∑ r : Fin n → ZMod n, coefficient r*starRingEnd ℂ (coefficient r)) = (n:ℂ)^n*(n.factorial:ℂ) := by
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp_rw [phaseOrthogonal, equal]
      rw [Fintype.sum_prod_type]
      simp [Fintype.card_perm, mul_comm]
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hc
    exact_mod_cast hc
  have coefficientReindex (r : Fin n → ZMod n) (σ : Equiv.Perm (Fin n)) :
      coefficient (r ∘ σ) = coefficient r := by
    classical
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := {
      toFun := fun π => σ.symm.trans π
      invFun := fun π => σ.trans π
      left_inv := fun π => by ext i; simp
      right_inv := fun π => by ext i; simp }
    unfold coefficient
    rw [← e.sum_comp (fun π : Equiv.Perm (Fin n) => phase r (fun i => ((π i).val:ZMod n)))]
    refine Finset.sum_congr rfl fun π _ => ?_
    unfold phase
    rw [← Equiv.prod_comp σ (fun j => ZMod.stdAddChar (r j * (((e π) j).val : ZMod n)))]
    simp [e]
  have orbitSquareBound (r : Fin n → ZMod n) :
      ((frequencyOrbit r).card:ℝ)*‖coefficient r‖^2 ≤ (n:ℝ)^n*(n.factorial:ℝ) := by
    classical
    have eq (s) (hs : s ∈ frequencyOrbit r) : coefficient s = coefficient r := by
      obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hs
      exact coefficientReindex r σ
    calc
      _ = ∑ s ∈ frequencyOrbit r, ‖coefficient r‖^2 := by simp
      _ = ∑ s ∈ frequencyOrbit r, ‖coefficient s‖^2 := Finset.sum_congr rfl (fun s hs => by rw [eq s hs])
      _ ≤ ∑ s : Fin n → ZMod n, ‖coefficient s‖^2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun i _ _ => by positivity)
      _ = _ := permutationParseval
  have highCoefficient (r : Fin n → ZMod n)
      (h : (n^n)^3 ≤ n.factorial^3*(frequencyOrbit r).card) :
      ‖coefficient r‖ ≤ (n.factorial:ℝ)^2/(n:ℝ)^n := by
    let N := (n:ℝ)^n
    let A := (n.factorial:ℝ)
    let V := ((frequencyOrbit r).card:ℝ)
    have n0 : n ≠ 0 := NeZero.ne n
    have Npos : 0 < N := by dsimp [N]; positivity
    have Apos : 0 < A := by dsimp [A]; positivity
    have hv : N^3 ≤ A^3*V := by dsimp [N,A,V]; exact_mod_cast h
    have ob : V*‖coefficient r‖^2 ≤ N*A := orbitSquareBound r
    have hs : (N*‖coefficient r‖)^2 ≤ (A^2)^2 := by
      apply (mul_le_mul_iff_right₀ Npos).mp
      calc
        N*(N*‖coefficient r‖)^2 = N^3*‖coefficient r‖^2 := by ring
        _ ≤ (A^3*V)*‖coefficient r‖^2 := mul_le_mul_of_nonneg_right hv (by positivity)
        _ = A^3*(V*‖coefficient r‖^2) := by ring
        _ ≤ A^3*(N*A) := mul_le_mul_of_nonneg_left ob (by positivity)
        _ = N*(A^2)^2 := by ring
    have ht := (sq_le_sq₀ (mul_nonneg Npos.le (norm_nonneg _)) (sq_nonneg A)).mp hs
    exact (le_div_iff₀ Npos).mpr (by rwa [mul_comm])
  have highThirdMoment (s : Finset (Fin n → ZMod n))
      (h : ∀ r ∈ s, (n^n)^3 ≤ n.factorial^3*(frequencyOrbit r).card) :
      (∑ r ∈ s, ‖coefficient r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) ≤ 1/(n:ℝ) := by
    classical
    let A := (n.factorial:ℝ)
    let N := (n:ℝ)^n
    have n0 : n ≠ 0 := NeZero.ne n
    have np : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero n0
    have Apos : 0 < A := by dsimp [A]; positivity
    have Npos : 0 < N := by dsimp [N]; positivity
    have ob : (∑ r ∈ s, ‖coefficient r‖^2) ≤ N*A := by
      rw [← permutationParseval]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by positivity)
    have lim : (∑ r ∈ s, ‖coefficient r‖^3) ≤ A^3 := calc
      _ = ∑ r ∈ s, ‖coefficient r‖^2*‖coefficient r‖ := by simp only [pow_succ ‖coefficient _‖ 2]
      _ ≤ ∑ r ∈ s, ‖coefficient r‖^2*(A^2/N) := Finset.sum_le_sum
        (fun r hr => mul_le_mul_of_nonneg_left (highCoefficient r (h r hr)) (sq_nonneg _))
      _ = (∑ r ∈ s, ‖coefficient r‖^2)*(A^2/N) := (Finset.sum_mul ..).symm
      _ ≤ (N*A)*(A^2/N) := mul_le_mul_of_nonneg_right ob (by positivity)
      _ = _ := by field_simp [Npos.ne']
    calc
      _ ≤ A^3/((n:ℝ)*A^3) := div_le_div_of_nonneg_right lim (by positivity)
      _ = 1/(n:ℝ) := by field_simp [np.ne',Apos.ne']
  have zeroOffBalanced (r : Fin n → ZMod n) (h : ∑ i, r i ≠ 0) :
      coefficient r = 0 := by
    classical
    let T := Equiv.addRight (1:Fin n)
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := {
      toFun := fun π => π.trans T
      invFun := fun π => π.trans T.symm
      left_inv := fun π => by ext i; simp
      right_inv := fun π => by ext i; simp }
    have hc (s : Finset (Fin n)) : ZMod.stdAddChar (∑ i ∈ s, r i) = ∏ i ∈ s, ZMod.stdAddChar (r i) := by
      induction s using Finset.induction with
      | empty => simp
      | @insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]
    have shifted (π : Equiv.Perm (Fin n)) :
        phase r (fun i => (((e π) i).val:ZMod n)) =
        phase r (fun i => ((π i).val:ZMod n)) * ZMod.stdAddChar (∑ i, r i) := by
      unfold phase
      rw [hc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only
      have eq : (((e π) i).val : ZMod n) = ((π i).val:ZMod n) + 1 := by
        rw [castFinEquiv, castFinEquiv]
        change ZMod.finEquiv n (π i+1) = ZMod.finEquiv n (π i)+1
        rw [map_add, map_one]
      rw [eq, mul_add, mul_one, AddChar.map_add_eq_mul]
    have inv : coefficient r = coefficient r * ZMod.stdAddChar (∑ i, r i) := by
      unfold coefficient
      calc
        (∑ π : Equiv.Perm (Fin n), phase r (fun i => ((π i).val:ZMod n))) =
            ∑ π : Equiv.Perm (Fin n), phase r (fun i => (((e π) i).val:ZMod n)) :=
          (e.sum_comp (fun π => phase r (fun i => ((π i).val:ZMod n)))).symm
        _ = _ := by simp_rw [shifted]; rw [Finset.sum_mul]
    have hn : ZMod.stdAddChar (∑ i, r i) ≠ 1 := by
      intro hh
      exact h (ZMod.injective_stdAddChar (hh.trans (ZMod.stdAddChar (N := n)).map_zero_eq_one.symm))
    have hz : coefficient r*(ZMod.stdAddChar (∑ i, r i)-1) = 0 := by linear_combination -inv
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn)
  exact ⟨zeroOffBalanced, highThirdMoment⟩

end OMA.ParentCopyLSQ.Estimates

open Finset Filter
open scoped BigOperators Topology Classical

namespace OMA.ParentCopyLSQ.Estimates

theorem filterClassical {ι : Type*} (s : Finset ι) (p : ι → Prop) [d : DecidablePred p] :
    s.filter p = @Finset.filter ι p (fun _ => Classical.propDecidable _) s :=
  @Finset.filter_congr_decidable ι s p d (fun _ => Classical.propDecidable _)

theorem partitionThird {ι : Type*} [Fintype ι] (M B G S : ι → Prop)
    (w : ι → ℝ) (hz : ∀ i, ¬B i → w i=0) :
    (∑ i ∈ univ.filter M, w i) = (∑ i ∈ univ.filter (fun i => M i ∧ G i), w i) +
      (∑ i ∈ univ.filter (fun i => M i ∧ B i ∧ ¬G i ∧ S i), w i) +
      (∑ i ∈ univ.filter (fun i => M i ∧ B i ∧ ¬G i ∧ ¬S i), w i) := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hm : M i <;> by_cases hb : B i <;> by_cases hg : G i <;> by_cases hs : S i <;>
    simp [hm,hb,hg,hs,hz]

theorem normMass {ι : Type*} (n : ℕ) (F : ι → ℂ) (s : Finset ι) :
    ‖(∑ r ∈ s, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤
      (∑ r ∈ s, ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) := by
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum (fun r _ => by simp [pow_succ])

set_option maxHeartbeats 600000 in
theorem splitEstimate {ι : Type*} [Fintype ι] (n : ℕ) (M B G S : ι → Prop) (F : ι → ℂ)
    (balanced : ∀ r, ¬B r → F r = 0)
    (high : ∀ s : Finset ι, (∀ r ∈ s, G r) →
      (∑ r ∈ s, ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) ≤ 1/(n:ℝ)) :
    (∑ r ∈ univ.filter M, ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) ≤
      1/(n:ℝ) + (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) +
        (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ ¬S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) := by
  let w := fun r => ‖F r‖^3
  have hw : ∀ r, ¬B r → w r=0 := fun r hr => by
    have hf : F r=0 := balanced r hr
    simp [w,hf]
  rw [partitionThird M B G S w hw, add_div, add_div]
  apply add_le_add_left
  apply add_le_add_left
  exact high (univ.filter (fun r => M r ∧ G r)) (fun r hr => (Finset.mem_filter.mp hr).2.2)

set_option maxHeartbeats 1200000 in
theorem pointwiseSplit (n : ℕ) [NeZero n] (M S : (Fin n → ZMod n) → Prop) :
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let G (r : Fin n → ZMod n) := (n^n)^3 ≤ n.factorial^3*(orbit r).card
    let B (r : Fin n → ZMod n) := (∑ i, r i)=0
    (∑ r ∈ univ.filter M, ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) ≤
      1/(n:ℝ) + (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) +
        (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ ¬S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) := by
  intro F orbit G B
  obtain ⟨balanced, high⟩ := spectralEstimates n
  simpa only [filterClassical] using (splitEstimate n M B G S F balanced high)

end OMA.ParentCopyLSQ.Estimates

open Finset Filter OMA.ParentCopyLSQ.Estimates
open scoped BigOperators Topology Classical

namespace OMA.ParentCopyLSQ

/-- The absolute cubic mass of balanced characters between logarithmic defect and one percent defect,
after deleting the large permutation orbits. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0)

/-- The absolute cubic mass of balanced characters separated from every constant by more than
one percent of the coordinates, after deleting the large permutation orbits. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ ¬ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0)

section Proof

set_option maxHeartbeats 1600000 in
/-- Even without cancellation among the Fourier phases, the minor arcs have negligible mass. -/
theorem unsigned_minor : H1 → H2 → Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    (∑ r ∈ univ.filter minor, ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0) := by
  intro ha hb
  let mass (k : ℕ) (sparse : Bool) :=
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ if sparse then near r else ¬ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)
  change Tendsto (fun k => mass k true) atTop (𝓝 0) at ha
  change Tendsto (fun k => mass k false) atTop (𝓝 0) at hb
  have oddTop : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk using (by omega)
  have castTop : Tendsto (fun k : ℕ => ((2*k+1 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp oddTop
  have invn : Tendsto (fun k : ℕ => 1/((2*k+1 : ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop castTop
  have lim : Tendsto (fun k : ℕ => 1/((2*k+1 : ℕ):ℝ)+mass k true+mass k false) atTop (𝓝 0) := by
    simpa only [add_zero] using (invn.add ha).add hb
  refine squeeze_zero (fun k => by dsimp only; positivity) (fun k => ?_) lim
  dsimp only
  simpa [mass, filterClassical] using (pointwiseSplit (2*k+1)
    (fun r => ¬ ∃ c : ZMod (2*k+1), (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 (2*k+1))
    (fun r => ∃ c : ZMod (2*k+1), (univ.filter (fun i => r i ≠ c)).card ≤ (2*k+1)/100))

theorem main (ha : H1) (hb : H2) : OMA.R_LatinSquare_growthRateZn_R1_H1_R1.H2 := by
  unfold OMA.R_LatinSquare_growthRateZn_R1_H1_R1.H2
  refine squeeze_zero_norm (fun k => ?_) (unsigned_minor ha hb)
  dsimp only
  simp_rw [← characterFormula]
  exact normMass _ _ _

end Proof

end OMA.ParentCopyLSQ

end

-- Source: .oma/OrbitAverage.lean
section

open Finset
namespace OrbitAverage
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

def occ (r : A → B) (j : B) := (univ.filter fun i => r i = j).card
noncomputable def cls (r : A → B) : Finset (A → B) := by
  classical exact univ.filter fun s => ∀ j, occ s j = occ r j

lemma occ_comp (r : A → B) (p : Equiv.Perm A) (j : B) : occ (r ∘ p) j = occ r j := by
  classical
  apply Finset.card_equiv p
  simp [Function.comp]

lemma mem_cls_iff (r s : A → B) : s ∈ cls r ↔ ∃ p : Equiv.Perm A, s = r ∘ p := by
  classical
  simp only [cls,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    have hh (j : B) : Nonempty ({i // s i = j} ≃ {i // r i = j}) := by
      apply Fintype.card_eq.mp
      simpa [occ, Fintype.card_subtype] using h j
    let e := fun j => (hh j).some
    exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨p,rfl⟩; exact occ_comp r p

theorem average [DecidableEq A] (r : A → B) (g : (A → B) → ℂ) :
    ((cls r).card : ℂ) * (∑ p : Equiv.Perm A, g (r ∘ p)) =
      ((Fintype.card A).factorial : ℂ) * ∑ s ∈ cls r, g s := by
  classical
  have row (s : A → B) (hs : s ∈ cls r) :
      (∑ p : Equiv.Perm A, g (s ∘ p)) = ∑ p : Equiv.Perm A, g (r ∘ p) := by
    obtain ⟨q,rfl⟩ := (mem_cls_iff _ _).1 hs
    exact Equiv.sum_comp (Equiv.mulLeft q) (fun p : Equiv.Perm A => g (r ∘ p))
  have col (p : Equiv.Perm A) : (∑ s ∈ cls r, g (s ∘ p)) = ∑ s ∈ cls r, g s := by
    let e : (A → B) ≃ (A → B) := { toFun := fun f => f ∘ p, invFun := fun f => f ∘ p.symm,
                                     left_inv := fun f => by ext; simp, right_inv := fun f => by ext; simp }
    apply Finset.sum_equiv e _ (fun _ _ => rfl)
    intro s; simp [cls, e, occ_comp]
  calc
    _ = ∑ s ∈ cls r, ∑ p : Equiv.Perm A, g (s ∘ p) := by
      symm; calc
        _ = ∑ _s ∈ cls r, ∑ p : Equiv.Perm A, g (r ∘ p) := sum_congr rfl row
        _ = _ := by simp
    _ = _ := by rw [sum_comm]; simp_rw [col]; simp [Fintype.card_perm]

end OrbitAverage

end

-- Source: .oma/ProfileOrbit.lean
section

open Finset OrbitAverage
namespace ProfileOrbit
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem factorial_eq (r : A → B) :
    (cls r).card * (∏ j, (occ r j).factorial) = (Fintype.card A).factorial := by
  classical
  have h := average r (fun s => if s = r then (1:ℂ) else 0)
  have hr : r ∈ cls r := (mem_cls_iff r r).mpr ⟨1,rfl⟩
  have hh : (∑ p : Equiv.Perm A, if r ∘ p = r then (1:ℂ) else 0) =
      (Fintype.card {p : Equiv.Perm A // r ∘ p = r} : ℂ) := by simp [Fintype.card_subtype]
  simp only [hh, sum_ite_eq', hr, if_true, mul_one] at h
  rw [DomMulAct.stabilizer_card] at h
  simpa [occ, Fintype.card_subtype] using (show (cls r).card *
    (∏ j, (Fintype.card {a // r a = j}).factorial) = _ by exact_mod_cast h)

lemma sum_occ (r : A → B) : ∑ j, occ r j = Fintype.card A := by
  classical
  simpa [occ,Fintype.card_subtype] using (Fintype.card_congr (Equiv.sigmaFiberEquiv r))

theorem card_cls (r : A → B) : (cls r).card = Nat.multinomial univ (occ r) := by
  have h := Nat.multinomial_spec univ (occ r)
  rw [sum_occ] at h
  have hg := factorial_eq r
  rw [mul_comm, ← h] at hg
  exact Nat.eq_of_mul_eq_mul_left (prod_pos fun _ _ => Nat.factorial_pos _) hg

lemma pow_le_choose (a b : ℕ) (h : a ≤ b) : 2^a ≤ (a+b).choose a := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    have hba : a+1 ≤ b := h
    have h1 := ih b (by omega)
    have hh : (a+(a+1)).choose (a+1) = (a+(a+1)).choose a := by
      rw [← Nat.choose_symm (show a ≤ a+(a+1) by omega)]; congr 1 <;> omega
    have h2 := (ih (a+1) (by omega)).trans (hh.symm.le.trans
      (Nat.choose_le_choose (a+1) (show a+(a+1) ≤ a+b by omega)))
    rw [Nat.succ_add, Nat.choose_succ_succ, pow_succ]; exact (Nat.mul_two _).le.trans (Nat.add_le_add h1 h2)

/-- An orbit with no class larger than M grows at least exponentially in the defect. -/
lemma multinomial_ge {B : Type*} [DecidableEq B] (s : Finset B) (f : B → ℕ)
    (p : B) (hp : p ∉ s) (hmax : ∀ i ∈ s, f i ≤ f p) :
    2^(∑ i ∈ s, f i) ≤ Nat.multinomial (insert p s) f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hap : a ≠ p := by grind
    have hps : p ∉ s := by grind
    have ho := ih hps (fun i hi => hmax _ (mem_insert_of_mem hi))
    rw [insert_comm, Nat.multinomial_insert (by grind : a ∉ insert p s), sum_insert ha, pow_add]
    refine Nat.mul_le_mul (pow_le_choose _ _ ?_) ho
    rw [sum_insert hps]; exact (hmax a (mem_insert_self _ _)).trans (Nat.le_add_right _ _)

end ProfileOrbit

end

-- Source: .oma/Sparseval.lean
section

open Finset
namespace Sparseval

end Sparseval

end

-- Source: .oma/SparsePointwise.lean
section

open Finset
open scoped BigOperators

namespace LatinSquare.SparsePointwise

variable {n : ℕ} [NeZero n]

noncomputable def coeff (s : Finset (Fin n)) (r : Fin n → ZMod n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), ZMod.stdAddChar (∑ i ∈ s, r i * ((π i).val : ZMod n))

noncomputable def B (n : ℕ) : ℕ → ℝ
  | 0 => n.factorial
  | m+1 => B n m * (17/20) * Real.sqrt (((m+1 : ℕ):ℝ)/n)

end LatinSquare.SparsePointwise

end

-- Source: .oma/SupportCount.lean
section

open Finset
open scoped BigOperators ComplexConjugate

namespace LatinSquare.SupportCount

variable {n : ℕ} [NeZero n]

noncomputable def coeff (r : Fin n → ZMod n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val : ZMod n))

def supp (r : Fin n → ZMod n) : Finset (Fin n) := univ.filter fun i => r i ≠ 0

noncomputable def Q (n : ℕ) [NeZero n] (k : ℕ) : ℝ :=
  ∑ r ∈ (univ : Finset (Fin n → ZMod n)).filter (fun r => (supp r).card = k),
    ‖coeff r‖ ^ 2 / (n.factorial : ℝ) ^ 2

omit [NeZero n] in
private theorem card_agree (s : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    ((univ : Finset (Equiv.Perm (Fin n))).filter
      (fun τ => ∀ i ∈ s, π i = τ i)).card = (n - s.card).factorial := by
  classical
  let T := (univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => ∀ i ∈ s, π i = τ i)
  let S : Finset (Fin n) := sᶜ
  let rel (τ : T) : Equiv.Perm (Fin n) := τ.val.trans π.symm
  have hs (τ : T) : (rel τ).support ⊆ S := by
    intro i hi
    apply mem_compl.mpr
    intro his
    have ht := (mem_filter.mp τ.property).2 i his
    exact (Equiv.Perm.mem_support.mp hi) (by simp [rel, ← ht])
  let e : T ≃ Equiv.Perm S :=
    { toFun := fun τ => (rel τ).subtypePerm (Equiv.Perm.isInvariant_of_support_le (hs τ))
      invFun := fun σ => ⟨σ.ofSubtype.trans π, mem_filter.mpr ⟨mem_univ _, fun i hi => by
        rw [Equiv.trans_apply, Equiv.Perm.ofSubtype_apply_of_not_mem σ (show i ∉ S by simpa [S] using hi)]⟩⟩
      left_inv := fun τ => by
        apply Subtype.ext
        change (Equiv.Perm.ofSubtype ((rel τ).subtypePerm _) : Equiv.Perm (Fin n)).trans π = τ.val
        rw [Equiv.Perm.ofSubtype_subtypePerm _ (fun i hi => hs τ (Equiv.Perm.mem_support.mpr hi))]
        ext i
        simp [rel]
      right_inv := fun σ => by
        apply Equiv.ext
        intro i
        apply Subtype.ext
        simp [rel, Equiv.Perm.subtypePerm_apply, Equiv.Perm.ofSubtype_apply_of_mem σ i.property] }
  change T.card = _
  simpa [Fintype.card_perm, S, Finset.card_compl] using Fintype.card_congr e

private theorem fixed_support (s : Finset (Fin n)) :
    ∑ r ∈ (univ : Finset (Fin n → ZMod n)).filter (fun r => supp r ⊆ s), ‖coeff r‖ ^ 2 =
      (n : ℝ) ^ s.card * n.factorial * (n - s.card).factorial := by
  classical
  let T := (univ : Finset (Fin n → ZMod n)).filter (fun r => supp r ⊆ s)
  let e : (s → ZMod n) ≃ T :=
    { toFun := fun a => ⟨fun i => if h : i ∈ s then a ⟨i, h⟩ else 0,
        mem_filter.mpr ⟨mem_univ _, fun i hi => by
          by_contra hn
          simp [supp, hn] at hi⟩⟩
      invFun := fun r i => r.val i
      left_inv := fun a => by funext i; simp [i.property]
      right_inv := fun r => by
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ s
        · simp [hi]
        · simp only [dif_neg hi]
          by_contra hn
          exact hi ((mem_filter.mp r.property).2 (by simpa [supp] using Ne.symm hn)) }
  let V (π : Equiv.Perm (Fin n)) (i : Fin n) : ZMod n := (π i).val
  let phase (a : s → ZMod n) (v : s → ZMod n) : ℂ := ∏ i, ZMod.stdAddChar (a i * v i)
  have hcoeff (a : s → ZMod n) : coeff (e a).val = ∑ π : Equiv.Perm (Fin n), phase a (fun i => V π i) := by
    apply sum_congr rfl
    intro π _
    change (∏ i, ZMod.stdAddChar ((e a).val i * V π i)) = ∏ i : s, ZMod.stdAddChar (a i * V π i)
    calc
      _ = ∏ i ∈ s, ZMod.stdAddChar ((e a).val i * V π i) := by
        symm
        exact Finset.prod_subset (subset_univ _) (fun i _ hi => by simp [e, hi])
      _ = ∏ i : s, ZMod.stdAddChar ((e a).val i * V π i) := (Finset.prod_coe_sort s _).symm
      _ = _ := Finset.prod_congr rfl fun i _ => by simp [e, i.property]
  have phaseSub (a v w : s → ZMod n) :
      phase a v * starRingEnd ℂ (phase a w) = phase a (fun i => v i - w i) := by
    unfold phase
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change ZMod.stdAddChar (a i*v i)*starRingEnd ℂ (ZMod.stdAddChar (a i*w i)) =
      ZMod.stdAddChar (a i*(v i-w i))
    rw [sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have phaseOrthogonal (v : s → ZMod n) :
      (∑ a : s → ZMod n, phase a v) = if ∀ i, v i=0 then (n:ℂ)^s.card else 0 := by
    unfold phase
    rw [← Fintype.prod_sum (fun i x => ZMod.stdAddChar (x*v i))]
    have scalar (d : ZMod n) : (∑ a : ZMod n, ZMod.stdAddChar (a*d)) = if d=0 then (n:ℂ) else 0 := by
      by_cases h : d = 0
      · simp [h, ZMod.card]
      · rw [if_neg h]
        simpa only [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)
    simp_rw [scalar]
    split_ifs with hv
    · simp [hv]
    · push Not at hv
      obtain ⟨i,hi⟩ := hv
      exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)
  have hterm (a : s → ZMod n) : coeff (e a).val * starRingEnd ℂ (coeff (e a).val) =
      ∑ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), phase a (fun i => V t.1 i - V t.2 i) := by
    rw [hcoeff, map_sum, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => phaseSub a (fun i => V π i) (fun i => V τ i)
  have agree (π τ : Equiv.Perm (Fin n)) : (∀ i : s, V π i - V τ i = 0) ↔ ∀ i ∈ s, π i = τ i := by
    constructor
    · intro hh i hi
      apply Fin.ext
      have val := congrArg ZMod.val (sub_eq_zero.mp (hh ⟨i, hi⟩))
      simpa only [V, ZMod.val_natCast_of_lt (π i).isLt, ZMod.val_natCast_of_lt (τ i).isLt] using val
    · intro hh i
      simp [V, hh i i.property]
  have hc : (∑ a : s → ZMod n, coeff (e a).val * starRingEnd ℂ (coeff (e a).val)) =
      (n:ℂ)^s.card * n.factorial * (n - s.card).factorial := by
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [phaseOrthogonal, agree]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_agree]
    simp [Fintype.card_perm, mul_comm, mul_left_comm, mul_assoc]
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hc
  have hr : (∑ a : s → ZMod n, ‖coeff (e a).val‖^2) =
      (n:ℝ)^s.card * n.factorial * (n - s.card).factorial := by exact_mod_cast hc
  rw [e.sum_comp (fun r => ‖coeff r.val‖^2)] at hr
  exact (Finset.sum_coe_sort T (fun r => ‖coeff r‖^2)).symm.trans hr

/-- Double-count a frequency of support size `k` once for each containing `j`-set. -/
theorem hcount (n : ℕ) [NeZero n] (j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ range (j + 1), ((n - k).choose (j - k) : ℝ) * Q n k =
      (n : ℝ) ^ j / j.factorial := by
  classical
  let U : Finset (Fin n → ZMod n) := univ
  let S := (univ : Finset (Fin n)).powersetCard j
  let sz (r : Fin n → ZMod n) := (supp r).card
  let c (k : ℕ) : ℝ := (n - k).choose (j - k)
  let w (r : Fin n → ZMod n) : ℝ := ‖coeff r‖ ^ 2 / (n.factorial : ℝ) ^ 2
  calc
    _ = ∑ k ∈ range (j + 1), ∑ r ∈ U.filter (fun r => sz r = k), c (sz r) * w r := by
      apply sum_congr rfl
      intro k _
      change c k * (∑ r ∈ U.filter (fun r => sz r = k), w r) = _
      rw [mul_sum]
      exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
    _ = ∑ r ∈ U.filter (fun r => sz r ∈ range (j + 1)), c (sz r) * w r :=
      sum_fiberwise_eq_sum_filter U (range (j + 1)) sz (fun r => c (sz r) * w r)
    _ = ∑ r ∈ U, ∑ s ∈ S, if supp r ⊆ s then w r else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro r _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      by_cases hr : sz r ≤ j
      · rw [if_pos (mem_range.mpr (Nat.lt_succ_of_le hr))]
        dsimp [S, c, sz]
        rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) hr]
        simp
      · rw [if_neg (fun h => hr (Nat.le_of_lt_succ (mem_range.mp h)))]
        have he : S.filter (fun s => supp r ⊆ s) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro s hs
          obtain ⟨hs, hr'⟩ := mem_filter.mp hs
          exact hr ((card_le_card hr').trans (mem_powersetCard.mp hs).2.le)
        simp [he]
    _ = ∑ s ∈ S, ∑ r ∈ U.filter (fun r => supp r ⊆ s), w r := by
      rw [sum_comm]
      simp only [sum_filter]
    _ = ∑ _ ∈ S, (n : ℝ) ^ j * n.factorial * (n - j).factorial / (n.factorial : ℝ) ^ 2 := by
      apply sum_congr rfl
      intro s hs
      simp only [w, ← sum_div, U, fixed_support, (mem_powersetCard.mp hs).2]
    _ = _ := by
      have hc : (n.choose j : ℝ) * j.factorial * (n - j).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
      simp only [sum_const, S, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn0 : (n.factorial : ℝ) ≠ 0 := by positivity
      have hj0 : (j.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      calc
        _ = (n : ℝ) ^ j * ((n.choose j : ℝ) * j.factorial * (n - j).factorial) := by ring
        _ = _ := by rw [hc]

end LatinSquare.SupportCount

end

-- Source: .oma/SparseTail.lean
section

open Finset Filter
open scoped Topology

namespace SparseTail

end SparseTail

end

-- Source: .oma/SparseActual.lean
section

open Finset Filter
open scoped BigOperators Topology

namespace LatinSquare.SparseActual

open SupportCount
variable {n : ℕ} [NeZero n]

noncomputable def U (n m : ℕ) : ℝ := (17/20:ℝ)^m * Real.sqrt ((m.factorial:ℝ)/(n:ℝ)^m)

end LatinSquare.SparseActual

end

-- Source: .oma/ProfileCount.lean
section

open scoped BigOperators
open Finset Filter

namespace LatinSquare

/-- A frequency histogram with `n` slots and total weight `n`. -/
abbrev FrequencyProfile (n : ℕ) := {f : Fin n → Fin (n + 1) // ∑ i, (f i : ℕ) = n}

def profileSupport {n : ℕ} (f : Fin n → Fin (n + 1)) : ℕ :=
  (univ.filter (fun i => (f i : ℕ) ≠ 0)).card

noncomputable def profileOrbit {n : ℕ} (f : Fin n → Fin (n + 1)) : ℝ :=
  (n.factorial : ℝ) / ∏ i, (Nat.factorial (f i : ℕ) : ℝ)

private theorem factorial_mul_shifted (a b : ℕ) :
    (a + 1).factorial * (b + 1).factorial ≤ (a + b + 1).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, Nat.factorial_succ (a + b + 1),
      Nat.factorial_succ (b + 1), mul_left_comm (a + 1).factorial]
    exact Nat.mul_le_mul (by omega) ih

private theorem prod_factorial_shifted {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (f i + 1).factorial ≤ ((∑ i ∈ s, f i) + 1).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (Nat.mul_le_mul_left _ ih).trans (factorial_mul_shifted _ _)

private theorem profile_prod_factorial_le {n : ℕ} (f : FrequencyProfile n) :
    ∏ i, (f.1 i : ℕ).factorial ≤ (n - profileSupport f.1 + 1).factorial := by
  let s := univ.filter (fun i => (f.1 i : ℕ) ≠ 0)
  have hsum : ∑ i ∈ s, (f.1 i : ℕ) = n := by
    exact (sum_filter_of_ne fun _ _ h => h).trans f.2
  have hsum' : (∑ i ∈ s, ((f.1 i : ℕ) - 1)) = n - s.card := by
    rw [Finset.sum_tsub_distrib s (g := fun _ => 1) (fun i hi =>
      Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2)]
    exact congrArg₂ (· - ·) hsum (by simp)
  have hprod : ∏ i ∈ s, (f.1 i : ℕ).factorial = ∏ i, (f.1 i : ℕ).factorial := by
    exact prod_filter_of_ne fun i _ h hi => h (by simp [hi])
  rw [← hprod, profileSupport, ← hsum']
  refine (le_of_eq (prod_congr rfl fun i hi => ?_)).trans
    (prod_factorial_shifted s (fun i => (f.1 i : ℕ) - 1))
  congr 1
  exact (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2)).symm

/-- A uniform exponential bound on orbit size forces the support to have vanishing density. -/
theorem eventually_support_mul_le (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : FrequencyProfile n,
      profileOrbit f.1 ≤ Real.exp (10 * (n : ℝ)) → A * profileSupport f.1 ≤ n := by
  obtain ⟨B, hB⟩ := exists_nat_gt (Real.exp (20 * (A : ℝ)))
  filter_upwards [eventually_ge_atTop (2 * A * (B + 1) + B)] with n hn f hf
  let k := profileSupport f.1
  have hk : k ≤ n := (card_filter_le _ _).trans (by simp)
  -- Bounding the denominator by `m!` leaves `n - m` factors, each at least `B`.
  let m := max (n - k + 1) B
  have hm₀ : B ≤ m := le_max_right _ _
  have hm₁ : n - k + 1 ≤ m := le_max_left _ _
  by_cases hk0 : k = 0
  · simp [← show k = profileSupport f.1 from rfl, hk0]
  have hmn : m ≤ n := max_le (by omega) (by omega)
  have hfact : m.factorial * B ^ (n - m) ≤ n.factorial := by
    have h := Nat.factorial_mul_pow_sub_le_factorial hmn
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm₀ _)).trans h
  have hden : (∏ i, ((f.1 i : ℕ).factorial : ℝ)) ≤ (m.factorial : ℝ) := by
    exact_mod_cast (profile_prod_factorial_le f).trans (Nat.factorial_le hm₁)
  have hdenpos : 0 < ∏ i, ((f.1 i : ℕ).factorial : ℝ) :=
    prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcast : (m.factorial : ℝ) * (B : ℝ) ^ (n - m) ≤ (n.factorial : ℝ) := by exact_mod_cast hfact
  have hkexp : (B : ℝ) ^ (n - m) ≤ Real.exp (10 * (n : ℝ)) := by
    apply le_trans _ hf
    apply (le_div_iff₀ hdenpos).mpr
    exact (mul_le_mul_of_nonneg_left hden (by positivity)).trans (by simpa [mul_comm] using hcast)
  have hlog : 20 * (A : ℝ) * ((n - m : ℕ) : ℝ) ≤ 10 * (n : ℝ) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_mul, Real.rpow_natCast]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) hB.le _).trans hkexp
  have hnat : 2 * A * (n - m) ≤ n := by
    have : ((2 * A * (n - m) : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hkm : k ≤ (n - m) + (B + 1) := by
    rcases le_total (n - k + 1) B with h | h
    · have : m = B := max_eq_right h
      omega
    · have : m = n - k + 1 := max_eq_left h
      omega
  have hh := Nat.mul_le_mul_left (2 * A) hkm
  rw [Nat.mul_add, mul_assoc] at hh
  change A * k ≤ n
  omega

/-- The finite set of profiles whose permutation orbit has size at most `exp (10*n)`. -/
noncomputable def smallFrequencyProfiles (n : ℕ) : Finset (Fin n → Fin (n + 1)) := by
  classical
  exact univ.filter fun f => (∑ i, (f i : ℕ)) = n ∧ profileOrbit f ≤ Real.exp (10 * (n : ℝ))

@[simp] theorem mem_smallFrequencyProfiles {n : ℕ} {f : Fin n → Fin (n + 1)} :
    f ∈ smallFrequencyProfiles n ↔
      (∑ i, (f i : ℕ)) = n ∧ profileOrbit f ≤ Real.exp (10 * (n : ℝ)) := by
  classical
  simp [smallFrequencyProfiles]

/-- The number of small-orbit profiles is subexponential in `n`. -/
theorem eventually_card_smallFrequencyProfiles_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((smallFrequencyProfiles n).card : ℝ) ≤ Real.exp (ε * (n : ℝ)) := by
  let s := Real.exp (-ε / 3)
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs' : 0 < (1 - s)^2 := by positivity [sub_pos.mpr hs1]
  obtain ⟨A, hA⟩ := (eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs1).eventually (gt_mem_nhds hs')))
  specialize hA A le_rfl
  filter_upwards [eventually_support_mul_le A] with n hn
  -- Each positive coordinate has the extra weight `s^A`. The support bound makes
  -- the product weight at least `s^(2*n)` on every profile in the set.
  let w (j : Fin (n + 1)) := s ^ ((j : ℕ) + if (j : ℕ) = 0 then 0 else A)
  have hw0 (j) : 0 ≤ w j := by dsimp [w]; positivity
  have hw : ∑ j, w j ≤ s⁻¹ := by
    have hw' (j : Fin n) : w j.succ ≤ s ^ A * s ^ (j : ℕ) := by
      calc
        w j.succ = (s ^ A * s ^ (j : ℕ)) * s := by
          simp only [w, Fin.val_succ, Nat.succ_ne_zero, if_false, pow_add]
          ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hs1.le
    have hgeom : ∑ j : Fin n, s ^ (j : ℕ) ≤ (1 - s)⁻¹ := by
      rw [Fin.sum_univ_eq_sum_range]
      rw [← one_div, le_div_iff₀ (sub_pos.mpr hs1), geom_sum_mul_neg]
      exact sub_le_self _ (by positivity)
    calc
      ∑ j, w j = 1 + ∑ j : Fin n, w j.succ := by rw [Fin.sum_univ_succ]; simp [w]
      _ ≤ 1 + s ^ A * ∑ j : Fin n, s ^ (j : ℕ) := by
        rw [mul_sum]
        exact add_le_add_right (sum_le_sum fun j _ => hw' j) _
      _ ≤ 1 + (1 - s) ^ 2 * (1 - s)⁻¹ := by gcongr
      _ = 2 - s := by field_simp [ne_of_gt (sub_pos.mpr hs1)]; ring
      _ ≤ s⁻¹ := by
        rw [← one_div, le_div_iff₀ hs0]
        nlinarith [sq_nonneg (1 - s)]
  have hlower (f : Fin n → Fin (n + 1)) (hf : f ∈ smallFrequencyProfiles n) :
      s ^ (2 * n) ≤ ∏ i, w (f i) := by
    obtain ⟨hfst, hfnd⟩ := mem_smallFrequencyProfiles.mp hf
    have hk := hn ⟨f, hfst⟩ hfnd
    simp only [w, prod_pow_eq_pow_sum, sum_add_distrib, hfst]
    have h : (∑ i : Fin n, if (f i : ℕ) = 0 then 0 else A) = A * profileSupport f := by
      rw [profileSupport, mul_comm A, ← Finset.sum_const_nat (fun _ _ => rfl :
        ∀ x ∈ univ.filter (fun i => (f i : ℕ) ≠ 0), (fun _ => A) x = A), sum_filter]
      exact sum_congr rfl fun i _ => by by_cases h : (f i : ℕ) = 0 <;> simp [h]
    rw [h]
    apply pow_le_pow_of_le_one hs0.le hs1.le
    exact (Nat.add_le_add_left hk _).trans_eq (by omega)
  have hbound : ((smallFrequencyProfiles n).card : ℝ) * s ^ (2 * n) ≤ (s⁻¹)^n := by
    calc
      _ = ∑ _f ∈ smallFrequencyProfiles n, s ^ (2 * n) := by simp
      _ ≤ ∑ f ∈ smallFrequencyProfiles n, ∏ i, w (f i) := sum_le_sum hlower
      _ ≤ ∑ f : Fin n → Fin (n + 1), ∏ i, w (f i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => prod_nonneg fun i _ => hw0 (f i))
      _ = (∑ j, w j)^n := by rw [← Fintype.prod_sum]; simp
      _ ≤ (s⁻¹)^n := pow_le_pow_left₀ (sum_nonneg fun j _ => hw0 j) hw _
  apply (le_of_mul_le_mul_right ?_ (by positivity : 0 < s ^ (2 * n)))
  refine hbound.trans_eq ?_
  simp only [s, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  ring

end LatinSquare

end

-- Source: .oma/MediumFourier.lean
section

open Finset
open scoped BigOperators ComplexConjugate

namespace MediumFourier

lemma scalarOrth {n : ℕ} [NeZero n] (d : ZMod n) :
    (∑ x : ZMod n, ZMod.stdAddChar (d*x)) = if d=0 then (n:ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · simpa only [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

noncomputable def wave {n : ℕ} [NeZero n] (u : ZMod n → ℂ) (x : ZMod n) : ℂ :=
  ∑ j, u j * ZMod.stdAddChar (j*x)

lemma energy {n : ℕ} [NeZero n] (u : ZMod n → ℂ) :
    ∑ x, ‖wave u x‖^2 = (n:ℝ)*∑ j, ‖u j‖^2 := by
  have h (x : ZMod n) : wave u x * conj (wave u x) =
      ∑ p : ZMod n × ZMod n, (u p.1 * conj (u p.2)) * ZMod.stdAddChar ((p.1-p.2)*x) := by
    rw [wave, map_sum, sum_mul, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, map_mul (starRingEnd ℂ)]
    ring
  have hh : (∑ x, wave u x * conj (wave u x)) = (n:ℂ)*∑ j, u j * conj (u j) := by
    simp_rw [h]
    rw [sum_comm]
    simp_rw [← mul_sum, scalarOrth, sub_eq_zero]
    rw [Fintype.sum_prod_type, mul_sum]
    simp [mul_comm]
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hh
  exact_mod_cast hh

lemma productWave {n : ℕ} [NeZero n] (u : ZMod n → ℂ) (hu : ∑ j, ‖u j‖^2 = 1) :
    ‖∏ x, wave u x‖ ≤ 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h := Real.geom_mean_le_arith_mean (univ : Finset (ZMod n)) (fun _ => (1:ℝ))
    (fun x => ‖wave u x‖^2) (by simp) (by simpa [ZMod.card] using hn) (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one, one_mul,
    energy, hu, div_self hn.ne'] at h
  have hg : (∏ x, ‖wave u x‖^2) ≤ 1 := by
    by_contra! hgt
    exact (not_lt_of_ge h) (Real.one_lt_rpow hgt (inv_pos.mpr hn))
  rw [norm_prod]
  rw [Finset.prod_pow] at hg
  nlinarith [sq_nonneg (∏ x, ‖wave u x‖ - 1)]

abbrev Word (n : ℕ) := ZMod n → ZMod n
abbrev Torus (n : ℕ) := ZMod n → ZMod (n+1)

def count {n : ℕ} [NeZero n] (s : Word n) (j : ZMod n) := (univ.filter (fun i => s i = j)).card

noncomputable def mono {n : ℕ} [NeZero n] (s : Word n) (t : Torus n) : ℂ :=
  ∏ j, ZMod.stdAddChar ((count s j : ZMod (n+1))*t j)

lemma groupFactors {n : ℕ} [NeZero n] (s : Word n) (f : ZMod n → ℂ) :
    (∏ x, f (s x)) = ∏ j, f j ^ count s j := by
  simpa [count] using (Finset.prod_fiberwise' univ s f).symm

lemma torusOrth {n : ℕ} [NeZero n] (s r : Word n) :
    ∑ t : Torus n, mono s t * conj (mono r t) =
      if count s = count r then (Fintype.card (Torus n):ℂ) else 0 := by
  classical
  have pair (t : Torus n) : mono s t * conj (mono r t) =
      ∏ j, ZMod.stdAddChar (((count s j : ZMod (n+1)) - (count r j : ZMod (n+1)))*t j) := by
    unfold mono
    rw [map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  simp_rw [pair]
  rw [← Fintype.prod_sum (fun j x => ZMod.stdAddChar (((count s j : ZMod (n+1)) - (count r j : ZMod (n+1)))*x))]
  simp_rw [scalarOrth, sub_eq_zero]
  have bound (v : Word n) (j : ZMod n) : count v j < n+1 := by
    have h := Finset.card_filter_le (s := univ) (fun i => v i = j)
    simpa [count, ZMod.card, Nat.lt_succ_iff] using h
  have inj (j : ZMod n) : ((count s j : ZMod (n+1)) = count r j) ↔ count s j = count r j := by
    constructor
    · intro h
      simpa only [ZMod.val_natCast_of_lt (bound s j), ZMod.val_natCast_of_lt (bound r j)] using congrArg ZMod.val h
    · exact fun h => congrArg _ h
  simp_rw [inj]
  split_ifs with h
  · simp [h, Torus, ZMod.card]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (mem_univ j) (if_neg hj)

noncomputable def atom {n : ℕ} [NeZero n] (s : Word n) : ℂ := ∏ x, ZMod.stdAddChar (s x*x)

/-- Finite torus coefficient extraction; the radii may be chosen after the occupancy is fixed. -/
theorem occupancyCoefficient {n : ℕ} [NeZero n] (r : Word n) (w : ZMod n → ℂ)
    (hw : ∑ j, ‖w j‖^2 = 1) :
    ‖(∏ j, w j ^ count r j) * (∑ s : Word n with count s = count r, atom s)‖ ≤ 1 := by
  classical
  let u (t : Torus n) (j : ZMod n) := w j * ZMod.stdAddChar (t j)
  let P (t : Torus n) := ∏ x, wave (u t) x
  let W (s : Word n) := ∏ j, w j ^ count s j
  have expansion (t : Torus n) : P t = ∑ s : Word n, (W s * atom s) * mono s t := by
    unfold P wave
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun s _ => ?_
    unfold u atom
    simp only [prod_mul_distrib]
    rw [groupFactors s w, groupFactors s (fun j => ZMod.stdAddChar (t j))]
    simp only [mono, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, W]
    ring
  let N := Fintype.card (Torus n)
  have ident : (∑ t : Torus n, P t * conj (mono r t)) =
      (N:ℂ) * (W r * ∑ s : Word n with count s = count r, atom s) := by
    simp_rw [expansion, Finset.sum_mul, mul_assoc (W _ * atom _)]
    rw [sum_comm]
    simp_rw [← Finset.mul_sum, torusOrth]
    rw [mul_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : count s = count r
    · simp only [h, if_true, W, N]; ring
    · simp [h]
  have maj (t : Torus n) : ‖P t * conj (mono r t)‖ ≤ 1 := by
    have hm : ‖mono r t‖ = 1 := by simp [mono, ZMod.stdAddChar_apply, Circle.norm_coe]
    rw [norm_mul, Complex.norm_conj, hm, mul_one]
    apply productWave
    simpa [u, ZMod.stdAddChar_apply, Circle.norm_coe] using hw
  have H := (norm_sum_le (univ : Finset (Torus n)) (fun t => P t * conj (mono r t))).trans
    (sum_le_sum (fun t _ => maj t))
  rw [ident, norm_mul, Complex.norm_natCast] at H
  have hn : 0 < (N:ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hn).mp
  simpa [N, W] using H

lemma countSum {n : ℕ} [NeZero n] (r : Word n) : ∑ j, count r j = n := by
  simpa [count, ZMod.card] using (Finset.sum_fiberwise' univ r (fun _ => (1:ℕ)))

/-- The optimized radii give the medium entropy estimate in occupancy-class normalization. -/
theorem optimized {n : ℕ} [NeZero n] (r : Word n) :
    (∏ j, (Real.sqrt ((count r j : ℝ)/n)) ^ count r j) *
      ‖∑ s : Word n with count s = count r, atom s‖ ≤ 1 := by
  let w (j : ZMod n) : ℂ := Real.sqrt ((count r j : ℝ)/n)
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hw : ∑ j, ‖w j‖^2 = 1 := by
    have hsq (j : ZMod n) : ‖w j‖^2 = (count r j : ℝ)/n := by
      simpa [w, abs_of_nonneg (Real.sqrt_nonneg _)] using
        Real.sq_sqrt (show (0:ℝ) ≤ (count r j : ℝ)/n by positivity)
    simp_rw [hsq]
    rw [← Finset.sum_div, ← Nat.cast_sum, countSum, div_self hn]
  simpa [w, Complex.norm_prod, norm_pow, abs_of_nonneg (Real.sqrt_nonneg _)] using occupancyCoefficient r w hw

lemma finCast {n : ℕ} [NeZero n] (i : Fin n) : (i.val : ZMod n) = ZMod.finEquiv n i := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact ZMod.natCast_zmod_val (n := n+1) i

/-- Convert between permutation orbits of words on `ZMod n` and the original transform. -/
theorem permutationReindex {n : ℕ} [NeZero n] (r : Fin n → ZMod n) :
    (∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val : ZMod n))) =
      ∑ σ : Equiv.Perm (ZMod n), atom ((r ∘ (ZMod.finEquiv n).symm) ∘ σ) := by
  let e := (ZMod.finEquiv n).toEquiv
  let E := (Equiv.inv (Equiv.Perm (Fin n))).trans e.permCongr
  rw [← E.sum_comp (fun σ => atom ((r ∘ (ZMod.finEquiv n).symm) ∘ σ))]
  refine sum_congr rfl fun π _ => ?_
  unfold atom
  rw [← (π.trans e).prod_comp]
  simp [E, Equiv.Perm.inv_def, finCast, e]

/-- The medium-entropy pointwise estimate for the unnormalized cyclic permutation transform.
The product is the square root of the empirical profile probability, with `0^0 = 1`. -/
theorem permutationBound {n : ℕ} [NeZero n] (f : Fin n → ZMod n) :
    let r := f ∘ (ZMod.finEquiv n).symm
    (∏ j, (Real.sqrt ((count r j : ℝ)/n)) ^ count r j) *
      ((OrbitAverage.cls r).card *
        ‖∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (f i * ((π i).val : ZMod n))‖) ≤
      (n.factorial : ℝ) := by
  classical
  let r := f ∘ (ZMod.finEquiv n).symm
  let R := ∏ j, (Real.sqrt ((count r j : ℝ)/n)) ^ count r j
  have hcls : OrbitAverage.cls r = univ.filter (fun s : Word n => count s = count r) := by
    ext s
    unfold OrbitAverage.cls
    simp only [mem_filter, mem_univ, true_and, funext_iff]
    rfl
  have ha := congrArg norm (OrbitAverage.average r atom)
  simp only [norm_mul, Complex.norm_natCast, ZMod.card] at ha
  change R * (_ * _) ≤ _
  rw [permutationReindex, ha, mul_left_comm R, hcls]
  calc
    _ ≤ (n.factorial : ℝ) * 1 := mul_le_mul_of_nonneg_left (optimized r) (by positivity)
    _ = _ := mul_one _

end MediumFourier

end

-- Source: .oma/EntropyStirling.lean
section

open Finset
open scoped BigOperators

namespace EntropyStirling

theorem log_factorial_lower (m : ℕ) :
    (m : ℝ) * Real.log m - m ≤ Real.log (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      let x : ℝ := (m : ℝ) + 1
      have hx : 0 < x := by dsimp [x]; positivity
      have hx' : 0 < x + 1 := by positivity
      have h := Real.log_le_sub_one_of_pos (div_pos hx' hx)
      rw [Real.log_div hx'.ne' hx.ne'] at h
      have hm := mul_le_mul_of_nonneg_left h hx.le
      have he : x * ((x + 1) / x - 1) = 1 := by field_simp; ring
      rw [he] at hm
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      push_cast
      change (x + 1) * Real.log (x + 1) - (x + 1) ≤
        Real.log (x + 1) + Real.log ((m + 1).factorial : ℝ)
      push_cast at ih
      change x * Real.log x - x ≤ _ at ih
      nlinarith only [hm, ih]

/-- A convenient exponential bound on the inverse permutation density. -/
theorem pow_div_factorial_le_exp (n : ℕ) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply (Real.log_le_iff_le_exp (div_pos (pow_pos hn' _) hf)).mp
  rw [Real.log_div (pow_ne_zero _ hn'.ne') hf.ne', Real.log_pow]
  linarith only [log_factorial_lower n]

private theorem log_factorial_upper (m : ℕ) :
    Real.log ((m + 1).factorial : ℝ) ≤
      (m + 1 : ℝ) * Real.log (m + 1) - (m + 1) + (1 + Real.log (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let x : ℝ := (m : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : 0 < x + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hx hx')
    rw [Real.log_div hx.ne' hx'.ne'] at h
    have hm := mul_le_mul_of_nonneg_left h hx'.le
    have he : (x + 1) * (x / (x + 1) - 1) = -1 := by field_simp; ring
    rw [he] at hm
    push_cast
    change Real.log ((m + 1 + 1).factorial : ℝ) ≤
      (x + 1) * Real.log (x + 1) - (x + 1) + (1 + Real.log (x + 1))
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    change Real.log (x + 1) + Real.log ((m + 1).factorial : ℝ) ≤ _
    change _ ≤ x * Real.log x - x + (1 + Real.log x) at ih
    nlinarith only [hm, ih]

private theorem log_factorial_with_error (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log m - m +
      (δ * m + if m = 0 then 0 else -Real.log δ) := by
  cases m with
  | zero => simp
  | succ m =>
    have hm : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos (mul_pos hδ hm)
    rw [Real.log_mul hδ.ne' hm.ne'] at h
    have h' := log_factorial_upper m
    push_cast at h ⊢
    linarith only [h, h']

private theorem log_radius_factor {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Real.log (Real.sqrt ((m : ℝ) / n) ^ m) =
      (m : ℝ) * (Real.log m - Real.log n) / 2 := by
  by_cases hm : m = 0
  · simp [hm]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.log_pow, Real.log_sqrt (div_nonneg hm'.le hn'.le), Real.log_div hm'.ne' hn'.ne']
  ring

/-- The inverse optimized radius is bounded by the square root of the multinomial
coefficient, up to `exp (ε*n)` if the occupied-bin density is sufficiently small. -/
theorem inverse_radius_le (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℕ, ∀ {ι : Type*} [Fintype ι] {n : ℕ}, 0 < n →
      ∀ a : ι → ℕ, (∑ j, a j = n) →
      A * (univ.filter (fun j => a j ≠ 0)).card ≤ n →
      (∏ j, Real.sqrt ((a j : ℝ) / n) ^ a j)⁻¹ ≤
        Real.sqrt ((n.factorial : ℝ) / ∏ j, ((a j).factorial : ℝ)) *
          Real.exp (ε * n) := by
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨A, hA⟩ := exists_nat_gt (-Real.log δ / ε)
  refine ⟨A, ?_⟩
  intro ι _ n hn a ha hk
  classical
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ j, (a j : ℝ) = n := by exact_mod_cast ha
  have hkr : (A : ℝ) * ((univ.filter (fun j => a j ≠ 0)).card : ℝ) ≤ n := by exact_mod_cast hk
  have herr : -Real.log δ * ((univ.filter (fun j => a j ≠ 0)).card : ℝ) ≤ ε * n := by
    calc
      _ ≤ ((A : ℝ) * ε) * _ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hA).le (by positivity)
      _ = ε * ((A : ℝ) * _) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hkr hε.le
  have hcount : (∑ j, if a j = 0 then 0 else -Real.log δ) =
      -Real.log δ * ((univ.filter (fun j => a j ≠ 0)).card : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : a j = 0 <;> simp [hj]
  have hfact := sum_le_sum (s := (univ : Finset ι)) fun j _ =>
    log_factorial_with_error δ hδ (a j)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, hcount] at hfact
  have hnrFac := log_factorial_lower n
  have hδn := mul_le_mul_of_nonneg_right hδε hnr.le
  have hfacPos (m : ℕ) : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hprodPos : 0 < ∏ j, ((a j).factorial : ℝ) := prod_pos fun j _ => hfacPos _
  have hrfPos (j : ι) : 0 < Real.sqrt ((a j : ℝ) / n) ^ a j := by
    by_cases hj : a j = 0
    · simp [hj]
    · exact pow_pos (Real.sqrt_pos_of_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)) hnr)) _
  have hrPos : 0 < ∏ j, Real.sqrt ((a j : ℝ) / n) ^ a j := prod_pos fun j _ => hrfPos j
  have hdPos := div_pos (hfacPos n) hprodPos
  have hePos := Real.exp_pos (ε * (n : ℝ))
  apply (Real.log_le_log_iff (inv_pos.mpr hrPos) (mul_pos (Real.sqrt_pos_of_pos hdPos) hePos)).mp
  rw [Real.log_inv, Real.log_mul (Real.sqrt_pos_of_pos hdPos).ne' hePos.ne', Real.log_exp,
    Real.log_sqrt hdPos.le, Real.log_div (hfacPos n).ne' hprodPos.ne',
    Real.log_prod (fun j _ => (hrfPos j).ne'),
    Real.log_prod (fun j _ => (hfacPos (a j)).ne')]
  simp_rw [log_radius_factor hn]
  rw [← sum_div]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum]
  linarith only [hfact, hnrFac, hδn, herr]

end EntropyStirling

end

-- Source: .oma/MediumActual.lean
section

open Finset Filter OrbitAverage LatinSquare
open scoped BigOperators Topology Classical

namespace MediumActual

noncomputable section

private abbrev Frequency (n : ℕ) := Fin n → ZMod n

private def coeff {n : ℕ} [NeZero n] (r : Frequency n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val : ZMod n))

private def orbit {n : ℕ} (r : Frequency n) : Finset (Frequency n) :=
  univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ

private theorem orbit_eq_cls {n : ℕ} [NeZero n] (r : Frequency n) : orbit r = cls r := by
  ext s
  simp [orbit, mem_cls_iff, eq_comm]

private def hist {n : ℕ} [NeZero n] (r : Frequency n) : Fin n → Fin (n + 1) :=
  fun j => ⟨occ r (ZMod.finEquiv n j), Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩

private theorem hist_sum {n : ℕ} [NeZero n] (r : Frequency n) : ∑ j, (hist r j : ℕ) = n := by
  calc
    _ = ∑ j, occ r j := (ZMod.finEquiv n).toEquiv.sum_comp (occ r)
    _ = n := by rw [ProfileOrbit.sum_occ, Fintype.card_fin]

private theorem mem_cls_hist {n : ℕ} [NeZero n] (r s : Frequency n) :
    s ∈ cls r ↔ hist s = hist r := by
  simp only [cls, mem_filter, mem_univ, true_and, funext_iff, Fin.ext_iff, hist]
  exact ⟨fun h i => h _, fun h j => by simpa using h ((ZMod.finEquiv n).symm j)⟩

private theorem hist_orbit {n : ℕ} [NeZero n] (r : Frequency n) :
    profileOrbit (hist r) = ((cls r).card : ℝ) := by
  unfold profileOrbit
  apply (div_eq_iff (ne_of_gt (prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)))).mpr
  have h := ProfileOrbit.factorial_eq r
  rw [Fintype.card_fin] at h
  exact_mod_cast (show (cls r).card * (∏ j, (hist r j : ℕ).factorial) = n.factorial by
    rw [show (∏ j, (hist r j : ℕ).factorial) = ∏ j, (occ r j).factorial from
      (ZMod.finEquiv n).toEquiv.prod_comp (fun j => (occ r j).factorial)]
    exact h).symm

private theorem transported_occ {n : ℕ} [NeZero n] (r : Frequency n) (j : ZMod n) :
    occ (r ∘ (ZMod.finEquiv n).symm) j = occ r j := by
  apply Finset.card_equiv (ZMod.finEquiv n).symm.toEquiv
  simp [Function.comp]

private theorem transported_card {n : ℕ} [NeZero n] (r : Frequency n) :
    (cls (r ∘ (ZMod.finEquiv n).symm)).card = (cls r).card := by
  rw [ProfileOrbit.card_cls, ProfileOrbit.card_cls]
  rw [show occ (r ∘ (ZMod.finEquiv n).symm) = occ r from funext (transported_occ r)]

private theorem transported_support {n : ℕ} [NeZero n] (r : Frequency n) :
    (univ.filter fun j => occ r j ≠ 0).card = profileSupport (hist r) := by
  unfold profileSupport
  apply Finset.card_equiv (ZMod.finEquiv n).symm.toEquiv
  intro j
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [mem_univ, true_and, hist, Fin.val_mk]
  change (occ r j ≠ 0) ↔ occ r (ZMod.finEquiv n ((ZMod.finEquiv n).symm j)) ≠ 0
  rw [RingEquiv.apply_symm_apply]

private theorem defect_card {n : ℕ} (r : Frequency n) (j : ZMod n) :
    (univ.filter fun i => r i ≠ j).card = n - occ r j := by
  have h : occ r j + (univ.filter fun i => r i ≠ j).card = n := by
    simpa only [occ, card_univ, Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => r i = j))
  omega

private theorem orbit_defect {n : ℕ} [NeZero n] (r : Frequency n)
    (hr : ¬ ∃ j : ZMod n, (univ.filter fun i => r i ≠ j).card ≤ n / 100) :
    2 ^ (n / 100) ≤ (cls r).card := by
  obtain ⟨j, _, hj⟩ := exists_max_image univ (occ r) univ_nonempty
  have hj' := ProfileOrbit.multinomial_ge (univ.erase j) (occ r) j (by simp)
    (fun i _ => hj i (mem_univ i))
  have hins : insert j (univ.erase j) = (univ : Finset (ZMod n)) := insert_erase (mem_univ j)
  rw [hins, ← ProfileOrbit.card_cls] at hj'
  have hsum := sum_erase_add (univ : Finset (ZMod n)) (occ r) (mem_univ j)
  rw [ProfileOrbit.sum_occ, Fintype.card_fin] at hsum
  have hd : n / 100 < n - occ r j := lt_of_not_ge fun h => hr ⟨j, (defect_card r j).symm ▸ h⟩
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hj'

private theorem sqrt_orbit_lower {n : ℕ} [NeZero n] (hn : 200 ≤ n) (r : Frequency n)
    (hr : ¬ ∃ j : ZMod n, (univ.filter fun i => r i ≠ j).card ≤ n / 100) :
    Real.exp ((n : ℝ) / 800) ≤ Real.sqrt ((cls r).card : ℝ) := by
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hnr : (n : ℝ) ≤ 200 * ((n / 100 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 200 * (n / 100) by omega)
  have hlog : (n : ℝ) / 400 ≤ ((n / 100 : ℕ) : ℝ) * Real.log 2 := by
    linarith only [hnr, mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (↑(n / 100 : ℕ) : ℝ) by positivity)]
  have hexp : Real.exp ((n : ℝ) / 400) ≤ ((cls r).card : ℝ) := calc
    _ ≤ Real.exp (((n / 100 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog
    _ = (2 : ℝ) ^ (n / 100) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by exact_mod_cast orbit_defect r hr
  apply (sq_le_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity), pow_two, ← Real.exp_add]
  exact (show (n : ℝ) / 800 + (n : ℝ) / 800 = n / 400 by ring) ▸ hexp

private theorem small_orbit {n : ℕ} [NeZero n] (r : Frequency n)
    (h : ¬ (n ^ n)^3 ≤ n.factorial^3 * (orbit r).card) :
    profileOrbit (hist r) ≤ Real.exp (10 * (n : ℝ)) := by
  rw [hist_orbit, ← orbit_eq_cls]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have ht := EntropyStirling.pow_div_factorial_le_exp n
  have hc : (n.factorial : ℝ)^3 * ((orbit r).card : ℝ) < ((n : ℝ)^n)^3 := by
    exact_mod_cast lt_of_not_ge h
  calc
    _ ≤ (((n : ℝ)^n) / (n.factorial : ℝ))^3 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      simpa [mul_comm] using hc.le
    _ ≤ (Real.exp (n : ℝ))^3 := pow_le_pow_left₀ (by positivity) ht _
    _ = Real.exp (3 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

private theorem radiusBound {n : ℕ} [NeZero n] (r : Frequency n) (ε : ℝ)
    (hε : (∏ j, Real.sqrt ((occ r j : ℝ) / n) ^ occ r j)⁻¹ ≤
      Real.sqrt ((cls r).card : ℝ) * Real.exp (ε * n)) :
    ‖coeff r‖ / (n.factorial : ℝ) ≤ Real.exp (ε * n) / Real.sqrt ((cls r).card : ℝ) := by
  let D : ℝ := (cls r).card
  let R : ℝ := ∏ j, Real.sqrt ((occ r j : ℝ) / n) ^ occ r j
  have hD : 0 < D := by
    dsimp [D]
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨r, (mem_cls_hist r r).mpr rfl⟩)
  have hR : 0 < R := by
    apply prod_pos
    intro j _
    by_cases hj : occ r j = 0
    · simp [hj]
    · exact pow_pos (Real.sqrt_pos_of_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))))) _
  have h := MediumFourier.permutationBound r
  dsimp only at h
  change (∏ j, Real.sqrt ((occ (r ∘ (ZMod.finEquiv n).symm) j : ℝ) / n) ^
    occ (r ∘ (ZMod.finEquiv n).symm) j) * (_ * ‖coeff r‖) ≤ _ at h
  simp_rw [transported_occ, transported_card] at h
  change R * (D * ‖coeff r‖) ≤ _ at h
  change R⁻¹ ≤ Real.sqrt D * Real.exp (ε * n) at hε
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hs : 0 < Real.sqrt D := Real.sqrt_pos_of_pos hD
  have h' : R * (D * (‖coeff r‖ / (n.factorial : ℝ))) ≤ 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hf, one_mul]
    exact h
  apply (le_div_iff₀ hs).mpr
  apply (mul_le_mul_iff_left₀ hs).mp
  calc
    (‖coeff r‖ / (n.factorial : ℝ) * Real.sqrt D) * Real.sqrt D = D * (‖coeff r‖ / (n.factorial : ℝ)) := by
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hD.le, mul_comm]
    _ ≤ R⁻¹ := by rwa [← one_div, le_div_iff₀ hR, mul_comm]
    _ ≤ Real.sqrt D * Real.exp (ε * n) := hε
    _ = _ := mul_comm _ _

private def medium {n : ℕ} [NeZero n] : Finset (Frequency n) :=
  univ.filter fun r =>
    (¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n) ∧
    (∑ i, r i) = 0 ∧ ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧
    ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100

private def mass (n : ℕ) [NeZero n] : ℝ :=
  (∑ r ∈ medium (n := n), ‖coeff r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)

private theorem sum_by_hist {n : ℕ} [NeZero n] (s : Finset (Frequency n)) (w : Frequency n → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ r ∈ s, hist r ∈ smallFrequencyProfiles n)
    (hw : ∀ r ∈ s, w r * ((cls r).card : ℝ) ≤ C) :
    ∑ r ∈ s, w r ≤ ((smallFrequencyProfiles n).card : ℝ) * C := by
  rw [← sum_fiberwise_of_maps_to hm w, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p _ => ?_
  let fiber := s.filter fun r => hist r = p
  change ∑ r ∈ fiber, w r ≤ C
  by_cases he : fiber.Nonempty
  · obtain ⟨r, hr⟩ := he
    have hp : hist r = p := (mem_filter.mp hr).2
    have hsub : fiber ⊆ cls r := fun t ht => (mem_cls_hist _ _).mpr ((mem_filter.mp ht).2.trans hp.symm)
    have hD : (0 : ℝ) < (cls r).card := Nat.cast_pos.mpr (card_pos.mpr ⟨r, hsub hr⟩)
    have hcard : (fiber.card : ℝ) ≤ (cls r).card := by exact_mod_cast card_le_card hsub
    calc
      _ ≤ ∑ _t ∈ fiber, C / ((cls r).card : ℝ) := by
        refine sum_le_sum fun t ht => (le_div_iff₀ hD).mpr ?_
        have h := hw t (mem_filter.mp ht).1
        have hd : ((cls t).card : ℝ) = (cls r).card := by
          rw [← hist_orbit, ← hist_orbit, (mem_cls_hist _ _).mp (hsub ht)]
        rwa [hd] at h
      _ = (fiber.card : ℝ) * (C / ((cls r).card : ℝ)) := by simp
      _ ≤ ((cls r).card : ℝ) * (C / ((cls r).card : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg hC hD.le)
      _ = C := by field_simp
  · rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
    exact hC

private theorem decay_atTop :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], mass n ≤ Real.exp (-(1/4000 : ℝ) * n) := by
  let ε : ℝ := 1/4000
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨A, hA⟩ := EntropyStirling.inverse_radius_le ε hε
  filter_upwards [eventually_ge_atTop (200 : ℕ), eventually_support_mul_le A,
      eventually_card_smallFrequencyProfiles_le ε hε] with n hn hs hc
  intro inst
  let X (r : Frequency n) := ‖coeff r‖ / (n.factorial : ℝ)
  have hsmall (r) (hr : r ∈ medium (n := n)) : profileOrbit (hist r) ≤ Real.exp (10 * (n : ℝ)) :=
    small_orbit r (mem_filter.mp hr).2.2.2.1
  have hpoint (r) (hr : r ∈ medium (n := n)) : X r ^ 3 * ((cls r).card : ℝ) ≤ Real.exp (-2*ε*n) := by
    let D : ℝ := (cls r).card
    let S := Real.sqrt D
    have hS : 0 < S := (Real.exp_pos _).trans_le (sqrt_orbit_lower hn r (mem_filter.mp hr).2.2.2.2)
    have hSD : S^2 = D := Real.sq_sqrt (by dsimp [D]; positivity)
    have hk := hs ⟨hist r, hist_sum r⟩ (hsmall r hr)
    change A * profileSupport (hist r) ≤ n at hk
    rw [← transported_support] at hk
    have high := hA (Nat.pos_of_ne_zero (NeZero.ne n)) (occ r)
      (by simpa using ProfileOrbit.sum_occ r) hk
    have hden : (n.factorial : ℝ) / (∏ j, ((occ r j).factorial : ℝ)) = D := by
      change _ = ((cls r).card : ℝ)
      rw [← hist_orbit]
      unfold profileOrbit
      rw [show (∏ j, ((hist r j : ℕ).factorial : ℝ)) = ∏ j, ((occ r j).factorial : ℝ) from
        (ZMod.finEquiv n).toEquiv.prod_comp (fun j => ((occ r j).factorial : ℝ))]
    rw [hden] at high
    have hp := radiusBound r ε high
    have hx : 0 ≤ X r := by dsimp [X]; positivity
    calc
      _ ≤ (Real.exp (ε * n) / S)^3 * D :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hp _) (by positivity)
      _ = Real.exp (3*ε*n) / S := by
        rw [← hSD, div_pow, ← Real.exp_nat_mul]
        rw [show ((3 : ℕ) : ℝ) * (ε * n) = 3*ε*n by push_cast; ring]
        field_simp [hS.ne']
      _ ≤ Real.exp (3*ε*n) / Real.exp ((n : ℝ) / 800) := by
        apply div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
        exact sqrt_orbit_lower hn r (mem_filter.mp hr).2.2.2.2
      _ = _ := by rw [← Real.exp_sub]; congr 1; dsimp [ε]; ring
  have hsum := sum_by_hist medium (fun r => X r ^ 3) _ (Real.exp_pos _).le
    (fun r hr => mem_smallFrequencyProfiles.mpr ⟨hist_sum r, hsmall r hr⟩) hpoint
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  calc
    mass n = (∑ r ∈ medium, X r ^ 3) / (n : ℝ) := by
      simp only [mass, X, div_pow, ← sum_div, div_div, mul_comm (n : ℝ)]
    _ ≤ ∑ r ∈ medium, X r ^ 3 := div_le_self (sum_nonneg fun r _ => by positivity) hn'
    _ ≤ ((smallFrequencyProfiles n).card : ℝ) * Real.exp (-2*ε*n) := hsum
    _ ≤ Real.exp (ε*n) * Real.exp (-2*ε*n) := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The balanced, medium-defect, small-orbit part of the normalized absolute cubic mass vanishes. -/
theorem main : Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ ¬ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => mass (2*k+1)) atTop (𝓝 0)
  have oddTop : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk using (by omega)
  have castTop : Tendsto (fun k : ℕ => ((2*k+1 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp oddTop
  have hexp : Tendsto (fun k : ℕ => Real.exp (-(1/4000 : ℝ) * ((2*k+1 : ℕ):ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (castTop.const_mul_atTop_of_neg (by norm_num))
  refine squeeze_zero' (Eventually.of_forall (fun k => by unfold mass; positivity)) ?_ hexp
  filter_upwards [oddTop.eventually decay_atTop] with k hk
  exact hk

end

end MediumActual

end

-- Sparse support-counting identity: Eberhard–Manners–Mrazović, §5.
-- uses note #477253

-- Step LatinSquare.growthRateZn.R1.H1.R1.H2.R1.H2 (reduction by @peters): the parent proof above proves exactly this hypothesis as MediumActual.main
-- (its argument for H2 of its own copy of this reduction's main, renamed OMA.ParentCopyLSQ here).
theorem OMA.solution : OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.H2 := MediumActual.main
