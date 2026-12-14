import OMAStatements.S_mo_507311

namespace OMA.P_mo_507311

open OMA.S_mo_507311
open Finset Function Polynomial

private lemma f_zero : f 0 = 0 := by
  simp [f]

private lemma f_unit (c : ℂˣ) : f (c : ℂ) = Finsupp.single c 1 := by
  simp [f, Units.ne_zero c]

private lemma f_expand (v : N) : (∑ i ∈ v.support, v i • f (i : ℂ)) = v := by
  simpa only [f_unit, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using
    (Finsupp.sum_single v)

private lemma h_f (t c : ℂˣ) :
    h t (f (c : ℂ)) = (t : ℂ)⁻¹ • f ((c : ℂ) * (t : ℂ) ^ 2) := by
  rw [f_unit]
  simp [h, Finsupp.linearCombination_single]

private lemma u_f (b z : ℂ) : u b (f z) = f (b + z) - f b := by
  by_cases hz : z = 0
  · simp [hz, f_zero]
  · let c := Units.mk0 z hz
    change u b (f (c : ℂ)) = f (b + (c : ℂ)) - f b
    rw [f_unit]
    simp [u, Finsupp.linearCombination_single]

private lemma s_f (z : ℂ) : s (f z) = (-z) • f (-z⁻¹) := by
  by_cases hz : z = 0
  · simp [hz, f_zero]
  · let c := Units.mk0 z hz
    change s (f (c : ℂ)) = (-(c : ℂ)) • f (-(c : ℂ)⁻¹)
    rw [f_unit]
    simp [s, Finsupp.linearCombination_single]

-- A shift of the two parameters can leave one argument fixed while shifting the
-- distinguished argument by any prescribed step.
private lemma eliminate {ι : Type*} [DecidableEq ι] {x : ι → ℂ}
    (hx : Injective x) (p : ι) (A : Finset ι) (hp : p ∉ A) (a : ℂ)
    (g : ι → ℂ → ℂ)
    (hg : ∀ b t : ℂ, g p (b + t * x p) + ∑ i ∈ A, g i (b + t * x i) = 0) :
    (fwdDiff a)^[A.card] (g p) = 0 := by
  induction A using Finset.induction_on generalizing g with
  | empty =>
      funext b
      simpa using hg b 0
  | @insert i A hi ih =>
      have hpi : p ≠ i := fun e => hp (e ▸ mem_insert_self i A)
      have hpx : x p - x i ≠ 0 := sub_ne_zero.mpr (hx.ne hpi)
      let d := a / (x p - x i)
      let g' : ι → ℂ → ℂ := fun j => fwdDiff (d * (x j - x i)) (g j)
      have hstep : d * (x p - x i) = a := div_mul_cancel₀ _ hpx
      have hg' (b t : ℂ) : g' p (b + t * x p) + ∑ j ∈ A, g' j (b + t * x j) = 0 := by
        have hshift (j : ι) :
            b - d * x i + (t + d) * x j = b + t * x j + d * (x j - x i) := by ring
        have H := hg (b - d * x i) (t + d)
        have H' := hg b t
        simp only [sum_insert hi, hshift, sub_self, mul_zero, add_zero] at H
        rw [sum_insert hi] at H'
        simp only [g', fwdDiff, sum_sub_distrib]
        linear_combination H - H'
      have H := ih (fun hm => hp (mem_insert_of_mem hm)) g' hg'
      rw [card_insert_of_notMem hi, iterate_succ_apply]
      simpa only [g', hstep] using H

-- Every functional vanishing on a nonzero invariant subspace gives a function
-- whose iterated forward differences vanish.
private lemma finite_differences {W : Submodule ℂ N}
    (hh : ∀ (t : ℂˣ) (v : N), v ∈ W → h t v ∈ W)
    (hu : ∀ (b : ℂ) (v : N), v ∈ W → u b v ∈ W)
    {v : N} (hv : v ∈ W) {p : ℂˣ} (hp : p ∈ v.support)
    (l : N →ₗ[ℂ] ℂ) (hl : ∀ w ∈ W, l w = 0) (a : ℂ) :
    (fwdDiff a)^[v.support.card] (fun z => l (f z)) = 0 := by
  classical
  let g : ℂ → ℂ := fun z => l (f z)
  have hrel (b t : ℂ) : ∑ j ∈ v.support, v j • (g (b + t * (j : ℂ)) - g b) = 0 := by
    by_cases ht : t = 0
    · simp [ht]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq t (n := 2) (by decide)
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hr
      exact ht hr.symm
    let c := Units.mk0 r hr0
    have H := hl _ (hu b _ (hh c v hv))
    have hct : (c : ℂ) ^ 2 = t := hr
    have H' : (c : ℂ)⁻¹ • (∑ j ∈ v.support, v j • (g (b + t * (j : ℂ)) - g b)) = 0 := by
      rw [← f_expand v] at H
      simp only [map_sum, map_smul, h_f, hct, u_f, map_sub] at H
      rw [smul_sum]
      simpa only [g, smul_comm (c : ℂ)⁻¹, mul_comm t] using H
    exact (smul_eq_zero.mp H').resolve_left (inv_ne_zero (Units.ne_zero c))
  let d := a / (p : ℂ)
  let g' : ℂˣ → ℂ → ℂ := fun j => v j • fwdDiff (d * (j : ℂ)) g
  have hdiff (b t : ℂ) : ∑ j ∈ v.support, g' j (b + t * (j : ℂ)) = 0 := by
    calc
      _ = (∑ j ∈ v.support, v j • (g (b + (t + d) * (j : ℂ)) - g b)) -
          (∑ j ∈ v.support, v j • (g (b + t * (j : ℂ)) - g b)) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        simp only [g', Pi.smul_apply, fwdDiff, add_mul, ← add_assoc, ← smul_sub,
          sub_sub_sub_cancel_right]
      _ = 0 := by rw [hrel, hrel, sub_zero]
  have H := eliminate Units.val_injective p (v.support.erase p) (notMem_erase p _) a g' (by
    intro b t
    rw [add_comm, sum_erase_add _ _ hp]
    exact hdiff b t)
  have hcard : (v.support.erase p).card + 1 = v.support.card :=
    card_erase_add_one hp
  have hd : d * (p : ℂ) = a := div_mul_cancel₀ _ (Units.ne_zero p)
  simp only [g', hd, fwdDiff_iter_const_smul, smul_eq_zero, Finsupp.mem_support_iff.mp hp,
    false_or] at H
  simpa only [← hcard, iterate_succ_apply, g] using H

-- Newton's formula interpolates the values on the nonnegative integer multiples.
private lemma polynomial_on_multiples {g : ℂ → ℂ} {m : ℕ}
    (hg : ∀ a, (fwdDiff a)^[m] g = 0) :
    ∃ P : ℂ → ℂ[X], ∀ a : ℂ, ∀ n : ℕ, (P a).eval (n : ℂ) = g ((n : ℂ) * a) := by
  refine ⟨fun a => ∑ j ∈ range m, C (((fwdDiff a)^[j] g) 0 / j.factorial) *
    descPochhammer ℂ j, ?_⟩
  intro a n
  have hzero (j : ℕ) (hj : m ≤ j) : (fwdDiff a)^[j] g = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm, iterate_add_apply, hg]
    exact iterate_fixed (fwdDiff_const a (0 : ℂ)) k
  have heval (j : ℕ) :
      (C (((fwdDiff a)^[j] g) 0 / j.factorial) * descPochhammer ℂ j).eval (n : ℂ) =
        n.choose j • (fwdDiff a)^[j] g 0 := by
    rw [eval_mul, eval_C, nsmul_eq_mul, Nat.cast_choose_eq_descPochhammer_div]
    ring
  rw [eval_finsetSum]
  simp_rw [heval]
  conv_rhs =>
    rw [← nsmul_eq_mul, ← zero_add (n • a), shift_eq_sum_fwdDiff_iter a g n 0]
  refine sum_congr_of_eq_on_inter (fun j _ hj => ?_) (fun j _ hj => ?_) (fun _ _ _ => rfl)
  · have hj' : n < j := by simpa [Nat.lt_succ_iff] using hj
    simp [Nat.choose_eq_zero_of_lt hj']
  · rw [hzero j (by simpa using hj)]
    simp

private lemma polynomial_eq_on_infinite_range {p q : ℂ[X]} {a : ℕ → ℂ}
    (ha : Injective a) (h : ∀ n, p.eval (a n) = q.eval (a n)) : p = q :=
  p.eq_of_infinite_eval_eq q ((Set.infinite_range_of_injective ha).mono (by
    rintro _ ⟨n, rfl⟩
    exact h n))

-- Comparing the two polynomials on integer multiples recovers the values on
-- reciprocal-integer multiples.
private lemma eval_at_inv_nat {g : ℂ → ℂ} {P : ℂ → ℂ[X]}
    (hP : ∀ a : ℂ, ∀ n : ℕ, (P a).eval (n : ℂ) = g ((n : ℂ) * a))
    (a : ℂ) {n : ℕ} (hn : (n : ℂ) ≠ 0) :
    (P a).eval (n : ℂ)⁻¹ = g ((n : ℂ)⁻¹ * a) := by
  have heq : P a = (P ((n : ℂ)⁻¹ * a)).comp (C (n : ℂ) * X) := by
    apply polynomial_eq_on_infinite_range (Nat.cast_injective (R := ℂ))
    intro j
    rw [hP, eval_comp, eval_mul, eval_C, eval_X]
    rw [← Nat.cast_mul, hP, Nat.cast_mul]
    congr 1
    rw [mul_comm (n : ℂ) (j : ℂ), mul_assoc, ← mul_assoc (n : ℂ), mul_inv_cancel₀ hn,
      one_mul]
  calc
    _ = (P ((n : ℂ)⁻¹ * a)).eval (1 : ℂ) := by
      conv_lhs => rw [heq]
      rw [eval_comp, eval_mul, eval_C, eval_X, mul_inv_cancel₀ hn]
    _ = _ := by simpa only [Nat.cast_one, one_mul] using hP ((n : ℂ)⁻¹ * a) 1

-- Inversion exchanges positive and negative powers of the integer parameter.
-- The factor from the Weyl element cancels one power from the zero at the origin.
private lemma inversion_zero {g k : ℂ → ℂ} (hg0 : g 0 = 0)
    (hk : ∀ z, k z = (-z) * g (-z⁻¹)) {P K : ℂ → ℂ[X]}
    (hP : ∀ a : ℂ, ∀ n : ℕ, (P a).eval (n : ℂ) = g ((n : ℂ) * a))
    (hK : ∀ a : ℂ, ∀ n : ℕ, (K a).eval (n : ℂ) = k ((n : ℂ) * a))
    (c : ℂ) : k c = 0 := by
  let p := K c
  have hp0 : p.eval 0 = 0 := by simpa [p, hk 0] using hK c 0
  suffices hp : p = 0 by simpa [p, hp] using (hK c 1).symm
  by_contra hp
  have hd : p.natDegree ≠ 0 := by
    intro hd
    exact hp ((eq_C_of_natDegree_eq_zero hd).trans
      (by rw [coeff_zero_eq_eval_zero, hp0, map_zero]))
  have hq : X ∣ P (-c⁻¹) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simpa [hg0] using hP (-c⁻¹) 0
  obtain ⟨q, hq⟩ := hq
  have hidentity : p.reverse = C (-c) * X ^ p.natDegree * q := by
    apply polynomial_eq_on_infinite_range
      (a := fun n : ℕ => ((n + 1 : ℕ) : ℂ)⁻¹)
      (inv_involutive.injective.comp ((Nat.cast_injective (R := ℂ)).comp Nat.succ_injective))
    intro n
    let r : ℂ := (n + 1 : ℕ)
    have hr : r ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    change p.reverse.eval r⁻¹ = (C (-c) * X ^ p.natDegree * q).eval r⁻¹
    have hp_r : p.eval r = -c * q.eval r⁻¹ := by
      have harg : -((r * c)⁻¹) = r⁻¹ * (-c⁻¹) := by simp [mul_comm]
      have hq_r := eval_at_inv_nat hP (-c⁻¹) hr
      change (P (-c⁻¹)).eval r⁻¹ = g (r⁻¹ * (-c⁻¹)) at hq_r
      rw [hq, eval_mul, eval_X] at hq_r
      change (K c).eval ((n + 1 : ℕ) : ℂ) = _
      rw [hK, hk, harg, ← hq_r]
      change -(r * c) * (r⁻¹ * q.eval r⁻¹) = _
      field_simp
    let := invertibleOfNonzero hr
    have hrev : p.reverse.eval r⁻¹ * r ^ p.natDegree = p.eval r := by
      simpa only [eval₂_id, invOf_eq_inv] using eval₂_reverse_mul_pow (RingHom.id ℂ) r p
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    calc
      _ = (-c * q.eval r⁻¹) * (r ^ p.natDegree)⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hr)).2 (hrev.trans hp_r)
      _ = _ := by rw [inv_pow]; ring
  have H := congrArg (fun q : ℂ[X] => q.coeff 0) hidentity
  rw [coeff_zero_reverse, coeff_zero_eq_eval_zero (C (-c) * X ^ p.natDegree * q)] at H
  simp only [eval_mul, eval_C, eval_pow, eval_X, zero_pow hd, mul_zero, zero_mul] at H
  exact (leadingCoeff_ne_zero.mpr hp) H

end OMA.P_mo_507311

open OMA.P_mo_507311 OMA.S_mo_507311 in
theorem OMA.solution : type_of% @OMA.S_mo_507311.main := by
  classical
  intro W hh hu hs
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  by_contra htop
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ W, v ≠ 0 := by
    simpa [Submodule.eq_bot_iff, not_forall] using hW
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hv0
  obtain ⟨l, hl0, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr htop) inferInstance
  have hl (w : N) (hw : w ∈ W) : l w = 0 := by
    have H : l w ∈ W.map l := Submodule.mem_map_of_mem hw
    simpa [hmap] using H
  let g : ℂ → ℂ := fun z => l (f z)
  let k : ℂ → ℂ := fun z => (l.comp s) (f z)
  have hg0 : g 0 = 0 := by simp [g, f_zero]
  have hk (z : ℂ) : k z = (-z) * g (-z⁻¹) := by
    simp [g, k, s_f, smul_eq_mul]
  obtain ⟨P, hP⟩ := polynomial_on_multiples (finite_differences hh hu hv hp l hl)
  obtain ⟨K, hK⟩ := polynomial_on_multiples
    (finite_differences hh hu hv hp (l.comp s) (fun w hw => hl _ (hs w hw)))
  have hgz (z : ℂ) : g z = 0 := by
    by_cases hz : z = 0
    · simpa [hz] using hg0
    have H := (hk (-z⁻¹)).symm.trans (inversion_zero hg0 hk hP hK (-z⁻¹))
    simp only [neg_neg, inv_neg, inv_inv] at H
    exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero hz)
  apply hl0
  refine LinearMap.ext fun w => ?_
  change l w = 0
  rw [← f_expand w, map_sum]
  simp only [map_smul]
  change (∑ i ∈ w.support, w i • g (i : ℂ)) = 0
  simp [hgz]
