import OMAStatements.S_mo_303763
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.RingTheory.Algebraic.Basic

-- Crux:
-- ∀ (P Q : ℝ[X]) (a b : ℝ), P ≠ 0 → a < b → P.eval a ≠ 0 → P.eval b ≠ 0 →
--   sturmTarskiIndex P Q a b =
--     ((P.roots.toFinset.filter fun c => a < c ∧ c < b ∧ 0 < Q.eval c).card : ℤ) -
--     ((P.roots.toFinset.filter fun c => a < c ∧ c < b ∧ Q.eval c < 0).card : ℤ)

open Polynomial Filter Set
open scoped Polynomial Topology BigOperators
open OMA.S_mo_303763

noncomputable section
open Classical

private inductive ReducedChain : ℝ[X] → ℝ[X] → List ℝ[X] → Prop
  | last : ReducedChain 1 0 [1]
  | step {p q r d : ℝ[X]} {l : List ℝ[X]} :
      ReducedChain q r (q :: l) → p = q * d - r → ReducedChain p q (p :: q :: l)

private theorem reducedAux (fuel : ℕ) (p q : ℝ[X]) (hp : p ≠ 0)
    (hf : q = 0 ∨ q.natDegree < fuel) :
    ∃ (g u v : ℝ[X]) (l : List ℝ[X]), g ≠ 0 ∧ p = g * u ∧ q = g * v ∧
      sturmAux fuel p q = (u :: l).map (g * ·) ∧ ReducedChain u v (u :: l) := by
  induction fuel generalizing p q with
  | zero =>
    have hq : q = 0 := hf.resolve_right (Nat.not_lt_zero _)
    subst q
    exact ⟨p, 1, 0, [], hp, by simp, by simp, by simp [sturmAux], .last⟩
  | succ fuel ih =>
    by_cases hq : q = 0
    · subst q
      exact ⟨p, 1, 0, [], hp, by simp, by simp, by simp [sturmAux], .last⟩
    let r := -(p % q)
    have hr : r = 0 ∨ r.natDegree < fuel := by
      by_cases hz : r = 0
      · exact Or.inl hz
      right
      have hd := Polynomial.degree_mod_lt p hq
      have hn : p % q ≠ 0 := by simpa [r] using hz
      rw [degree_eq_natDegree hn, degree_eq_natDegree hq, Nat.cast_lt] at hd
      have hqf := hf.resolve_left hq
      simp only [r, natDegree_neg]
      omega
    obtain ⟨g, v, w, l, hg, eqv, eqw, hseq, hc⟩ := ih q r hq hr
    let u := v * (p / q) - w
    have eqp : p = g * u := by
      dsimp [u]
      rw [mul_sub, ← mul_assoc, ← eqv, ← eqw]
      dsimp [r]
      rw [sub_neg_eq_add, add_comm, EuclideanDomain.mod_add_div]
    refine ⟨g, u, v, v :: l, hg, eqp, eqv, ?_, .step hc rfl⟩
    rw [sturmAux, if_neg hq, ← show r = -(p % q) from rfl, hseq]
    simp only [List.map_cons, ← eqp]

private theorem chain_nonzero {p q : ℝ[X]} {l : List ℝ[X]} (h : ReducedChain p q l)
    (c : ℝ) : p.eval c ≠ 0 ∨ q.eval c ≠ 0 := by
  induction h with
  | last => simp
  | @step p q r d l h he ih =>
    by_cases hq : q.eval c = 0
    · left
      have hr := ih.resolve_left (not_not_intro hq)
      simpa [he, hq] using (neg_ne_zero.mpr hr : -(r.eval c) ≠ 0)
    · exact Or.inr hq

private def gap (x y : ℝ) : ℕ :=
  if (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0) then 1 else 0

private def sameSign (x y : ℝ) : Prop :=
  (x < 0 ↔ y < 0) ∧ (0 < x ↔ 0 < y)

private theorem sameSign.gap_eq {x x' y y' : ℝ}
    (hx : sameSign x x') (hy : sameSign y y') : gap x y = gap x' y' := by
  simp only [gap, hx.1, hx.2, hy.1, hy.2]

private theorem sameSign.ne_zero {x y : ℝ} (h : sameSign x y) (hy : y ≠ 0) : x ≠ 0 := by
  rcases lt_or_gt_of_ne hy with hy | hy
  · exact ne_of_lt (h.1.mpr hy)
  · exact ne_of_gt (h.2.mpr hy)

private theorem near_sign (f : ℝ[X]) {c : ℝ} (hf : f.eval c ≠ 0) :
    ∀ᶠ x in 𝓝 c, sameSign (f.eval x) (f.eval c) := by
  have hc : ContinuousAt f.eval c := f.continuous.continuousAt
  rcases lt_or_gt_of_ne hf with hn | hp
  · filter_upwards [hc (Iio_mem_nhds hn)] with x (hx : f.eval x < 0)
    exact ⟨iff_of_true hx hn, iff_of_false hx.not_gt hn.not_gt⟩
  · filter_upwards [hc (Ioi_mem_nhds hp)] with x (hx : 0 < f.eval x)
    exact ⟨iff_of_false hx.not_gt hp.not_gt, iff_of_true hx hp⟩

private theorem var_cons {x y : ℝ} {l : List ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    signVariations (x :: y :: l) = gap x y + signVariations (y :: l) := by
  simp [signVariations, signVariationsAux, hx, hy, gap]

private theorem var_three {x y z : ℝ} {l : List ℝ}
    (h : gap x z = 1) :
    signVariations (x :: y :: z :: l) = 1 + signVariations (z :: l) := by
  have ho : (x < 0 ∧ 0 < z) ∨ (0 < x ∧ z < 0) := by
    by_contra hn
    simp [gap, hn] at h
  rcases ho with ⟨hx, hz⟩ | ⟨hx, hz⟩ <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy
  all_goals simp_all [signVariations, signVariationsAux, ne_of_lt, ne_of_gt,
    not_lt_of_ge, le_of_lt]

private def variation (l : List ℝ[X]) (x : ℝ) : ℕ :=
  signVariations (l.map fun p => p.eval x)

private theorem stable_chain {p q : ℝ[X]} {l : List ℝ[X]}
    (h : ReducedChain p q l) (c : ℝ) :
    (p.eval c ≠ 0 → ∀ᶠ x in 𝓝 c, variation l x = variation l c) ∧
    (q.eval c ≠ 0 → ∀ᶠ x in 𝓝 c, variation l.tail x = variation l.tail c) := by
  induction h with
  | last =>
    simp [variation, signVariations, signVariationsAux]
  | @step p q r d l h he ih =>
    refine ⟨fun hp => ?_, ih.1⟩
    by_cases hq : q.eval c = 0
    · have hr := (chain_nonzero h c).resolve_left (not_not_intro hq)
      have hshape : ∃ t, l = r :: t := by
        cases h with
        | last => simp at hr
        | step => exact ⟨_, rfl⟩
      obtain ⟨tail, rfl⟩ := hshape
      have hn : p.eval c = -r.eval c := by simp [he, hq]
      have hg : gap (p.eval c) (r.eval c) = 1 := by
        rcases lt_or_gt_of_ne hr with hr | hr <;>
          simp [gap, hn, hr, hr.not_gt]
      filter_upwards [near_sign p hp, near_sign r hr, ih.2 hr] with x hpx hrx ht
      have hgx := (sameSign.gap_eq hpx hrx).trans hg
      simp only [variation, List.map_cons, var_three hgx, var_three hg, List.tail_cons] at ht ⊢
      rw [ht]
    · filter_upwards [near_sign p hp, near_sign q hq, ih.1 hq] with x hpx hqx ht
      simp only [variation, List.map_cons] at ht ⊢
      rw [var_cons (hpx.ne_zero hp) (hqx.ne_zero hq), var_cons hp hq,
        hpx.gap_eq hqx, ht]

private theorem gap_scale (a x y : ℝ) (ha : a ≠ 0) :
    gap (a * x) (a * y) = gap x y := by
  rcases lt_or_gt_of_ne ha with hn | hp
  · simp [gap, mul_neg_iff, mul_pos_iff, hn, hn.not_gt, and_comm, or_comm]
  · simp [gap, mul_neg_iff, mul_pos_iff, hp, hp.not_gt]

private theorem variation_scale_aux (a prev : ℝ) (l : List ℝ) (ha : a ≠ 0) :
    signVariationsAux (a * prev) (l.map (a * ·)) = signVariationsAux prev l := by
  induction l generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    change (if a * x = 0 then signVariationsAux (a * prev) (xs.map (a * ·))
      else gap (a * prev) (a * x) + signVariationsAux (a * x) (xs.map (a * ·))) = _
    simp only [mul_eq_zero, ha, false_or, gap_scale a prev x ha, ih]
    rfl

private theorem variation_scale_list (a : ℝ) (l : List ℝ) (ha : a ≠ 0) :
    signVariations (l.map (a * ·)) = signVariations l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, signVariations, mul_eq_zero, ha, false_or, ih,
      variation_scale_aux a x xs ha]

private theorem variation_scale (g : ℝ[X]) (l : List ℝ[X]) (x : ℝ) (hg : g.eval x ≠ 0) :
    variation (l.map (g * ·)) x = variation l x := by
  simpa [variation, List.map_map, Function.comp_def, eval_mul] using
    variation_scale_list (g.eval x) (l.map fun p => p.eval x) hg

private def signWeight (t : ℝ) : ℤ :=
  (if 0 < t then 1 else 0) - (if t < 0 then 1 else 0)

private theorem root_factor {P : ℝ[X]} {c : ℝ} (hP : P ≠ 0) (hc : P.eval c = 0) :
    ∃ (m : ℕ) (H D : ℝ[X]), H.eval c ≠ 0 ∧
      P = (X - C c) ^ (m + 1) * H ∧
      P.derivative = (X - C c) ^ m * D ∧ D.eval c = ((m : ℝ) + 1) * H.eval c := by
  obtain ⟨H, hH⟩ := pow_rootMultiplicity_dvd P c
  have hHc : H.eval c ≠ 0 := by
    intro hz
    obtain ⟨K, hK⟩ := dvd_iff_isRoot.mpr hz
    have hd : (X - C c) ^ (P.rootMultiplicity c + 1) ∣ P :=
      ⟨K, by rw [pow_succ, mul_assoc, ← hK, ← hH]⟩
    have hh := (le_rootMultiplicity_iff hP).2 hd
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt ((rootMultiplicity_pos hP).mpr hc))
  rw [hm] at hH
  let D := C ((m : ℝ) + 1) * H + (X - C c) * H.derivative
  refine ⟨m, H, D, hHc, hH, ?_, by simp [D]⟩
  rw [hH, derivative_mul, derivative_pow]
  simp only [Nat.succ_sub_one, Nat.cast_succ, derivative_sub, derivative_X,
    derivative_C, sub_zero, mul_one, D]
  rw [pow_succ]
  ring

private theorem local_variation {P Q g u v : ℝ[X]} {l : List ℝ[X]} (hP : P ≠ 0)
    (hpu : P = g * u) (hqv : P.derivative * Q = g * v)
    (hchain : ReducedChain u v (u :: l)) (c : ℝ) :
    ∃ R : ℤ, (P.eval c ≠ 0 → R = variation (u :: l) c) ∧
      ∀ᶠ x in 𝓝 c,
        (x < c → (variation (u :: l) x : ℤ) =
          R + if P.eval c = 0 then signWeight (Q.eval c) else 0) ∧
        (c < x → (variation (u :: l) x : ℤ) = R) := by
  have hcross : P * v = u * (P.derivative * Q) := by
    calc
      P * v = (g * u) * v := by rw [← hpu]
      _ = u * (g * v) := by ring
      _ = u * (P.derivative * Q) := by rw [hqv]
  have hlocal : P.eval c = 0 →
      ∃ (m : ℕ) (H D : ℝ[X]), H.eval c ≠ 0 ∧ D.eval c = ((m : ℝ) + 1) * H.eval c ∧
        (X - C c) * H * v = u * (D * Q) := by
    intro hPc
    obtain ⟨m, H, D, hH, hpf, hdf, hDc⟩ := root_factor hP hPc
    refine ⟨m, H, D, hH, hDc, ?_⟩
    rw [hdf, hpf, pow_succ] at hcross
    apply mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero c))
    convert hcross using 1 <;> ring
  by_cases hu : u.eval c = 0
  · have hv := (chain_nonzero hchain c).resolve_left (not_not_intro hu)
    have hPc : P.eval c = 0 := by simp [hpu, hu]
    obtain ⟨m, H, D, hH, hD, hc⟩ := hlocal hPc
    obtain ⟨A, hA⟩ := dvd_iff_isRoot.mpr hu
    have hc' : H * v = A * (D * Q) := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero c)
      rw [hA] at hc
      simpa only [mul_assoc] using hc
    have hev := congrArg (fun p : ℝ[X] => p.eval c) hc'
    simp only [eval_mul, hD] at hev
    have hcoef : v.eval c = A.eval c * (((m : ℝ) + 1) * Q.eval c) := by
      apply mul_left_cancel₀ hH
      rw [hev]
      ring
    have hAQ : A.eval c ≠ 0 ∧ Q.eval c ≠ 0 := by
      constructor <;> intro hzero <;> simp [hcoef, hzero] at hv
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hscale : 0 < A.eval c ^ 2 * ((m : ℝ) + 1) :=
      mul_pos (sq_pos_of_ne_zero hAQ.1) hm
    have hprod : (v * A).eval c = (A.eval c ^ 2 * ((m : ℝ) + 1)) * Q.eval c := by
      rw [eval_mul, hcoef]
      ring
    have hprod_ne : (v * A).eval c ≠ 0 := by
      rw [hprod]
      exact mul_ne_zero hscale.ne' hAQ.2
    have hshape : ∃ t, l = v :: t := by
      cases hchain with
      | last => simp at hv
      | step => exact ⟨_, rfl⟩
    obtain ⟨tail, rfl⟩ := hshape
    refine ⟨(variation (v :: tail) c : ℤ) + (if Q.eval c < 0 then 1 else 0),
      fun h => (h hPc).elim, ?_⟩
    filter_upwards [near_sign (v * A) hprod_ne, (stable_chain hchain c).2 hv] with x hs ht
    have hs' : sameSign (v.eval x * A.eval x) (Q.eval c) := by
      simpa only [eval_mul, hprod, sameSign, mul_neg_iff, mul_pos_iff, hscale,
        hscale.not_gt, true_and, false_and, false_or, or_false] using hs
    have hxne := mul_ne_zero_iff.mp (hs'.ne_zero hAQ.2)
    have hAx : u.eval x = (x - c) * A.eval x := by simp [hA]
    have hux : x ≠ c → u.eval x ≠ 0 := by
      intro h
      rw [hAx]
      exact mul_ne_zero (sub_ne_zero.mpr h) hxne.2
    have hvx (h : x ≠ c) :
        variation (u :: v :: tail) x = gap (u.eval x) (v.eval x) + variation (v :: tail) c := by
      simp only [variation, List.tail_cons, List.map_cons] at ht ⊢
      rw [var_cons (hux h) hxne.1, ht]
    have hgap : gap (u.eval x) (v.eval x) =
        if (x - c) * (v.eval x * A.eval x) < 0 then 1 else 0 := by
      have hmul : u.eval x * v.eval x = (x - c) * (v.eval x * A.eval x) := by
        rw [hAx]
        ring
      have hiff : ((u.eval x < 0 ∧ 0 < v.eval x) ∨ (0 < u.eval x ∧ v.eval x < 0)) ↔
          (x - c) * (v.eval x * A.eval x) < 0 := by
        rw [← hmul, mul_neg_iff, or_comm]
      simp only [gap, hiff]
    constructor
    · intro hx
      have hneg : (x - c) * (v.eval x * A.eval x) < 0 ↔ 0 < Q.eval c := by
        simp [mul_neg_iff, sub_neg.mpr hx, (sub_neg.mpr hx).not_gt, hs'.2]
      simp only [hvx hx.ne, hgap, hneg, if_pos hPc, signWeight, Nat.cast_add]
      split_ifs <;> norm_num <;> omega
    · intro hx
      have hneg : (x - c) * (v.eval x * A.eval x) < 0 ↔ Q.eval c < 0 := by
        simp [mul_neg_iff, sub_pos.mpr hx, (sub_pos.mpr hx).not_gt, hs'.1]
      simp only [hvx hx.ne', hgap, hneg, Nat.cast_add]
      split_ifs <;> norm_num <;> omega
  · have hw : (if P.eval c = 0 then signWeight (Q.eval c) else 0) = 0 := by
      split_ifs with hPc <;> try rfl
      obtain ⟨m, H, D, hH, hD, hc⟩ := hlocal hPc
      have he := congrArg (fun p : ℝ[X] => p.eval c) hc
      have hd : D.eval c ≠ 0 := by rw [hD]; exact mul_ne_zero (by positivity) hH
      have he' : u.eval c * (D.eval c * Q.eval c) = 0 := by
        simpa only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] using he.symm
      have hq := (mul_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hu)).resolve_left hd
      simp [hq, signWeight]
    refine ⟨variation (u :: l) c, fun _ => rfl, ?_⟩
    filter_upwards [(stable_chain hchain c).1 hu] with x hx
    simp [hx, hw]

private theorem near_finset (s : Finset ℝ) (c : ℝ) :
    ∀ᶠ x in 𝓝 c, ∀ y ∈ s, y ≠ c → (y ≤ x ↔ y ≤ c) ∧ y ≠ x := by
  rw [Finset.eventually_all]
  intro y _
  rcases lt_trichotomy y c with h | rfl | h
  · filter_upwards [Ioi_mem_nhds h] with x (hx : y < x)
    exact fun _ => ⟨iff_of_true hx.le h.le, hx.ne⟩
  · exact Filter.Eventually.of_forall fun _ hn => (hn rfl).elim
  · filter_upwards [Iio_mem_nhds h] with x (hx : x < y)
    exact fun _ => ⟨iff_of_false hx.not_ge h.not_ge, hx.ne'⟩

private theorem sum_roots_step (s : Finset ℝ) (j : ℝ → ℤ) {x c : ℝ}
    (hx : ∀ y ∈ s, y ≠ c → (y ≤ x ↔ y ≤ c) ∧ y ≠ x) :
    (∑ y ∈ s, if y ≤ c then j y else 0) - (∑ y ∈ s, if y ≤ x then j y else 0) =
      if c ∈ s ∧ x < c then j c else 0 := by
  rw [← Finset.sum_sub_distrib]
  by_cases hc : c ∈ s
  · rw [Finset.sum_eq_single c]
    · simp only [hc, true_and, le_refl, if_true]
      by_cases hh : x < c <;> simp [hh, le_of_not_gt, not_le_of_gt]
    · intro y hy hne
      simp [(hx y hy hne).1]
    · exact fun hn => (hn hc).elim
  · simp only [hc, false_and, if_false]
    apply Finset.sum_eq_zero
    intro y hy
    have hne : y ≠ c := fun he => hc (he ▸ hy)
    simp [(hx y hy hne).1]

private theorem real_index (P Q : ℝ[X]) (a b : ℝ) (hP : P ≠ 0)
    (hab : a < b) (ha : P.eval a ≠ 0) (hb : P.eval b ≠ 0) :
    sturmTarskiIndex P Q a b =
      ((P.roots.toFinset.filter fun c => a < c ∧ c < b ∧ 0 < Q.eval c).card : ℤ) -
      ((P.roots.toFinset.filter fun c => a < c ∧ c < b ∧ Q.eval c < 0).card : ℤ) := by
  let R := P.derivative * Q
  obtain ⟨g, u, v, l, hg, hpu, hqv, hseq, hchain⟩ :=
    reducedAux (R.natDegree + 2) P R hP (Or.inr (by omega))
  let V : ℝ → ℤ := fun x => variation (u :: l) x
  let s := P.roots.toFinset
  let j : ℝ → ℤ := fun x => signWeight (Q.eval x)
  have hmem (x : ℝ) : x ∈ s ↔ P.eval x = 0 := by
    simp [s, mem_roots hP, IsRoot]
  have hloc (c : ℝ) := local_variation hP hpu hqv hchain c
  choose W hW hWx using hloc
  let S : ℝ → ℤ := fun x => ∑ y ∈ s, if y ≤ x then j y else 0
  have hconst : IsLocallyConstant (fun x => W x + S x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro c
    filter_upwards [hWx c, near_finset s c] with x hnear hfinite
    by_cases he : x = c
    · subst x
      rfl
    have hxn : P.eval x ≠ 0 := by
      intro hz
      exact (hfinite x ((hmem x).2 hz) he).2 rfl
    have hdiff : S c - S x = if c ∈ s ∧ x < c then j c else 0 :=
      sum_roots_step s j hfinite
    rw [hW x hxn]
    rcases lt_or_gt_of_ne he with hx | hx
    · rw [hnear.1 hx]
      simp only [hmem, hx, and_true] at hdiff
      change S c - S x = (if P.eval c = 0 then signWeight (Q.eval c) else 0) at hdiff
      omega
    · rw [hnear.2 hx]
      simp [hx.not_gt] at hdiff
      omega
  have hWs : W a + S a = W b + S b :=
    hconst.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ a) (mem_univ b)
  have heval (x : ℝ) (hx : P.eval x ≠ 0) :
      (sturmVariations P Q x : ℤ) = W x := by
    have hgx : g.eval x ≠ 0 := by
      intro hz
      exact hx (by simp [hpu, hz])
    rw [hW x hx]
    change (variation (sturmAux (R.natDegree + 2) P R) x : ℤ) = V x
    rw [hseq, variation_scale g (u :: l) x hgx]
  unfold sturmTarskiIndex
  rw [heval a ha, heval b hb]
  have hdiff : W a - W b = S b - S a := by omega
  rw [hdiff]
  have hsplit : S b - S a =
      ∑ y ∈ s, ((if a < y ∧ y < b ∧ 0 < Q.eval y then 1 else 0) -
        (if a < y ∧ y < b ∧ Q.eval y < 0 then 1 else 0)) := by
    change (∑ y ∈ s, if y ≤ b then j y else 0) -
      (∑ y ∈ s, if y ≤ a then j y else 0) = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    have hyb : y ≠ b := fun h => hb ((hmem b).1 (h ▸ hy))
    rcases le_or_gt y a with hya | hay
    · simp [hya, hya.trans hab.le, hya.not_gt]
    rcases lt_or_gt_of_ne hyb with hyb | hby
    · simp [hay, hyb, hyb.le, hay.not_ge, j, signWeight]
    · simp [hay, hby.not_ge, hby.not_gt, hay.not_ge]
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]

private abbrev realMap (P : ℚ[X]) : ℝ[X] := P.map (algebraMap ℚ ℝ)

private theorem eval_realMap (P : ℚ[X]) (x : ℝ) :
    (realMap P).eval x = aeval x P := by
  rw [aeval_def, eval_map]

private theorem eval_realMap_rat (P : ℚ[X]) (x : ℚ) :
    (realMap P).eval (x : ℝ) = ((P.eval x : ℚ) : ℝ) := by
  rw [eval_map]
  exact eval₂_at_apply (algebraMap ℚ ℝ) x

private theorem sturmAux_realMap (fuel : ℕ) (P Q : ℚ[X]) :
    (sturmAux fuel P Q).map realMap = sturmAux fuel (realMap P) (realMap Q) := by
  induction fuel generalizing P Q with
  | zero => rfl
  | succ fuel ih =>
    by_cases hQ : Q = 0
    · subst Q
      simp [sturmAux]
    · have hm : realMap Q ≠ 0 := by simpa [realMap] using hQ
      rw [sturmAux, sturmAux, if_neg hQ, if_neg hm, List.map_cons, ih]
      simp [Polynomial.map_mod]

private theorem index_realMap (P Q : ℚ[X]) (a b : ℚ) :
    sturmTarskiIndex P Q a b = sturmTarskiIndex (realMap P) (realMap Q) (a : ℝ) (b : ℝ) := by
  have hs (l : List ℚ) :
      signVariations (l.map ((↑) : ℚ → ℝ)) = signVariations l := by
    have haux (v : ℚ) (l : List ℚ) :
        signVariationsAux (v : ℝ) (l.map ((↑) : ℚ → ℝ)) = signVariationsAux v l := by
      induction l generalizing v with
      | nil => rfl
      | cons x xs ih =>
        simp [signVariationsAux, ih, Rat.cast_lt, Rat.cast_eq_zero]
    induction l with
    | nil => rfl
    | cons x xs ih => simp [signVariations, ih, haux]
  have hvar (x : ℚ) :
      sturmVariations P Q x = sturmVariations (realMap P) (realMap Q) (x : ℝ) := by
    unfold sturmVariations sturmSeq
    simp only [derivative_map, ← Polynomial.map_mul, natDegree_map]
    rw [← sturmAux_realMap, ← hs]
    simp only [List.map_map, Function.comp_def, eval_realMap_rat]
  simp only [sturmTarskiIndex, hvar]

private theorem isolated_sign (P Q : ℚ[X]) (a b : ℚ) (α : ℝ)
    (hP : P ≠ 0) (hiso : IsIsolatingInterval P a b α) :
    (0 < aeval α Q ↔ sturmTarskiIndex P Q a b = 1) ∧
    (aeval α Q < 0 ↔ sturmTarskiIndex P Q a b = -1) ∧
    (aeval α Q = 0 ↔ sturmTarskiIndex P Q a b = 0) := by
  obtain ⟨hab, ha, hb, haα, hαb, hα, huniq⟩ := hiso
  have hp : realMap P ≠ 0 := by simpa [realMap] using hP
  have har : (realMap P).eval (a : ℝ) ≠ 0 := by
    rw [eval_realMap_rat]
    exact_mod_cast ha
  have hbr : (realMap P).eval (b : ℝ) ≠ 0 := by
    rw [eval_realMap_rat]
    exact_mod_cast hb
  rw [index_realMap, real_index _ _ _ _ hp (by exact_mod_cast hab) har hbr]
  let s := (realMap P).roots.toFinset
  have hs : (s.filter fun c => (a : ℝ) < c ∧ c < (b : ℝ)) = {α} := by
    ext x
    simp only [s, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot,
      eval_realMap, Finset.mem_singleton]
    exact ⟨fun ⟨hz, hx, hy⟩ => huniq x hx hy hz, fun h => h ▸ ⟨hα, haα, hαb⟩⟩
  have hfilter (p : ℝ → Prop) [DecidablePred p] :
      (s.filter fun c => (a : ℝ) < c ∧ c < (b : ℝ) ∧ p c) = ({α} : Finset ℝ).filter p := by
    rw [← hs, Finset.filter_filter]
    simp only [and_assoc]
  rw [hfilter (fun c => 0 < (realMap Q).eval c), hfilter (fun c => (realMap Q).eval c < 0)]
  simp only [Finset.filter_singleton, eval_realMap]
  rcases lt_trichotomy (aeval α Q) 0 with h | h | h
  · simp [h, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.not_gt, h.ne']

private def angle (n : ℕ) : ℝ := 2 * Real.pi / (n : ℝ)

private theorem zeta_as_exp (n : ℕ) : zeta n = Complex.exp ((angle n : ℂ) * Complex.I) := by
  unfold zeta angle
  push_cast
  ring

private theorem zeta_pair (n : ℕ) : zeta n + (zeta n)⁻¹ = (psi n : ℂ) := by
  rw [zeta_as_exp, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  unfold psi angle
  push_cast
  ring

private theorem zeta_pow_re (n k : ℕ) :
    ((zeta n) ^ k).re = Real.cos ((k : ℝ) * angle n) := by
  rw [zeta_as_exp, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem zeta_order (n : ℕ) (hn : n ≠ 0) : (zeta n) ^ n = 1 := by
  rw [zeta_as_exp, ← Complex.exp_nat_mul]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have he : (n : ℂ) * ((angle n : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
    unfold angle
    push_cast
    field_simp
  rw [he, Complex.exp_two_pi_mul_I]

private theorem zeta_ne_zero (n : ℕ) : zeta n ≠ 0 := Complex.exp_ne_zero _

private theorem cyclotomic_re (n : ℕ) (f : ℚ[X]) :
    (aeval (zeta n) f).re = aeval (psi n) (realCyclotomicPoly f) := by
  have harg : eval₂ (algebraMap ℚ ℝ) (psi n) (C (1 / 2 : ℚ) * X) =
      Real.cos (angle n) := by
    simp [psi, angle, eval₂_mul]
  unfold realCyclotomicPoly
  simp only [aeval_def, eval₂_sum]
  rw [eval₂_eq_sum]
  simp only [Polynomial.sum_def]
  change Complex.reAddGroupHom (∑ k ∈ f.support, algebraMap ℚ ℂ (f.coeff k) * zeta n ^ k) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval₂_mul, eval₂_C, eval₂_comp, harg, eval₂_eq_eval_map, Chebyshev.map_T,
    Chebyshev.T_real_cos]
  simp [Complex.reAddGroupHom, Complex.mul_re, zeta_pow_re]

private theorem cyclotomic_eq (n : ℕ) (f : ℚ[X]) (him : (aeval (zeta n) f).im = 0) :
    aeval (zeta n) f = (aeval (psi n) (realCyclotomicPoly f) : ℂ) :=
  Complex.ext (by simpa using cyclotomic_re n f) (by simpa using him)

private theorem zeta_predecessor (n : ℕ) (hn : n ≠ 0) :
    (zeta n)⁻¹ = (zeta n) ^ (n - 1) := by
  apply mul_left_cancel₀ (zeta_ne_zero n)
  rw [mul_inv_cancel₀ (zeta_ne_zero n), ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn),
    zeta_order n hn]

private theorem integral_psi (n : ℕ) (hn : n ≠ 0) : IsIntegral ℚ (psi n) := by
  have hz : IsIntegral ℚ (zeta n) := by
    refine ⟨X ^ n - C 1, monic_X_pow_sub_C 1 hn, ?_⟩
    simp [zeta_order n hn]
  have hi := zeta_predecessor n hn
  have hsum := hz.add (hi ▸ hz.pow (n - 1) : IsIntegral ℚ (zeta n)⁻¹)
  rw [zeta_pair] at hsum
  exact (isIntegral_algHom_iff (Complex.ofRealAm.restrictScalars ℚ)
    Complex.ofReal_injective).mp hsum

private theorem exists_isolating (P : ℚ[X]) (hP : P ≠ 0) (α : ℝ)
    (hα : aeval α P = 0) : ∃ a b : ℚ, IsIsolatingInterval P a b α := by
  let s := (realMap P).roots.toFinset
  have hp : realMap P ≠ 0 := by simpa [realMap] using hP
  have hmem (x : ℝ) : x ∈ s ↔ aeval x P = 0 := by
    simp [s, mem_roots hp, IsRoot, eval_realMap]
  obtain ⟨lo, hi, hinside, hsub⟩ := (near_finset s α).exists_Ioo_subset
  obtain ⟨a, hloa, haα⟩ := exists_rat_btwn hinside.1
  obtain ⟨b, hαb, hbhi⟩ := exists_rat_btwn hinside.2
  have huniq {x : ℝ} (hx : x ∈ Ioo lo hi) (hz : aeval x P = 0) : x = α := by
    by_contra hn
    exact (hsub hx x ((hmem x).2 hz) hn).2 rfl
  have ha : P.eval a ≠ 0 := by
    intro ha
    have hz : aeval (a : ℝ) P = 0 := by rw [← eval_realMap, eval_realMap_rat, ha, Rat.cast_zero]
    exact haα.ne (huniq ⟨hloa, haα.trans hinside.2⟩ hz)
  have hb : P.eval b ≠ 0 := by
    intro hb
    have hz : aeval (b : ℝ) P = 0 := by rw [← eval_realMap, eval_realMap_rat, hb, Rat.cast_zero]
    exact hαb.ne' (huniq ⟨hinside.1.trans hαb, hbhi⟩ hz)
  exact ⟨a, b, by exact_mod_cast haα.trans hαb, ha, hb, haα, hαb, hα,
    fun x hx hy hz => huniq ⟨hloa.trans hx, hy.trans hbhi⟩ hz⟩

private theorem psi_five_bounds : 0 < psi 5 ∧ psi 5 < 1 := by
  have ha : Real.pi / 3 < angle 5 := by unfold angle; norm_num; linarith [Real.pi_pos]
  have hb : angle 5 < Real.pi / 2 := by unfold angle; norm_num; linarith [Real.pi_pos]
  have hθ : angle 5 ∈ Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h₁ := Real.strictAntiOn_cos
    (show Real.pi / 3 ∈ Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩) hθ ha
  have h₂ := Real.strictAntiOn_cos hθ
    (show Real.pi / 2 ∈ Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩) hb
  rw [Real.cos_pi_div_three] at h₁
  rw [Real.cos_pi_div_two] at h₂
  change 0 < 2 * Real.cos (angle 5) ∧ 2 * Real.cos (angle 5) < 1
  constructor <;> linarith

private theorem psi_seven_bounds : 1 < psi 7 ∧ psi 7 < 2 := by
  have ha : 0 < angle 7 := by unfold angle; positivity
  have hb : angle 7 < Real.pi / 3 := by unfold angle; norm_num; linarith [Real.pi_pos]
  have hθ : angle 7 ∈ Icc 0 Real.pi := ⟨ha.le, by linarith [Real.pi_pos]⟩
  have h₁ := Real.strictAntiOn_cos hθ
    (show Real.pi / 3 ∈ Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩) hb
  have h₂ := Real.strictAntiOn_cos
    (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩) hθ ha
  rw [Real.cos_pi_div_three] at h₁
  rw [Real.cos_zero] at h₂
  change 1 < 2 * Real.cos (angle 7) ∧ 2 * Real.cos (angle 7) < 2
  constructor <;> linarith

private theorem zeta_ne_one_of_psi (n : ℕ) (h : psi n < 2) : zeta n ≠ 1 := by
  intro he
  have hp := zeta_pair n
  rw [he, inv_one] at hp
  have hr := congrArg Complex.re hp
  norm_num at hr
  linarith

private theorem psi_five_root : (psi 5) ^ 2 + psi 5 - 1 = 0 := by
  let z := zeta 5
  have hz : z ≠ 0 := zeta_ne_zero _
  have hz1 : z ≠ 1 := zeta_ne_one_of_psi _ (psi_five_bounds.2.trans (by norm_num))
  have hpow : z ^ 5 = 1 := zeta_order 5 (by decide)
  have hsum : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hz1)
    linear_combination hpow
  have hid : z ^ 2 * ((z + z⁻¹) ^ 2 + (z + z⁻¹) - 1) =
      z ^ 4 + z ^ 3 + z ^ 2 + z + 1 := by
    field_simp <;> ring
  have he : (z + z⁻¹) ^ 2 + (z + z⁻¹) - 1 = 0 :=
    (mul_eq_zero.mp (hid.trans hsum)).resolve_left (pow_ne_zero _ hz)
  change (zeta 5 + (zeta 5)⁻¹) ^ 2 + (zeta 5 + (zeta 5)⁻¹) - 1 = 0 at he
  rw [zeta_pair] at he
  exact_mod_cast he

private theorem psi_seven_root : (psi 7) ^ 3 + (psi 7) ^ 2 - 2 * psi 7 - 1 = 0 := by
  let z := zeta 7
  have hz : z ≠ 0 := zeta_ne_zero _
  have hz1 : z ≠ 1 := zeta_ne_one_of_psi _ psi_seven_bounds.2
  have hpow : z ^ 7 = 1 := zeta_order 7 (by decide)
  have hsum : z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hz1)
    linear_combination hpow
  have hid : z ^ 3 * ((z + z⁻¹) ^ 3 + (z + z⁻¹) ^ 2 - 2 * (z + z⁻¹) - 1) =
      z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1 := by
    field_simp <;> ring
  have he : (z + z⁻¹) ^ 3 + (z + z⁻¹) ^ 2 - 2 * (z + z⁻¹) - 1 = 0 :=
    (mul_eq_zero.mp (hid.trans hsum)).resolve_left (pow_ne_zero _ hz)
  change (zeta 7 + (zeta 7)⁻¹) ^ 3 + (zeta 7 + (zeta 7)⁻¹) ^ 2 -
    2 * (zeta 7 + (zeta 7)⁻¹) - 1 = 0 at he
  rw [zeta_pair] at he
  exact_mod_cast he

private theorem quadratic_mono : StrictMonoOn (fun x : ℝ => x ^ 2 + x - 1) (Ici 0) := by
  intro x hx y hy hxy
  have h₂ := pow_le_pow_left₀ (show 0 ≤ x from hx) hxy.le 2
  dsimp
  linarith

private theorem cubic_mono : StrictMonoOn (fun x : ℝ => x ^ 3 + x ^ 2 - 2 * x - 1) (Ici 1) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x - 1 := sub_nonneg.mpr hx
  have hxy' : x - 1 ≤ y - 1 := sub_le_sub_right hxy.le 1
  have h₂ := pow_le_pow_left₀ hx' hxy' 2
  have h₃ := pow_le_pow_left₀ hx' hxy' 3
  dsimp
  calc
    x ^ 3 + x ^ 2 - 2 * x - 1 = (x - 1) ^ 3 + 4 * (x - 1) ^ 2 + 3 * (x - 1) - 1 := by ring
    _ < (y - 1) ^ 3 + 4 * (y - 1) ^ 2 + 3 * (y - 1) - 1 := by linarith
    _ = y ^ 3 + y ^ 2 - 2 * y - 1 := by ring

private abbrev exP5 : ℚ[X] := X ^ 2 + X - 1
private abbrev exP7 : ℚ[X] := X ^ 3 + X ^ 2 - C 2 * X - 1

private theorem isolating_five : IsIsolatingInterval exP5 0 1 (psi 5) := by
  refine ⟨by norm_num, by norm_num [exP5], by norm_num [exP5], ?_, ?_, ?_, ?_⟩
  · simpa using psi_five_bounds.1
  · simpa using psi_five_bounds.2
  · simpa [exP5] using psi_five_root
  · intro x hx _ hroot
    apply quadratic_mono.injOn (show 0 ≤ x by exact_mod_cast hx.le)
      (show 0 ≤ psi 5 from psi_five_bounds.1.le)
    simpa [exP5, psi_five_root] using hroot

private theorem isolating_seven : IsIsolatingInterval exP7 1 2 (psi 7) := by
  refine ⟨by norm_num, by norm_num [exP7], by norm_num [exP7], ?_, ?_, ?_, ?_⟩
  · simpa using psi_seven_bounds.1
  · exact_mod_cast psi_seven_bounds.2
  · simpa [exP7] using psi_seven_root
  · intro x hx _ hroot
    apply cubic_mono.injOn (show 1 ≤ x by exact_mod_cast hx.le)
      (show 1 ≤ psi 7 from psi_seven_bounds.1.le)
    simpa [exP7, psi_seven_root] using hroot

private theorem psi_five_lower : (1 / 2 : ℝ) < psi 5 := by
  by_contra! h
  have he := quadratic_mono.monotoneOn (show psi 5 ∈ Ici 0 from psi_five_bounds.1.le)
    (show (1 / 2 : ℝ) ∈ Ici 0 from by norm_num) h
  rw [psi_five_root] at he
  norm_num at he

private theorem psi_seven_lower : (6 / 5 : ℝ) < psi 7 := by
  by_contra! h
  have he := cubic_mono.monotoneOn (show psi 7 ∈ Ici 1 from psi_seven_bounds.1.le)
    (show (6 / 5 : ℝ) ∈ Ici 1 from by norm_num) h
  rw [psi_seven_root] at he
  norm_num at he

private theorem example_eval (n : ℕ) (hn : n ≠ 0) (q : ℚ) :
    aeval (zeta n) (X + X ^ (n - 1) - C q) = ((psi n - (q : ℝ) : ℝ) : ℂ) := by
  simp only [map_sub, map_add, aeval_X, map_pow, aeval_C, ← zeta_predecessor n hn, zeta_pair]
  push_cast
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_303763.main := by
  refine ⟨real_index, isolated_sign, ?_, ?_, ?_⟩
  · intro n _
    exact ⟨zeta_pair n, fun f => ⟨cyclotomic_re n f, cyclotomic_eq n f⟩⟩
  · intro n hn
    have hP := minpoly.ne_zero (integral_psi n (by omega))
    exact ⟨hP, exists_isolating _ hP _ (minpoly.aeval ℚ (psi n)), fun a b h f _ => by
      rw [cyclotomic_re]
      exact (isolated_sign _ _ a b _ hP h).1⟩
  · let f5pos : ℚ[X] := X + X ^ 4 - C (1 / 2)
    let f5neg : ℚ[X] := X + X ^ 4 - 1
    let f7pos : ℚ[X] := X + X ^ 6 - C (6 / 5)
    have hP5 : exP5 ≠ 0 := by
      intro h
      have he := congrArg (fun P : ℚ[X] => P.eval 0) h
      norm_num [exP5] at he
    have hP7 : exP7 ≠ 0 := by
      intro h
      have he := congrArg (fun P : ℚ[X] => P.eval 0) h
      norm_num [exP7] at he
    have he5p : aeval (zeta 5) f5pos = ((psi 5 - 1 / 2 : ℝ) : ℂ) := by
      simpa [f5pos] using example_eval 5 (by decide) (1 / 2)
    have he5n : aeval (zeta 5) f5neg = ((psi 5 - 1 : ℝ) : ℂ) := by
      simpa [f5neg] using example_eval 5 (by decide) 1
    have he7p : aeval (zeta 7) f7pos = ((psi 7 - 6 / 5 : ℝ) : ℂ) := by
      simpa [f7pos] using example_eval 7 (by decide) (6 / 5)
    have h5p : 0 < (aeval (zeta 5) f5pos).re := by
      rw [he5p, Complex.ofReal_re]
      exact sub_pos.mpr psi_five_lower
    have h5n : (aeval (zeta 5) f5neg).re < 0 := by
      rw [he5n, Complex.ofReal_re]
      exact sub_neg.mpr psi_five_bounds.2
    have h7p : 0 < (aeval (zeta 7) f7pos).re := by
      rw [he7p, Complex.ofReal_re]
      exact sub_pos.mpr psi_seven_lower
    have hi5p := (isolated_sign exP5 (realCyclotomicPoly f5pos) 0 1 (psi 5) hP5 isolating_five).1
    have hi5n := (isolated_sign exP5 (realCyclotomicPoly f5neg) 0 1 (psi 5) hP5 isolating_five).2.1
    have hi7p := (isolated_sign exP7 (realCyclotomicPoly f7pos) 1 2 (psi 7) hP7 isolating_seven).1
    rw [cyclotomic_re] at h5p h5n h7p
    exact ⟨isolating_five, by rw [he5p, Complex.ofReal_im], hi5p.mp h5p,
      (cyclotomic_re 5 f5pos).symm ▸ h5p,
      by rw [he5n, Complex.ofReal_im], hi5n.mp h5n, (cyclotomic_re 5 f5neg).symm ▸ h5n,
      isolating_seven, by rw [he7p, Complex.ofReal_im], hi7p.mp h7p,
      (cyclotomic_re 7 f7pos).symm ▸ h7p⟩

end
