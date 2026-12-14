/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by @flash631, statement commit 4a7bbb793d1277a6715e92fa96b9826b64e39b20, based on the MathOverflow question by Anton Petrunin (https://mathoverflow.net/questions/332061/finding-a-plane-numerically).
Proof adapted from Michael Siebert (@xor2k), lefttosolve2/open-math-agents PR #182636.
Source: https://github.com/xor2k/open-math-agents/blob/ff9daa29dacc3a56fd6a80b1298827d63b57fe9c/proofs/mo-332061.lean
Source commit: ff9daa29dacc3a56fd6a80b1298827d63b57fe9c
Changes: added attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_mo_332061
import Mathlib

/-!
The recovery program compares squared residuals from the first four `x` readings
and one further row whose index ranges over the sample. Its candidates use
injective four-entry selections from the `y` and `z` lists. A product of
nonzero polynomials excludes false coplanar selections and false row matches.
Strict q31 inequalities persist under small perturbations, and the plane
coefficients depend continuously on the selected readings.
-/

namespace OMA.Mo332061

open OMA.S_mo_332061
open MvPolynomial
open scoped BigOperators

noncomputable section

private abbrev q0 (n : ℕ) := Fin 4 ↪ Fin n

private def q1 {R : Type*} [Ring R] (x y : Fin 4 → R) : R :=
  (x 1 - x 0) * (y 2 - y 0) - (x 2 - x 0) * (y 1 - y 0)

private def q2 {R : Type*} [CommRing R] (x y z : Fin 4 → R) : R :=
  (z 3 - z 0) * q1 x y - (x 3 - x 0) * q1 z y - (y 3 - y 0) * q1 x z

private def q3 {ι : Type*} [DecidableEq ι] (i : ι) (j : ι) : ℝ :=
  if j = i then 1 else 0

private lemma q4 {n : ℕ} (e : q0 n) (i : Fin 4) :
    q3 (e i) ∘ e = q3 i := by
  funext k
  simp [q3, e.injective.eq_iff]

private lemma q5 (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    q2 (q3 i) (q3 j) (q3 k) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [q2, q1, q3, Fin.ext_iff] at *

private lemma q6 (x y z : Fin 4 → ℝ) :
    q2 x y (z + x) = q2 x y z := by
  simp only [q2, q1, Pi.add_apply]
  ring

private lemma q7 (x y z : Fin 4 → ℝ) : q2 x y z = -q2 y x z := by
  unfold q2 q1
  ring

private lemma q8 {n : ℕ} (e f g : q0 n) (h : e ≠ f) :
    ∃ x y : Fin n → ℝ, q2 (x ∘ e) (y ∘ g) (x ∘ f) ≠ 0 := by
  classical
  by_cases hm : ∃ i j : Fin 4, i ≠ j ∧ f i = e j
  · obtain ⟨i, j, hij, heq⟩ := hm
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
      clear heq hij
      revert i j
      decide
    refine ⟨q3 (e j), q3 (g k), ?_⟩
    rw [q4, q4, ← heq, q4]
    exact q5 _ _ _ (Ne.symm hkj) (Ne.symm hij) hki
  · push Not at hm
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ e i := by
      by_contra! hh
      exact h (Function.Embedding.ext fun i => (hh i).symm)
    have hne (j : Fin 4) : f i ≠ e j := fun hj => hi ((not_ne_iff.mp (fun h => hm i j h hj)) ▸ hj)
    obtain ⟨j, k, hji, hki, hjk⟩ : ∃ j k : Fin 4, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
      clear hi hne
      revert i
      decide
    let x := q3 (e j) + q3 (f i)
    have hx : x ∘ e = q3 j := by
      funext l
      simp [x, q3, e.injective.eq_iff, Ne.symm (hne l)]
    have hxe : q3 (e j) ∘ f = if f j = e j then q3 j else 0 := by
      split_ifs with hj
      · rw [← hj, q4]
      · funext l
        have hl : f l ≠ e j := by
          intro heq
          exact hj ((not_ne_iff.mp (fun hh => hm l j hh heq)) ▸ heq)
        simp [q3, hl]
    have hxf : x ∘ f = q3 i + if f j = e j then q3 j else 0 := by
      change (q3 (e j) ∘ f) + (q3 (f i) ∘ f) = _
      rw [hxe, q4, add_comm]
    refine ⟨x, q3 (g k), ?_⟩
    rw [hx, hxf, q4]
    split_ifs <;> simp only [add_zero, q6] <;> exact q5 _ _ _ hjk hji hki

private def q9 {n : ℕ} (i : Fin n) : MvPolynomial (Parameter n) ℝ := X (.inr (.inl i))
private def q10 {n : ℕ} (i : Fin n) : MvPolynomial (Parameter n) ℝ := X (.inr (.inr i))
private def q11 {n : ℕ} (i : Fin n) : MvPolynomial (Parameter n) ℝ :=
  X (.inl 0) * q9 i + X (.inl 1) * q10 i + X (.inl 2)

private def q12 {n : ℕ} (a b : ℝ) (x y : Fin n → ℝ) : Parameter n → ℝ :=
  Sum.elim ![a, b, 0] (Sum.elim x y)

private lemma q13 {n : ℕ} (e f g : q0 n) (h : e ≠ g ∨ f ≠ g) :
    q2 (q9 ∘ e) (q10 ∘ f) (q11 ∘ g) ≠ 0 := by
  rintro hzero
  rcases h with h | h
  · obtain ⟨x, y, hxy⟩ := q8 e g f h
    apply hxy
    simpa [q2, q1, q11, q9, q10, q12, Function.comp_def] using
      congrArg (eval (q12 1 0 x y)) hzero
  · obtain ⟨y, x, hxy⟩ := q8 f g e h
    have he := congrArg (eval (q12 0 1 x y)) hzero
    have hz : q2 (x ∘ e) (y ∘ f) (y ∘ g) = 0 := by
      simpa [q2, q1, q11, q9, q10, q12, Function.comp_def] using he
    rw [q7, neg_eq_zero] at hz
    exact hxy hz

private lemma q14 {n : ℕ} (e f : q0 n) : q1 (q9 ∘ e) (q10 ∘ f) ≠ 0 := by
  intro h
  have he := congrArg (eval (q12 0 0 (q3 (e 1)) (q3 (f 2)))) h
  norm_num [q1, q9, q10, q12, Function.comp_def, q3, e.injective.eq_iff,
    f.injective.eq_iff, Fin.ext_iff] at he

private def q15 {n : ℕ} (i j k : Fin n) : MvPolynomial (Parameter n) ℝ :=
  X (.inl 0) * q9 i + X (.inl 1) * q10 j + X (.inl 2) - q11 k

private lemma q16 {n : ℕ} (i j k : Fin n) (h : i ≠ k ∨ j ≠ k) : q15 i j k ≠ 0 := by
  intro hz
  rcases h with h | h
  · have he := congrArg (eval (q12 1 0 (q3 i) 0)) hz
    norm_num [q15, q11, q9, q10, q12, q3, Ne.symm h] at he
  · have he := congrArg (eval (q12 0 1 0 (q3 j))) hz
    norm_num [q15, q11, q9, q10, q12, q3, Ne.symm h] at he


private def q17 {n : ℕ} (p : Parameter n → ℝ) (i : Fin n) : ℝ := p (.inr (.inl i))
private def q18 {n : ℕ} (p : Parameter n → ℝ) (i : Fin n) : ℝ := p (.inr (.inr i))
private def q19 {n : ℕ} (p : Parameter n → ℝ) (i : Fin n) : ℝ :=
  (generatingPlane p).height (q17 p i) (q18 p i)

private def q20 {n : ℕ} (p : Parameter n → ℝ) : Prop :=
  (∀ e f : q0 n, q1 (q17 p ∘ e) (q18 p ∘ f) ≠ 0) ∧
  (∀ e f g : q0 n, e ≠ g ∨ f ≠ g → q2 (q17 p ∘ e) (q18 p ∘ f) (q19 p ∘ g) ≠ 0) ∧
  (∀ i j k, i ≠ k ∨ j ≠ k → (generatingPlane p).height (q17 p i) (q18 p j) ≠ q19 p k)

private theorem q21 (n : ℕ) :
    ∃ E : MvPolynomial (Parameter n) ℝ, E ≠ 0 ∧ ∀ p, eval p E ≠ 0 → q20 p := by
  classical
  let D := fun ef : q0 n × q0 n => q1 (q9 ∘ ef.1) (q10 ∘ ef.2)
  let V := fun efg : q0 n × q0 n × q0 n =>
    if efg.1 ≠ efg.2.2 ∨ efg.2.1 ≠ efg.2.2 then
      q2 (q9 ∘ efg.1) (q10 ∘ efg.2.1) (q11 ∘ efg.2.2) else 1
  let R := fun ijk : Fin n × Fin n × Fin n =>
    if ijk.1 ≠ ijk.2.2 ∨ ijk.2.1 ≠ ijk.2.2 then q15 ijk.1 ijk.2.1 ijk.2.2 else 1
  refine ⟨(∏ u, D u) * (∏ u, V u) * (∏ u, R u), ?_, ?_⟩
  · apply mul_ne_zero (mul_ne_zero ?_ ?_) <;> apply Finset.prod_ne_zero_iff.mpr
    · intro u _
      unfold R
      split_ifs with h
      · exact q16 _ _ _ h
      · exact one_ne_zero
    · intro u _
      exact q14 _ _
    · intro u _
      unfold V
      split_ifs with h
      · exact q13 _ _ _ h
      · exact one_ne_zero
  · intro p hp
    simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, true_implies] at hp
    refine ⟨?_, ?_, ?_⟩
    · intro e f
      simpa [D, q1, q17, q18, q9, q10, Function.comp_def] using hp.1.1 (e, f)
    · intro e f g h
      simpa [V, h, q2, q1, q9, q10, q11, q17, q18, q19,
        generatingPlane, Plane.height, Function.comp_def] using hp.1.2 (e, f, g)
    · intro i j k h
      simpa [R, h, q15, q11, q9, q10, q17, q18, q19, generatingPlane, Plane.height,
        sub_ne_zero] using hp.2 (i, j, k)

private def q22 (x y z : Fin 4 → ℝ) : Plane ℝ :=
  let a := q1 z y / q1 x y
  let b := q1 x z / q1 x y
  ⟨a, b, z 0 - a * x 0 - b * y 0⟩

private lemma q23 (x y z : Fin 4 → ℝ) (p : Plane ℝ) (hd : q1 x y ≠ 0)
    (hz : ∀ i, z i = p.height (x i) (y i)) : q22 x y z = p := by
  have ha : q1 z y / q1 x y = p.a := by
    apply (div_eq_iff hd).2
    simp only [q1, hz, Plane.height]
    ring
  have hb : q1 x z / q1 x y = p.b := by
    apply (div_eq_iff hd).2
    simp only [q1, hz, Plane.height]
    ring
  cases p with
  | mk a b c =>
    unfold q22
    dsimp at ha hb ⊢
    rw [ha, hb, hz 0]
    congr 1
    unfold Plane.height
    ring

private lemma q24 (x y z : Fin 4 → ℝ) (p : Plane ℝ)
    (hz : ∀ i, z i = p.height (x i) (y i)) : q2 x y z = 0 := by
  simp only [q2, q1, hz, Plane.height]
  ring

private lemma q25 (x y z : Fin 4 → ℝ) {u v w d : ℝ} (hd : q1 x y ≠ 0)
    (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) (he : ∀ i, u * x i + v * y i + w * z i = d) :
    w ≠ 0 := by
  intro hw
  have hu : u * q1 x y = 0 := by
    unfold q1
    linear_combination (y 2 - y 0) * (he 1 - he 0) - (y 1 - y 0) * (he 2 - he 0) +
      ((y 1 - y 0) * (z 2 - z 0) - (y 2 - y 0) * (z 1 - z 0)) * hw
  have hv : v * q1 x y = 0 := by
    unfold q1
    linear_combination (x 1 - x 0) * (he 2 - he 0) - (x 2 - x 0) * (he 1 - he 0) +
      ((x 2 - x 0) * (z 1 - z 0) - (x 1 - x 0) * (z 2 - z 0)) * hw
  simp [hw, (mul_eq_zero.mp hu).resolve_right hd, (mul_eq_zero.mp hv).resolve_right hd] at hn

private lemma q26 {u v w d x y z : ℝ} (hw : w ≠ 0)
    (he : u * x + v * y + w * z = d) :
    z = (⟨-u / w, -v / w, d / w⟩ : Plane ℝ).height x y := by
  unfold Plane.height
  dsimp
  field_simp [hw]
  linarith

private def first {n : ℕ} (hn : 4 ≤ n) : q0 n := Fin.castLEEmb hn

private lemma q28 {n : ℕ} (hn : 4 ≤ n) {p : Parameter n → ℝ} (hp : q20 p)
    (ox oy oz qy qz : Equiv.Perm (Fin n)) (u v w d : ℝ)
    (hnorm : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (he : ∀ i, u * (cleanData p ox oy oz).x i + v * (cleanData p ox oy oz).y (qy i) +
      w * (cleanData p ox oy oz).z (qz i) = d) :
    qy = ox.symm.trans oy ∧ qz = ox.symm.trans oz ∧ w ≠ 0 ∧
      (⟨-u / w, -v / w, d / w⟩ : Plane ℝ) = generatingPlane p := by
  let e := (first hn).trans ox.symm.toEmbedding
  let f := (first hn).trans (qy.trans oy.symm).toEmbedding
  let g := (first hn).trans (qz.trans oz.symm).toEmbedding
  have hall (i : Fin n) : u * q17 p (ox.symm i) + v * q18 p (oy.symm (qy i)) +
      w * q19 p (oz.symm (qz i)) = d := he i
  have h4 : ∀ i : Fin 4,
      u * (q17 p ∘ e) i + v * (q18 p ∘ f) i + w * (q19 p ∘ g) i = d :=
    fun i => hall (first hn i)
  have hw := q25 _ _ _ (hp.1 e f) hnorm h4
  let other : Plane ℝ := ⟨-u / w, -v / w, d / w⟩
  have hh (i : Fin n) : q19 p (oz.symm (qz i)) =
      other.height (q17 p (ox.symm i)) (q18 p (oy.symm (qy i))) :=
    q26 hw (hall i)
  have hh4 : ∀ i, (q19 p ∘ g) i = other.height ((q17 p ∘ e) i) ((q18 p ∘ f) i) :=
    fun i => hh (first hn i)
  have heg : e = g ∧ f = g := by
    by_contra! h
    exact hp.2.1 e f g (or_iff_not_imp_left.mpr (fun hn => h (not_ne_iff.mp hn))) (q24 _ _ _ _ hh4)
  have hplane : other = generatingPlane p := by
    have ho := q23 _ _ _ other (hp.1 e f) hh4
    rw [heg.1, heg.2] at ho
    exact ho.symm.trans (q23 _ _ _ (generatingPlane p) (hp.1 g g) (fun _ => rfl))
  have hmatch (i : Fin n) : ox.symm i = oz.symm (qz i) ∧ oy.symm (qy i) = oz.symm (qz i) := by
    by_contra! h
    exact hp.2.2 _ _ _ (or_iff_not_imp_left.mpr (fun hn => h (not_ne_iff.mp hn))) (hplane ▸ (hh i).symm)
  refine ⟨?_, ?_, hw, hplane⟩
  · apply Equiv.ext
    intro i
    apply oy.symm.injective
    exact ((hmatch i).2.trans (hmatch i).1.symm).trans (oy.symm_apply_apply _).symm
  · apply Equiv.ext
    intro i
    apply oz.symm.injective
    exact ((hmatch i).1.symm).trans (oz.symm_apply_apply _).symm


private def q29 {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n) (e f : q0 n) : Plane ℝ :=
  q22 (d.x ∘ first hn) (d.y ∘ e) (d.z ∘ f)

private def q30 (x y z : Fin 4 → ℝ) (u v w : ℝ) : ℝ :=
  (w - z 0) * q1 x y - (u - x 0) * q1 z y - (v - y 0) * q1 x z

private def q31 {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n) (e f : q0 n) (i j k : Fin n) : ℝ :=
  let x := d.x ∘ first hn
  let y := d.y ∘ e
  let z := d.z ∘ f
  q2 x y z ^ 2 + q30 x y z (d.x i) (d.y j) (d.z k) ^ 2

private def q32 {n : ℕ} (hn : 4 ≤ n) (p : Equiv.Perm (Fin n)) : q0 n :=
  (first hn).trans p.toEmbedding

private def q33 {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n) (q r : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : Fin n) (e f : q0 n) (j k : Fin n),
    (e, f, j, k) ≠ (q32 hn q, q32 hn r, q i, r i) →
    q31 d hn (q32 hn q) (q32 hn r) i (q i) (r i) < q31 d hn e f i j k

private lemma q34 (x y z : Fin 4 → ℝ) (u v w : ℝ) (hd : q1 x y ≠ 0) :
    q30 x y z u v w = (w - (q22 x y z).height u v) * q1 x y := by
  unfold q30 q22 Plane.height
  dsimp
  field_simp
  ring

private lemma q35 {n : ℕ} (hn : 4 ≤ n) {p : Parameter n → ℝ} (hp : q20 p)
    (ox oy oz : Equiv.Perm (Fin n)) :
    let d := cleanData p ox oy oz
    let q := ox.symm.trans oy
    let r := ox.symm.trans oz
    q1 (d.x ∘ first hn) (d.y ∘ q32 hn q) ≠ 0 ∧
    q29 d hn (q32 hn q) (q32 hn r) = generatingPlane p ∧ q33 d hn q r := by
  dsimp only
  let d := cleanData p ox oy oz
  let q := ox.symm.trans oy
  let r := ox.symm.trans oz
  let e₀ := q32 hn q
  let f₀ := q32 hn r
  let x := d.x ∘ first hn
  let y := d.y ∘ e₀
  let z := d.z ∘ f₀
  have hy (i : Fin n) : d.y (q i) = q18 p (ox.symm i) := by
    change q18 p (oy.symm (oy (ox.symm i))) = _
    rw [oy.symm_apply_apply]
  have hz (i : Fin n) : d.z (r i) = q19 p (ox.symm i) := by
    change q19 p (oz.symm (oz (ox.symm i))) = _
    rw [oz.symm_apply_apply]
  have hrow (i : Fin n) : d.z (r i) = (generatingPlane p).height (d.x i) (d.y (q i)) := by
    rw [hy, hz]
    rfl
  have hd : q1 x y ≠ 0 := by
    let e := (first hn).trans ox.symm.toEmbedding
    have hxy : y = q18 p ∘ e := funext fun i => hy (first hn i)
    rw [hxy]
    exact hp.1 e e
  have hz4 (i : Fin 4) : z i = (generatingPlane p).height (x i) (y i) := hrow (first hn i)
  have hfit : q22 x y z = generatingPlane p := q23 _ _ _ _ hd hz4
  have hv := q24 _ _ _ _ hz4
  refine ⟨hd, hfit, ?_⟩
  intro i e f j k hne
  have hzero : q31 d hn e₀ f₀ i (q i) (r i) = 0 := by
    change q2 x y z ^ 2 + q30 x y z (d.x i) (d.y (q i)) (d.z (r i)) ^ 2 = 0
    rw [q34 _ _ _ _ _ _ hd, hv, hfit, ← hrow i]
    simp
  rw [hzero]
  by_cases h : e = e₀ ∧ f = f₀
  · obtain ⟨rfl, rfl⟩ := h
    have hh : ox.symm i ≠ oz.symm k ∨ oy.symm j ≠ oz.symm k := by
      by_contra! h
      obtain ⟨h₁, h₂⟩ := h
      apply hne
      have hj : j = q i := by
        apply oy.symm.injective
        simpa [q] using h₂.trans h₁.symm
      have hk : k = r i := by
        apply oz.symm.injective
        simpa [r] using h₁.symm
      simp [hj, hk, e₀, f₀, q, r]
    have hr : d.z k ≠ (generatingPlane p).height (d.x i) (d.y j) := (hp.2.2 _ _ _ hh).symm
    change 0 < q2 x y z ^ 2 + q30 x y z (d.x i) (d.y j) (d.z k) ^ 2
    rw [q34 _ _ _ _ _ _ hd, hfit, hv]
    simpa using sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hr) hd)
  · let e' := (first hn).trans ox.symm.toEmbedding
    let f' := e.trans oy.symm.toEmbedding
    let g' := f.trans oz.symm.toEmbedding
    have h' : e' ≠ g' ∨ f' ≠ g' := by
      by_contra! h'
      obtain ⟨h₁, h₂⟩ := h'
      apply h
      constructor <;> apply Function.Embedding.ext <;> intro l
      · apply oy.symm.injective
        simpa [e', f', e₀, q32, q] using DFunLike.congr_fun (h₂.trans h₁.symm) l
      · apply oz.symm.injective
        simpa [e', g', f₀, q32, r] using DFunLike.congr_fun h₁.symm l
    have hvol : q2 x (d.y ∘ e) (d.z ∘ f) ≠ 0 := hp.2.1 e' f' g' h'
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hvol) (sq_nonneg _)

private abbrev q36 (n : ℕ) := Fin n → ℝ × (ℝ × ℝ)

private def q37 {n : ℕ} (d : Coordinates ℝ n) : q36 n := fun i => ⟨d.x i, d.y i, d.z i⟩
private def q38 {n : ℕ} (d : q36 n) : Coordinates ℝ n :=
  ⟨fun i => (d i).1, fun i => (d i).2.1, fun i => (d i).2.2⟩

private lemma q39 {n : ℕ} (hn : 4 ≤ n) (e f : q0 n) (i j k : Fin n) :
    Continuous (fun d : q36 n => q31 (q38 d) hn e f i j k) := by
  simp only [q31, q2, q30, q1, q38, Function.comp_apply]
  fun_prop

private lemma q40 {n : ℕ} (hn : 4 ≤ n) (d : Coordinates ℝ n) (q r : Equiv.Perm (Fin n))
    (hd : q1 (d.x ∘ first hn) (d.y ∘ q32 hn q) ≠ 0) (hw : q33 d hn q r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ d', readingsWithin d' d η → q33 d' hn q r ∧
      coefficientsWithin (q29 d' hn (q32 hn q) (q32 hn r))
        (q29 d hn (q32 hn q) (q32 hn r)) ε := by
  classical
  let e := q32 hn q
  let f := q32 hn r
  let fit' := fun d' : q36 n => q29 (q38 d') hn e f
  let den := fun d' : q36 n => q1 ((q38 d').x ∘ first hn) ((q38 d').y ∘ e)
  let numa := fun d' : q36 n => q1 ((q38 d').z ∘ f) ((q38 d').y ∘ e)
  let numb := fun d' : q36 n => q1 ((q38 d').x ∘ first hn) ((q38 d').z ∘ f)
  have hden : ContinuousAt den (q37 d) := by
    simp only [den, q1, q38, Function.comp_apply]
    fun_prop
  have hna : ContinuousAt numa (q37 d) := by
    simp only [numa, q1, q38, Function.comp_apply]
    fun_prop
  have hnb : ContinuousAt numb (q37 d) := by
    simp only [numb, q1, q38, Function.comp_apply]
    fun_prop
  have ha : ContinuousAt (fun d' => (fit' d').a) (q37 d) := hna.div hden hd
  have hb : ContinuousAt (fun d' => (fit' d').b) (q37 d) := hnb.div hden hd
  have hx : ContinuousAt (fun d' : q36 n => (d' (first hn 0)).1) (q37 d) :=
    (show Continuous _ by fun_prop).continuousAt
  have hy : ContinuousAt (fun d' : q36 n => (d' (e 0)).2.1) (q37 d) :=
    (show Continuous _ by fun_prop).continuousAt
  have hz : ContinuousAt (fun d' : q36 n => (d' (f 0)).2.2) (q37 d) :=
    (show Continuous _ by fun_prop).continuousAt
  have hc : ContinuousAt (fun d' => (fit' d').c) (q37 d) :=
    (hz.sub (ha.mul hx)).sub (hb.mul hy)
  have hnear (g : q36 n → ℝ) (hg : ContinuousAt g (q37 d)) :
      ∀ᶠ d' in nhds (q37 d), |g d' - g (q37 d)| < ε := by
    exact (hg.sub continuousAt_const).abs.eventually_lt continuousAt_const (by simpa using hε)
  have hwin : ∀ᶠ d' in nhds (q37 d), q33 (q38 d') hn q r := by
    unfold q33
    simp only [Filter.eventually_all]
    intro i e' f' j k h
    exact (q39 hn e f i (q i) (r i)).continuousAt.eventually_lt
      (q39 hn e' f' i j k).continuousAt (hw i e' f' j k h)
  have hev := hwin.and ((hnear _ ha).and ((hnear _ hb).and (hnear _ hc)))
  obtain ⟨η, hη, hup⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨η, hη, ?_⟩
  intro d' herr
  apply hup (q37 d')
  rw [Metric.mem_ball, dist_pi_lt_iff hη]
  intro i
  simpa [q37, Prod.dist_eq, Real.dist_eq, max_lt_iff] using herr i

end
end OMA.Mo332061

namespace OMA.Mo332061

open OMA.S_mo_332061

noncomputable section


private structure Work where
  h : ℤ
  a : ℝ
  t : ℤ → ℝ

private def Work.atPC (s : Work) (pc : ℕ) : State ℝ := ⟨pc, s.h, s.a, s.t⟩

private inductive Atom where
  | left | right | load | store | zero | one | add | sub | mul | div

private def Atom.instr : Atom → Instruction
  | .left => .left | .right => .right | .load => .load | .store => .store
  | .zero => .zero | .one => .one | .add => .add | .sub => .sub | .mul => .mul | .div => .div

private def Atom.do (a : Atom) (s : Work) : Work :=
  match a with
  | .left => {s with h := s.h - 1}
  | .right => {s with h := s.h + 1}
  | .load => {s with a := s.t s.h}
  | .store => {s with t := Function.update s.t s.h s.a}
  | .zero => {s with a := 0}
  | .one => {s with a := 1}
  | .add => {s with a := s.a + s.t s.h}
  | .sub => {s with a := s.a - s.t s.h}
  | .mul => {s with a := s.a * s.t s.h}
  | .div => {s with a := s.a / s.t s.h}

private inductive Test where
  | zero | lt

private def Test.holds (t : Test) (s : Work) : Prop :=
  match t with | .zero => s.t s.h = 0 | .lt => s.a < s.t s.h

private instance (q : Test) (s : Work) : Decidable (q.holds s) := by
  cases q <;> unfold Test.holds <;> infer_instance

private def Test.instr (t : Test) (k : ℕ) : Instruction :=
  match t with | .zero => .branchZero k | .lt => .branchLt k

private inductive Code where
  | straight (a : List Atom)
  | seq (a b : Code)
  | choose (t : Test) (yes no : Code)
  | loop (t : Test) (body : Code)

private def Code.size : Code → ℕ
  | .straight a => a.length
  | .seq a b => a.size + b.size
  | .choose _ y n => 1 + n.size + 1 + y.size
  | .loop _ b => 2 + b.size + 1

private def Code.emit : Code → ℕ → List Instruction
  | .straight a, _ => a.map Atom.instr
  | .seq a b, k => a.emit k ++ b.emit (k + a.size)
  | .choose t y n, k =>
    [t.instr (k + 1 + n.size + 1)] ++ n.emit (k + 1) ++
      [.jump (k + (1 + n.size + 1 + y.size))] ++ y.emit (k + 1 + n.size + 1)
  | .loop t b, k => [t.instr (k + 2), .jump (k + (2 + b.size + 1))] ++ b.emit (k + 2) ++ [.jump k]

@[simp] private theorem Code.emit_length (c : Code) (k : ℕ) : (c.emit k).length = c.size := by
  induction c generalizing k with
  | straight => simp [emit, size]
  | seq a b ha hb => simp [emit, size, ha, hb]
  | choose t y n hy hn =>
    simp [emit, size, hy, hn]
    omega
  | loop t b hb =>
    simp [emit, size, hb]
    omega

private def q41 (a : List Atom) (s : Work) : Work :=
  Classical.choose (show ∃ r : Work, r = a.foldl (fun t i => i.do t) s from ⟨_, rfl⟩)

private lemma q42 (a : List Atom) (s : Work) : q41 a s = a.foldl (fun t i => i.do t) s :=
  Classical.choose_spec (show ∃ r : Work, r = a.foldl (fun t i => i.do t) s from ⟨_, rfl⟩)

private inductive Exec : Code → Work → Work → ℕ → Prop where
  | straight (a : List Atom) (s : Work) : Exec (.straight a) s (q41 a s) a.length
  | seq {a b s m t k l} : Exec a s m k → Exec b m t l → Exec (.seq a b) s t (k + l)
  | yes {q y n s t k} : q.holds s → Exec y s t k → Exec (.choose q y n) s t (1 + k)
  | no {q y n s t k} : ¬q.holds s → Exec n s t k → Exec (.choose q y n) s t (1 + k + 1)
  | done {q b s} : ¬q.holds s → Exec (.loop q b) s s 2
  | more {q b s m t k l} : q.holds s → Exec b s m k → Exec (.loop q b) m t l →
      Exec (.loop q b) s t (1 + k + 1 + l)

private def q43 (p : Program) (k : ℕ) (l : List Instruction) : Prop :=
  ∀ i a, l[i]? = some a → p[k + i]? = some a

private lemma q43.left {p : Program} {k : ℕ} {a b : List Instruction}
    (h : q43 p k (a ++ b)) : q43 p k a := by
  intro i x hx
  apply h i x
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).choose]

private lemma q43.right {p : Program} {k : ℕ} {a b : List Instruction}
    (h : q43 p k (a ++ b)) : q43 p (k + a.length) b := by
  intro i x hx
  have h' := h (a.length + i) x
  rw [List.getElem?_append_right (by omega : a.length ≤ a.length + i)] at h'
  simpa [Nat.add_assoc] using h' (by simpa using hx)

private lemma q43.first {p : Program} {k : ℕ} {a : Instruction} {l : List Instruction}
    (h : q43 p k (a :: l)) : p[k]? = some a := by
  simpa using h 0 a rfl

private lemma q43.tail {p : Program} {k : ℕ} {a : Instruction} {l : List Instruction}
    (h : q43 p k (a :: l)) : q43 p (k + 1) l := by
  simpa using h.right (a := [a])

private lemma q44 (a : Atom) (s : Work) (p : Program) (pc f : ℕ)
    (h : p[pc]? = some a.instr) :
    run p (f + 1) (s.atPC pc) = run p f ((a.do s).atPC (pc + 1)) := by
  rw [run.eq_2]
  erw [h]
  cases a <;> try rfl
  change run p f ⟨pc + 1, s.h, s.a, fun i => if i = s.h then s.a else s.t i⟩ = _
  simp only [Atom.do, Work.atPC]
  congr 1
  congr 1
  funext i
  rw [Function.update_apply]

private lemma q45 (s : Work) (p : Program) (pc dest f : ℕ)
    (h : p[pc]? = some (.jump dest)) :
    run p (f + 1) (s.atPC pc) = run p f (s.atPC dest) := by
  rw [run.eq_2]
  erw [h]
  rfl

private lemma q46 (q : Test) (s : Work) (p : Program) (pc dest f : ℕ)
    (h : p[pc]? = some (q.instr dest)) :
    run p (f + 1) (s.atPC pc) = run p f (s.atPC (if q.holds s then dest else pc + 1)) := by
  classical
  rw [run.eq_2]
  erw [h]
  cases q <;> change run p f (if _ then _ else _) = _ <;>
    dsimp only [Work.atPC, Test.holds] <;> split_ifs <;> simp_all [not_lt.mpr]

private lemma q47 (a : List Atom) (s : Work) (p : Program) (pc f : ℕ)
    (h : q43 p pc (a.map Atom.instr)) :
    run p (a.length + f) (s.atPC pc) = run p f ((q41 a s).atPC (pc + a.length)) := by
  induction a generalizing s pc with
  | nil => simp [q42]
  | cons a l ih =>
    have hp : q43 p pc (a.instr :: l.map Atom.instr) := h
    have hl := ih (a.do s) (pc + 1) hp.tail
    have hf := q44 a s p pc (l.length + f) hp.first
    simpa [q42, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hf.trans hl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma Exec.sound {c : Code} {s t : Work} {k : ℕ} (e : Exec c s t k)
    (p : Program) (pc f : ℕ) (h : q43 p pc (c.emit pc)) :
    run p (k + f) (s.atPC pc) = run p f (t.atPC (pc + c.size)) := by
  induction e generalizing pc f with
  | straight a s => exact q47 a s p pc f h
  | @seq a b s m t k l ea eb ia ib =>
    have hp : q43 p pc (a.emit pc ++ b.emit (pc + a.size)) := h
    have hq : q43 p (pc + a.size) (b.emit (pc + a.size)) := by simpa using hp.right
    rw [Nat.add_assoc, ia pc (l + f) hp.left, ib (pc + a.size) f hq]
    simp [Code.size, Nat.add_assoc]
  | @yes q y n s t k hq ey iy =>
    have hp : q43 p pc ([q.instr (pc + 1 + n.size + 1)] ++ n.emit (pc + 1) ++
        [.jump (pc + (1 + n.size + 1 + y.size))] ++ y.emit (pc + 1 + n.size + 1)) := h
    have hy : q43 p (pc + 1 + n.size + 1) (y.emit (pc + 1 + n.size + 1)) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hp.right
    have hi := q46 q s p pc (pc + 1 + n.size + 1) (k + f) (by exact hp 0 _ rfl)
    rw [if_pos hq] at hi
    rw [show 1 + k + f = k + f + 1 by omega, hi, iy _ _ hy]
    rw [show pc + 1 + n.size + 1 + y.size = pc + (Code.choose q y n).size by simp [Code.size]; omega]
  | @no q y n s t k hq en inn =>
    have hp : q43 p pc ([q.instr (pc + 1 + n.size + 1)] ++ n.emit (pc + 1) ++
        [.jump (pc + (1 + n.size + 1 + y.size))] ++ y.emit (pc + 1 + n.size + 1)) := h
    have hn' := hp.left.left
    have hn : q43 p (pc + 1) (n.emit (pc + 1)) := by simpa using hn'.right
    have hj : p[pc + 1 + n.size]? = some (.jump (pc + (1 + n.size + 1 + y.size))) := by
      have hh := hp.left.right.first
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
    have hi := q46 q s p pc (pc + 1 + n.size + 1) (k + (f + 1)) (by exact hp 0 _ rfl)
    rw [if_neg hq] at hi
    rw [show 1 + k + 1 + f = k + (f + 1) + 1 by omega, hi, inn _ _ hn, q45 t p _ _ f hj]
    rfl
  | @done q b s hq =>
    have hj : p[pc + 1]? = some (.jump (pc + (2 + b.size + 1))) := h 1 _ rfl
    have hi := q46 q s p pc (pc + 2) (f + 1) (by exact h 0 _ rfl)
    rw [if_neg hq] at hi
    rw [show 2 + f = f + 1 + 1 by omega, hi, q45 s p _ _ f hj]
    rfl
  | @more q b s m t k l hq eb el ib il =>
    have hp : q43 p pc ([q.instr (pc + 2), .jump (pc + (2 + b.size + 1))] ++
        b.emit (pc + 2) ++ [.jump pc]) := h
    have hb : q43 p (pc + 2) (b.emit (pc + 2)) := by simpa using hp.left.right
    have hj : p[pc + 2 + b.size]? = some (.jump pc) := by
      have hh := hp.right.first
      rw [show pc + 2 + b.size = pc + (([q.instr (pc + 2), .jump (pc + (2 + b.size + 1))] ++
        b.emit (pc + 2)).length) by simp; omega]
      exact hh
    have hi := q46 q s p pc (pc + 2) (k + ((l + f) + 1)) (by exact h 0 _ rfl)
    rw [if_pos hq] at hi
    rw [show 1 + k + 1 + l + f = k + ((l + f) + 1) + 1 by omega, hi, ib _ _ hb,
      q45 m p _ _ _ hj, il pc f h]

private def Code.program (c : Code) : Program := (c.emit 0 ++ [Instruction.halt]).toArray

private lemma Exec.program {c : Code} {s t : Work} {k : ℕ} (e : Exec c s t k) {q211 : ℕ}
    (hk : k < q211) : run c.program q211 (s.atPC 0) = some t.t := by
  have hp : q43 c.program 0 (c.emit 0 ++ [.halt]) := by
    intro i a ha
    simpa [Code.program] using ha
  have hhalt : c.program[c.size]? = some .halt := by simpa using hp.right.first
  obtain ⟨f, hf⟩ : ∃ f, q211 = k + (f + 1) := ⟨q211 - k - 1, by omega⟩
  rw [hf, e.sound _ _ _ hp.left, run.eq_2]
  simp [Work.atPC, hhalt]


private lemma q48 (a b : List Atom) (s : Work) :
    q41 (a ++ b) s = q41 b (q41 a s) := by simp [q42, List.foldl_append]

@[simp] private lemma walk_single (a : Atom) (s : Work) : q41 [a] s = a.do s := by simp [q42]

private lemma q49 (a : Atom) (l : List Atom) (s : Work) :
    q41 (a :: l) s = q41 l (a.do s) := by simp [q42]

@[simp] private lemma walk_nil (s : Work) : q41 [] s = s := by simp [q42]

private def q50 (i : ℤ) : List Atom :=
  if 0 ≤ i then List.replicate i.toNat .right else List.replicate (-i).toNat .left

private lemma q51 (n : ℕ) (s : Work) :
    q41 (List.replicate n .right) s = {s with h := s.h + (n : ℤ)} := by
  induction n generalizing s with
  | zero => simp [q42]
  | succ n ih =>
    simp only [List.replicate_succ, q49, ih, Atom.do, Int.natCast_succ]
    congr 1
    omega

private lemma q52 (n : ℕ) (s : Work) :
    q41 (List.replicate n .left) s = {s with h := s.h - (n : ℤ)} := by
  induction n generalizing s with
  | zero => simp [q42]
  | succ n ih =>
    simp only [List.replicate_succ, q49, ih, Atom.do, Int.natCast_succ]
    congr 1
    omega

@[simp] private lemma walk_mv (i : ℤ) (s : Work) :
    q41 (q50 i) s = {s with h := s.h + i} := by
  unfold q50
  split_ifs with hi
  · simp [q51, Int.toNat_of_nonneg hi]
  · simp [q52, Int.toNat_of_nonneg (by omega : 0 ≤ -i), sub_eq_add_neg]

private def q53 (i : ℤ) (a : Atom) : List Atom := q50 i ++ [a] ++ q50 (-i)

private def q54 (i : ℤ) := q53 i Atom.load
private def q55 (i : ℤ) := q53 i Atom.store

@[simp] private lemma walk_rd (i : ℤ) (s : Work) :
    q41 (q54 i) s = {s with a := s.t (s.h + i)} := by
  simp [q54, q53, q48, q49, Atom.do]

@[simp] private lemma walk_wr (i : ℤ) (s : Work) :
    q41 (q55 i) s = {s with t := Function.update s.t (s.h + i) s.a} := by
  simp [q55, q53, q48, q49, Atom.do]

private def q56 (a : Atom) (v w : ℝ) : ℝ :=
  match a with | .add => v + w | .sub => v - w | .mul => v * w | .div => v / w | _ => v

private def q57 (i : ℤ) (a : Atom) : List Atom := q53 i a

private lemma q58 (i : ℤ) (s : Work) (a : Atom)
    (ha : a = .add ∨ a = .sub ∨ a = .mul ∨ a = .div) :
    q41 (q57 i a) s = {s with a := q56 a s.a (s.t (s.h + i))} := by
  rcases ha with rfl | rfl | rfl | rfl <;>
    simp [q57, q53, q48, q49, Atom.do, q56]

@[simp] private lemma walk_add (i : ℤ) (s : Work) :
    q41 (q57 i .add) s = {s with a := s.a + s.t (s.h + i)} :=
  q58 _ _ _ (by simp)

@[simp] private lemma walk_sub (i : ℤ) (s : Work) :
    q41 (q57 i .sub) s = {s with a := s.a - s.t (s.h + i)} :=
  q58 _ _ _ (by simp)

@[simp] private lemma walk_zero (s : Work) : q41 [.zero] s = {s with a := 0} := by rw [walk_single]; rfl
@[simp] private lemma walk_one (s : Work) : q41 [.one] s = {s with a := 1} := by rw [walk_single]; rfl

private def q59 (i : ℤ) : List Atom :=
  let j := i + 1
  q54 i ++ q57 j .add ++ q55 j ++ q57 i .sub ++ q55 i ++
    q54 j ++ q57 i .sub ++ q55 j

private lemma q60 (i : ℤ) (s : Work) :
    q41 (q59 i) s = { s with
      a := s.t (s.h + i)
      t := Function.update (Function.update s.t (s.h + i) (s.t (s.h + (i + 1))))
        (s.h + (i + 1)) (s.t (s.h + i))} := by
  have h : s.h + i ≠ s.h + (i + 1) := by omega
  simp [q59, q48, Function.update_of_ne, h, Function.update_comm h.symm,
    Function.update_idem, add_sub_cancel_left, add_sub_cancel_right]

private def q61 : List Atom := q59 0 ++ q59 (-1) ++ q59 (-2) ++ q59 (-3) ++ q50 1
private def q62 : List Atom := q59 (-4) ++ q59 (-3) ++ q59 (-2) ++ q59 (-1) ++ q50 (-1)

@[simp] private lemma walk_rotR_h (s : Work) : (q41 q61 s).h = s.h + 1 := by
  simp [q61, q48, q60]

@[simp] private lemma walk_rotL_h (s : Work) : (q41 q62 s).h = s.h - 1 := by
  simp [q62, q48, q60, sub_eq_add_neg]

private lemma q63 (s : Work) (i : ℤ) : (q41 q61 s).t i =
    if i = s.h - 3 then s.t (s.h + 1)
    else if s.h - 3 < i ∧ i ≤ s.h + 1 then s.t (i - 1)
    else s.t i := by
  have hh : i = s.h - 3 ∨ i = s.h - 2 ∨ i = s.h - 1 ∨ i = s.h ∨ i = s.h + 1 ∨
      i < s.h - 3 ∨ s.h + 1 < i := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | hh | hh <;>
    simp (disch := omega) [q61, q48, q60,
      sub_eq_add_neg, Int.add_assoc] <;> split_ifs <;> first | rfl | omega

private lemma q64 (s : Work) (i : ℤ) : (q41 q62 s).t i =
    if i = s.h then s.t (s.h - 4)
    else if s.h - 4 ≤ i ∧ i < s.h then s.t (i + 1)
    else s.t i := by
  have hh : i = s.h - 4 ∨ i = s.h - 3 ∨ i = s.h - 2 ∨ i = s.h - 1 ∨ i = s.h ∨
      i < s.h - 4 ∨ s.h < i := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | hh | hh <;>
    simp (disch := omega) [q62, q48, q60,
      sub_eq_add_neg, Int.add_assoc] <;> split_ifs <;> first | rfl | omega


private def q65 (H : ℤ) (i : ℕ) : ℤ := H + 1 + (i : ℤ)
private def q66 (H : ℤ) (d i : ℕ) : ℤ := q65 H i - (if i < d then 4 else 0)

/-- The four scratch cells move together, preserving the order of the cells they pass. -/
private structure Layout (H : ℤ) (d : ℕ) (s : Work) (t : ℤ → ℝ) : Prop where
  head : s.h = H + (d : ℤ)
  lhs : ∀ i < H - 3, s.t i = t i
  rhs : ∀ i : ℕ, s.t (q66 H d i) = t (q65 H i)

private lemma Layout.zero (s : Work) : Layout s.h 0 s s.t := by
  constructor <;> simp [q66]

private lemma Layout.setAcc {H : ℤ} {d : ℕ} {s : Work} {t : ℤ → ℝ} (h : Layout H d s t)
    (a : ℝ) : Layout H d {s with a := a} t := ⟨h.head, h.lhs, h.rhs⟩

private lemma Layout.get {H : ℤ} {d : ℕ} {s : Work} {t : ℤ → ℝ} (h : Layout H d s t) :
    s.t (s.h + 1) = t (q65 H d) := by
  simpa [q66, q65, h.head, Int.add_right_comm] using h.rhs d

private lemma Layout.scratch {H : ℤ} {d : ℕ} {s : Work} {t : ℤ → ℝ} (h : Layout H d s t)
    (o : ℤ) (ho₁ : -3 ≤ o) (ho₂ : o ≤ 0) (v a : ℝ) :
    Layout H d {s with t := Function.update s.t (s.h + o) v, a := a} t := by
  refine ⟨h.head, ?_, ?_⟩
  · intro j hj
    have he : j ≠ s.h + o := by rw [h.head]; omega
    change Function.update s.t (s.h + o) v j = t j
    rw [Function.update_of_ne he, h.lhs j hj]
  · intro j
    have hj : q66 H d j ≠ s.h + o := by
      unfold q66 q65
      rw [h.head]
      split_ifs <;> omega
    change Function.update s.t (s.h + o) v (q66 H d j) = t (q65 H j)
    rw [Function.update_of_ne hj, h.rhs]

private lemma Layout.write {H : ℤ} {d : ℕ} {s : Work} {t : ℤ → ℝ} (h : Layout H d s t)
    (v : ℝ) : Layout H d {s with t := Function.update s.t (s.h + 1) v}
      (Function.update t (q65 H d) v) := by
  refine ⟨h.head, ?_, ?_⟩
  · intro j hj
    have h₁ : j ≠ s.h + 1 := by rw [h.head]; omega
    have h₂ : j ≠ q65 H d := by unfold q65; omega
    change Function.update s.t (s.h + 1) v j = Function.update t (q65 H d) v j
    rw [Function.update_of_ne h₁, Function.update_of_ne h₂, h.lhs j hj]
  · intro j
    change Function.update s.t (s.h + 1) v (q66 H d j) = Function.update t (q65 H d) v (q65 H j)
    by_cases hj : j = d
    · subst j
      have he : q66 H d d = s.h + 1 := by simp [q66, q65, h.head, Int.add_right_comm]
      rw [he, Function.update_self, Function.update_self]
    · have h₁ : q66 H d j ≠ s.h + 1 := by
        unfold q66 q65
        rw [h.head]
        split_ifs <;> omega
      have h₂ : q65 H j ≠ q65 H d := by unfold q65; omega
      rw [Function.update_of_ne h₁, Function.update_of_ne h₂, h.rhs]

private lemma Layout.q61 {H : ℤ} {d : ℕ} {s : Work} {t : ℤ → ℝ} (h : Layout H d s t) :
    Layout H (d + 1) (q41 q61 s) t := by
  constructor
  · simp [h.head, Int.add_assoc]
  · intro j hj
    rw [q63]
    split_ifs <;> first | exact h.lhs j hj | (exfalso; rw [h.head] at *; omega)
  · intro j
    rw [q63]
    rcases lt_trichotomy j d with hj | rfl | hj
    · have he : q66 H (d + 1) j = q66 H d j := by simp [q66, hj, show j < d + 1 by omega]
      rw [he]
      have hb : q66 H d j < s.h - 3 := by simp [q66, q65, hj, h.head]; omega
      rw [if_neg (by omega), if_neg (by omega), h.rhs]
    · have he : q66 H (j + 1) j = s.h - 3 := by simp [q66, q65, h.head]; omega
      rw [he, if_pos rfl, h.get]
    · have he : q66 H (d + 1) j = q66 H d j := by
        simp [q66, show ¬j < d + 1 by omega, show ¬j < d by omega]
      rw [he]
      have hb : s.h + 1 < q66 H d j := by simp [q66, q65, show ¬j < d by omega, h.head]; omega
      rw [if_neg (by omega), if_neg (by omega), h.rhs]

private lemma Layout.q62 {H : ℤ} {d : ℕ} {s : Work} {t : ℤ → ℝ}
    (h : Layout H (d + 1) s t) : Layout H d (q41 q62 s) t := by
  constructor
  · simp [h.head]
    omega
  · intro j hj
    rw [q64]
    split_ifs <;> first | exact h.lhs j hj | (exfalso; rw [h.head] at *; omega)
  · intro j
    rw [q64]
    rcases lt_trichotomy j d with hj | rfl | hj
    · have he : q66 H d j = q66 H (d + 1) j := by simp [q66, hj, show j < d + 1 by omega]
      rw [he]
      have hb : q66 H (d + 1) j < s.h - 4 := by
        simp [q66, q65, show j < d + 1 by omega, h.head]; omega
      rw [if_neg (by omega), if_neg (by omega), h.rhs]
    · have he : q66 H j j = s.h := by simp [q66, q65, h.head]; omega
      have he' : q66 H (j + 1) j = s.h - 4 := by simp [q66, q65, h.head]; omega
      rw [he, if_pos rfl, ← he', h.rhs]
    · have he : q66 H d j = q66 H (d + 1) j := by
        simp [q66, show ¬j < d + 1 by omega, show ¬j < d by omega]
      rw [he]
      have hb : s.h < q66 H (d + 1) j := by
        simp [q66, q65, show ¬j < d + 1 by omega, h.head]; omega
      rw [if_neg (by omega), if_neg (by omega), h.rhs]

private lemma q67 (s : Work) (o : ℤ) (h₁ : -3 ≤ o) (h₂ : o ≤ 0) :
    (q41 q61 s).t ((q41 q61 s).h + o) = s.t (s.h + o) := by
  rw [walk_rotR_h, q63, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  congr 1
  omega

private lemma q68 (s : Work) (o : ℤ) (h₁ : -3 ≤ o) (h₂ : o ≤ 0) :
    (q41 q62 s).t ((q41 q62 s).h + o) = s.t (s.h + o) := by
  rw [walk_rotL_h, q64, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  congr 1
  omega

private def q69 : List Atom := q54 0 ++ q57 (-2) .sub ++ q55 0
private def q70 : List Atom := q69 ++ q54 (-1) ++ q57 (-2) .add ++ q55 (-1)
private def q71 : List Atom := q69 ++ q62 ++ [.zero]
private def q72 : List Atom := q70 ++ q61 ++ [.zero]

private lemma q73 (s : Work) : q41 q69 s =
    ⟨s.h, s.t s.h - s.t (s.h - 2), Function.update s.t s.h (s.t s.h - s.t (s.h - 2))⟩ := by
  simp [q69, q48, sub_eq_add_neg]

private lemma q74 (s : Work) : q41 q70 s =
    ⟨s.h, s.t (s.h - 1) + s.t (s.h - 2),
      Function.update (Function.update s.t s.h (s.t s.h - s.t (s.h - 2)))
        (s.h - 1) (s.t (s.h - 1) + s.t (s.h - 2))⟩ := by
  simp (disch := omega) [q70, q73, q48, sub_eq_add_neg]

private lemma q75 {q : Test} {a : List Atom} (I : ℕ → Work → Prop)
    (hnext : ∀ l s, I (l + 1) s → q.holds s ∧ I l (q41 a s))
    (hstop : ∀ s, I 0 s → ¬ q.holds s) (l : ℕ) (s : Work) (hs : I l s) :
    ∃ t, I 0 t ∧ Exec (.loop q (.straight a)) s t (2 + l * (a.length + 2)) := by
  induction l generalizing s with
  | zero => exact ⟨s, hs, by simpa using Exec.done (b := .straight a) (hstop s hs)⟩
  | succ l ih =>
    obtain ⟨hq, hs'⟩ := hnext l s hs
    obtain ⟨t, ht, he⟩ := ih _ hs'
    refine ⟨t, ht, ?_⟩
    convert Exec.more hq (Exec.straight a s) he using 1
    rw [Nat.add_mul]
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma q76 (H : ℤ) (d : ℕ) (s : Work) (t : ℤ → ℝ) (v : ℝ)
    (ht : Layout H d s t) (hcount : s.t s.h = (d : ℝ)) (hone : s.t (s.h - 2) = 1)
    (hp : s.t (s.h - 3) = v) (hz : s.a = 0) :
    ∃ s', Layout H 0 s' t ∧ s'.t (s'.h - 3) = v ∧
      Exec (.loop .lt (.straight q71)) s s' (2 + d * (q71.length + 2)) := by
  let I := fun d (s : Work) => Layout H d s t ∧ s.t s.h = (d : ℝ) ∧
    s.t (s.h - 2) = 1 ∧ s.t (s.h - 3) = v ∧ s.a = 0
  have hstep (l : ℕ) (s : Work) (hs : I (l + 1) s) : Test.lt.holds s ∧ I l (q41 q71 s) := by
    obtain ⟨hl, hr, h1, hv, ha⟩ := hs
    refine ⟨?_, ?_⟩
    · change s.a < s.t s.h
      rw [hr, ha]
      exact_mod_cast Nat.succ_pos l
    let x := q41 q69 s
    have hx : Layout H (l + 1) x t := by
      simpa [x, q73] using hl.scratch 0 (by decide) (by decide) _ _
    have hp : x.t x.h = (l : ℝ) := by simp [x, q73, hr, h1]
    have hxp : x.t (x.h - 3) = v := by simp (disch := omega) [x, q73, hv]
    have hx1 : x.t (x.h - 2) = 1 := by simp (disch := omega) [x, q73, h1]
    have hy : q41 q71 s = {q41 q62 x with a := 0} := by
      rw [q71, q48, q48, walk_zero]
    rw [hy]
    refine ⟨hx.q62.setAcc 0, ?_, ?_, ?_, rfl⟩
    · exact (by simpa using q68 x 0 (by decide) (by decide) :
          (q41 q62 x).t (q41 q62 x).h = x.t x.h).trans hp
    · have hh := q68 x (-2) (by decide) (by decide)
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hh
      exact hh.trans hx1
    · have hh := q68 x (-3) (by decide) (by decide)
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hh
      exact hh.trans hxp
  obtain ⟨s', h', he⟩ := q75 I hstep (by rintro s ⟨_, h, _, _, h'⟩; simp [Test.holds, h, h'])
    d s ⟨ht, hcount, hone, hp, hz⟩
  exact ⟨s', h'.1, h'.2.2.2.1, he⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma q77 (H : ℤ) (d r : ℕ) (s : Work) (t : ℤ → ℝ) (v : ℝ)
    (ht : Layout H d s t) (hr : s.t s.h = (r : ℝ)) (hd : s.t (s.h - 1) = (d : ℝ))
    (hone : s.t (s.h - 2) = 1) (hp : s.t (s.h - 3) = v) (hz : s.a = 0) :
    ∃ s', Layout H (d + r) s' t ∧ s'.t (s'.h - 1) = ((d + r : ℕ) : ℝ) ∧
      s'.t (s'.h - 2) = 1 ∧ s'.t (s'.h - 3) = v ∧
      Exec (.loop .lt (.straight q72)) s s' (2 + r * (q72.length + 2)) := by
  induction r generalizing d s with
  | zero => exact ⟨s, by simpa using ht, by simpa using hd, hone, hp,
      by simpa using Exec.done (b := .straight q72) (show ¬Test.lt.holds s by simp [Test.holds, hr, hz])⟩
  | succ r ih =>
    let x := q41 q70 s
    have hx : Layout H d x t := by
      change Layout H d (q41 q70 s) t
      rw [q74]
      let z : Work := {s with t := Function.update s.t s.h (s.t s.h - s.t (s.h - 2))}
      have hz : Layout H d z t := by
        simpa [z] using ht.scratch 0 (by decide) (by decide) _ s.a
      simpa [z, sub_eq_add_neg] using hz.scratch (-1) (by decide) (by decide)
        (s.t (s.h - 1) + s.t (s.h - 2)) (s.t (s.h - 1) + s.t (s.h - 2))
    have hx0 : x.t x.h = (r : ℝ) := by
      simp (disch := omega) [x, q74, hr, hone]
    have hx1 : x.t (x.h - 1) = ((d + 1 : ℕ) : ℝ) := by simp [x, q74, hd, hone]
    have hx2 : x.t (x.h - 2) = 1 := by
      simp (disch := omega) [x, q74, hone]
    have hx3 : x.t (x.h - 3) = v := by
      simp (disch := omega) [x, q74, hp]
    let y := q41 q72 s
    have hy : y = {q41 q61 x with a := 0} := by
      change q41 q72 s = _
      rw [q72, q48, q48, walk_zero]
    obtain ⟨s', hl, h1, h2, h3, he⟩ := ih (d + 1) y (by rw [hy]; exact hx.q61.setAcc 0)
      (by rw [hy]; exact (by simpa using q67 x 0 (by decide) (by decide) :
        (q41 q61 x).t (q41 q61 x).h = x.t x.h).trans hx0)
      (by
        rw [hy]
        have hh := q67 x (-1) (by decide) (by decide)
        rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hh
        exact hh.trans hx1)
      (by
        rw [hy]
        have hh := q67 x (-2) (by decide) (by decide)
        rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hh
        exact hh.trans hx2)
      (by
        rw [hy]
        have hh := q67 x (-3) (by decide) (by decide)
        rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hh
        exact hh.trans hx3)
      (by rw [hy])
    have hq : Test.lt.holds s := by
      change s.a < s.t s.h
      rw [hr, hz]
      exact_mod_cast Nat.succ_pos r
    rw [show d + (r + 1) = d + 1 + r by omega]
    refine ⟨s', hl, h1, h2, h3, ?_⟩
    convert Exec.more hq (Exec.straight q72 s) he using 1
    rw [Nat.add_mul]
    omega


private def q78 : List Atom := q55 0 ++ [.zero] ++ q55 (-1) ++ [.one] ++ q55 (-2) ++ [.zero]
private def q79 (write : Bool) : List Atom :=
  if write then q54 (-3) ++ q55 1 else q54 1 ++ q55 (-3)
private def q80 : List Atom := q54 (-1) ++ q55 0 ++ [.zero]
private def q81 (write : Bool) : Code := .seq (.straight q78)
  (.seq (.loop .lt (.straight q72))
    (.seq (.straight (q79 write ++ q80))
      (.seq (.loop .lt (.straight q71)) (.straight (q54 (-3))))))

private def q82 (write : Bool) (i : ℕ) : ℕ :=
  q78.length + (2 + i * (q72.length + 2)) + (q79 write ++ q80).length +
    (2 + i * (q71.length + 2)) + (q54 (-3)).length

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma q83 (write : Bool) (s : Work) (i : ℕ) (ha : s.a = (i : ℝ)) :
    let v := s.t (s.h - 3)
    let t := if write then Function.update s.t (q65 s.h i) v else s.t
    ∃ u, Layout s.h 0 u t ∧ u.a = (if write then v else s.t (q65 s.h i)) ∧
      Exec (q81 write) s u (q82 write i) := by
  let v := s.t (s.h - 3)
  let s₀ := q41 q78 s
  have hs₀ : s₀ = ⟨s.h, 0, Function.update (Function.update (Function.update s.t s.h s.a)
      (s.h - 1) 0) (s.h - 2) 1⟩ := by
    simp [s₀, q78, q48, q49, Atom.do, sub_eq_add_neg]
  have hinit : Layout s.h 0 s₀ s.t := by
    have h₀ := (Layout.zero s).scratch 0 (by decide) (by decide) s.a 0
    have h₁ := h₀.scratch (-1) (by decide) (by decide) 0 1
    have h₂ := h₁.scratch (-2) (by decide) (by decide) 1 0
    simpa [hs₀, sub_eq_add_neg] using h₂
  obtain ⟨s₁, hl, hdist, hone, hv, he⟩ := q77 s.h 0 i s₀ s.t v hinit
    (by simp (disch := omega) [hs₀, ha])
    (by simp (disch := omega) [hs₀])
    (by simp [hs₀])
    (by simp (disch := omega) [hs₀, v])
    (by simp [hs₀])
  simp only [zero_add] at hl hdist
  let s₂ := q41 (q79 write) s₁
  let t := if write then Function.update s.t (q65 s.h i) v else s.t
  let payload := if write then v else s.t (q65 s.h i)
  have hdata : Layout s.h i s₂ t ∧ s₂.t (s₂.h - 1) = (i : ℝ) ∧
      s₂.t (s₂.h - 2) = 1 ∧ s₂.t (s₂.h - 3) = payload := by
    cases write
    · have hget := hl.get
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [s₂, q79, t, q48] using hl.scratch (-3) (by decide) (by decide)
          (s₁.t (s₁.h + 1)) (s₁.t (s₁.h + 1))
      all_goals simp (disch := omega) [s₂, q79, q48,
        hdist, hone, hget, payload, ← sub_eq_add_neg]
    · have hs : s₂ = { s₁ with
          a := v
          t := Function.update s₁.t (s₁.h + 1) v } := by
        simp [s₂, q79, q48, ← sub_eq_add_neg, hv]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs]
        exact (hl.write v).setAcc v
      all_goals simp (disch := omega) [hs, hdist, hone, hv, payload]
  obtain ⟨h₂, hdist', hone', hp⟩ := hdata
  let s₃ := q41 q80 s₂
  have hback : s₃ = { s₂ with
      a := 0
      t := Function.update s₂.t s₂.h (i : ℝ) } := by
    simp [s₃, q80, q48, q49, Atom.do, ← sub_eq_add_neg, hdist']
  obtain ⟨s₄, h₄, hp₄, hb⟩ := q76 s.h i s₃ t payload
    (by simpa [hback] using h₂.scratch 0 (by decide) (by decide) (i : ℝ) 0)
    (by simp [hback]) (by simp (disch := omega) [hback, hone'])
    (by simp (disch := omega) [hback, hp]) (by simp [hback])
  refine ⟨q41 (q54 (-3)) s₄, ?_, ?_, ?_⟩
  · rw [walk_rd]
    exact h₄.setAcc _
  · simpa [← sub_eq_add_neg] using hp₄
  · have hs₃ : s₃ = q41 (q79 write ++ q80) s₁ := by simp [s₃, s₂, q48]
    rw [hs₃] at hb
    have hh := Exec.seq (Exec.straight q78 s)
      (Exec.seq he (Exec.seq (Exec.straight (q79 write ++ q80) s₁)
        (Exec.seq hb (Exec.straight (q54 (-3)) s₄))))
    simpa only [q81, q82, Nat.add_assoc] using hh


private abbrev q84 := Fin 64
private def q85 (r : q84) : ℤ := -5 - (r.val : ℤ)
private def q86 (d : ℕ) : ℤ := -69 - (d : ℤ)

private inductive Formula where
  | zero | one | size | reg (r : q84)
  | bin (a : Atom) (ok : a = .add ∨ a = .sub ∨ a = .mul ∨ a = .div) (x y : Formula)

private instance : Zero Formula := ⟨.zero⟩
private instance : One Formula := ⟨.one⟩
private instance : Add Formula := ⟨.bin .add (Or.inl rfl)⟩
private instance : Sub Formula := ⟨.bin .sub (Or.inr (Or.inl rfl))⟩
private instance : Mul Formula := ⟨.bin .mul (Or.inr (Or.inr (Or.inl rfl)))⟩
private instance : Div Formula := ⟨.bin .div (Or.inr (Or.inr (Or.inr rfl)))⟩

private def Formula.val (n : ℝ) (r : q84 → ℝ) : Formula → ℝ
  | .zero => 0 | .one => 1 | .size => n | .reg k => r k
  | .bin a _ x y => q56 a (x.val n r) (y.val n r)

private def Formula.asm : Formula → ℕ → List Atom
  | .zero, _ => [.zero] | .one, _ => [.one] | .size, _ => q54 (-4) | .reg k, _ => q54 (q85 k)
  | .bin a _ x y, d => y.asm d ++ q55 (q86 d) ++ x.asm (d + 1) ++ q57 (q86 d) a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma Formula.asm_correct (f : Formula) (d : ℕ) (s : Work) :
    let t := q41 (f.asm d) s
    t.h = s.h ∧ t.a = f.val (s.t (s.h + -4)) (fun k => s.t (s.h + q85 k)) ∧
      ∀ i > s.h + q86 d, t.t i = s.t i := by
  induction f generalizing d s with
  | zero => simp [Formula.asm, Formula.val, Atom.do]
  | one => simp [Formula.asm, Formula.val, Atom.do]
  | size => simp [Formula.asm, Formula.val]
  | reg k => simp [Formula.asm, Formula.val]
  | bin a ok x y ix iy =>
    let t := q41 (y.asm d) s
    let u := q41 (q55 (q86 d)) t
    let v := q41 (x.asm (d + 1)) u
    obtain ⟨ht, htA, htT⟩ := iy d s
    change t.h = s.h at ht
    have hu : u.h = s.h := by simp [u, ht]
    have hU (i : ℤ) (hi : i > s.h + q86 d) : u.t i = s.t i := by
      have he : i ≠ t.h + q86 d := by omega
      rw [show u.t i = Function.update t.t (t.h + q86 d) t.a i by simp [u]]
      rw [Function.update_of_ne he]
      exact htT i hi
    obtain ⟨hv, hvA, hvT⟩ := ix (d + 1) u
    change v.h = u.h at hv
    change v.a = _ at hvA
    have hvEq (i : ℤ) (hi : i > s.h + q86 (d + 1)) : v.t i = u.t i :=
      hvT i (by rwa [hu])
    have htmp : v.t (v.h + q86 d) = t.a := by
      rw [hv, hu, hvEq]
      · rw [show s.h + q86 d = t.h + q86 d by rw [ht]]
        simp [u]
      · unfold q86
        omega
    have hVal : v.a = x.val (s.t (s.h + -4)) (fun k => s.t (s.h + q85 k)) := by
      rw [hvA, hu, hU]
      · congr 1
        funext k
        apply hU
        have hk := k.isLt
        unfold q85 q86
        omega
      · unfold q86
        omega
    dsimp only
    have he : q41 ((Formula.bin a ok x y).asm d) s = q41 (q57 (q86 d) a) v := by
      rw [Formula.asm, q48, q48, q48]
    rw [he, q58 _ _ _ ok]
    refine ⟨hv.trans hu, ?_, ?_⟩
    · change q56 a v.a (v.t (v.h + q86 d)) = _
      rw [htmp, hVal, show t.a = _ from htA]
      rfl
    · intro i hi
      change v.t i = s.t i
      rw [hvEq, hU i hi]
      unfold q86 at *
      omega

private structure Bank where
  r : q84 → ℝ
  m : ℕ → ℝ

private def Bank.set (s : Bank) (r : q84) (v : ℝ) : Bank := {s with r := Function.update s.r r v}
private def Bank.put (s : Bank) (i : ℕ) (v : ℝ) : Bank := {s with m := Function.update s.m i v}

@[simp] private lemma Bank.set_m (s : Bank) (r : q84) (v : ℝ) : (s.set r v).m = s.m := rfl
@[simp] private lemma Bank.set_r (s : Bank) (r : q84) (v : ℝ) :
    (s.set r v).r = Function.update s.r r v := rfl
@[simp] private lemma Bank.put_r (s : Bank) (i : ℕ) (v : ℝ) : (s.put i v).r = s.r := rfl
@[simp] private lemma Bank.put_m (s : Bank) (i : ℕ) (v : ℝ) :
    (s.put i v).m = Function.update s.m i v := rfl

private structure Rep (n : ℕ) (H : ℤ) (s : Work) (b : Bank) : Prop where
  head : s.h = H
  size : s.t (H + -4) = (n : ℝ)
  reg : ∀ r : q84, s.t (H + q85 r) = b.r r
  mem : ∀ i, s.t (q65 H i) = b.m i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma Rep.formula {n : ℕ} {H : ℤ} {s : Work} {b : Bank} (hs : Rep n H s b) (f : Formula) :
    Rep n H (q41 (f.asm 0) s) b ∧ (q41 (f.asm 0) s).a = f.val (n : ℝ) b.r ∧
      (q41 (f.asm 0) s).t H = s.t H ∧ (q41 (f.asm 0) s).t (H - 3) = s.t (H - 3) := by
  obtain ⟨hh, ha, ht⟩ := f.asm_correct 0 s
  rw [hs.head] at hh ha ht
  rw [hs.size, show (fun k => s.t (H + q85 k)) = b.r from funext hs.reg] at ha
  refine ⟨⟨hh, ?_, ?_, ?_⟩, ha, ?_, ?_⟩
  · rw [ht, hs.size]; unfold q86; omega
  · intro r
    rw [ht, hs.reg]
    have hr := r.isLt
    unfold q85 q86
    omega
  · intro i
    rw [ht, hs.mem]; unfold q65 q86; omega
  · apply ht; unfold q86; omega
  · apply ht; unfold q86; omega

private lemma Rep.writeReg {n : ℕ} {H : ℤ} {s : Work} {b : Bank} (hs : Rep n H s b) (r : q84) :
    Rep n H (q41 (q55 (q85 r)) s) (b.set r s.a) := by
  rw [walk_wr, hs.head]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change Function.update s.t (H + q85 r) s.a (H + -4) = _
    rw [Function.update_of_ne (by unfold q85; omega), hs.size]
  · intro k
    change Function.update s.t (H + q85 r) s.a (H + q85 k) = (b.set r s.a).r k
    by_cases h : k = r
    · subst k
      simp
    · have h' : H + q85 k ≠ H + q85 r := by
        intro he
        apply h
        apply Fin.ext
        unfold q85 at he
        omega
      rw [Bank.set_r, Function.update_of_ne h', Function.update_of_ne h, hs.reg]
  · intro i
    change Function.update s.t (H + q85 r) s.a (q65 H i) = _
    rw [Function.update_of_ne (by unfold q65 q85; omega)]
    exact hs.mem i

private lemma Rep.scratchWrite {n : ℕ} {H : ℤ} {s : Work} {b : Bank} (hs : Rep n H s b)
    (o : ℤ) (h₁ : -3 ≤ o) (h₂ : o ≤ 0) : Rep n H (q41 (q55 o) s) b := by
  rw [walk_wr, hs.head]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change Function.update s.t (H + o) s.a (H + -4) = _
    rw [Function.update_of_ne (by omega), hs.size]
  · intro r
    change Function.update s.t (H + o) s.a (H + q85 r) = _
    rw [Function.update_of_ne (by unfold q85; omega), hs.reg]
  · intro i
    change Function.update s.t (H + o) s.a (q65 H i) = _
    rw [Function.update_of_ne (by unfold q65; omega), hs.mem]

private structure Routine where
  code : Code
  gas : ℕ → ℕ
  poly : ∃ c d : ℕ, ∀ n : ℕ, gas n ≤ c * (n + 1) ^ d

private def Routine.Rel (p : Routine) (n : ℕ) (b c : Bank) : Prop :=
  ∀ H s, Rep n H s b → ∃ t k, Rep n H t c ∧ k ≤ p.gas n ∧ Exec p.code s t k

private lemma q87₃ (n a b : ℕ) (h : a ≤ b) : (n + 1)^a ≤ (n + 1)^b :=
  Nat.pow_le_pow_right (by omega) h

private lemma q88 {f g : ℕ → ℕ} (hf : ∃ a b : ℕ, ∀ n : ℕ, f n ≤ a * (n + 1)^b)
    (hg : ∃ a b : ℕ, ∀ n : ℕ, g n ≤ a * (n + 1)^b) :
    ∃ a b : ℕ, ∀ n : ℕ, f n + g n ≤ a * (n + 1)^b := by
  obtain ⟨a, b, hf⟩ := hf
  obtain ⟨c, d, hg⟩ := hg
  refine ⟨a + c, max b d, fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((hf n).trans (Nat.mul_le_mul_left _ (q87₃ _ _ _ (le_max_left _ _))))
    ((hg n).trans (Nat.mul_le_mul_left _ (q87₃ _ _ _ (le_max_right _ _))))

private lemma q89 (k : ℕ) : ∃ a b : ℕ, ∀ n : ℕ, k ≤ a * (n + 1)^b :=
  ⟨k, 0, by simp⟩

private def Routine.seq (p q : Routine) : Routine :=
  ⟨.seq p.code q.code, fun n => p.gas n + q.gas n, q88 p.poly q.poly⟩

private lemma Routine.Rel.seq {p q : Routine} {n : ℕ} {a b c : Bank}
    (hp : p.Rel n a b) (hq : q.Rel n b c) : (p.seq q).Rel n a c := by
  intro H s hs
  obtain ⟨t, k, ht, hk, ep⟩ := hp H s hs
  obtain ⟨u, l, hu, hl, eq⟩ := hq H t ht
  exact ⟨u, k + l, hu, Nat.add_le_add hk hl, Exec.seq ep eq⟩

private def q90 : Routine := ⟨.straight [], fun _ => 0, q89 0⟩
private lemma q91 (n : ℕ) (b : Bank) : q90.Rel n b b := by
  intro H s hs
  exact ⟨s, 0, hs, le_rfl, by simpa [q90] using Exec.straight [] s⟩

private def q92 (r : q84) (e : Formula) := e.asm 0 ++ q55 (q85 r)
private def q93 (r : q84) (e : Formula) : Routine :=
  ⟨.straight (q92 r e), fun _ => (q92 r e).length, q89 _⟩

private lemma q94 (n : ℕ) (b : Bank) (r : q84) (e : Formula) :
    (q93 r e).Rel n b (b.set r (e.val n b.r)) := by
  intro H s hs
  refine ⟨_, _, ?_, le_rfl, Exec.straight _ s⟩
  have he := hs.formula e
  simpa [q92, q48, he.2.1] using he.1.writeReg r

private def q95 (n : ℕ) := 5 * n + 5

private lemma q96 (w : Bool) {i j : ℕ} (h : i ≤ j) : q82 w i ≤ q82 w j := by
  unfold q82
  have h₁ := Nat.mul_le_mul_right (q72.length + 2) h
  have h₂ := Nat.mul_le_mul_right (q71.length + 2) h
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma q97 (w : Bool) : ∃ c d : ℕ, ∀ n : ℕ, q82 w (q95 n) ≤ c * (n + 1)^d := by
  let k := q72.length + 2 + (q71.length + 2)
  let c := q82 w 0
  have he (i : ℕ) : q82 w i = c + i * k := by simp only [q82, c, k, Nat.zero_mul, Nat.add_zero, Nat.mul_add]; omega
  refine ⟨c + 5 * k, 1, fun n => ?_⟩
  rw [he, pow_one, Nat.add_mul, show q95 n = 5 * (n + 1) by unfold q95; omega]
  rw [show 5 * (n + 1) * k = (5 * k) * (n + 1) by ac_rfl]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) _

private def q98 (r : q84) (e : Formula) : Routine :=
  ⟨.seq (.straight (e.asm 0)) (.seq (q81 false) (.straight (q55 (q85 r)))),
    fun n => (e.asm 0).length + q82 false (q95 n) + (q55 (q85 r)).length,
    q88 (q88 (q89 _) (q97 false)) (q89 _)⟩

private lemma q99 (n : ℕ) (b : Bank) (r : q84) (e : Formula) (i : ℕ)
    (hi : e.val n b.r = (i : ℝ)) (hbound : i ≤ q95 n) :
    (q98 r e).Rel n b (b.set r (b.m i)) := by
  intro H s hs
  let t := q41 (e.asm 0) s
  obtain ⟨ht, ha, _, _⟩ := hs.formula e
  change Rep n H t b at ht
  obtain ⟨u, hu, hua, hex⟩ := q83 false t i (ha.trans hi)
  change Layout t.h 0 u t.t at hu
  have hh : u.h = H := (by simpa using hu.head : u.h = t.h).trans ht.head
  have hr : Rep n H u b := by
    refine ⟨hh, ?_, ?_, ?_⟩
    · rw [← ht.head, hu.lhs _ (by omega), ht.head, ht.size]
    · intro j
      rw [← ht.head, hu.lhs _ (by unfold q85; omega), ht.head, ht.reg]
    · intro j
      have hh := hu.rhs j
      rw [ht.head] at hh
      simpa [q66, ht.mem] using hh
  have hm : u.a = b.m i := by simpa [ht.head, ht.mem] using hua
  have hExec := Exec.seq (Exec.straight (e.asm 0) s) (Exec.seq hex (Exec.straight (q55 (q85 r)) u))
  refine ⟨_, _, ?_, ?_, hExec⟩
  · simpa [hm] using hr.writeReg r
  · dsimp [q98]
    have hle := q96 false hbound
    omega

private def q100 (e v : Formula) : Routine :=
  let init := v.asm 0 ++ q55 (-3) ++ e.asm 0
  ⟨.seq (.straight init) (q81 true), fun n => init.length + q82 true (q95 n),
    q88 (q89 _) (q97 true)⟩

private lemma q101 (n : ℕ) (b : Bank) (e v : Formula) (i : ℕ)
    (hi : e.val n b.r = (i : ℝ)) (hbound : i ≤ q95 n) :
    (q100 e v).Rel n b (b.put i (v.val n b.r)) := by
  intro H s hs
  let x := q41 (v.asm 0) s
  let y := q41 (q55 (-3)) x
  let z := q41 (e.asm 0) y
  obtain ⟨hx, hxa, _, _⟩ := hs.formula v
  change Rep n H x b at hx
  have hy : Rep n H y b := hx.scratchWrite (-3) (by decide) (by decide)
  obtain ⟨hz, hza, _, hzp⟩ := hy.formula e
  change Rep n H z b at hz
  have hp : z.t (z.h - 3) = v.val n b.r := by
    change z.t (H - 3) = y.t (H - 3) at hzp
    rw [hz.head, hzp]
    change (q41 (q55 (-3)) x).t (H - 3) = _
    rw [walk_wr, ← hx.head, sub_eq_add_neg]
    exact (Function.update_self _ _ _).trans hxa
  obtain ⟨u, hu, _, hex⟩ := q83 true z i (hza.trans hi)
  change Layout z.h 0 u (Function.update z.t (q65 z.h i) (z.t (z.h - 3))) at hu
  have hh : u.h = H := (by simpa using hu.head : u.h = z.h).trans hz.head
  have huLeft (j : ℤ) (hj : j < H - 3) : u.t j = z.t j := by
    have hh := hu.lhs j (by rwa [hz.head])
    rw [Function.update_of_ne (by unfold q65; rw [hz.head]; omega)] at hh
    exact hh
  have huRight (j : ℕ) : u.t (q65 H j) = (b.put i (v.val n b.r)).m j := by
    have h := hu.rhs j
    rw [hz.head] at hp
    simp only [hz.head, hp, q66, Nat.not_lt_zero, if_false, sub_zero] at h
    rw [h, Bank.put_m]
    by_cases he : j = i
    · subst j; simp
    · rw [Function.update_of_ne he, Function.update_of_ne (by unfold q65; omega), hz.mem]
  have hExec := Exec.seq (Exec.straight (v.asm 0 ++ q55 (-3) ++ e.asm 0) s)
    (show Exec (q81 true) (q41 (v.asm 0 ++ q55 (-3) ++ e.asm 0) s) u _ by
      rw [q48, q48]
      exact hex)
  refine ⟨u, _, ⟨hh, ?_, ?_, huRight⟩, ?_, hExec⟩
  · rw [huLeft _ (by omega), hz.size]
  · intro r
    rw [huLeft _ (by unfold q85; omega), hz.reg]
    rfl
  · exact Nat.add_le_add_left (q96 true hbound) _


private inductive Guard where
  | zero (e : Formula) | lt (e f : Formula)

private def Guard.test : Guard → Test
  | .zero _ => .zero | .lt _ _ => .lt

private def Guard.asm : Guard → List Atom
  | .zero e => e.asm 0 ++ q55 0
  | .lt e f => f.asm 0 ++ q55 0 ++ e.asm 0

private def Guard.valid (n : ℕ) (b : Bank) : Guard → Prop
  | .zero e => e.val n b.r = 0
  | .lt e f => e.val n b.r < f.val n b.r

private lemma Guard.correct (g : Guard) {n : ℕ} {H : ℤ} {s : Work} {b : Bank} (hs : Rep n H s b) :
    let t := q41 g.asm s
    Rep n H t b ∧ (g.test.holds t ↔ g.valid n b) := by
  cases g with
  | zero e =>
    have he := hs.formula e
    rw [Guard.asm, q48]
    refine ⟨he.1.scratchWrite 0 (by decide) (by decide), ?_⟩
    simp [Guard.valid, Guard.test, Test.holds, he.2.1]
  | lt e f =>
    let t := q41 (f.asm 0) s
    let u := q41 (q55 0) t
    let v := q41 (e.asm 0) u
    have hf := hs.formula f
    have hu := hf.1.scratchWrite 0 (by decide) (by decide)
    have he := hu.formula e
    rw [Guard.asm, q48, q48]
    refine ⟨he.1, ?_⟩
    change v.a < v.t v.h ↔ _
    rw [he.1.head, he.2.1, he.2.2.1]
    have h : u.t H = f.val n b.r := by
      change (q41 (q55 0) t).t H = _
      have hh : t.h = H := hf.1.head
      rw [walk_wr, ← hh]
      simpa using hf.2.1
    rw [h]
    rfl

private def q102 (g : Guard) (p q : Routine) : Routine :=
  ⟨.seq (.straight g.asm) (.choose g.test p.code q.code),
    fun n => g.asm.length + (p.gas n + q.gas n) + 2,
    q88 (q88 (q89 _) (q88 p.poly q.poly)) (q89 _)⟩

private lemma q103 {g : Guard} {p q : Routine} {n : ℕ} {b c : Bank}
    (hg : g.valid n b) (hp : p.Rel n b c) : (q102 g p q).Rel n b c := by
  intro H s hs
  have h := g.correct hs
  obtain ⟨u, k, hu, hk, hex⟩ := hp H _ h.1
  refine ⟨u, _, hu, ?_, Exec.seq (Exec.straight g.asm s) (Exec.yes (h.2.mpr hg) hex)⟩
  dsimp [q102]
  omega

private lemma q104 {g : Guard} {p q : Routine} {n : ℕ} {b c : Bank}
    (hg : ¬g.valid n b) (hq : q.Rel n b c) : (q102 g p q).Rel n b c := by
  intro H s hs
  have h := g.correct hs
  obtain ⟨u, k, hu, hk, hex⟩ := hq H _ h.1
  refine ⟨u, _, hu, ?_, Exec.seq (Exec.straight g.asm s) (Exec.no (hg ∘ h.2.mp) hex)⟩
  dsimp [q102]
  omega

private lemma q105 {f : ℕ → ℕ} (hf : ∃ a b : ℕ, ∀ n : ℕ, f n ≤ a * (n + 1)^b) :
    ∃ a b : ℕ, ∀ n : ℕ, n * f n ≤ a * (n + 1)^b := by
  obtain ⟨a, b, hf⟩ := hf
  refine ⟨a, b + 1, fun n => ?_⟩
  calc
    n * f n ≤ (n + 1) * (a * (n + 1)^b) := Nat.mul_le_mul (by omega) (hf n)
    _ = a * (n + 1)^(b + 1) := by rw [pow_succ]; ac_rfl

private def q106 (r : q84) := Guard.lt (.reg r) .size
private def q107 (r : q84) := q92 r .zero ++ (q106 r).asm
private def q108 (r : q84) := q92 r (.reg r + 1) ++ (q106 r).asm
private def q109 (r : q84) (p : Routine) : Routine :=
  ⟨.seq (.straight (q107 r)) (.loop .lt (.seq p.code (.straight (q108 r)))),
    fun n => (q107 r).length + 2 + n * (p.gas n + ((q108 r).length + 2)),
    q88 (q89 _) (q105 (q88 p.poly (q89 _)))⟩

private lemma q110 (q : Test) (body : Code) (B : ℕ) (I : ℕ → Work → Prop)
    (hstep : ∀ l s, I (l + 1) s → q.holds s ∧ ∃ t k, I l t ∧ k ≤ B ∧ Exec body s t k)
    (hdone : ∀ s, I 0 s → ¬q.holds s) (l : ℕ) (s : Work) (hs : I l s) :
    ∃ t k, I 0 t ∧ k ≤ 2 + l * (B + 2) ∧ Exec (.loop q body) s t k := by
  induction l generalizing s with
  | zero => exact ⟨s, 2, hs, by simp, Exec.done (hdone s hs)⟩
  | succ l ih =>
    obtain ⟨hq, t, k, ht, hk, he⟩ := hstep l s hs
    obtain ⟨u, a, hu, ha, he'⟩ := ih t ht
    refine ⟨u, _, hu, ?_, Exec.more hq he he'⟩
    rw [Nat.add_mul]
    omega

private lemma q111 (n : ℕ) (H : ℤ) (b : Bank) (s : Work) (hs : Rep n H s b)
    (r : q84) (e : Formula) :
    let t := q41 (q92 r e ++ (q106 r).asm) s
    let b' := b.set r (e.val n b.r)
    Rep n H t b' ∧ (Test.lt.holds t ↔ e.val n b.r < (n : ℝ)) := by
  have h := hs.formula e
  have h' : Rep n H (q41 (q92 r e) s) (b.set r (e.val n b.r)) := by
    simpa [q92, q48, h.2.1] using h.1.writeReg r
  rw [q48]
  simpa [q106, Guard.valid, Guard.test, Formula.val] using (q106 r).correct h'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma q112 (n : ℕ) (r : q84) (p : Routine) (b : Bank) (Inv : ℕ → Bank → Prop)
    (hzero : Inv 0 (b.set r 0))
    (hstep : ∀ i < n, ∀ b, Inv i b → b.r r = (i : ℝ) →
      ∃ c, p.Rel n b c ∧ c.r r = (i : ℝ) ∧ Inv (i + 1) (c.set r (i + 1 : ℕ))) :
    ∃ c, Inv n c ∧ (q109 r p).Rel n b c := by
  -- A deterministic abstract computation chooses one post-state at each iteration.
  classical
  let P (i : ℕ) (b : Bank) := Inv i b ∧ b.r r = (i : ℝ)
  have next (i : ℕ) (hi : i < n) (b : Bank) (hb : P i b) := hstep i hi b hb.1 hb.2
  let bank : (i : ℕ) → { b : Bank // P i b ∨ n < i } := Nat.rec
    ⟨b.set r 0, Or.inl ⟨hzero, by simp⟩⟩ (fun i b₀ =>
      if hi : i < n then
        let hb₀ : P i b₀.val := b₀.property.resolve_right (by omega)
        let c := Classical.choose (next i hi b₀.val hb₀)
        ⟨c.set r (i + 1 : ℕ), Or.inl ⟨(Classical.choose_spec (next i hi b₀.val hb₀)).2.2, by simp⟩⟩
      else ⟨b, Or.inr (by omega)⟩)
  have bankzero : (bank 0).val = b.set r 0 := rfl
  have hbank (i : ℕ) (hi : i < n) : ∃ c, p.Rel n (bank i).val c ∧ c.r r = (i : ℝ) ∧
      (bank (i + 1)).val = c.set r (i + 1 : ℕ) := by
    have hb := (bank i).property.resolve_right (show ¬n < i by omega)
    have h₁ := Classical.choose_spec (next i hi (bank i).val hb)
    refine ⟨_, h₁.1, h₁.2.1, ?_⟩
    simp [bank, hi]
  refine ⟨(bank n).val, ((bank n).property.resolve_right (lt_irrefl n)).1, ?_⟩
  intro H s hs
  let I := fun l w => Rep n H w (bank (n - l)).val ∧ (Test.lt.holds w ↔ n - l < n)
  have h0 := q111 n H b s hs r .zero
  have hi : I n (q41 (q107 r) s) := by
    unfold I
    rw [Nat.sub_self, bankzero]
    simpa [q107, Formula.val] using h0
  have hrun (l : ℕ) (w : Work) (hw : I (l + 1) w) (hl : l + 1 ≤ n) :
      Test.lt.holds w ∧ ∃ t k, I l t ∧ k ≤ p.gas n + (q108 r).length ∧
        Exec (.seq p.code (.straight (q108 r))) w t k := by
    let i := n - (l + 1)
    have hii : i < n := by omega
    obtain ⟨c, hc, hr, hcb⟩ := hbank i hii
    obtain ⟨u, k, hu, hk, hx⟩ := hc H w hw.1
    let t := q41 (q108 r) u
    have ht := q111 n H c u hu r (.reg r + 1)
    have hf : (Formula.reg r + 1 : Formula).val n c.r = ((i + 1 : ℕ) : ℝ) := by
      change c.r r + 1 = _
      simp [hr]
    have hidx : n - l = i + 1 := by omega
    change Rep n H t _ ∧ _ at ht
    rw [hf] at ht
    refine ⟨hw.2.mpr hii, t, _, ?_, Nat.add_le_add_right hk _, Exec.seq hx (Exec.straight (q108 r) u)⟩
    unfold I
    rw [hidx, hcb]
    exact ⟨ht.1, ht.2.trans Nat.cast_lt⟩
  let J := fun l w => I l w ∧ l ≤ n
  obtain ⟨u, k, hu, hk, huExec⟩ := q110 .lt (.seq p.code (.straight (q108 r)))
    (p.gas n + (q108 r).length) J (by
      intro l w hw
      obtain ⟨h, t, k, ht, hk, he⟩ := hrun l w hw.1 hw.2
      exact ⟨h, t, k, ⟨ht, by omega⟩, hk, he⟩)
    (by intro w hw; simpa [I] using hw.1.2) n (q41 (q107 r) s) ⟨hi, le_rfl⟩
  refine ⟨u, _, by simpa [I] using hu.1.1, ?_, Exec.seq (Exec.straight (q107 r) s) huExec⟩
  have hk' := Nat.add_le_add_left hk (q107 r).length
  simpa [q109, Nat.add_assoc] using hk'


private def q113 (n : ℕ) := 2 * n + 5
private def q114 (n : ℕ) : ℤ := -(q113 n : ℤ)
private def q115 (s : State ℝ) : Work := ⟨s.head, s.accumulator, s.tape⟩

private def q116 : List Atom := q54 0 ++ q55 (-3) ++ [.one] ++ q55 (-2) ++ q54 0 ++ q57 0 .add ++
  q57 (-2) .add ++ q57 (-2) .add ++ q57 (-2) .add ++ q57 (-2) .add ++ q57 (-2) .add ++
  q55 0 ++ [.zero]

private def q117 : Code := .seq (.straight q116)
  (.seq (.loop .lt (.straight q71)) (.straight (q54 (-3) ++ q55 (-4))))

private def q118 (n : ℕ) : ℕ := q116.length + (2 + q113 n * (q71.length + 2)) +
  (q54 (-3) ++ q55 (-4)).length

private lemma q119 : ∃ c d : ℕ, ∀ n : ℕ, q118 n ≤ c * (n + 1)^d := by
  let a := q116.length + 2 + (q54 (-3) ++ q55 (-4)).length
  let b := q71.length + 2
  refine ⟨a + 5 * b, 1, fun n => ?_⟩
  have he : q118 n = a + q113 n * b := by unfold q118 a b; omega
  have h₁ : a ≤ a * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have h₂ : q113 n * b ≤ 5 * (n + 1) * b := Nat.mul_le_mul_right _ (by unfold q113; omega)
  rw [he, pow_one, Nat.add_mul]
  calc
    a + q113 n * b ≤ a * (n + 1) + 5 * (n + 1) * b := Nat.add_le_add h₁ h₂
    _ = _ := by ring

private def q120 {n : ℕ} (d : Coordinates ℝ n) (i : ℕ) : ℝ :=
  if 0 < q65 (q114 n) i then (initialState d).tape (q65 (q114 n) i) else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma q121 {n : ℕ} (d : Coordinates ℝ n) :
    ∃ t b, b.m = q120 d ∧ Rep n (q114 n) t b ∧
      Exec q117 (q115 (initialState d)) t (q118 n) := by
  let L := q113 n
  let H := q114 n
  let t₀ := (initialState d).tape
  let s := q115 (initialState d)
  let t : ℤ → ℝ := fun i => if 0 < i then t₀ i else 0
  let x := q41 q116 s
  have hs : s.h = 0 := rfl
  have hn : s.t 0 = (n : ℝ) := by simp [s, q115, initialState]
  have hz (i : ℤ) (hi : i < 0) : s.t i = 0 := by simp [s, q115, initialState, hi]
  have hL : (L : ℝ) = 2 * n + 5 := by simp [L, q113]
  have hx : x = ⟨0, 0, Function.update (Function.update (Function.update s.t (-3) (n : ℝ))
      (-2) 1) 0 (L : ℝ)⟩ := by
    simp (disch := decide) [x, q116, q48, q49, Atom.do, hs, hn, hL]
    congr 1
    ring
  have hH : H = -(L : ℤ) := rfl
  have hy : Layout H L x t := by
    refine ⟨by simp [hx, hH], ?_, ?_⟩
    · intro i hi
      have hh : i < -3 := by rw [hH] at hi; omega
      simp (disch := omega) [hx, t, hz i (by omega : i < 0), show ¬0 < i by omega]
    · intro i
      by_cases hi : i < L
      · have h₁ : q65 H i ≤ 0 := by unfold q65; rw [hH]; omega
        have h₂ : q65 H i - 4 < -3 := by omega
        simp (disch := omega) [q66, hi, hx, t, show ¬0 < q65 H i by omega, hz (q65 H i - 4) (by omega : q65 H i - 4 < 0)]
      · have h₁ : 0 < q65 H i := by unfold q65; rw [hH]; omega
        simp (disch := omega) [q66, hi, hx, t, h₁, s, q115, t₀]
  obtain ⟨y, hy, hv, he⟩ := q76 H L x t (n : ℝ) hy (by simp [hx]) (by simp [hx])
    (by simp [hx]) (by simp [hx])
  let tail := q54 (-3) ++ q55 (-4)
  let u := q41 tail y
  have hh : y.h = H := by simpa using hy.head
  have hu : u = { y with
      a := (n : ℝ)
      t := Function.update y.t (H + -4) (n : ℝ) } := by
    have hv' : y.t (H - 3) = (n : ℝ) := hh ▸ hv
    simp [u, tail, q48, ← sub_eq_add_neg, hv', hh]
  refine ⟨u, ⟨fun r => u.t (H + q85 r), q120 d⟩, rfl, ⟨?_, ?_, fun _ => rfl, ?_⟩, ?_⟩
  · change u.h = H
    rw [hu]
    exact hh
  · change u.t (H + -4) = (n : ℝ)
    simp [hu]
  · intro j
    have heq : q65 H j ≠ H + -4 := by unfold q65; omega
    change u.t (q65 H j) = t (q65 H j)
    rw [hu]
    change Function.update y.t (H + -4) (n : ℝ) (q65 H j) = _
    rw [Function.update_of_ne heq]
    simpa [q66] using hy.rhs j
  · have hf := Exec.seq (Exec.straight q116 s) (Exec.seq he (Exec.straight tail y))
    simpa only [q117, q118, Nat.add_assoc] using hf

end
end OMA.Mo332061

namespace OMA.Mo332061

open OMA.S_mo_332061

noncomputable section


private def q122 (p : Routine) (q136 : List q84) : Routine := q136.foldr q109 p

private def q123 (n : ℕ) (q136 : List q84) (b : Bank) : Prop :=
  ∀ r ∈ q136, ∃ i < n, b.r r = (i : ℝ)

private def q124 (target : q84 → ℕ) (q136 : List q84) (b : Bank) : Prop :=
  ∀ r ∈ q136, b.r r = (target r : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma q125 (n : ℕ) (body : Routine) (P Q : Bank → Prop)
    (target : q84 → ℕ) (counters : q84 → Prop)
    (hsetP : ∀ b r v, counters r → (P (b.set r v) ↔ P b))
    (hsetQ : ∀ b r v, counters r → (Q (b.set r v) ↔ Q b))
    (q136 frozen : List q84) (hnodup : (q136 ++ frozen).Nodup)
    (hprotect : ∀ r ∈ q136 ++ frozen, counters r)
    (hbound : ∀ r ∈ q136, target r < n)
    (step : ∀ b, P b → q123 n (q136 ++ frozen) b →
      ∃ c, body.Rel n b c ∧ P c ∧ (∀ r, counters r → c.r r = b.r r) ∧
        (Q b ∨ q124 target (q136 ++ frozen) b → Q c))
    (b : Bank) (hb : P b) (hfixed : q123 n frozen b) :
    ∃ c, (q122 body q136).Rel n b c ∧ P c ∧
      (∀ r, counters r → r ∉ q136 → c.r r = b.r r) ∧
      (Q b ∨ q124 target frozen b → Q c) := by
  induction q136 generalizing frozen b with
  | nil => simpa [q122] using step b hb (by simpa using hfixed)
  | cons r rs ih =>
    have hp : counters r := hprotect r (by simp)
    have hrt : target r < n := hbound r (by simp)
    have hrnot : r ∉ rs ++ frozen := (List.nodup_cons.mp hnodup).1
    let Frame := fun c : Bank => ∀ j, counters j → j ∉ r :: rs → c.r j = b.r j
    let Inv := fun i c => P c ∧ Frame c ∧ (Q b ∨ (q124 target frozen b ∧ target r < i) → Q c)
    have h0 : Inv 0 (b.set r 0) := by
      refine ⟨(hsetP _ _ _ hp).mpr hb, ?_, ?_⟩
      · intro j _ hj
        exact Function.update_of_ne (by simp_all : j ≠ r) _ _
      · intro h
        apply (hsetQ _ _ _ hp).mpr
        exact h.resolve_right (by omega)
    have subNodup : (rs ++ r :: frozen).Nodup := by
      rw [← List.nodup_append_comm, List.cons_append]
      simpa [List.nodup_append_comm, and_comm] using hnodup
    have hmem (j : q84) : j ∈ (rs ++ r :: frozen) ↔ j ∈ (r :: rs) ++ frozen := by
      simp only [List.mem_append, List.mem_cons]
      tauto
    have subStep : ∀ b, P b → q123 n (rs ++ r :: frozen) b →
      ∃ c, body.Rel n b c ∧ P c ∧ (∀ r, counters r → c.r r = b.r r) ∧
        (Q b ∨ q124 target (rs ++ r :: frozen) b → Q c) := by
      intro b hb h
      obtain ⟨c, hc, hp, hf, hq⟩ := step b hb (fun j hj => h j ((hmem j).mpr hj))
      exact ⟨c, hc, hp, hf, fun h => hq (h.imp_right fun h j hj => h j ((hmem j).mpr hj))⟩
    have hs (i : ℕ) (hi : i < n) (s : Bank) (hs : Inv i s) (hri : s.r r = (i : ℝ)) :
        ∃ t, (q122 body rs).Rel n s t ∧ t.r r = (i : ℝ) ∧ Inv (i + 1) (t.set r (i + 1 : ℕ)) := by
      have hw : ∀ j ∈ frozen, s.r j = b.r j := by
        intro j hj
        apply hs.2.1 j (hprotect j (by simp [hj]))
        have hN := List.nodup_append.mp hnodup
        exact fun h => hN.2.2 j h j hj rfl
      have hfr : q123 n (r :: frozen) s := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨i, hi, hri⟩
        · rw [hw j hj]
          exact hfixed j hj
      obtain ⟨t, ht, htP, htFrame, htQ⟩ := ih (r :: frozen) subNodup
        (fun j hj => hprotect j ((hmem j).mp hj)) (fun j hj => hbound j (by simp [hj])) subStep s hs.1 hfr
      refine ⟨t, ht, (htFrame _ hp (by simp_all)).trans hri,
        (hsetP _ _ _ hp).mpr htP, ?_, ?_⟩
      · intro j hpr hj
        have h' : j ≠ r ∧ j ∉ rs := by simpa only [List.mem_cons, not_or] using hj
        rw [Bank.set_r, Function.update_of_ne h'.1, htFrame j hpr h'.2]
        exact hs.2.1 j hpr hj
      · intro h
        apply (hsetQ _ _ _ hp).mpr
        apply htQ
        rcases h with h | ⟨ha, hi'⟩
        · exact Or.inl (hs.2.2 (Or.inl h))
        · by_cases hi'' : target r < i
          · exact Or.inl (hs.2.2 (Or.inr ⟨ha, hi''⟩))
          · right
            intro j hj
            rcases List.mem_cons.mp hj with he | hj
            · subst j
              rw [hri, show i = target r by omega]
            · exact (hw j hj).trans (ha j hj)
    obtain ⟨c, hc, he⟩ := q112 n r (q122 body rs) b Inv h0 hs
    exact ⟨c, he, hc.1, hc.2.1, fun h => hc.2.2 (h.imp_right fun h => ⟨h, hrt⟩)⟩

@[simp] private lemma val_zero (n : ℝ) (r : q84 → ℝ) : (0 : Formula).val n r = 0 := rfl
@[simp] private lemma val_one (n : ℝ) (r : q84 → ℝ) : (1 : Formula).val n r = 1 := rfl
@[simp] private lemma val_size (n : ℝ) (r : q84 → ℝ) : Formula.size.val n r = n := rfl
@[simp] private lemma val_reg (n : ℝ) (r : q84 → ℝ) (j : q84) :
    (Formula.reg j).val n r = r j := rfl
@[simp] private lemma val_add (n : ℝ) (r : q84 → ℝ) (x y : Formula) :
    (x + y).val n r = x.val n r + y.val n r := rfl
@[simp] private lemma val_sub (n : ℝ) (r : q84 → ℝ) (x y : Formula) :
    (x - y).val n r = x.val n r - y.val n r := rfl
@[simp] private lemma val_mul (n : ℝ) (r : q84 → ℝ) (x y : Formula) :
    (x * y).val n r = x.val n r * y.val n r := rfl
@[simp] private lemma val_div (n : ℝ) (r : q84 → ℝ) (x y : Formula) :
    (x / y).val n r = x.val n r / y.val n r := rfl

private def q126 : ℕ → Formula
  | 0 => 0 | j + 1 => q126 j + 1

@[simp] private lemma val_lit (j : ℕ) (n : ℝ) (r : q84 → ℝ) : (q126 j).val n r = (j : ℝ) := by
  induction j with
  | zero => simp [q126]
  | succ j ih => simp [q126, ih]

private def q127 : Formula := q126 2 * .size + q126 5
private def q128 (b : Fin 3) (index : Formula) : Formula := q127 + q126 b.val * .size + index
private def q129 {n : ℕ} (b : Fin 3) (i : Fin n) : ℕ := q113 n + b.val * n + i.val
private def q130 {n : ℕ} (d : Coordinates ℝ n) (b : Fin 3) (i : Fin n) : ℝ :=
  ![d.x, d.y, d.z] b i
private def q131 {n : ℕ} (d : Coordinates ℝ n) (b : Bank) : Prop :=
  ∀ block i, b.m (q129 block i) = q130 d block i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma q132 {n : ℕ} (d : Coordinates ℝ n) (b : Bank) (h : b.m = q120 d) : q131 d b := by
  intro block i
  have hp : q65 (q114 n) (q129 block i) = 1 + (block.val : ℤ) * (n : ℤ) + (i.val : ℤ) := by
    simp [q65, q114, q129]; ring
  rw [h, q120, hp, if_pos (by positivity)]
  have he : (1 + (block.val : ℤ) * (n : ℤ) + (i.val : ℤ)).toNat = block.val * n + i.val + 1 := by
    rw [show 1 + (block.val : ℤ) * (n : ℤ) + (i.val : ℤ) = ((block.val * n + i.val + 1 : ℕ) : ℤ) by
      push_cast; ring]
    exact Int.toNat_natCast _
  have hi := i.isLt
  unfold initialState
  dsimp only
  have hnon : 0 ≤ 1 + (block.val : ℤ) * (n : ℤ) + (i.val : ℤ) := by positivity
  rw [if_neg (not_lt.mpr hnon), he]
  fin_cases block <;> simp [q130]
  all_goals split_ifs <;> first | rfl | omega

private lemma q133 {n : ℕ} (d : Coordinates ℝ n) (b : Bank) (hb : q131 d b)
    (q135 : q84) (q : Fin 3) (i : Fin n) (f : Formula) (hf : f.val n b.r = (i.val : ℝ)) :
    (q98 q135 (q128 q f)).Rel n b (b.set q135 (q130 d q i)) := by
  rw [← hb]
  apply q99 _ _ _ _ (q129 q i)
  · simp [q128, q127, q129, q113, hf, Nat.cast_add, Nat.cast_mul]
  · have hi := i.isLt
    fin_cases q <;> simp [q129, q113, q95] <;> omega

private def q134 (j : Fin 10) : q84 := ⟨j.val + 1, by omega⟩
private def q135 (j : Fin 15) : q84 := ⟨j.val + 20, by omega⟩
private def q136 : List q84 := (List.finRange 10).map q134
private def q137 : q84 := 0
private def q138 : q84 := 11
private def q139 : q84 := 12
private def q140 : q84 := 13
private def q141 : q84 := 14
private def q142 : q84 := 15
private def q143 : q84 := 16

private def q144 (j : Fin 15) : Fin 3 × (Fin 4 ⊕ Option (Fin 10)) :=
  ![(0, .inl 0), (0, .inl 1), (0, .inl 2), (0, .inl 3),
    (1, .inr (some 0)), (1, .inr (some 1)), (1, .inr (some 2)), (1, .inr (some 3)),
    (2, .inr (some 4)), (2, .inr (some 5)), (2, .inr (some 6)), (2, .inr (some 7)),
    (0, .inr none), (1, .inr (some 8)), (2, .inr (some 9))] j

private def q145 : Fin 4 ⊕ Option (Fin 10) → Formula
  | .inl j => q126 j.val
  | .inr none => .reg q137
  | .inr (some j) => .reg (q134 j)

private def q146 {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (u : Fin 10 → Fin n) :
    Fin 4 ⊕ Option (Fin 10) → Fin n
  | .inl j => first hn j
  | .inr none => i
  | .inr (some j) => u j

private def q147 (l : List (Fin 15)) : Routine :=
  l.foldr (fun j p => (q98 (q135 j) (q128 (q144 j).1 (q145 (q144 j).2))).seq p) q90

private lemma q148 {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n) (i : Fin n) (u : Fin 10 → Fin n)
    (l : List (Fin 15)) (hl : l.Nodup) (b : Bank) (hb : q131 d b)
    (hrow : b.r q137 = (i.val : ℝ)) (hdigit : ∀ j, b.r (q134 j) = ((u j).val : ℝ)) :
    ∃ c, (q147 l).Rel n b c ∧ c.m = b.m ∧
      (∀ r, r ∉ l.map q135 → c.r r = b.r r) ∧
      (∀ j ∈ l, c.r (q135 j) = q130 d (q144 j).1 (q146 hn i u (q144 j).2)) := by
  induction l generalizing b with
  | nil => exact ⟨b, q91 _ _, rfl, by simp, by simp⟩
  | cons j l ih =>
    let v := q130 d (q144 j).1 (q146 hn i u (q144 j).2)
    let b' := b.set (q135 j) v
    have he (k : Fin 4 ⊕ Option (Fin 10)) :
        (q145 k).val n b.r = ((q146 hn i u k).val : ℝ) := by
      rcases k with k | (_ | k) <;> simp [q145, q146, first, hrow, hdigit]
    have hget : (q98 (q135 j) (q128 (q144 j).1 (q145 (q144 j).2))).Rel n b b' :=
      q133 d b hb _ _ _ _ (he (q144 j).2)
    have hsame (r : q84) (h : r.val < 20) : b'.r r = b.r r := by
      rw [Bank.set_r, Function.update_of_ne]
      intro h'
      have hh := congrArg Fin.val h'
      change r.val = j.val + 20 at hh
      omega
    obtain ⟨c, hc, hm, hf, hv⟩ := ih (List.nodup_cons.mp hl).2 b' hb
      ((hsame _ (by decide)).trans hrow) (fun k => (hsame _ (by change k.val + 1 < 20; omega)).trans (hdigit k))
    refine ⟨c, hget.seq hc, hm, ?_, ?_⟩
    · intro r hr
      have h' : r ≠ q135 j ∧ r ∉ l.map q135 := by simpa only [List.map_cons, List.mem_cons, not_or] using hr
      exact (hf r h'.2).trans (Function.update_of_ne h'.1 _ _)
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · rw [hf (q135 k)]
        · simp [b', v]
        · simp only [List.mem_map, not_exists, not_and]
          intro h hmem heq
          have he := congrArg Fin.val heq
          change h.val + 20 = k.val + 20 at he
          have he' : h = k := Fin.ext (by omega)
          exact (List.nodup_cons.mp hl).1 (he' ▸ hmem)
      · exact hv k hk


private def q149 (i : Fin 4) : Fin 10 := Fin.castLE (by decide : 4 ≤ 10) i
private def q150 (i : Fin 4) : Fin 10 := ⟨i.val + 4, by omega⟩
private def q151 (i : Fin 4) : Fin 15 := Fin.castLE (by decide : 4 ≤ 15) i
private def q152 (i : Fin 4) : Fin 15 := ⟨i.val + 4, by omega⟩
private def q153 (i : Fin 4) : Fin 15 := ⟨i.val + 8, by omega⟩
private def q154 (i : Fin 10) : Formula := .reg (q134 i)
private def q155 (i : Fin 15) : Formula := .reg (q135 i)
private def q156 (i : Fin 4) : Formula := q155 (q151 i)
private def q157 (i : Fin 4) : Formula := q155 (q152 i)
private def q158 (i : Fin 4) : Formula := q155 (q153 i)

private def q159 (f : Fin 4 → Formula) : Formula :=
  (f 0 - f 1) * (f 0 - f 2) * (f 0 - f 3) * (f 1 - f 2) * (f 1 - f 3) * (f 2 - f 3)

private def q160 : Guard := .zero (q159 (q154 ∘ q149) * q159 (q154 ∘ q150))

private lemma q161 (f : Fin 4 → Formula) (n : ℕ) (b : Bank) :
    (q159 f).val n b.r ≠ 0 ↔ Function.Injective (fun i => (f i).val n b.r) := by
  simp only [q159, val_mul, val_sub, mul_ne_zero_iff, sub_ne_zero]
  constructor
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro h
    repeat' first | constructor | exact h.ne (by decide)

private lemma q162 (n : ℕ) (s : Bank) (u : Fin 10 → Fin n)
    (hu : ∀ i, s.r (q134 i) = ((u i).val : ℝ)) :
    ¬ q160.valid n s ↔ Function.Injective (u ∘ q149) ∧ Function.Injective (u ∘ q150) := by
  simp only [q160, Guard.valid, val_mul, mul_ne_zero_iff, q161, Function.comp_apply,
    q154, val_reg, hu]
  constructor
  · intro h
    exact ⟨fun _ _ h' => h.1 (congrArg (fun j : Fin n => (j.val : ℝ)) h'),
      fun _ _ h' => h.2 (congrArg (fun j : Fin n => (j.val : ℝ)) h')⟩
  · intro h
    exact ⟨fun _ _ h' => h.1 (Fin.ext (Nat.cast_injective h')),
      fun _ _ h' => h.2 (Fin.ext (Nat.cast_injective h'))⟩

private def q163 (x y : Fin 4 → Formula) : Formula :=
  (x 1 - x 0) * (y 2 - y 0) - (x 2 - x 0) * (y 1 - y 0)

private def q164 (x y z : Formula) : Formula :=
  (z - q158 0) * q163 q156 q157 - (x - q156 0) * q163 q158 q157 - (y - q157 0) * q163 q156 q158

private def q165 : Formula :=
  let a := q164 (q156 3) (q157 3) (q158 3)
  let b := q164 (q155 12) (q155 13) (q155 14)
  a * a + b * b

private def q166 := q163 q158 q157 / q163 q156 q157
private def q167 := q163 q156 q158 / q163 q156 q157
private def q168 := q158 0 - q166 * q156 0 - q167 * q157 0

private def q169 : List (q84 × Formula) :=
  [(q138, q165), (q139, q166), (q140, q167), (q141, q168), (q142, q154 8), (q143, q154 9)]

private def q170 (l : List (q84 × Formula)) : Routine :=
  l.foldr (fun (r, e) p => (q93 r e).seq p) q90

private def Bank.q170 (n : ℕ) (l : List (q84 × Formula)) (s : Bank) : Bank :=
  l.foldl (fun s (r, e) => s.set r (e.val n s.r)) s

private lemma q171 (n : ℕ) (l : List (q84 × Formula)) (s : Bank) :
    (q170 l).Rel n s (s.q170 n l) := by
  induction l generalizing s with
  | nil => exact q91 _ _
  | cons a l ih =>
    rcases a with ⟨r, e⟩
    exact (q94 n s r e).seq (ih _)

private def q172 : Routine := q170 q169
private def q173 : Routine := q102 (.lt (.reg q138) 0) q172
  (q102 (.lt q165 (.reg q138)) q172 q90)
private def q174 : Routine := q147 (List.finRange 15)
private def q175 : Routine := q102 q160 q90 (q174.seq q173)

private def q176 {n : ℕ} (hn : 4 ≤ n) (q r : Equiv.Perm (Fin n)) (i : Fin n) : Fin 10 → Fin n :=
  ![q (first hn 0), q (first hn 1), q (first hn 2), q (first hn 3),
    r (first hn 0), r (first hn 1), r (first hn 2), r (first hn 3), q i, r i]

private lemma q177 {n : ℕ} (hn : 4 ≤ n) (q r : Equiv.Perm (Fin n)) (i : Fin n) :
    q176 hn q r i ∘ q149 = q32 hn q := by
  funext j
  fin_cases j <;> rfl

private lemma q178 {n : ℕ} (hn : 4 ≤ n) (q r : Equiv.Perm (Fin n)) (i : Fin n) :
    q176 hn q r i ∘ q150 = q32 hn r := by
  funext j
  fin_cases j <;> rfl

private lemma q179 (j : Fin 10) : q134 j ∈ q136 := by simp [q136]
private lemma q180 : Function.Injective q134 := by
  intro j k h
  apply Fin.ext
  have h' := congrArg Fin.val h
  change j.val + 1 = k.val + 1 at h'
  omega

private def q181 {n : ℕ} (t : Fin 10 → Fin n) (r : q84) : ℕ :=
  if h : ∃ j, q134 j = r then (t (Classical.choose h)).val else 0

private lemma q182 {n : ℕ} (t : Fin 10 → Fin n) (k : Fin 10) : q181 t (q134 k) = (t k).val := by
  unfold q181
  rw [dif_pos ⟨k, rfl⟩, q180 (Classical.choose_spec (p := fun j => q134 j = q134 k) (⟨k, rfl⟩ : ∃ j, q134 j = q134 k))]

private def q183 (r : q84) : Prop := 0 < r.val ∧ r.val ≤ 10
private def q184 (r : q84) : Prop := r.val ≤ 16

private lemma q185 (s t : Bank) (hf : ∀ r, r ∉ (List.finRange 15).map q135 → t.r r = s.r r)
    {r : q84} (hr : q184 r) : t.r r = s.r r := by
  apply hf
  simp only [List.mem_map, not_exists, not_and]
  intro j _ hj
  have he := congrArg Fin.val hj
  change j.val + 20 = r.val at he
  unfold q184 at hr
  omega

private lemma q186 (j : Fin 10) : q183 (q134 j) := by
  unfold q183 q134
  dsimp
  omega

private lemma q187 {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n) (i : Fin n) (u : Fin 10 → Fin n)
    (s : Bank) (hs : ∀ j, s.r (q135 j) = q130 d (q144 j).1 (q146 hn i u (q144 j).2)) :
    (fun j => (q156 j).val n s.r) = d.x ∘ first hn ∧
    (fun j => (q157 j).val n s.r) = d.y ∘ u ∘ q149 ∧
    (fun j => (q158 j).val n s.r) = d.z ∘ u ∘ q150 ∧
    (q155 12).val n s.r = d.x i ∧ (q155 13).val n s.r = d.y (u 8) ∧
    (q155 14).val n s.r = d.z (u 9) := by
  refine ⟨?_, ?_, ?_, hs 12, hs 13, hs 14⟩ <;> funext j <;> fin_cases j <;>
    first | exact hs _

private lemma q188 {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n) (i : Fin n) (u : Fin 10 → Fin n)
    (s : Bank) (hs : ∀ j, s.r (q135 j) = q130 d (q144 j).1 (q146 hn i u (q144 j).2))
    (e f : q0 n) (he : e.toFun = u ∘ q149) (hf : f.toFun = u ∘ q150) :
    q165.val n s.r = q31 d hn e f i (u 8) (u 9) ∧
    q166.val n s.r = (q29 d hn e f).a ∧ q167.val n s.r = (q29 d hn e f).b ∧
    q168.val n s.r = (q29 d hn e f).c := by
  obtain ⟨hx, hy, hz, h₁, h₂, h₃⟩ := q187 d hn i u s hs
  have hx' (j) := congrFun hx j
  have hy' (j) := congrFun hy j
  have hz' (j) := congrFun hz j
  have he' : (⇑e : Fin 4 → Fin n) = u ∘ q149 := he
  have hf' : (⇑f : Fin 4 → Fin n) = u ∘ q150 := hf
  simp only [q165, q166, q167, q168, q164, q163, val_add, val_sub, val_mul, val_div,
    q31, q29, q22, q2, q30, q1, hx', hy', hz', h₁, h₂, h₃, he', hf', pow_two]
  trivial


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma q189 (n : ℕ) (s : Bank) :
    let t := s.q170 n q169
    t.m = s.m ∧ (∀ r : q84, r.val < 11 → t.r r = s.r r) ∧
    t.r q138 = q165.val n s.r ∧ t.r q139 = q166.val n s.r ∧ t.r q140 = q167.val n s.r ∧
    t.r q141 = q168.val n s.r ∧ t.r q142 = s.r (q134 8) ∧ t.r q143 = s.r (q134 9) := by
  dsimp only [Bank.q170, q169, List.foldl_cons, List.foldl_nil]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hne (r : q84) (hr : 11 ≤ r.val) : j ≠ r := by
      intro h; rw [h] at hj; omega
    simp only [Bank.set_r, Function.update_of_ne (hne q138 (by decide)),
      Function.update_of_ne (hne q139 (by decide)),
      Function.update_of_ne (hne q140 (by decide)),
      Function.update_of_ne (hne q141 (by decide)),
      Function.update_of_ne (hne q142 (by decide)),
      Function.update_of_ne (hne q143 (by decide))]
  all_goals
    simp (disch := decide) only [Bank.set_r, Function.update_self, Function.update_of_ne,
      q166, q167, q168, q163, val_sub, val_mul, val_div,
      q156, q157, q158, q155, q154, val_reg]

private def q190 {n : ℕ} (p : Plane ℝ) (j k : Fin n) (b : Bank) : Prop :=
  b.r q139 = p.a ∧ b.r q140 = p.b ∧ b.r q141 = p.c ∧
  b.r q142 = (j.val : ℝ) ∧ b.r q143 = (k.val : ℝ)

private def q191 {n : ℕ} (S : ℝ) (p : Plane ℝ) (j k : Fin n) (b : Bank) : Prop :=
  b.r q138 = S ∧ q190 p j k b

private def q192 {n : ℕ} (d : Coordinates ℝ n) (m : ℕ → ℝ) (i : Fin n)
    (S : ℝ) (p : Plane ℝ) (j k : Fin n) (b : Bank) : Prop :=
  b.m = m ∧ q131 d b ∧ b.r q137 = (i.val : ℝ) ∧
    (b.r q138 < 0 ∨ S < b.r q138 ∨ q191 S p j k b)

private lemma q193 (r : q84) (hr : q183 r) (s : q84) (hs : s.val = 0 ∨ 11 ≤ s.val) : s ≠ r := by
  intro h
  rw [h] at hs
  unfold q183 at hr
  omega

private lemma q194 {n : ℕ} (S : ℝ) (p : Plane ℝ) (j k : Fin n) (b : Bank)
    (r : q84) (v : ℝ) (hr : q183 r) : q191 S p j k (b.set r v) ↔ q191 S p j k b := by
  have hn := q193 r hr
  simp only [q191, q190, Bank.set_r, Function.update_of_ne (hn q138 (by decide)),
    Function.update_of_ne (hn q139 (by decide)),
    Function.update_of_ne (hn q140 (by decide)),
    Function.update_of_ne (hn q141 (by decide)),
    Function.update_of_ne (hn q142 (by decide)),
    Function.update_of_ne (hn q143 (by decide))]

private lemma q195 {n : ℕ} (d : Coordinates ℝ n) (m : ℕ → ℝ) (i : Fin n)
    (S : ℝ) (p : Plane ℝ) (j k : Fin n) (b : Bank) (r : q84) (v : ℝ) (hr : q183 r) :
    q192 d m i S p j k (b.set r v) ↔ q192 d m i S p j k b := by
  have hn := q193 r hr
  simp only [q192, q131, Bank.set_m, Bank.set_r,
    Function.update_of_ne (hn q137 (by decide)), Function.update_of_ne (hn q138 (by decide)), q194 _ _ _ _ _ _ _ hr]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem q196 {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n)
    (q r : Equiv.Perm (Fin n)) (hw : q33 d hn q r) (m : ℕ → ℝ) (i : Fin n) (b : Bank) :
    let S := q31 d hn (q32 hn q) (q32 hn r) i (q i) (r i)
    let p := q29 d hn (q32 hn q) (q32 hn r)
    let P := q192 d m i S p (q i) (r i)
    let Q := q191 S p (q i) (r i)
    let target := q181 (q176 hn q r i)
    P b → q123 n q136 b →
      ∃ c, q175.Rel n b c ∧ P c ∧ (∀ j, q183 j → c.r j = b.r j) ∧
        (Q b ∨ q124 target q136 b → Q c) := by
  classical
  dsimp only
  let E := q32 hn q
  let F := q32 hn r
  let S := q31 d hn E F i (q i) (r i)
  let p := q29 d hn E F
  let P := q192 d m i S p (q i) (r i)
  let Q := q191 S p (q i) (r i)
  let goal := q176 hn q r i
  change P b → q123 n q136 b → ∃ c, q175.Rel n b c ∧ P c ∧
    (∀ j, q183 j → c.r j = b.r j) ∧ (Q b ∨ q124 (q181 goal) q136 b → Q c)
  intro hp hrange
  obtain ⟨u, hu⟩ : ∃ u : Fin 10 → Fin n, ∀ j, b.r (q134 j) = ((u j).val : ℝ) := by
    have h (j : Fin 10) : ∃ k : Fin n, b.r (q134 j) = (k.val : ℝ) := by
      obtain ⟨k, hk, h⟩ := hrange _ (q179 j)
      exact ⟨⟨k, hk⟩, h⟩
    exact ⟨fun j => Classical.choose (h j), fun j => Classical.choose_spec (h j)⟩
  have matchDigits : q124 (q181 goal) q136 b → u = goal := by
    intro h
    funext j
    apply Fin.ext
    apply Nat.cast_injective (R := ℝ)
    exact (hu j).symm.trans ((h _ (q179 j)).trans (by rw [q182]))
  have goalY : goal ∘ q149 = E := q177 hn q r i
  have goalZ : goal ∘ q150 = F := q178 hn q r i
  by_cases hv : q160.valid n b
  · refine ⟨b, q103 hv (q91 _ _), hp, fun _ _ => rfl, ?_⟩
    rintro (h | hm)
    · exact h
    · have hinj : ¬q160.valid n b := (q162 n b u hu).mpr (by
        rw [matchDigits hm, goalY, goalZ]
        exact ⟨E.injective, F.injective⟩)
      exact (hinj hv).elim
  let e : q0 n := ⟨u ∘ q149, ((q162 n b u hu).mp hv).1⟩
  let f : q0 n := ⟨u ∘ q150, ((q162 n b u hu).mp hv).2⟩
  obtain ⟨s, hs, hmem, hframe, hvals⟩ := q148 d hn i u (List.finRange 15)
    (List.nodup_finRange _) b hp.2.1 hp.2.2.1 hu
  have same (j : q84) (hj : q184 j) : s.r j = b.r j := q185 b s hframe hj
  have hold : s.r q138 = b.r q138 := same _ (by unfold q184; decide)
  have hq : Q s ↔ Q b := by
    simp only [Q, q191, q190, hold, same q139 (by unfold q184; decide),
      same q140 (by unfold q184; decide),
      same q141 (by unfold q184; decide),
      same q142 (by unfold q184; decide),
      same q143 (by unfold q184; decide)]
  obtain ⟨hsco, ha, hb, hc⟩ := q188 d hn i u s (fun j => hvals j (by simp)) e f rfl rfl
  let V := q31 d hn e f i (u 8) (u 9)
  have hle : S ≤ V := by
    by_cases h : (e, f, u 8, u 9) = (E, F, q i, r i)
    · simpa [S, V] using congrArg (fun h : q0 n × q0 n × Fin n × Fin n =>
        q31 d hn h.1 h.2.1 i h.2.2.1 h.2.2.2) h.symm |>.le
    · exact (hw i e f _ _ h).le
  have heq : V = S → (e, f, u 8, u 9) = (E, F, q i, r i) := by
    intro h
    by_contra hh
    exact (hw i e f _ _ hh).ne h.symm
  have hmatch : q124 (q181 goal) q136 b → V = S := by
    intro h
    have he : e = E := Function.Embedding.ext fun j => congrFun ((congrArg (· ∘ q149) (matchDigits h)).trans goalY) j
    have hf : f = F := Function.Embedding.ext fun j => congrFun ((congrArg (· ∘ q150) (matchDigits h)).trans goalZ) j
    rw [show V = q31 d hn e f i (u 8) (u 9) from rfl, he, hf, matchDigits h]
    rfl
  have hsco' : q165.val n s.r = V := hsco
  have hkeep (z : q84) (hz : q183 z) : s.r z = b.r z := same _ (by unfold q183 q184 at *; omega)
  have hrow : s.r q137 = (i.val : ℝ) := (same _ (by unfold q184; decide)).trans hp.2.2.1
  have hS : 0 ≤ S := by unfold S q31; positivity
  let t := s.q170 n q169
  obtain ⟨hmt, hft, htScore, htA, htB, htC, htY, htZ⟩ := q189 n s
  have hscore : t.r q138 = V := htScore.trans hsco'
  have htr : ∀ j : q84, j.val < 11 → t.r j = s.r j := hft
  have htQ (he : V = S) : Q t := by
    have heq' : e = E ∧ f = F ∧ u 8 = q i ∧ u 9 = r i := by
      simpa only [Prod.mk.injEq] using heq he
    obtain ⟨he₁, he₂, he₃, he₄⟩ := heq'
    refine ⟨hscore.trans he, ?_, ?_, ?_, ?_, ?_⟩
    · exact htA.trans (by simpa only [he₁, he₂] using ha)
    · exact htB.trans (by simpa only [he₁, he₂] using hb)
    · exact htC.trans (by simpa only [he₁, he₂] using hc)
    · exact htY.trans ((hkeep _ (q186 _)).trans (by rw [hu, he₃]))
    · exact htZ.trans ((hkeep _ (q186 _)).trans (by rw [hu, he₄]))
  have htAll (better : b.r q138 < 0 ∨ V < b.r q138) :
      P t ∧ (∀ j, q183 j → t.r j = b.r j) ∧ (Q b ∨ q124 (q181 goal) q136 b → Q t) := by
    refine ⟨⟨hmt.trans (hmem.trans hp.1), ?_, (htr _ (by decide)).trans hrow, ?_⟩, ?_, ?_⟩
    · intro k j
      rw [hmt, hmem]
      exact hp.2.1 k j
    · by_cases he : V = S
      · exact Or.inr (Or.inr (htQ he))
      · exact Or.inr (Or.inl (hscore ▸ lt_of_le_of_ne hle (Ne.symm he)))
    · intro j hj
      exact (htr j (by unfold q183 at hj; omega)).trans (hkeep j hj)
    · rintro (h | h)
      · rcases better with h' | h'
        · exact (not_lt_of_ge hS (h.1 ▸ h')).elim
        · exact (not_lt_of_ge hle (h.1 ▸ h')).elim
      · exact htQ (hmatch h)
  have heArm : q172.Rel n s t := q171 n _ s
  by_cases hneg : b.r q138 < 0
  · have hi : q173.Rel n s t := q103 (g := .lt (.reg q138) 0)
        (by simpa [Guard.valid, hold] using hneg) heArm
    exact ⟨t, q104 hv (hs.seq hi), htAll (Or.inl hneg)⟩
  by_cases hlt : V < b.r q138
  · have hi : q173.Rel n s t := q104 (g := .lt (.reg q138) 0)
        (by simpa [Guard.valid, hold] using hneg) (q103 (g := .lt q165 (.reg q138))
          (by simpa [Guard.valid, hold, hsco'] using hlt) heArm)
    exact ⟨t, q104 hv (hs.seq hi), htAll (Or.inr hlt)⟩
  have himp : q173.Rel n s s := q104 (g := .lt (.reg q138) 0)
    (by simpa [Guard.valid, hold] using hneg) (q104 (g := .lt q165 (.reg q138))
      (by simpa [Guard.valid, hold, hsco'] using hlt) (q91 _ _))
  refine ⟨s, q104 hv (hs.seq himp), ⟨hmem.trans hp.1, ?_, hrow, ?_⟩, hkeep, ?_⟩
  · intro k j
    rw [hmem]
    exact hp.2.1 k j
  · change s.r q138 < 0 ∨ S < s.r q138 ∨ Q s
    rw [hold, hq]
    exact hp.2.2.2
  · rw [hq]
    rintro (h | h)
    · exact h
    · rcases hp.2.2.2 with hh | hh | hh
      · exact False.elim (hneg hh)
      · exact False.elim (hlt ((hmatch h).symm ▸ hh))
      · exact hh


private def q197 : Routine := (q93 q138 (0 - 1)).seq (q122 q175 q136)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem q198 {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n)
    (q r : Equiv.Perm (Fin n)) (hw : q33 d hn q r) (i : Fin n) (b : Bank)
    (hb : q131 d b) (hi : b.r q137 = (i.val : ℝ)) :
    ∃ c, q197.Rel n b c ∧ c.m = b.m ∧ c.r q137 = (i.val : ℝ) ∧
      q190 (q29 d hn (q32 hn q) (q32 hn r)) (q i) (r i) c := by
  let S := q31 d hn (q32 hn q) (q32 hn r) i (q i) (r i)
  let p := q29 d hn (q32 hn q) (q32 hn r)
  let P := q192 d b.m i S p (q i) (r i)
  let Q := q191 S p (q i) (r i)
  let u := b.set q138 (-1)
  have he : (q93 q138 (0 - 1)).Rel n b u := by
    simpa [u] using q94 n b q138 (0 - 1)
  have hu : P u := by
    refine ⟨rfl, hb, ?_, Or.inl ?_⟩
    · simpa [u, Function.update_of_ne (by decide : q137 ≠ q138)] using hi
    · norm_num [u]
  have hD (j : q84) (hj : j ∈ q136) : ∃ k, q134 k = j := by
    simpa [q136] using hj
  obtain ⟨v, hRel, hv, _, hQ⟩ := q125 n q175 P Q (q181 (q176 hn q r i)) q183
    (q195 d b.m i S p _ _) (q194 S p _ _) q136 [] (by decide)
    (by intro j hj; obtain ⟨k, rfl⟩ := hD j (by simpa using hj); exact q186 k)
    (by intro j hj; obtain ⟨k, rfl⟩ := hD j hj; rw [q182]; exact (q176 hn q r i k).isLt)
    (by simpa using q196 d hn q r hw b.m i) u hu (by simp [q123])
  exact ⟨v, he.seq hRel, hv.1, hv.2.2.1, (hQ (Or.inr (by simp [q124]))).2⟩

private def q199 (j : Fin 6) : Formula × Formula :=
  ![(q127 - q126 2, 1), (q127 - q126 3, .reg q139), (q127 - q126 4, .reg q140),
    (q127 - q126 5, .reg q141), (q127 - q126 6 - .reg q137, .reg q142),
    (q127 - q126 6 - .size - .reg q137, .reg q143)] j

private def q200 {n : ℕ} (i : Fin n) (j : Fin 6) : ℕ :=
  ![2 * n + 3, 2 * n + 2, 2 * n + 1, 2 * n, 2 * n - 1 - i.val, n - 1 - i.val] j

private def q201 {n : ℕ} (p : Plane ℝ) (q r : Equiv.Perm (Fin n)) (i : Fin n) (j : Fin 6) : ℝ :=
  ![1, p.a, p.b, p.c, ((q i).val : ℝ), ((r i).val : ℝ)] j

private def q202 (l : List (Fin 6)) : Routine :=
  l.foldr (fun j c => (q100 (q199 j).1 (q199 j).2).seq c) q90

private lemma q203 {n : ℕ} (i : Fin n) (j : Fin 6) : q200 i j < q113 n := by
  fin_cases j <;> simp [q200, q113] <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma q204 {n : ℕ} (i i' : Fin n) (j j' : Fin 6)
    (h : q200 i j = q200 i' j') : j = j' ∧ (j.val < 4 ∨ i = i') := by
  have hi := i.isLt
  have hi' := i'.isLt
  fin_cases j <;> fin_cases j' <;> simp [q200, Fin.ext_iff] at * <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma q205 {n : ℕ} (p : Plane ℝ) (q r : Equiv.Perm (Fin n)) (i : Fin n) (b : Bank)
    (hi : b.r q137 = (i.val : ℝ)) (hb : q190 p (q i) (r i) b) (j : Fin 6) :
    (q199 j).1.val n b.r = (q200 i j : ℝ) ∧ (q199 j).2.val n b.r = q201 p q r i j := by
  obtain ⟨ha, hb, hc, hy, hz⟩ := hb
  have hn := i.isLt
  have hx : 1 + i.val ≤ 2 * n := by omega
  have hy' : i.val ≤ 2 * n - 1 := by omega
  have hz' : i.val ≤ n - 1 := by omega
  have h₁ : 1 ≤ n := by omega
  have h₂ : 1 ≤ 2 * n := by omega
  fin_cases j <;> simp [q199, q127, q200, q201, hi, ha, hb, hc, hy, hz,
    Nat.cast_add, Nat.cast_mul, Nat.cast_sub, hy', hz', h₁, h₂] <;> ring

private lemma q206 {n : ℕ} (p : Plane ℝ) (q r : Equiv.Perm (Fin n)) (i : Fin n)
    (l : List (Fin 6)) (lN : l.Nodup) (b : Bank)
    (hi : b.r q137 = (i.val : ℝ)) (hb : q190 p (q i) (r i) b) :
    ∃ c, (q202 l).Rel n b c ∧ c.r = b.r ∧
      (∀ a, a ∉ l.map (q200 i) → c.m a = b.m a) ∧
      (∀ j ∈ l, c.m (q200 i j) = q201 p q r i j) := by
  induction l generalizing b with
  | nil => exact ⟨b, q91 _ _, rfl, by simp, by simp⟩
  | cons j l ih =>
    let x := q200 i j
    let v := q201 p q r i j
    let s := b.put x v
    obtain ⟨ha, hv⟩ := q205 p q r i b hi hb j
    have bound : x ≤ q95 n := by have hh := q203 i j; unfold q113 at hh; unfold q95; omega
    have hRel : (q100 (q199 j).1 (q199 j).2).Rel n b s := by
      simpa only [s, v, hv] using q101 n b (q199 j).1 (q199 j).2 x ha bound
    obtain ⟨t, hRel', ht, h₁, h₂⟩ := ih (List.nodup_cons.mp lN).2 s hi hb
    refine ⟨t, hRel.seq hRel', ht, ?_, ?_⟩
    · intro a h
      have h' : a ≠ x ∧ a ∉ l.map (q200 i) := by simpa only [List.map_cons, List.mem_cons, not_or] using h
      exact (h₁ a h'.2).trans (Function.update_of_ne h'.1 _ _)
    · intro k hk
      apply List.mem_cons.mp at hk
      rcases hk with rfl | hk
      · rw [h₁]
        · simp [s, x, v]
        · simp only [List.mem_map, not_exists, not_and]
          intro h hmem heq
          exact (List.nodup_cons.mp lN).1 ((q204 i i h k heq).1 ▸ hmem)
      · exact h₂ k hk

private def q207 : Routine := q109 q137 (q197.seq (q202 (List.finRange 6)))

private def q208 {n : ℕ} (d : Coordinates ℝ n) (p : Plane ℝ) (q r : Equiv.Perm (Fin n))
    (k : ℕ) (b : Bank) : Prop :=
  q131 d b ∧ ∀ (i : Fin n), i.val < k → ∀ j, b.m (q200 i j) = q201 p q r i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem q209 {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n) (q r : Equiv.Perm (Fin n))
    (hw : q33 d hn q r) (b : Bank) (hb : q131 d b) :
    ∃ c, q207.Rel n b c ∧
      q208 d (q29 d hn (q32 hn q) (q32 hn r)) q r n c := by
  let p := q29 d hn (q32 hn q) (q32 hn r)
  suffices ∃ c, q208 d p q r n c ∧ q207.Rel n b c by
    obtain ⟨c, hc, h⟩ := this
    exact ⟨c, h, hc⟩
  apply q112 (Inv := q208 d p q r)
  · exact ⟨hb, by intro i hi; omega⟩
  intro j hj s hs hr
  let i : Fin n := ⟨j, hj⟩
  obtain ⟨t, ht, hm, hi, ho⟩ := q198 d hn q r hw i s hs.1 hr
  obtain ⟨u, hRel, hu, hkeep, hOut⟩ := q206 p q r i (List.finRange 6)
    (List.nodup_finRange _) t hi ho
  refine ⟨u, ht.seq hRel, by rw [hu]; exact hi, ?_, ?_⟩
  · intro l k
    change u.m (q129 l k) = q130 d l k
    rw [hkeep, hm]
    · exact hs.1 l k
    · simp only [List.mem_map, not_exists, not_and]
      intro a _ h
      have h' := q203 i a
      unfold q129 at h
      omega
  · intro k hk l
    change u.m (q200 k l) = q201 p q r k l
    by_cases h : q200 k l ∈ (List.finRange 6).map (q200 i)
    · obtain ⟨a, ha, he⟩ := List.mem_map.mp h
      rw [← he, hOut _ ha]
      obtain ⟨rfl, hl | hik⟩ := q204 i k a l he
      · fin_cases a <;> simp [q201] at *
      · rw [hik]
    · have hki : k ≠ i := by
        intro h'
        apply h
        rw [h']
        exact List.mem_map.mpr ⟨l, by simp, rfl⟩
      have hk' : k.val < j := by
        have he : k.val ≠ j := fun h => hki (Fin.ext h)
        omega
      rw [hkeep _ h, hm, hs.2 k hk' l]

private def q210 : Code := .seq q117 q207.code
private def q211 (n : ℕ) : ℕ := q118 n + q207.gas n + 1

private theorem q212 : ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n ≥ N, k * q211 n < n.factorial ^ 2 := by
  intro k _
  obtain ⟨c, d, h⟩ := q88 (q88 q119 q207.poly) (q89 1)
  have hpow (n : ℕ) : n + 1 ≤ 2 ^ n := by
    simpa using Nat.choose_succ_le_two_pow n 1
  have hfac := Nat.eventually_mul_pow_lt_factorial_sub (k * c) (2 ^ d) 0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfac
  refine ⟨N, fun n hn => ?_⟩
  calc
    k * q211 n ≤ k * (c * (n + 1)^d) := Nat.mul_le_mul_left _ (h n)
    _ ≤ (k * c) * (2 ^ d)^n := by
      rw [Nat.mul_assoc, ← pow_mul, Nat.mul_comm d n, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hpow n) _))
    _ < n.factorial := by simpa using hN n hn
    _ ≤ n.factorial ^ 2 := Nat.le_self_pow (by decide) _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem q213 {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n)
    (q r : Equiv.Perm (Fin n)) (hw : q33 d hn q r) :
    Recovers q210.program (q211 n) d (q29 d hn (q32 hn q) (q32 hn r)) q r := by
  obtain ⟨s, b, hm, hs, hex⟩ := q121 d
  obtain ⟨c, hRel, hc⟩ := q209 d hn q r hw b (q132 d b hm)
  obtain ⟨t, k, ht, hk, hex'⟩ := hRel _ _ hs
  have hrun := (Exec.seq hex hex').program (q211 := q211 n) (by unfold q211; omega)
  have hread (i : Fin n) (j : Fin 6) : t.t (q65 (q114 n) (q200 i j)) =
      q201 (q29 d hn (q32 hn q) (q32 hn r)) q r i j :=
    (ht.mem _).trans (hc.2 i i.isLt j)
  have hpos (i : Fin n) (j : Fin 6) : q65 (q114 n) (q200 i j) =
      ![-1, -2, -3, -4, -5 - (i.val : ℤ), -5 - (n : ℤ) - (i.val : ℤ)] j := by
    have hi := i.isLt
    fin_cases j <;> simp [q65, q114, q113, q200] <;> omega
  have i₀ : Fin n := ⟨0, by omega⟩
  refine ⟨t.t, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hpos, q201] using hread i₀ 0
  · simpa [hpos, q201] using hread i₀ 1
  · simpa [hpos, q201] using hread i₀ 2
  · simpa [hpos, q201] using hread i₀ 3
  · intro i
    exact ⟨by simpa [hpos, q201] using hread i 4, by simpa [hpos, q201] using hread i 5⟩

end
end OMA.Mo332061

open OMA.S_mo_332061 in
open OMA.Mo332061 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_332061.main := by
  refine ⟨q210.program, q211, q212, ?_⟩
  intro n hn
  obtain ⟨E, hE, hgood⟩ := q21 n
  refine ⟨E, hE, ?_⟩
  intro p hp ox oy oz
  have h := hgood p hp
  obtain ⟨hden, hplane, hwin⟩ := q35 hn h ox oy oz
  dsimp only
  refine ⟨hplane ▸ q213 _ hn _ _ hwin, ?_, q28 hn h ox oy oz⟩
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := q40 hn (cleanData p ox oy oz) (ox.symm.trans oy) (ox.symm.trans oz)
    hden hwin ε hε
  refine ⟨δ, hδ, ?_⟩
  intro observed hobs
  obtain ⟨hw, hclose⟩ := he observed hobs
  exact ⟨_, q213 _ hn _ _ hw, hplane ▸ hclose⟩
