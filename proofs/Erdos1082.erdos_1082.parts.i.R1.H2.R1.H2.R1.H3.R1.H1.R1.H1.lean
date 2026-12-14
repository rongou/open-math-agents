import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# Geometry given the six-word catalogue for Erdos problem 1082

We prove `OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1`:
assuming the finite six-word catalogue for the symmetric diameter-pentagon polynomial system,
we prove both:
1. For any diameter pentagon `z : Fin 5 → A` with `D.card = 3`, at most 6 points `x ∈ A` have
   at most one distance to `z 0, ..., z 4` outside `D`.
2. For any non-trilinear planar set `A` containing a diameter 5-cycle with
   `distanceMultiplicity A M ≤ 5` and `(distanceSet A).card ≤ 5`, we have `A.card ≤ 11`.
-/

open EuclideanGeometry
open scoped InnerProductSpace

namespace OMA.E1082Geom

private lemma q0 (k : Fin 5) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
  fin_cases k <;> simp

/- ### Part 1: Planar squared distance, q25 product, and Gram/Cayley-Menger identities -/

private def q217 (p q : ℝ²) : ℝ := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2

private lemma q3 (p q : ℝ²) : q217 p q = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [q217, Real.dist_eq]

private lemma q1 (p q : ℝ²) : q217 p q = q217 q p := by
  unfold q217; ring

private def q25 (o e f : ℝ²) : ℝ :=
  (e 0 - o 0) * (f 1 - o 1) - (e 1 - o 1) * (f 0 - o 0)

private lemma q23 (o e f : ℝ²) (hoe : o ≠ e) (he : q25 o e f = 0) :
    Collinear ℝ ({o, e, f} : Set ℝ²) := by
  apply (collinear_iff_of_mem (k := ℝ) (Set.mem_insert o ({e, f} : Set ℝ²))).mpr
  refine ⟨e - o, ?_⟩
  intro x hx
  rcases hx with h | h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩
  · have hx' : x = f := h
    subst x
    dsimp [q25] at he
    have hev (i : Fin 2) (k : ℝ) : (k • (e - o) +ᵥ o) i = k * (e i - o i) + o i := rfl
    have q16 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; fin_cases i <;> simp
    by_cases h0 : e 0 - o 0 = 0
    · have h1 : e 1 - o 1 ≠ 0 := by
        intro h1
        apply hoe
        ext i
        rcases q16 i with rfl | rfl <;> linarith
      refine ⟨(f 1 - o 1) / (e 1 - o 1), ?_⟩
      ext i
      rw [hev]
      rcases q16 i with rfl | rfl
      · change f 0 = (f 1 - o 1) / (e 1 - o 1) * (e 0 - o 0) + o 0
        rw [h0, mul_zero, zero_add]
        have hh : f 0 - o 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination -he + (f 1 - o 1) * h0 :
            (e 1 - o 1) * (f 0 - o 0) = 0)).resolve_left h1
        linarith
      · change f 1 = (f 1 - o 1) / (e 1 - o 1) * (e 1 - o 1) + o 1
        field_simp [h1]; ring
    · refine ⟨(f 0 - o 0) / (e 0 - o 0), ?_⟩
      ext i
      rw [hev]
      rcases q16 i with rfl | rfl
      · change f 0 = (f 0 - o 0) / (e 0 - o 0) * (e 0 - o 0) + o 0
        field_simp [h0]; ring
      · change f 1 = (f 0 - o 0) / (e 0 - o 0) * (e 1 - o 1) + o 1
        field_simp [h0]
        linear_combination he

private lemma q14 {o e f : ℝ²} (hoe : o ≠ e)
    (hn : ¬ Collinear ℝ ({o, e, f} : Set ℝ²)) : q25 o e f ≠ 0 :=
  λ h ↦ hn (q23 o e f hoe h)

private def q53 (a b c : ℝ) : ℝ := 4 * a * b - (a + b - c) ^ 2

private def q43 (a b c d0 d1 d2 e0 e1 e2 h : ℝ) : ℝ :=
  let g := a + b - c
  let u := a + d0 - d1
  let v := b + d0 - d2
  let w := a + e0 - e1
  let z := b + e0 - e2
  2 * b * u * w - g * (u * z + v * w) + 2 * a * v * z - q53 a b c * (d0 + e0 - h)

private lemma q5 (o e f x y : ℝ²) (s : ℝ) :
    q43 (s * q217 o e) (s * q217 o f) (s * q217 e f)
      (s * q217 o x) (s * q217 e x) (s * q217 f x)
      (s * q217 o y) (s * q217 e y) (s * q217 f y) (s * q217 x y) = 0 := by
  unfold q43 q53 q217; ring

private def q59 (a x y z u w q l : ℝ) : ℝ :=
  let h := λ x y : ℝ ↦ 1 + x - y
  let v := λ x y z : ℝ ↦ 2 * (x + a - z) - a * h x y
  (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q

private lemma q28 (a x y z u w q l : ℝ) :
    q59 a x y z u w q l = -2 * q43 1 a 1 x y z u w q l := by
  unfold q59 q43 q53; ring

private lemma q6 (o e f x y : ℝ²) (s a : ℝ)
    (hoe : s * q217 o e = 1) (hof : s * q217 o f = a) (hef : s * q217 e f = 1) :
    q59 a (s * q217 o x) (s * q217 e x) (s * q217 f x)
      (s * q217 o y) (s * q217 e y) (s * q217 f y) (s * q217 x y) = 0 := by
  rw [q28]
  have hg := q5 o e f x y s
  rw [hoe, hof, hef] at hg
  linarith

/- ### Part 2: Point uniqueness from 3 fixed distances or 3 equal distances -/

private lemma q20 {o e f x y : ℝ²} (hoe : o ≠ e)
    (hn : ¬ Collinear ℝ ({o, e, f} : Set ℝ²))
    (h1 : (e 0 - o 0) * (x 0 - y 0) + (e 1 - o 1) * (x 1 - y 1) = 0)
    (h2 : (f 0 - o 0) * (x 0 - y 0) + (f 1 - o 1) * (x 1 - y 1) = 0) : x = y := by
  have hc : q25 o e f ≠ 0 := q14 hoe hn
  have q163 : q25 o e f * (x 0 - y 0) = 0 := by
    unfold q25; linear_combination (f 1 - o 1) * h1 - (e 1 - o 1) * h2
  have q162 : q25 o e f * (x 1 - y 1) = 0 := by
    unfold q25; linear_combination -(f 0 - o 0) * h1 + (e 0 - o 0) * h2
  have h0 : x 0 = y 0 := sub_eq_zero.mp ((mul_eq_zero.mp q163).resolve_left hc)
  have h1' : x 1 = y 1 := sub_eq_zero.mp ((mul_eq_zero.mp q162).resolve_left hc)
  have q16 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; fin_cases i <;> simp
  ext i
  rcases q16 i with rfl | rfl <;> assumption

private lemma q27 {o e f x y : ℝ²} (hoe : o ≠ e)
    (hn : ¬ Collinear ℝ ({o, e, f} : Set ℝ²))
    (ho : q217 o x = q217 o y) (he : q217 e x = q217 e y) (hf : q217 f x = q217 f y) : x = y := by
  apply q20 hoe hn
  · unfold q217 at ho he; linear_combination (ho - he) / 2
  · unfold q217 at ho hf; linear_combination (ho - hf) / 2

private lemma q26 {o e f x y : ℝ²} (hoe : o ≠ e)
    (hn : ¬ Collinear ℝ ({o, e, f} : Set ℝ²))
    (hxe : q217 o x = q217 e x) (hxf : q217 o x = q217 f x)
    (hye : q217 o y = q217 e y) (hyf : q217 o y = q217 f y) : x = y := by
  apply q20 hoe hn
  · unfold q217 at hxe hye; linear_combination (hxe - hye) / 2
  · unfold q217 at hxf hyf; linear_combination (hxf - hyf) / 2

private lemma q8 {α : Type*} [DecidableEq α] {T : Finset α}
    (hT : 3 ≤ T.card) : ∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, i ≠ j ∧ j ≠ k ∧ i ≠ k := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have h1 : 2 ≤ (T.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase i).card)
  have h2 : 1 ≤ ((T.erase i).erase j).card := by rw [Finset.card_erase_of_mem hj]; omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < ((T.erase i).erase j).card)
  have q188 := Finset.mem_erase.mp hj
  have q187 := Finset.mem_erase.mp hk
  have q121 := Finset.mem_erase.mp q187.2
  exact ⟨i, hi, j, q188.2, k, q121.2, q188.1.symm, q187.1.symm, q121.1.symm⟩

private lemma q39 {p : Fin 5 → ℝ²} (hp : Function.Injective p)
    (hn : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({p i, p j, p k} : Set ℝ²))
    {s a b c tx ty : ℝ} (hs : s ≠ 0) {r : Fin 5 → Fin 4} {x y : ℝ²}
    (hx : ∀ i : Fin 5, (![a, b, c, tx] : Fin 4 → ℝ) (r i) = s * q217 (p i) x)
    (hy : ∀ i : Fin 5, (![a, b, c, ty] : Fin 4 → ℝ) (r i) = s * q217 (p i) y) : x = y := by
  let T3 := Finset.univ.filter (λ i : Fin 5 ↦ r i = 3)
  let q54 := Finset.univ.filter (λ i : Fin 5 ↦ r i ≠ 3)
  have hsum : T3.card + q54.card = 5 := by
    simpa [T3, q54] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
      (p := λ i : Fin 5 ↦ r i = 3)
  by_cases h3 : 3 ≤ T3.card
  · obtain ⟨i, hi, j, hj, k, hk, hij, hjk, hik⟩ := q8 h3
    have q175 : r i = 3 := (Finset.mem_filter.mp hi).2
    have q174 : r j = 3 := (Finset.mem_filter.mp hj).2
    have q173 : r k = 3 := (Finset.mem_filter.mp hk).2
    have q159 := hx i; rw [q175] at q159
    have q158 := hx j; rw [q174] at q158
    have q157 := hx k; rw [q173] at q157
    have q154 := hy i; rw [q175] at q154
    have q153 := hy j; rw [q174] at q153
    have q152 := hy k; rw [q173] at q152
    exact q26 (λ h ↦ hij (hp h)) (hn i j k hij hjk hik)
      (mul_left_cancel₀ hs (q159.symm.trans q158))
      (mul_left_cancel₀ hs (q159.symm.trans q157))
      (mul_left_cancel₀ hs (q154.symm.trans q153))
      (mul_left_cancel₀ hs (q154.symm.trans q152))
  · have q117 : 3 ≤ q54.card := by omega
    obtain ⟨i, hi, j, hj, k, hk, hij, hjk, hik⟩ := q8 q117
    have q62 : ∀ m ∈ q54, q217 (p m) x = q217 (p m) y := by
      intro m hm
      have q172 : r m ≠ 3 := (Finset.mem_filter.mp hm).2
      have q156 := hx m; have q151 := hy m
      have q88 : (![a, b, c, tx] : Fin 4 → ℝ) (r m) = (![a, b, c, ty] : Fin 4 → ℝ) (r m) := by
        have h4 : ∀ v : Fin 4, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by intro v; fin_cases v <;> simp
        rcases h4 (r m) with h | h | h | h
        · rw [h]; rfl
        · rw [h]; rfl
        · rw [h]; rfl
        · exact False.elim (q172 h)
      exact mul_left_cancel₀ hs (q156.symm.trans (q88.trans q151))
    exact q27 (λ h ↦ hij (hp h)) (hn i j k hij hjk hik)
      (q62 i hi) (q62 j hj) (q62 k hk)

/- ### Part 3: Diameter pentagon rigidity and chord classification -/

private lemma q7 {p : Fin 5 → ℝ²} (hp : Function.Injective p)
    {s : ℝ} (hs : 0 < s) (hbd : ∀ i j, s * q217 (p i) (p j) ≤ 1)
    (hedge : ∀ i : Fin 5, s * q217 (p i) (p (i + 1)) = 1) (i : Fin 5) :
    s * q217 (p i) (p (i + 2)) < 1 := by
  have q184 : s * q217 (p i) (p (i + 2)) ≤ 1 := hbd i (i + 2)
  by_contra hge
  have q193 : s * q217 (p i) (p (i + 2)) = 1 := le_antisymm q184 (not_lt.mp hge)
  set a := s * q217 (p i) (p (i + 3))
  set b := s * q217 (p (i + 2)) (p (i + 4))
  have q71 : 0 < a := by
    have q182 : p i ≠ p (i + 3) := λ h ↦ by
      have : i = i + 3 := hp h; rcases q0 i with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
    dsimp [a]; rw [q3]; exact mul_pos hs (sq_pos_of_pos (dist_pos.mpr q182))
  have q69 : 0 < b := by
    have q182 : p (i + 2) ≠ p (i + 4) := λ h ↦ by
      have : i + 2 = i + 4 := hp h; rcases q0 i with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
    dsimp [b]; rw [q3]; exact mul_pos hs (sq_pos_of_pos (dist_pos.mpr q182))
  have q132 : a ≤ 1 := hbd i (i + 3)
  have q130 : b ≤ 1 := hbd (i + 2) (i + 4)
  have q207 : s * q217 (p (i + 2)) (p (i + 3)) = 1 := by
    have h := hedge (i + 2)
    rwa [show i + 2 + 1 = i + 3 by rcases q0 i with rfl | rfl | rfl | rfl | rfl <;> decide] at h
  have q202 : s * q217 (p (i + 3)) (p (i + 4)) = 1 := by
    have h := hedge (i + 3)
    rwa [show i + 3 + 1 = i + 4 by rcases q0 i with rfl | rfl | rfl | rfl | rfl <;> decide] at h
  have q215 : s * q217 (p i) (p (i + 4)) = 1 := by
    rw [q1]
    have h := hedge (i + 4)
    rwa [show i + 4 + 1 = i by rcases q0 i with rfl | rfl | rfl | rfl | rfl <;> decide] at h
  have hg := q5 (p i) (p (i + 2)) (p (i + 3)) (p (i + 4)) (p (i + 4)) s
  have q200 : q217 (p (i + 4)) (p (i + 4)) = 0 := by simp [q217]
  rw [q193, q207, q215, q202, q200, mul_zero] at hg
  have q45 : 2 * a * b * (a + b - 4) = 0 := by
    unfold q43 q53 at hg; linarith only [hg]
  have q111 : 0 < 2 * a * b := by positivity
  have q140 : a + b - 4 < 0 := by linarith only [q132, q130]
  nlinarith only [q45, q111, q140]

private lemma q34 {p : Fin 5 → ℝ²} (hp : Function.Injective p)
    {s : ℝ} (hs : 0 < s) (hbd : ∀ i j, s * q217 (p i) (p j) ≤ 1)
    (hedge : ∀ i : Fin 5, s * q217 (p i) (p (i + 1)) = 1)
    (q193 : s * q217 (p 0) (p 2) = s * q217 (p 1) (p 3)) :
    let a := s * q217 (p 0) (p 2)
    let b := s * q217 (p 2) (p 4)
    0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
    s * q217 (p 3) (p 0) = (a - 1) ^ 2 ∧
    s * q217 (p 4) (p 1) = b ∧
    a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 := by
  intro a b
  have q71 : 0 < a := by
    dsimp [a]; rw [q3]
    exact mul_pos hs (sq_pos_of_pos (dist_pos.mpr (λ h ↦ (by decide : (0 : Fin 5) ≠ 2) (hp h))))
  have q131 : a < 1 := q7 hp hs hbd hedge 0
  have q69 : 0 < b := by
    dsimp [b]; rw [q3]
    exact mul_pos hs (sq_pos_of_pos (dist_pos.mpr (λ h ↦ (by decide : (2 : Fin 5) ≠ 4) (hp h))))
  have q129 : b < 1 := q7 hp hs hbd hedge 2
  set t := s * q217 (p 0) (p 3)
  set x := s * q217 (p 1) (p 4)
  have q212 : s * q217 (p 1) (p 2) = 1 := hedge 1
  have q214 : s * q217 (p 1) (p 0) = 1 := by rw [q1]; exact hedge 0
  have q209 : s * q217 (p 2) (p 0) = a := by rw [q1]
  have q211 : s * q217 (p 1) (p 3) = a := q193.symm
  have q207 : s * q217 (p 2) (p 3) = 1 := hedge 2
  have q215 : s * q217 (p 0) (p 4) = 1 := by rw [q1]; exact hedge 4
  have q202 : s * q217 (p 3) (p 4) = 1 := hedge 3
  have q203 : q217 (p 3) (p 3) = 0 := by simp [q217]
  have q191 := q5 (p 1) (p 2) (p 0) (p 3) (p 3) s
  rw [q212, q214, q209, q211, q207, q203, mul_zero] at q191
  have q125 : (t - (a - 1) ^ 2) * (t - (1 + 2 * a)) = 0 := by
    unfold q43 q53 at q191; linarith
  have ht_le : t ≤ 1 := hbd 0 3
  have q81 : t = (a - 1) ^ 2 := by
    rcases mul_eq_zero.mp q125 with h | h <;> linarith
  have q206 : s * q217 (p 3) (p 0) = (a - 1) ^ 2 := by rw [q1]; exact q81
  have q190 := q5 (p 1) (p 2) (p 0) (p 3) (p 4) s
  rw [q212, q214, q209, q211, q207, q215, q202] at q190
  change q43 1 1 a a 1 t x b 1 1 = 0 at q190
  rw [q81] at q190
  have q124 : a * (1 - a) * (4 - a) * (x - b) = 0 := by
    unfold q43 q53 at q190; linarith
  have q160 : x = b := by
    have q98 : a * (1 - a) * (4 - a) ≠ 0 := by nlinarith
    linarith [(mul_eq_zero.mp q124).resolve_left q98]
  have q201 : s * q217 (p 4) (p 1) = b := by rw [q1]; exact q160
  have hE := q6 (p 0) (p 1) (p 2) (p 4) (p 4) s a (hedge 0) rfl (hedge 1)
  have q200 : q217 (p 4) (p 4) = 0 := by simp [q217]
  have q210 : s * q217 (p 1) (p 4) = b := q160
  rw [q215, q210, q200, mul_zero] at hE
  have q19 : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 := by
    unfold q59 at hE; linarith only [hE]
  exact ⟨q71, q131, q69, q129, q206, q201, q19⟩

private lemma q29 {p : Fin 5 → ℝ²} (hp : Function.Injective p)
    {s : ℝ} (hs : 0 < s) (hbd : ∀ i j, s * q217 (p i) (p j) ≤ 1)
    (hedge : ∀ i : Fin 5, s * q217 (p i) (p (i + 1)) = 1)
    (q193 : s * q217 (p 0) (p 2) = s * q217 (p 0) (p 3)) :
    s * q217 (p 1) (p 3) = s * q217 (p 2) (p 4) := by
  set u := s * q217 (p 0) (p 2)
  set w1 := s * q217 (p 1) (p 3)
  set w2 := s * q217 (p 2) (p 4)
  have hu_pos : 0 < u := by
    dsimp [u]; rw [q3]
    exact mul_pos hs (sq_pos_of_pos (dist_pos.mpr (λ h ↦ (by decide : (0 : Fin 5) ≠ 2) (hp h))))
  have hw1_le : w1 ≤ 1 := hbd 1 3
  have hw2_le : w2 ≤ 1 := hbd 2 4
  have q207 : s * q217 (p 2) (p 3) = 1 := hedge 2
  have q204 : s * q217 (p 3) (p 2) = 1 := by rw [q1]; exact hedge 2
  have q209 : s * q217 (p 2) (p 0) = u := by rw [q1]
  have q206 : s * q217 (p 3) (p 0) = u := by rw [q1]; exact q193.symm
  have q208 : s * q217 (p 2) (p 1) = 1 := by rw [q1]; exact hedge 1
  have q205 : s * q217 (p 3) (p 1) = w1 := by rw [q1]
  have q216 : s * q217 (p 0) (p 1) = 1 := hedge 0
  have q202 : s * q217 (p 3) (p 4) = 1 := hedge 3
  have q215 : s * q217 (p 0) (p 4) = 1 := by rw [q1]; exact hedge 4
  have q213 : q217 (p 1) (p 1) = 0 := by simp [q217]
  have q200 : q217 (p 4) (p 4) = 0 := by simp [q217]
  have q191 := q5 (p 2) (p 3) (p 0) (p 1) (p 1) s
  rw [q207, q209, q206, q208, q205, q216, q213, mul_zero] at q191
  have hcm1 : 4 * u * (w1 - 3 / 2) ^ 2 = (4 - u) * (4 * u - 1) := by
    unfold q43 q53 at q191; linarith
  have q190 := q5 (p 3) (p 2) (p 0) (p 4) (p 4) s
  rw [q204, q206, q209, q202, q215, q200, mul_zero] at q190
  have hcm2 : 4 * u * (w2 - 3 / 2) ^ 2 = (4 - u) * (4 * u - 1) := by
    unfold q43 q53 at q190; linarith
  have q169 : (w1 - 3 / 2) ^ 2 = (w2 - 3 / 2) ^ 2 := by nlinarith
  have q45 : (w1 - w2) * (w1 + w2 - 3) = 0 := by linarith
  rcases mul_eq_zero.mp q45 with h | h <;> linarith

private lemma q15 {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (q19 : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0) :
    (a = (a - 1) ^ 2 ∨ a = b ∨ b = (a - 1) ^ 2) → a = b ∧ a = (a - 1) ^ 2 := by
  rintro (h1 | h2 | h3)
  · have hb_eq : b ^ 2 - 3 * b + 1 = 0 := by
      have : a ^ 2 - 3 * a + 1 = 0 := by linarith
      linear_combination q19 - b * this
    have q45 : (a - b) * (a + b - 3) = 0 := by
      have : a ^ 2 - 3 * a + 1 = 0 := by linarith
      linarith
    have q194 : a = b := by rcases mul_eq_zero.mp q45 with h | h <;> linarith
    exact ⟨q194, h1⟩
  · subst h2
    have q45 : (a + 1) * (a ^ 2 - 3 * a + 1) = 0 := by linarith
    have q106 : a ^ 2 - 3 * a + 1 = 0 := (mul_eq_zero.mp q45).resolve_left (by linarith)
    exact ⟨rfl, by linarith⟩
  · subst h3
    have q45 : a * (2 * a - 3) * (a ^ 2 - 3 * a + 1) = 0 := by linarith
    have q106 : a ^ 2 - 3 * a + 1 = 0 :=
      (mul_eq_zero.mp q45).resolve_left (by nlinarith)
    exact ⟨by linarith, by linarith⟩

/-- Any diameter pentagon with non-injective short chords has a cyclic shift whose short
chord squares are `![a, a, b, (a - 1) ^ 2, b]` satisfying `a^2*b + b^2 - 3*a*b - 2*b + 1 = 0`. -/
private lemma q11 {p : Fin 5 → ℝ²} (hp : Function.Injective p)
    {s : ℝ} (hs : 0 < s) (hbd : ∀ i j, s * q217 (p i) (p j) ≤ 1)
    (hedge : ∀ i : Fin 5, s * q217 (p i) (p (i + 1)) = 1)
    (q9 : ¬ Function.Injective (λ i : Fin 5 ↦ s * q217 (p i) (p (i + 2)))) :
    ∃ (k0 : Fin 5) (a b : ℝ),
      0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 ∧
      ∀ i : Fin 5, s * q217 (p (i + k0)) (p (i + 2 + k0)) =
        (![a, a, b, (a - 1) ^ 2, b] : Fin 5 → ℝ) i := by
  have q86 : ∃ k0 : Fin 5,
      s * q217 (p k0) (p (k0 + 2)) = s * q217 (p (k0 + 1)) (p (k0 + 3)) := by
    have q2 : ∀ k : Fin 5,
        s * q217 (p k) (p (k + 2)) = s * q217 (p k) (p (k + 3)) →
        s * q217 (p (k + 1)) (p (k + 1 + 2)) = s * q217 (p (k + 1 + 1)) (p (k + 1 + 3)) := by
      intro k hk
      let q : Fin 5 → ℝ² := λ i ↦ p (i + k)
      have hq : Function.Injective q := λ i j h ↦ add_right_cancel (hp h)
      have q35 : ∀ i : Fin 5, s * q217 (q i) (q (i + 1)) = 1 := λ i ↦ by
        have : (i + k) + 1 = (i + 1) + k := add_right_comm i k 1
        dsimp [q]; rw [← this]; exact hedge (i + k)
      have q109 : s * q217 (q 0) (q 2) = s * q217 (q 0) (q 3) := by
        dsimp [q]; simpa [add_comm] using hk
      have q105 := q29 hq hs (λ i j ↦ hbd _ _) q35 q109
      dsimp [q] at q105
      have h1 : (1 : Fin 5) + k = k + 1 := add_comm 1 k
      have h2 : (2 : Fin 5) + k = k + 1 + 1 := by rcases q0 k with rfl | rfl | rfl | rfl | rfl <;> decide
      have h3 : (3 : Fin 5) + k = k + 1 + 2 := by rcases q0 k with rfl | rfl | rfl | rfl | rfl <;> decide
      have h4 : (4 : Fin 5) + k = k + 1 + 3 := by rcases q0 k with rfl | rfl | rfl | rfl | rfl <;> decide
      rwa [h1, h2, h3, h4] at q105
    simp only [Function.Injective, not_forall] at q9
    obtain ⟨i, j, hij, q182⟩ := q9
    rcases q0 i with rfl | rfl | rfl | rfl | rfl <;>
      rcases q0 j with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (q182 rfl)
    · exact ⟨0, hij⟩
    · exact ⟨3, q2 2 (by simpa [q1] using hij.symm)⟩
    · exact ⟨1, q2 0 (by simpa [q1] using hij)⟩
    · exact ⟨4, by simpa using hij.symm⟩
    · exact ⟨0, hij.symm⟩
    · exact False.elim (q182 rfl)
    · exact ⟨1, hij⟩
    · exact ⟨4, q2 3 (by simpa [q1] using hij.symm)⟩
    · exact ⟨2, q2 1 (by simpa [q1] using hij)⟩
    · exact ⟨3, q2 2 (by simpa [q1] using hij)⟩
    · exact ⟨1, hij.symm⟩
    · exact False.elim (q182 rfl)
    · exact ⟨2, hij⟩
    · exact ⟨0, by simpa using q2 4 (by simpa [q1] using hij.symm)⟩
    · exact ⟨1, q2 0 (by simpa [q1] using hij.symm)⟩
    · exact ⟨4, q2 3 (by simpa [q1] using hij)⟩
    · exact ⟨2, hij.symm⟩
    · exact False.elim (q182 rfl)
    · exact ⟨3, hij⟩
    · exact ⟨4, by simpa using hij⟩
    · exact ⟨2, q2 1 (by simpa [q1] using hij.symm)⟩
    · exact ⟨0, by simpa using q2 4 (by simpa [q1] using hij)⟩
    · exact ⟨3, hij.symm⟩
    · exact False.elim (q182 rfl)
  obtain ⟨k0, hk0⟩ := q86
  let q : Fin 5 → ℝ² := λ i ↦ p (i + k0)
  have hq : Function.Injective q := λ i j h ↦ add_right_cancel (hp h)
  have q35 : ∀ i : Fin 5, s * q217 (q i) (q (i + 1)) = 1 := λ i ↦ by
    have : (i + k0) + 1 = (i + 1) + k0 := add_right_comm i k0 1
    dsimp [q]; rw [← this]; exact hedge (i + k0)
  have q63 : s * q217 (q 0) (q 2) = s * q217 (q 1) (q 3) := by
    dsimp [q]; simpa [add_comm] using hk0
  have ⟨ha0, ha1, hb0, hb1, q206, q201, q19⟩ :=
    q34 hq hs (λ i j ↦ hbd _ _) q35 q63
  refine ⟨k0, s * q217 (q 0) (q 2), s * q217 (q 2) (q 4), ha0, ha1, hb0, hb1, q19, ?_⟩
  intro i
  rcases q0 i with rfl | rfl | rfl | rfl | rfl
  · simp [q]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; exact q63.symm
  · simp [q]
  · simp only [Matrix.cons_val]; exact q206
  · simp only [Matrix.cons_val]; exact q201

/- ### Part 4: Regular pentagon with ≤ 4 non-diameter distances has ≤ 5 external points -/

private lemma q21 {A S : Finset ℝ²} (hNT : NonTrilinear (A : Set ℝ²))
    (q195 : S ⊆ A) {p : Fin 5 → ℝ²} (hpA : ∀ i, p i ∈ A) (hpS : ∀ i, p i ∉ S)
    (hp : Function.Injective p) {s a : ℝ} (hs : 0 < s) (ha0 : 0 < a) (ha1 : a < 1)
    (hedge : ∀ i : Fin 5, s * q217 (p i) (p (i + 1)) = 1)
    (hshort : ∀ i : Fin 5, s * q217 (p i) (p (i + 2)) = a)
    (hcard4 : ∀ x ∈ S, (Finset.univ.image (λ i : Fin 5 ↦ dist (p i) x)).card ≤ 4) :
    S.card ≤ 5 := by
  classical
  let q : Fin 5 → ℝ² := λ k ↦ p (k + k)
  have q177 : ∀ k, q k ∈ A := λ k ↦ hpA (k + k)
  have q176 : ∀ k, q k ∉ S := λ k ↦ hpS (k + k)
  have q110 : Function.Injective q := by
    intro i j hij
    have h2 := hp hij
    rcases q0 i with rfl | rfl | rfl | rfl | rfl <;>
      rcases q0 j with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd h2 (by decide)
  have q92 : ∀ k l : Fin 5,
      s * q217 (q k) (q l) = if k = l then 0 else if l = k + 1 ∨ k = l + 1 then a else 1 := by
    have q48 : ∀ {i j : Fin 5}, j = i + 2 → s * q217 (p i) (p j) = a := λ h ↦ h ▸ hshort _
    have q66 : ∀ {i j : Fin 5}, j = i + 1 → s * q217 (p i) (p j) = 1 := λ h ↦ h ▸ hedge _
    intro k l
    rcases q0 k with rfl | rfl | rfl | rfl | rfl <;>
      rcases q0 l with rfl | rfl | rfl | rfl | rfl <;>
      simp only [q, Fin.reduceAdd, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte] <;>
      first
      | (simp [q217]; done)
      | exact q48 (by decide)
      | (rw [q1]; exact q48 (by decide))
      | exact q66 (by decide)
      | (rw [q1]; exact q66 (by decide))
  let O : ℝ² := (1 / 5 : ℝ) • ∑ k : Fin 5, q k
  let v : Fin 5 → ℝ² := λ k ↦ q k - O
  have q89 : ∑ k : Fin 5, v k = 0 := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, O]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have q30 : ∀ k l : Fin 5,
      ‖v k - v l‖ ^ 2 = (if k = l then 0 else if l = k + 1 ∨ k = l + 1 then a else 1) / s := by
    intro k l
    have h1 : ‖v k - v l‖ ^ 2 = q217 (q k) (q l) := by
      rw [q3, dist_eq_norm]; simp [v]
    rw [h1, ← q92 k l]; field_simp [hs.ne']
  have q10 : ∀ k : Fin 5, ‖v k‖ ^ 2 = (a + 1) / (5 * s) := by
    have q47 : ∀ k : Fin 5, ∑ l : Fin 5, ‖v k - v l‖ ^ 2 = 5 * ‖v k‖ ^ 2 + ∑ l : Fin 5, ‖v l‖ ^ 2 := by
      intro k
      have q102 : ∀ l : Fin 5, ‖v k - v l‖ ^ 2 = ‖v k‖ ^ 2 + ‖v l‖ ^ 2 - 2 * ⟪v k, v l⟫_ℝ := by
        intro l; rw [norm_sub_sq_real]; ring
      simp_rw [q102, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul,
        ← Finset.mul_sum, ← inner_sum, q89, inner_zero_right, mul_zero, sub_zero]
      norm_num
    have q41 : ∀ k : Fin 5, ∑ l : Fin 5, ‖v k - v l‖ ^ 2 = 2 * (a + 1) / s := by
      intro k
      simp_rw [q30]
      rcases q0 k with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Fin.sum_univ_five, Fin.reduceAdd, Fin.reduceEq, or_self, or_true, true_or,
          ↓reduceIte]; ring)
    have q136 : ∑ l : Fin 5, ‖v l‖ ^ 2 = (a + 1) / s := by
      have h1 : ∑ k : Fin 5, ∑ l : Fin 5, ‖v k - v l‖ ^ 2 = 10 * (a + 1) / s := by
        simp [q41]; ring
      have h2 : ∑ k : Fin 5, ∑ l : Fin 5, ‖v k - v l‖ ^ 2 = 10 * ∑ l : Fin 5, ‖v l‖ ^ 2 := by
        simp_rw [q47, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
        norm_num; ring
      have q214 : 10 * (a + 1) / s = 10 * ((a + 1) / s) := by ring
      linarith
    intro k
    have := q47 k
    rw [q41 k, q136] at this
    have h5 : 2 * (a + 1) / s = 5 * ((a + 1) / (5 * s)) + (a + 1) / s := by field_simp [hs.ne']; ring
    linarith
  have q40 : ∀ k l : Fin 5,
      2 * ⟪v k, v l⟫_ℝ = 2 * ((a + 1) / (5 * s)) -
        (if k = l then 0 else if l = k + 1 ∨ k = l + 1 then a else 1) / s := by
    intro k l
    have q55 := norm_sub_sq_real (v k) (v l)
    rw [q10 k, q10 l, q30 k l] at q55
    linarith
  let onAxis (k : Fin 5) (z : ℝ²) : Prop := ∃ t : ℝ, z - O = t • v k
  have q64 : ∀ z ∈ S, ∃ k : Fin 5, onAxis k z := by
    intro z hz
    have hlt5 : (Finset.univ.image (λ k : Fin 5 ↦ dist (q k) z)).card < 5 := by
      have q55 : Finset.univ.image (λ k : Fin 5 ↦ dist (q k) z) ⊆
          Finset.univ.image (λ i : Fin 5 ↦ dist (p i) z) := by
        intro d hd
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
        exact Finset.mem_image.mpr ⟨k + k, Finset.mem_univ _, rfl⟩
      exact Nat.lt_of_le_of_lt (Finset.card_le_card q55) (Nat.lt_succ_of_le (hcard4 z hz))
    have q9 : ¬ Function.Injective (λ k : Fin 5 ↦ dist (q k) z) := by
      intro hinj
      have := Finset.card_image_of_injective Finset.univ hinj
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    simp only [Function.Injective, not_forall] at q9
    obtain ⟨i, j, hij, q182⟩ := q9
    set k : Fin 5 := 3 * (i + j)
    refine ⟨k, ?_⟩
    have q36 : ⟪z - O, v i - v j⟫_ℝ = 0 := by
      have q169 : ‖(z - O) - v i‖ ^ 2 = ‖(z - O) - v j‖ ^ 2 := by
        have h1 : (z - O) - v i = z - q i := by simp [v]
        have h2 : (z - O) - v j = z - q j := by simp [v]
        rw [h1, h2, ← dist_eq_norm, ← dist_eq_norm, dist_comm z, dist_comm z, hij]
      rw [norm_sub_sq_real (z - O) (v i), norm_sub_sq_real (z - O) (v j), q10 i, q10 j] at q169
      rw [inner_sub_right]
      linarith
    have q37 : ⟪v k, v i - v j⟫_ℝ = 0 := by
      rw [inner_sub_right]
      have q186 := q40 k i
      have q185 := q40 k j
      have q74 : ∀ a b : Fin 5, a ≠ b →
          (3 * (a + b) = a ↔ 3 * (a + b) = b) ∧
          ((a = 3 * (a + b) + 1 ∨ 3 * (a + b) = a + 1) ↔
           (b = 3 * (a + b) + 1 ∨ 3 * (a + b) = b + 1)) := by decide
      have q103 := q74 i j q182
      dsimp only [k] at q186 q185
      simp only [q103.1, q103.2] at q186
      linarith
    have q128 : v i - v j ≠ 0 := by
      intro h0
      have : q i = q j := by
        have : q i - O = q j - O := sub_eq_zero.mp h0
        exact sub_left_injective this
      exact q182 (q110 this)
    have q87 : v k ≠ 0 := by
      intro h0
      have := q10 k
      rw [h0, norm_zero, zero_pow (by decide)] at this
      have q111 : 0 < (a + 1) / (5 * s) := by positivity
      linarith
    have q189 : ∀ u w : ℝ², ⟪u, w⟫_ℝ = u 0 * w 0 + u 1 * w 1 := λ u w ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [mul_comm]
    rw [q189] at q36 q37
    set d := v i - v j
    have q147 : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
      by_contra hall; push Not at hall
      apply q128; ext m
      have q16 : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases q16 with rfl | rfl <;> [exact hall.1; exact hall.2]
    have hdet : (z - O) 0 * (v k) 1 - (z - O) 1 * (v k) 0 = 0 := by
      rcases q147 with hd0 | hd1
      · have q96 : d 0 * ((z - O) 0 * (v k) 1 - (z - O) 1 * (v k) 0) = 0 := by
          linear_combination (v k) 1 * q36 - (z - O) 1 * q37
        exact (mul_eq_zero.mp q96).resolve_left hd0
      · have q96 : d 1 * ((z - O) 0 * (v k) 1 - (z - O) 1 * (v k) 0) = 0 := by
          linear_combination (z - O) 0 * q37 - (v k) 0 * q36
        exact (mul_eq_zero.mp q96).resolve_left hd1
    have q135 : (v k) 0 ≠ 0 ∨ (v k) 1 ≠ 0 := by
      by_contra hall; push Not at hall
      apply q87; ext m
      have q16 : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases q16 with rfl | rfl <;> [exact hall.1; exact hall.2]
    rcases q135 with hv0 | hv1
    · refine ⟨(z - O) 0 / (v k) 0, ?_⟩
      ext m; have q16 : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases q16 with rfl | rfl
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hv0]
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hv0]; linarith
    · refine ⟨(z - O) 1 / (v k) 1, ?_⟩
      ext m; have q16 : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases q16 with rfl | rfl
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hv1]; linarith
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hv1]
  have q70 : ∀ k : Fin 5, (S.filter (λ z ↦ onAxis k z)).card ≤ 1 := by
    intro k
    rw [Finset.card_le_one]
    intro z1 hz1 z2 hz2
    simp only [Finset.mem_filter] at hz1 hz2
    by_contra q182
    obtain ⟨t1, ht1⟩ := hz1.2
    obtain ⟨t2, ht2⟩ := hz2.2
    have q108 : q k ≠ z1 := λ h ↦ q176 k (h ▸ hz1.1)
    have q107 : q k ≠ z2 := λ h ↦ q176 k (h ▸ hz2.1)
    have q148 : Collinear ℝ ({q k, z1, z2} : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨O, q k - O, ?_⟩
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨t1, by simp [← ht1, v]⟩
      · exact ⟨t2, by simp [← ht2, v]⟩
    exact hNT (q177 k) (q195 hz1.1) (q195 hz2.1) q108 q182 q107 q148
  have q55 : S ⊆ Finset.univ.biUnion (λ k : Fin 5 ↦ S.filter (λ z ↦ onAxis k z)) := by
    intro z hz
    obtain ⟨k, hk⟩ := q64 z hz
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hz, hk⟩⟩
  calc S.card
      ≤ (Finset.univ.biUnion (λ k : Fin 5 ↦ S.filter (λ z ↦ onAxis k z))).card :=
        Finset.card_le_card q55
    _ ≤ ∑ k : Fin 5, (S.filter (λ z ↦ onAxis k z)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin 5, 1 := Finset.sum_le_sum (λ k _ ↦ q70 k)
    _ = 5 := by simp

/- ### Part 5: Main theorem combining the catalogue and both geometric conjuncts -/

set_option maxHeartbeats 1200000 in
private lemma main_geom :
    OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  classical
  rintro ⟨W, hWcard, hWmem⟩ A hNT M hM hbd
  let s : ℝ := (M ^ 2)⁻¹
  have hs : 0 < s := inv_pos.mpr (sq_pos_of_pos hM)
  -- First prove the second conjunct (for any diameter pentagon with D.card = 3)
  have q46 : ∀ z : Fin 5 → A, Function.Injective z → (∀ i, dist (z i).1 (z (i + 1)).1 = M) →
      let D := Finset.univ.image (λ i : Fin 5 ↦ dist (z i).1 (z (i + 2)).1)
      D.card = 3 →
      (A.filter λ x ↦ (Finset.univ.image (λ i : Fin 5 ↦ dist (z i).1 x) \ D).card ≤ 1).card ≤ 6 := by
    intro z hz hedge D hDcard
    let p : Fin 5 → ℝ² := λ i ↦ (z i).1
    have hp : Function.Injective p := λ i j h ↦ hz (Subtype.ext h)
    have q49 : ∀ i j : Fin 5, s * q217 (p i) (p j) ≤ 1 := by
      intro i j
      rw [q3]
      have h1 : dist (p i) (p j) ≤ M := hbd (z i) (z j)
      have h2 : dist (p i) (p j) ^ 2 ≤ M ^ 2 := by nlinarith [dist_nonneg (x := p i) (y := p j)]
      calc s * dist (p i) (p j) ^ 2 ≤ s * M ^ 2 := mul_le_mul_of_nonneg_left h2 hs.le
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hM.ne')
    have q18 : ∀ i : Fin 5, s * q217 (p i) (p (i + 1)) = 1 := by
      intro i; rw [q3]; dsimp [s, p]; rw [hedge i]; exact inv_mul_cancel₀ (pow_ne_zero 2 hM.ne')
    have q9 : ¬ Function.Injective (λ i : Fin 5 ↦ s * q217 (p i) (p (i + 2))) := by
      intro hinj
      have q44 : Function.Injective (λ i : Fin 5 ↦ dist (z i).1 (z (i + 2)).1) := by
        intro i j hij
        apply hinj
        simp only [q3, p, hij]
      have q99 : D.card = 5 := by
        dsimp [D]; rw [Finset.card_image_of_injective _ q44, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨k0, a, b, ha0, ha1, hb0, hb1, q19, hchords⟩ :=
      q11 hp hs q49 q18 q9
    let p' : Fin 5 → ℝ² := λ i ↦ p (i + k0)
    have q180 : Function.Injective p' := λ i j h ↦ add_right_cancel (hp h)
    have q17 : ∀ i : Fin 5, s * q217 (p' i) (p' (i + 1)) = 1 := by
      intro i
      have : (i + k0) + 1 = (i + 1) + k0 := add_right_comm i k0 1
      dsimp [p']; rw [← this]; exact q18 (i + k0)
    have q4 : ∀ i : Fin 5, s * q217 (p' i) (p' (i + 2)) =
        (![a, a, b, (a - 1) ^ 2, b] : Fin 5 → ℝ) i := by
      intro i
      have : i + 2 + k0 = (i + 2) + k0 := rfl
      exact hchords i
    have q57 : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k →
        ¬ Collinear ℝ ({p' i, p' j, p' k} : Set ℝ²) := by
      intro i j k hij hjk hik
      exact hNT (z (i + k0)).2 (z (j + k0)).2 (z (k + k0)).2
        (λ h ↦ hij (q180 h)) (λ h ↦ hjk (q180 h)) (λ h ↦ hik (q180 h))
    -- Because D.card = 3, a, b, (a - 1)^2 must be pairwise distinct!
    have q67 : a ≠ (a - 1) ^ 2 ∧ a ≠ b ∧ b ≠ (a - 1) ^ 2 := by
      by_contra hnot
      have q78 : a = (a - 1) ^ 2 ∨ a = b ∨ b = (a - 1) ^ 2 := by tauto
      have ⟨q194, haa1⟩ := q15 ha0 ha1 hb0 hb1 q19 q78
      have q61 : D ⊆ {dist (p' 0) (p' 2)} := by
        intro d hd
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
        rw [Finset.mem_singleton]
        have q169 : s * dist (z i).1 (z (i + 2)).1 ^ 2 = s * dist (p' 0) (p' 2) ^ 2 := by
          rw [← q3, ← q3]
          have q65 : s * q217 (p' (i - k0)) (p' (i - k0 + 2)) =
              (![a, a, b, (a - 1) ^ 2, b] : Fin 5 → ℝ) (i - k0) := q4 (i - k0)
          have q134 : s * q217 (p' 0) (p' 2) = a := q4 0
          have q32 : (i - k0) + k0 = i := sub_add_cancel i k0
          have q31 : (i - k0 + 2) + k0 = i + 2 := by
            rw [add_right_comm, sub_add_cancel]
          dsimp [p'] at q65
          rw [q32, q31] at q65
          rw [q134, q65]
          rcases q0 (i - k0) with h | h | h | h | h <;> rw [h] <;> simp [q194.symm, haa1.symm]
        have hsq' : dist (z i).1 (z (i + 2)).1 ^ 2 = dist (p' 0) (p' 2) ^ 2 :=
          mul_left_cancel₀ hs.ne' q169
        nlinarith [dist_nonneg (x := (z i).1) (y := (z (i + 2)).1), dist_nonneg (x := p' 0) (y := p' 2)]
      have : D.card ≤ 1 := (Finset.card_le_card q61).trans (by simp)
      omega
    -- Characterization of membership in D via squared distance
    have q38 : ∀ d : ℝ, 0 ≤ d → (d ∈ D ↔ s * d ^ 2 = a ∨ s * d ^ 2 = b ∨ s * d ^ 2 = (a - 1) ^ 2) := by
      intro d hd0
      constructor
      · intro hd
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
        have hi := q4 (i - k0)
        have q32 : (i - k0) + k0 = i := sub_add_cancel i k0
        have q31 : (i - k0 + 2) + k0 = i + 2 := by rw [add_right_comm, sub_add_cancel]
        dsimp [p'] at hi
        rw [q32, q31, q3] at hi
        rw [hi]
        rcases q0 (i - k0) with h | h | h | h | h <;> rw [h] <;> simp
      · intro q88
        have q192 : ∃ i : Fin 5, s * d ^ 2 = s * q217 (p' i) (p' (i + 2)) := by
          rcases q88 with h | h | h
          · exact ⟨0, by rw [q4 0]; exact h⟩
          · exact ⟨2, by rw [q4 2]; exact h⟩
          · exact ⟨3, by rw [q4 3]; exact h⟩
        obtain ⟨i, hi⟩ := q192
        rw [q3] at hi
        have q146 : d = dist (p' i) (p' (i + 2)) := by
          have q169 := mul_left_cancel₀ hs.ne' hi
          nlinarith [dist_nonneg (x := p' i) (y := p' (i + 2))]
        rw [q146]
        have q144 : (i + 2) + k0 = (i + k0) + 2 := add_right_comm i 2 k0
        dsimp [p']
        rw [q144]
        exact Finset.mem_image.mpr ⟨i + k0, Finset.mem_univ _, rfl⟩
    -- Define the filtered set F and assign each x ∈ F a word r_x and fourth value t_x
    let F := A.filter λ x ↦ (Finset.univ.image (λ i : Fin 5 ↦ dist (z i).1 x) \ D).card ≤ 1
    have q12 : ∀ x ∈ F, ∃ (r : Fin 5 → Fin 4) (t : ℝ),
        t ≠ b ∧ t ≠ (a - 1) ^ 2 ∧
        (∀ i : Fin 5, (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r i) = s * q217 (p' i) x) ∧
        (256 * (r 0).val + 64 * (r 1).val + 16 * (r 2).val + 4 * (r 3).val + (r 4).val) ∈ W a := by
      intro x hx
      have q68 : (Finset.univ.image (λ i : Fin 5 ↦ dist (z i).1 x) \ D).card ≤ 1 :=
        (Finset.mem_filter.mp hx).2
      let q150 := Finset.univ.image (λ i : Fin 5 ↦ dist (z i).1 x) \ D
      have q126 : ∃ t : ℝ, t ≠ b ∧ t ≠ (a - 1) ^ 2 ∧
          ∀ i : Fin 5, s * q217 (p' i) x = a ∨ s * q217 (p' i) x = b ∨
            s * q217 (p' i) x = (a - 1) ^ 2 ∨ s * q217 (p' i) x = t := by
        by_cases hemp : q150 = ∅
        · refine ⟨2, by linarith, by nlinarith, λ i ↦ ?_⟩
          have q50 : dist (p' i) x ∈ D := by
            by_contra hnot
            have : dist (p' i) x ∈ q150 :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i + k0, Finset.mem_univ _, rfl⟩, hnot⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          rw [q3]
          rcases (q38 _ dist_nonneg).mp q50 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · obtain ⟨d0, hd0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have q85 : q150 = {d0} := by
            apply Finset.eq_singleton_iff_unique_mem.mpr
            refine ⟨hd0, λ d hd ↦ ?_⟩
            exact Finset.card_le_one.mp q68 d hd d0 hd0
          have q33 : 0 ≤ d0 := by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hd0).1
            exact dist_nonneg
          have q42 : d0 ∉ D := (Finset.mem_sdiff.mp hd0).2
          have q80 : s * d0 ^ 2 ≠ b ∧ s * d0 ^ 2 ≠ (a - 1) ^ 2 := by
            constructor
            · intro h; exact q42 ((q38 d0 q33).mpr (Or.inr (Or.inl h)))
            · intro h; exact q42 ((q38 d0 q33).mpr (Or.inr (Or.inr h)))
          refine ⟨s * d0 ^ 2, q80.1, q80.2, λ i ↦ ?_⟩
          by_cases q50 : dist (p' i) x ∈ D
          · rw [q3]
            rcases (q38 _ dist_nonneg).mp q50 with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · have : dist (p' i) x ∈ q150 :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i + k0, Finset.mem_univ _, rfl⟩, q50⟩
            rw [q85, Finset.mem_singleton] at this
            rw [q3, this]; exact Or.inr (Or.inr (Or.inr rfl))
      obtain ⟨t, htb, hta1, hvals⟩ := q126
      let r : Fin 5 → Fin 4 := λ i ↦
        if s * q217 (p' i) x = a then 0
        else if s * q217 (p' i) x = b then 1
        else if s * q217 (p' i) x = (a - 1) ^ 2 then 2
        else 3
      have q24 : ∀ i : Fin 5, (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r i) = s * q217 (p' i) x := by
        intro i
        dsimp only [r]
        split_ifs with h1 h2 h3
        · exact h1.symm
        · exact h2.symm
        · exact h3.symm
        · rcases hvals i with h | h | h | h
          · exact False.elim (h1 h)
          · exact False.elim (h2 h)
          · exact False.elim (h3 h)
          · exact h.symm
      -- Verify both polynomial systems A r and A ![r 3, r 2, r 1, r 0, r 4] via q6!
      have q84 : s * q217 (p' 0) (p' 1) = 1 := q17 0
      have q82 : s * q217 (p' 1) (p' 2) = 1 := q17 1
      have q115 : s * q217 (p' 2) (p' 3) = 1 := q17 2
      have q139 : s * q217 (p' 3) (p' 4) = 1 := q17 3
      have q138 : s * q217 (p' 4) (p' 0) = 1 := q17 4
      have q83 : s * q217 (p' 0) (p' 2) = a := q4 0
      have q116 : s * q217 (p' 1) (p' 3) = a := q4 1
      have q114 : s * q217 (p' 2) (p' 4) = b := q4 2
      have q113 : s * q217 (p' 3) (p' 0) = (a - 1) ^ 2 := q4 3
      have q112 : s * q217 (p' 4) (p' 1) = b := q4 4
      have q155 : q217 x x = 0 := by simp [q217]
      have q199 : let h := λ x y : ℝ ↦ 1 + x - y
          let v := λ x y z : ℝ ↦ 2 * (x + a - z) - a * h x y
          let E := λ x y z u w q l : ℝ ↦ (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
          let u := λ i : Fin 5 ↦ (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r i)
          a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 ∧
          E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
          E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
          E (u 0) (u 1) (u 2) 1 b b (u 4) = 0 := by
        refine ⟨q19, ?_, ?_, ?_⟩
        · have hE := q6 (p' 0) (p' 1) (p' 2) x x s a q84 q83 q82
          rw [q155, mul_zero] at hE
          simpa only [q59, q24] using hE
        · have hE := q6 (p' 0) (p' 1) (p' 2) x (p' 3) s a q84 q83 q82
          rw [q1 (p' 0) (p' 3), q113, q116, q115, q1 x (p' 3)] at hE
          simpa only [q59, q24] using hE
        · have hE := q6 (p' 0) (p' 1) (p' 2) x (p' 4) s a q84 q83 q82
          rw [q1 (p' 0) (p' 4), q138, q1 (p' 1) (p' 4), q112, q114, q1 x (p' 4)] at hE
          simpa only [q59, q24] using hE
      have q133 : let h := λ x y : ℝ ↦ 1 + x - y
          let v := λ x y z : ℝ ↦ 2 * (x + a - z) - a * h x y
          let E := λ x y z u w q l : ℝ ↦ (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
          let u := λ i : Fin 5 ↦ (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) i)
          a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 ∧
          E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
          E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
          E (u 0) (u 1) (u 2) 1 b b (u 4) = 0 := by
        have q93 : s * q217 (p' 3) (p' 2) = 1 := by rw [q1]; exact q115
        have q94 : s * q217 (p' 3) (p' 1) = a := by rw [q1]; exact q116
        have q95 : s * q217 (p' 2) (p' 1) = 1 := by rw [q1]; exact q82
        have q168 : (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) 0) = s * q217 (p' 3) x := q24 3
        have q167 : (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) 1) = s * q217 (p' 2) x := q24 2
        have q166 : (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) 2) = s * q217 (p' 1) x := q24 1
        have q165 : (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) 3) = s * q217 (p' 0) x := q24 0
        have q164 : (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) 4) = s * q217 (p' 4) x := q24 4
        refine ⟨q19, ?_, ?_, ?_⟩
        · have hE := q6 (p' 3) (p' 2) (p' 1) x x s a q93 q94 q95
          rw [q155, mul_zero] at hE
          dsimp only; rw [q168, q167, q166]; exact hE
        · have hE := q6 (p' 3) (p' 2) (p' 1) x (p' 0) s a q93 q94 q95
          rw [q113, q1 (p' 2) (p' 0), q83, q1 (p' 1) (p' 0), q84, q1 x (p' 0)] at hE
          dsimp only; rw [q168, q167, q166, q165]; exact hE
        · have hE := q6 (p' 3) (p' 2) (p' 1) x (p' 4) s a q93 q94 q95
          rw [q139, q114, q1 (p' 1) (p' 4), q112, q1 x (p' 4)] at hE
          dsimp only; rw [q168, q167, q166, q164]; exact hE
      have q120 := hWmem r a b t ha0 ha1 q67.1 htb hta1 q199 q133
      exact ⟨r, t, htb, hta1, q24, q120⟩
    -- Use Classical.choose to build an injective map F → W a
    let rOf (x : ℝ²) : Fin 5 → Fin 4 :=
      if hx : x ∈ F then (q12 x hx).choose else λ _ ↦ 0
    let codeOf (x : ℝ²) : ℕ :=
      let r := rOf x
      256 * (r 0).val + 64 * (r 1).val + 16 * (r 2).val + 4 * (r 3).val + (r 4).val
    have q76 : ∀ x ∈ F, codeOf x ∈ W a := by
      intro x hx
      have q104 := (q12 x hx).choose_spec
      obtain ⟨t, _, _, _, hW⟩ := q104
      simpa only [codeOf, rOf, dif_pos hx] using hW
    have q77 : Set.InjOn codeOf (F : Set ℝ²) := by
      intro x hx y hy hcode
      have q171 : ∃ tx, ∀ i, (![a, b, (a - 1) ^ 2, tx] : Fin 4 → ℝ) (rOf x i) = s * q217 (p' i) x := by
        obtain ⟨tx, _, _, heqx, _⟩ := (q12 x hx).choose_spec
        have q91 : rOf x = (q12 x hx).choose := dif_pos hx
        exact ⟨tx, λ i ↦ by rw [q91]; exact heqx i⟩
      have q170 : ∃ ty, ∀ i, (![a, b, (a - 1) ^ 2, ty] : Fin 4 → ℝ) (rOf y i) = s * q217 (p' i) y := by
        obtain ⟨ty, _, _, heqy, _⟩ := (q12 y hy).choose_spec
        have q90 : rOf y = (q12 y hy).choose := dif_pos hy
        exact ⟨ty, λ i ↦ by rw [q90]; exact heqy i⟩
      have q137 : rOf x = rOf y := by
        dsimp only [codeOf] at hcode
        have q163 := (rOf x 0).isLt; have q162 := (rOf x 1).isLt; have hx2 := (rOf x 2).isLt
        have hx3 := (rOf x 3).isLt; have hx4 := (rOf x 4).isLt
        have hy0 := (rOf y 0).isLt; have hy1 := (rOf y 1).isLt; have hy2 := (rOf y 2).isLt
        have hy3 := (rOf y 3).isLt; have hy4 := (rOf y 4).isLt
        ext i
        rcases q0 i with rfl | rfl | rfl | rfl | rfl <;> omega
      obtain ⟨tx, htx⟩ := q171
      obtain ⟨ty, hty⟩ := q170
      rw [← q137] at hty
      exact q39 q180 q57 hs.ne' htx hty
    calc F.card = (F.image codeOf).card := (Finset.card_image_of_injOn q77).symm
      _ ≤ (W a).card := Finset.card_le_card (λ c hc ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc; exact q76 x hx)
      _ ≤ 6 := hWcard a
  -- Now prove the first conjunct!
  refine ⟨?_, q46⟩
  rintro ⟨a0, b0, c0, d0, e0, hnodup, q194, hbc, hcd, hde, hea⟩ hmult hD5
  let z : Fin 5 → A := ![a0, b0, c0, d0, e0]
  have q60 : Function.Injective z := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hnodup
    rcases hnodup with ⟨⟨q216, h02, h03, q215⟩, ⟨q212, q211, q210⟩, ⟨q207, h24⟩, q202, _⟩
    intro i j hij
    rcases q0 i with rfl | rfl | rfl | rfl | rfl <;>
      rcases q0 j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val] at hij <;>
      first | rfl | exact absurd hij q216 | exact absurd hij h02 | exact absurd hij h03 |
        exact absurd hij q215 | exact absurd hij q212 | exact absurd hij q211 | exact absurd hij q210 |
        exact absurd hij q207 | exact absurd hij h24 | exact absurd hij q202 |
        exact absurd hij.symm q216 | exact absurd hij.symm h02 | exact absurd hij.symm h03 |
        exact absurd hij.symm q215 | exact absurd hij.symm q212 | exact absurd hij.symm q211 |
        exact absurd hij.symm q210 | exact absurd hij.symm q207 | exact absurd hij.symm h24 |
        exact absurd hij.symm q202
  have q22 : ∀ i : Fin 5, dist (z i).1 (z (i + 1)).1 = M := by
    intro i
    rcases q0 i with rfl | rfl | rfl | rfl | rfl
    · exact q194
    · exact hbc
    · exact hcd
    · exact hde
    · exact hea
  let p : Fin 5 → ℝ² := λ i ↦ (z i).1
  have hp : Function.Injective p := λ i j h ↦ q60 (Subtype.ext h)
  let P : Finset ℝ² := Finset.univ.image p
  have q196 : P ⊆ A := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (z i).2
  have hPcard : P.card = 5 := by
    dsimp [P]; rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  let S : Finset ℝ² := A \ P
  have q195 : S ⊆ A := Finset.sdiff_subset
  have hAcard : A.card = 5 + S.card := by
    have hsd : S.card + P.card = A.card := Finset.card_sdiff_add_card_eq_card q196
    omega
  -- No point in S has distance M to any p i (otherwise distanceMultiplicity A M ≥ 6)
  have q100 : ∀ x ∈ S, ∀ i : Fin 5, dist (p i) x ≠ M := by
    intro x hx i hMxi
    have q161 : x ∈ A := (Finset.mem_sdiff.mp hx).1
    have q13 : x ∉ P := (Finset.mem_sdiff.mp hx).2
    let q52 : Finset (ℝ² × ℝ²) :=
      (Finset.univ.image (λ k : Fin 5 ↦ (p k, p (k + 1)))) ∪
      (Finset.univ.image (λ k : Fin 5 ↦ (p (k + 1), p k)))
    have q51 : q52.card = 10 := by
      have q127 : Disjoint (Finset.univ.image (λ k : Fin 5 ↦ (p k, p (k + 1))))
          (Finset.univ.image (λ k : Fin 5 ↦ (p (k + 1), p k))) := by
        rw [Finset.disjoint_left]
        intro pair h1 h2
        obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨k2, _, h2'⟩ := Finset.mem_image.mp h2
        have q179 : k2 + 1 = k1 := hp (Prod.ext_iff.mp h2').1
        have q178 : k2 = k1 + 1 := hp (Prod.ext_iff.mp h2').2
        have q149 : k1 + 1 + 1 = k1 := by rw [← q178, q179]
        have q181 : ∀ k : Fin 5, k + 1 + 1 ≠ k := by decide
        exact q181 k1 q149
      have q123 : Function.Injective (λ k : Fin 5 ↦ (p k, p (k + 1))) :=
        λ k1 k2 h ↦ hp (Prod.ext_iff.mp h).1
      have q122 : Function.Injective (λ k : Fin 5 ↦ (p (k + 1), p k)) :=
        λ k1 k2 h ↦ hp (Prod.ext_iff.mp h).2
      rw [Finset.card_union_of_disjoint q127,
        Finset.card_image_of_injective _ q123, Finset.card_image_of_injective _ q122,
        Finset.card_univ, Fintype.card_fin]
    have q119 : (p i, x) ∉ q52 := by
      intro q50
      rcases Finset.mem_union.mp q50 with h1 | h2
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1
        exact q13 (Finset.mem_image.mpr ⟨k + 1, Finset.mem_univ _, (Prod.ext_iff.mp hk).2⟩)
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
        exact q13 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (Prod.ext_iff.mp hk).2⟩)
    have q118 : (x, p i) ∉ q52 := by
      intro q50
      rcases Finset.mem_union.mp q50 with h1 | h2
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1
        exact q13 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (Prod.ext_iff.mp hk).1⟩)
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
        exact q13 (Finset.mem_image.mpr ⟨k + 1, Finset.mem_univ _, (Prod.ext_iff.mp hk).1⟩)
    have q75 : (p i, x) ≠ (x, p i) := by
      intro h
      exact q13 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Prod.ext_iff.mp h).1⟩)
    have q55 : insert (p i, x) (insert (x, p i) q52) ⊆
        A.offDiag.filter (λ pair : ℝ² × ℝ² ↦ dist pair.1 pair.2 = M) := by
      intro pair hpair
      simp only [Finset.mem_insert] at hpair
      rw [Finset.mem_filter, Finset.mem_offDiag]
      rcases hpair with rfl | rfl | hedge_mem
      · refine ⟨⟨(z i).2, q161, λ h ↦ q13 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)⟩, hMxi⟩
      · refine ⟨⟨q161, (z i).2, λ h ↦ q13 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)⟩,
          by rw [dist_comm]; exact hMxi⟩
      · rcases Finset.mem_union.mp hedge_mem with h1 | h2
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
          refine ⟨⟨(z k).2, (z (k + 1)).2, λ h ↦ by
            have := hp h; rcases q0 k with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)⟩,
            q22 k⟩
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
          refine ⟨⟨(z (k + 1)).2, (z k).2, λ h ↦ by
            have := hp h; rcases q0 k with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)⟩,
            by rw [dist_comm]; exact q22 k⟩
    have hcard12 : 12 ≤ (A.offDiag.filter (λ pair : ℝ² × ℝ² ↦ dist pair.1 pair.2 = M)).card := by
      have h1 := Finset.card_le_card q55
      rw [Finset.card_insert_of_notMem (by simp [q75, q119]),
        Finset.card_insert_of_notMem q118, q51] at h1
      exact h1
    unfold distanceMultiplicity at hmult
    omega
  -- Non-diameter distances have cardinality ≤ 4
  have q101 : M ∈ distanceSet A := by
    unfold distanceSet
    refine Finset.mem_image.mpr ⟨(p 0, p 1), Finset.mem_offDiag.mpr ⟨(z 0).2, (z 1).2,
      λ h ↦ (by decide : (0 : Fin 5) ≠ 1) (hp h)⟩, q22 0⟩
  have q197 : ((distanceSet A).erase M).card ≤ 4 := by
    rw [Finset.card_erase_of_mem q101]; omega
  -- Short chords D are a subset of (distanceSet A).erase M
  have q49 : ∀ i j : Fin 5, s * q217 (p i) (p j) ≤ 1 := by
    intro i j; rw [q3]
    have h1 : dist (p i) (p j) ≤ M := hbd (z i) (z j)
    have h2 : dist (p i) (p j) ^ 2 ≤ M ^ 2 := by nlinarith [dist_nonneg (x := p i) (y := p j)]
    calc s * dist (p i) (p j) ^ 2 ≤ s * M ^ 2 := mul_le_mul_of_nonneg_left h2 hs.le
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hM.ne')
  have q18 : ∀ i : Fin 5, s * q217 (p i) (p (i + 1)) = 1 := by
    intro i; rw [q3]; dsimp [s, p]; rw [q22 i]; exact inv_mul_cancel₀ (pow_ne_zero 2 hM.ne')
  let D := Finset.univ.image (λ i : Fin 5 ↦ dist (z i).1 (z (i + 2)).1)
  have q73 : D ⊆ (distanceSet A).erase M := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hEq
      have q183 := q7 hp hs q49 q18 i
      rw [q3] at q183
      dsimp [s, p] at q183
      rw [hEq, inv_mul_cancel₀ (pow_ne_zero 2 hM.ne')] at q183
      linarith
    · exact Finset.mem_image.mpr ⟨(p i, p (i + 2)), Finset.mem_offDiag.mpr ⟨(z i).2, (z (i + 2)).2,
        λ h ↦ by
          have := hp h; rcases q0 i with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)⟩, rfl⟩
  have hD_le4 : D.card ≤ 4 := (Finset.card_le_card q73).trans q197
  have q9 : ¬ Function.Injective (λ i : Fin 5 ↦ s * q217 (p i) (p (i + 2))) := by
    intro hinj
    have q44 : Function.Injective (λ i : Fin 5 ↦ dist (z i).1 (z (i + 2)).1) := by
      intro i j hij; apply hinj; simp only [q3, p, hij]
    have q99 : D.card = 5 := by
      dsimp [D]; rw [Finset.card_image_of_injective _ q44, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k0, a, b, ha0, ha1, hb0, hb1, q19, hchords⟩ :=
    q11 hp hs q49 q18 q9
  -- Every x ∈ S has all 5 distances to p i inside (distanceSet A).erase M
  have q72 : ∀ x ∈ S, Finset.univ.image (λ i : Fin 5 ↦ dist (p i) x) ⊆ (distanceSet A).erase M := by
    intro x hx d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    have q161 : x ∈ A := (Finset.mem_sdiff.mp hx).1
    have q13 : x ∉ P := (Finset.mem_sdiff.mp hx).2
    refine Finset.mem_erase.mpr ⟨q100 x hx i, ?_⟩
    exact Finset.mem_image.mpr ⟨(p i, x), Finset.mem_offDiag.mpr ⟨(z i).2, q161,
      λ h ↦ q13 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)⟩, rfl⟩
  by_cases hcoll : a = (a - 1) ^ 2 ∨ a = b ∨ b = (a - 1) ^ 2
  · -- Regular pentagon case: S.card ≤ 5 so A.card ≤ 10 ≤ 11
    have ⟨q194, haa1⟩ := q15 ha0 ha1 hb0 hb1 q19 hcoll
    have q56 : ∀ i : Fin 5, s * q217 (p i) (p (i + 2)) = a := by
      intro i
      have hi := hchords (i - k0)
      have q32 : (i - k0) + k0 = i := sub_add_cancel i k0
      have q31 : i - k0 + 2 + k0 = i + 2 := by rw [add_right_comm, sub_add_cancel]
      rw [q32, q31] at hi
      rw [hi]
      rcases q0 (i - k0) with h | h | h | h | h <;> rw [h] <;> simp [q194.symm, haa1.symm]
    have hS5 : S.card ≤ 5 :=
      q21 hNT q195 (λ i ↦ (z i).2)
        (λ i h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        hp hs ha0 ha1 q18 q56
        (λ x hx ↦ (Finset.card_le_card (q72 x hx)).trans q197)
    omega
  · -- Symmetric non-regular pentagon case: D.card = 3, apply q46!
    have q143 : a ≠ (a - 1) ^ 2 := λ h ↦ hcoll (Or.inl h)
    have q142 : a ≠ b := λ h ↦ hcoll (Or.inr (Or.inl h))
    have q141 : b ≠ (a - 1) ^ 2 := λ h ↦ hcoll (Or.inr (Or.inr h))
    have q198 : D.card = 3 := by
      have hda : dist (p (0 + k0)) (p (0 + 2 + k0)) ∈ D := by
        have : 0 + 2 + k0 = (0 + k0) + 2 := add_right_comm 0 2 k0
        rw [this]; exact Finset.mem_image.mpr ⟨0 + k0, Finset.mem_univ _, rfl⟩
      have hdb : dist (p (2 + k0)) (p (2 + 2 + k0)) ∈ D := by
        have : 2 + 2 + k0 = (2 + k0) + 2 := add_right_comm 2 2 k0
        rw [this]; exact Finset.mem_image.mpr ⟨2 + k0, Finset.mem_univ _, rfl⟩
      have hdc : dist (p (3 + k0)) (p (3 + 2 + k0)) ∈ D := by
        have : 3 + 2 + k0 = (3 + k0) + 2 := add_right_comm 3 2 k0
        rw [this]; exact Finset.mem_image.mpr ⟨3 + k0, Finset.mem_univ _, rfl⟩
      have q145 : D = {dist (p (0 + k0)) (p (0 + 2 + k0)),
          dist (p (2 + k0)) (p (2 + 2 + k0)),
          dist (p (3 + k0)) (p (3 + 2 + k0))} := by
        apply Finset.Subset.antisymm
        · intro d hd
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
          have hi := hchords (i - k0)
          have q32 : (i - k0) + k0 = i := sub_add_cancel i k0
          have q31 : i - k0 + 2 + k0 = i + 2 := by rw [add_right_comm, sub_add_cancel]
          rw [q32, q31] at hi
          have h0 := hchords 0; have h2 := hchords 2; have h3 := hchords 3
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have q97 : s * q217 (p i) (p (i + 2)) = s * q217 (p (0 + k0)) (p (0 + 2 + k0)) ∨
              s * q217 (p i) (p (i + 2)) = s * q217 (p (2 + k0)) (p (2 + 2 + k0)) ∨
              s * q217 (p i) (p (i + 2)) = s * q217 (p (3 + k0)) (p (3 + 2 + k0)) := by
            rw [hi, h0, h2, h3]
            rcases q0 (i - k0) with h | h | h | h | h <;> rw [h] <;> simp
          rcases q97 with h | h | h
          · left; rw [q3, q3] at h; have := mul_left_cancel₀ hs.ne' h
            nlinarith [dist_nonneg (x := p i) (y := p (i + 2)), dist_nonneg (x := p (0 + k0)) (y := p (0 + 2 + k0))]
          · right; left; rw [q3, q3] at h; have := mul_left_cancel₀ hs.ne' h
            nlinarith [dist_nonneg (x := p i) (y := p (i + 2)), dist_nonneg (x := p (2 + k0)) (y := p (2 + 2 + k0))]
          · right; right; rw [q3, q3] at h; have := mul_left_cancel₀ hs.ne' h
            nlinarith [dist_nonneg (x := p i) (y := p (i + 2)), dist_nonneg (x := p (3 + k0)) (y := p (3 + 2 + k0))]
        · intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl <;> assumption
      rw [q145, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        intro h
        have q169 : s * q217 (p (2 + k0)) (p (2 + 2 + k0)) = s * q217 (p (3 + k0)) (p (3 + 2 + k0)) := by
          rw [q3, q3, h]
        rw [hchords 2, hchords 3] at q169; exact q141 q169
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · intro h
          have q169 : s * q217 (p (0 + k0)) (p (0 + 2 + k0)) = s * q217 (p (2 + k0)) (p (2 + 2 + k0)) := by
            rw [q3, q3, h]
          rw [hchords 0, hchords 2] at q169; exact q142 q169
        · intro h
          have q169 : s * q217 (p (0 + k0)) (p (0 + 2 + k0)) = s * q217 (p (3 + k0)) (p (3 + 2 + k0)) := by
            rw [q3, q3, h]
          rw [hchords 0, hchords 3] at q169; exact q143 q169
    have q79 : S ⊆ A.filter (λ x ↦ (Finset.univ.image (λ i : Fin 5 ↦ dist (z i).1 x) \ D).card ≤ 1) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, ?_⟩
      have q61 : Finset.univ.image (λ i : Fin 5 ↦ dist (z i).1 x) \ D ⊆
          (distanceSet A).erase M \ D :=
        Finset.sdiff_subset_sdiff (q72 x hx) (Finset.Subset.refl D)
      have q58 : ((distanceSet A).erase M \ D).card ≤ 1 := by
        have := Finset.card_sdiff_add_card_eq_card q73
        omega
      exact (Finset.card_le_card q61).trans q58
    have hS6 : S.card ≤ 6 := (Finset.card_le_card q79).trans (q46 z q60 q22 q198)
    omega

end OMA.E1082Geom

theorem OMA.solution :
    OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 :=
  OMA.E1082Geom.main_geom
