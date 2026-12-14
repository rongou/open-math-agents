import OMAStatements.S_mo_354243
import Mathlib

open OMA.S_mo_354243

namespace OMAHelper

def G {n : ℕ} (p : HomogPoly n) (i : ℕ) : ℤ := if h : i < n + 1 then p ⟨i, h⟩ else 0

lemma G_ext {n : ℕ} {p q : HomogPoly n} : p = q ↔ ∀ i, G p i = G q i := by
  constructor
  · rintro rfl; simp
  · intro h; funext k; have := h k.val; simpa [G, k.isLt] using this

lemma G_van {n : ℕ} (p : HomogPoly n) {i : ℕ} (hi : n + 1 ≤ i) : G p i = 0 := by
  simp only [G]; split_ifs <;> first | rfl | omega

lemma G_mulX0 {n : ℕ} (p : HomogPoly n) (i : ℕ) : G (HomogPoly.mulX0 p) i = G p i := by
  simp only [G, HomogPoly.mulX0]; split_ifs <;> first | rfl | omega

lemma G_mulX1 {n : ℕ} (p : HomogPoly n) (i : ℕ) :
    G (HomogPoly.mulX1 p) i = if 0 < i then G p (i - 1) else 0 := by
  simp only [G, HomogPoly.mulX1]; split_ifs <;> first | rfl | omega

lemma G_add {n : ℕ} (p q : HomogPoly n) (i : ℕ) : G (HomogPoly.add p q) i = G p i + G q i := by
  simp only [G, HomogPoly.add]; split_ifs <;> simp

lemma G_sub {n : ℕ} (p q : HomogPoly n) (i : ℕ) : G (HomogPoly.sub p q) i = G p i - G q i := by
  simp only [G, HomogPoly.sub]; split_ifs <;> simp

lemma G_neg {n : ℕ} (p : HomogPoly n) (i : ℕ) : G (HomogPoly.neg p) i = - G p i := by
  simp only [G, HomogPoly.neg]; split_ifs <;> simp

lemma G_zero (n : ℕ) (i : ℕ) : G (HomogPoly.zero n) i = 0 := by
  simp only [G, HomogPoly.zero]; split_ifs <;> simp

lemma G_cubic {d : ℕ} (p2 p3 p4 : HomogPoly d) (k : ℕ) :
    G (cubicPartialMap p2 p3 p4) k = G p2 k + (if 2 ≤ k then G p3 (k - 2) else 0)
      + (if 3 ≤ k then G p4 (k - 3) else 0) := by
  simp only [cubicPartialMap, G_add, G_mulX0, G_mulX1]
  rcases k with _ | _ | _ | k <;> simp

theorem part4 (m : Nat) (p2 p3 p4 : HomogPoly (m + 2)) :
      cubicPartialMap p2 p3 p4 = HomogPoly.zero (m + 5) ↔
      ∃ uv : HomogPoly (m + 1) × HomogPoly m,
        (p2 = HomogPoly.mulX1 (HomogPoly.mulX1 uv.2) ∧
          p3 = HomogPoly.sub (HomogPoly.mulX1 uv.1)
            (HomogPoly.mulX0 (HomogPoly.mulX0 uv.2)) ∧
          p4 = HomogPoly.neg (HomogPoly.mulX0 uv.1)) ∧
        ∀ uv' : HomogPoly (m + 1) × HomogPoly m,
          (p2 = HomogPoly.mulX1 (HomogPoly.mulX1 uv'.2) ∧
            p3 = HomogPoly.sub (HomogPoly.mulX1 uv'.1)
              (HomogPoly.mulX0 (HomogPoly.mulX0 uv'.2)) ∧
            p4 = HomogPoly.neg (HomogPoly.mulX0 uv'.1)) → uv' = uv := by
  rw [G_ext]
  simp only [G_cubic, G_zero]
  constructor
  · intro E
    have E0 := E 0
    have E1 := E 1
    have E2 := E 2
    have E3 : ∀ j, G p2 (j + 3) + G p3 (j + 1) + G p4 j = 0 := by
      intro j; have := E (j + 3); simpa using this
    have hp4 : G p4 (m + 2) = 0 := by
      have := E3 (m + 2)
      rw [G_van p2 (by omega), G_van p3 (by omega)] at this; linarith
    simp at E0 E1 E2
    let u : HomogPoly (m + 1) := fun j => - p4 ⟨j.val, by omega⟩
    let v : HomogPoly m := fun j => p2 ⟨j.val + 2, by omega⟩
    have hu : ∀ j, G u j = - G p4 j := by
      intro j
      by_cases hj : j < m + 2
      · simp [G, u, hj, show j < m + 3 by omega]
      · by_cases hj2 : j = m + 2
        · subst hj2; rw [hp4]; simp [G]
        · rw [G_van p4 (by omega)]; simp [G, hj]
    have hv : ∀ j, G v j = G p2 (j + 2) := by
      intro j
      by_cases hj : j < m + 1
      · simp [G, v, hj, show j + 2 < m + 3 by omega]
      · rw [G_van p2 (by omega)]; simp [G, hj]
    refine ⟨(u, v), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [G_ext]; intro i
      simp only [G_mulX1, hv]
      rcases i with _ | _ | i
      · simpa using E0
      · simpa using E1
      · simp
    · rw [G_ext]; intro i
      simp only [G_sub, G_mulX1, G_mulX0, hu, hv]
      rcases i with _ | i
      · simp; linarith
      · have := E3 i; simp; linarith
    · rw [G_ext]; intro i
      simp only [G_neg, G_mulX0, hu]; ring
    · rintro ⟨u', v'⟩ ⟨h2, h3, h4⟩
      rw [G_ext] at h2 h4
      simp only [Prod.mk.injEq, G_ext]
      constructor
      · intro j; have := h4 j; simp only [G_neg, G_mulX0] at this; rw [hu]; linarith
      · intro j; have := h2 (j + 2); simp only [G_mulX1] at this; rw [hv]; simpa using this.symm
  · rintro ⟨⟨u, v⟩, ⟨h2, h3, h4⟩, -⟩
    subst h2 h3 h4
    intro k
    simp only [G_sub, G_neg, G_mulX1, G_mulX0]
    rcases k with _ | _ | _ | k <;> simp

theorem part4b (p2 p3 p4 : HomogPoly 1) :
      cubicPartialMap p2 p3 p4 = HomogPoly.zero 4 ↔
      ∃ u : HomogPoly 0,
        (p2 = HomogPoly.zero 1 ∧ p3 = HomogPoly.mulX1 u ∧
          p4 = HomogPoly.neg (HomogPoly.mulX0 u)) ∧
        ∀ u' : HomogPoly 0,
          (p2 = HomogPoly.zero 1 ∧ p3 = HomogPoly.mulX1 u' ∧
            p4 = HomogPoly.neg (HomogPoly.mulX0 u')) → u' = u := by
  rw [G_ext]
  simp only [G_cubic, G_zero]
  constructor
  · intro E
    have E0 := E 0
    have E1 := E 1
    have E2 := E 2
    have E3 := E 3
    have E4 := E 4
    simp [G] at E0 E1 E2 E3 E4
    refine ⟨fun _ => p3 1, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [G_ext]; intro i; rw [G_zero]
      rcases i with _ | _ | i
      · simpa [G] using E0
      · simpa [G] using E1
      · exact G_van _ (by omega)
    · rw [G_ext]; intro i; rw [G_mulX1]
      rcases i with _ | _ | i
      · simpa [G] using E2
      · simp [G]
      · simp [G]
    · rw [G_ext]; intro i; rw [G_neg, G_mulX0]
      rcases i with _ | _ | i
      · simp [G]; linarith
      · simpa [G] using E4
      · simp [G]
    · rintro u' ⟨-, h3, -⟩
      funext j
      have := congrFun h3 1
      simp [HomogPoly.mulX1] at this
      rw [this]
      congr 1
      exact Fin.ext (by have := j.isLt; simp)
  · rintro ⟨u, ⟨h2, h3, h4⟩, -⟩
    subst h2 h3 h4
    intro k
    simp only [G_zero, G_neg, G_mulX1, G_mulX0]
    rcases k with _ | _ | _ | k <;> simp

theorem scroll : scrollDegreeGr25 = 320 := by
  simp only [scrollDegreeGr25, Gr25Chow.integral, sym4TopChern, Gr25Chow.mul, Gr25Chow.mulC1, Gr25Chow.mulC2, Gr25Chow.smul, Gr25Chow.sub, Gr25Chow.add, Gr25Chow.neg, Gr25Chow.c1, Gr25Chow.c2]
  norm_num

theorem fulton : fultonIncidentCount = 81 := by decide

end OMAHelper

open OMAHelper in
theorem OMA.solution : type_of% @OMA.S_mo_354243.main := by
  refine ⟨?_, ?_, ?_, ?_, scroll, ?_, ?_, ?_, by decide, by decide, by decide, fulton,
    ?_, ?_, ?_, ?_, part4b, part4⟩
  · intro x y z
    obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := x
    obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := y
    obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := z
    simp only [Gr25Chow.add, Gr25Chow.neg, Gr25Chow.zero, Gr25Chow.one, Gr25Chow.mul, Gr25Chow.mulC1, Gr25Chow.mulC2, Gr25Chow.smul, Gr25Chow.sub, Gr25Chow.mk.injEq]
    and_intros <;> ring
  · simp only [Gr25Chow.mul, Gr25Chow.mulC1, Gr25Chow.mulC2, Gr25Chow.smul, Gr25Chow.sub, Gr25Chow.add, Gr25Chow.neg, Gr25Chow.c1, Gr25Chow.c2, Gr25Chow.zero, Gr25Chow.mk.injEq]
    norm_num
  · intro a b; ring
  · simp only [sym4TopChern, Gr25Chow.mul, Gr25Chow.mulC1, Gr25Chow.mulC2, Gr25Chow.smul, Gr25Chow.sub, Gr25Chow.add, Gr25Chow.neg, Gr25Chow.c1, Gr25Chow.c2, Gr25Chow.sigma32, Gr25Chow.mk.injEq]
    norm_num
  · intro x y z
    obtain ⟨_,_,_,_,_,_,_,_⟩ := x
    obtain ⟨_,_,_,_,_,_,_,_⟩ := y
    obtain ⟨_,_,_,_,_,_,_,_⟩ := z
    simp only [IncidenceChow.add, IncidenceChow.neg, IncidenceChow.zero, IncidenceChow.one, IncidenceChow.mul, IncidenceChow.mulH, IncidenceChow.mulXi, IncidenceChow.smul, IncidenceChow.mk.injEq]
    and_intros <;> ring
  · simp only [IncidenceChow.add, IncidenceChow.zero, IncidenceChow.h, IncidenceChow.xi, IncidenceChow.mul, IncidenceChow.mulH, IncidenceChow.mulXi, IncidenceChow.smul, IncidenceChow.mk.injEq]
    norm_num
  · intro x y
    obtain ⟨_,_,_,_,_,_,_,_⟩ := x
    obtain ⟨_,_,_,_,_,_,_,_⟩ := y
    simp only [pullbackC0, LineChow.add, LineChow.mul, IncidenceChow.add, IncidenceChow.mul, IncidenceChow.mulH, IncidenceChow.mulXi, IncidenceChow.smul, LineChow.mk.injEq]
    and_intros <;> first | trivial | ring
  · intro d
    have h1 := d.scrollClass_eq
    have h2 := d.adjunction_eq
    have h3 := d.scrollRestrict_eq
    have h4 := d.incidentCount_eq
    rw [scroll] at h1
    rw [fulton]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro d1 d2
    have := d1.scrollClass_eq
    have := d1.adjunction_eq
    have := d1.scrollRestrict_eq
    have := d1.incidentCount_eq
    have := d2.scrollClass_eq
    have := d2.adjunction_eq
    have := d2.scrollRestrict_eq
    have := d2.incidentCount_eq
    rw [scroll] at *
    omega
  · exact ⟨⟨80, -2, 82, 81, by rw [scroll]; norm_num, by norm_num, by norm_num, by norm_num⟩, rfl⟩
  · intro x0 x1 h0 _ h1
    constructor
    · simpa using h0
    · simpa using h1
