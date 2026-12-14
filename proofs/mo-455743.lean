import OMAStatements.S_mo_455743
import Mathlib
namespace OMA.S_mo_455743

theorem hom_zero {R A : Type} [CommRing R] [CommRing A] (f : R → A) (hf : IsRingHom f) : f 0 = 0 := by
  have h := hf.2.1 0 0
  simp only [add_zero] at h
  linear_combination -h

theorem hom_neg {R A : Type} [CommRing R] [CommRing A] (f : R → A) (hf : IsRingHom f) (x : R) :
    f (-x) = -f x := by
  have h := hf.2.1 x (-x)
  rw [add_neg_cancel, hom_zero f hf] at h
  linear_combination -h

theorem hom_sub {R A : Type} [CommRing R] [CommRing A] (f : R → A) (hf : IsRingHom f) (x y : R) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, hf.2.1, hom_neg f hf, ← sub_eq_add_neg]

theorem hom_int {R A : Type} [CommRing R] [CommRing A] (f : R → A) (hf : IsRingHom f) (k : Int) :
    f (k : R) = (k : A) := by
  induction k using Int.induction_on with
  | zero => simpa using hom_zero f hf
  | succ n ih => push_cast at ih ⊢; rw [hf.2.1, ih, hf.1]
  | pred n ih => push_cast at ih ⊢; rw [hom_sub f hf, ih, hf.1]

end OMA.S_mo_455743

open OMA.S_mo_455743 in
/-- Lift elements through the surjection and use that k-multiples map to k-multiples; the square-zero algebra laws are ring identities; k-derivations correspond to ring maps a + k d a, and on Q x Q the swap gives a k-derivation whose double is not one. -/
theorem OMA.solution : type_of% @OMA.S_mo_455743.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro R A _ _ k f hf hsurj
    constructor
    · intro hsq a b ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := hsurj x
      obtain ⟨s, rfl⟩ := hsurj y
      have ha : f (a - (k : R) * r) = 0 := by
        rw [hom_sub f hf, hf.2.2, hom_int f hf, hx, sub_self]
      have hb : f (b - (k : R) * s) = 0 := by
        rw [hom_sub f hf, hf.2.2, hom_int f hf, hy, sub_self]
      obtain ⟨t, ht⟩ := hsq _ _ ha hb
      exact ⟨t + r * b + a * s - (k : R) * r * s, by linear_combination ht⟩
    · intro h a b ha hb
      exact h a b ⟨0, by rw [ha, mul_zero]⟩ ⟨0, by rw [hb, mul_zero]⟩
  · intro R A _ _ k f hf hsq r₁ r₂ a h12 ha
    have h0 : f (r₁ - r₂) = 0 := by rw [hom_sub f hf, h12, sub_self]
    obtain ⟨r, hr⟩ := hsq _ _ h0 ha
    exact ⟨r, by linear_combination hr⟩
  · intro k hk
    refine ⟨?_, Int.emod_self, by omega, ?_⟩
    · intro a b ha hb
      obtain ⟨x, rfl⟩ := Int.dvd_of_emod_eq_zero ha
      exact ⟨x * b, by ring⟩
    · intro a _ h
      exact mul_self_eq_zero.mp h
  · intro A _ k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q r; simp only [sqModMul, Prod.mk.injEq]; constructor <;> ring
    · intro p q; simp only [sqModMul, Prod.mk.injEq]; constructor <;> ring
    · intro p; simp only [sqModMul]; ext <;> simp
    · intro p q r; simp only [sqModMul, sqModAdd, Prod.mk.injEq]; constructor <;> ring
    · intro p q; rfl
    · intro p q hp hq
      refine ⟨(0, p.2 * q.2), ?_⟩
      simp only [sqModMul, hp, hq, Prod.mk.injEq]
      constructor <;> ring
  · intro A _ k d
    constructor
    · rintro ⟨h1, hadd, hmul⟩
      refine ⟨h1, fun a b => ?_, fun a b => ?_⟩
      · have := hadd a b; simp only [sqModAdd, Prod.mk.injEq] at this; exact this.2
      · have := hmul a b; simp only [sqModMul, Prod.mk.injEq] at this
        rw [this.2]; ring
    · rintro ⟨h1, hadd, hmul⟩
      refine ⟨h1, fun a b => ?_, fun a b => ?_⟩
      · simp only [sqModAdd, hadd]
      · simp only [sqModMul, hmul, Prod.mk.injEq, true_and]; ring
  · intro A _ k d ⟨h1, hadd, hmul⟩
    refine ⟨⟨?_, fun a b => ?_, fun a b => ?_⟩, fun a => ⟨d a, by ring⟩⟩
    · show 1 + (k : A) * d 1 = 1
      rw [h1]; ring
    · show (a + b) + (k : A) * d (a + b) = (a + (k : A) * d a) + (b + (k : A) * d b)
      rw [hadd]; ring
    · show (a * b) + (k : A) * d (a * b) = (a + (k : A) * d a) * (b + (k : A) * d b)
      rw [hmul]; ring
  · intro A _ k hk φ b hφ hb
    have hφ1 := hφ.1
    have hφa := hφ.2.1
    have hφm := hφ.2.2
    refine ⟨⟨?_, fun x y => ?_, fun x y => ?_⟩, ?_⟩
    · apply hk
      rw [← hb, hφ1, sub_self]
    · rw [← sub_eq_zero]; apply hk
      have e1 := hb (x + y); have e2 := hb x; have e3 := hb y
      rw [hφa] at e1
      linear_combination -e1 + e2 + e3
    · rw [← sub_eq_zero]; apply hk
      have e1 := hb (x * y); have e2 := hb x; have e3 := hb y
      rw [hφm] at e1
      have ex : φ x = x + (k : A) * b x := by linear_combination e2
      have ey : φ y = y + (k : A) * b y := by linear_combination e3
      rw [ex, ey] at e1
      linear_combination -e1
    · intro d hd
      funext a
      rw [← sub_eq_zero]; apply hk
      have := hb a
      rw [hd a] at this
      linear_combination this
  · intro A _ d₁ d₂ c ⟨a1, b1, m1⟩ ⟨a2, b2, m2⟩
    constructor
    · refine ⟨by simp [a1, a2], fun x y => by simp only [b1, b2]; ring,
        fun x y => by simp only [m1, m2]; push_cast; ring⟩
    · refine ⟨by simp [a1], fun x y => by simp only [b1]; ring,
        fun x y => by simp only [m1]; push_cast; ring⟩
  · intro k hk
    have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    refine ⟨ℚ × ℚ, inferInstance, fun p => ((p.2 - p.1) / k, (p.1 - p.2) / k), ⟨?_, ?_, ?_⟩, ?_⟩
    · ext <;> simp
    · intro a b; ext <;> simp <;> ring
    · intro a b
      ext <;> simp <;> field_simp <;> ring
    · rintro ⟨_, _, hm⟩
      have := congrArg Prod.fst (hm (1, 0) (1, 0))
      simp at this
      field_simp at this
      norm_num at this
