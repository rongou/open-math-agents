import OMAReductions.R_Green69_green_69_R5
import Mathlib

/-!
Write T_c for the triples of T with third coordinate c ∈ A₃. Two distinct triples of T_c
differ in both their first and second coordinates, and a triple is determined by any two
of its coordinates.

* Cauchy–Schwarz over c: |T|² ≤ |A₃| Σ|T_c|², and the ordered pairs in T_c² are the
  diagonal (|T| of them) plus pairs that inject into Q₂.
* Power mean over c: |T|³ ≤ |A₃|² Σ|T_c|³. Triples of distinct elements inject into Q₃;
  the others have two equal entries and inject into A₁ × T in three ways.
* Q₂ splits over (b₁, b₂) with b₁ ≠ b₂ into copies of S(b₁, b₂); Cauchy–Schwarz over A₂²
  and s² = s(s-1) + s give the third bound. Double counting gives W₁ = Σ_{q ∈ S₄} w(q), and
  Cauchy–Schwarz over S₄ gives the fourth.
* P is the 3 × 3 determinant whose rows are the line coefficients
  (a_y - b_y, b_x - a_x, a_x b_y - a_y b_x) of the three lines a_i b_i. Every term has
  degree 1 + 1 + 2 = 4. The common point (c_x, c_y, 1) lies in the kernel, so the
  determinant vanishes on Q₃; it is -1 at the lines x = 0, y = 0, x + y = 1, so P ≠ 0.
-/

namespace OMA.P_Green69_green_69_R5_H2
open scoped Classical
open MvPolynomial

abbrev Pt := ℝ × ℝ
abbrev Tr := Pt × Pt × Pt

lemma cs2 {α β : Type*} [DecidableEq β] (s : Finset α) (K : Finset β) (f : α → β)
    (hf : ∀ x ∈ s, f x ∈ K) :
    s.card ^ 2 ≤ K.card * ((s ×ˢ s).filter (fun p => f p.1 = f p.2)).card := by
  have h1 : ((s ×ˢ s).filter (fun p => f p.1 = f p.2)).card =
      ∑ k ∈ K, (s.filter (fun x => f x = k)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := K)
      (fun p hp => hf _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hk⟩
      exact ⟨⟨hx, hk⟩, hy, hxy.symm.trans hk⟩
    · rintro ⟨⟨hx, hk⟩, hy, hk'⟩
      exact ⟨⟨⟨hx, hy⟩, hk.trans hk'.symm⟩, hk⟩
  rw [Finset.card_eq_sum_card_fiberwise hf, h1]
  exact sq_sum_le_card_mul_sum_sq

lemma cs3 {α β : Type*} [DecidableEq β] (s : Finset α) (K : Finset β) (f : α → β)
    (hf : ∀ x ∈ s, f x ∈ K) :
    s.card ^ 3 ≤ K.card ^ 2 *
      ((s ×ˢ (s ×ˢ s)).filter (fun p => f p.1 = f p.2.1 ∧ f p.1 = f p.2.2)).card := by
  have h1 : ((s ×ˢ (s ×ˢ s)).filter (fun p => f p.1 = f p.2.1 ∧ f p.1 = f p.2.2)).card =
      ∑ k ∈ K, (s.filter (fun x => f x = k)).card ^ 3 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : α × α × α => f p.1) (t := K)
      (fun p hp => hf _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (s.filter (fun x => f x = k)).card ^ 3 = ((s.filter (fun x => f x = k)) ×ˢ
      ((s.filter (fun x => f x = k)) ×ˢ (s.filter (fun x => f x = k)))).card by
        rw [Finset.card_product, Finset.card_product]; ring]
    congr 1
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy, hz⟩, hxy, hxz⟩, hk⟩
      exact ⟨⟨hx, hk⟩, ⟨hy, hxy.symm.trans hk⟩, hz, hxz.symm.trans hk⟩
    · rintro ⟨⟨hx, hk⟩, ⟨hy, hk'⟩, hz, hk''⟩
      exact ⟨⟨⟨hx, hy, hz⟩, hk.trans hk'.symm, hk.trans hk''.symm⟩, hk⟩
  rw [Finset.card_eq_sum_card_fiberwise hf, h1]
  exact pow_sum_le_card_mul_sum_pow (fun _ _ => Nat.zero_le _) 2

lemma sq_split (s : ℕ) : s ^ 2 = s * (s - 1) + s := by
  cases s with
  | zero => simp
  | succ n => simp; ring

section
variable {A₁ A₂ A₃ : Finset Pt} {T : Finset Tr}

lemma memT (hT : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃)) {a b c : Pt} (h : (a, b, c) ∈ T) :
    a ∈ A₁ ∧ b ∈ A₂ ∧ c ∈ A₃ := by
  have := hT h
  simp only [Finset.mem_product] at this
  exact this

lemma part1 (hT : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃))
    (u1 : ∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂)
    (u2 : ∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂)
    (u3 : ∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂) :
    T.card ^ 2 ≤ A₃.card * ((((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p =>
      p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)).card + T.card) := by
  have hf : ∀ t ∈ T, t.2.2 ∈ A₃ := fun t ht => by
    obtain ⟨a, b, c⟩ := t; exact (memT hT ht).2.2
  refine (cs2 T A₃ (fun t => t.2.2) hf).trans (Nat.mul_le_mul_left _ ?_)
  show ((T ×ˢ T).filter (fun p : Tr × Tr => p.1.2.2 = p.2.2.2)).card ≤ _
  rw [← Finset.card_filter_add_card_filter_not (fun p : Tr × Tr => p.1 = p.2), add_comm]
  apply add_le_add
  · apply Finset.card_le_card_of_injOn (fun p : Tr × Tr => ((p.1.1, p.1.2.1), (p.2.1, p.2.2.1)))
    · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ hp
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
        Set.mem_ofPred_eq] at hp
      obtain ⟨⟨⟨h1, h2⟩, rfl⟩, hne⟩ := hp
      have m1 := memT hT h1
      have m2 := memT hT h2
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Set.mem_ofPred_eq]
      refine ⟨⟨⟨m1.1, m1.2.1⟩, m2.1, m2.2.1⟩, ?_, ?_, c, m1.2.2, h1, h2⟩
      · rintro rfl
        exact hne ⟨rfl, u2 _ _ _ _ h1 h2, rfl⟩
      · rintro rfl
        exact hne ⟨u3 _ _ _ _ h1 h2, rfl, rfl⟩
    · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ hp ⟨⟨x, y, z⟩, ⟨x', y', z'⟩⟩ hq heq
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
        Set.mem_ofPred_eq] at hp hq heq
      obtain ⟨⟨⟨h1, h2⟩, rfl⟩, -⟩ := hp
      obtain ⟨⟨⟨k1, k2⟩, rfl⟩, -⟩ := hq
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := heq
      obtain rfl := u1 _ _ _ _ h1 k1
      rfl
  · apply Finset.card_le_card_of_injOn Prod.fst
    · rintro ⟨t, t'⟩ hp
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
        Set.mem_ofPred_eq] at hp
      exact hp.1.1.1
    · rintro ⟨t, t'⟩ hp ⟨s, s'⟩ hq heq
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
        Set.mem_ofPred_eq] at hp hq heq
      obtain ⟨-, rfl⟩ := hp
      obtain ⟨-, rfl⟩ := hq
      subst heq
      rfl

lemma part2 (hT : T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃))
    (u1 : ∀ a b c₁ c₂, (a, b, c₁) ∈ T → (a, b, c₂) ∈ T → c₁ = c₂)
    (u2 : ∀ a b₁ b₂ c, (a, b₁, c) ∈ T → (a, b₂, c) ∈ T → b₁ = b₂)
    (u3 : ∀ a₁ a₂ b c, (a₁, b, c) ∈ T → (a₂, b, c) ∈ T → a₁ = a₂) :
    T.card ^ 3 ≤ A₃.card ^ 2 * ((((A₁ ×ˢ A₂) ×ˢ ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂))).filter (fun p =>
      p.1.1 ≠ p.2.1.1 ∧ p.1.1 ≠ p.2.2.1 ∧ p.2.1.1 ≠ p.2.2.1 ∧
      p.1.2 ≠ p.2.1.2 ∧ p.1.2 ≠ p.2.2.2 ∧ p.2.1.2 ≠ p.2.2.2 ∧
      ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1.1, p.2.1.2, c) ∈ T ∧
        (p.2.2.1, p.2.2.2, c) ∈ T)).card + 3 * A₁.card * T.card) := by
  have hf : ∀ t ∈ T, t.2.2 ∈ A₃ := fun t ht => by
    obtain ⟨a, b, c⟩ := t; exact (memT hT ht).2.2
  refine (cs3 T A₃ (fun t => t.2.2) hf).trans (Nat.mul_le_mul_left _ ?_)
  show ((T ×ˢ (T ×ˢ T)).filter (fun p : Tr × Tr × Tr =>
    p.1.2.2 = p.2.1.2.2 ∧ p.1.2.2 = p.2.2.2.2)).card ≤ _
  set D := (T ×ˢ (T ×ˢ T)).filter (fun p : Tr × Tr × Tr =>
    p.1.2.2 = p.2.1.2.2 ∧ p.1.2.2 = p.2.2.2.2) with hD
  rw [← Finset.card_filter_add_card_filter_not
    (fun p : Tr × Tr × Tr => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)]
  apply add_le_add
  · apply Finset.card_le_card_of_injOn (fun p : Tr × Tr × Tr =>
      ((p.1.1, p.1.2.1), ((p.2.1.1, p.2.1.2.1), (p.2.2.1, p.2.2.2.1))))
    · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
      simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
        Set.mem_ofPred_eq, ne_eq] at hp
      obtain ⟨⟨⟨h1, h2, h3⟩, rfl, rfl⟩, n12, n13, n23⟩ := hp
      have m1 := memT hT h1
      have m2 := memT hT h2
      have m3 := memT hT h3
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Set.mem_ofPred_eq]
      refine ⟨⟨⟨m1.1, m1.2.1⟩, ⟨m2.1, m2.2.1⟩, m3.1, m3.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_,
        c, m1.2.2, h1, h2, h3⟩
      · rintro rfl; exact n12 ⟨rfl, u2 _ _ _ _ h1 h2, rfl⟩
      · rintro rfl; exact n13 ⟨rfl, u2 _ _ _ _ h1 h3, rfl⟩
      · rintro rfl; exact n23 ⟨rfl, u2 _ _ _ _ h2 h3, rfl⟩
      · rintro rfl; exact n12 ⟨u3 _ _ _ _ h1 h2, rfl, rfl⟩
      · rintro rfl; exact n13 ⟨u3 _ _ _ _ h1 h3, rfl, rfl⟩
      · rintro rfl; exact n23 ⟨u3 _ _ _ _ h2 h3, rfl, rfl⟩
    · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
        ⟨⟨x, y, z⟩, ⟨x', y', z'⟩, ⟨x'', y'', z''⟩⟩ hq heq
      simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
        Set.mem_ofPred_eq] at hp hq heq
      obtain ⟨⟨⟨h1, h2, h3⟩, rfl, rfl⟩, -⟩ := hp
      obtain ⟨⟨⟨k1, k2, k3⟩, rfl, rfl⟩, -⟩ := hq
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ := heq
      obtain rfl := u1 _ _ _ _ h1 k1
      rfl
  · have hsub : D.filter (fun p => ¬ (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)) ⊆
        (D.filter (fun p => p.1 = p.2.1) ∪ D.filter (fun p => p.1 = p.2.2)) ∪
          D.filter (fun p => p.2.1 = p.2.2) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpD, hnd⟩ := hp
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases e1 : p.1 = p.2.1
      · exact Or.inl (Or.inl ⟨hpD, e1⟩)
      by_cases e2 : p.1 = p.2.2
      · exact Or.inl (Or.inr ⟨hpD, e2⟩)
      by_cases e3 : p.2.1 = p.2.2
      · exact Or.inr ⟨hpD, e3⟩
      exact absurd ⟨e1, e2, e3⟩ hnd
    have hN1 : (D.filter (fun p => p.1 = p.2.1)).card ≤ A₁.card * T.card := by
      rw [← Finset.card_product]
      apply Finset.card_le_card_of_injOn (fun p : Tr × Tr × Tr => (p.2.2.1, p.1))
      · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
        simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
          Set.mem_ofPred_eq] at hp
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
        exact ⟨(memT hT hp.1.1.2.2).1, hp.1.1.1⟩
      · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
          ⟨⟨x, y, z⟩, ⟨x', y', z'⟩, ⟨x'', y'', z''⟩⟩ hq heq
        simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
          Set.mem_ofPred_eq] at hp hq heq
        obtain ⟨⟨⟨h1, h2, h3⟩, rfl, rfl⟩, rfl, rfl, -⟩ := hp
        obtain ⟨⟨⟨k1, k2, k3⟩, rfl, rfl⟩, rfl, rfl, -⟩ := hq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        obtain rfl := u2 _ _ _ _ h3 k3
        rfl
    have hN2 : (D.filter (fun p => p.1 = p.2.2)).card ≤ A₁.card * T.card := by
      rw [← Finset.card_product]
      apply Finset.card_le_card_of_injOn (fun p : Tr × Tr × Tr => (p.2.1.1, p.1))
      · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
        simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
          Set.mem_ofPred_eq] at hp
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
        exact ⟨(memT hT hp.1.1.2.1).1, hp.1.1.1⟩
      · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
          ⟨⟨x, y, z⟩, ⟨x', y', z'⟩, ⟨x'', y'', z''⟩⟩ hq heq
        simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
          Set.mem_ofPred_eq] at hp hq heq
        obtain ⟨⟨⟨h1, h2, h3⟩, rfl, rfl⟩, rfl, rfl, -⟩ := hp
        obtain ⟨⟨⟨k1, k2, k3⟩, rfl, rfl⟩, rfl, rfl, -⟩ := hq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        obtain rfl := u2 _ _ _ _ h2 k2
        rfl
    have hN3 : (D.filter (fun p => p.2.1 = p.2.2)).card ≤ A₁.card * T.card := by
      rw [← Finset.card_product]
      apply Finset.card_le_card_of_injOn (fun p : Tr × Tr × Tr => (p.2.1.1, p.1))
      · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
        simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
          Set.mem_ofPred_eq] at hp
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
        exact ⟨(memT hT hp.1.1.2.1).1, hp.1.1.1⟩
      · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a'', b'', c''⟩⟩ hp
          ⟨⟨x, y, z⟩, ⟨x', y', z'⟩, ⟨x'', y'', z''⟩⟩ hq heq
        simp only [hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
          Set.mem_ofPred_eq] at hp hq heq
        obtain ⟨⟨⟨h1, h2, h3⟩, rfl, rfl⟩, rfl, rfl, -⟩ := hp
        obtain ⟨⟨⟨k1, k2, k3⟩, rfl, rfl⟩, rfl, rfl, -⟩ := hq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        obtain rfl := u2 _ _ _ _ h2 k2
        rfl
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (D.filter (fun p => p.1 = p.2.1)).card + (D.filter (fun p => p.1 = p.2.2)).card +
          (D.filter (fun p => p.2.1 = p.2.2)).card := by
        gcongr; exact Finset.card_union_le _ _
      _ ≤ A₁.card * T.card + A₁.card * T.card + A₁.card * T.card := by gcongr
      _ = 3 * A₁.card * T.card := by ring

end

noncomputable def Q2 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) : Finset ((Pt × Pt) × (Pt × Pt)) :=
  ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
    ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)

noncomputable def Q3 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) :
    Finset ((Pt × Pt) × (Pt × Pt) × (Pt × Pt)) :=
  ((A₁ ×ˢ A₂) ×ˢ ((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂))).filter (fun p =>
      p.1.1 ≠ p.2.1.1 ∧ p.1.1 ≠ p.2.2.1 ∧ p.2.1.1 ≠ p.2.2.1 ∧
      p.1.2 ≠ p.2.1.2 ∧ p.1.2 ≠ p.2.2.2 ∧ p.2.1.2 ≠ p.2.2.2 ∧
      ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1.1, p.2.1.2, c) ∈ T ∧ (p.2.2.1, p.2.2.2, c) ∈ T)

noncomputable def Sbb (A₁ A₃ : Finset Pt) (T : Finset Tr) (b₁ b₂ : Pt) : Finset (Pt × Pt) :=
  (A₁ ×ˢ A₁).filter (fun a => a.1 ≠ a.2 ∧ ∃ c ∈ A₃, (a.1, b₁, c) ∈ T ∧ (a.2, b₂, c) ∈ T)

noncomputable def W1 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) : ℕ :=
  ∑ b₁ ∈ A₂, ∑ b₂ ∈ A₂, if b₁ ≠ b₂ then
    (Sbb A₁ A₃ T b₁ b₂).card * ((Sbb A₁ A₃ T b₁ b₂).card - 1) else 0

noncomputable def wq (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) (q : (Pt × Pt) × (Pt × Pt)) : ℕ :=
  ((A₂ ×ˢ A₂).filter (fun b => b.1 ≠ b.2 ∧ q.1 ∈ Sbb A₁ A₃ T b.1 b.2 ∧
    q.2 ∈ Sbb A₁ A₃ T b.1 b.2)).card

noncomputable def S4 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) : Finset ((Pt × Pt) × (Pt × Pt)) :=
  ((A₁ ×ˢ A₁) ×ˢ (A₁ ×ˢ A₁)).filter (fun q => q.1 ≠ q.2 ∧ 0 < wq A₁ A₂ A₃ T q)

noncomputable def E4 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) : ℕ :=
  ∑ q ∈ S4 A₁ A₂ A₃ T, wq A₁ A₂ A₃ T q * (wq A₁ A₂ A₃ T q - 1)

lemma W1_eq (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) : W1 A₁ A₂ A₃ T =
    ∑ β ∈ A₂ ×ˢ A₂, (if β.1 ≠ β.2 then
      (Sbb A₁ A₃ T β.1 β.2).card * ((Sbb A₁ A₃ T β.1 β.2).card - 1) else 0) := by
  rw [W1, Finset.sum_product]

lemma part3 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) :
    (Q2 A₁ A₂ A₃ T).card ^ 2 ≤ A₂.card ^ 2 * (W1 A₁ A₂ A₃ T + (Q2 A₁ A₂ A₃ T).card) := by
  let g : Pt × Pt → ℕ := fun β => if β.1 ≠ β.2 then (Sbb A₁ A₃ T β.1 β.2).card else 0
  have hQ : (Q2 A₁ A₂ A₃ T).card = ∑ β ∈ A₂ ×ˢ A₂, g β := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : (Pt × Pt) × (Pt × Pt) => (p.1.2, p.2.2))
      (t := A₂ ×ˢ A₂) ?_]
    · refine Finset.sum_congr rfl fun β hβ => ?_
      obtain ⟨b₁, b₂⟩ := β
      rw [Finset.mem_product] at hβ
      by_cases he : b₁ = b₂
      · subst he
        have hg : g (b₁, b₁) = 0 := by simp [g]
        rw [hg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp heq
        simp only [Q2, Finset.mem_filter, Prod.mk.injEq] at hp heq
        exact hp.2.2.1 (heq.1.trans heq.2.symm)
      · have hg : g (b₁, b₂) = (Sbb A₁ A₃ T b₁ b₂).card := by simp [g, he]
        rw [hg]
        refine Finset.card_nbij' (fun p => (p.1.1, p.2.1)) (fun a => ((a.1, b₁), (a.2, b₂)))
          ?_ ?_ ?_ ?_
        · rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ hp
          simp only [Q2, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
            Set.mem_ofPred_eq] at hp
          obtain ⟨⟨⟨⟨ha, -⟩, ha', -⟩, hne, -, c, hc, h1, h2⟩, rfl, rfl⟩ := hp
          simp only [Sbb, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
            Set.mem_ofPred_eq]
          exact ⟨⟨ha, ha'⟩, hne, c, hc, h1, h2⟩
        · rintro ⟨a, a'⟩ hp
          simp only [Sbb, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
            Set.mem_ofPred_eq] at hp
          obtain ⟨⟨ha, ha'⟩, hne, c, hc, h1, h2⟩ := hp
          simp only [Q2, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
            Set.mem_ofPred_eq]
          exact ⟨⟨⟨⟨ha, hβ.1⟩, ha', hβ.2⟩, hne, he, c, hc, h1, h2⟩, by simp⟩
        · rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ hp
          simp only [Q2, Finset.coe_filter, Finset.mem_filter, Prod.mk.injEq,
            Set.mem_ofPred_eq] at hp
          obtain ⟨-, rfl, rfl⟩ := hp
          rfl
        · rintro ⟨a, a'⟩ _
          rfl
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).1
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product] at hp'
      exact Finset.mem_product.mpr ⟨hp'.1.2, hp'.2.2⟩
  have hsq : ∑ β ∈ A₂ ×ˢ A₂, g β ^ 2 = W1 A₁ A₂ A₃ T + ∑ β ∈ A₂ ×ˢ A₂, g β := by
    rw [W1_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases he : β.1 = β.2
    · simp [g, he]
    · simp only [g, ne_eq, he, not_false_eq_true, if_true]
      exact sq_split _
  rw [hQ]
  calc (∑ β ∈ A₂ ×ˢ A₂, g β) ^ 2 ≤ (A₂ ×ˢ A₂).card * ∑ β ∈ A₂ ×ˢ A₂, g β ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = A₂.card ^ 2 * (W1 A₁ A₂ A₃ T + ∑ β ∈ A₂ ×ˢ A₂, g β) := by
        rw [hsq, Finset.card_product, sq]

lemma part4 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr) :
    (W1 A₁ A₂ A₃ T) ^ 2 ≤ (S4 A₁ A₂ A₃ T).card * (E4 A₁ A₂ A₃ T + W1 A₁ A₂ A₃ T) := by
  have hS : ∀ b₁ b₂, Sbb A₁ A₃ T b₁ b₂ ⊆ A₁ ×ˢ A₁ := fun _ _ => Finset.filter_subset _ _
  have hW : W1 A₁ A₂ A₃ T = ∑ q ∈ S4 A₁ A₂ A₃ T, wq A₁ A₂ A₃ T q := by
    have h1 : ∑ q ∈ S4 A₁ A₂ A₃ T, wq A₁ A₂ A₃ T q = ∑ β ∈ A₂ ×ˢ A₂,
        ((S4 A₁ A₂ A₃ T).filter (fun q => β.1 ≠ β.2 ∧ q.1 ∈ Sbb A₁ A₃ T β.1 β.2 ∧
          q.2 ∈ Sbb A₁ A₃ T β.1 β.2)).card := by
      simp only [wq, Finset.card_filter]
      exact Finset.sum_comm
    rw [h1, W1_eq]
    refine Finset.sum_congr rfl fun β hβ => ?_
    by_cases he : β.1 = β.2
    · simp [he]
    · rw [if_pos he, Nat.mul_sub_one, ← Finset.offDiag_card]
      congr 1
      ext q
      simp only [S4, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨h1, h2, hne⟩
        refine ⟨⟨Finset.mem_product.mpr ⟨hS _ _ h1, hS _ _ h2⟩, hne, ?_⟩, he, h1, h2⟩
        exact Finset.card_pos.mpr ⟨β, Finset.mem_filter.mpr ⟨hβ, he, h1, h2⟩⟩
      · rintro ⟨⟨-, hne, -⟩, -, h1, h2⟩
        exact ⟨h1, h2, hne⟩
  rw [hW]
  calc (∑ q ∈ S4 A₁ A₂ A₃ T, wq A₁ A₂ A₃ T q) ^ 2 ≤
      (S4 A₁ A₂ A₃ T).card * ∑ q ∈ S4 A₁ A₂ A₃ T, wq A₁ A₂ A₃ T q ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = _ := by
        rw [E4, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun q _ => sq_split _

lemma d1 (i j : Fin 12) : (X i - X j : MvPolynomial (Fin 12) ℝ).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)

lemma d2 (i j k l : Fin 12) :
    (X i * X j - X k * X l : MvPolynomial (Fin 12) ℝ).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le
    ((totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_X, totalDegree_X])))
    ((totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_X, totalDegree_X]))))

lemma t3 {a b c : MvPolynomial (Fin 12) ℝ} {p q r : ℕ} (ha : a.totalDegree ≤ p)
    (hb : b.totalDegree ≤ q) (hc : c.totalDegree ≤ r) (h : p + q + r ≤ 4) :
    (a * b * c).totalDegree ≤ 4 :=
  ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ha hb)) hc)).trans h

noncomputable def Pc : MvPolynomial (Fin 12) ℝ :=
  (X 1 - X 3) * (X 6 - X 4) * (X 8 * X 11 - X 9 * X 10)
  - (X 1 - X 3) * (X 4 * X 7 - X 5 * X 6) * (X 10 - X 8)
  - (X 2 - X 0) * (X 5 - X 7) * (X 8 * X 11 - X 9 * X 10)
  + (X 2 - X 0) * (X 4 * X 7 - X 5 * X 6) * (X 9 - X 11)
  + (X 0 * X 3 - X 1 * X 2) * (X 5 - X 7) * (X 10 - X 8)
  - (X 0 * X 3 - X 1 * X 2) * (X 6 - X 4) * (X 9 - X 11)

lemma Pc_deg : Pc.totalDegree ≤ 4 := by
  unfold Pc
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le
    ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)) ?_)
  · exact t3 (d1 _ _) (d1 _ _) (d2 _ _ _ _) (by norm_num)
  · exact t3 (d1 _ _) (d2 _ _ _ _) (d1 _ _) (by norm_num)
  · exact t3 (d1 _ _) (d1 _ _) (d2 _ _ _ _) (by norm_num)
  · exact t3 (d1 _ _) (d2 _ _ _ _) (d1 _ _) (by norm_num)
  · exact t3 (d2 _ _ _ _) (d1 _ _) (d1 _ _) (by norm_num)
  · exact t3 (d2 _ _ _ _) (d1 _ _) (d1 _ _) (by norm_num)

lemma coll {a b c : Pt} (h : c ∈ line[ℝ, a, b]) :
    (a.2 - b.2) * c.1 + (b.1 - a.1) * c.2 + (a.1 * b.2 - a.2 * b.1) = 0 := by
  rw [← vsub_vadd c a, vadd_left_mem_affineSpan_pair] at h
  obtain ⟨r, hr⟩ := h
  have h1 : r * (b.1 - a.1) = c.1 - a.1 := by
    have := congrArg Prod.fst hr
    simp only [Prod.smul_fst, vsub_eq_sub, Prod.fst_sub, smul_eq_mul] at this
    exact this
  have h2 : r * (b.2 - a.2) = c.2 - a.2 := by
    have := congrArg Prod.snd hr
    simp only [Prod.smul_snd, vsub_eq_sub, Prod.snd_sub, smul_eq_mul] at this
    exact this
  linear_combination (b.2 - a.2) * h1 + (a.1 - b.1) * h2

lemma part5 (A₁ A₂ A₃ : Finset Pt) (T : Finset Tr)
    (hline : ∀ t ∈ T, t.2.2 ∈ line[ℝ, t.1, t.2.1]) :
    ∃ P : MvPolynomial (Fin 12) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 4 ∧
      ∀ p ∈ Q3 A₁ A₂ A₃ T, MvPolynomial.eval ![p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2,
        p.2.1.1.1, p.2.1.1.2, p.2.1.2.1, p.2.1.2.2, p.2.2.1.1, p.2.2.1.2, p.2.2.2.1,
        p.2.2.2.2] P = 0 := by
  refine ⟨Pc, ?_, Pc_deg, ?_⟩
  · intro h
    have := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] : Fin 12 → ℝ)) h
    simp only [Pc, map_sub, map_add, map_mul, MvPolynomial.eval_X, map_zero,
      Matrix.cons_val] at this
    norm_num at this
  · rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ hp
    simp only [Q3, Finset.mem_filter] at hp
    obtain ⟨-, -, -, -, -, -, -, c, -, h1, h2, h3⟩ := hp
    have k1 := coll (hline _ h1)
    have k2 := coll (hline _ h2)
    have k3 := coll (hline _ h3)
    simp only [Pc, map_sub, map_add, map_mul, MvPolynomial.eval_X]
    simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination ((a2.2 - b2.2) * (b3.1 - a3.1) - (b2.1 - a2.1) * (a3.2 - b3.2)) * k1
      - ((a1.2 - b1.2) * (b3.1 - a3.1) - (b1.1 - a1.1) * (a3.2 - b3.2)) * k2
      + ((a1.2 - b1.2) * (b2.1 - a2.1) - (b1.1 - a1.1) * (a2.2 - b2.2)) * k3

theorem main : OMA.R_Green69_green_69_R5.H2 := by
  intro A₁ A₂ A₃ T _ _ _ hT hline u1 u2 u3
  exact ⟨part1 hT u1 u2 u3, part2 hT u1 u2 u3, part3 A₁ A₂ A₃ T, part4 A₁ A₂ A₃ T,
    part5 A₁ A₂ A₃ T hline⟩

end OMA.P_Green69_green_69_R5_H2

theorem OMA.solution : OMA.R_Green69_green_69_R5.H2 :=
  OMA.P_Green69_green_69_R5_H2.main
