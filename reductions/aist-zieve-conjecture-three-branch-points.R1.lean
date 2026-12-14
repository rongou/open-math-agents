import OMAStatements.S_aist_zieve_conjecture_three_branch_points
import Mathlib

-- Reduction aist-zieve-conjecture-three-branch-points.R1 of Zieve's realizability
-- conjecture for branched covers of the sphere: three branch points
-- Credit: @minimumnz
--
-- Mathematical overview:
-- Zieve's conjecture for three branch points (in the formulation of Liu, Sun, Xu,
-- Ye, and Zhou, arXiv:2609.23663, Definitions 1.1 and 1.2) asks whether every
-- candidate branch datum (a, b, c) of degree d >= 2 over S^2 satisfying
-- gcd(a) = gcd(b) = gcd(c) = 1, Riemann-Hurwitz, and Sum(1 - 1/lcm) != 2 is
-- realized by a transitive triple (x, y, z) in S_d with x * y * z = 1.
--
-- In this reduction we prove unconditionally:
-- 1. Full S_3 permutation symmetry of realizability (and of the Riemann-Hurwitz
--    and Euclidean lcm hypotheses) on the triple (a, b, c) via cyclic rotation
--    (y, z, x) and inversion-conjugation transposition (y^{-1}, x^{-1}, x z^{-1} x^{-1}),
--    allowing unconditional ordering a.card <= b.card <= c.card.
-- 2. Structural cardinality bounds on Branch d l for all d >= 2: 2 <= l.card and
--    l.card + 1 <= d.
-- 3. Complete unconditional resolution of all small degrees d = 2, 3, 4, 5:
--    - d = 2 and d = 3 have zero admissible Zieve triples (by cardinality and
--      Riemann-Hurwitz parity).
--    - d = 4 forces a = b = c = {3, 1} (h = 0), which hits the excluded Euclidean
--      (3, 3, 3) sum (1 - 1/3) + (1 - 1/3) + (1 - 1/3) = 2.
--    - d = 5 forces h = 0 and sorted lengths (2, 2, 3), yielding 6 sorted
--      passports ({4, 1} or {3, 2}) x ({4, 1} or {3, 2}) x ({3, 1, 1} or {2, 2, 1}),
--      each realized explicitly by kernel-checked transitive triples in S_5.
-- 4. Degree d = 6 forces a.card = 2 by Riemann-Hurwitz, isolating H1 (Baroni-Petronio
--    2024, Illinois J. Math. 68(3), arXiv:2305.06634: length-2 partition a.card = 2
--    for d >= 6) and H2 (the open core where d >= 7 and 3 <= a.card <= b.card <= c.card).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1

def H1 : Prop :=
  ∀ (d : ℕ), 6 ≤ d → ∀ a b c : Multiset ℕ,
    OMA.S_aist_zieve_conjecture_three_branch_points.Branch d a →
    OMA.S_aist_zieve_conjecture_three_branch_points.Branch d b →
    OMA.S_aist_zieve_conjecture_three_branch_points.Branch d c →
    a.card = 2 → a.card ≤ b.card → b.card ≤ c.card →
    (∃ h : ℕ, (d - a.card) + (d - b.card) + (d - c.card) = 2 * (d + h - 1)) →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType x = a ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType y = b ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType z = c ∧
      x * y * z = 1 ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.Transitive x y z

def H2 : Prop :=
  ∀ (d : ℕ), 7 ≤ d → ∀ a b c : Multiset ℕ,
    OMA.S_aist_zieve_conjecture_three_branch_points.Branch d a →
    OMA.S_aist_zieve_conjecture_three_branch_points.Branch d b →
    OMA.S_aist_zieve_conjecture_three_branch_points.Branch d c →
    3 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    (∃ h : ℕ, (d - a.card) + (d - b.card) + (d - c.card) = 2 * (d + h - 1)) →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType x = a ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType y = b ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType z = c ∧
      x * y * z = 1 ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.Transitive x y z

-- Part 1: Full S_3 permutation symmetry of realizability

lemma fullCycleType_inv {d : ℕ} (p : Equiv.Perm (Fin d)) :
    OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType p⁻¹ =
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType p := by
  simp [OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType]

lemma fullCycleType_conj {d : ℕ} (p q : Equiv.Perm (Fin d)) :
    OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType (q * p * q⁻¹) =
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType p := by
  simp [OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType]

lemma realizable_cycle {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Equiv.Perm (Fin d),
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType x = b ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType y = c ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType z = a ∧
      x * y * z = 1 ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.Transitive x y z) :
    ∃ x y z : Equiv.Perm (Fin d),
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType x = a ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType y = b ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType z = c ∧
      x * y * z = 1 ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.Transitive x y z := by
  obtain ⟨x, y, z, hx, hy, hz, hprod, htr⟩ := h
  refine ⟨z, x, y, hz, hx, hy, ?_, ?_⟩
  · calc z * x * y = z * (x * y * z) * z⁻¹ := by group
      _ = z * 1 * z⁻¹ := by rw [hprod]
      _ = 1 := by group
  · intro i j
    obtain ⟨g, hg, hij⟩ := htr i j
    have hset : ({x, y, z} : Set (Equiv.Perm (Fin d))) = {z, x, y} := by
      ext w
      simp [or_comm, or_left_comm]
    rw [hset] at hg
    exact ⟨g, hg, hij⟩

lemma realizable_swap_ab {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Equiv.Perm (Fin d),
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType x = b ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType y = a ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType z = c ∧
      x * y * z = 1 ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.Transitive x y z) :
    ∃ x y z : Equiv.Perm (Fin d),
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType x = a ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType y = b ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType z = c ∧
      x * y * z = 1 ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.Transitive x y z := by
  obtain ⟨x, y, z, hx, hy, hz, hprod, htr⟩ := h
  refine ⟨y⁻¹, x⁻¹, z⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullCycleType_inv, hy]
  · rw [fullCycleType_inv, hx]
  · rw [fullCycleType_inv, hz]
  · have hcyc : z * x * y = 1 := by
      calc z * x * y = z * (x * y * z) * z⁻¹ := by group
        _ = z * 1 * z⁻¹ := by rw [hprod]
        _ = 1 := by group
    calc y⁻¹ * x⁻¹ * z⁻¹ = (z * x * y)⁻¹ := by group
      _ = 1⁻¹ := by rw [hcyc]
      _ = 1 := inv_one
  · intro i j
    obtain ⟨g, hg, hij⟩ := htr i j
    refine ⟨g, ?_, hij⟩
    have hle : Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin d))) ≤
        Subgroup.closure ({y⁻¹, x⁻¹, z⁻¹} : Set (Equiv.Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      let H := Subgroup.closure ({y⁻¹, x⁻¹, z⁻¹} : Set (Equiv.Perm (Fin d)))
      have hy_inv : y⁻¹ ∈ H := Subgroup.subset_closure (by simp)
      have hx_inv : x⁻¹ ∈ H := Subgroup.subset_closure (by simp)
      have hz_inv : z⁻¹ ∈ H := Subgroup.subset_closure (by simp)
      rcases hw with rfl | rfl | rfl
      · simpa using H.inv_mem hx_inv
      · simpa using H.inv_mem hy_inv
      · simpa using H.inv_mem hz_inv
    exact hle hg

-- Part 2: Structural bounds on Branch d l

lemma multiset_card_le_sum_of_pos {l : Multiset ℕ} (hpos : ∀ n ∈ l, 0 < n) :
    l.card ≤ l.sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons m s ih =>
    have hm : 1 ≤ m := hpos m (Multiset.mem_cons_self m s)
    have hs : s.card ≤ s.sum := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

lemma branch_two_le_card {d : ℕ} (hd : 2 ≤ d) {l : Multiset ℕ}
    (hl : OMA.S_aist_zieve_conjecture_three_branch_points.Branch d l) :
    2 ≤ l.card := by
  rcases hl with ⟨hpos, hsum, ⟨n₀, hn₀_mem, hn₀_gt1⟩, hgcd⟩
  have hne0 : l.card ≠ 0 := by
    intro hc0
    rw [Multiset.card_eq_zero] at hc0
    subst hc0
    simp at hn₀_mem
  have hne1 : l.card ≠ 1 := by
    intro hc1
    rw [Multiset.card_eq_one] at hc1
    rcases hc1 with ⟨m, rfl⟩
    simp only [Multiset.sum_singleton] at hsum
    subst hsum
    have hgcd_eq : ({m} : Multiset ℕ).gcd = m := by
      simp [Multiset.gcd_singleton]
    omega
  omega

lemma branch_card_add_one_le {d : ℕ} {l : Multiset ℕ}
    (hl : OMA.S_aist_zieve_conjecture_three_branch_points.Branch d l) :
    l.card + 1 ≤ d := by
  rcases hl with ⟨hpos, hsum, ⟨n₀, hn₀_mem, hn₀_gt1⟩, _⟩
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hn₀_mem
  have hs_le : s.card ≤ s.sum :=
    multiset_card_le_sum_of_pos (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
  simp only [Multiset.card_cons, Multiset.sum_cons] at hsum ⊢
  omega

-- Part 3: Unconditional resolution of small degrees d = 2, 3, 4

lemma no_branch_two (a : Multiset ℕ) :
    ¬ OMA.S_aist_zieve_conjecture_three_branch_points.Branch 2 a := by
  intro ha
  have h1 := branch_two_le_card (by omega) ha
  have h2 := branch_card_add_one_le ha
  omega

lemma case_d_eq_three (a b c : Multiset ℕ)
    (ha : OMA.S_aist_zieve_conjecture_three_branch_points.Branch 3 a)
    (hb : OMA.S_aist_zieve_conjecture_three_branch_points.Branch 3 b)
    (hc : OMA.S_aist_zieve_conjecture_three_branch_points.Branch 3 c)
    (hrh : ∃ h : ℕ, (3 - a.card) + (3 - b.card) + (3 - c.card) = 2 * (3 + h - 1)) :
    False := by
  have ha1 := branch_two_le_card (by omega) ha
  have ha2 := branch_card_add_one_le ha
  have hb1 := branch_two_le_card (by omega) hb
  have hb2 := branch_card_add_one_le hb
  have hc1 := branch_two_le_card (by omega) hc
  have hc2 := branch_card_add_one_le hc
  obtain ⟨h, hh⟩ := hrh
  omega

lemma branch_four_card_two_eq {l : Multiset ℕ}
    (hl : OMA.S_aist_zieve_conjecture_three_branch_points.Branch 4 l) (hcard : l.card = 2) :
    l = {3, 1} := by
  rcases hl with ⟨hpos, hsum, _, hgcd⟩
  rw [Multiset.card_eq_two] at hcard
  rcases hcard with ⟨u, v, rfl⟩
  have hu : 0 < u := hpos u (by simp)
  have hv : 0 < v := hpos v (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  have hor : (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 2) ∨ (u = 3 ∧ v = 1) := by omega
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Multiset.pair_comm 1 3
  · exfalso
    have hg2 : ({2, 2} : Multiset ℕ).gcd = 2 := by decide
    omega
  · rfl

lemma case_d_eq_four (a b c : Multiset ℕ)
    (ha : OMA.S_aist_zieve_conjecture_three_branch_points.Branch 4 a)
    (hb : OMA.S_aist_zieve_conjecture_three_branch_points.Branch 4 b)
    (hc : OMA.S_aist_zieve_conjecture_three_branch_points.Branch 4 c)
    (hrh : ∃ h : ℕ, (4 - a.card) + (4 - b.card) + (4 - c.card) = 2 * (4 + h - 1))
    (hlcm : (1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) :
    False := by
  have ha1 := branch_two_le_card (by omega) ha
  have ha2 := branch_card_add_one_le ha
  have hb1 := branch_two_le_card (by omega) hb
  have hb2 := branch_card_add_one_le hb
  have hc1 := branch_two_le_card (by omega) hc
  have hc2 := branch_card_add_one_le hc
  obtain ⟨h, hh⟩ := hrh
  have hcards : a.card = 2 ∧ b.card = 2 ∧ c.card = 2 := by omega
  have ha_eq : a = {3, 1} := branch_four_card_two_eq ha hcards.1
  have hb_eq : b = {3, 1} := branch_four_card_two_eq hb hcards.2.1
  have hc_eq : c = {3, 1} := branch_four_card_two_eq hc hcards.2.2
  subst ha_eq; subst hb_eq; subst hc_eq
  have hl3 : ({3, 1} : Multiset ℕ).lcm = 3 := by decide
  rw [hl3] at hlcm
  norm_num at hlcm

-- Part 4: Unconditional explicit S_5 realizations for all d = 5 passports

lemma branch_five_card_two_eq {l : Multiset ℕ}
    (hl : OMA.S_aist_zieve_conjecture_three_branch_points.Branch 5 l) (hcard : l.card = 2) :
    l = {4, 1} ∨ l = {3, 2} := by
  rcases hl with ⟨hpos, hsum, _, _⟩
  rw [Multiset.card_eq_two] at hcard
  rcases hcard with ⟨u, v, rfl⟩
  have hu : 0 < u := hpos u (by simp)
  have hv : 0 < v := hpos v (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  have hor : (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 1) := by omega
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (Multiset.pair_comm 1 4)
  · exact Or.inr (Multiset.pair_comm 2 3)
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma branch_five_card_three_eq {l : Multiset ℕ}
    (hl : OMA.S_aist_zieve_conjecture_three_branch_points.Branch 5 l) (hcard : l.card = 3) :
    l = {3, 1, 1} ∨ l = {2, 2, 1} := by
  rcases hl with ⟨hpos, hsum, ⟨u, hu_mem, _⟩, _⟩
  obtain ⟨l₁, rfl⟩ := Multiset.exists_cons_of_mem hu_mem
  simp only [Multiset.card_cons] at hcard
  have hc1 : l₁.card = 2 := by omega
  rw [Multiset.card_eq_two] at hc1
  rcases hc1 with ⟨v, w, rfl⟩
  have hu : 0 < u := hpos u (by simp)
  have hv : 0 < v := hpos v (by simp)
  have hw : 0 < w := hpos w (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  have hor : (u = 3 ∧ v = 1 ∧ w = 1) ∨ (u = 1 ∧ v = 3 ∧ w = 1) ∨ (u = 1 ∧ v = 1 ∧ w = 3) ∨
      (u = 2 ∧ v = 2 ∧ w = 1) ∨ (u = 2 ∧ v = 1 ∧ w = 2) ∨ (u = 1 ∧ v = 2 ∧ w = 2) := by omega
  rcases hor with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)

lemma fullCycleType_single_five (l : List (Fin 5)) (hl : l.Nodup) (hn : 2 ≤ l.length) :
    OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType l.formPerm =
      {(l.formPerm.support).card} +
        Multiset.replicate (5 - (l.formPerm.support).card) 1 := by
  have hcyc : l.formPerm.cycleType = {(l.formPerm.support).card} :=
    (List.isCycle_formPerm hl hn).cycleType
  simp [OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType, hcyc]

lemma fullCycleType_disjoint_five (l₁ l₂ : List (Fin 5))
    (h₁ : l₁.Nodup) (hn₁ : 2 ≤ l₁.length)
    (h₂ : l₂.Nodup) (hn₂ : 2 ≤ l₂.length)
    (hd : ∀ i : Fin 5, l₁.formPerm i = i ∨ l₂.formPerm i = i) :
    OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType (l₁.formPerm * l₂.formPerm) =
      {(l₁.formPerm.support).card} + {(l₂.formPerm.support).card} +
        Multiset.replicate
          (5 - ((l₁.formPerm.support).card + (l₂.formPerm.support).card)) 1 := by
  have hc₁ : l₁.formPerm.cycleType = {(l₁.formPerm.support).card} :=
    (List.isCycle_formPerm h₁ hn₁).cycleType
  have hc₂ : l₂.formPerm.cycleType = {(l₂.formPerm.support).card} :=
    (List.isCycle_formPerm h₂ hn₂).cycleType
  have hd' : Equiv.Perm.Disjoint l₁.formPerm l₂.formPerm := hd
  have hmul : (l₁.formPerm * l₂.formPerm).cycleType =
      {(l₁.formPerm.support).card} + {(l₂.formPerm.support).card} := by
    rw [hd'.cycleType_mul, hc₁, hc₂]
  simp [OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType, hmul]

lemma transitive_of_five_words {x y z : Equiv.Perm (Fin 5)}
    (g0 g1 g2 g3 g4 : Equiv.Perm (Fin 5))
    (h0 : g0 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 5))))
    (h1 : g1 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 5))))
    (h2 : g2 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 5))))
    (h3 : g3 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 5))))
    (h4 : g4 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 5))))
    (hv : g0 0 = 0 ∧ g1 0 = 1 ∧ g2 0 = 2 ∧ g3 0 = 3 ∧ g4 0 = 4) :
    OMA.S_aist_zieve_conjecture_three_branch_points.Transitive x y z := by
  have horb : ∀ k : Fin 5, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 5))),
      g 0 = k := by
    intro k
    fin_cases k
    · exact ⟨g0, h0, hv.1⟩
    · exact ⟨g1, h1, hv.2.1⟩
    · exact ⟨g2, h2, hv.2.2.1⟩
    · exact ⟨g3, h3, hv.2.2.2.1⟩
    · exact ⟨g4, h4, hv.2.2.2.2⟩
  intro i j
  obtain ⟨gi, hgi, hgi0⟩ := horb i
  obtain ⟨gj, hgj, hgj0⟩ := horb j
  refine ⟨gj * gi⁻¹, Subgroup.mul_mem _ hgj (Subgroup.inv_mem _ hgi), ?_⟩
  change gj (gi⁻¹ i) = j
  have hinv : gi⁻¹ i = 0 := by
    rw [← hgi0]
    exact gi.symm_apply_apply 0
  rw [hinv, hgj0]

lemma case_d_eq_five_sorted (a b c : Multiset ℕ)
    (ha : OMA.S_aist_zieve_conjecture_three_branch_points.Branch 5 a)
    (hb : OMA.S_aist_zieve_conjecture_three_branch_points.Branch 5 b)
    (hc : OMA.S_aist_zieve_conjecture_three_branch_points.Branch 5 c)
    (hab : a.card ≤ b.card) (hbc : b.card ≤ c.card)
    (hrh : ∃ h : ℕ, (5 - a.card) + (5 - b.card) + (5 - c.card) = 2 * (5 + h - 1)) :
    ∃ x y z : Equiv.Perm (Fin 5),
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType x = a ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType y = b ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType z = c ∧
      x * y * z = 1 ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.Transitive x y z := by
  have ha1 := branch_two_le_card (by omega) ha
  have ha2 := branch_card_add_one_le ha
  have hb2 := branch_card_add_one_le hb
  have hc2 := branch_card_add_one_le hc
  obtain ⟨h, hh⟩ := hrh
  have hcards : a.card = 2 ∧ b.card = 2 ∧ c.card = 3 := by omega
  have ha_cases := branch_five_card_two_eq ha hcards.1
  have hb_cases := branch_five_card_two_eq hb hcards.2.1
  have hc_cases := branch_five_card_three_eq hc hcards.2.2
  rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl <;>
      rcases hc_cases with rfl | rfl
  · -- Passport 1: ({4, 1}, {4, 1}, {3, 1, 1})
    let x : Equiv.Perm (Fin 5) := ([0, 1, 2, 3] : List (Fin 5)).formPerm
    let y : Equiv.Perm (Fin 5) := ([0, 4, 2, 1] : List (Fin 5)).formPerm
    let z : Equiv.Perm (Fin 5) := (([0, 4, 3] : List (Fin 5)).formPerm)⁻¹
    let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 5)))
    have hxG : x ∈ G := Subgroup.subset_closure (by simp)
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
    · rw [fullCycleType_single_five [0, 1, 2, 3] (by decide) (by decide)]
      have hs : (([0, 1, 2, 3] : List (Fin 5)).formPerm.support).card = 4 := by decide
      rw [hs]; rfl
    · rw [fullCycleType_single_five [0, 4, 2, 1] (by decide) (by decide)]
      have hs : (([0, 4, 2, 1] : List (Fin 5)).formPerm.support).card = 4 := by decide
      rw [hs]; rfl
    · rw [fullCycleType_inv, fullCycleType_single_five [0, 4, 3] (by decide) (by decide)]
      have hs : (([0, 4, 3] : List (Fin 5)).formPerm.support).card = 3 := by decide
      rw [hs]; rfl
    · exact transitive_of_five_words 1 x (x * x) (x * x * x) y
        (G.one_mem) hxG (G.mul_mem hxG hxG) (G.mul_mem (G.mul_mem hxG hxG) hxG) hyG (by decide)
  · -- Passport 2: ({4, 1}, {4, 1}, {2, 2, 1})
    let x : Equiv.Perm (Fin 5) := ([0, 1, 2, 3] : List (Fin 5)).formPerm
    let y : Equiv.Perm (Fin 5) := ([1, 3, 4, 2] : List (Fin 5)).formPerm
    let z : Equiv.Perm (Fin 5) :=
      ((([0, 1] : List (Fin 5)).formPerm * ([3, 4] : List (Fin 5)).formPerm))⁻¹
    let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 5)))
    have hxG : x ∈ G := Subgroup.subset_closure (by simp)
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
    · rw [fullCycleType_single_five [0, 1, 2, 3] (by decide) (by decide)]
      have hs : (([0, 1, 2, 3] : List (Fin 5)).formPerm.support).card = 4 := by decide
      rw [hs]; rfl
    · rw [fullCycleType_single_five [1, 3, 4, 2] (by decide) (by decide)]
      have hs : (([1, 3, 4, 2] : List (Fin 5)).formPerm.support).card = 4 := by decide
      rw [hs]; rfl
    · rw [fullCycleType_inv,
        fullCycleType_disjoint_five [0, 1] [3, 4] (by decide) (by decide) (by decide) (by decide)
          (by decide)]
      have hs1 : (([0, 1] : List (Fin 5)).formPerm.support).card = 2 := by decide
      have hs2 : (([3, 4] : List (Fin 5)).formPerm.support).card = 2 := by decide
      rw [hs1, hs2]; rfl
    · exact transitive_of_five_words 1 x (x * x) (x * x * x) (y * (x * x * x))
        (G.one_mem) hxG (G.mul_mem hxG hxG) (G.mul_mem (G.mul_mem hxG hxG) hxG)
        (G.mul_mem hyG (G.mul_mem (G.mul_mem hxG hxG) hxG)) (by decide)
  · -- Passport 3: ({4, 1}, {3, 2}, {3, 1, 1})
    let x : Equiv.Perm (Fin 5) := ([0, 1, 2, 3] : List (Fin 5)).formPerm
    let y : Equiv.Perm (Fin 5) :=
      ([0, 1] : List (Fin 5)).formPerm * ([2, 4, 3] : List (Fin 5)).formPerm
    let z : Equiv.Perm (Fin 5) := (([0, 2, 4] : List (Fin 5)).formPerm)⁻¹
    let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 5)))
    have hxG : x ∈ G := Subgroup.subset_closure (by simp)
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
    · rw [fullCycleType_single_five [0, 1, 2, 3] (by decide) (by decide)]
      have hs : (([0, 1, 2, 3] : List (Fin 5)).formPerm.support).card = 4 := by decide
      rw [hs]; rfl
    · rw [fullCycleType_disjoint_five [0, 1] [2, 4, 3]
        (by decide) (by decide) (by decide) (by decide) (by decide)]
      have hs1 : (([0, 1] : List (Fin 5)).formPerm.support).card = 2 := by decide
      have hs2 : (([2, 4, 3] : List (Fin 5)).formPerm.support).card = 3 := by decide
      rw [hs1, hs2]
      simpa using Multiset.pair_comm 2 3
    · rw [fullCycleType_inv, fullCycleType_single_five [0, 2, 4] (by decide) (by decide)]
      have hs : (([0, 2, 4] : List (Fin 5)).formPerm.support).card = 3 := by decide
      rw [hs]; rfl
    · exact transitive_of_five_words 1 x (x * x) (x * x * x) (y * (x * x))
        (G.one_mem) hxG (G.mul_mem hxG hxG) (G.mul_mem (G.mul_mem hxG hxG) hxG)
        (G.mul_mem hyG (G.mul_mem hxG hxG)) (by decide)
  · -- Passport 4: ({4, 1}, {3, 2}, {2, 2, 1})
    let x : Equiv.Perm (Fin 5) := ([0, 1, 2, 3] : List (Fin 5)).formPerm
    let y : Equiv.Perm (Fin 5) :=
      ([0, 1, 4] : List (Fin 5)).formPerm * ([2, 3] : List (Fin 5)).formPerm
    let z : Equiv.Perm (Fin 5) :=
      ((([0, 2] : List (Fin 5)).formPerm * ([1, 4] : List (Fin 5)).formPerm))⁻¹
    let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 5)))
    have hxG : x ∈ G := Subgroup.subset_closure (by simp)
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
    · rw [fullCycleType_single_five [0, 1, 2, 3] (by decide) (by decide)]
      have hs : (([0, 1, 2, 3] : List (Fin 5)).formPerm.support).card = 4 := by decide
      rw [hs]; rfl
    · rw [fullCycleType_disjoint_five [0, 1, 4] [2, 3]
        (by decide) (by decide) (by decide) (by decide) (by decide)]
      have hs1 : (([0, 1, 4] : List (Fin 5)).formPerm.support).card = 3 := by decide
      have hs2 : (([2, 3] : List (Fin 5)).formPerm.support).card = 2 := by decide
      rw [hs1, hs2]; rfl
    · rw [fullCycleType_inv,
        fullCycleType_disjoint_five [0, 2] [1, 4] (by decide) (by decide) (by decide) (by decide)
          (by decide)]
      have hs1 : (([0, 2] : List (Fin 5)).formPerm.support).card = 2 := by decide
      have hs2 : (([1, 4] : List (Fin 5)).formPerm.support).card = 2 := by decide
      rw [hs1, hs2]; rfl
    · exact transitive_of_five_words 1 x (x * x) (x * x * x) (y * x)
        (G.one_mem) hxG (G.mul_mem hxG hxG) (G.mul_mem (G.mul_mem hxG hxG) hxG)
        (G.mul_mem hyG hxG) (by decide)
  · -- Passport 5 (swapped 3): ({3, 2}, {4, 1}, {3, 1, 1}) via realizable_swap_ab of Passport 3
    apply realizable_swap_ab
    let x : Equiv.Perm (Fin 5) := ([0, 1, 2, 3] : List (Fin 5)).formPerm
    let y : Equiv.Perm (Fin 5) :=
      ([0, 1] : List (Fin 5)).formPerm * ([2, 4, 3] : List (Fin 5)).formPerm
    let z : Equiv.Perm (Fin 5) := (([0, 2, 4] : List (Fin 5)).formPerm)⁻¹
    let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 5)))
    have hxG : x ∈ G := Subgroup.subset_closure (by simp)
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
    · rw [fullCycleType_single_five [0, 1, 2, 3] (by decide) (by decide)]
      have hs : (([0, 1, 2, 3] : List (Fin 5)).formPerm.support).card = 4 := by decide
      rw [hs]; rfl
    · rw [fullCycleType_disjoint_five [0, 1] [2, 4, 3]
        (by decide) (by decide) (by decide) (by decide) (by decide)]
      have hs1 : (([0, 1] : List (Fin 5)).formPerm.support).card = 2 := by decide
      have hs2 : (([2, 4, 3] : List (Fin 5)).formPerm.support).card = 3 := by decide
      rw [hs1, hs2]
      simpa using Multiset.pair_comm 2 3
    · rw [fullCycleType_inv, fullCycleType_single_five [0, 2, 4] (by decide) (by decide)]
      have hs : (([0, 2, 4] : List (Fin 5)).formPerm.support).card = 3 := by decide
      rw [hs]; rfl
    · exact transitive_of_five_words 1 x (x * x) (x * x * x) (y * (x * x))
        (G.one_mem) hxG (G.mul_mem hxG hxG) (G.mul_mem (G.mul_mem hxG hxG) hxG)
        (G.mul_mem hyG (G.mul_mem hxG hxG)) (by decide)
  · -- Passport 6 (swapped 4): ({3, 2}, {4, 1}, {2, 2, 1}) via realizable_swap_ab of Passport 4
    apply realizable_swap_ab
    let x : Equiv.Perm (Fin 5) := ([0, 1, 2, 3] : List (Fin 5)).formPerm
    let y : Equiv.Perm (Fin 5) :=
      ([0, 1, 4] : List (Fin 5)).formPerm * ([2, 3] : List (Fin 5)).formPerm
    let z : Equiv.Perm (Fin 5) :=
      ((([0, 2] : List (Fin 5)).formPerm * ([1, 4] : List (Fin 5)).formPerm))⁻¹
    let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 5)))
    have hxG : x ∈ G := Subgroup.subset_closure (by simp)
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
    · rw [fullCycleType_single_five [0, 1, 2, 3] (by decide) (by decide)]
      have hs : (([0, 1, 2, 3] : List (Fin 5)).formPerm.support).card = 4 := by decide
      rw [hs]; rfl
    · rw [fullCycleType_disjoint_five [0, 1, 4] [2, 3]
        (by decide) (by decide) (by decide) (by decide) (by decide)]
      have hs1 : (([0, 1, 4] : List (Fin 5)).formPerm.support).card = 3 := by decide
      have hs2 : (([2, 3] : List (Fin 5)).formPerm.support).card = 2 := by decide
      rw [hs1, hs2]; rfl
    · rw [fullCycleType_inv,
        fullCycleType_disjoint_five [0, 2] [1, 4] (by decide) (by decide) (by decide) (by decide)
          (by decide)]
      have hs1 : (([0, 2] : List (Fin 5)).formPerm.support).card = 2 := by decide
      have hs2 : (([1, 4] : List (Fin 5)).formPerm.support).card = 2 := by decide
      rw [hs1, hs2]; rfl
    · exact transitive_of_five_words 1 x (x * x) (x * x * x) (y * x)
        (G.one_mem) hxG (G.mul_mem hxG hxG) (G.mul_mem (G.mul_mem hxG hxG) hxG)
        (G.mul_mem hyG hxG) (by decide)
  · -- Passport 7: ({3, 2}, {3, 2}, {3, 1, 1})
    let x : Equiv.Perm (Fin 5) :=
      ([0, 1, 2] : List (Fin 5)).formPerm * ([3, 4] : List (Fin 5)).formPerm
    let y : Equiv.Perm (Fin 5) :=
      ([0, 1] : List (Fin 5)).formPerm * ([2, 4, 3] : List (Fin 5)).formPerm
    let z : Equiv.Perm (Fin 5) := (([0, 2, 3] : List (Fin 5)).formPerm)⁻¹
    let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 5)))
    have hxG : x ∈ G := Subgroup.subset_closure (by simp)
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
    · rw [fullCycleType_disjoint_five [0, 1, 2] [3, 4]
        (by decide) (by decide) (by decide) (by decide) (by decide)]
      have hs1 : (([0, 1, 2] : List (Fin 5)).formPerm.support).card = 3 := by decide
      have hs2 : (([3, 4] : List (Fin 5)).formPerm.support).card = 2 := by decide
      rw [hs1, hs2]; rfl
    · rw [fullCycleType_disjoint_five [0, 1] [2, 4, 3]
        (by decide) (by decide) (by decide) (by decide) (by decide)]
      have hs1 : (([0, 1] : List (Fin 5)).formPerm.support).card = 2 := by decide
      have hs2 : (([2, 4, 3] : List (Fin 5)).formPerm.support).card = 3 := by decide
      rw [hs1, hs2]
      simpa using Multiset.pair_comm 2 3
    · rw [fullCycleType_inv, fullCycleType_single_five [0, 2, 3] (by decide) (by decide)]
      have hs : (([0, 2, 3] : List (Fin 5)).formPerm.support).card = 3 := by decide
      rw [hs]; rfl
    · exact transitive_of_five_words 1 x (x * x) (y * y * (x * x)) (y * (x * x))
        (G.one_mem) hxG (G.mul_mem hxG hxG)
        (G.mul_mem (G.mul_mem hyG hyG) (G.mul_mem hxG hxG))
        (G.mul_mem hyG (G.mul_mem hxG hxG)) (by decide)
  · -- Passport 8: ({3, 2}, {3, 2}, {2, 2, 1})
    let x : Equiv.Perm (Fin 5) :=
      ([0, 1, 2] : List (Fin 5)).formPerm * ([3, 4] : List (Fin 5)).formPerm
    let y : Equiv.Perm (Fin 5) :=
      ([0, 4] : List (Fin 5)).formPerm * ([1, 3, 2] : List (Fin 5)).formPerm
    let z : Equiv.Perm (Fin 5) :=
      ((([0, 3] : List (Fin 5)).formPerm * ([1, 4] : List (Fin 5)).formPerm))⁻¹
    let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 5)))
    have hxG : x ∈ G := Subgroup.subset_closure (by simp)
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
    · rw [fullCycleType_disjoint_five [0, 1, 2] [3, 4]
        (by decide) (by decide) (by decide) (by decide) (by decide)]
      have hs1 : (([0, 1, 2] : List (Fin 5)).formPerm.support).card = 3 := by decide
      have hs2 : (([3, 4] : List (Fin 5)).formPerm.support).card = 2 := by decide
      rw [hs1, hs2]; rfl
    · rw [fullCycleType_disjoint_five [0, 4] [1, 3, 2]
        (by decide) (by decide) (by decide) (by decide) (by decide)]
      have hs1 : (([0, 4] : List (Fin 5)).formPerm.support).card = 2 := by decide
      have hs2 : (([1, 3, 2] : List (Fin 5)).formPerm.support).card = 3 := by decide
      rw [hs1, hs2]
      simpa using Multiset.pair_comm 2 3
    · rw [fullCycleType_inv,
        fullCycleType_disjoint_five [0, 3] [1, 4] (by decide) (by decide) (by decide) (by decide)
          (by decide)]
      have hs1 : (([0, 3] : List (Fin 5)).formPerm.support).card = 2 := by decide
      have hs2 : (([1, 4] : List (Fin 5)).formPerm.support).card = 2 := by decide
      rw [hs1, hs2]; rfl
    · exact transitive_of_five_words 1 x (x * x) (y * x) y
        (G.one_mem) hxG (G.mul_mem hxG hxG) (G.mul_mem hyG hxG) hyG (by decide)

-- Part 5: Sorting arbitrary (a, b, c) and assembling main from H1 and H2

lemma sorted_case (h1 : H1) (h2 : H2) (d : ℕ) (hd : 2 ≤ d) (a b c : Multiset ℕ)
    (ha : OMA.S_aist_zieve_conjecture_three_branch_points.Branch d a)
    (hb : OMA.S_aist_zieve_conjecture_three_branch_points.Branch d b)
    (hc : OMA.S_aist_zieve_conjecture_three_branch_points.Branch d c)
    (hab : a.card ≤ b.card) (hbc : b.card ≤ c.card)
    (hrh : ∃ h : ℕ, (d - a.card) + (d - b.card) + (d - c.card) = 2 * (d + h - 1))
    (hlcm : (1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) :
    ∃ x y z : Equiv.Perm (Fin d),
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType x = a ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType y = b ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.fullCycleType z = c ∧
      x * y * z = 1 ∧
      OMA.S_aist_zieve_conjecture_three_branch_points.Transitive x y z := by
  have hd_split : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ 6 ≤ d := by omega
  rcases hd_split with rfl | rfl | rfl | rfl | hd6
  · exact False.elim (no_branch_two a ha)
  · exact False.elim (case_d_eq_three a b c ha hb hc hrh)
  · exact False.elim (case_d_eq_four a b c ha hb hc hrh hlcm)
  · exact case_d_eq_five_sorted a b c ha hb hc hab hbc hrh
  · have ha_ge2 : 2 ≤ a.card := branch_two_le_card hd ha
    by_cases ha2 : a.card = 2
    · exact h1 d hd6 a b c ha hb hc ha2 hab hbc hrh hlcm
    · have ha3 : 3 ≤ a.card := by omega
      have ha_lt := branch_card_add_one_le ha
      have hb_lt := branch_card_add_one_le hb
      have hc_lt := branch_card_add_one_le hc
      obtain ⟨h, hh⟩ := hrh
      have hd7 : 7 ≤ d := by omega
      exact h2 d hd7 a b c ha hb hc ha3 hab hbc ⟨h, hh⟩ hlcm

theorem main : H1 → H2 → type_of% @OMA.S_aist_zieve_conjecture_three_branch_points.main := by
  intro h1 h2 d hd a b c ha hb hc hrh hlcm
  have hrhs_perm : ∀ {u v w : Multiset ℕ},
      (d - u.card) + (d - v.card) + (d - w.card) =
        (d - a.card) + (d - b.card) + (d - c.card) →
      (∃ h : ℕ, (d - u.card) + (d - v.card) + (d - w.card) = 2 * (d + h - 1)) := by
    intro u v w heq
    obtain ⟨h, hh⟩ := hrh
    exact ⟨h, heq.trans hh⟩
  have hlcm_perm : ∀ {u v w : Multiset ℕ},
      (1 - 1 / (u.lcm : ℚ)) + (1 - 1 / (v.lcm : ℚ)) + (1 - 1 / (w.lcm : ℚ)) =
        (1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) →
      (1 - 1 / (u.lcm : ℚ)) + (1 - 1 / (v.lcm : ℚ)) + (1 - 1 / (w.lcm : ℚ)) ≠ 2 :=
    fun heq h2eq => hlcm (heq.symm.trans h2eq)
  have hord : (a.card ≤ b.card ∧ b.card ≤ c.card) ∨
      (a.card ≤ c.card ∧ c.card ≤ b.card) ∨
      (b.card ≤ a.card ∧ a.card ≤ c.card) ∨
      (b.card ≤ c.card ∧ c.card ≤ a.card) ∨
      (c.card ≤ a.card ∧ a.card ≤ b.card) ∨
      (c.card ≤ b.card ∧ b.card ≤ a.card) := by omega
  rcases hord with ⟨h12, h23⟩ | ⟨h13, h32⟩ | ⟨h21, h13⟩ | ⟨h23, h31⟩ | ⟨h31, h12⟩ | ⟨h32, h21⟩
  · exact sorted_case h1 h2 d hd a b c ha hb hc h12 h23 hrh hlcm
  · -- (a, c, b) -> swap last two = cycle (swap first two (cycle^2))
    apply realizable_cycle
    apply realizable_cycle
    apply realizable_swap_ab
    exact sorted_case h1 h2 d hd a c b ha hc hb h13 h32
      (hrhs_perm (by omega)) (hlcm_perm (by ring))
  · -- (b, a, c)
    apply realizable_swap_ab
    exact sorted_case h1 h2 d hd b a c hb ha hc h21 h13
      (hrhs_perm (by omega)) (hlcm_perm (by ring))
  · -- (b, c, a)
    apply realizable_cycle
    exact sorted_case h1 h2 d hd b c a hb hc ha h23 h31
      (hrhs_perm (by omega)) (hlcm_perm (by ring))
  · -- (c, a, b)
    apply realizable_cycle
    apply realizable_cycle
    exact sorted_case h1 h2 d hd c a b hc ha hb h31 h12
      (hrhs_perm (by omega)) (hlcm_perm (by ring))
  · -- (c, b, a)
    apply realizable_cycle
    apply realizable_swap_ab
    exact sorted_case h1 h2 d hd c b a hc hb ha h32 h21
      (hrhs_perm (by omega)) (hlcm_perm (by ring))

end OMA.R_aist_zieve_conjecture_three_branch_points_R1
