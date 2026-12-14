import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R1
open Finset

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction
-- Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R1.H2.R1.H2.R1
-- Credit: @cristian-frunze
--
-- Statement: let A be a subset of [1, N] whose three-term progressions of positive step d <= N all have d in one
-- of k bands [v i, 2 v i], and let card A * 9^k <= 9 N. Then there is a nonempty D in [1, N] with
-- card A ^ 3 * (card A * card D + sum over d of Q_A(d) Q_D(d)) <= 36 N * sum over t of card {a in A : t - a in D} ^ 3,
-- where Q_X(d) counts the x in X with x + d and x + 2d in X.
--
-- Proof. For one band [v, 2v] colour x by floor(x / v) mod 3: two points at a distance between v and 2v lie one
-- or two blocks apart, so their colours differ (color_sep). Colouring by all k bands at once splits [1, N] into
-- at most 3^k classes; take D a largest class, so N <= card D * 3^k (color_core, pigeonhole). No two points of D
-- are at a distance lying in a band, so Q_D(d) = 0 for every d in a band, and Q_A(d) = 0 for every other d by the
-- hypothesis: the mixed sum is 0. The sums a + y (a in A, y in D) take at most 2N values and there are
-- card A * card D of them, so by the power mean inequality (card A * card D)^3 <= (2N)^2 * the cubic sum
-- (energy_lower). With card A * N <= 9 card D ^ 2, which follows from the two size bounds, this gives the claim.

namespace E142Tpl

-- The sums a + y, a in A, y in D, counted by their value: the fibres F t have total size card A * card D.
theorem sum_fiber_card {N : ℕ} {A D : Finset ℕ} (hA : A ⊆ Icc 1 N) (hD : D ⊆ Icc 1 N)
    (F : ℕ → Finset ℕ) (hF : ∀ t a, a ∈ F t ↔ a ∈ A ∧ ∃ y ∈ D, a + y = t) :
    ∑ t ∈ Icc 2 (2 * N), (F t).card = A.card * D.card := by
  classical
  have hmaps : ((A ×ˢ D : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo (fun p => p.1 + p.2)
      (Icc 2 (2 * N)) := by
    intro p hp
    have hp' := mem_product.mp (mem_coe.mp hp)
    have h1 := mem_Icc.mp (hA hp'.1)
    have h2 := mem_Icc.mp (hD hp'.2)
    have h3 : p.1 + p.2 ∈ Icc 2 (2 * N) := mem_Icc.mpr ⟨by omega, by omega⟩
    exact mem_coe.mpr h3
  rw [← card_product, card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl (fun t _ => ?_)
  symm
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    have hp1 := mem_filter.mp hp
    have hp2 := mem_product.mp hp1.1
    exact (hF t p.1).mpr ⟨hp2.1, p.2, hp2.2, hp1.2⟩
  · intro p hp p' hp' hpp
    have h1 := (mem_filter.mp hp).2
    have h2 := (mem_filter.mp hp').2
    have h3 : p.1 = p'.1 := hpp
    have h4 : p.1 + p.2 = t := h1
    have h5 : p'.1 + p'.2 = t := h2
    exact Prod.ext h3 (by omega)
  · intro a ha
    obtain ⟨haA, y, hyD, hay⟩ := (hF t a).mp ha
    exact ⟨(a, y), mem_filter.mpr ⟨mem_product.mpr ⟨haA, hyD⟩, hay⟩, rfl⟩

-- Power mean over the at most 2N values of t: (card A * card D)^3 <= (2N)^2 * sum of card (F t)^3.
theorem energy_lower {N : ℕ} {A D : Finset ℕ} (hA : A ⊆ Icc 1 N) (hD : D ⊆ Icc 1 N)
    (F : ℕ → Finset ℕ) (hF : ∀ t a, a ∈ F t ↔ a ∈ A ∧ ∃ y ∈ D, a + y = t) :
    (A.card * D.card) ^ 3 ≤ (2 * N) ^ 2 * ∑ t ∈ Icc 2 (2 * N), (F t).card ^ 3 := by
  rw [← sum_fiber_card hA hD F hF]
  have h := pow_sum_le_card_mul_sum_pow (s := Icc 2 (2 * N))
    (f := fun t => (F t).card) (fun i _ => Nat.zero_le _) 2
  simp only [Nat.cast_id] at h
  have hc : (Icc 2 (2 * N)).card ≤ 2 * N := by rw [Nat.card_Icc]; omega
  calc (∑ t ∈ Icc 2 (2 * N), (F t).card) ^ 3
      ≤ (Icc 2 (2 * N)).card ^ 2 * ∑ t ∈ Icc 2 (2 * N), (F t).card ^ 3 := h
    _ ≤ (2 * N) ^ 2 * ∑ t ∈ Icc 2 (2 * N), (F t).card ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc 2)

end E142Tpl

namespace E142Tpl

theorem mod_three_sep (j m : ℕ) (h1 : j + 1 ≤ m) (h2 : m < j + 3) : j % 3 ≠ m % 3 := by omega

-- Blocks of length v coloured cyclically with three colours: two points whose distance is between v and 2v
-- lie one or two blocks apart, so they get different colours.
theorem color_sep {v x d : ℕ} (hv : 0 < v) (h1 : v ≤ d) (h2 : d ≤ 2 * v) :
    (x / v) % 3 ≠ ((x + d) / v) % 3 := by
  have hj : x / v * v ≤ x := Nat.div_mul_le_self x v
  have hj' : x < x / v * v + v := Nat.lt_div_mul_add hv
  refine mod_three_sep _ _ ?_ ?_
  · rw [Nat.le_div_iff_mul_le hv]
    calc (x / v + 1) * v = x / v * v + v := by ring
      _ ≤ x + d := Nat.add_le_add hj h1
  · rw [Nat.div_lt_iff_lt_mul hv]
    calc x + d < (x / v * v + v) + 2 * v := Nat.add_lt_add_of_lt_of_le hj' h2
      _ = (x / v + 3) * v := by ring

-- One colour vector for all bands at once: the largest class has at least N / 3^k points of [1, N] and no two
-- of its points are at a distance lying in one of the bands [v i, 2 v i].
theorem color_core {N k : ℕ} (v : Fin k → ℕ) (hv : ∀ i, 0 < v i) :
    ∃ D ⊆ Icc 1 N, N ≤ D.card * 3 ^ k ∧
      ∀ x ∈ D, ∀ d, (∃ i, v i ≤ d ∧ d ≤ 2 * v i) → x + d ∉ D := by
  classical
  let c : ℕ → (Fin k → Fin 3) := fun x i => ⟨(x / v i) % 3, Nat.mod_lt _ (by norm_num)⟩
  have hcard := card_eq_sum_card_fiberwise (f := c) (s := Icc 1 N)
    (t := (univ : Finset (Fin k → Fin 3))) (fun _ _ => mem_coe.mpr (mem_univ _))
  have hsum : ∑ _y : Fin k → Fin 3, N
      ≤ ∑ y : Fin k → Fin 3, ((Icc 1 N).filter (fun x => c x = y)).card * 3 ^ k := by
    rw [← sum_mul, ← hcard]
    simp
    exact le_of_eq (Nat.mul_comm _ _)
  obtain ⟨y, -, hy⟩ := exists_le_of_sum_le univ_nonempty hsum
  refine ⟨(Icc 1 N).filter (fun x => c x = y), filter_subset _ _, hy, ?_⟩
  rintro x hx d ⟨i, hi1, hi2⟩ hxd
  have e1 := (mem_filter.mp hx).2
  have e2 := (mem_filter.mp hxd).2
  have e3 : c x i = c (x + d) i := by rw [e1, e2]
  have e4 : (x / v i) % 3 = ((x + d) / v i) % 3 := congrArg Fin.val e3
  exact color_sep (hv i) hi1 hi2 e4

-- The step, with the three families of filtered sets given by their membership rules.
theorem h2_assemble {N k : ℕ} {A : Finset ℕ} (hN : 0 < N) (hA : A ⊆ Icc 1 N) (v : Fin k → ℕ)
    (hv : ∀ i, 0 < v i) (QA : ℕ → Finset ℕ)
    (hband : ∀ d ∈ Icc 1 N, 0 < (QA d).card → ∃ i, v i ≤ d ∧ d ≤ 2 * v i)
    (hcard : A.card * (3 ^ k) ^ 2 ≤ 9 * N) :
    ∃ D ⊆ Icc 1 N, D.Nonempty ∧ ∀ (QD F : ℕ → Finset ℕ),
      (∀ d x, x ∈ QD d ↔ x ∈ D ∧ (x + d ∈ D ∧ x + 2 * d ∈ D)) →
      (∀ t a, a ∈ F t ↔ a ∈ A ∧ ∃ y ∈ D, a + y = t) →
      A.card ^ 3 * (A.card * D.card + ∑ d ∈ Icc 1 N, (QA d).card * (QD d).card)
        ≤ 36 * N * ∑ t ∈ Icc 2 (2 * N), (F t).card ^ 3 := by
  obtain ⟨D, hD, hbig, hsep⟩ := color_core (N := N) v hv
  have hDpos : 0 < D.card := by
    rcases Nat.eq_zero_or_pos D.card with h0 | h0
    · rw [h0, Nat.zero_mul] at hbig
      omega
    · exact h0
  refine ⟨D, hD, card_pos.mp hDpos, ?_⟩
  intro QD F hQD hF
  have hzero : ∑ d ∈ Icc 1 N, (QA d).card * (QD d).card = 0 := by
    refine sum_eq_zero (fun d hd => ?_)
    by_cases hb : ∃ i, v i ≤ d ∧ d ≤ 2 * v i
    · have hempty : QD d = ∅ := by
        refine eq_empty_of_forall_notMem (fun x hx => ?_)
        have hx' := (hQD d x).mp hx
        exact hsep x hx'.1 d hb hx'.2.1
      rw [hempty, card_empty, Nat.mul_zero]
    · have hq : (QA d).card = 0 := by
        by_contra hne
        exact hb (hband d hd (Nat.pos_of_ne_zero hne))
      rw [hq, Nat.zero_mul]
  rw [hzero, Nat.add_zero]
  have hE := energy_lower hA hD F hF
  have h1 : A.card * N ≤ 9 * D.card ^ 2 := by
    have h3 : 0 < (3 ^ k) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ h3
    calc A.card * N * (3 ^ k) ^ 2 = (A.card * (3 ^ k) ^ 2) * N := by ring
      _ ≤ 9 * N * N := Nat.mul_le_mul_right _ hcard
      _ ≤ 9 * (D.card * 3 ^ k) * (D.card * 3 ^ k) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hbig) hbig
      _ = 9 * D.card ^ 2 * (3 ^ k) ^ 2 := by ring
  have h4 : 0 < (2 * N) ^ 2 := pow_pos (by omega) 2
  refine Nat.le_of_mul_le_mul_right ?_ h4
  calc A.card ^ 3 * (A.card * D.card) * (2 * N) ^ 2
      = 4 * N * A.card ^ 3 * D.card * (A.card * N) := by ring
    _ ≤ 4 * N * A.card ^ 3 * D.card * (9 * D.card ^ 2) := Nat.mul_le_mul_left _ h1
    _ = 36 * N * (A.card * D.card) ^ 3 := by ring
    _ ≤ 36 * N * ((2 * N) ^ 2 * ∑ t ∈ Icc 2 (2 * N), (F t).card ^ 3) :=
        Nat.mul_le_mul_left _ hE
    _ = 36 * N * (∑ t ∈ Icc 2 (2 * N), (F t).card ^ 3) * (2 * N) ^ 2 := by ring

end E142Tpl

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro N k A hN hA v hv hband hcard
  obtain ⟨D, hD, hne, h⟩ := E142Tpl.h2_assemble hN hA v hv _ hband hcard
  exact ⟨D, hD, hne, h _ _ (fun d x => by simp only [mem_filter])
    (fun t a => by simp only [mem_filter])⟩
