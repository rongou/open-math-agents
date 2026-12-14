import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1

/-! Step Erdos23.erdos_23.variants.n5.R2.H2.R1.H2.R1.H2: hypothesis H2 of reduction
Erdos23.erdos_23.variants.n5.R2.H2.R1.H2.R1.
Credit: @bmbernie
Proof adapts Jin (1995), Brandt (1999), and Chen-Jin-Koh (1997) from
google-deepmind/formal-papers (Apache-2.0) together with minimal-rank Andrasfai
retraction descent and triangle-free maximality reflection. -/

open Finset SimpleGraph
open scoped BigOperators

section Helpers

private lemma not_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) : ¬ G.Adj v w := by
  classical
  intro hvw
  apply htf {u, v, w}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim | exact huv | exact huv.symm
      | exact huw | exact huw.symm | exact hvw | exact hvw.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvw.ne]
    · simp [huv.ne, huw.ne]

private lemma degree_eq_sum_ind {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.degree v = ∑ x : V, if G.Adj v x then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
  congr 1
  ext x
  simp [SimpleGraph.mem_neighborFinset]

private lemma sum_mul_degree_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (f : Fin m → V) (w : Fin m → ℕ) :
    ∑ i : Fin m, w i * G.degree (f i) =
      ∑ x : V, ∑ i : Fin m, if G.Adj (f i) x then w i else 0 := by
  have h1 : ∀ i : Fin m, w i * G.degree (f i) =
      ∑ x : V, if G.Adj (f i) x then w i else 0 := fun i => by
    rw [degree_eq_sum_ind, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  exact Finset.sum_comm

private lemma adj_ind_add_le_one {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) {u v x : V} (huv : G.Adj u v) :
    (if G.Adj u x then (1 : ℕ) else 0) + (if G.Adj v x then 1 else 0) ≤ 1 := by
  split_ifs with h1 h2
  · exact (not_adj_of_cliqueFree_three htf h1.symm h2.symm huv).elim
  · omega
  · omega
  · omega

private def IsMaxTF {V : Type*} (G : SimpleGraph V) : Prop :=
  G.CliqueFree 3 ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w

private def IsIndepFinset {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v

private def HasThreeColoring {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Fin 3, ∀ {u v : V}, G.Adj u v → c u ≠ c v

/-! ### 1. Grotzsch Obstruction and Brandt's 3-Independent-Set Lemma -/

private lemma eq_one_or_zero {a : ℕ} (h : a ≤ 1) : a = 1 ∨ a = 0 := by omega

private lemma eq_zero_of_le_one_ne_one {a : ℕ} (h : a ≤ 1) (hne : a ≠ 1) : a = 0 := by omega

private lemma zero_of_eq_one_add_le {a b : ℕ} (ha : a = 1) (h : a + b ≤ 1) : b = 0 := by omega

private lemma five_cycle_le_two {a b c d e : ℕ}
    (h1 : a + b ≤ 1) (h2 : b + c ≤ 1) (h3 : c + d ≤ 1) (h4 : d + e ≤ 1) (h5 : e + a ≤ 1) :
    a + b + c + d + e ≤ 2 := by
  by_cases ha : a = 0 <;> omega

private lemma three_mul_le_six_add_four {s : ℕ} (h : s ≤ 2) :
    3 * s + 2 * (0 + 0 + 0 + 0 + 0) + 4 * 1 ≤ 10 := by omega

private lemma two_mul_sum_five_le_ten {a b c d e : ℕ}
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) (he : e ≤ 1) :
    3 * (0 + 0 + 0 + 0 + 0) + 2 * (a + b + c + d + e) ≤ 10 := by omega

private lemma cycle_case_bound (xa xb xc xd xe ya yb yc yd ye : ℕ)
    (ha : xa = 1) (hya : ya ≤ 1)
    (eab : xa + xb ≤ 1) (eae : xa + xe ≤ 1) (ecd : xc + xd ≤ 1)
    (eyb : yb + xa ≤ 1) (eye : ye + xa ≤ 1)
    (eyd_c : yd + xc ≤ 1) (eyc_d : yc + xd ≤ 1) :
    3 * (xa + xb + xc + xd + xe) + 2 * (ya + yb + yc + yd + ye) ≤ 10 := by
  have hxb : xb = 0 := zero_of_eq_one_add_le ha eab
  have hxe : xe = 0 := zero_of_eq_one_add_le ha eae
  have hyb : yb = 0 := zero_of_eq_one_add_le ha (Nat.add_comm xa yb ▸ eyb)
  have hye : ye = 0 := zero_of_eq_one_add_le ha (Nat.add_comm xa ye ▸ eye)
  rw [ha, hxb, hxe, hyb, hye]
  by_cases hxc : xc = 0 <;> omega

private lemma grotzschWeight_bound_nat
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℕ}
    (h0 : x0 ≤ 1) (h1 : x1 ≤ 1) (h2 : x2 ≤ 1) (h3 : x3 ≤ 1) (h4 : x4 ≤ 1)
    (h5 : x5 ≤ 1) (h6 : x6 ≤ 1) (h7 : x7 ≤ 1) (h8 : x8 ≤ 1) (h9 : x9 ≤ 1) (ha : x10 ≤ 1)
    (e01 : x0 + x1 ≤ 1) (e12 : x1 + x2 ≤ 1) (e23 : x2 + x3 ≤ 1) (e34 : x3 + x4 ≤ 1)
    (e40 : x4 + x0 ≤ 1) (e51 : x5 + x1 ≤ 1) (e54 : x5 + x4 ≤ 1) (e60 : x6 + x0 ≤ 1)
    (e62 : x6 + x2 ≤ 1) (e71 : x7 + x1 ≤ 1) (e73 : x7 + x3 ≤ 1) (e82 : x8 + x2 ≤ 1)
    (e84 : x8 + x4 ≤ 1) (e93 : x9 + x3 ≤ 1) (e90 : x9 + x0 ≤ 1) (ea5 : x10 + x5 ≤ 1)
    (ea6 : x10 + x6 ≤ 1) (ea7 : x10 + x7 ≤ 1) (ea8 : x10 + x8 ≤ 1) (ea9 : x10 + x9 ≤ 1) :
    3 * (x0 + x1 + x2 + x3 + x4) + 2 * (x5 + x6 + x7 + x8 + x9) + 4 * x10 ≤ 10 := by
  rcases eq_one_or_zero ha with h10 | h10
  · rw [h10,
      zero_of_eq_one_add_le h10 ea5, zero_of_eq_one_add_le h10 ea6,
      zero_of_eq_one_add_le h10 ea7, zero_of_eq_one_add_le h10 ea8,
      zero_of_eq_one_add_le h10 ea9]
    exact three_mul_le_six_add_four (five_cycle_le_two e01 e12 e23 e34 e40)
  · rw [h10, mul_zero, add_zero]
    rcases eq_one_or_zero h0 with hx0 | hx0
    · exact cycle_case_bound x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 hx0 h5
        e01 (Nat.add_comm x4 x0 ▸ e40) e23 e60 e90 e82 e73
    · rcases eq_one_or_zero h1 with hx1 | hx1
      · have hb := cycle_case_bound x1 x2 x3 x4 x0 x6 x7 x8 x9 x5 hx1 h6
          e12 (Nat.add_comm x0 x1 ▸ e01) e34 e71 e51 e93 e84
        have heq : 3 * (x0 + x1 + x2 + x3 + x4) + 2 * (x5 + x6 + x7 + x8 + x9) =
            3 * (x1 + x2 + x3 + x4 + x0) + 2 * (x6 + x7 + x8 + x9 + x5) := by ring
        rwa [heq]
      · rcases eq_one_or_zero h2 with hx2 | hx2
        · have hb := cycle_case_bound x2 x3 x4 x0 x1 x7 x8 x9 x5 x6 hx2 h7
            e23 (Nat.add_comm x1 x2 ▸ e12) e40 e82 e62 e54 e90
          have heq : 3 * (x0 + x1 + x2 + x3 + x4) + 2 * (x5 + x6 + x7 + x8 + x9) =
              3 * (x2 + x3 + x4 + x0 + x1) + 2 * (x7 + x8 + x9 + x5 + x6) := by ring
          rwa [heq]
        · rcases eq_one_or_zero h3 with hx3 | hx3
          · have hb := cycle_case_bound x3 x4 x0 x1 x2 x8 x9 x5 x6 x7 hx3 h8
              e34 (Nat.add_comm x2 x3 ▸ e23) e01 e93 e73 e60 e51
            have heq : 3 * (x0 + x1 + x2 + x3 + x4) + 2 * (x5 + x6 + x7 + x8 + x9) =
                3 * (x3 + x4 + x0 + x1 + x2) + 2 * (x8 + x9 + x5 + x6 + x7) := by ring
            rwa [heq]
          · rcases eq_one_or_zero h4 with hx4 | hx4
            · have hb := cycle_case_bound x4 x0 x1 x2 x3 x9 x5 x6 x7 x8 hx4 h9
                e40 (Nat.add_comm x3 x4 ▸ e34) e12 e54 e84 e71 e62
              have heq : 3 * (x0 + x1 + x2 + x3 + x4) + 2 * (x5 + x6 + x7 + x8 + x9) =
                  3 * (x4 + x0 + x1 + x2 + x3) + 2 * (x9 + x5 + x6 + x7 + x8) := by ring
              rwa [heq]
            · rw [hx0, hx1, hx2, hx3, hx4]
              exact two_mul_sum_five_le_ten h5 h6 h7 h8 h9

private lemma ind_le_one (p : Prop) [Decidable p] : (if p then (1 : ℕ) else 0) ≤ 1 := by
  split_ifs <;> omega

private lemma grotzsch_contradiction_of_config {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (hdeg : ∀ v : V, 10 * Fintype.card V < 29 * G.degree v)
    {v₁ v₂ v₃ u₁ u₂ u₃ w p₂ p₃ q₂ q₃ : V}
    (hv1u2 : G.Adj v₁ u₂) (hv1u3 : G.Adj v₁ u₃) (hv2u1 : G.Adj v₂ u₁) (hv2u3 : G.Adj v₂ u₃)
    (hv3u1 : G.Adj v₃ u₁) (hv3u2 : G.Adj v₃ u₂) (hwu1 : G.Adj w u₁) (hwu2 : G.Adj w u₂)
    (hwu3 : G.Adj w u₃) (hp2v2 : G.Adj p₂ v₂) (hp2u2 : G.Adj p₂ u₂) (hp3v3 : G.Adj p₃ v₃)
    (hp3u3 : G.Adj p₃ u₃) (hp2p3 : G.Adj p₂ p₃) (hq2v1 : G.Adj q₂ v₁) (hq2u1 : G.Adj q₂ u₁)
    (hq2p2 : G.Adj q₂ p₂) (hq3v1 : G.Adj q₃ v₁) (hq3u1 : G.Adj q₃ u₁) (hq3p3 : G.Adj q₃ p₃) :
    False := by
  let S : ℕ :=
    3 * (G.degree u₂ + G.degree v₁ + G.degree u₃ + G.degree p₃ + G.degree p₂) +
    2 * (G.degree q₂ + G.degree w + G.degree q₃ + G.degree v₂ + G.degree v₃) +
    4 * G.degree u₁
  have hlow : 29 * (10 * Fintype.card V) < 29 * S := by
    have m3 : ∀ {x : ℕ}, 10 * Fintype.card V < 29 * x → 3 * (10 * Fintype.card V) < 3 * (29 * x) :=
      fun h => Nat.mul_lt_mul_of_pos_left h (by decide)
    have m2 : ∀ {x : ℕ}, 10 * Fintype.card V < 29 * x → 2 * (10 * Fintype.card V) < 2 * (29 * x) :=
      fun h => Nat.mul_lt_mul_of_pos_left h (by decide)
    have m4 : ∀ {x : ℕ}, 10 * Fintype.card V < 29 * x → 4 * (10 * Fintype.card V) < 4 * (29 * x) :=
      fun h => Nat.mul_lt_mul_of_pos_left h (by decide)
    have ha := Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add
      (m3 (hdeg u₂)) (m3 (hdeg v₁))) (m3 (hdeg u₃))) (m3 (hdeg p₃))) (m3 (hdeg p₂))
    have hb := Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add
      (m2 (hdeg q₂)) (m2 (hdeg w))) (m2 (hdeg q₃))) (m2 (hdeg v₂))) (m2 (hdeg v₃))
    have hsum := Nat.add_lt_add (Nat.add_lt_add ha hb) (m4 (hdeg u₁))
    have hlhs : 3 * (10 * Fintype.card V) + 3 * (10 * Fintype.card V) +
        3 * (10 * Fintype.card V) + 3 * (10 * Fintype.card V) + 3 * (10 * Fintype.card V) +
        (2 * (10 * Fintype.card V) + 2 * (10 * Fintype.card V) +
         2 * (10 * Fintype.card V) + 2 * (10 * Fintype.card V) + 2 * (10 * Fintype.card V)) +
        4 * (10 * Fintype.card V) = 29 * (10 * Fintype.card V) := by ring
    have hrhs : 3 * (29 * G.degree u₂) + 3 * (29 * G.degree v₁) +
        3 * (29 * G.degree u₃) + 3 * (29 * G.degree p₃) + 3 * (29 * G.degree p₂) +
        (2 * (29 * G.degree q₂) + 2 * (29 * G.degree w) +
         2 * (29 * G.degree q₃) + 2 * (29 * G.degree v₂) + 2 * (29 * G.degree v₃)) +
        4 * (29 * G.degree u₁) = 29 * S := by dsimp [S]; ring
    rwa [hlhs, hrhs] at hsum
  have hS_eq : S = ∑ z : V,
      (3 * ((if G.Adj u₂ z then 1 else 0) + (if G.Adj v₁ z then 1 else 0) +
          (if G.Adj u₃ z then 1 else 0) + (if G.Adj p₃ z then 1 else 0) +
          (if G.Adj p₂ z then 1 else 0)) +
       2 * ((if G.Adj q₂ z then 1 else 0) + (if G.Adj w z then 1 else 0) +
          (if G.Adj q₃ z then 1 else 0) + (if G.Adj v₂ z then 1 else 0) +
          (if G.Adj v₃ z then 1 else 0)) +
       4 * (if G.Adj u₁ z then 1 else 0)) := by
    dsimp [S]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← degree_eq_sum_ind]
  have hhigh : S ≤ 10 * Fintype.card V := by
    rw [hS_eq]
    calc ∑ z : V, _ ≤ ∑ _z : V, 10 := Finset.sum_le_sum fun z _ =>
          grotzschWeight_bound_nat
            (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _)
            (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _)
            (adj_ind_add_le_one htf (x := z) hv1u2.symm)
            (adj_ind_add_le_one htf (x := z) hv1u3)
            (adj_ind_add_le_one htf (x := z) hp3u3.symm)
            (adj_ind_add_le_one htf (x := z) hp2p3.symm)
            (adj_ind_add_le_one htf (x := z) hp2u2)
            (adj_ind_add_le_one htf (x := z) hq2v1)
            (adj_ind_add_le_one htf (x := z) hq2p2)
            (adj_ind_add_le_one htf (x := z) hwu2)
            (adj_ind_add_le_one htf (x := z) hwu3)
            (adj_ind_add_le_one htf (x := z) hq3v1)
            (adj_ind_add_le_one htf (x := z) hq3p3)
            (adj_ind_add_le_one htf (x := z) hv2u3)
            (adj_ind_add_le_one htf (x := z) hp2v2.symm)
            (adj_ind_add_le_one htf (x := z) hp3v3.symm)
            (adj_ind_add_le_one htf (x := z) hv3u2)
            (adj_ind_add_le_one htf (x := z) hq2u1.symm)
            (adj_ind_add_le_one htf (x := z) hwu1.symm)
            (adj_ind_add_le_one htf (x := z) hq3u1.symm)
            (adj_ind_add_le_one htf (x := z) hv2u1.symm)
            (adj_ind_add_le_one htf (x := z) hv3u1.symm)
      _ = 10 * Fintype.card V := by simp [mul_comm]
  omega

private lemma sum_six_degree_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a₁ a₂ a₃ a₄ a₅ a₆ : V) :
    G.degree a₁ + G.degree a₂ + G.degree a₃ + G.degree a₄ + G.degree a₅ + G.degree a₆ =
      ∑ x : V, ((if G.Adj a₁ x then 1 else 0) + (if G.Adj a₂ x then 1 else 0) +
        (if G.Adj a₃ x then 1 else 0) + (if G.Adj a₄ x then 1 else 0) +
        (if G.Adj a₅ x then 1 else 0) + (if G.Adj a₆ x then 1 else 0)) := by
  simp only [degree_eq_sum_ind, Finset.sum_add_distrib]

private lemma pair_domination_of_six_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (hdeg : ∀ v : V, Fintype.card V < 3 * G.degree v)
    {v₁ v₂ u₁ u₂ : V} (hv1u2 : G.Adj v₁ u₂) (hv2u1 : G.Adj v₂ u₁) :
    (∀ p₁ : V, G.Adj v₁ p₁ → G.Adj u₁ p₁ →
        ∃ p₂ : V, G.Adj v₂ p₂ ∧ G.Adj u₂ p₂ ∧ G.Adj p₁ p₂) ∨
      (∀ p₂ : V, G.Adj v₂ p₂ → G.Adj u₂ p₂ →
        ∃ p₁ : V, G.Adj v₁ p₁ ∧ G.Adj u₁ p₁ ∧ G.Adj p₁ p₂) := by
  by_contra h
  push Not at h
  obtain ⟨⟨p₁, hp1v1, hp1u1, hno1⟩, ⟨p₂, hp2v2, hp2u2, hno2⟩⟩ := h
  have hlow : 2 * Fintype.card V <
      G.degree v₁ + G.degree v₂ + G.degree u₁ + G.degree u₂ + G.degree p₁ + G.degree p₂ := by
    have d1 := hdeg v₁; have d2 := hdeg v₂; have d3 := hdeg u₁
    have d4 := hdeg u₂; have d5 := hdeg p₁; have d6 := hdeg p₂
    omega
  have hhigh : G.degree v₁ + G.degree v₂ + G.degree u₁ + G.degree u₂ + G.degree p₁ + G.degree p₂ ≤
      2 * Fintype.card V := by
    rw [sum_six_degree_eq]
    calc ∑ x : V, ((if G.Adj v₁ x then 1 else 0) + (if G.Adj v₂ x then 1 else 0) +
            (if G.Adj u₁ x then 1 else 0) + (if G.Adj u₂ x then 1 else 0) +
            (if G.Adj p₁ x then 1 else 0) + (if G.Adj p₂ x then 1 else 0))
        ≤ ∑ _x : V, 2 := Finset.sum_le_sum fun x _ => by
          have h1 := adj_ind_add_le_one htf (x := x) hv1u2
          have h2 := adj_ind_add_le_one htf (x := x) hv2u1
          have h3 := adj_ind_add_le_one htf (x := x) hp1v1
          have h4 := adj_ind_add_le_one htf (x := x) hp2v2
          have h5 := adj_ind_add_le_one htf (x := x) hp1u1
          have h6 := adj_ind_add_le_one htf (x := x) hp2u2
          have h7 : (if G.Adj v₁ x then (1 : ℕ) else 0) + (if G.Adj u₁ x then 1 else 0) +
              (if G.Adj p₂ x then 1 else 0) ≤ 2 := by
            split_ifs with ha hb hc
            · exact (hno2 x ha hb hc.symm).elim
            all_goals omega
          have h8 : (if G.Adj v₂ x then (1 : ℕ) else 0) + (if G.Adj u₂ x then 1 else 0) +
              (if G.Adj p₁ x then 1 else 0) ≤ 2 := by
            split_ifs with ha hb hc
            · exact (hno1 x ha hb hc).elim
            all_goals omega
          omega
      _ = 2 * Fintype.card V := by simp [mul_comm]
  omega

private lemma no_common_neighbor_three_contradiction {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmtf : IsMaxTF G)
    (hdeg29 : ∀ v : V, 10 * Fintype.card V < 29 * G.degree v)
    (hdeg : ∀ v : V, Fintype.card V < 3 * G.degree v)
    {v₁ v₂ v₃ : V} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (ha12 : ¬ G.Adj v₁ v₂) (ha13 : ¬ G.Adj v₁ v₃) (ha23 : ¬ G.Adj v₂ v₃)
    (hno : ∀ x : V, ¬ (G.Adj v₁ x ∧ G.Adj v₂ x ∧ G.Adj v₃ x)) :
    False := by
  obtain ⟨u₁, hv2u1, hv3u1⟩ := hmtf.2 v₂ v₃ h23 ha23
  obtain ⟨u₂, hv1u2, hv3u2⟩ := hmtf.2 v₁ v₃ h13 ha13
  obtain ⟨u₃, hv1u3, hv2u3⟩ := hmtf.2 v₁ v₂ h12 ha12
  have hna1 : ¬ G.Adj v₁ u₁ := fun h => hno u₁ ⟨h, hv2u1, hv3u1⟩
  have hna2 : ¬ G.Adj v₂ u₂ := fun h => hno u₂ ⟨hv1u2, h, hv3u2⟩
  have hna3 : ¬ G.Adj v₃ u₃ := fun h => hno u₃ ⟨hv1u3, hv2u3, h⟩
  have hne1 : v₁ ≠ u₁ := fun h => ha12 (h ▸ hv2u1.symm)
  have hne2 : v₂ ≠ u₂ := fun h => ha12 (h ▸ hv1u2)
  have hne3 : v₃ ≠ u₃ := fun h => ha13 (h ▸ hv1u3)
  obtain ⟨p₁₀, hp10v, hp10u⟩ := hmtf.2 v₁ u₁ hne1 hna1
  obtain ⟨p₂₀, hp20v, hp20u⟩ := hmtf.2 v₂ u₂ hne2 hna2
  obtain ⟨p₃₀, hp30v, hp30u⟩ := hmtf.2 v₃ u₃ hne3 hna3
  have hw_ex : ∃ w : V, G.Adj u₁ w ∧ G.Adj u₂ w ∧ G.Adj u₃ w := by
    by_contra hnow
    push Not at hnow
    have hlow : 2 * Fintype.card V <
        G.degree v₁ + G.degree v₂ + G.degree v₃ + G.degree u₁ + G.degree u₂ + G.degree u₃ := by
      have d1 := hdeg v₁; have d2 := hdeg v₂; have d3 := hdeg v₃
      have d4 := hdeg u₁; have d5 := hdeg u₂; have d6 := hdeg u₃
      omega
    have hhigh : G.degree v₁ + G.degree v₂ + G.degree v₃ +
        G.degree u₁ + G.degree u₂ + G.degree u₃ ≤ 2 * Fintype.card V := by
      rw [sum_six_degree_eq]
      calc ∑ x : V, ((if G.Adj v₁ x then 1 else 0) + (if G.Adj v₂ x then 1 else 0) +
              (if G.Adj v₃ x then 1 else 0) + (if G.Adj u₁ x then 1 else 0) +
              (if G.Adj u₂ x then 1 else 0) + (if G.Adj u₃ x then 1 else 0))
          ≤ ∑ _x : V, 2 := Finset.sum_le_sum fun x _ => by
            have h1 := adj_ind_add_le_one hmtf.1 (x := x) hv1u2
            have h2 := adj_ind_add_le_one hmtf.1 (x := x) hv1u3
            have h3 := adj_ind_add_le_one hmtf.1 (x := x) hv2u1
            have h4 := adj_ind_add_le_one hmtf.1 (x := x) hv2u3
            have h5 := adj_ind_add_le_one hmtf.1 (x := x) hv3u1
            have h6 := adj_ind_add_le_one hmtf.1 (x := x) hv3u2
            have hv : (if G.Adj v₁ x then (1 : ℕ) else 0) + (if G.Adj v₂ x then 1 else 0) +
                (if G.Adj v₃ x then 1 else 0) ≤ 2 := by
              split_ifs with ha hb hc
              · exact (hno x ⟨ha, hb, hc⟩).elim
              all_goals omega
            have hu : (if G.Adj u₁ x then (1 : ℕ) else 0) + (if G.Adj u₂ x then 1 else 0) +
                (if G.Adj u₃ x then 1 else 0) ≤ 2 := by
              split_ifs with ha hb hc
              · exact (hnow x ha hb hc).elim
              all_goals omega
            omega
        _ = 2 * Fintype.card V := by simp [mul_comm]
    omega
  obtain ⟨w, hwu1, hwu2, hwu3⟩ := hw_ex
  have h12_dom := pair_domination_of_six_degree hmtf.1 hdeg hv1u2 hv2u1
  have h23_dom := pair_domination_of_six_degree hmtf.1 hdeg hv2u3 hv3u2
  have h31_dom := pair_domination_of_six_degree hmtf.1 hdeg hv3u1 hv1u3
  rcases h12_dom with r12 | r21 <;> rcases h23_dom with r23 | r32 <;>
    rcases h31_dom with r31 | r13
  · obtain ⟨p₂, hp2v, hp2u, h12e⟩ := r12 p₁₀ hp10v hp10u
    obtain ⟨p₃, hp3v, hp3u, h23e⟩ := r23 p₂ hp2v hp2u
    obtain ⟨q₃, hq3v, hq3u, h31e⟩ := r31 p₃ hp3v hp3u
    exact grotzsch_contradiction_of_config hmtf.1 hdeg29 hv1u2 hv1u3 hv2u1 hv2u3 hv3u1 hv3u2 hwu1.symm hwu2.symm hwu3.symm
      hp2v.symm hp2u.symm hp3v.symm hp3u.symm h23e hp10v.symm hp10u.symm h12e
      hq3v.symm hq3u.symm h31e.symm
  · obtain ⟨p₂, hp2v, hp2u, h12e⟩ := r12 p₁₀ hp10v hp10u
    obtain ⟨q₁, hq1v, hq1u, h13e⟩ := r13 p₁₀ hp10v hp10u
    obtain ⟨q₂, hq2v, hq2u, h23e⟩ := r23 p₂ hp2v hp2u
    exact grotzsch_contradiction_of_config hmtf.1 hdeg29 hv3u1 hv3u2 hv1u3 hv1u2 hv2u3 hv2u1 hwu3.symm hwu1.symm hwu2.symm
      hp10v.symm hp10u.symm hp2v.symm hp2u.symm h12e hq1v.symm hq1u.symm h13e
      hq2v.symm hq2u.symm h23e.symm
  · obtain ⟨p₁, hp1v, hp1u, h31e⟩ := r31 p₃₀ hp30v hp30u
    obtain ⟨q₃, hq3v, hq3u, h32e⟩ := r32 p₃₀ hp30v hp30u
    obtain ⟨q₁, hq1v, hq1u, h12e⟩ := r12 p₁ hp1v hp1u
    exact grotzsch_contradiction_of_config hmtf.1 hdeg29 hv2u3 hv2u1 hv3u2 hv3u1 hv1u2 hv1u3 hwu2.symm hwu3.symm hwu1.symm
      hp30v.symm hp30u.symm hp1v.symm hp1u.symm h31e hq3v.symm hq3u.symm h32e
      hq1v.symm hq1u.symm h12e.symm
  · obtain ⟨p₃, hp3v, hp3u, h13e⟩ := r13 p₁₀ hp10v hp10u
    obtain ⟨q₁, hq1v, hq1u, h12e⟩ := r12 p₁₀ hp10v hp10u
    obtain ⟨q₃, hq3v, hq3u, h32e⟩ := r32 p₃ hp3v hp3u
    exact grotzsch_contradiction_of_config hmtf.1 hdeg29 hv2u1 hv2u3 hv1u2 hv1u3 hv3u2 hv3u1 hwu2.symm hwu1.symm hwu3.symm
      hp10v.symm hp10u.symm hp3v.symm hp3u.symm h13e.symm hq1v.symm hq1u.symm h12e.symm
      hq3v.symm hq3u.symm h32e
  · obtain ⟨p₃, hp3v, hp3u, h23e⟩ := r23 p₂₀ hp20v hp20u
    obtain ⟨q₂, hq2v, hq2u, h21e⟩ := r21 p₂₀ hp20v hp20u
    obtain ⟨q₃, hq3v, hq3u, h31e⟩ := r31 p₃ hp3v hp3u
    exact grotzsch_contradiction_of_config hmtf.1 hdeg29 hv1u2 hv1u3 hv2u1 hv2u3 hv3u1 hv3u2 hwu1.symm hwu2.symm hwu3.symm
      hp20v.symm hp20u.symm hp3v.symm hp3u.symm h23e hq2v.symm hq2u.symm h21e
      hq3v.symm hq3u.symm h31e.symm
  · obtain ⟨p₁, hp1v, hp1u, h21e⟩ := r21 p₂₀ hp20v hp20u
    obtain ⟨q₂, hq2v, hq2u, h23e⟩ := r23 p₂₀ hp20v hp20u
    obtain ⟨q₁, hq1v, hq1u, h13e⟩ := r13 p₁ hp1v hp1u
    exact grotzsch_contradiction_of_config hmtf.1 hdeg29 hv3u2 hv3u1 hv2u3 hv2u1 hv1u3 hv1u2 hwu3.symm hwu2.symm hwu1.symm
      hp20v.symm hp20u.symm hp1v.symm hp1u.symm h21e.symm hq2v.symm hq2u.symm h23e.symm
      hq1v.symm hq1u.symm h13e
  · obtain ⟨p₂, hp2v, hp2u, h32e⟩ := r32 p₃₀ hp30v hp30u
    obtain ⟨q₃, hq3v, hq3u, h31e⟩ := r31 p₃₀ hp30v hp30u
    obtain ⟨q₂, hq2v, hq2u, h21e⟩ := r21 p₂ hp2v hp2u
    exact grotzsch_contradiction_of_config hmtf.1 hdeg29 hv1u2 hv1u3 hv2u1 hv2u3 hv3u1 hv3u2 hwu1.symm hwu2.symm hwu3.symm
      hp2v.symm hp2u.symm hp30v.symm hp30u.symm h32e hq2v.symm hq2u.symm h21e
      hq3v.symm hq3u.symm h31e.symm
  · obtain ⟨p₃, hp3v, hp3u, h13e⟩ := r13 p₁₀ hp10v hp10u
    obtain ⟨p₂, hp2v, hp2u, h32e⟩ := r32 p₃ hp3v hp3u
    obtain ⟨q₂, hq2v, hq2u, h21e⟩ := r21 p₂ hp2v hp2u
    exact grotzsch_contradiction_of_config hmtf.1 hdeg29 hv1u2 hv1u3 hv2u1 hv2u3 hv3u1 hv3u2 hwu1.symm hwu2.symm hwu3.symm
      hp2v.symm hp2u.symm hp3v.symm hp3u.symm h32e hq2v.symm hq2u.symm h21e
      hp10v.symm hp10u.symm h13e.symm

/-! ### 2. Jin's Theorem via Helly Property and Pach's 3-Coloring Theorem -/

private lemma zero_of_sum_ge_two {a b c d x y : ℕ}
    (hs : 2 ≤ a + b + c + d) (ha : y + a ≤ 1)
    (hb : b + x ≤ 1) (hc : c + x ≤ 1) (hd : d + x ≤ 1) : x = 0 := by omega

private lemma add_comm_le_one {a b : ℕ} (h : a + b ≤ 1) : b + a ≤ 1 := by omega

private lemma sum_four_pairs_right_zero {a₁ a₂ a₃ a₄ y₁ y₂ y₃ y₄ : ℕ}
    (h1 : y₁ + a₁ ≤ 1) (h2 : y₂ + a₂ ≤ 1) (h3 : y₃ + a₃ ≤ 1) (h4 : y₄ + a₄ ≤ 1) :
    (a₁ + a₂ + a₃ + a₄) + (0 + 0 + 0 + 0) + (y₁ + y₂ + y₃ + y₄) ≤ 4 := by omega

private lemma sum_four_pairs_left_zero {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℕ}
    (h1 : y₁ + x₁ ≤ 1) (h2 : y₂ + x₂ ≤ 1) (h3 : y₃ + x₃ ≤ 1) (h4 : y₄ + x₄ ≤ 1) :
    (0 + 0 + 0 + 0) + (x₁ + x₂ + x₃ + x₄) + (y₁ + y₂ + y₃ + y₄) ≤ 4 := by omega

private lemma sum_small_le_four {s₁ s₂ y₁ y₂ y₃ y₄ : ℕ}
    (h1 : ¬ 2 ≤ s₁) (h2 : ¬ 2 ≤ s₂) (h3 : y₁ + y₄ ≤ 1) (h4 : y₂ + y₃ ≤ 1) :
    s₁ + s₂ + (y₁ + y₂ + y₃ + y₄) ≤ 4 := by omega

private lemma ge_two_rot2 {a b c d : ℕ} (h : 2 ≤ a + b + c + d) : 2 ≤ b + a + c + d := by omega
private lemma ge_two_rot3 {a b c d : ℕ} (h : 2 ≤ a + b + c + d) : 2 ≤ c + a + b + d := by omega
private lemma ge_two_rot4 {a b c d : ℕ} (h : 2 ≤ a + b + c + d) : 2 ≤ d + a + b + c := by omega

private lemma card_four_bound_nat
    {v₁ v₂ v₃ v₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℕ}
    (h12 : v₁ + x₂ ≤ 1) (h13 : v₁ + x₃ ≤ 1) (h14 : v₁ + x₄ ≤ 1)
    (h21 : v₂ + x₁ ≤ 1) (h23 : v₂ + x₃ ≤ 1) (h24 : v₂ + x₄ ≤ 1)
    (h31 : v₃ + x₁ ≤ 1) (h32 : v₃ + x₂ ≤ 1) (h34 : v₃ + x₄ ≤ 1)
    (h41 : v₄ + x₁ ≤ 1) (h42 : v₄ + x₂ ≤ 1) (h43 : v₄ + x₃ ≤ 1)
    (hy1v : y₁ + v₁ ≤ 1) (hy1x : y₁ + x₁ ≤ 1)
    (hy2v : y₂ + v₂ ≤ 1) (hy2x : y₂ + x₂ ≤ 1)
    (hy3v : y₃ + v₃ ≤ 1) (hy3x : y₃ + x₃ ≤ 1)
    (hy4v : y₄ + v₄ ≤ 1) (hy4x : y₄ + x₄ ≤ 1)
    (h14y : y₁ + y₄ ≤ 1) (h23y : y₂ + y₃ ≤ 1) :
    (v₁ + v₂ + v₃ + v₄) + (x₁ + x₂ + x₃ + x₄) + (y₁ + y₂ + y₃ + y₄) ≤ 4 := by
  by_cases ha : 2 ≤ v₁ + v₂ + v₃ + v₄
  · rw [zero_of_sum_ge_two ha hy1v h21 h31 h41,
        zero_of_sum_ge_two (ge_two_rot2 ha) hy2v h12 h32 h42,
        zero_of_sum_ge_two (ge_two_rot3 ha) hy3v h13 h23 h43,
        zero_of_sum_ge_two (ge_two_rot4 ha) hy4v h14 h24 h34]
    exact sum_four_pairs_right_zero hy1v hy2v hy3v hy4v
  · by_cases hb : 2 ≤ x₁ + x₂ + x₃ + x₄
    · rw [zero_of_sum_ge_two hb hy1x (add_comm_le_one h12) (add_comm_le_one h13) (add_comm_le_one h14),
          zero_of_sum_ge_two (ge_two_rot2 hb) hy2x (add_comm_le_one h21) (add_comm_le_one h23) (add_comm_le_one h24),
          zero_of_sum_ge_two (ge_two_rot3 hb) hy3x (add_comm_le_one h31) (add_comm_le_one h32) (add_comm_le_one h34),
          zero_of_sum_ge_two (ge_two_rot4 hb) hy4x (add_comm_le_one h41) (add_comm_le_one h42) (add_comm_le_one h43)]
      exact sum_four_pairs_left_zero hy1x hy2x hy3x hy4x
    · exact sum_small_le_four ha hb h14y h23y

private lemma sum_four_degree_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a₁ a₂ a₃ a₄ : V) :
    G.degree a₁ + G.degree a₂ + G.degree a₃ + G.degree a₄ =
      ∑ z : V, ((if G.Adj a₁ z then 1 else 0) + (if G.Adj a₂ z then 1 else 0) +
        (if G.Adj a₃ z then 1 else 0) + (if G.Adj a₄ z then 1 else 0)) := by
  simp only [degree_eq_sum_ind, Finset.sum_add_distrib]

private lemma card_four_contradiction {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (hdeg : ∀ v : V, Fintype.card V < 3 * G.degree v)
    {v₁ v₂ v₃ v₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : V}
    (hv1x2 : G.Adj v₁ x₂) (hv1x3 : G.Adj v₁ x₃) (hv1x4 : G.Adj v₁ x₄)
    (hv2x1 : G.Adj v₂ x₁) (hv2x3 : G.Adj v₂ x₃) (hv2x4 : G.Adj v₂ x₄)
    (hv3x1 : G.Adj v₃ x₁) (hv3x2 : G.Adj v₃ x₂) (hv3x4 : G.Adj v₃ x₄)
    (hv4x1 : G.Adj v₄ x₁) (hv4x2 : G.Adj v₄ x₂) (hv4x3 : G.Adj v₄ x₃)
    (hy1v1 : G.Adj y₁ v₁) (hy1x1 : G.Adj y₁ x₁)
    (hy2v2 : G.Adj y₂ v₂) (hy2x2 : G.Adj y₂ x₂)
    (hy3v3 : G.Adj y₃ v₃) (hy3x3 : G.Adj y₃ x₃)
    (hy4v4 : G.Adj y₄ v₄) (hy4x4 : G.Adj y₄ x₄)
    (hy1y4 : G.Adj y₁ y₄) (hy2y3 : G.Adj y₂ y₃) : False := by
  let S : ℕ :=
    (G.degree v₁ + G.degree v₂ + G.degree v₃ + G.degree v₄) +
    (G.degree x₁ + G.degree x₂ + G.degree x₃ + G.degree x₄) +
    (G.degree y₁ + G.degree y₂ + G.degree y₃ + G.degree y₄)
  have hlow : 4 * Fintype.card V < S := by
    have hv := Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (hdeg v₁) (hdeg v₂)) (hdeg v₃)) (hdeg v₄)
    have hx := Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (hdeg x₁) (hdeg x₂)) (hdeg x₃)) (hdeg x₄)
    have hy := Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add (hdeg y₁) (hdeg y₂)) (hdeg y₃)) (hdeg y₄)
    have h12 := Nat.add_lt_add (Nat.add_lt_add hv hx) hy
    have hlhs : (Fintype.card V + Fintype.card V + Fintype.card V + Fintype.card V) +
        (Fintype.card V + Fintype.card V + Fintype.card V + Fintype.card V) +
        (Fintype.card V + Fintype.card V + Fintype.card V + Fintype.card V) =
        3 * (4 * Fintype.card V) := by ring
    have hrhs : (3 * G.degree v₁ + 3 * G.degree v₂ + 3 * G.degree v₃ + 3 * G.degree v₄) +
        (3 * G.degree x₁ + 3 * G.degree x₂ + 3 * G.degree x₃ + 3 * G.degree x₄) +
        (3 * G.degree y₁ + 3 * G.degree y₂ + 3 * G.degree y₃ + 3 * G.degree y₄) =
        3 * S := by dsimp [S]; ring
    rw [hlhs, hrhs] at h12
    exact Nat.lt_of_mul_lt_mul_left h12
  have hsum : S = ∑ z : V,
      (((if G.Adj v₁ z then 1 else 0) + (if G.Adj v₂ z then 1 else 0) +
          (if G.Adj v₃ z then 1 else 0) + (if G.Adj v₄ z then 1 else 0)) +
       ((if G.Adj x₁ z then 1 else 0) + (if G.Adj x₂ z then 1 else 0) +
          (if G.Adj x₃ z then 1 else 0) + (if G.Adj x₄ z then 1 else 0)) +
       ((if G.Adj y₁ z then 1 else 0) + (if G.Adj y₂ z then 1 else 0) +
          (if G.Adj y₃ z then 1 else 0) + (if G.Adj y₄ z then 1 else 0))) := by
    dsimp [S]
    rw [sum_four_degree_eq G v₁ v₂ v₃ v₄, sum_four_degree_eq G x₁ x₂ x₃ x₄,
        sum_four_degree_eq G y₁ y₂ y₃ y₄, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hhigh : S ≤ 4 * Fintype.card V := by
    rw [hsum]
    calc ∑ z : V, _ ≤ ∑ _z : V, 4 := Finset.sum_le_sum fun z _ =>
          card_four_bound_nat
            (adj_ind_add_le_one htf (x := z) hv1x2) (adj_ind_add_le_one htf (x := z) hv1x3)
            (adj_ind_add_le_one htf (x := z) hv1x4) (adj_ind_add_le_one htf (x := z) hv2x1)
            (adj_ind_add_le_one htf (x := z) hv2x3) (adj_ind_add_le_one htf (x := z) hv2x4)
            (adj_ind_add_le_one htf (x := z) hv3x1) (adj_ind_add_le_one htf (x := z) hv3x2)
            (adj_ind_add_le_one htf (x := z) hv3x4) (adj_ind_add_le_one htf (x := z) hv4x1)
            (adj_ind_add_le_one htf (x := z) hv4x2) (adj_ind_add_le_one htf (x := z) hv4x3)
            (adj_ind_add_le_one htf (x := z) hy1v1) (adj_ind_add_le_one htf (x := z) hy1x1)
            (adj_ind_add_le_one htf (x := z) hy2v2) (adj_ind_add_le_one htf (x := z) hy2x2)
            (adj_ind_add_le_one htf (x := z) hy3v3) (adj_ind_add_le_one htf (x := z) hy3x3)
            (adj_ind_add_le_one htf (x := z) hy4v4) (adj_ind_add_le_one htf (x := z) hy4x4)
            (adj_ind_add_le_one htf (x := z) hy1y4) (adj_ind_add_le_one htf (x := z) hy2y3)
      _ = 4 * Fintype.card V := by simp [mul_comm]
  omega

private lemma exists_common_neighbor_of_forall_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmtf : IsMaxTF G)
    (hdeg : ∀ v : V, Fintype.card V < 3 * G.degree v)
    (h3 : ∀ v₁ v₂ v₃ : V, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      ¬ G.Adj v₁ v₂ → ¬ G.Adj v₁ v₃ → ¬ G.Adj v₂ v₃ →
      ∃ x : V, G.Adj v₁ x ∧ G.Adj v₂ x ∧ G.Adj v₃ x)
    {I : Finset V} (hI : I.Nonempty) (hind : IsIndepFinset G I) :
    ∃ w : V, ∀ y ∈ I, G.Adj w y := by
  obtain ⟨hmtf_tf, hmtf_nb⟩ := hmtf
  suffices h : ∀ k : ℕ, ∀ S : Finset V, S.card = k → S.Nonempty → IsIndepFinset G S →
      ∃ w : V, ∀ y ∈ S, G.Adj w y from h I.card I rfl hI hind
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hcard hSne hSind
    by_cases hk4 : k < 4
    · rcases (show k = 1 ∨ k = 2 ∨ k = 3 by
        have hpos : 0 < k := hcard ▸ Finset.card_pos.mpr hSne
        omega) with rfl | rfl | rfl
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
        have hpos : 0 < G.degree v := by have := hdeg v; omega
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hpos
        obtain ⟨w, hw⟩ := hpos
        exact ⟨w, fun y hy => by
          rw [Finset.mem_singleton.mp hy]
          exact ((SimpleGraph.mem_neighborFinset G v w).mp hw).symm⟩
      · obtain ⟨v₁, v₂, h12, rfl⟩ := Finset.card_eq_two.mp hcard
        have hna : ¬ G.Adj v₁ v₂ := hSind v₁ (by simp) v₂ (by simp) h12
        obtain ⟨w, hw1, hw2⟩ := hmtf_nb v₁ v₂ h12 hna
        exact ⟨w, fun y hy => by
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hw1.symm
          · rw [Finset.mem_singleton.mp hy]; exact hw2.symm⟩
      · obtain ⟨v₁, v₂, v₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hcard
        have ha12 : ¬ G.Adj v₁ v₂ := hSind v₁ (by simp) v₂ (by simp) h12
        have ha13 : ¬ G.Adj v₁ v₃ := hSind v₁ (by simp) v₃ (by simp) h13
        have ha23 : ¬ G.Adj v₂ v₃ := hSind v₂ (by simp) v₃ (by simp) h23
        obtain ⟨w, hw1, hw2, hw3⟩ := h3 v₁ v₂ v₃ h12 h13 h23 ha12 ha13 ha23
        exact ⟨w, fun y hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact hw1.symm
          · exact hw2.symm
          · exact hw3.symm⟩
    · by_contra hno
      push Not at hno
      have : 3 < S.card := by omega
      obtain ⟨v₁, hv1⟩ := hSne
      let S₁ := S.erase v₁
      have hS1_card : 3 ≤ S₁.card := by dsimp [S₁]; rw [Finset.card_erase_of_mem hv1]; omega
      obtain ⟨v₂, hv2_S1⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
      let S₂ := S₁.erase v₂
      have hS2_card : 2 ≤ S₂.card := by dsimp [S₂]; rw [Finset.card_erase_of_mem hv2_S1]; omega
      obtain ⟨v₃, hv3_S2⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
      let S₃ := S₂.erase v₃
      have hS3_card : 1 ≤ S₃.card := by dsimp [S₃]; rw [Finset.card_erase_of_mem hv3_S2]; omega
      obtain ⟨v₄, hv4_S3⟩ := Finset.card_pos.mp (by omega : 0 < S₃.card)
      have hv2 : v₂ ∈ S := Finset.mem_of_mem_erase hv2_S1
      have hv3_S1 : v₃ ∈ S₁ := Finset.mem_of_mem_erase hv3_S2
      have hv3 : v₃ ∈ S := Finset.mem_of_mem_erase hv3_S1
      have hv4_S2 : v₄ ∈ S₂ := Finset.mem_of_mem_erase hv4_S3
      have hv4_S1 : v₄ ∈ S₁ := Finset.mem_of_mem_erase hv4_S2
      have hv4 : v₄ ∈ S := Finset.mem_of_mem_erase hv4_S1
      have h12 : v₁ ≠ v₂ := (Finset.ne_of_mem_erase hv2_S1).symm
      have h13 : v₁ ≠ v₃ := (Finset.ne_of_mem_erase hv3_S1).symm
      have h14 : v₁ ≠ v₄ := (Finset.ne_of_mem_erase hv4_S1).symm
      have h23 : v₂ ≠ v₃ := (Finset.ne_of_mem_erase hv3_S2).symm
      have h24 : v₂ ≠ v₄ := (Finset.ne_of_mem_erase hv4_S2).symm
      have h34 : v₃ ≠ v₄ := (Finset.ne_of_mem_erase hv4_S3).symm
      have ha12 : ¬ G.Adj v₁ v₂ := hSind v₁ hv1 v₂ hv2 h12
      have ha13 : ¬ G.Adj v₁ v₃ := hSind v₁ hv1 v₃ hv3 h13
      have ha14 : ¬ G.Adj v₁ v₄ := hSind v₁ hv1 v₄ hv4 h14
      have ha23 : ¬ G.Adj v₂ v₃ := hSind v₂ hv2 v₃ hv3 h23
      have herase : ∀ v ∈ S, ∃ x : V, (∀ y ∈ S.erase v, G.Adj x y) ∧ ¬ G.Adj x v := by
        intro v hv
        have hc : (S.erase v).card = k - 1 := by rw [Finset.card_erase_of_mem hv, hcard]
        have hne_e : (S.erase v).Nonempty := Finset.card_pos.mp (by omega)
        have hind_e : IsIndepFinset G (S.erase v) :=
          fun a ha b hb hab => hSind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
        obtain ⟨x, hx⟩ := ih (k - 1) (by omega) (S.erase v) hc hne_e hind_e
        refine ⟨x, hx, fun hxv => ?_⟩
        obtain ⟨y, hy, hnay⟩ := hno x
        by_cases hyv : y = v
        · exact hnay (hyv ▸ hxv)
        · exact hnay (hx y (Finset.mem_erase.mpr ⟨hyv, hy⟩))
      obtain ⟨x₁, hx1, hnx1⟩ := herase v₁ hv1
      obtain ⟨x₂, hx2, hnx2⟩ := herase v₂ hv2
      obtain ⟨x₃, hx3, hnx3⟩ := herase v₃ hv3
      obtain ⟨x₄, hx4, hnx4⟩ := herase v₄ hv4
      have hv1x2 : G.Adj v₁ x₂ := (hx2 v₁ (Finset.mem_erase.mpr ⟨h12, hv1⟩)).symm
      have hv1x3 : G.Adj v₁ x₃ := (hx3 v₁ (Finset.mem_erase.mpr ⟨h13, hv1⟩)).symm
      have hv1x4 : G.Adj v₁ x₄ := (hx4 v₁ (Finset.mem_erase.mpr ⟨h14, hv1⟩)).symm
      have hv2x1 : G.Adj v₂ x₁ := (hx1 v₂ (Finset.mem_erase.mpr ⟨h12.symm, hv2⟩)).symm
      have hv2x3 : G.Adj v₂ x₃ := (hx3 v₂ (Finset.mem_erase.mpr ⟨h23, hv2⟩)).symm
      have hv2x4 : G.Adj v₂ x₄ := (hx4 v₂ (Finset.mem_erase.mpr ⟨h24, hv2⟩)).symm
      have hv3x1 : G.Adj v₃ x₁ := (hx1 v₃ (Finset.mem_erase.mpr ⟨h13.symm, hv3⟩)).symm
      have hv3x2 : G.Adj v₃ x₂ := (hx2 v₃ (Finset.mem_erase.mpr ⟨h23.symm, hv3⟩)).symm
      have hv3x4 : G.Adj v₃ x₄ := (hx4 v₃ (Finset.mem_erase.mpr ⟨h34, hv3⟩)).symm
      have hv4x1 : G.Adj v₄ x₁ := (hx1 v₄ (Finset.mem_erase.mpr ⟨h14.symm, hv4⟩)).symm
      have hv4x2 : G.Adj v₄ x₂ := (hx2 v₄ (Finset.mem_erase.mpr ⟨h24.symm, hv4⟩)).symm
      have hv4x3 : G.Adj v₄ x₃ := (hx3 v₄ (Finset.mem_erase.mpr ⟨h34.symm, hv4⟩)).symm
      have hne_v1x1 : v₁ ≠ x₁ := fun h => ha12 (h ▸ hv2x1.symm)
      have hne_v2x2 : v₂ ≠ x₂ := fun h => ha12 (h ▸ hv1x2)
      have hne_v3x3 : v₃ ≠ x₃ := fun h => ha13 (h ▸ hv1x3)
      have hne_v4x4 : v₄ ≠ x₄ := fun h => ha14 (h ▸ hv1x4)
      obtain ⟨y₁, hy1v1, hy1x1⟩ := hmtf_nb v₁ x₁ hne_v1x1 (fun h => hnx1 h.symm)
      obtain ⟨y₂, hy2v2, hy2x2⟩ := hmtf_nb v₂ x₂ hne_v2x2 (fun h => hnx2 h.symm)
      have hy1_na_v4 : ¬ G.Adj y₁ v₄ := not_adj_of_cliqueFree_three hmtf_tf hy1x1 hv4x1.symm
      have hy1_na_x4 : ¬ G.Adj y₁ x₄ := not_adj_of_cliqueFree_three hmtf_tf hy1v1 hv1x4
      have hy1_ne_v4 : y₁ ≠ v₄ := fun h => ha14 (h ▸ hy1v1)
      have hy1_ne_x4 : y₁ ≠ x₄ := fun h =>
        not_adj_of_cliqueFree_three hmtf_tf hv2x1 hv2x4 (h ▸ hy1x1)
      obtain ⟨y₄, hy4v4, hy4x4, hy4y1⟩ := h3 v₄ x₄ y₁ hne_v4x4 hy1_ne_v4.symm hy1_ne_x4.symm
        (fun h => hnx4 h.symm) (fun h => hy1_na_v4 h.symm) (fun h => hy1_na_x4 h.symm)
      have hy2_na_v3 : ¬ G.Adj y₂ v₃ := not_adj_of_cliqueFree_three hmtf_tf hy2x2 hv3x2.symm
      have hy2_na_x3 : ¬ G.Adj y₂ x₃ := not_adj_of_cliqueFree_three hmtf_tf hy2v2 hv2x3
      have hy2_ne_v3 : y₂ ≠ v₃ := fun h => ha23 (h ▸ hy2v2)
      have hy2_ne_x3 : y₂ ≠ x₃ := fun h =>
        not_adj_of_cliqueFree_three hmtf_tf hv1x2 hv1x3 (h ▸ hy2x2)
      obtain ⟨y₃, hy3v3, hy3x3, hy3y2⟩ := h3 v₃ x₃ y₂ hne_v3x3 hy2_ne_v3.symm hy2_ne_x3.symm
        (fun h => hnx3 h.symm) (fun h => hy2_na_v3 h.symm) (fun h => hy2_na_x3 h.symm)
      exact card_four_contradiction hmtf_tf hdeg
        hv1x2 hv1x3 hv1x4 hv2x1 hv2x3 hv2x4 hv3x1 hv3x2 hv3x4 hv4x1 hv4x2 hv4x3
        hy1v1.symm hy1x1.symm hy2v2.symm hy2x2.symm hy3v3.symm hy3x3.symm hy4v4.symm hy4x4.symm
        hy4y1 hy3y2

private lemma three_color_of_all_nonadj_twins {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (htwins : ∀ u v : V, u ≠ v → ¬ G.Adj u v → G.neighborFinset u = G.neighborFinset v) :
    HasThreeColoring G := by
  by_cases hedge : ∃ a b : V, G.Adj a b
  · obtain ⟨a, b, hab⟩ := hedge
    have hnb : ∀ z, ¬ G.Adj a z → G.Adj b z := fun z hza => by
      by_cases heq : z = a
      · exact heq ▸ hab.symm
      · have hb : b ∈ G.neighborFinset z :=
          (htwins z a heq (fun h => hza h.symm)) ▸ (SimpleGraph.mem_neighborFinset G a b).mpr hab
        exact ((SimpleGraph.mem_neighborFinset G z b).mp hb).symm
    refine ⟨fun z => if G.Adj a z then 0 else 1, fun {z₁ z₂} hz => ?_⟩
    dsimp only
    split_ifs with h1 h2 h2
    · exact (not_adj_of_cliqueFree_three htf h1 h2 hz).elim
    · decide
    · decide
    · exact (not_adj_of_cliqueFree_three htf (hnb z₁ h1) (hnb z₂ h2) hz).elim
  · push Not at hedge
    exact ⟨fun _ => 0, fun {z₁ z₂} hz => (hedge z₁ z₂ hz).elim⟩

private lemma neighborFinset_eq_of_subset_of_pach {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (hpach : ∀ I : Finset V, I.Nonempty → IsIndepFinset G I → ∃ w : V, ∀ y ∈ I, G.Adj w y)
    {a b : V} (hsub : G.neighborFinset a ⊆ G.neighborFinset b) :
    G.neighborFinset a = G.neighborFinset b := by
  apply Finset.Subset.antisymm hsub
  intro y hy
  by_contra hya
  have hyb : G.Adj b y := (SimpleGraph.mem_neighborFinset G b y).mp hy
  have hnay : ¬ G.Adj a y := fun h => hya ((SimpleGraph.mem_neighborFinset G a y).mpr h)
  have hind_ay : IsIndepFinset G {a, y} := by
    intro s hs t ht hst
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact (hst rfl).elim
    · exact hnay
    · exact fun h => hnay h.symm
    · exact (hst rfl).elim
  obtain ⟨w, hw⟩ := hpach {a, y} (by simp) hind_ay
  have hwa : G.Adj a w := (hw a (by simp)).symm
  have hwy : G.Adj w y := hw y (by simp)
  have hwb : G.Adj b w := (SimpleGraph.mem_neighborFinset G b w).mp
    (hsub ((SimpleGraph.mem_neighborFinset G a w).mpr hwa))
  exact not_adj_of_cliqueFree_three htf hwb hyb hwy

private lemma pach_three_coloring {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (hpach : ∀ I : Finset V, I.Nonempty → IsIndepFinset G I → ∃ w : V, ∀ y ∈ I, G.Adj w y) :
    HasThreeColoring G := by
  by_cases htwins : ∀ u v : V, u ≠ v → ¬ G.Adj u v → G.neighborFinset u = G.neighborFinset v
  · exact three_color_of_all_nonadj_twins htf htwins
  · push Not at htwins
    let P : Finset (V × V) := Finset.univ.filter fun p =>
      p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ G.neighborFinset p.1 ≠ G.neighborFinset p.2
    have hPne : P.Nonempty := by
      obtain ⟨u, v, huv, hna, hneq⟩ := htwins
      exact ⟨(u, v), by simp [P, huv, hna, hneq]⟩
    obtain ⟨⟨u, v⟩, huv_mem, huv_max⟩ :=
      Finset.exists_max_image P (fun p => (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card) hPne
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at huv_mem
    obtain ⟨huv_ne, huv_na, huv_nb⟩ := huv_mem
    have hsub_eq : ∀ a b : V, G.neighborFinset a ⊆ G.neighborFinset b →
        G.neighborFinset a = G.neighborFinset b :=
      fun _ _ hsub => neighborFinset_eq_of_subset_of_pach htf hpach hsub
    have hA_ne : (G.neighborFinset u \ G.neighborFinset v).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact huv_nb (hsub_eq u v h)
    have hB_ne : (G.neighborFinset v \ G.neighborFinset u).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact huv_nb (hsub_eq v u h).symm
    have hAB : ∀ x ∈ G.neighborFinset u \ G.neighborFinset v,
        ∀ y ∈ G.neighborFinset v \ G.neighborFinset u, G.Adj x y := by
      intro x hx y hy
      by_contra hxy
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hx hy
      let I : Finset V := insert x (insert y (G.neighborFinset u ∩ G.neighborFinset v))
      have hI_ind : IsIndepFinset G I := by
        intro s hs t ht hst
        simp only [I, Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hs ht
        rcases hs with rfl | rfl | ⟨hsu, hsv⟩ <;> rcases ht with rfl | rfl | ⟨htu, htv⟩
        · exact (hst rfl).elim
        · exact hxy
        · exact not_adj_of_cliqueFree_three htf hx.1 htu
        · exact fun h => hxy h.symm
        · exact (hst rfl).elim
        · exact not_adj_of_cliqueFree_three htf hy.1 htv
        · exact not_adj_of_cliqueFree_three htf hsu hx.1
        · exact not_adj_of_cliqueFree_three htf hsv hy.1
        · exact not_adj_of_cliqueFree_three htf hsu htu
      obtain ⟨w, hw⟩ := hpach I (Finset.insert_nonempty x _) hI_ind
      have hwx : G.Adj w x := hw x (Finset.mem_insert_self x _)
      have hwy : G.Adj w y := hw y (Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
      have huw_na : ¬ G.Adj u w := not_adj_of_cliqueFree_three htf hx.1.symm hwx.symm
      have huw_ne : u ≠ w := fun h => hy.2 (h ▸ hwy)
      have huw_nb : G.neighborFinset u ≠ G.neighborFinset w := fun h =>
        hy.2 ((SimpleGraph.mem_neighborFinset G u y).mp
          (h ▸ (SimpleGraph.mem_neighborFinset G w y).mpr hwy))
      have huw_P : (u, w) ∈ P := by simp [P, huw_ne, huw_na, huw_nb]
      have hle := huv_max (u, w) huw_P
      have hsub_uw : insert x (G.neighborFinset u ∩ G.neighborFinset v) ⊆
          G.neighborFinset u ∩ G.neighborFinset w := by
        intro t ht
        rcases Finset.mem_insert.mp ht with htx | ht
        · rw [htx]
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u x).mpr hx.1,
            (SimpleGraph.mem_neighborFinset G w x).mpr hwx⟩
        · have htu : t ∈ G.neighborFinset u := (Finset.mem_inter.mp ht).1
          have htw : G.Adj w t := hw t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))
          exact Finset.mem_inter.mpr ⟨htu, (SimpleGraph.mem_neighborFinset G w t).mpr htw⟩
      have hx_not : x ∉ G.neighborFinset u ∩ G.neighborFinset v := fun h =>
        hx.2 ((SimpleGraph.mem_neighborFinset G v x).mp (Finset.mem_inter.mp h).2)
      have hlt : (G.neighborFinset u ∩ G.neighborFinset v).card <
          (G.neighborFinset u ∩ G.neighborFinset w).card := by
        calc (G.neighborFinset u ∩ G.neighborFinset v).card
            < (insert x (G.neighborFinset u ∩ G.neighborFinset v)).card := by
                rw [Finset.card_insert_of_notMem hx_not]; omega
          _ ≤ (G.neighborFinset u ∩ G.neighborFinset w).card := Finset.card_le_card hsub_uw
      dsimp only at hle
      omega
    obtain ⟨x, hx⟩ := hA_ne
    obtain ⟨y, hy⟩ := hB_ne
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hx hy
    have hrem : ∀ z : V, ¬ G.Adj x z → ¬ G.Adj y z → G.Adj u z := by
      intro z hxz hyz
      by_contra huz
      have hvz : ¬ G.Adj v z := fun h =>
        hxz (hAB x (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G u x).mpr hx.1,
          fun h2 => hx.2 ((SimpleGraph.mem_neighborFinset G v x).mp h2)⟩)
          z (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G v z).mpr h,
          fun h2 => huz ((SimpleGraph.mem_neighborFinset G u z).mp h2)⟩))
      have hind1 : IsIndepFinset G {u, y, z} := by
        intro s hs t ht hst
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
        rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
        all_goals first
          | exact (hst rfl).elim | exact hy.2 | exact fun h => hy.2 h.symm
          | exact huz | exact fun h => huz h.symm | exact hyz | exact fun h => hyz h.symm
      obtain ⟨w₁, hw1⟩ := hpach {u, y, z} (by simp) hind1
      have hw1u : G.Adj u w₁ := (hw1 u (by simp)).symm
      have hw1y : G.Adj w₁ y := hw1 y (by simp)
      have hw1z : G.Adj w₁ z := hw1 z (by simp)
      have hw1v : ¬ G.Adj v w₁ := not_adj_of_cliqueFree_three htf hy.1.symm hw1y.symm
      have hind2 : IsIndepFinset G {v, x, z} := by
        intro s hs t ht hst
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
        rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
        all_goals first
          | exact (hst rfl).elim | exact hx.2 | exact fun h => hx.2 h.symm
          | exact hvz | exact fun h => hvz h.symm | exact hxz | exact fun h => hxz h.symm
      obtain ⟨w₂, hw2⟩ := hpach {v, x, z} (by simp) hind2
      have hw2v : G.Adj v w₂ := (hw2 v (by simp)).symm
      have hw2x : G.Adj w₂ x := hw2 x (by simp)
      have hw2z : G.Adj w₂ z := hw2 z (by simp)
      have hw2u : ¬ G.Adj u w₂ := not_adj_of_cliqueFree_three htf hx.1.symm hw2x.symm
      have hw12 : G.Adj w₁ w₂ :=
        hAB w₁ (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G u w₁).mpr hw1u,
          fun h => hw1v ((SimpleGraph.mem_neighborFinset G v w₁).mp h)⟩)
          w₂ (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G v w₂).mpr hw2v,
          fun h => hw2u ((SimpleGraph.mem_neighborFinset G u w₂).mp h)⟩)
      exact not_adj_of_cliqueFree_three htf hw1z.symm hw2z.symm hw12
    refine ⟨fun z => if G.Adj x z then 0 else if G.Adj y z then 1 else 2, ?_⟩
    intro z₁ z₂ hz
    by_cases hx1 : G.Adj x z₁ <;> by_cases hx2 : G.Adj x z₂ <;>
      by_cases hy1 : G.Adj y z₁ <;> by_cases hy2 : G.Adj y z₂ <;>
      simp only [hx1, hx2, hy1, hy2, ite_true, ite_false]
    all_goals first
      | decide
      | exact (not_adj_of_cliqueFree_three htf hx1 hx2 hz).elim
      | exact (not_adj_of_cliqueFree_three htf hy1 hy2 hz).elim
      | exact (not_adj_of_cliqueFree_three htf (hrem z₁ hx1 hy1) (hrem z₂ hx2 hy2) hz).elim

private lemma jin_three_coloring_of_isMaxTF {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmtf : IsMaxTF G)
    (hdeg : ∀ v : V, 10 * Fintype.card V < 29 * G.degree v) : HasThreeColoring G := by
  have hdeg3 : ∀ v : V, Fintype.card V < 3 * G.degree v := fun v => by
    have := hdeg v; omega
  have h3 : ∀ v₁ v₂ v₃ : V, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      ¬ G.Adj v₁ v₂ → ¬ G.Adj v₁ v₃ → ¬ G.Adj v₂ v₃ →
      ∃ x : V, G.Adj v₁ x ∧ G.Adj v₂ x ∧ G.Adj v₃ x := by
    intro v₁ v₂ v₃ h12 h13 h23 ha12 ha13 ha23
    by_contra hno
    exact no_common_neighbor_three_contradiction hmtf hdeg hdeg3
      h12 h13 h23 ha12 ha13 ha23 (fun x hx => hno ⟨x, hx⟩)
  exact pach_three_coloring hmtf.1 fun I hI hind =>
    exists_common_neighbor_of_forall_three hmtf hdeg3 h3 hI hind

/-! ### 3. Andrasfai Graphs, Chen-Jin-Koh Theorem, and Retraction Descent -/

private def AndrasfaiAdj (d : ℕ) (u v : Fin (3 * d - 1)) : Prop :=
  d ≤ max u.val v.val - min u.val v.val ∧ max u.val v.val - min u.val v.val ≤ 2 * d - 1

private lemma andrasfaiAdj_symm {d : ℕ} {u v : Fin (3 * d - 1)}
    (h : AndrasfaiAdj d u v) : AndrasfaiAdj d v u := by
  unfold AndrasfaiAdj at h ⊢
  simpa only [max_comm, min_comm] using h

private lemma andrasfaiAdj_iff_mod {d : ℕ} {u v : Fin (3 * d - 1)} :
    AndrasfaiAdj d u v ↔
      d ≤ (v.val + (3 * d - 1) - u.val) % (3 * d - 1) ∧
        (v.val + (3 * d - 1) - u.val) % (3 * d - 1) ≤ 2 * d - 1 := by
  have hu := u.isLt
  have hv := v.isLt
  have hmod :
      (v.val + (3 * d - 1) - u.val) % (3 * d - 1) =
        if u.val ≤ v.val then v.val - u.val else 3 * d - 1 - (u.val - v.val) := by
    split_ifs with h
    · have h1 : v.val + (3 * d - 1) - u.val = (v.val - u.val) + (3 * d - 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have h1 : v.val + (3 * d - 1) - u.val = 3 * d - 1 - (u.val - v.val) := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
  unfold AndrasfaiAdj
  rw [hmod]
  split_ifs with h <;> omega

private lemma andrasfai_no_triangle {d : ℕ} {a b c : Fin (3 * d - 1)}
    (h1 : AndrasfaiAdj d a b) (h2 : AndrasfaiAdj d a c) (h3 : AndrasfaiAdj d b c) : False := by
  unfold AndrasfaiAdj at h1 h2 h3
  omega

private def cyclicDir {V : Type*} (G : SimpleGraph V) (c : V → Fin 3) (u v : V) : Prop :=
  G.Adj u v ∧ c v = c u + 1

private lemma cyclicDir_or_of_adj {V : Type*} {G : SimpleGraph V} {c : V → Fin 3}
    (hc : ∀ {u v : V}, G.Adj u v → c u ≠ c v) {u v : V} (h : G.Adj u v) :
    cyclicDir G c u v ∨ cyclicDir G c v u := by
  have hfin : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
  rcases hfin (c u) (c v) (hc h) with h1 | h1
  · exact Or.inl ⟨h, h1⟩
  · exact Or.inr ⟨h.symm, h1⟩

private lemma no_periodic_cyclicDir {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) {c : Fin 23 → Fin 3} (hc : ∀ {u v}, G.Adj u v → c u ≠ c v)
    (hdeg : ∀ v : Fin 23, 23 < 3 * G.degree v)
    {k : ℕ} (hk : 0 < k) {L : ℕ → Fin 23}
    (hper : ∀ n, L (n + k) = L n) (hstep : ∀ n, cyclicDir G c (L n) (L (n + 1))) : False := by
  have hcol : ∀ t : ℕ, (c (L t)).val = ((c (L 0)).val + t) % 3 := by
    intro t
    induction t with
    | zero => simp [Nat.mod_eq_of_lt (c (L 0)).isLt]
    | succ t ih =>
      have hs := congrArg Fin.val (hstep t).2
      have h1 : (c (L (t + 1))).val = ((c (L t)).val + 1) % 3 := hs
      rw [h1, ih, Nat.mod_add_mod, Nat.add_assoc]
  have hcol_k := hcol k
  have hLk : L k = L 0 := by simpa using hper 0
  rw [hLk] at hcol_k
  have hdiv3 : k % 3 = 0 := by
    have := (c (L 0)).isLt
    omega
  let m := k / 3
  have hkm : k = 3 * m := by omega
  have hm_pos : 0 < m := by omega
  have hper_f : ∀ (f : Fin 23 → ℕ) (a : ℕ),
      (∑ t ∈ Finset.range k, f (L (a + t))) = ∑ i : Fin k, f (L i.val) := by
    intro f a
    have hbij : (∑ t ∈ Finset.range k, f (L (a + t))) =
        ∑ i : Fin k, f (L ((a + i.val) % k)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdiv_eq : a + i.val = (a + i.val) % k + k * ((a + i.val) / k) := by
        have := Nat.div_add_mod (a + i.val) k
        omega
      have hiter : ∀ q n : ℕ, L (n + k * q) = L n := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          intro n
          rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
      conv_lhs => rw [hdiv_eq, hiter]
    rw [hbij]
    let e_shift : Fin k ≃ Fin k :=
      { toFun := fun i => ⟨(a + i.val) % k, Nat.mod_lt _ hk⟩
        invFun := fun j => ⟨(j.val + k - a % k) % k, Nat.mod_lt _ hk⟩
        left_inv := fun i => by
          ext; dsimp only
          have hi := i.isLt
          have ha_lt : a % k < k := Nat.mod_lt a hk
          have h1 : (a + i.val) % k + k - a % k = (a + i.val) % k + (k - a % k) := by omega
          have h2 : a + i.val + (k - a % k) = i.val + (k * (a / k) + k) := by
            have := Nat.div_add_mod a k
            omega
          rw [← Nat.mul_succ k (a / k)] at h2
          rw [h1, Nat.mod_add_mod, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
        right_inv := fun j => by
          ext; dsimp only
          have hj := j.isLt
          have ha_lt : a % k < k := Nat.mod_lt a hk
          have h2 : a + (j.val + k - a % k) = j.val + (k * (a / k) + k) := by
            have := Nat.div_add_mod a k
            omega
          rw [← Nat.mul_succ k (a / k)] at h2
          rw [Nat.add_mod_mod, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj] }
    exact Equiv.sum_comp e_shift (fun j : Fin k => f (L j.val))
  have hv_le : ∀ v : Fin 23, (∑ i : Fin k, if G.Adj v (L i.val) then 1 else 0) ≤ m := by
    intro v
    let a := (3 + (c v).val - (c (L 0)).val) % 3
    rw [← hper_f (fun x => if G.Adj v x then 1 else 0) a, hkm]
    have hsplit : ∀ r : ℕ,
        (∑ t ∈ Finset.range (3 * r), if G.Adj v (L (a + t)) then 1 else 0) ≤ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.mul_succ, Finset.sum_range_add]
        have hblock : (∑ x ∈ Finset.range 3, if G.Adj v (L (a + (3 * r + x))) then 1 else 0) ≤ 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          have h0 : ¬ G.Adj v (L (a + (3 * r + 0))) := by
            intro hadj
            have hcv := hcol (a + (3 * r + 0))
            have heq_val : (c (L (a + (3 * r + 0)))).val = (c v).val := by
              rw [hcv]
              have hc0 := (c (L 0)).isLt
              have hcv_lt := (c v).isLt
              dsimp [a]
              omega
            exact hc hadj (Fin.ext heq_val.symm)
          have h12_adj : G.Adj (L (a + (3 * r + 1))) (L (a + (3 * r + 2))) := by
            have hs := (hstep (a + 3 * r + 1)).1
            simpa [Nat.add_assoc] using hs
          have h12 := adj_ind_add_le_one htf (x := v) h12_adj
          have h12' : (if G.Adj v (L (a + (3 * r + 1))) then 1 else 0) +
              (if G.Adj v (L (a + (3 * r + 2))) then 1 else 0) ≤ 1 := by
            simpa only [G.adj_comm] using h12
          simp only [h0, ite_false, zero_add]
          exact h12'
        omega
    exact hsplit m
  have hupper : ∑ i : Fin k, G.degree (L i.val) ≤ 23 * m := by
    calc ∑ i : Fin k, G.degree (L i.val)
        = ∑ i : Fin k, ∑ v : Fin 23, if G.Adj (L i.val) v then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => degree_eq_sum_ind G _
      _ = ∑ v : Fin 23, ∑ i : Fin k, if G.Adj v (L i.val) then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
          simp only [G.adj_comm]
      _ ≤ ∑ _v : Fin 23, m := Finset.sum_le_sum fun v _ => hv_le v
      _ = 23 * m := by simp
  have hlower : 3 * (23 * m) < 3 * ∑ i : Fin k, G.degree (L i.val) := by
    calc 3 * (23 * m) = (3 * m) * 23 := by ring
      _ = k * 23 := by rw [← hkm]
      _ = ∑ _i : Fin k, 23 := by simp
      _ < ∑ i : Fin k, (3 * G.degree (L i.val)) := by
          refine Finset.sum_lt_sum (fun i _ => le_of_lt (hdeg (L i.val))) ?_
          exact ⟨⟨0, hk⟩, Finset.mem_univ _, hdeg (L 0)⟩
      _ = 3 * ∑ i : Fin k, G.degree (L i.val) := by rw [Finset.mul_sum]
  omega

private lemma no_walk_len_23 {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) {c : Fin 23 → Fin 3} (hc : ∀ {u v}, G.Adj u v → c u ≠ c v)
    (hdeg : ∀ v : Fin 23, 23 < 3 * G.degree v)
    (W : ℕ → Fin 23) (hW : ∀ t < 23, cyclicDir G c (W t) (W (t + 1))) : False := by
  have hlt : Fintype.card (Fin 23) < Fintype.card (Fin 24) := by simp
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 24 => W i.val) hlt
  have hcycle : ∀ (a b : Fin 24), a.val < b.val → W a.val = W b.val → False := by
    intro a b hab heq
    let k := b.val - a.val
    have hk : 0 < k := by omega
    let L : ℕ → Fin 23 := fun n => W (a.val + n % k)
    refine no_periodic_cyclicDir htf hc hdeg hk (L := L)
      (fun n => by dsimp [L]; rw [Nat.add_mod_right]) (fun n => ?_)
    dsimp [L]
    have hmod_lt : n % k < k := Nat.mod_lt n hk
    by_cases hs : n % k + 1 < k
    · have hm : (n + 1) % k = n % k + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hs]
      rw [hm, ← Nat.add_assoc]
      exact hW (a.val + n % k) (by have := b.isLt; omega)
    · have hkeq : n % k + 1 = k := by omega
      have hm : (n + 1) % k = 0 := by
        rw [← Nat.mod_add_mod, hkeq, Nat.mod_self]
      rw [hm, Nat.add_zero]
      have hstep := hW (a.val + n % k) (by have := b.isLt; omega)
      have hidx : a.val + n % k + 1 = b.val := by omega
      rwa [hidx, ← heq] at hstep
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with h | h
  · exact hcycle i j h hij_eq
  · exact hcycle j i h hij_eq.symm

private def HasWalkScore (G : SimpleGraph (Fin 23)) (c : Fin 23 → Fin 3)
    (v : Fin 23) (s : ℕ) : Prop :=
  ∃ (n : ℕ) (W : ℕ → Fin 23), n < 23 ∧ W n = v ∧
    (∀ t < n, cyclicDir G c (W t) (W (t + 1))) ∧
    (∑ t ∈ Finset.range n, if c (W (t + 1)) = 0 then 1 else 0) = s

private lemma chen_jin_koh_fin23 {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (hcol : HasThreeColoring G)
    (hdeg : ∀ v : Fin 23, 23 < 3 * G.degree v) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ φ : Fin 23 → Fin (3 * d - 1),
      ∀ u v : Fin 23, G.Adj u v → AndrasfaiAdj d (φ u) (φ v) := by
  classical
  obtain ⟨c, hc⟩ := hcol
  have hscore_lt : ∀ v s, HasWalkScore G c v s → s < 23 := by
    rintro v s ⟨n, W, hn, -, -, rfl⟩
    have hle : (∑ t ∈ Finset.range n, if c (W (t + 1)) = 0 then 1 else 0) ≤ n := by
      calc (∑ t ∈ Finset.range n, if c (W (t + 1)) = 0 then 1 else 0)
          ≤ ∑ _t ∈ Finset.range n, 1 := Finset.sum_le_sum fun t _ => by split_ifs <;> omega
        _ = n := by simp
    omega
  let S : Fin 23 → Finset ℕ := fun v => (Finset.range 23).filter (HasWalkScore G c v)
  have h0_mem : ∀ v : Fin 23, 0 ∈ S v := by
    intro v
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by decide, 0, fun _ => v, by decide, rfl, fun t ht => by omega, by simp⟩
  let w : Fin 23 → ℕ := fun v => (S v).max' ⟨0, h0_mem v⟩
  have hw_mem : ∀ v : Fin 23, HasWalkScore G c v (w v) := fun v =>
    (Finset.mem_filter.mp ((S v).max'_mem ⟨0, h0_mem v⟩)).2
  have hw_step : ∀ {u v : Fin 23}, cyclicDir G c u v →
      w u + (if c v = 0 then 1 else 0) ≤ w v := by
    intro u v huv
    obtain ⟨n, W, hn, hWn, hWstep, hWsum⟩ := hw_mem u
    let W' : ℕ → Fin 23 := fun t => if t ≤ n then W t else v
    have hW'step : ∀ t < n + 1, cyclicDir G c (W' t) (W' (t + 1)) := by
      intro t ht
      by_cases htn : t < n
      · have h1 : t ≤ n := by omega
        have h2 : t + 1 ≤ n := by omega
        simp only [W', h1, h2, ite_true]
        exact hWstep t htn
      · have hteq : t = n := by omega
        rw [hteq]
        have h1 : n ≤ n := le_rfl
        have h2 : ¬ (n + 1 ≤ n) := by omega
        simp only [W', h1, h2, ite_true, ite_false, hWn]
        exact huv
    have hn1_lt : n + 1 < 23 := by
      by_contra hge
      exact no_walk_len_23 htf hc hdeg W' (fun t ht => hW'step t (by omega))
    have hW'sum : (∑ t ∈ Finset.range (n + 1), if c (W' (t + 1)) = 0 then 1 else 0) =
        w u + (if c v = 0 then 1 else 0) := by
      rw [Finset.sum_range_succ]
      have hprefix : (∑ t ∈ Finset.range n, if c (W' (t + 1)) = 0 then 1 else 0) = w u := by
        rw [← hWsum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hle : t + 1 ≤ n := by rw [Finset.mem_range] at ht; omega
        simp only [W', hle, ite_true]
      have hlast : W' (n + 1) = v := by
        have h2 : ¬ (n + 1 ≤ n) := by omega
        simp only [W', h2, ite_false]
      rw [hprefix, hlast]
    have hnew : HasWalkScore G c v (w u + (if c v = 0 then 1 else 0)) :=
      ⟨n + 1, W', hn1_lt, by simp [W'], hW'step, hW'sum⟩
    have hmem : w u + (if c v = 0 then 1 else 0) ∈ S v :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hscore_lt v _ hnew), hnew⟩
    exact Finset.le_max' (S v) _ hmem
  let M : ℕ := Finset.univ.sup w
  have hw_le : ∀ v : Fin 23, w v ≤ M := fun v => Finset.le_sup (Finset.mem_univ v)
  let d : ℕ := M + 2
  have hbound : ∀ v : Fin 23, (c v).val * d + w v < 3 * d - 1 := fun v => by
    have hcv : (c v).val ≤ 2 := Nat.le_of_lt_succ (c v).isLt
    have hmul : (c v).val * d ≤ 2 * d := Nat.mul_le_mul_right d hcv
    have hvw : w v ≤ M := hw_le v
    omega
  refine ⟨d, by omega, fun v => ⟨(c v).val * d + w v, hbound v⟩, fun u v huv => ?_⟩
  suffices ∀ x y : Fin 23, cyclicDir G c x y →
      AndrasfaiAdj d ⟨(c x).val * d + w x, hbound x⟩ ⟨(c y).val * d + w y, hbound y⟩ by
    rcases cyclicDir_or_of_adj hc huv with h | h
    · exact this u v h
    · exact andrasfaiAdj_symm (this v u h)
  intro x y hxy
  unfold AndrasfaiAdj
  dsimp only
  have hstep := hw_step hxy
  have hwx := hw_le x
  have hwy := hw_le y
  have hcy := hxy.2
  have hcases : c x = 0 ∨ c x = 1 ∨ c x = 2 :=
    (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) (c x)
  rcases hcases with hcx | hcx | hcx
  · have hcy' : c y = 1 := by simp [hcy, hcx]
    simp only [hcx, hcy', Fin.val_zero, Fin.val_one, zero_mul, one_mul, zero_add] at hstep ⊢
    have hne0 : (1 : Fin 3) ≠ 0 := by decide
    simp only [hne0, ite_false, add_zero] at hstep
    omega
  · have hcy' : c y = 2 := by simp [hcy, hcx]
    simp only [hcx, hcy', Fin.val_one, Fin.val_two, one_mul] at hstep ⊢
    have hne0 : (2 : Fin 3) ≠ 0 := by decide
    simp only [hne0, ite_false, add_zero] at hstep
    omega
  · have hcy' : c y = 0 := by simp [hcy, hcx]
    simp only [hcx, hcy', Fin.val_two, Fin.val_zero, zero_mul, zero_add, ite_true] at hstep ⊢
    omega

/-! ### 4. Shift Automorphism and Retraction of Andrasfai Graphs -/

private lemma mod_add_cancel {n x y r : ℕ} (hx : x < n) (hy : y < n) (hr : r < n)
    (h : (x + r) % n = (y + r) % n) : x = y := by
  have hmod : ∀ z : ℕ, z < n → (z + r) % n = if z + r < n then z + r else z + r - n := by
    intro z hz
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub : z + r = (z + r - n) + n := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod x hx, hmod y hy] at h
  split_ifs at h <;> omega

private lemma mod_sub_add_mod {n k a b : ℕ} (ha : a < n) :
    ((b + k) % n + n - (a + k) % n) % n = (b + n - a) % n := by
  have hn : 0 < n := Nat.zero_lt_of_lt ha
  have hr : (a + k) % n < n := Nat.mod_lt _ hn
  refine mod_add_cancel (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hr ?_
  have h1 : (((b + k) % n + n - (a + k) % n) % n + (a + k) % n) % n = (b + k) % n := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_mod]
  have h2 : ((b + n - a) % n + (a + k) % n) % n = (b + k) % n := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
    have heq : b + n - a + (a + k) = b + k + n := by omega
    rw [heq, Nat.add_mod_right]
  rw [h1, h2]

private def andrasfaiShift (d s : ℕ) (v : Fin (3 * d - 1)) : Fin (3 * d - 1) :=
  ⟨(v.val + s) % (3 * d - 1), Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)⟩

private lemma andrasfaiShift_adj {d : ℕ} (s : ℕ) {u v : Fin (3 * d - 1)}
    (h : AndrasfaiAdj d u v) : AndrasfaiAdj d (andrasfaiShift d s u) (andrasfaiShift d s v) := by
  rw [andrasfaiAdj_iff_mod] at h ⊢
  dsimp [andrasfaiShift]
  rwa [mod_sub_add_mod u.isLt]

private def andrasfaiRetractVal (d i : ℕ) : ℕ :=
  i - (if d - 1 ≤ i then 1 else 0) - (if 2 * d - 1 ≤ i then 1 else 0)

private lemma andrasfaiRetract_lt {d i : ℕ} (hd : 2 ≤ d) (hi : i ≤ 3 * d - 3) :
    andrasfaiRetractVal d i < 3 * (d - 1) - 1 := by
  unfold andrasfaiRetractVal
  split_ifs <;> omega

private lemma andrasfaiRetract_diff {d a b : ℕ} (hd : 2 ≤ d) (hab : a ≤ b)
    (hb : b ≤ 3 * d - 3) (hlo : d ≤ b - a) (hhi : b - a ≤ 2 * d - 1) :
    andrasfaiRetractVal d a ≤ andrasfaiRetractVal d b ∧
      d - 1 ≤ andrasfaiRetractVal d b - andrasfaiRetractVal d a ∧
      andrasfaiRetractVal d b - andrasfaiRetractVal d a ≤ 2 * (d - 1) - 1 := by
  unfold andrasfaiRetractVal
  split_ifs <;> omega

private lemma andrasfaiRetract_adj {d : ℕ} (hd : 2 ≤ d)
    {u v : Fin (3 * d - 1)} (hu : u.val ≤ 3 * d - 3) (hv : v.val ≤ 3 * d - 3)
    (hadj : AndrasfaiAdj d u v) :
    AndrasfaiAdj (d - 1)
      ⟨andrasfaiRetractVal d u.val, andrasfaiRetract_lt hd hu⟩
      ⟨andrasfaiRetractVal d v.val, andrasfaiRetract_lt hd hv⟩ := by
  rcases le_total u.val v.val with huv | hvu
  · unfold AndrasfaiAdj at hadj ⊢
    dsimp only
    rw [max_eq_right huv, min_eq_left huv] at hadj
    obtain ⟨hle, h1, h2⟩ := andrasfaiRetract_diff hd huv hv hadj.1 hadj.2
    rw [max_eq_right hle, min_eq_left hle]
    exact ⟨h1, h2⟩
  · have hadj' := andrasfaiAdj_symm hadj
    unfold AndrasfaiAdj at hadj' ⊢
    dsimp only
    rw [max_eq_right hvu, min_eq_left hvu] at hadj'
    obtain ⟨hle, h1, h2⟩ := andrasfaiRetract_diff hd hvu hu hadj'.1 hadj'.2
    rw [max_eq_left hle, min_eq_right hle]
    exact ⟨h1, h2⟩

private lemma descend_if_not_surjective {G : SimpleGraph (Fin 23)} {d : ℕ} (hd : 2 ≤ d)
    (φ : Fin 23 → Fin (3 * d - 1)) (hφ : ∀ x y, G.Adj x y → AndrasfaiAdj d (φ x) (φ y))
    (hnsurj : ¬ Function.Surjective φ) :
    ∃ ψ : Fin 23 → Fin (3 * (d - 1) - 1),
      ∀ x y, G.Adj x y → AndrasfaiAdj (d - 1) (ψ x) (ψ y) := by
  unfold Function.Surjective at hnsurj
  push Not at hnsurj
  obtain ⟨z, hz⟩ := hnsurj
  let m := 3 * d - 1
  let s := (3 * d - 2) + m - z.val
  let φ' : Fin 23 → Fin (3 * d - 1) := fun x => andrasfaiShift d s (φ x)
  have hφ'_le : ∀ x : Fin 23, (φ' x).val ≤ 3 * d - 3 := by
    intro x
    have hlt := (φ' x).isLt
    suffices (φ' x).val ≠ 3 * d - 2 by omega
    intro heq
    apply hz x
    ext
    have hzx := z.isLt
    have hφx := (φ x).isLt
    have hz_shift : (z.val + s) % m = 3 * d - 2 := by
      have h1 : z.val + s = (3 * d - 2) + m := by dsimp [s, m]; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp [m]; omega)]
    have h_eq_mod : ((φ x).val + s) % m = (z.val + s) % m := by
      change ((φ x).val + s) % m = 3 * d - 2 at heq
      rw [heq, hz_shift]
    exact mod_add_cancel hφx hzx (Nat.mod_lt s (by omega)) (by
      rw [Nat.add_mod_mod, Nat.add_mod_mod]
      exact h_eq_mod)
  refine ⟨fun x => ⟨andrasfaiRetractVal d (φ' x).val, andrasfaiRetract_lt hd (hφ'_le x)⟩, ?_⟩
  intro x y hxy
  exact andrasfaiRetract_adj hd (hφ'_le x) (hφ'_le y) (andrasfaiShift_adj s (hφ x y hxy))

private lemma add_edge_cliqueFree_three {V : Type*} {K : SimpleGraph V}
    (htf : K.CliqueFree 3) {u₀ v₀ : V}
    (hno : ∀ w : V, ¬ (K.Adj u₀ w ∧ K.Adj v₀ w))
    {H : SimpleGraph V}
    (hH : ∀ a b, H.Adj a b ↔ K.Adj a b ∨ (a = u₀ ∧ b = v₀) ∨ (a = v₀ ∧ b = u₀)) :
    H.CliqueFree 3 := by
  classical
  intro s hs
  rw [isNClique_iff, Finset.card_eq_three] at hs
  obtain ⟨hcl, a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩ := hs
  have hab := (hH a b).mp (hcl (by simp) (by simp) hab_ne)
  have hac := (hH a c).mp (hcl (by simp) (by simp) hac_ne)
  have hbc := (hH b c).mp (hcl (by simp) (by simp) hbc_ne)
  rcases hab with habK | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hac with hacK | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hbc with hbcK | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_adj_of_cliqueFree_three htf habK hacK hbcK
      · exact hno a ⟨habK.symm, hacK.symm⟩
      · exact hno a ⟨hacK.symm, habK.symm⟩
    · rcases hbc with hbcK | ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hno b ⟨habK, hbcK.symm⟩
      · exact hab_ne h1.symm
      · exact hbc_ne h2
    · rcases hbc with hbcK | ⟨h2, _⟩ | ⟨h1, _⟩
      · exact hno b ⟨hbcK.symm, habK⟩
      · exact hbc_ne h2
      · exact hab_ne h1.symm
  · have hacK : K.Adj a c := by
      rcases hac with h | ⟨_, rfl⟩ | ⟨h1, rfl⟩
      · exact h
      · exact (hbc_ne rfl).elim
      · exact (hab_ne h1).elim
    have hbcK : K.Adj b c := by
      rcases hbc with h | ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact h
      · exact (hab_ne h1.symm).elim
      · exact (hac_ne rfl).elim
    exact hno c ⟨hacK, hbcK⟩
  · have hacK : K.Adj a c := by
      rcases hac with h | ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact h
      · exact (hab_ne h1).elim
      · exact (hbc_ne rfl).elim
    have hbcK : K.Adj b c := by
      rcases hbc with h | ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact h
      · exact (hac_ne rfl).elim
      · exact (hab_ne h1.symm).elim
    exact hno c ⟨hbcK, hacK⟩

private lemma fin2_andrasfai1_to_fin5 :
    ∀ a b : Fin 2, AndrasfaiAdj 1 a b →
      (⟨a.val, by omega⟩ : Fin 5) + 1 = ⟨b.val, by omega⟩ ∨
      (⟨b.val, by omega⟩ : Fin 5) + 1 = ⟨a.val, by omega⟩ := by
  intro a b h
  unfold AndrasfaiAdj at h
  fin_cases a <;> fin_cases b <;> simp_all

private lemma fin5_andrasfai2_to_fin5 :
    ∀ a b : Fin 5, AndrasfaiAdj 2 a b →
      (⟨(3 * a.val) % 5, by omega⟩ : Fin 5) + 1 = ⟨(3 * b.val) % 5, by omega⟩ ∨
      (⟨(3 * b.val) % 5, by omega⟩ : Fin 5) + 1 = ⟨(3 * a.val) % 5, by omega⟩ := by
  intro a b h
  unfold AndrasfaiAdj at h
  fin_cases a <;> fin_cases b <;> simp_all

private def pullbackAndrasfai (W : Finset (Fin 25)) (e : Fin 23 ≃ ↥W)
    (d : ℕ) (hd : 3 ≤ d) (φ : Fin 23 → Fin (3 * d - 1)) : SimpleGraph (Fin 25) where
  Adj a b := ∃ (ha : a ∈ W) (hb : b ∈ W),
    AndrasfaiAdj d (φ (e.symm ⟨a, ha⟩)) (φ (e.symm ⟨b, hb⟩))
  symm := ⟨fun _ _ ⟨ha, hb, hadj⟩ => ⟨hb, ha, andrasfaiAdj_symm hadj⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ => by
    unfold AndrasfaiAdj at hadj
    omega⟩

private lemma pullbackAndrasfai_cliqueFree (W : Finset (Fin 25)) (e : Fin 23 ≃ ↥W)
    (d : ℕ) (hd : 3 ≤ d) (φ : Fin 23 → Fin (3 * d - 1)) :
    (pullbackAndrasfai W e d hd φ).CliqueFree 3 := by
  classical
  intro s hs
  rw [isNClique_iff, Finset.card_eq_three] at hs
  obtain ⟨hcl, a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩ := hs
  obtain ⟨ha, hb, h1⟩ := @hcl a (by simp) b (by simp) hab_ne
  obtain ⟨ha2, hc, h2⟩ := @hcl a (by simp) c (by simp) hac_ne
  obtain ⟨hb3, hc3, h3⟩ := @hcl b (by simp) c (by simp) hbc_ne
  have heq_a : (⟨a, ha2⟩ : ↥W) = ⟨a, ha⟩ := rfl
  have heq_b : (⟨b, hb3⟩ : ↥W) = ⟨b, hb⟩ := rfl
  have heq_c : (⟨c, hc3⟩ : ↥W) = ⟨c, hc⟩ := rfl
  rw [heq_a] at h2
  rw [heq_b, heq_c] at h3
  exact andrasfai_no_triangle h1 h2 h3

end Helpers

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1.H2 := by
  intro W hW K htf hsupp hmax hdegW
  classical
  have hcardW : Fintype.card ↥W = 23 := by simp [hW]
  let e : Fin 23 ≃ ↥W := (Fintype.equivFinOfCardEq hcardW).symm
  let G : SimpleGraph (Fin 23) :=
    { Adj := fun x y => K.Adj (e x).1 (e y).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => K.loopless.irrefl _ h⟩ }
  have hG_tf : G.CliqueFree 3 := by
    intro s hs
    rw [isNClique_iff, Finset.card_eq_three] at hs
    obtain ⟨hcl, a, b, c, hab, hac, hbc, rfl⟩ := hs
    have h1 : K.Adj (e a).1 (e b).1 := hcl (by simp) (by simp) hab
    have h2 : K.Adj (e a).1 (e c).1 := hcl (by simp) (by simp) hac
    have h3 : K.Adj (e b).1 (e c).1 := hcl (by simp) (by simp) hbc
    exact not_adj_of_cliqueFree_three htf h1 h2 h3
  have hG_deg : ∀ x : Fin 23, 8 ≤ G.degree x := by
    intro x
    have heq : G.degree x = (W.filter (K.Adj (e x).1)).card := by
      rw [degree_eq_sum_ind]
      change (∑ y : Fin 23, if K.Adj (e x).1 (e y).1 then 1 else 0) = _
      rw [Equiv.sum_comp e (fun w : ↥W => if K.Adj (e x).1 w.1 then 1 else 0)]
      rw [Finset.sum_coe_sort W (fun u => if K.Adj (e x).1 u then 1 else 0)]
      rw [Finset.card_filter]
    rw [heq]
    exact hdegW (e x).1 (e x).2
  have hG_max : IsMaxTF G := by
    refine ⟨hG_tf, fun x y hxy hnadj => ?_⟩
    by_contra hno
    push Not at hno
    let u₀ : Fin 25 := (e x).1
    let v₀ : Fin 25 := (e y).1
    have huv_ne : u₀ ≠ v₀ := fun h => hxy (e.injective (Subtype.ext h))
    have hnoK : ∀ w : Fin 25, ¬ (K.Adj u₀ w ∧ K.Adj v₀ w) := by
      rintro w ⟨huw, hvw⟩
      have hw : w ∈ W := (hsupp u₀ w huw).2
      let z : Fin 23 := e.symm ⟨w, hw⟩
      have hez : (e z).1 = w := by simp [z]
      have h1 : G.Adj x z := by change K.Adj u₀ (e z).1; rwa [hez]
      have h2 : G.Adj y z := by change K.Adj v₀ (e z).1; rwa [hez]
      exact hno z h1 h2
    let H : SimpleGraph (Fin 25) :=
      { Adj := fun a b => K.Adj a b ∨ (a = u₀ ∧ b = v₀) ∨ (a = v₀ ∧ b = u₀)
        symm := ⟨fun a b h => by
          rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        loopless := ⟨fun a h => by
          rcases h with h | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
          · exact K.loopless.irrefl _ h
          · exact huv_ne h2
          · exact huv_ne h2.symm⟩ }
    have hKH : K ≤ H := fun _ _ h => Or.inl h
    have hH_tf : H.CliqueFree 3 := add_edge_cliqueFree_three htf hnoK (fun _ _ => Iff.rfl)
    have hH_supp : ∀ a b, H.Adj a b → a ∈ W ∧ b ∈ W := by
      intro a b h
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsupp a b h
      · exact ⟨(e x).2, (e y).2⟩
      · exact ⟨(e y).2, (e x).2⟩
    have hHK : H = K := hmax H hKH hH_tf hH_supp
    have hadjH : H.Adj u₀ v₀ := Or.inr (Or.inl ⟨rfl, rfl⟩)
    rw [hHK] at hadjH
    exact hnadj hadjH
  have hcol : HasThreeColoring G := jin_three_coloring_of_isMaxTF hG_max fun v => by
    have hv := hG_deg v
    have hc : Fintype.card (Fin 23) = 23 := Fintype.card_fin 23
    omega
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ∃ φ : Fin 23 → Fin (3 * d - 1),
      ∀ x y : Fin 23, G.Adj x y → AndrasfaiAdj d (φ x) (φ y) :=
    chen_jin_koh_fin23 hG_tf hcol fun v => by
      have hv := hG_deg v
      omega
  let d : ℕ := Nat.find hex
  obtain ⟨hd1, φ, hφ⟩ := Nat.find_spec hex
  by_cases hd_eq1 : d = 1
  · left
    have hm1 : 3 * d - 1 = 2 := by omega
    let φ1 : Fin 23 → Fin 2 := fun x => finCongr hm1 (φ x)
    refine ⟨fun u => if hu : u ∈ W then ⟨(φ1 (e.symm ⟨u, hu⟩)).val, by omega⟩ else 0, ?_⟩
    intro i j hij
    obtain ⟨hi, hj⟩ := hsupp i j hij
    simp only [hi, hj, dite_true]
    let x := e.symm ⟨i, hi⟩
    let y := e.symm ⟨j, hj⟩
    have hxg : (e x).1 = i := by simp [x]
    have hyg : (e y).1 = j := by simp [y]
    have hxy : G.Adj x y := by change K.Adj (e x).1 (e y).1; rwa [hxg, hyg]
    have hadj_d : AndrasfaiAdj d (φ x) (φ y) := hφ x y hxy
    have hadj_1 : AndrasfaiAdj 1 (φ1 x) (φ1 y) := by
      unfold AndrasfaiAdj at hadj_d ⊢
      have hvx : (φ1 x).val = (φ x).val := rfl
      have hvy : (φ1 y).val = (φ y).val := rfl
      rw [hvx, hvy]
      omega
    exact fin2_andrasfai1_to_fin5 (φ1 x) (φ1 y) hadj_1
  · by_cases hd_eq2 : d = 2
    · left
      have hm2 : 3 * d - 1 = 5 := by omega
      let φ2 : Fin 23 → Fin 5 := fun x => finCongr hm2 (φ x)
      refine ⟨fun u => if hu : u ∈ W then ⟨(3 * (φ2 (e.symm ⟨u, hu⟩)).val) % 5, by omega⟩ else 0, ?_⟩
      intro i j hij
      obtain ⟨hi, hj⟩ := hsupp i j hij
      simp only [hi, hj, dite_true]
      let x := e.symm ⟨i, hi⟩
      let y := e.symm ⟨j, hj⟩
      have hxg : (e x).1 = i := by simp [x]
      have hyg : (e y).1 = j := by simp [y]
      have hxy : G.Adj x y := by change K.Adj (e x).1 (e y).1; rwa [hxg, hyg]
      have hadj_d : AndrasfaiAdj d (φ x) (φ y) := hφ x y hxy
      have hadj_2 : AndrasfaiAdj 2 (φ2 x) (φ2 y) := by
        unfold AndrasfaiAdj at hadj_d ⊢
        have hvx : (φ2 x).val = (φ x).val := rfl
        have hvy : (φ2 y).val = (φ y).val := rfl
        rw [hvx, hvy]
        omega
      exact fin5_andrasfai2_to_fin5 (φ2 x) (φ2 y) hadj_2
    · right
      have hd3 : 3 ≤ d := by omega
      have hsurj : Function.Surjective φ := by
        by_contra hnsurj
        obtain ⟨ψ, hψ⟩ := descend_if_not_surjective (by omega : 2 ≤ d) φ hφ hnsurj
        exact Nat.find_min hex (by omega : d - 1 < d) ⟨by omega, ψ, hψ⟩
      have hcard_le : 3 * d - 1 ≤ 23 := by
        have hle := Fintype.card_le_of_surjective φ hsurj
        simpa only [Fintype.card_fin] using hle
      have hd8 : d ≤ 8 := by omega
      let r : Fin 6 := ⟨d - 3, by omega⟩
      refine ⟨r, ?_⟩
      dsimp only
      let m := 3 * r.val + 8
      let k := r.val + 3
      have hm : 3 * d - 1 = m := by dsimp [m, r]; omega
      have hk : d = k := by dsimp [k, r]; omega
      let f : Fin 25 → Fin m := fun u =>
        if hu : u ∈ W then finCongr hm (φ (e.symm ⟨u, hu⟩)) else ⟨0, by dsimp [m]; omega⟩
      refine ⟨f, ?_, ?_⟩
      · intro i
        obtain ⟨x, hx⟩ := hsurj ((finCongr hm).symm i)
        refine ⟨(e x).1, (e x).2, ?_⟩
        have hsymm : e.symm ⟨(e x).1, (e x).2⟩ = x := e.symm_apply_apply x
        simp only [f, (e x).2, dite_true, hsymm, hx, Equiv.apply_symm_apply]
      · have hK_iff : ∀ u (hu : u ∈ W) v (hv : v ∈ W),
            K.Adj u v ↔ AndrasfaiAdj d (φ (e.symm ⟨u, hu⟩)) (φ (e.symm ⟨v, hv⟩)) := by
          have hfwd : ∀ a b, K.Adj a b →
              ∀ (ha : a ∈ W) (hb : b ∈ W),
                AndrasfaiAdj d (φ (e.symm ⟨a, ha⟩)) (φ (e.symm ⟨b, hb⟩)) := by
            intro a b hab ha hb
            let x := e.symm ⟨a, ha⟩
            let y := e.symm ⟨b, hb⟩
            have hxg : (e x).1 = a := by simp [x]
            have hyg : (e y).1 = b := by simp [y]
            have hxy : G.Adj x y := by change K.Adj (e x).1 (e y).1; rwa [hxg, hyg]
            exact hφ x y hxy
          let H : SimpleGraph (Fin 25) := pullbackAndrasfai W e d hd3 φ
          have hKH : K ≤ H := fun a b hab => by
            obtain ⟨ha, hb⟩ := hsupp a b hab
            exact ⟨ha, hb, hfwd a b hab ha hb⟩
          have hH_tf : H.CliqueFree 3 := pullbackAndrasfai_cliqueFree W e d hd3 φ
          have hH_supp : ∀ a b, H.Adj a b → a ∈ W ∧ b ∈ W := by
            intro a b h
            rcases h with ⟨ha, hb, _⟩
            exact ⟨ha, hb⟩
          have hHK : H = K := hmax H hKH hH_tf hH_supp
          intro u hu v hv
          constructor
          · exact fun huv => hfwd u v huv hu hv
          · intro hadj
            have hHuv : H.Adj u v := ⟨hu, hv, hadj⟩
            rwa [hHK] at hHuv
        intro u hu v hv
        rw [hK_iff u hu v hv, andrasfaiAdj_iff_mod]
        let au : ℕ := (φ (e.symm ⟨u, hu⟩)).val
        let av : ℕ := (φ (e.symm ⟨v, hv⟩)).val
        have hfu : (f u).val = au := by simp [f, hu, au]
        have hfv : (f v).val = av := by simp [f, hv, av]
        have hmod_eq : (av + (3 * d - 1) - au) % (3 * d - 1) = (av + (3 * r.val + 8) - au) % (3 * r.val + 8) := by
          dsimp only [m] at hm
          rw [hm]
        change (d ≤ (av + (3 * d - 1) - au) % (3 * d - 1) ∧
            (av + (3 * d - 1) - au) % (3 * d - 1) ≤ 2 * d - 1) ↔ _
        dsimp only [k] at hk ⊢
        rw [hfu, hfv, hmod_eq, hk]
        omega
