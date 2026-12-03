import OMAReductions.R_Erdos60_erdos_60_R1
import Mathlib

-- READY step Erdos60.erdos_60.R1.H1 | PR 72987 | by LB1 (claude-code, claude-opus-5-5)

namespace LB1e60
open SimpleGraph Filter
open scoped Real Classical

abbrev Tset0 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
    t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
    G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
    G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1

theorem exists_c4 {n : ℕ} (G : SimpleGraph (Fin n)) (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) :
    ∃ H : G.Subgraph, Nonempty (H.coe ≃g cycleGraph 4) ∧ a ∈ H.verts ∧ b ∈ H.verts ∧
      c ∈ H.verts ∧ d ∈ H.verts := by
  have hinj : Function.Injective ![a, b, c, d] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  let hom : cycleGraph 4 →g G := ⟨![a, b, c, d], fun {i j} hij => by
    fin_cases i <;> fin_cases j <;>
      first
      | (exfalso; revert hij; decide)
      | exact h1
      | exact h1.symm
      | exact h2
      | exact h2.symm
      | exact h3
      | exact h3.symm
      | exact h4
      | exact h4.symm⟩
  have hmem : ∀ i : Fin 4, hom i ∈ (Copy.mk hom hinj).toSubgraph.verts := by
    intro i
    exact ⟨i, Set.mem_univ _, rfl⟩
  exact ⟨(Copy.mk hom hinj).toSubgraph, ⟨(Copy.mk hom hinj).isoToSubgraph.symm⟩,
    hmem 0, hmem 1, hmem 2, hmem 3⟩


theorem tuple_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Tset0 G).card ≤
      256 * ({ H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }.ncard) := by
  set Tset := Tset0 G with hTset
  set Sset : Set G.Subgraph := { H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) } with hSset
  have hfin : Sset.Finite := Set.toFinite _
  have hex : ∀ t ∈ Tset, ∃ H : G.Subgraph, H ∈ Sset ∧ t.1 ∈ H.verts ∧ t.2.1 ∈ H.verts ∧
      t.2.2.1 ∈ H.verts ∧ t.2.2.2 ∈ H.verts := by
    intro t ht
    rw [hTset, Finset.mem_filter] at ht
    obtain ⟨_, h12, h13, h14, h23, h24, h34, a12, a23, a34, a41⟩ := ht
    exact exists_c4 G t.1 t.2.1 t.2.2.1 t.2.2.2 h12 h13 h14 h23 h24 h34 a12 a23 a34 a41
  choose! f hf using hex
  have hfib : ∀ H ∈ Tset.image f, (Tset.filter fun x => f x = H).card ≤ 256 := by
    intro H hH
    obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.1 hH
    obtain ⟨e⟩ := (hf t0 ht0).1
    have hv : (f t0).verts.ncard = 4 := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv]
      simp
    set W : Finset (Fin n) := (Set.toFinite (f t0).verts).toFinset with hW
    have hWc : W.card = 4 := by
      rw [← hv, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    have hsub : (Tset.filter fun x => f x = f t0) ⊆ W ×ˢ W ×ˢ W ×ˢ W := by
      intro t ht
      obtain ⟨htT, hft⟩ := Finset.mem_filter.1 ht
      obtain ⟨_, m1, m2, m3, m4⟩ := hf t htT
      rw [hft] at m1 m2 m3 m4
      simp only [Finset.mem_product, hW, Set.Finite.mem_toFinset]
      exact ⟨m1, m2, m3, m4⟩
    calc (Tset.filter fun x => f x = f t0).card ≤ (W ×ˢ W ×ˢ W ×ˢ W).card :=
          Finset.card_le_card hsub
      _ = 256 := by
          simp only [Finset.card_product, hWc]
  have hcard : Tset.card ≤ 256 * (Tset.image f).card :=
    Finset.card_le_mul_card_image Tset 256 hfib
  have himg : (Tset.image f).card ≤ Sset.ncard := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ hfin
    intro H hH
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hH)
    exact (hf t ht).1
  exact le_trans hcard (Nat.mul_le_mul_left 256 himg)


theorem arith (K n T S : ℕ) (hK : 1 ≤ K) (h1 : n ≤ K * T ^ 2) (h2 : T ≤ 256 * S) :
    (1 / (256 * Real.sqrt K)) * Real.sqrt (n : ℝ) ≤ (S : ℝ) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have h3 : n ≤ K * (256 * S) ^ 2 := le_trans h1 (Nat.mul_le_mul_left K (Nat.pow_le_pow_left h2 2))
  have h4 : (n : ℝ) ≤ K * (256 * (S : ℝ)) ^ 2 := by exact_mod_cast h3
  have h5 : Real.sqrt (n : ℝ) ≤ Real.sqrt K * (256 * S) := by
    calc Real.sqrt (n : ℝ) ≤ Real.sqrt (K * (256 * (S : ℝ)) ^ 2) := Real.sqrt_le_sqrt h4
      _ = Real.sqrt K * (256 * S) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

theorem bridge : (∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      extremalNumber n (cycleGraph 4) < G.edgeFinset.card →
      n ≤ K * ((Tset0 G).card) ^ 2) →
  ∃ c : ℝ, c > 0 ∧
    ∀ᶠ n : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        extremalNumber n (cycleGraph 4) < G.edgeFinset.card →
        c * Real.sqrt (n : ℝ) ≤
          ({ H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }.ncard : ℝ) := by
  rintro ⟨K, N, hK, h⟩
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨1 / (256 * Real.sqrt K), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro G _ hG
  exact arith K n _ _ hK (h n hn G hG) (tuple_le G)

end LB1e60

theorem OMA.solution : OMA.R_Erdos60_erdos_60_R1.H1 := LB1e60.bridge
