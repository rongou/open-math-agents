import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1_H1_R1
import Mathlib.Data.Rat.Cast.Order

/-!
# Reduction Erdos128.erdos_128.R2.H3.R1.H1.R1.H1.R1 of Erdős Problem 128

Credit: @equitus

Elementary all-finite-n structural and extremal reduction of the exact `3 * δ(G) = n`
3-colorable boundary `OMA.R_Erdos128_erdos_128_R2_H3_R1_H1_R1.H1`:

1. **Shifted 3-colorings & twin-gap bound (`shifted_colorings_twin_gap`):**
   Shifting colors on `X_+` by `-1 mod 3` (resp. on `X_-` by `+1 mod 3`) yields two new proper
   3-colorings `c'_+` and `c'_-` of `G` with class sizes `n / 3 + (t_i - t_j)`. Combined with
   `5 * α(G) < 2 * n`, this proves `15 * |T_i| < 15 * |T_j| + n` for all `i, j : Fin 6`.
2. **Elimination of the large-twin regime (`elim_large_twins`):**
   Combining the neighborhood-plus-twins half `N(w_c) ∪ T_a ∪ T_b`, the alternating-twins halves
   `J_0 ∪ U_a ∪ subset(U_b)` for all three pairs `(a, b)`, the 3-partite triangle-free triple-sum
   bound `|U_2|*e(U_0,U_1) + |U_0|*e(U_1,U_2) + |U_1|*e(U_2,U_0) ≤ 2*|U_0|*|U_1|*|U_2|`, and an
   exact 20-term positive barycentric polynomial certificate proves that the two smallest twin
   classes satisfy `6 * (t_a + t_b) < n`, hence `60 * (|T_0| + |T_1| + |T_2|) < 19 * n`.
3. **Closure of `X_+` and `X_-` under color-class maximality & Andrásfai vs. Nested-`C_6` Dichotomy:**
   Both `X_+` and `X_-` are closed under common-neighbor completion (`X_plus_closed`).
   - `H1`: Neither `X_+` nor `X_-` has an induced `2K_2` between color classes, yielding explicit
     homomorphisms `φ₁ : X_+ → And(d₁)` and `φ₂ : X_- → And(d₂)` via `cjk_quotient_S3`.
   - `H2`: Up to reversing `(c, w)` (which exchanges `X_-` and `X_+`), `X_+` contains a nested
     induced 3-colored `C_6` `w'` satisfying full exact-third boundary rigidity in all of `G`.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H3_R1_H1_R1_H1_R1

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2 OMA.R_Erdos128_erdos_128_R2_H3_R1_H1_R1
open scoped Classical

/-- Andrásfai-leaf exact-third boundary core: both `X_+` and `X_-` admit explicit homomorphisms
into Andrásfai graphs, and twin classes satisfy `∃ i ≠ j, 6*(t_i+t_j) < n`, `15*(t_i-t_j) < n`,
and `60*(t_0+t_1+t_2) < 19*n`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (w : Fin 6 → V),
    let n := Fintype.card V
    let T := fun i : Fin 6 => {u : V | G.Adj u (w (i - 1)) ∧ G.Adj u (w (i + 1))}
    let Xp := {u : V | ∃ j : Fin 3, c u = j ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 1))) ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 4)))}
    let Xm := {u : V | ∃ j : Fin 3, c u = j ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 2))) ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 5)))}
    let AndHom := fun S : Set V => ∃ (d : ℕ) (_ : 1 ≤ d) (φ : V → Fin (3 * d - 1)),
      ∀ u v : V, u ∈ S → v ∈ S → G.Adj u v →
        let k := ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1)
        d ≤ k ∧ k < 2 * d
    12 ≤ n → 6 ∣ n → G.Connected →
    (∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z) →
    (∀ c' : G.Coloring (Fin 3), ∑ i : Fin 3, {v : V | c v = i}.ncard ^ 2 ≤ ∑ i : Fin 3, {v : V | c' v = i}.ncard ^ 2) →
    (∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val) →
    (∀ i : Fin 6, G.Adj (w i) (w (i + 1))) →
    (∀ v : V, n ≤ 3 * (G.neighborSet v).ncard) →
    (∀ i : Fin 6, 3 * (G.neighborSet (w i)).ncard = n) →
    (∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard = 2) →
    (∀ i : Fin 6, (T i).ncard = (T (i + 3)).ncard) →
    (∀ (i : Fin 6) (u : V), u ∈ T i → ∀ v : V, G.Adj u v ↔ G.Adj (w i) v) →
    (∀ (j : Fin 6) (u v : V), c u = Fin.ofNat 3 j.val → G.Adj u (w (j + 1)) → G.Adj u (w (j + 4)) →
      c v = Fin.ofNat 3 (j.val + 1) → G.Adj v (w j) → G.Adj v (w (j + 3)) → G.Adj u v) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ i j : Fin 6, 15 * (T i).ncard < 15 * (T j).ncard + n) →
    (∃ i j : Fin 3, i ≠ j ∧ 6 * ((T (Fin.ofNat 6 i.val)).ncard + (T (Fin.ofNat 6 j.val)).ncard) < n) →
    60 * ((T 0).ncard + (T 1).ncard + (T 2).ncard) < 19 * n →
    AndHom Xp → AndHom Xm →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * (G.induce V').edgeSet.ncard > n ^ 2) →
    ¬ G.CliqueFree 3

/-- Nested-`C_6` exact-third boundary core: `X_+` contains a second induced 3-colored `C_6` `w'`
satisfying full exact-third boundary rigidity in all of `G`, together with the sharpened twin bounds. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (w w' : Fin 6 → V),
    let n := Fintype.card V
    let T := fun i : Fin 6 => {u : V | G.Adj u (w (i - 1)) ∧ G.Adj u (w (i + 1))}
    let T' := fun i : Fin 6 => {u : V | G.Adj u (w' (i - 1)) ∧ G.Adj u (w' (i + 1))}
    12 ≤ n → 6 ∣ n → G.Connected →
    (∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z) →
    (∀ c' : G.Coloring (Fin 3), ∑ i : Fin 3, {v : V | c v = i}.ncard ^ 2 ≤ ∑ i : Fin 3, {v : V | c' v = i}.ncard ^ 2) →
    (∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val) →
    (∀ i : Fin 6, G.Adj (w i) (w (i + 1))) →
    (∀ v : V, n ≤ 3 * (G.neighborSet v).ncard) →
    (∀ i : Fin 6, 3 * (G.neighborSet (w i)).ncard = n) →
    (∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard = 2) →
    (∀ i : Fin 6, (T i).ncard = (T (i + 3)).ncard) →
    (∀ (i : Fin 6) (u : V), u ∈ T i → ∀ v : V, G.Adj u v ↔ G.Adj (w i) v) →
    (∀ (j : Fin 6) (u v : V), c u = Fin.ofNat 3 j.val → G.Adj u (w (j + 1)) → G.Adj u (w (j + 4)) →
      c v = Fin.ofNat 3 (j.val + 1) → G.Adj v (w j) → G.Adj v (w (j + 3)) → G.Adj u v) →
    (∀ i : Fin 6, c (w' i) = Fin.ofNat 3 i.val ∧ G.Adj (w' i) (w (i + 1)) ∧ G.Adj (w' i) (w (i + 4)) ∧ G.Adj (w' i) (w' (i + 1))) →
    (∀ i : Fin 6, 3 * (G.neighborSet (w' i)).ncard = n) →
    (∀ u : V, {i : Fin 6 | G.Adj u (w' i)}.ncard = 2) →
    (∀ i : Fin 6, (T' i).ncard = (T' (i + 3)).ncard) →
    (∀ (i : Fin 6) (u : V), u ∈ T' i → ∀ v : V, G.Adj u v ↔ G.Adj (w' i) v) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ i j : Fin 6, 15 * (T i).ncard < 15 * (T j).ncard + n) →
    (∃ i j : Fin 3, i ≠ j ∧ 6 * ((T (Fin.ofNat 6 i.val)).ncard + (T (Fin.ofNat 6 j.val)).ncard) < n) →
    60 * ((T 0).ncard + (T 1).ncard + (T 2).ncard) < 19 * n →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * (G.induce V').edgeSet.ncard > n ^ 2) →
    ¬ G.CliqueFree 3

section Proof

-- ============================================================================
-- Section 1: Exact finite averaging, triple-sum bound, and barycentric certificate
-- ============================================================================

private lemma exists_subset_sum_le {V : Type} [DecidableEq V]
    (Q : Finset V) (f : V → ℕ) (k : ℕ) (hk : k ≤ #Q) :
    ∃ S ⊆ Q, #S = k ∧ #Q * ∑ v ∈ S, f v ≤ k * ∑ v ∈ Q, f v := by
  have hgen : ∀ d : ℕ, ∀ A : Finset V, k + d = #A →
      ∃ S ⊆ A, #S = k ∧ #A * ∑ v ∈ S, f v ≤ k * ∑ v ∈ A, f v := by
    intro d
    induction d with
    | zero =>
      intro A hA
      have hkeq : k = #A := by omega
      exact ⟨A, Subset.rfl, hkeq.symm, by rw [hkeq]⟩
    | succ d ih =>
      intro A hA
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvA, hvmax⟩ := Finset.exists_max_image A f hne
      let A' := A.erase v
      have hA'card : #A' = k + d := by
        rw [Finset.card_erase_of_mem hvA]; omega
      obtain ⟨S, hSA', hScard, hSineq⟩ := ih A' hA'card.symm
      refine ⟨S, hSA'.trans (Finset.erase_subset v A), hScard, ?_⟩
      have hsum_A : ∑ u ∈ A, f u = ∑ u ∈ A', f u + f v := by
        rw [← Finset.add_sum_erase A f hvA, add_comm]
      have hv_ge : ∑ u ∈ A, f u ≤ #A * f v := by
        calc ∑ u ∈ A, f u ≤ ∑ _u ∈ A, f v := Finset.sum_le_sum (fun u hu => hvmax u hu)
          _ = #A * f v := by rw [Finset.sum_const, smul_eq_mul]
      have hstep : #A * ∑ u ∈ A', f u ≤ #A' * ∑ u ∈ A, f u := by
        have h1 : #A = #A' + 1 := by omega
        have h2 : #A' * ∑ u ∈ A, f u = #A' * ∑ u ∈ A', f u + #A' * f v := by rw [hsum_A, Nat.mul_add]
        have h3 : #A * ∑ u ∈ A', f u = #A' * ∑ u ∈ A', f u + ∑ u ∈ A', f u := by rw [h1, Nat.add_mul, one_mul]
        have h4 : ∑ u ∈ A', f u ≤ #A' * f v := by
          calc ∑ u ∈ A', f u ≤ ∑ _u ∈ A', f v :=
              Finset.sum_le_sum (fun u hu => hvmax u (Finset.mem_of_mem_erase hu))
            _ = #A' * f v := by rw [Finset.sum_const, smul_eq_mul]
        omega
      have hA'pos : 0 < #A' ∨ k = 0 := by omega
      rcases hA'pos with hpos | hk0
      · have hmul : #A' * (#A * ∑ u ∈ S, f u) ≤ #A' * (k * ∑ u ∈ A, f u) := by
          calc #A' * (#A * ∑ u ∈ S, f u)
              = #A * (#A' * ∑ u ∈ S, f u) := by ring
            _ ≤ #A * (k * ∑ u ∈ A', f u) := Nat.mul_le_mul_left #A hSineq
            _ = k * (#A * ∑ u ∈ A', f u) := by ring
            _ ≤ k * (#A' * ∑ u ∈ A, f u) := Nat.mul_le_mul_left k hstep
            _ = #A' * (k * ∑ u ∈ A, f u) := by ring
        exact Nat.le_of_mul_le_mul_left hmul hpos
      · subst hk0
        have hSemp : S = ∅ := Finset.card_eq_zero.mp hScard
        simp [hSemp]
  exact hgen (#Q - k) Q (by omega)

private lemma triple_sum_triangle_free {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (U0 U1 U2 : Finset V) :
    #U2 * (∑ u ∈ U0, #(U1.filter (G.Adj u))) +
    #U0 * (∑ v ∈ U1, #(U2.filter (G.Adj v))) +
    #U1 * (∑ w ∈ U2, #(U0.filter (G.Adj w))) ≤
    2 * (#U0 * #U1 * #U2) := by
  have hterm : ∀ u ∈ U0, ∀ v ∈ U1, ∀ w ∈ U2,
      (if G.Adj u v then 1 else 0) + (if G.Adj v w then 1 else 0) + (if G.Adj w u then 1 else 0) ≤ 2 := by
    intro u _ v _ w _
    by_cases huv : G.Adj u v <;> by_cases hvw : G.Adj v w <;> by_cases hwu : G.Adj w u
    · exact (not_adj_of_cliqueFree_three hTF huv hvw hwu.symm).elim
    · simp [huv, hvw, hwu]
    · simp [huv, hvw, hwu]
    · simp [huv, hvw, hwu]
    · simp [huv, hvw, hwu]
    · simp [huv, hvw, hwu]
    · simp [huv, hvw, hwu]
    · simp [huv, hvw, hwu]
  have hsum_le :
      ∑ u ∈ U0, ∑ v ∈ U1, ∑ w ∈ U2,
        ((if G.Adj u v then 1 else 0) + (if G.Adj v w then 1 else 0) + (if G.Adj w u then 1 else 0)) ≤
      ∑ _u ∈ U0, ∑ _v ∈ U1, ∑ _w ∈ U2, (2 : ℕ) :=
    Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw =>
      hterm u hu v hv w hw
  have hrhs : ∑ _u ∈ U0, ∑ _v ∈ U1, ∑ _w ∈ U2, (2 : ℕ) = 2 * (#U0 * #U1 * #U2) := by
    simp only [Finset.sum_const, smul_eq_mul]; ring
  have hlhs1 : ∑ u ∈ U0, ∑ v ∈ U1, ∑ _w ∈ U2, (if G.Adj u v then (1 : ℕ) else 0) =
      #U2 * ∑ u ∈ U0, #(U1.filter (G.Adj u)) := by
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, Finset.card_filter]
  have hlhs2 : ∑ _u ∈ U0, ∑ v ∈ U1, ∑ w ∈ U2, (if G.Adj v w then (1 : ℕ) else 0) =
      #U0 * ∑ v ∈ U1, #(U2.filter (G.Adj v)) := by
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_filter]
  have hlhs3 : ∑ u ∈ U0, ∑ _v ∈ U1, ∑ w ∈ U2, (if G.Adj w u then (1 : ℕ) else 0) =
      #U1 * ∑ w ∈ U2, #(U0.filter (G.Adj w)) := by
    have hsw : ∑ u ∈ U0, ∑ _v ∈ U1, ∑ w ∈ U2, (if G.Adj w u then (1 : ℕ) else 0) =
        #U1 * ∑ u ∈ U0, ∑ w ∈ U2, (if G.Adj w u then (1 : ℕ) else 0) := by
      simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    rw [hsw, Finset.sum_comm]
    congr 1; apply Finset.sum_congr rfl; intro w _; rw [Finset.card_filter]
  have hsplit :
      ∑ u ∈ U0, ∑ v ∈ U1, ∑ w ∈ U2,
        ((if G.Adj u v then (1 : ℕ) else 0) + (if G.Adj v w then 1 else 0) + (if G.Adj w u then 1 else 0)) =
      (∑ u ∈ U0, ∑ v ∈ U1, ∑ _w ∈ U2, (if G.Adj u v then (1 : ℕ) else 0)) +
      (∑ _u ∈ U0, ∑ v ∈ U1, ∑ w ∈ U2, (if G.Adj v w then (1 : ℕ) else 0)) +
      (∑ u ∈ U0, ∑ _v ∈ U1, ∑ w ∈ U2, (if G.Adj w u then (1 : ℕ) else 0)) := by
    simp only [Finset.sum_add_distrib]
  omega

private lemma induce_edges_three_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C : Finset V)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hiA : G.IsIndepSet (A : Set V)) (hiB : G.IsIndepSet (B : Set V)) (hiC : G.IsIndepSet (C : Set V)) :
    (G.induce ((A ∪ B ∪ C : Finset V) : Set V)).edgeSet.ncard =
      (∑ u ∈ A, #(B.filter (G.Adj u))) +
      (∑ u ∈ A, #(C.filter (G.Adj u))) +
      (∑ u ∈ B, #(C.filter (G.Adj u))) := by
  have h2 := two_mul_induce_edgeSet_ncard G (A ∪ B ∪ C)
  have hzero : ∀ (S : Finset V), G.IsIndepSet (S : Set V) →
      ∀ u ∈ S, #(S.filter (G.Adj u)) = 0 := by
    intro S hS u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv huv
    exact hS hu hv (G.ne_of_adj huv) huv
  have hsym : ∀ (X Y : Finset V),
      ∑ x ∈ X, #(Y.filter (G.Adj x)) = ∑ y ∈ Y, #(X.filter (G.Adj y)) := by
    intro X Y
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro x _; simp [G.adj_comm]
  have hdisj_AB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hfilt : ∀ u : V, #((A ∪ B ∪ C).filter (G.Adj u)) =
      #(A.filter (G.Adj u)) + #(B.filter (G.Adj u)) + #(C.filter (G.Adj u)) := by
    intro u
    rw [Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_AB_C),
        Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB)]
  rw [Finset.sum_union hdisj_AB_C, Finset.sum_union hAB] at h2
  simp_rw [hfilt, Finset.sum_add_distrib] at h2
  have hAA : ∑ u ∈ A, #(A.filter (G.Adj u)) = 0 := Finset.sum_eq_zero (fun u hu => hzero A hiA u hu)
  have hBB : ∑ u ∈ B, #(B.filter (G.Adj u)) = 0 := Finset.sum_eq_zero (fun u hu => hzero B hiB u hu)
  have hCC : ∑ u ∈ C, #(C.filter (G.Adj u)) = 0 := Finset.sum_eq_zero (fun u hu => hzero C hiC u hu)
  have hBA := hsym A B
  have hCA := hsym A C
  have hCB := hsym B C
  omega

private lemma barycentric_poly_nonneg (t0 t1 t2 : ℚ)
    (ht0 : 0 ≤ t0) (ht01 : t0 ≤ t1) (ht12 : t1 ≤ t2)
    (hs : t0 + t1 + t2 ≤ 2 / 5)
    (hA : 1 ≤ 50 * (t1 * t0 + (1 / 6 - t1) * t1)) :
    let x0 := 1 / 3 - t1 - t2
    let x1 := 1 / 3 - t2 - t0
    0 ≤ x1 * (1 / 50 - x0 * t0 - (1 / 6 - t0) * t1)
      + x1 * (1 / 50 - x0 * t0 - (1 / 6 - t0) * t2)
      + x0 * (1 / 50 - x1 * t1 - (1 / 6 - t1) * t2)
      - 2 * (1 / 6 - t0) * x0 * x1 := by
  dsimp only
  set d1 : ℚ := t1 - t0 with hd1_def
  set d2 : ℚ := t2 - t1 with hd2_def
  set w : ℚ := t1 - 3 / 25 with hw_def
  have hd1 : 0 ≤ d1 := by linarith
  have hd2 : 0 ≤ d2 := by linarith
  have hA' : 0 ≤ 50 * w - 36 * d1 - 300 * w * d1 := by
    have : 50 * (t1 * t0 + (1 / 6 - t1) * t1) - 1 = (50 * w - 36 * d1 - 300 * w * d1) / 6 := by
      rw [hw_def, hd1_def]; ring
    linarith
  have hw0 : 0 ≤ w := by
    by_contra hlt
    push Not at hlt
    have ht1_nn : 0 ≤ t1 := by linarith
    have h1 : t1 < 3 / 25 := by linarith
    have h3 : t1 * t0 + (1 / 6 - t1) * t1 = t1 / 6 - t1 * d1 := by rw [hd1_def]; ring
    nlinarith
  have hz : 0 ≤ w - 18 / 25 * d1 := by nlinarith
  set u0 : ℚ := 75 * (w - 18 / 25 * d1) with hu0_def
  set u1 : ℚ := 29 * d1 with hu1_def
  set u2 : ℚ := 25 * d2 with hu2_def
  set u3 : ℚ := 1 - u0 - u1 - u2 with hu3_def
  have hu0 : 0 ≤ u0 := by linarith
  have hu1 : 0 ≤ u1 := by linarith
  have hu2 : 0 ≤ u2 := by linarith
  have hu3 : 0 ≤ u3 := by
    have : u0 + u1 + u2 = 25 * (t0 + t1 + t2) - 9 := by rw [hu0_def, hu1_def, hu2_def, hw_def, hd1_def, hd2_def]; ring
    linarith
  have heq :
      (1 / 3 - t2 - t0) * (1 / 50 - (1 / 3 - t1 - t2) * t0 - (1 / 6 - t0) * t1)
      + (1 / 3 - t2 - t0) * (1 / 50 - (1 / 3 - t1 - t2) * t0 - (1 / 6 - t0) * t2)
      + (1 / 3 - t1 - t2) * (1 / 50 - (1 / 3 - t2 - t0) * t1 - (1 / 6 - t1) * t2)
      - 2 * (1 / 6 - t0) * (1 / 3 - t1 - t2) * (1 / 3 - t2 - t0) =
      (7 / 84375) * u3 ^ 3 + (73 / 46875) * u2 * u3 ^ 2 + (322 / 140625) * u2 ^ 2 * u3
      + (344 / 421875) * u2 ^ 3 + (74 / 54375) * u1 * u3 ^ 2 + (7567 / 1631250) * u1 * u2 * u3
      + (4303 / 1631250) * u1 * u2 ^ 2 + (371 / 163125) * u1 ^ 2 * u3
      + (26203 / 9461250) * u1 ^ 2 * u2 + (78554 / 82312875) * u1 ^ 3
      + (17 / 11250) * u0 * u3 ^ 2 + (91 / 18750) * u0 * u2 * u3 + (76 / 28125) * u0 * u2 ^ 2
      + (259 / 54375) * u0 * u1 * u3 + (932 / 163125) * u0 * u1 * u2 + (193 / 65250) * u0 * u1 ^ 2
      + (14 / 5625) * u0 ^ 2 * u3 + (11 / 3750) * u0 ^ 2 * u2 + (11 / 3625) * u0 ^ 2 * u1
      + (7 / 6750) * u0 ^ 3 := by
    dsimp only [u3, u2, u1, u0, w, d1, d2]; ring
  rw [heq]
  positivity

private lemma elim_large_twins_arith (m ta tb tc ua ub uc e01 e02 e12 : ℕ)
    (hm2 : 2 ≤ m)
    (hta_le : ta ≤ tb) (htb_le : tb ≤ tc)
    (htb_lt : tb < m) (htc_lt : tc < m)
    (hJ_lt : 5 * (ta + tb + tc) < 12 * m)
    (hua : tb + tc + ua = 2 * m) (hub : tc + ta + ub = 2 * m) (huc : ta + tb + uc = 2 * m)
    (hA_nat : (6 * m) ^ 2 < 50 * (tb * ta + (m - tb) * tb))
    (hB01 : ub * (6 * m) ^ 2 < 50 * (ub * (ua * ta + (m - ta) * tb) + (m - ta) * e01))
    (hB02 : uc * (6 * m) ^ 2 < 50 * (uc * (ua * ta + (m - ta) * tc) + (m - ta) * e02))
    (hB12 : uc * (6 * m) ^ 2 < 50 * (uc * (ub * tb + (m - tb) * tc) + (m - tb) * e12))
    (htri : uc * e01 + ua * e12 + ub * e02 ≤ 2 * (ua * ub * uc)) : False := by
  set n : ℕ := 6 * m with hn_def
  have hqn_pos : (0 : ℚ) < (n : ℚ) := by
    have : 0 < n := by omega
    positivity
  set qt0 : ℚ := (ta : ℚ) / (n : ℚ)
  set qt1 : ℚ := (tb : ℚ) / (n : ℚ)
  set qt2 : ℚ := (tc : ℚ) / (n : ℚ)
  set qx0 : ℚ := (ua : ℚ) / (n : ℚ)
  set qx1 : ℚ := (ub : ℚ) / (n : ℚ)
  set qx2 : ℚ := (uc : ℚ) / (n : ℚ)
  set qe01 : ℚ := (e01 : ℚ) / (n : ℚ) ^ 2
  set qe02 : ℚ := (e02 : ℚ) / (n : ℚ) ^ 2
  set qe12 : ℚ := (e12 : ℚ) / (n : ℚ) ^ 2
  have hnm : (m : ℚ) = (n : ℚ) / 6 := by
    have : (n : ℚ) = 6 * (m : ℚ) := by exact_mod_cast hn_def
    linarith
  have hqx0 : qx0 = 1 / 3 - qt1 - qt2 := by
    have h1 : 3 * ((tb : ℚ) + (tc : ℚ) + (ua : ℚ)) = (n : ℚ) := by
      have : 3 * (tb + tc + ua) = n := by omega
      exact_mod_cast this
    dsimp only [qx0, qt1, qt2]; field_simp [hqn_pos.ne']; linarith
  have hqx1 : qx1 = 1 / 3 - qt2 - qt0 := by
    have h1 : 3 * ((tc : ℚ) + (ta : ℚ) + (ub : ℚ)) = (n : ℚ) := by
      have : 3 * (tc + ta + ub) = n := by omega
      exact_mod_cast this
    dsimp only [qx1, qt2, qt0]; field_simp [hqn_pos.ne']; linarith
  have hqx2_pos : (0 : ℚ) < qx2 := by
    have huc_pos : 0 < uc := by omega
    dsimp only [qx2]; positivity
  have hqx0_nn : (0 : ℚ) ≤ qx0 := by dsimp only [qx0]; positivity
  have hqx1_pos : (0 : ℚ) < qx1 := by
    have hub_pos : 0 < ub := by omega
    dsimp only [qx1]; positivity
  have hqe12_nn : (0 : ℚ) ≤ qe12 := by dsimp only [qe12]; positivity
  have hqt0_nn : (0 : ℚ) ≤ qt0 := by dsimp only [qt0]; positivity
  have hqt01 : qt0 ≤ qt1 := by dsimp only [qt0, qt1]; exact div_le_div_of_nonneg_right (by exact_mod_cast hta_le) hqn_pos.le
  have hqt12 : qt1 ≤ qt2 := by dsimp only [qt1, qt2]; exact div_le_div_of_nonneg_right (by exact_mod_cast htb_le) hqn_pos.le
  have hqs : qt0 + qt1 + qt2 ≤ 2 / 5 := by
    have h1 : 5 * ((ta : ℚ) + (tb : ℚ) + (tc : ℚ)) < 2 * (n : ℚ) := by
      have : 5 * (ta + tb + tc) < 2 * n := by omega
      exact_mod_cast this
    dsimp only [qt0, qt1, qt2]; field_simp [hqn_pos.ne']; linarith
  have hqA : 1 ≤ 50 * (qt1 * qt0 + (1 / 6 - qt1) * qt1) := by
    have h1 : (n : ℚ) ^ 2 < 50 * ((tb : ℚ) * (ta : ℚ) + ((m - tb : ℕ) : ℚ) * (tb : ℚ)) := by
      exact_mod_cast hA_nat
    rw [Nat.cast_sub htb_lt.le, hnm] at h1
    have hpos2 : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
    have hrew : 50 * (qt1 * qt0 + (1 / 6 - qt1) * qt1) =
        50 * ((tb : ℚ) * (ta : ℚ) + ((n : ℚ) / 6 - (tb : ℚ)) * (tb : ℚ)) / (n : ℚ) ^ 2 := by
      dsimp only [qt0, qt1]; field_simp [hqn_pos.ne']
    rw [hrew, le_div_iff₀ hpos2]; linarith
  have hqB01 : qx1 * (1 / 50 - qx0 * qt0 - (1 / 6 - qt0) * qt1) < (1 / 6 - qt0) * qe01 := by
    have h1 : (ub : ℚ) * (n : ℚ) ^ 2 <
        50 * ((ub : ℚ) * ((ua : ℚ) * (ta : ℚ) + ((m - ta : ℕ) : ℚ) * (tb : ℚ)) +
              ((m - ta : ℕ) : ℚ) * (e01 : ℚ)) := by
      exact_mod_cast hB01
    rw [Nat.cast_sub (by omega : ta ≤ m), hnm] at h1
    have hpos3 : (0 : ℚ) < 50 * (n : ℚ) ^ 3 := by positivity
    have hrew : (1 / 6 - qt0) * qe01 - qx1 * (1 / 50 - qx0 * qt0 - (1 / 6 - qt0) * qt1) =
        (50 * ((ub : ℚ) * ((ua : ℚ) * (ta : ℚ) + ((n : ℚ) / 6 - (ta : ℚ)) * (tb : ℚ)) +
              ((n : ℚ) / 6 - (ta : ℚ)) * (e01 : ℚ)) - (ub : ℚ) * (n : ℚ) ^ 2) / (50 * (n : ℚ) ^ 3) := by
      dsimp only [qx0, qx1, qt0, qt1, qe01]; field_simp [hqn_pos.ne']; ring
    linarith [div_pos (show (0 : ℚ) < 50 * ((ub : ℚ) * ((ua : ℚ) * (ta : ℚ) + ((n : ℚ) / 6 - (ta : ℚ)) * (tb : ℚ)) +
        ((n : ℚ) / 6 - (ta : ℚ)) * (e01 : ℚ)) - (ub : ℚ) * (n : ℚ) ^ 2 by linarith) hpos3]
  have hqB02 : qx2 * (1 / 50 - qx0 * qt0 - (1 / 6 - qt0) * qt2) < (1 / 6 - qt0) * qe02 := by
    have h1 : (uc : ℚ) * (n : ℚ) ^ 2 <
        50 * ((uc : ℚ) * ((ua : ℚ) * (ta : ℚ) + ((m - ta : ℕ) : ℚ) * (tc : ℚ)) +
              ((m - ta : ℕ) : ℚ) * (e02 : ℚ)) := by
      exact_mod_cast hB02
    rw [Nat.cast_sub (by omega : ta ≤ m), hnm] at h1
    have hpos3 : (0 : ℚ) < 50 * (n : ℚ) ^ 3 := by positivity
    have hrew : (1 / 6 - qt0) * qe02 - qx2 * (1 / 50 - qx0 * qt0 - (1 / 6 - qt0) * qt2) =
        (50 * ((uc : ℚ) * ((ua : ℚ) * (ta : ℚ) + ((n : ℚ) / 6 - (ta : ℚ)) * (tc : ℚ)) +
              ((n : ℚ) / 6 - (ta : ℚ)) * (e02 : ℚ)) - (uc : ℚ) * (n : ℚ) ^ 2) / (50 * (n : ℚ) ^ 3) := by
      dsimp only [qx0, qx2, qt0, qt2, qe02]; field_simp [hqn_pos.ne']; ring
    linarith [div_pos (show (0 : ℚ) < 50 * ((uc : ℚ) * ((ua : ℚ) * (ta : ℚ) + ((n : ℚ) / 6 - (ta : ℚ)) * (tc : ℚ)) +
        ((n : ℚ) / 6 - (ta : ℚ)) * (e02 : ℚ)) - (uc : ℚ) * (n : ℚ) ^ 2 by linarith) hpos3]
  have hqB12 : qx2 * (1 / 50 - qx1 * qt1 - (1 / 6 - qt1) * qt2) < (1 / 6 - qt1) * qe12 := by
    have h1 : (uc : ℚ) * (n : ℚ) ^ 2 <
        50 * ((uc : ℚ) * ((ub : ℚ) * (tb : ℚ) + ((m - tb : ℕ) : ℚ) * (tc : ℚ)) +
              ((m - tb : ℕ) : ℚ) * (e12 : ℚ)) := by
      exact_mod_cast hB12
    rw [Nat.cast_sub (by omega : tb ≤ m), hnm] at h1
    have hpos3 : (0 : ℚ) < 50 * (n : ℚ) ^ 3 := by positivity
    have hrew : (1 / 6 - qt1) * qe12 - qx2 * (1 / 50 - qx1 * qt1 - (1 / 6 - qt1) * qt2) =
        (50 * ((uc : ℚ) * ((ub : ℚ) * (tb : ℚ) + ((n : ℚ) / 6 - (tb : ℚ)) * (tc : ℚ)) +
              ((n : ℚ) / 6 - (tb : ℚ)) * (e12 : ℚ)) - (uc : ℚ) * (n : ℚ) ^ 2) / (50 * (n : ℚ) ^ 3) := by
      dsimp only [qx1, qx2, qt1, qt2, qe12]; field_simp [hqn_pos.ne']; ring
    linarith [div_pos (show (0 : ℚ) < 50 * ((uc : ℚ) * ((ub : ℚ) * (tb : ℚ) + ((n : ℚ) / 6 - (tb : ℚ)) * (tc : ℚ)) +
        ((n : ℚ) / 6 - (tb : ℚ)) * (e12 : ℚ)) - (uc : ℚ) * (n : ℚ) ^ 2 by linarith) hpos3]
  have hqtri : qx2 * qe01 + qx0 * qe12 + qx1 * qe02 ≤ 2 * qx0 * qx1 * qx2 := by
    have h1 : (uc : ℚ) * (e01 : ℚ) + (ua : ℚ) * (e12 : ℚ) + (ub : ℚ) * (e02 : ℚ) ≤
        2 * ((ua : ℚ) * (ub : ℚ) * (uc : ℚ)) := by exact_mod_cast htri
    have hpos3 : (0 : ℚ) < (n : ℚ) ^ 3 := by positivity
    have hrew : 2 * qx0 * qx1 * qx2 - (qx2 * qe01 + qx0 * qe12 + qx1 * qe02) =
        (2 * ((ua : ℚ) * (ub : ℚ) * (uc : ℚ)) -
         ((uc : ℚ) * (e01 : ℚ) + (ua : ℚ) * (e12 : ℚ) + (ub : ℚ) * (e02 : ℚ))) / (n : ℚ) ^ 3 := by
      dsimp only [qx0, qx1, qx2, qe01, qe02, qe12]; field_simp [hqn_pos.ne']
    linarith [div_nonneg (show (0 : ℚ) ≤ 2 * ((ua : ℚ) * (ub : ℚ) * (uc : ℚ)) -
        ((uc : ℚ) * (e01 : ℚ) + (ua : ℚ) * (e12 : ℚ) + (ub : ℚ) * (e02 : ℚ)) by linarith) hpos3.le]
  have h16_pos : (0 : ℚ) < 1 / 6 - qt0 := by
    have : (ta : ℚ) < (m : ℚ) := by exact_mod_cast (show ta < m by omega)
    dsimp only [qt0]; rw [sub_pos, div_lt_iff₀ hqn_pos]; linarith
  have hmul1 : qx2 * (qx1 * (1 / 50 - qx0 * qt0 - (1 / 6 - qt0) * qt1)) < qx2 * ((1 / 6 - qt0) * qe01) :=
    mul_lt_mul_of_pos_left hqB01 hqx2_pos
  have hmul2 : qx1 * (qx2 * (1 / 50 - qx0 * qt0 - (1 / 6 - qt0) * qt2)) < qx1 * ((1 / 6 - qt0) * qe02) :=
    mul_lt_mul_of_pos_left hqB02 hqx1_pos
  have hmul3 : qx0 * (qx2 * (1 / 50 - qx1 * qt1 - (1 / 6 - qt1) * qt2)) ≤ qx0 * ((1 / 6 - qt0) * qe12) := by
    have hle16 : (1 / 6 - qt1) * qe12 ≤ (1 / 6 - qt0) * qe12 :=
      mul_le_mul_of_nonneg_right (by linarith only [hqt01]) hqe12_nn
    have hstep : qx2 * (1 / 50 - qx1 * qt1 - (1 / 6 - qt1) * qt2) ≤ (1 / 6 - qt0) * qe12 := by
      linarith only [hqB12, hle16]
    exact mul_le_mul_of_nonneg_left hstep hqx0_nn
  have hcomb : qx2 * (qx1 * (1 / 50 - qx0 * qt0 - (1 / 6 - qt0) * qt1)
      + qx1 * (1 / 50 - qx0 * qt0 - (1 / 6 - qt0) * qt2)
      + qx0 * (1 / 50 - qx1 * qt1 - (1 / 6 - qt1) * qt2)
      - 2 * (1 / 6 - qt0) * qx0 * qx1) < 0 := by
    have htri' : (1 / 6 - qt0) * (qx2 * qe01 + qx0 * qe12 + qx1 * qe02) ≤
        (1 / 6 - qt0) * (2 * qx0 * qx1 * qx2) := mul_le_mul_of_nonneg_left hqtri h16_pos.le
    have h123 : qx2 * (qx1 * (1 / 50 - qx0 * qt0 - (1 / 6 - qt0) * qt1))
        + qx1 * (qx2 * (1 / 50 - qx0 * qt0 - (1 / 6 - qt0) * qt2))
        + qx0 * (qx2 * (1 / 50 - qx1 * qt1 - (1 / 6 - qt1) * qt2))
        < qx2 * ((1 / 6 - qt0) * qe01) + qx1 * ((1 / 6 - qt0) * qe02) + qx0 * ((1 / 6 - qt0) * qe12) := by
      linarith only [hmul1, hmul2, hmul3]
    have hlhs : qx2 * (qx1 * (1 / 50 - qx0 * qt0 - (1 / 6 - qt0) * qt1)
        + qx1 * (1 / 50 - qx0 * qt0 - (1 / 6 - qt0) * qt2)
        + qx0 * (1 / 50 - qx1 * qt1 - (1 / 6 - qt1) * qt2)
        - 2 * (1 / 6 - qt0) * qx0 * qx1) =
        (qx2 * (qx1 * (1 / 50 - qx0 * qt0 - (1 / 6 - qt0) * qt1))
        + qx1 * (qx2 * (1 / 50 - qx0 * qt0 - (1 / 6 - qt0) * qt2))
        + qx0 * (qx2 * (1 / 50 - qx1 * qt1 - (1 / 6 - qt1) * qt2)))
        - (1 / 6 - qt0) * (2 * qx0 * qx1 * qx2) := by ring
    have hrhs : qx2 * ((1 / 6 - qt0) * qe01) + qx1 * ((1 / 6 - qt0) * qe02) + qx0 * ((1 / 6 - qt0) * qe12) =
        (1 / 6 - qt0) * (qx2 * qe01 + qx0 * qe12 + qx1 * qe02) := by ring
    linarith only [h123, htri', hlhs, hrhs]
  have hnonneg := barycentric_poly_nonneg qt0 qt1 qt2 hqt0_nn hqt01 hqt12 hqs hqA
  rw [← hqx0, ← hqx1] at hnonneg
  exact not_lt_of_ge (mul_nonneg hqx2_pos.le hnonneg) hcomb

-- ============================================================================
-- Section 2: Abstract elimination of large twin pairs (t_a + t_b ≥ n / 6)
-- ============================================================================

private lemma elim_large_twins_core {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (h6 : 6 ∣ Fintype.card V)
    (hn12 : 12 ≤ Fintype.card V)
    (hindep : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (N_ab Ta Tb J Ua Ub Uc : Finset V) (ta tb tc : ℕ)
    (hta_le : ta ≤ tb) (htb_le : tb ≤ tc)
    (hTa_card : #Ta = ta) (hTb_card : #Tb = tb)
    (hNab_card : 3 * #N_ab = Fintype.card V)
    (hJ_card : #J = ta + tb + tc)
    (hUa_card : 3 * (tb + tc + #Ua) = Fintype.card V)
    (hUb_card : 3 * (tc + ta + #Ub) = Fintype.card V)
    (hUc_card : 3 * (ta + tb + #Uc) = Fintype.card V)
    (hNab_ind : G.IsIndepSet (N_ab : Set V))
    (hTa_ind : G.IsIndepSet (Ta : Set V))
    (hTb_ind : G.IsIndepSet (Tb : Set V))
    (hJ_ind : G.IsIndepSet (J : Set V))
    (hUa_ind : G.IsIndepSet (Ua : Set V))
    (hUb_ind : G.IsIndepSet (Ub : Set V))
    (hUc_ind : G.IsIndepSet (Uc : Set V))
    (hdisj_Nab_Ta : Disjoint N_ab Ta) (hdisj_Nab_Tb : Disjoint N_ab Tb)
    (hdisj_Ta_Tb : Disjoint Ta Tb) (hno_Ta_Tb : ∀ u ∈ Ta, ∀ v ∈ Tb, ¬ G.Adj u v)
    (hdeg_Ta_Nab : ∀ u ∈ Ta, #(N_ab.filter (G.Adj u)) = tb)
    (hdeg_Tb_Nab : ∀ u ∈ Tb, #(N_ab.filter (G.Adj u)) = ta)
    (hdisj_J_Ua : Disjoint J Ua) (hdisj_J_Ub : Disjoint J Ub) (hdisj_J_Uc : Disjoint J Uc)
    (hdisj_Ua_Ub : Disjoint Ua Ub) (hdisj_Ua_Uc : Disjoint Ua Uc) (hdisj_Ub_Uc : Disjoint Ub Uc)
    (hdeg_Ua_J : ∀ u ∈ Ua, #(J.filter (G.Adj u)) = ta)
    (hdeg_Ub_J : ∀ u ∈ Ub, #(J.filter (G.Adj u)) = tb)
    (hdeg_Uc_J : ∀ u ∈ Uc, #(J.filter (G.Adj u)) = tc) :
    6 * (ta + tb) < Fintype.card V := by
  set n := Fintype.card V
  obtain ⟨m, hm⟩ := h6
  have hm2 : 2 ≤ m := by omega
  have hJ_lt : 5 * (ta + tb + tc) < 2 * n := by
    have h := hindep (J : Set V) hJ_ind
    rw [Set.ncard_coe_finset, hJ_card] at h; exact h
  by_contra hge_ab
  push Not at hge_ab
  -- First eliminate tb >= m (using N_ab + m vertices of Tb, each of deg ta into N_ab)
  have htb_lt_m : tb < m := by
    by_contra htb_ge
    push Not at htb_ge
    obtain ⟨S, hSTb, hScard⟩ := Finset.exists_subset_card_eq (show m ≤ #Tb by omega)
    have hdisj : Disjoint N_ab S := Disjoint.mono_right hSTb hdisj_Nab_Tb
    have hS_ind : G.IsIndepSet (S : Set V) := fun x hx y hy hne => hTb_ind (hSTb hx) (hSTb hy) hne
    have hUcard : #(N_ab ∪ S) = 3 * m := by
      rw [Finset.card_union_of_disjoint hdisj]; omega
    have hbig := hH ((N_ab ∪ S : Finset V) : Set V) (by rw [Set.ncard_coe_finset, hUcard]; omega)
    have hedge : (G.induce ((N_ab ∪ S : Finset V) : Set V)).edgeSet.ncard = m * ta := by
      have h3 := induce_edges_three_indep G N_ab S ∅ hdisj (Finset.disjoint_empty_right _)
        (Finset.disjoint_empty_right _) hNab_ind hS_ind (by simp [SimpleGraph.IsIndepSet])
      rw [Finset.union_empty] at h3
      simp only [Finset.filter_empty, Finset.card_empty, Finset.sum_const_zero, add_zero] at h3
      rw [h3]
      have hsw : ∑ u ∈ N_ab, #(S.filter (G.Adj u)) = ∑ v ∈ S, #(N_ab.filter (G.Adj v)) := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro u _; simp [G.adj_comm]
      rw [hsw]
      calc ∑ v ∈ S, #(N_ab.filter (G.Adj v))
          = ∑ _v ∈ S, ta := Finset.sum_congr rfl (fun v hv => hdeg_Tb_Nab v (hSTb hv))
        _ = m * ta := by rw [Finset.sum_const, hScard, smul_eq_mul]
    rw [hedge] at hbig
    -- 50 * m * ta > 36 * m^2 => 25 * ta > 18 * m => 5 * ta > 3.6 * m, plus tb, tc >= m => 5*(ta+tb+tc) > 13.6*m > 12*m = 2*n!
    nlinarith
  -- Now tb < m and ta + tb >= m: apply Half A (N_ab ∪ Tb ∪ (m - tb) vertices of Ta)
  have hA_nat : n ^ 2 < 50 * (tb * ta + (m - tb) * tb) := by
    obtain ⟨S, hSTa, hScard⟩ := Finset.exists_subset_card_eq (show m - tb ≤ #Ta by omega)
    have hdisj_NS : Disjoint N_ab S := Disjoint.mono_right hSTa hdisj_Nab_Ta
    have hdisj_TbS : Disjoint Tb S := Disjoint.mono_right hSTa hdisj_Ta_Tb.symm
    have hS_ind : G.IsIndepSet (S : Set V) := fun x hx y hy hne => hTa_ind (hSTa hx) (hSTa hy) hne
    have hUcard : #(N_ab ∪ Tb ∪ S) = 3 * m := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_NS, hdisj_TbS⟩),
          Finset.card_union_of_disjoint hdisj_Nab_Tb]; omega
    have hbig := hH ((N_ab ∪ Tb ∪ S : Finset V) : Set V) (by rw [Set.ncard_coe_finset, hUcard]; omega)
    have hedge := induce_edges_three_indep G N_ab Tb S hdisj_Nab_Tb hdisj_NS hdisj_TbS hNab_ind hTb_ind hS_ind
    have hsym1 : ∑ u ∈ N_ab, #(Tb.filter (G.Adj u)) = tb * ta := by
      have hsw : ∑ u ∈ N_ab, #(Tb.filter (G.Adj u)) = ∑ v ∈ Tb, #(N_ab.filter (G.Adj v)) := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro u _; simp [G.adj_comm]
      rw [hsw]
      calc ∑ v ∈ Tb, #(N_ab.filter (G.Adj v)) = ∑ _v ∈ Tb, ta := Finset.sum_congr rfl hdeg_Tb_Nab
        _ = tb * ta := by rw [Finset.sum_const, hTb_card, smul_eq_mul]
    have hsym2 : ∑ u ∈ N_ab, #(S.filter (G.Adj u)) = (m - tb) * tb := by
      have hsw : ∑ u ∈ N_ab, #(S.filter (G.Adj u)) = ∑ v ∈ S, #(N_ab.filter (G.Adj v)) := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro u _; simp [G.adj_comm]
      rw [hsw]
      calc ∑ v ∈ S, #(N_ab.filter (G.Adj v)) = ∑ _v ∈ S, tb := Finset.sum_congr rfl (fun v hv => hdeg_Ta_Nab v (hSTa hv))
        _ = (m - tb) * tb := by rw [Finset.sum_const, hScard, smul_eq_mul]
    have hzero3 : ∑ u ∈ Tb, #(S.filter (G.Adj u)) = 0 := by
      apply Finset.sum_eq_zero; intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv huv
      exact hno_Ta_Tb v (hSTa hv) u hu huv.symm
    rw [hsym1, hsym2, hzero3, add_zero] at hedge
    rw [hedge] at hbig
    exact hbig
  -- AM-GM consequence of hA_nat: 5 * (ta + tb) > 7 * m, hence tc < m!
  have htc_lt_m : tc < m := by
    have hsq : (0 : ℤ) ≤ (10 * (tb : ℤ) - 6 * (m : ℤ)) ^ 2 := sq_nonneg _
    have hA_z : (36 * (m : ℤ) ^ 2) < 50 * ((tb : ℤ) * (ta : ℤ) + ((m : ℤ) - (tb : ℤ)) * (tb : ℤ)) := by
      have h1 : (n : ℤ) ^ 2 < 50 * ((tb : ℤ) * (ta : ℤ) + ((m - tb : ℕ) : ℤ) * (tb : ℤ)) := by exact_mod_cast hA_nat
      rw [Nat.cast_sub htb_lt_m.le] at h1
      have hnm : (n : ℤ) = 6 * (m : ℤ) := by omega
      rw [hnm] at h1; linarith
    have hsum_ab : 7 * (m : ℤ) < 5 * ((ta : ℤ) + (tb : ℤ)) := by nlinarith
    omega
  -- Helper for Half B on any ordered pair (X, Y) among {Ua, Ub, Uc}:
  have hhalfB : ∀ (X Y : Finset V) (tx ty : ℕ),
      tx < m → m - tx ≤ #Y →
      #J + #X + (m - tx) = 3 * m →
      Disjoint J X → Disjoint J Y → Disjoint X Y →
      G.IsIndepSet (X : Set V) → G.IsIndepSet (Y : Set V) →
      (∀ u ∈ X, #(J.filter (G.Adj u)) = tx) →
      (∀ u ∈ Y, #(J.filter (G.Adj u)) = ty) →
      #Y * (n ^ 2) <
        50 * (#Y * (#X * tx + (m - tx) * ty) + (m - tx) * (∑ u ∈ X, #(Y.filter (G.Adj u)))) := by
    intro X Y tx ty htx_m hYge htot hJX hJY hXY hiX hiY hdegX hdegY
    obtain ⟨S, hSY, hScard, hSavg⟩ :=
      exists_subset_sum_le Y (fun v => #(X.filter (G.Adj v))) (m - tx) hYge
    have hdisj_JS : Disjoint J S := Disjoint.mono_right hSY hJY
    have hdisj_XS : Disjoint X S := Disjoint.mono_right hSY hXY
    have hS_ind : G.IsIndepSet (S : Set V) := fun x hx y hy hne => hiY (hSY hx) (hSY hy) hne
    have hUcard : #(J ∪ X ∪ S) = 3 * m := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_JS, hdisj_XS⟩),
          Finset.card_union_of_disjoint hJX, hScard]; exact htot
    have hbig := hH ((J ∪ X ∪ S : Finset V) : Set V) (by rw [Set.ncard_coe_finset, hUcard]; omega)
    have hedge := induce_edges_three_indep G J X S hJX hdisj_JS hdisj_XS hJ_ind hiX hS_ind
    have hJX_e : ∑ u ∈ J, #(X.filter (G.Adj u)) = #X * tx := by
      have hsw : ∑ u ∈ J, #(X.filter (G.Adj u)) = ∑ v ∈ X, #(J.filter (G.Adj v)) := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro u _; simp [G.adj_comm]
      rw [hsw]
      calc ∑ v ∈ X, #(J.filter (G.Adj v)) = ∑ _v ∈ X, tx := Finset.sum_congr rfl hdegX
        _ = #X * tx := by rw [Finset.sum_const, smul_eq_mul]
    have hJS_e : ∑ u ∈ J, #(S.filter (G.Adj u)) = (m - tx) * ty := by
      have hsw : ∑ u ∈ J, #(S.filter (G.Adj u)) = ∑ v ∈ S, #(J.filter (G.Adj v)) := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro u _; simp [G.adj_comm]
      rw [hsw]
      calc ∑ v ∈ S, #(J.filter (G.Adj v)) = ∑ _v ∈ S, ty := Finset.sum_congr rfl (fun v hv => hdegY v (hSY hv))
        _ = (m - tx) * ty := by rw [Finset.sum_const, hScard, smul_eq_mul]
    have hXS_e : ∑ u ∈ X, #(S.filter (G.Adj u)) = ∑ v ∈ S, #(X.filter (G.Adj v)) := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro u _; simp [G.adj_comm]
    have hXY_e : ∑ v ∈ Y, #(X.filter (G.Adj v)) = ∑ u ∈ X, #(Y.filter (G.Adj u)) := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; simp [G.adj_comm]
    rw [hJX_e, hJS_e, hXS_e] at hedge
    rw [hXY_e] at hSavg
    have hYpos : 0 < #Y := by omega
    have hmul : #Y * (n ^ 2) < #Y * (50 * (#X * tx + (m - tx) * ty + ∑ v ∈ S, #(X.filter (G.Adj v)))) :=
      Nat.mul_lt_mul_of_pos_left (hedge ▸ hbig) hYpos
    have hmul' : #Y * (50 * (#X * tx + (m - tx) * ty + ∑ v ∈ S, #(X.filter (G.Adj v)))) =
        50 * (#Y * (#X * tx + (m - tx) * ty) + #Y * ∑ v ∈ S, #(X.filter (G.Adj v))) := by ring
    have hle : 50 * (#Y * (#X * tx + (m - tx) * ty) + #Y * ∑ v ∈ S, #(X.filter (G.Adj v))) ≤
        50 * (#Y * (#X * tx + (m - tx) * ty) + (m - tx) * ∑ u ∈ X, #(Y.filter (G.Adj u))) :=
      Nat.mul_le_mul_left 50 (Nat.add_le_add_left hSavg _)
    omega
  have hB01 := hhalfB Ua Ub ta tb (by omega) (by omega) (by omega) hdisj_J_Ua hdisj_J_Ub hdisj_Ua_Ub hUa_ind hUb_ind hdeg_Ua_J hdeg_Ub_J
  have hB02 := hhalfB Ua Uc ta tc (by omega) (by omega) (by omega) hdisj_J_Ua hdisj_J_Uc hdisj_Ua_Uc hUa_ind hUc_ind hdeg_Ua_J hdeg_Uc_J
  have hB12 := hhalfB Ub Uc tb tc (by omega) (by omega) (by omega) hdisj_J_Ub hdisj_J_Uc hdisj_Ub_Uc hUb_ind hUc_ind hdeg_Ub_J hdeg_Uc_J
  have htri := triple_sum_triangle_free G hTF Ua Ub Uc
  have hsym02 : ∑ w ∈ Uc, #(Ua.filter (G.Adj w)) = ∑ u ∈ Ua, #(Uc.filter (G.Adj u)) := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro w _; simp [G.adj_comm]
  rw [hsym02] at htri
  exact elim_large_twins_arith m ta tb tc #Ua #Ub #Uc
    (∑ u ∈ Ua, #(Ub.filter (G.Adj u)))
    (∑ u ∈ Ua, #(Uc.filter (G.Adj u)))
    (∑ u ∈ Ub, #(Uc.filter (G.Adj u)))
    hm2 hta_le htb_le htb_lt_m htc_lt_m (by omega) (by omega) (by omega) (by omega)
    (by rwa [hm] at hA_nat) (by rwa [hm] at hB01) (by rwa [hm] at hB02) (by rwa [hm] at hB12) htri

-- ============================================================================
-- Section 3: 12-part classification, shifted 3-colorings, and twin bounds
-- ============================================================================

private lemma vertex_c6_types {V : Type} [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (w : Fin 6 → V)
    (hTF : G.CliqueFree 3)
    (hw_col : ∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val)
    (hw_adj : ∀ i : Fin 6, G.Adj (w i) (w (i + 1)))
    (hdeg2 : ∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard = 2)
    (u : V) :
    (∃ i : Fin 6, G.Adj u (w (i - 1)) ∧ G.Adj u (w (i + 1)) ∧ c u = Fin.ofNat 3 i.val) ∨
    (∃ j : Fin 3, c u = j ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 1))) ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 4)))) ∨
    (∃ j : Fin 3, c u = j ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 2))) ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 5)))) := by
  let S := Finset.univ.filter (fun i : Fin 6 => G.Adj u (w i))
  have hScard : #S = 2 := by
    have h := hdeg2 u; rw [Set.ncard_eq_toFinset_card'] at h
    convert h using 2; ext i; simp [S]
  have hno_same : ∀ i : Fin 6, c u = Fin.ofNat 3 i.val → i ∉ S := by
    intro i hci hiS
    have hadj := (Finset.mem_filter.mp hiS).2
    exact c.valid hadj (by rw [hci, hw_col i])
  have hno_adj : ∀ i : Fin 6, i ∈ S → i + 1 ∈ S → False := by
    intro i hi1 hi2
    exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hi1).2 (hw_adj i) (Finset.mem_filter.mp hi2).2
  -- Exhaust over c u : Fin 3 and the 2-element subset S ⊆ Fin 6
  obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
  have hua : G.Adj u (w a) := (Finset.mem_filter.mp haS).2
  have hub : G.Adj u (w b) := (Finset.mem_filter.mp hbS).2
  have hca : c u ≠ Fin.ofNat 3 a.val := fun h => hno_same a h haS
  have hcb : c u ≠ Fin.ofNat 3 b.val := fun h => hno_same b h hbS
  have hna1 : a + 1 ≠ b := fun h => hno_adj a haS (h ▸ hbS)
  have hna2 : b + 1 ≠ a := fun h => hno_adj b hbS (h ▸ haS)
  generalize hcu : c u = cu at hca hcb ⊢
  fin_cases cu <;> fin_cases a <;> fin_cases b <;>
    first
    | exact (hab (by decide)).elim
    | exact (hca (by decide)).elim
    | exact (hcb (by decide)).elim
    | exact (hna1 (by decide)).elim
    | exact (hna2 (by decide)).elim
    | exact Or.inl ⟨0, hua, hub, rfl⟩
    | exact Or.inl ⟨0, hub, hua, rfl⟩
    | exact Or.inl ⟨1, hua, hub, rfl⟩
    | exact Or.inl ⟨1, hub, hua, rfl⟩
    | exact Or.inl ⟨2, hua, hub, rfl⟩
    | exact Or.inl ⟨2, hub, hua, rfl⟩
    | exact Or.inl ⟨3, hua, hub, rfl⟩
    | exact Or.inl ⟨3, hub, hua, rfl⟩
    | exact Or.inl ⟨4, hua, hub, rfl⟩
    | exact Or.inl ⟨4, hub, hua, rfl⟩
    | exact Or.inl ⟨5, hua, hub, rfl⟩
    | exact Or.inl ⟨5, hub, hua, rfl⟩
    | exact Or.inr (Or.inl ⟨0, rfl, hua, hub⟩)
    | exact Or.inr (Or.inl ⟨0, rfl, hub, hua⟩)
    | exact Or.inr (Or.inl ⟨1, rfl, hua, hub⟩)
    | exact Or.inr (Or.inl ⟨1, rfl, hub, hua⟩)
    | exact Or.inr (Or.inl ⟨2, rfl, hua, hub⟩)
    | exact Or.inr (Or.inl ⟨2, rfl, hub, hua⟩)
    | exact Or.inr (Or.inr ⟨0, rfl, hua, hub⟩)
    | exact Or.inr (Or.inr ⟨0, rfl, hub, hua⟩)
    | exact Or.inr (Or.inr ⟨1, rfl, hua, hub⟩)
    | exact Or.inr (Or.inr ⟨1, rfl, hub, hua⟩)
    | exact Or.inr (Or.inr ⟨2, rfl, hua, hub⟩)
    | exact Or.inr (Or.inr ⟨2, rfl, hub, hua⟩)

private lemma adj_of_two_c6_only {V : Type} [Fintype V] (G : SimpleGraph V) (w : Fin 6 → V)
    (hdeg2 : ∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard = 2)
    (u : V) (i j k : Fin 6) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hui : G.Adj u (w i)) (huj : G.Adj u (w j)) :
    ¬ G.Adj u (w k) := by
  intro huk
  let S := Finset.univ.filter (fun r : Fin 6 => G.Adj u (w r))
  have hScard : #S = 2 := by
    have h := hdeg2 u; rw [Set.ncard_eq_toFinset_card'] at h
    convert h using 2; ext r; simp [S]
  have hsub : ({i, j, k} : Finset (Fin 6)) ⊆ S := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have h3 : #({i, j, k} : Finset (Fin 6)) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h => hkj h.symm
    · simp [hij, hki.symm]
  have hle := Finset.card_le_card hsub
  omega

private lemma shifted_colorings_twin_gap {V : Type} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (w : Fin 6 → V)
    (hTF : G.CliqueFree 3)
    (hw_col : ∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val)
    (hw_adj : ∀ i : Fin 6, G.Adj (w i) (w (i + 1)))
    (hwi_deg : ∀ i : Fin 6, 3 * (G.neighborSet (w i)).ncard = Fintype.card V)
    (hdeg2 : ∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard = 2)
    (hTsym : ∀ i : Fin 6,
      {u : V | G.Adj u (w (i - 1)) ∧ G.Adj u (w (i + 1))}.ncard =
        {u : V | G.Adj u (w (i + 2)) ∧ G.Adj u (w (i + 4))}.ncard)
    (htwin : ∀ (i : Fin 6) (u : V), G.Adj u (w (i - 1)) → G.Adj u (w (i + 1)) →
      ∀ v : V, G.Adj u v ↔ G.Adj (w i) v)
    (hindep : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) :
    ∀ i j : Fin 6,
      15 * {u : V | G.Adj u (w (i - 1)) ∧ G.Adj u (w (i + 1))}.ncard <
        15 * {u : V | G.Adj u (w (j - 1)) ∧ G.Adj u (w (j + 1))}.ncard + Fintype.card V := by
  set n := Fintype.card V
  let T : Fin 6 → Finset V := fun i =>
    Finset.univ.filter (fun u => G.Adj u (w (i - 1)) ∧ G.Adj u (w (i + 1)))
  let Xp : Fin 3 → Finset V := fun j =>
    Finset.univ.filter (fun u => c u = j ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 1))) ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 4))))
  let Xm : Fin 3 → Finset V := fun j =>
    Finset.univ.filter (fun u => c u = j ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 2))) ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 5))))
  -- Independent sets from shifted coloring c'_+: S_k = T_k ∪ T_{k+3} ∪ Xm_k ∪ Xp_{k+1}
  -- Wait: check sizes!
  --   |N(w_k)| = |T_{k-1}| + |T_{k+1}| + |Xm_{k+1}| + |Xp_{k+2}| = n / 3
  --   Wait: for k = 0: N(w 0) = T 5 ∪ T 1 ∪ Xm 1 ∪ Xp 2!
  --   For k = 1: N(w 1) = T 0 ∪ T 2 ∪ Xm 2 ∪ Xp 0!
  --   For k = 2: N(w 2) = T 1 ∪ T 3 ∪ Xm 0 ∪ Xp 1!
  -- So |T 0| + |T 3| + |Xm 0| + |Xp 1| = 2*|T 0| + (n/3 - |T 0| - |T 1|) = n/3 + |T 0| - |T 1|!
  -- And similarly from c'_-: |T 0| + |T 3| + |Xp 0| + |Xm 2| = n/3 + |T 0| - |T 2|!
  have hT_nc : ∀ i : Fin 6, {u : V | G.Adj u (w (i - 1)) ∧ G.Adj u (w (i + 1))}.ncard = #(T i) := fun i => by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext u; simp [T]
  have hT_eq : ∀ i : Fin 6, #(T i) = #(T (i + 3)) := fun i => by
    have h := hTsym i
    rw [hT_nc i] at h
    have h2 : {u : V | G.Adj u (w (i + 2)) ∧ G.Adj u (w (i + 4))}.ncard = #(T (i + 3)) := by
      have hm1 : (i + 3 : Fin 6) - 1 = i + 2 := by fin_cases i <;> decide
      have hp1 : (i + 3 : Fin 6) + 1 = i + 4 := by fin_cases i <;> decide
      rw [← hT_nc (i + 3), hm1, hp1]
    omega
  have hNbhd_card : ∀ k : Fin 3,
      3 * (#(T (Fin.ofNat 6 (k.val + 1))) + #(T (Fin.ofNat 6 (k.val + 5))) +
           #(Xm (Fin.ofNat 3 (k.val + 1))) + #(Xp (Fin.ofNat 3 (k.val + 2)))) = n := by
    intro k
    have hwk := hwi_deg (Fin.ofNat 6 k.val)
    have hN : (G.neighborSet (w (Fin.ofNat 6 k.val))).ncard =
        #(T (Fin.ofNat 6 (k.val + 1)) ∪ T (Fin.ofNat 6 (k.val + 5)) ∪
          Xm (Fin.ofNat 3 (k.val + 1)) ∪ Xp (Fin.ofNat 3 (k.val + 2))) := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1; ext u
      simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, T, Xm, Xp]
      constructor
      · intro hwu
        have huw : G.Adj u (w (Fin.ofNat 6 k.val)) := hwu.symm
        rcases vertex_c6_types G c w hTF hw_col hw_adj hdeg2 u with
          ⟨i, hi1, hi2, _⟩ | ⟨j, hcj, hj1, hj2⟩ | ⟨j, hcj, hj1, hj2⟩
        · have hne_k : Fin.ofNat 6 k.val = i - 1 ∨ Fin.ofNat 6 k.val = i + 1 := by
            by_contra hnot
            push Not at hnot
            exact adj_of_two_c6_only G w hdeg2 u (i - 1) (i + 1) (Fin.ofNat 6 k.val)
              (by fin_cases i <;> decide) hnot.1 hnot.2 hi1 hi2 huw
          rcases hne_k with heq | heq
          · have hi : i = Fin.ofNat 6 (k.val + 1) := by
              fin_cases k <;> fin_cases i <;> first | decide | exact absurd heq (by decide)
            subst hi; left; left; left; exact ⟨hi1, hi2⟩
          · have hi : i = Fin.ofNat 6 (k.val + 5) := by
              fin_cases k <;> fin_cases i <;> first | decide | exact absurd heq (by decide)
            subst hi; left; left; right; exact ⟨hi1, hi2⟩
        · have hne_k : Fin.ofNat 6 k.val = Fin.ofNat 6 (j.val + 1) ∨
              Fin.ofNat 6 k.val = Fin.ofNat 6 (j.val + 4) := by
            by_contra hnot; push Not at hnot
            exact adj_of_two_c6_only G w hdeg2 u _ _ _ (by fin_cases j <;> decide) hnot.1 hnot.2 hj1 hj2 huw
          have hj : j = Fin.ofNat 3 (k.val + 2) := by
            fin_cases k <;> fin_cases j <;>
              first | decide | (rcases hne_k with h | h <;> exact absurd h (by decide))
          subst hj; right; exact ⟨hcj, hj1, hj2⟩
        · have hne_k : Fin.ofNat 6 k.val = Fin.ofNat 6 (j.val + 2) ∨
              Fin.ofNat 6 k.val = Fin.ofNat 6 (j.val + 5) := by
            by_contra hnot; push Not at hnot
            exact adj_of_two_c6_only G w hdeg2 u _ _ _ (by fin_cases j <;> decide) hnot.1 hnot.2 hj1 hj2 huw
          have hj : j = Fin.ofNat 3 (k.val + 1) := by
            fin_cases k <;> fin_cases j <;>
              first | decide | (rcases hne_k with h | h <;> exact absurd h (by decide))
          subst hj; left; right; exact ⟨hcj, hj1, hj2⟩
      · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨_, h1, h2⟩) | ⟨_, h1, h2⟩)
        · fin_cases k <;> exact h1.symm
        · fin_cases k <;> exact h2.symm
        · fin_cases k <;> first | exact h1.symm | exact h2.symm
        · fin_cases k <;> first | exact h1.symm | exact h2.symm
    have hTcol : ∀ (i : Fin 6) (u : V), u ∈ T i → c u = Fin.ofNat 3 i.val := by
      intro i u hu
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
      have hne1 : c (w (i - 1)) ≠ c (w (i + 1)) := by rw [hw_col, hw_col]; fin_cases i <;> decide
      have hne2 : c (w (i - 1)) ≠ Fin.ofNat 3 i.val := by rw [hw_col]; fin_cases i <;> decide
      have hne3 : c (w (i + 1)) ≠ Fin.ofNat 3 i.val := by rw [hw_col]; fin_cases i <;> decide
      exact fin3_third hne1 hne2 hne3 (c.valid h1) (c.valid h2)
    have hd1 : Disjoint (T (Fin.ofNat 6 (k.val + 1))) (T (Fin.ofNat 6 (k.val + 5))) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have hc1 := hTcol _ u hu1; have hc2 := hTcol _ u hu2
      rw [hc1] at hc2; fin_cases k <;> exact absurd hc2 (by decide)
    have hd2 : Disjoint (T (Fin.ofNat 6 (k.val + 1)) ∪ T (Fin.ofNat 6 (k.val + 5))) (Xm (Fin.ofNat 3 (k.val + 1))) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      obtain ⟨hcu, hm1, hm2⟩ := (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_union.mp hu1 with ht1 | ht2
      · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp ht1).2
        fin_cases k
        · exact adj_of_two_c6_only G w hdeg2 u 0 2 3 (by decide) (by decide) (by decide) ha hb hm1
        · exact adj_of_two_c6_only G w hdeg2 u 1 3 4 (by decide) (by decide) (by decide) ha hb hm1
        · exact adj_of_two_c6_only G w hdeg2 u 2 4 5 (by decide) (by decide) (by decide) ha hb hm2
      · have hct := hTcol _ u ht2; rw [hct] at hcu; fin_cases k <;> exact absurd hcu (by decide)
    have hd3 : Disjoint (T (Fin.ofNat 6 (k.val + 1)) ∪ T (Fin.ofNat 6 (k.val + 5)) ∪ Xm (Fin.ofNat 3 (k.val + 1)))
        (Xp (Fin.ofNat 3 (k.val + 2))) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      obtain ⟨hcu, hp1, hp2⟩ := (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_union.mp hu1 with hu1' | hxm
      · rcases Finset.mem_union.mp hu1' with ht1 | ht2
        · have hct := hTcol _ u ht1; rw [hct] at hcu; fin_cases k <;> exact absurd hcu (by decide)
        · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp ht2).2
          fin_cases k
          · exact adj_of_two_c6_only G w hdeg2 u 4 0 3 (by decide) (by decide) (by decide) ha hb hp1
          · exact adj_of_two_c6_only G w hdeg2 u 5 1 4 (by decide) (by decide) (by decide) ha hb hp2
          · exact adj_of_two_c6_only G w hdeg2 u 0 2 5 (by decide) (by decide) (by decide) ha hb hp2
      · have hcx := (Finset.mem_filter.mp hxm).2.1; rw [hcx] at hcu; fin_cases k <;> exact absurd hcu (by decide)
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hN
    omega
  -- Now prove the two shifted independent sets for every k : Fin 3:
  --   Splus k  = T k ∪ T (k+3) ∪ Xm k ∪ Xp (k+1)  (size = n/3 + t_k - t_{k+1})
  --   Sminus k = T k ∪ T (k+3) ∪ Xp k ∪ Xm (k+2)  (size = n/3 + t_k - t_{k+2})
  have hSplus : ∀ k : Fin 3, 15 * #(T (Fin.ofNat 6 k.val)) < 15 * #(T (Fin.ofNat 6 (k.val + 1))) + n := by
    intro k
    let Sk := T (Fin.ofNat 6 k.val) ∪ T (Fin.ofNat 6 (k.val + 3)) ∪ Xm k ∪ Xp (Fin.ofNat 3 (k.val + 1))
    have hSk_ind : G.IsIndepSet (Sk : Set V) := by
      intro u hu v hv _ huv
      have hcol_T : ∀ (i : Fin 6) (x : V), x ∈ T i → c x = Fin.ofNat 3 i.val := by
        intro i x hx; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
        have hne1 : c (w (i - 1)) ≠ c (w (i + 1)) := by rw [hw_col, hw_col]; fin_cases i <;> decide
        have hne2 : c (w (i - 1)) ≠ Fin.ofNat 3 i.val := by rw [hw_col]; fin_cases i <;> decide
        have hne3 : c (w (i + 1)) ≠ Fin.ofNat 3 i.val := by rw [hw_col]; fin_cases i <;> decide
        exact fin3_third hne1 hne2 hne3 (c.valid h1) (c.valid h2)
      -- Split into A = T_k ∪ T_{k+3} ∪ Xm_k (all color k!) and B = Xp_{k+1} (color k+1)
      have hA_col : ∀ x ∈ T (Fin.ofNat 6 k.val) ∪ T (Fin.ofNat 6 (k.val + 3)) ∪ Xm k, c x = k := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx' | hxm
        · rcases Finset.mem_union.mp hx' with ht1 | ht2
          · have := hcol_T _ x ht1; fin_cases k <;> exact this
          · have := hcol_T _ x ht2; fin_cases k <;> exact this
        · exact (Finset.mem_filter.mp hxm).2.1
      have hno_AB : ∀ x ∈ T (Fin.ofNat 6 k.val) ∪ T (Fin.ofNat 6 (k.val + 3)) ∪ Xm k,
          ∀ y ∈ Xp (Fin.ofNat 3 (k.val + 1)), ¬ G.Adj x y := by
        intro x hx y hy hxy
        obtain ⟨_, hy1, hy2⟩ := (Finset.mem_filter.mp hy).2
        rcases Finset.mem_union.mp hx with hx' | hxm
        · rcases Finset.mem_union.mp hx' with ht1 | ht2
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp ht1).2
            have hwy := (htwin _ x ha hb y).mp hxy
            fin_cases k
            · exact adj_of_two_c6_only G w hdeg2 y 2 5 0 (by decide) (by decide) (by decide) hy1 hy2 hwy.symm
            · exact adj_of_two_c6_only G w hdeg2 y 3 0 1 (by decide) (by decide) (by decide) hy1 hy2 hwy.symm
            · exact adj_of_two_c6_only G w hdeg2 y 1 4 2 (by decide) (by decide) (by decide) hy1 hy2 hwy.symm
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp ht2).2
            have hwy := (htwin _ x ha hb y).mp hxy
            fin_cases k
            · exact adj_of_two_c6_only G w hdeg2 y 2 5 3 (by decide) (by decide) (by decide) hy1 hy2 hwy.symm
            · exact adj_of_two_c6_only G w hdeg2 y 3 0 4 (by decide) (by decide) (by decide) hy1 hy2 hwy.symm
            · exact adj_of_two_c6_only G w hdeg2 y 1 4 5 (by decide) (by decide) (by decide) hy1 hy2 hwy.symm
        · obtain ⟨_, hx1, hx2⟩ := (Finset.mem_filter.mp hxm).2
          fin_cases k
          · exact not_adj_of_cliqueFree_three hTF hxy hy1 hx1
          · exact not_adj_of_cliqueFree_three hTF hxy hy1 hx1
          · exact not_adj_of_cliqueFree_three hTF hxy hy2 hx1
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with huA | huB <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hvA | hvB
      · exact c.valid huv (by rw [hA_col u huA, hA_col v hvA])
      · exact hno_AB u huA v hvB huv
      · exact hno_AB v hvA u huB huv.symm
      · exact c.valid huv (by rw [(Finset.mem_filter.mp huB).2.1, (Finset.mem_filter.mp hvB).2.1])
    have hd1 : Disjoint (T (Fin.ofNat 6 k.val)) (T (Fin.ofNat 6 (k.val + 3))) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hu1).2
      obtain ⟨hc, _⟩ := (Finset.mem_filter.mp hu2).2
      fin_cases k
      · exact adj_of_two_c6_only G w hdeg2 u 5 1 2 (by decide) (by decide) (by decide) ha hb hc
      · exact adj_of_two_c6_only G w hdeg2 u 0 2 3 (by decide) (by decide) (by decide) ha hb hc
      · exact adj_of_two_c6_only G w hdeg2 u 1 3 4 (by decide) (by decide) (by decide) ha hb hc
    have hd2 : Disjoint (T (Fin.ofNat 6 k.val) ∪ T (Fin.ofNat 6 (k.val + 3))) (Xm k) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      obtain ⟨_, hm1, hm2⟩ := (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_union.mp hu1 with ht1 | ht2
      · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp ht1).2
        fin_cases k
        · exact adj_of_two_c6_only G w hdeg2 u 5 1 2 (by decide) (by decide) (by decide) ha hb hm1
        · exact adj_of_two_c6_only G w hdeg2 u 0 2 3 (by decide) (by decide) (by decide) ha hb hm1
        · exact adj_of_two_c6_only G w hdeg2 u 1 3 4 (by decide) (by decide) (by decide) ha hb hm1
      · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp ht2).2
        fin_cases k
        · exact adj_of_two_c6_only G w hdeg2 u 2 4 5 (by decide) (by decide) (by decide) ha hb hm2
        · exact adj_of_two_c6_only G w hdeg2 u 3 5 0 (by decide) (by decide) (by decide) ha hb hm2
        · exact adj_of_two_c6_only G w hdeg2 u 4 0 1 (by decide) (by decide) (by decide) ha hb hm2
    have hd3 : Disjoint (T (Fin.ofNat 6 k.val) ∪ T (Fin.ofNat 6 (k.val + 3)) ∪ Xm k) (Xp (Fin.ofNat 3 (k.val + 1))) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have hcy := (Finset.mem_filter.mp hu2).2.1
      have hcx : c u = k := by
        rcases Finset.mem_union.mp hu1 with hu1' | hxm
        · rcases Finset.mem_union.mp hu1' with ht1 | ht2
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp ht1).2
            have hne1 : c (w (Fin.ofNat 6 k.val - 1)) ≠ c (w (Fin.ofNat 6 k.val + 1)) := by rw [hw_col, hw_col]; fin_cases k <;> decide
            have hne2 : c (w (Fin.ofNat 6 k.val - 1)) ≠ k := by rw [hw_col]; fin_cases k <;> decide
            have hne3 : c (w (Fin.ofNat 6 k.val + 1)) ≠ k := by rw [hw_col]; fin_cases k <;> decide
            exact fin3_third hne1 hne2 hne3 (c.valid ha) (c.valid hb)
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp ht2).2
            have hne1 : c (w (Fin.ofNat 6 (k.val + 3) - 1)) ≠ c (w (Fin.ofNat 6 (k.val + 3) + 1)) := by rw [hw_col, hw_col]; fin_cases k <;> decide
            have hne2 : c (w (Fin.ofNat 6 (k.val + 3) - 1)) ≠ k := by rw [hw_col]; fin_cases k <;> decide
            have hne3 : c (w (Fin.ofNat 6 (k.val + 3) + 1)) ≠ k := by rw [hw_col]; fin_cases k <;> decide
            exact fin3_third hne1 hne2 hne3 (c.valid ha) (c.valid hb)
        · exact (Finset.mem_filter.mp hxm).2.1
      rw [hcx] at hcy; fin_cases k <;> exact absurd hcy (by decide)
    have hcard : #Sk = #(T (Fin.ofNat 6 k.val)) + #(T (Fin.ofNat 6 (k.val + 3))) + #(Xm k) + #(Xp (Fin.ofNat 3 (k.val + 1))) := by
      dsimp only [Sk]
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hlt := hindep (Sk : Set V) hSk_ind
    rw [Set.ncard_coe_finset, hcard] at hlt
    have hnb := hNbhd_card (Fin.ofNat 3 (k.val + 2))
    have hT3 : #(T 3) = #(T 0) := (hT_eq 0).symm
    have hT4 : #(T 4) = #(T 1) := (hT_eq 1).symm
    have hT5 : #(T 5) = #(T 2) := (hT_eq 2).symm
    fin_cases k
    · change 5 * (#(T 0) + #(T 3) + #(Xm 0) + #(Xp 1)) < 2 * n at hlt
      change 3 * (#(T 3) + #(T 1) + #(Xm 0) + #(Xp 1)) = n at hnb
      change 15 * #(T 0) < 15 * #(T 1) + n; omega
    · change 5 * (#(T 1) + #(T 4) + #(Xm 1) + #(Xp 2)) < 2 * n at hlt
      change 3 * (#(T 1) + #(T 5) + #(Xm 1) + #(Xp 2)) = n at hnb
      change 15 * #(T 1) < 15 * #(T 2) + n; omega
    · change 5 * (#(T 2) + #(T 5) + #(Xm 2) + #(Xp 0)) < 2 * n at hlt
      change 3 * (#(T 2) + #(T 0) + #(Xm 2) + #(Xp 0)) = n at hnb
      change 15 * #(T 2) < 15 * #(T 3) + n; omega
  have hSminus : ∀ k : Fin 3, 15 * #(T (Fin.ofNat 6 k.val)) < 15 * #(T (Fin.ofNat 6 (k.val + 2))) + n := by
    intro k
    let Sk := T (Fin.ofNat 6 k.val) ∪ T (Fin.ofNat 6 (k.val + 3)) ∪ Xp k ∪ Xm (Fin.ofNat 3 (k.val + 2))
    have hSk_ind : G.IsIndepSet (Sk : Set V) := by
      intro u hu v hv _ huv
      have hcol_T : ∀ (i : Fin 6) (x : V), x ∈ T i → c x = Fin.ofNat 3 i.val := by
        intro i x hx; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
        have hne1 : c (w (i - 1)) ≠ c (w (i + 1)) := by rw [hw_col, hw_col]; fin_cases i <;> decide
        have hne2 : c (w (i - 1)) ≠ Fin.ofNat 3 i.val := by rw [hw_col]; fin_cases i <;> decide
        have hne3 : c (w (i + 1)) ≠ Fin.ofNat 3 i.val := by rw [hw_col]; fin_cases i <;> decide
        exact fin3_third hne1 hne2 hne3 (c.valid h1) (c.valid h2)
      have hA_col : ∀ x ∈ T (Fin.ofNat 6 k.val) ∪ T (Fin.ofNat 6 (k.val + 3)) ∪ Xp k, c x = k := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx' | hxp
        · rcases Finset.mem_union.mp hx' with ht1 | ht2
          · have := hcol_T _ x ht1; fin_cases k <;> exact this
          · have := hcol_T _ x ht2; fin_cases k <;> exact this
        · exact (Finset.mem_filter.mp hxp).2.1
      have hno_AB : ∀ x ∈ T (Fin.ofNat 6 k.val) ∪ T (Fin.ofNat 6 (k.val + 3)) ∪ Xp k,
          ∀ y ∈ Xm (Fin.ofNat 3 (k.val + 2)), ¬ G.Adj x y := by
        intro x hx y hy hxy
        obtain ⟨_, hy1, hy2⟩ := (Finset.mem_filter.mp hy).2
        rcases Finset.mem_union.mp hx with hx' | hxp
        · rcases Finset.mem_union.mp hx' with ht1 | ht2
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp ht1).2
            have hwy := (htwin _ x ha hb y).mp hxy
            fin_cases k
            · exact adj_of_two_c6_only G w hdeg2 y 4 1 0 (by decide) (by decide) (by decide) hy1 hy2 hwy.symm
            · exact adj_of_two_c6_only G w hdeg2 y 2 5 1 (by decide) (by decide) (by decide) hy1 hy2 hwy.symm
            · exact adj_of_two_c6_only G w hdeg2 y 3 0 2 (by decide) (by decide) (by decide) hy1 hy2 hwy.symm
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp ht2).2
            have hwy := (htwin _ x ha hb y).mp hxy
            fin_cases k
            · exact adj_of_two_c6_only G w hdeg2 y 4 1 3 (by decide) (by decide) (by decide) hy1 hy2 hwy.symm
            · exact adj_of_two_c6_only G w hdeg2 y 2 5 4 (by decide) (by decide) (by decide) hy1 hy2 hwy.symm
            · exact adj_of_two_c6_only G w hdeg2 y 3 0 5 (by decide) (by decide) (by decide) hy1 hy2 hwy.symm
        · obtain ⟨_, hx1, hx2⟩ := (Finset.mem_filter.mp hxp).2
          fin_cases k
          · exact not_adj_of_cliqueFree_three hTF hxy hy2 hx1
          · exact not_adj_of_cliqueFree_three hTF hxy hy1 hx1
          · exact not_adj_of_cliqueFree_three hTF hxy hy1 hx1
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with huA | huB <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hvA | hvB
      · exact c.valid huv (by rw [hA_col u huA, hA_col v hvA])
      · exact hno_AB u huA v hvB huv
      · exact hno_AB v hvA u huB huv.symm
      · exact c.valid huv (by rw [(Finset.mem_filter.mp huB).2.1, (Finset.mem_filter.mp hvB).2.1])
    have hd1 : Disjoint (T (Fin.ofNat 6 k.val)) (T (Fin.ofNat 6 (k.val + 3))) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hu1).2
      obtain ⟨hc, _⟩ := (Finset.mem_filter.mp hu2).2
      fin_cases k
      · exact adj_of_two_c6_only G w hdeg2 u 5 1 2 (by decide) (by decide) (by decide) ha hb hc
      · exact adj_of_two_c6_only G w hdeg2 u 0 2 3 (by decide) (by decide) (by decide) ha hb hc
      · exact adj_of_two_c6_only G w hdeg2 u 1 3 4 (by decide) (by decide) (by decide) ha hb hc
    have hd2 : Disjoint (T (Fin.ofNat 6 k.val) ∪ T (Fin.ofNat 6 (k.val + 3))) (Xp k) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      obtain ⟨_, hp1, hp2⟩ := (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_union.mp hu1 with ht1 | ht2
      · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp ht1).2
        fin_cases k
        · exact adj_of_two_c6_only G w hdeg2 u 5 1 4 (by decide) (by decide) (by decide) ha hb hp2
        · exact adj_of_two_c6_only G w hdeg2 u 0 2 5 (by decide) (by decide) (by decide) ha hb hp2
        · exact adj_of_two_c6_only G w hdeg2 u 1 3 0 (by decide) (by decide) (by decide) ha hb hp2
      · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp ht2).2
        fin_cases k
        · exact adj_of_two_c6_only G w hdeg2 u 2 4 1 (by decide) (by decide) (by decide) ha hb hp1
        · exact adj_of_two_c6_only G w hdeg2 u 3 5 2 (by decide) (by decide) (by decide) ha hb hp1
        · exact adj_of_two_c6_only G w hdeg2 u 4 0 3 (by decide) (by decide) (by decide) ha hb hp1
    have hd3 : Disjoint (T (Fin.ofNat 6 k.val) ∪ T (Fin.ofNat 6 (k.val + 3)) ∪ Xp k) (Xm (Fin.ofNat 3 (k.val + 2))) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have hcy := (Finset.mem_filter.mp hu2).2.1
      have hcx : c u = k := by
        rcases Finset.mem_union.mp hu1 with hu1' | hxp
        · rcases Finset.mem_union.mp hu1' with ht1 | ht2
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp ht1).2
            have hne1 : c (w (Fin.ofNat 6 k.val - 1)) ≠ c (w (Fin.ofNat 6 k.val + 1)) := by rw [hw_col, hw_col]; fin_cases k <;> decide
            have hne2 : c (w (Fin.ofNat 6 k.val - 1)) ≠ k := by rw [hw_col]; fin_cases k <;> decide
            have hne3 : c (w (Fin.ofNat 6 k.val + 1)) ≠ k := by rw [hw_col]; fin_cases k <;> decide
            exact fin3_third hne1 hne2 hne3 (c.valid ha) (c.valid hb)
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp ht2).2
            have hne1 : c (w (Fin.ofNat 6 (k.val + 3) - 1)) ≠ c (w (Fin.ofNat 6 (k.val + 3) + 1)) := by rw [hw_col, hw_col]; fin_cases k <;> decide
            have hne2 : c (w (Fin.ofNat 6 (k.val + 3) - 1)) ≠ k := by rw [hw_col]; fin_cases k <;> decide
            have hne3 : c (w (Fin.ofNat 6 (k.val + 3) + 1)) ≠ k := by rw [hw_col]; fin_cases k <;> decide
            exact fin3_third hne1 hne2 hne3 (c.valid ha) (c.valid hb)
        · exact (Finset.mem_filter.mp hxp).2.1
      rw [hcx] at hcy; fin_cases k <;> exact absurd hcy (by decide)
    have hcard : #Sk = #(T (Fin.ofNat 6 k.val)) + #(T (Fin.ofNat 6 (k.val + 3))) + #(Xp k) + #(Xm (Fin.ofNat 3 (k.val + 2))) := by
      dsimp only [Sk]
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hlt := hindep (Sk : Set V) hSk_ind
    rw [Set.ncard_coe_finset, hcard] at hlt
    have hnb := hNbhd_card (Fin.ofNat 3 (k.val + 1))
    have hT3 : #(T 3) = #(T 0) := (hT_eq 0).symm
    have hT4 : #(T 4) = #(T 1) := (hT_eq 1).symm
    have hT5 : #(T 5) = #(T 2) := (hT_eq 2).symm
    fin_cases k
    · change 5 * (#(T 0) + #(T 3) + #(Xp 0) + #(Xm 2)) < 2 * n at hlt
      change 3 * (#(T 2) + #(T 0) + #(Xm 2) + #(Xp 0)) = n at hnb
      change 15 * #(T 0) < 15 * #(T 2) + n; omega
    · change 5 * (#(T 1) + #(T 4) + #(Xp 1) + #(Xm 0)) < 2 * n at hlt
      change 3 * (#(T 3) + #(T 1) + #(Xm 0) + #(Xp 1)) = n at hnb
      change 15 * #(T 1) < 15 * #(T 3) + n; omega
    · change 5 * (#(T 2) + #(T 5) + #(Xp 2) + #(Xm 1)) < 2 * n at hlt
      change 3 * (#(T 1) + #(T 5) + #(Xm 1) + #(Xp 2)) = n at hnb
      change 15 * #(T 2) < 15 * #(T 4) + n; omega
  intro i j
  rw [hT_nc i, hT_nc j]
  have hT3 : #(T 3) = #(T 0) := (hT_eq 0).symm
  have hT4 : #(T 4) = #(T 1) := (hT_eq 1).symm
  have hT5 : #(T 5) = #(T 2) := (hT_eq 2).symm
  have hp0 : 15 * #(T 0) < 15 * #(T 1) + n := hSplus 0
  have hp1 : 15 * #(T 1) < 15 * #(T 2) + n := hSplus 1
  have hp2 : 15 * #(T 2) < 15 * #(T 3) + n := hSplus 2
  have hm0 : 15 * #(T 0) < 15 * #(T 2) + n := hSminus 0
  have hm1 : 15 * #(T 1) < 15 * #(T 3) + n := hSminus 1
  have hm2 : 15 * #(T 2) < 15 * #(T 4) + n := hSminus 2
  have hn_pos : 0 < n := by
    have := hwi_deg 0
    have hpos : 0 < (G.neighborSet (w 0)).ncard := by
      rw [Set.ncard_pos]
      exact ⟨w 1, by simpa [SimpleGraph.mem_neighborSet] using hw_adj 0⟩
    omega
  have hfin6 : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
  rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hfin6 j with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma c6_nb_eq {V : Type} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (w : Fin 6 → V)
    (hTF : G.CliqueFree 3)
    (hw_col : ∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val)
    (hw_adj : ∀ i : Fin 6, G.Adj (w i) (w (i + 1)))
    (hdeg2 : ∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard = 2)
    (k : Fin 3) :
    Finset.univ.filter (G.Adj (w (Fin.ofNat 6 k.val))) =
      Finset.univ.filter (fun u => G.Adj u (w (Fin.ofNat 6 k.val - 1 - 1)) ∧ G.Adj u (w (Fin.ofNat 6 k.val - 1 + 1))) ∪
      Finset.univ.filter (fun u => G.Adj u (w (Fin.ofNat 6 k.val + 1 - 1)) ∧ G.Adj u (w (Fin.ofNat 6 k.val + 1 + 1))) ∪
      Finset.univ.filter (fun u => G.Adj u (w (Fin.ofNat 6 k.val)) ∧ G.Adj u (w (Fin.ofNat 6 (k.val + 3)))) := by
  ext u
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hwu
    have huw : G.Adj u (w (Fin.ofNat 6 k.val)) := hwu.symm
    rcases vertex_c6_types G c w hTF hw_col hw_adj hdeg2 u with
      ⟨i, h1, h2, _⟩ | ⟨j, _, h1, h2⟩ | ⟨j, _, h1, h2⟩
    · have hor : Fin.ofNat 6 k.val = i - 1 ∨ Fin.ofNat 6 k.val = i + 1 := by
        by_contra hnot; push Not at hnot
        exact adj_of_two_c6_only G w hdeg2 u (i - 1) (i + 1) _ (by fin_cases i <;> decide) hnot.1 hnot.2 h1 h2 huw
      rcases hor with heq | heq
      · left; right
        have hi : i = Fin.ofNat 6 k.val + 1 := by fin_cases k <;> fin_cases i <;> first | decide | exact absurd heq (by decide)
        subst hi; exact ⟨h1, h2⟩
      · left; left
        have hi : i = Fin.ofNat 6 k.val - 1 := by fin_cases k <;> fin_cases i <;> first | decide | exact absurd heq (by decide)
        subst hi; exact ⟨h1, h2⟩
    · have hor : Fin.ofNat 6 k.val = Fin.ofNat 6 (j.val + 1) ∨ Fin.ofNat 6 k.val = Fin.ofNat 6 (j.val + 4) := by
        by_contra hnot; push Not at hnot
        exact adj_of_two_c6_only G w hdeg2 u _ _ _ (by fin_cases j <;> decide) hnot.1 hnot.2 h1 h2 huw
      right
      fin_cases k <;> fin_cases j <;>
        first | exact ⟨h1, h2⟩ | exact ⟨h2, h1⟩ | (rcases hor with h | h <;> exact absurd h (by decide))
    · have hor : Fin.ofNat 6 k.val = Fin.ofNat 6 (j.val + 2) ∨ Fin.ofNat 6 k.val = Fin.ofNat 6 (j.val + 5) := by
        by_contra hnot; push Not at hnot
        exact adj_of_two_c6_only G w hdeg2 u _ _ _ (by fin_cases j <;> decide) hnot.1 hnot.2 h1 h2 huw
      right
      fin_cases k <;> fin_cases j <;>
        first | exact ⟨h1, h2⟩ | exact ⟨h2, h1⟩ | (rcases hor with h | h <;> exact absurd h (by decide))
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, _⟩)
    · have : (Fin.ofNat 6 k.val - 1 : Fin 6) + 1 = Fin.ofNat 6 k.val := by fin_cases k <;> decide
      rw [this] at h2; exact h2.symm
    · have : (Fin.ofNat 6 k.val + 1 : Fin 6) - 1 = Fin.ofNat 6 k.val := by fin_cases k <;> decide
      rw [this] at h1; exact h1.symm
    · exact h1.symm

private lemma c6_deg_U_J0 {V : Type} [Fintype V]
    (G : SimpleGraph V) (w : Fin 6 → V)
    (hdeg2 : ∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard = 2)
    (htwin : ∀ (i : Fin 6) (u : V), G.Adj u (w (i - 1)) → G.Adj u (w (i + 1)) →
      ∀ v : V, G.Adj u v ↔ G.Adj (w i) v)
    (hT4 : #(Finset.univ.filter (fun u => G.Adj u (w (4 - 1)) ∧ G.Adj u (w (4 + 1)))) =
           #(Finset.univ.filter (fun u => G.Adj u (w (1 - 1)) ∧ G.Adj u (w (1 + 1)))))
    (k : Fin 3) (u : V)
    (hu : u ∈ Finset.univ.filter (fun x => G.Adj x (w (Fin.ofNat 6 k.val)) ∧ G.Adj x (w (Fin.ofNat 6 (k.val + 3))))) :
    #((Finset.univ.filter (fun x => G.Adj x (w (0 - 1)) ∧ G.Adj x (w (0 + 1))) ∪
       Finset.univ.filter (fun x => G.Adj x (w (2 - 1)) ∧ G.Adj x (w (2 + 1))) ∪
       Finset.univ.filter (fun x => G.Adj x (w (4 - 1)) ∧ G.Adj x (w (4 + 1)))).filter (G.Adj u)) =
      #(Finset.univ.filter (fun x => G.Adj x (w (Fin.ofNat 6 k.val - 1)) ∧ G.Adj x (w (Fin.ofNat 6 k.val + 1)))) := by
  let T : Fin 6 → Finset V := fun i =>
    Finset.univ.filter (fun x => G.Adj x (w (i - 1)) ∧ G.Adj x (w (i + 1)))
  let J0 : Finset V := T 0 ∪ T 2 ∪ T 4
  change #(J0.filter (G.Adj u)) = #(T (Fin.ofNat 6 k.val))
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
  have hfilt : J0.filter (G.Adj u) = T (if k = 0 then 0 else if k = 1 then 4 else 2) := by
    ext v
    simp only [J0, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨(hv0 | hv2) | hv4, huv⟩
      · have hv0' := (Finset.mem_filter.mp hv0).2
        have huw0 : G.Adj u (w 0) := ((htwin 0 v hv0'.1 hv0'.2 u).mp huv.symm).symm
        fin_cases k
        · exact hv0
        · exact (adj_of_two_c6_only G w hdeg2 u 1 4 0 (by decide) (by decide) (by decide) h1 h2 huw0).elim
        · exact (adj_of_two_c6_only G w hdeg2 u 2 5 0 (by decide) (by decide) (by decide) h1 h2 huw0).elim
      · have hv2' := (Finset.mem_filter.mp hv2).2
        have huw2 : G.Adj u (w 2) := ((htwin 2 v hv2'.1 hv2'.2 u).mp huv.symm).symm
        fin_cases k
        · exact (adj_of_two_c6_only G w hdeg2 u 0 3 2 (by decide) (by decide) (by decide) h1 h2 huw2).elim
        · exact (adj_of_two_c6_only G w hdeg2 u 1 4 2 (by decide) (by decide) (by decide) h1 h2 huw2).elim
        · exact hv2
      · have hv4' := (Finset.mem_filter.mp hv4).2
        have huw4 : G.Adj u (w 4) := ((htwin 4 v hv4'.1 hv4'.2 u).mp huv.symm).symm
        fin_cases k
        · exact (adj_of_two_c6_only G w hdeg2 u 0 3 4 (by decide) (by decide) (by decide) h1 h2 huw4).elim
        · exact hv4
        · exact (adj_of_two_c6_only G w hdeg2 u 2 5 4 (by decide) (by decide) (by decide) h1 h2 huw4).elim
    · intro hv
      fin_cases k
      · change v ∈ T 0 at hv
        obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨Or.inl (Or.inl hv), ((htwin 0 v ha hb u).mpr h1.symm).symm⟩
      · change v ∈ T 4 at hv
        obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨Or.inr hv, ((htwin 4 v ha hb u).mpr h2.symm).symm⟩
      · change v ∈ T 2 at hv
        obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨Or.inl (Or.inr hv), ((htwin 2 v ha hb u).mpr h1.symm).symm⟩
  rw [hfilt]
  fin_cases k
  · rfl
  · exact hT4
  · rfl

private lemma c6_deg_T_Nb {V : Type} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (w : Fin 6 → V)
    (hTF : G.CliqueFree 3)
    (hw_col : ∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val)
    (hw_adj : ∀ i : Fin 6, G.Adj (w i) (w (i + 1)))
    (hdeg2 : ∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard = 2)
    (htwin : ∀ (i : Fin 6) (u : V), G.Adj u (w (i - 1)) → G.Adj u (w (i + 1)) →
      ∀ v : V, G.Adj u v ↔ G.Adj (w i) v)
    (k : Fin 3) (r : Fin 6) (u : V)
    (hr : r = Fin.ofNat 6 (k.val + 2) ∨ r = Fin.ofNat 6 (k.val + 4))
    (hu : u ∈ Finset.univ.filter (fun x => G.Adj x (w (r - 1)) ∧ G.Adj x (w (r + 1)))) :
    #((Finset.univ.filter (G.Adj (w (Fin.ofNat 6 k.val)))).filter (G.Adj u)) =
      #(Finset.univ.filter (fun x =>
        G.Adj x (w ((if r = Fin.ofNat 6 (k.val + 2) then Fin.ofNat 6 (k.val + 1) else Fin.ofNat 6 (k.val + 5)) - 1)) ∧
        G.Adj x (w ((if r = Fin.ofNat 6 (k.val + 2) then Fin.ofNat 6 (k.val + 1) else Fin.ofNat 6 (k.val + 5)) + 1)))) := by
  let T : Fin 6 → Finset V := fun i =>
    Finset.univ.filter (fun x => G.Adj x (w (i - 1)) ∧ G.Adj x (w (i + 1)))
  let Nb : Fin 6 → Finset V := fun i => Finset.univ.filter (G.Adj (w i))
  change #((Nb (Fin.ofNat 6 k.val)).filter (G.Adj u)) =
    #(T (if r = Fin.ofNat 6 (k.val + 2) then Fin.ofNat 6 (k.val + 1) else Fin.ofNat 6 (k.val + 5)))
  have hT_adj_T : ∀ (i j : Fin 6) (x : V), x ∈ T i → ∀ y ∈ T j, G.Adj x y ↔ G.Adj (w i) (w j) := by
    intro i j x hx y hy
    obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hc, hd⟩ := (Finset.mem_filter.mp hy).2
    rw [htwin i x ha hb y, G.adj_comm, htwin j y hc hd (w i), G.adj_comm]
  have hwi_adj_iff : ∀ i j : Fin 6, G.Adj (w i) (w j) ↔ (j = i + 1 ∨ j = i - 1) := by
    intro i j
    constructor
    · intro hij
      by_contra hnot; push Not at hnot
      have h1 : G.Adj (w i) (w (i - 1)) := by
        have h := hw_adj (i - 1)
        rw [show (i - 1 : Fin 6) + 1 = i by fin_cases i <;> decide] at h
        exact h.symm
      exact adj_of_two_c6_only G w hdeg2 (w i) (i - 1) (i + 1) j
        (by fin_cases i <;> decide) hnot.2 hnot.1 h1 (hw_adj i) hij
    · rintro (rfl | rfl)
      · exact hw_adj i
      · have := hw_adj (i - 1)
        rw [show (i - 1 : Fin 6) + 1 = i by fin_cases i <;> decide] at this
        exact this.symm
  obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hu).2
  have hnb_k : Nb (Fin.ofNat 6 k.val) =
      T (Fin.ofNat 6 k.val - 1) ∪ T (Fin.ofNat 6 k.val + 1) ∪
      Finset.univ.filter (fun x => G.Adj x (w (Fin.ofNat 6 k.val)) ∧ G.Adj x (w (Fin.ofNat 6 (k.val + 3)))) :=
    c6_nb_eq G c w hTF hw_col hw_adj hdeg2 k
  have hfilt : (Nb (Fin.ofNat 6 k.val)).filter (G.Adj u) =
      T (if r = Fin.ofNat 6 (k.val + 2) then Fin.ofNat 6 (k.val + 1) else Fin.ofNat 6 (k.val + 5)) := by
    ext v
    rw [Finset.mem_filter, hnb_k]
    simp only [Finset.mem_union]
    constructor
    · rintro ⟨(hv1 | hv2) | hvu, huv⟩
      · have hadj := (hT_adj_T r _ u hu v hv1).mp huv
        rw [hwi_adj_iff] at hadj
        rcases hr with rfl | rfl
        · fin_cases k <;> exact absurd hadj (by decide)
        · fin_cases k <;> exact hv1
      · have hadj := (hT_adj_T r _ u hu v hv2).mp huv
        rw [hwi_adj_iff] at hadj
        rcases hr with rfl | rfl
        · fin_cases k <;> exact hv2
        · fin_cases k <;> exact absurd hadj (by decide)
      · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hvu).2
        have hwr := (htwin r u ha hb v).mp huv
        rcases hr with rfl | rfl <;> fin_cases k <;>
          exact (adj_of_two_c6_only G w hdeg2 v _ _ _ (by decide) (by decide) (by decide) h1 h2 hwr.symm).elim
    · intro hv
      rcases hr with rfl | rfl
      · simp only [↓reduceIte] at hv
        have hv' : v ∈ T (Fin.ofNat 6 k.val + 1) := by fin_cases k <;> exact hv
        refine ⟨Or.inl (Or.inr hv'), (hT_adj_T _ _ u hu v hv').mpr ?_⟩
        rw [hwi_adj_iff]; fin_cases k <;> decide
      · have hne : Fin.ofNat 6 (k.val + 4) ≠ Fin.ofNat 6 (k.val + 2) := by fin_cases k <;> decide
        simp only [hne, ↓reduceIte] at hv
        have hv' : v ∈ T (Fin.ofNat 6 k.val - 1) := by fin_cases k <;> exact hv
        refine ⟨Or.inl (Or.inl hv'), (hT_adj_T _ _ u hu v hv').mpr ?_⟩
        rw [hwi_adj_iff]; fin_cases k <;> decide
  rw [hfilt]

private lemma elim_large_twins {V : Type} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (w : Fin 6 → V)
    (hTF : G.CliqueFree 3)
    (hn12 : 12 ≤ Fintype.card V) (h6 : 6 ∣ Fintype.card V)
    (hw_col : ∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val)
    (hw_adj : ∀ i : Fin 6, G.Adj (w i) (w (i + 1)))
    (hwi_deg : ∀ i : Fin 6, 3 * (G.neighborSet (w i)).ncard = Fintype.card V)
    (hdeg2 : ∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard = 2)
    (hTsym : ∀ i : Fin 6,
      {u : V | G.Adj u (w (i - 1)) ∧ G.Adj u (w (i + 1))}.ncard =
        {u : V | G.Adj u (w (i + 2)) ∧ G.Adj u (w (i + 4))}.ncard)
    (htwin : ∀ (i : Fin 6) (u : V), G.Adj u (w (i - 1)) → G.Adj u (w (i + 1)) →
      ∀ v : V, G.Adj u v ↔ G.Adj (w i) v)
    (hindep : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    (∃ i j : Fin 3, i ≠ j ∧
      6 * ({u : V | G.Adj u (w (Fin.ofNat 6 i.val - 1)) ∧ G.Adj u (w (Fin.ofNat 6 i.val + 1))}.ncard +
           {u : V | G.Adj u (w (Fin.ofNat 6 j.val - 1)) ∧ G.Adj u (w (Fin.ofNat 6 j.val + 1))}.ncard) < Fintype.card V) ∧
    60 * ({u : V | G.Adj u (w (0 - 1)) ∧ G.Adj u (w (0 + 1))}.ncard +
          {u : V | G.Adj u (w (1 - 1)) ∧ G.Adj u (w (1 + 1))}.ncard +
          {u : V | G.Adj u (w (2 - 1)) ∧ G.Adj u (w (2 + 1))}.ncard) < 19 * Fintype.card V := by
  set n := Fintype.card V
  let T : Fin 6 → Finset V := fun i =>
    Finset.univ.filter (fun u => G.Adj u (w (i - 1)) ∧ G.Adj u (w (i + 1)))
  let U : Fin 3 → Finset V := fun k =>
    Finset.univ.filter (fun u => G.Adj u (w (Fin.ofNat 6 k.val)) ∧ G.Adj u (w (Fin.ofNat 6 (k.val + 3))))
  let Nb : Fin 6 → Finset V := fun i => Finset.univ.filter (G.Adj (w i))
  let J0 : Finset V := T 0 ∪ T 2 ∪ T 4
  have hT_nc : ∀ i : Fin 6, {u : V | G.Adj u (w (i - 1)) ∧ G.Adj u (w (i + 1))}.ncard = #(T i) := fun i => by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext u; simp [T]
  have hT_eq : ∀ i : Fin 6, #(T i) = #(T (i + 3)) := fun i => by
    have h := hTsym i; rw [hT_nc i] at h
    have h2 : {u : V | G.Adj u (w (i + 2)) ∧ G.Adj u (w (i + 4))}.ncard = #(T (i + 3)) := by
      have hm1 : (i + 3 : Fin 6) - 1 = i + 2 := by fin_cases i <;> decide
      have hp1 : (i + 3 : Fin 6) + 1 = i + 4 := by fin_cases i <;> decide
      rw [← hT_nc (i + 3), hm1, hp1]
    omega
  have hT_ind : ∀ i : Fin 6, G.IsIndepSet ((T i) : Set V) := by
    intro i u hu v hv _ huv
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.1
    exact not_adj_of_cliqueFree_three hTF h1.symm huv h2.symm
  have hU_ind : ∀ k : Fin 3, G.IsIndepSet ((U k) : Set V) := by
    intro k u hu v hv _ huv
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.1
    exact not_adj_of_cliqueFree_three hTF h1.symm huv h2.symm
  have hNb_ind : ∀ i : Fin 6, G.IsIndepSet ((Nb i) : Set V) := by
    intro i u hu v hv _ huv
    exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2 huv
      (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
  have hNb_card : ∀ i : Fin 6, 3 * #(Nb i) = n := fun i => by
    have h := hwi_deg i
    rw [Set.ncard_eq_toFinset_card'] at h
    have heq : #(Nb i) = #(G.neighborSet (w i)).toFinset := by
      congr 1; ext u; simp [Nb, SimpleGraph.mem_neighborSet]
    omega
  have hT_adj_T : ∀ (i j : Fin 6) (u : V), u ∈ T i → ∀ v ∈ T j, G.Adj u v ↔ G.Adj (w i) (w j) := by
    intro i j u hu v hv
    obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hc, hd⟩ := (Finset.mem_filter.mp hv).2
    rw [htwin i u ha hb v, G.adj_comm, htwin j v hc hd (w i), G.adj_comm]
  have hwi_adj_iff : ∀ i j : Fin 6, G.Adj (w i) (w j) ↔ (j = i + 1 ∨ j = i - 1) := by
    intro i j
    constructor
    · intro hij
      by_contra hnot; push Not at hnot
      have h1 : G.Adj (w i) (w (i - 1)) := by
        have h := hw_adj (i - 1)
        rw [show (i - 1 : Fin 6) + 1 = i by fin_cases i <;> decide] at h
        exact h.symm
      exact adj_of_two_c6_only G w hdeg2 (w i) (i - 1) (i + 1) j
        (by fin_cases i <;> decide) hnot.2 hnot.1 h1 (hw_adj i) hij
    · rintro (rfl | rfl)
      · exact hw_adj i
      · have := hw_adj (i - 1)
        rw [show (i - 1 : Fin 6) + 1 = i by fin_cases i <;> decide] at this
        exact this.symm
  have hT_disj : ∀ i j : Fin 6, i ≠ j → Disjoint (T i) (T j) := by
    intro i j hij
    rw [Finset.disjoint_left]; intro u hui huj
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hui).2
    obtain ⟨h3, h4⟩ := (Finset.mem_filter.mp huj).2
    have hdiff : j - 1 ≠ i - 1 ∧ j - 1 ≠ i + 1 ∨ j + 1 ≠ i - 1 ∧ j + 1 ≠ i + 1 := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
    rcases hdiff with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact adj_of_two_c6_only G w hdeg2 u (i - 1) (i + 1) (j - 1) (by fin_cases i <;> decide) ha hb h1 h2 h3
    · exact adj_of_two_c6_only G w hdeg2 u (i - 1) (i + 1) (j + 1) (by fin_cases i <;> decide) ha hb h1 h2 h4
  have hU_disj : ∀ a b : Fin 3, a ≠ b → Disjoint (U a) (U b) := by
    intro a b hab
    rw [Finset.disjoint_left]; intro u hua hub
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hua).2
    obtain ⟨h3, _⟩ := (Finset.mem_filter.mp hub).2
    exact adj_of_two_c6_only G w hdeg2 u _ _ _
      (by fin_cases a <;> decide) (by fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide)
      (by fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide) h1 h2 h3
  have hT_disj_U : ∀ (i : Fin 6) (k : Fin 3), Disjoint (T i) (U k) := by
    intro i k
    rw [Finset.disjoint_left]; intro u hui huk
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hui).2
    obtain ⟨h3, h4⟩ := (Finset.mem_filter.mp huk).2
    have hdiff : (Fin.ofNat 6 k.val ≠ i - 1 ∧ Fin.ofNat 6 k.val ≠ i + 1) ∨
        (Fin.ofNat 6 (k.val + 3) ≠ i - 1 ∧ Fin.ofNat 6 (k.val + 3) ≠ i + 1) := by
      fin_cases i <;> fin_cases k <;> decide
    rcases hdiff with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact adj_of_two_c6_only G w hdeg2 u (i - 1) (i + 1) _ (by fin_cases i <;> decide) ha hb h1 h2 h3
    · exact adj_of_two_c6_only G w hdeg2 u (i - 1) (i + 1) _ (by fin_cases i <;> decide) ha hb h1 h2 h4
  -- Nb k = T (k-1) ∪ T (k+1) ∪ U k (for k : Fin 3)
  have hNb_eq : ∀ k : Fin 3, Nb (Fin.ofNat 6 k.val) =
      T (Fin.ofNat 6 k.val - 1) ∪ T (Fin.ofNat 6 k.val + 1) ∪ U k :=
    fun k => c6_nb_eq G c w hTF hw_col hw_adj hdeg2 k
  have hT3 : #(T 3) = #(T 0) := (hT_eq 0).symm
  have hT4 : #(T 4) = #(T 1) := (hT_eq 1).symm
  have hT5 : #(T 5) = #(T 2) := (hT_eq 2).symm
  have hU_card : ∀ k : Fin 3,
      3 * (#(T (Fin.ofNat 6 (k.val + 1))) + #(T (Fin.ofNat 6 (k.val + 2))) + #(U k)) = n := by
    intro k
    have hnb := hNb_card (Fin.ofNat 6 k.val)
    rw [hNb_eq k,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hT_disj_U _ _, hT_disj_U _ _⟩),
        Finset.card_union_of_disjoint (hT_disj _ _ (by fin_cases k <;> decide))] at hnb
    fin_cases k
    · change 3 * (#(T 5) + #(T 1) + #(U 0)) = n at hnb
      change 3 * (#(T 1) + #(T 2) + #(U 0)) = n; omega
    · change 3 * (#(T 0) + #(T 2) + #(U 1)) = n at hnb
      change 3 * (#(T 2) + #(T 3) + #(U 1)) = n; omega
    · change 3 * (#(T 1) + #(T 3) + #(U 2)) = n at hnb
      change 3 * (#(T 3) + #(T 4) + #(U 2)) = n; omega
  -- J0 = T 0 ∪ T 2 ∪ T 4 is independent of card t0 + t1 + t2
  have hJ0_card : #J0 = #(T 0) + #(T 1) + #(T 2) := by
    dsimp only [J0]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hT_disj 0 4 (by decide), hT_disj 2 4 (by decide)⟩),
        Finset.card_union_of_disjoint (hT_disj 0 2 (by decide))]
    omega
  have hJ0_ind : G.IsIndepSet (J0 : Set V) := by
    intro u hu v hv _ huv
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with hu02 | hu4 <;>
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hv02 | hv4
    · rcases Finset.mem_union.mp hu02 with hu0 | hu2 <;> rcases Finset.mem_union.mp hv02 with hv0 | hv2
      · exact hT_ind 0 hu0 hv0 (G.ne_of_adj huv) huv
      · exact absurd ((hT_adj_T 0 2 u hu0 v hv2).mp huv) (by rw [hwi_adj_iff]; decide)
      · exact absurd ((hT_adj_T 2 0 u hu2 v hv0).mp huv) (by rw [hwi_adj_iff]; decide)
      · exact hT_ind 2 hu2 hv2 (G.ne_of_adj huv) huv
    · rcases Finset.mem_union.mp hu02 with hu0 | hu2
      · exact absurd ((hT_adj_T 0 4 u hu0 v hv4).mp huv) (by rw [hwi_adj_iff]; decide)
      · exact absurd ((hT_adj_T 2 4 u hu2 v hv4).mp huv) (by rw [hwi_adj_iff]; decide)
    · rcases Finset.mem_union.mp hv02 with hv0 | hv2
      · exact absurd ((hT_adj_T 4 0 u hu4 v hv0).mp huv) (by rw [hwi_adj_iff]; decide)
      · exact absurd ((hT_adj_T 4 2 u hu4 v hv2).mp huv) (by rw [hwi_adj_iff]; decide)
    · exact hT_ind 4 hu4 hv4 (G.ne_of_adj huv) huv
  have hdeg_U_J0 : ∀ (k : Fin 3) (u : V), u ∈ U k →
      #(J0.filter (G.Adj u)) = #(T (Fin.ofNat 6 k.val)) :=
    fun k u hu => c6_deg_U_J0 G w hdeg2 htwin hT4 k u hu
  have hdeg_T_Nb : ∀ (k : Fin 3) (r : Fin 6) (u : V),
      (r = Fin.ofNat 6 (k.val + 2) ∨ r = Fin.ofNat 6 (k.val + 4)) → u ∈ T r →
      #((Nb (Fin.ofNat 6 k.val)).filter (G.Adj u)) =
        #(T (if r = Fin.ofNat 6 (k.val + 2) then Fin.ofNat 6 (k.val + 1) else Fin.ofNat 6 (k.val + 5))) :=
    fun k r u hr hu => c6_deg_T_Nb G c w hTF hw_col hw_adj hdeg2 htwin k r u hr hu
  -- Instantiate elim_large_twins_core cleanly without nested fin_cases!
  have hU0 : 3 * (#(T 1) + #(T 2) + #(U 0)) = n := hU_card 0
  have hU1 : 3 * (#(T 2) + #(T 0) + #(U 1)) = n := by have h := hU_card 1; change 3 * (#(T 2) + #(T 3) + #(U 1)) = n at h; omega
  have hU2 : 3 * (#(T 0) + #(T 1) + #(U 2)) = n := by have h := hU_card 2; change 3 * (#(T 3) + #(T 4) + #(U 2)) = n at h; omega
  have hcall : ∀ (a b c_idx : Fin 3) (rA rB : Fin 6), a ≠ b → b ≠ c_idx → a ≠ c_idx →
      #(T (Fin.ofNat 6 a.val)) ≤ #(T (Fin.ofNat 6 b.val)) →
      #(T (Fin.ofNat 6 b.val)) ≤ #(T (Fin.ofNat 6 c_idx.val)) →
      #(T rA) = #(T (Fin.ofNat 6 a.val)) →
      #(T rB) = #(T (Fin.ofNat 6 b.val)) →
      #J0 = #(T (Fin.ofNat 6 a.val)) + #(T (Fin.ofNat 6 b.val)) + #(T (Fin.ofNat 6 c_idx.val)) →
      3 * (#(T (Fin.ofNat 6 b.val)) + #(T (Fin.ofNat 6 c_idx.val)) + #(U a)) = n →
      3 * (#(T (Fin.ofNat 6 c_idx.val)) + #(T (Fin.ofNat 6 a.val)) + #(U b)) = n →
      3 * (#(T (Fin.ofNat 6 a.val)) + #(T (Fin.ofNat 6 b.val)) + #(U c_idx)) = n →
      (rA = Fin.ofNat 6 (c_idx.val + 2) ∨ rA = Fin.ofNat 6 (c_idx.val + 4)) →
      (rB = Fin.ofNat 6 (c_idx.val + 2) ∨ rB = Fin.ofNat 6 (c_idx.val + 4)) →
      rA ≠ rB →
      #(T (if rA = Fin.ofNat 6 (c_idx.val + 2) then Fin.ofNat 6 (c_idx.val + 1) else Fin.ofNat 6 (c_idx.val + 5))) =
        #(T (Fin.ofNat 6 b.val)) →
      #(T (if rB = Fin.ofNat 6 (c_idx.val + 2) then Fin.ofNat 6 (c_idx.val + 1) else Fin.ofNat 6 (c_idx.val + 5))) =
        #(T (Fin.ofNat 6 a.val)) →
      6 * (#(T (Fin.ofNat 6 a.val)) + #(T (Fin.ofNat 6 b.val))) < n := by
    intro a b c_idx rA rB hab hbc hac hle1 hle2 hrA_c hrB_c hJ_c hUa_c hUb_c hUc_c
      hrA_in hrB_in hrAB hrA_nb hrB_nb
    have hnot_nb : ∀ r : Fin 6, (r = Fin.ofNat 6 (c_idx.val + 2) ∨ r = Fin.ofNat 6 (c_idx.val + 4)) →
        Fin.ofNat 6 c_idx.val - 1 ≠ r ∧ Fin.ofNat 6 c_idx.val + 1 ≠ r := by
      intro r hr; rcases hr with rfl | rfl <;> fin_cases c_idx <;> decide
    apply elim_large_twins_core G hTF h6 hn12 hindep hH
      (Nb (Fin.ofNat 6 c_idx.val)) (T rA) (T rB) J0 (U a) (U b) (U c_idx)
      #(T (Fin.ofNat 6 a.val)) #(T (Fin.ofNat 6 b.val)) #(T (Fin.ofNat 6 c_idx.val))
      hle1 hle2 hrA_c hrB_c (hNb_card _) hJ_c hUa_c hUb_c hUc_c
      (hNb_ind _) (hT_ind _) (hT_ind _) hJ0_ind (hU_ind _) (hU_ind _) (hU_ind _)
    · rw [hNb_eq c_idx]
      exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨hT_disj _ _ (hnot_nb rA hrA_in).1, hT_disj _ _ (hnot_nb rA hrA_in).2⟩, (hT_disj_U _ _).symm⟩
    · rw [hNb_eq c_idx]
      exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨hT_disj _ _ (hnot_nb rB hrB_in).1, hT_disj _ _ (hnot_nb rB hrB_in).2⟩, (hT_disj_U _ _).symm⟩
    · exact hT_disj _ _ hrAB
    · intro u hu v hv huv
      have hadj := (hT_adj_T rA rB u hu v hv).mp huv
      rw [hwi_adj_iff] at hadj
      rcases hrA_in with rfl | rfl <;> rcases hrB_in with rfl | rfl
      · exact hrAB rfl
      · fin_cases c_idx <;> exact absurd hadj (by decide)
      · fin_cases c_idx <;> exact absurd hadj (by decide)
      · exact hrAB rfl
    · intro u hu; rw [hdeg_T_Nb c_idx rA u hrA_in hu, hrA_nb]
    · intro u hu; rw [hdeg_T_Nb c_idx rB u hrB_in hu, hrB_nb]
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hT_disj_U 0 a, hT_disj_U 2 a⟩, hT_disj_U 4 a⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hT_disj_U 0 b, hT_disj_U 2 b⟩, hT_disj_U 4 b⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hT_disj_U 0 c_idx, hT_disj_U 2 c_idx⟩, hT_disj_U 4 c_idx⟩
    · exact hU_disj a b hab
    · exact hU_disj a c_idx hac
    · exact hU_disj b c_idx hbc
    · exact hdeg_U_J0 a
    · exact hdeg_U_J0 b
    · exact hdeg_U_J0 c_idx
  have hgap := shifted_colorings_twin_gap G c w hTF hw_col hw_adj hwi_deg hdeg2 hTsym htwin hindep
  have hg01 := hgap 0 1; have hg02 := hgap 0 2; have hg10 := hgap 1 0
  have hg12 := hgap 1 2; have hg20 := hgap 2 0; have hg21 := hgap 2 1
  rw [hT_nc 0, hT_nc 1] at hg01 hg10
  rw [hT_nc 0, hT_nc 2] at hg02 hg20
  rw [hT_nc 1, hT_nc 2] at hg12 hg21
  have h01_or := le_total #(T 0) #(T 1)
  have h02_or := le_total #(T 0) #(T 2)
  have h12_or := le_total #(T 1) #(T 2)
  have hU0' : 3 * (#(T 2) + #(T 1) + #(U 0)) = n := by rw [add_comm #(T 2) #(T 1)]; exact hU0
  have hU1' : 3 * (#(T 0) + #(T 2) + #(U 1)) = n := by rw [add_comm #(T 0) #(T 2)]; exact hU1
  have hU2' : 3 * (#(T 1) + #(T 0) + #(U 2)) = n := by rw [add_comm #(T 1) #(T 0)]; exact hU2
  have hJ0_021 : #J0 = #(T 0) + #(T 2) + #(T 1) := by rw [hJ0_card]; ring
  have hJ0_201 : #J0 = #(T 2) + #(T 0) + #(T 1) := by rw [hJ0_card]; ring
  have hJ0_102 : #J0 = #(T 1) + #(T 0) + #(T 2) := by rw [hJ0_card]; ring
  have hJ0_120 : #J0 = #(T 1) + #(T 2) + #(T 0) := by rw [hJ0_card]; ring
  have hJ0_210 : #J0 = #(T 2) + #(T 1) + #(T 0) := by rw [hJ0_card]; ring
  have hmain : (∃ i j : Fin 3, i ≠ j ∧ 6 * (#(T (Fin.ofNat 6 i.val)) + #(T (Fin.ofNat 6 j.val))) < n) ∧
      60 * (#(T 0) + #(T 1) + #(T 2)) < 19 * n := by
    rcases h01_or with h01 | h10
    · rcases h12_or with h12 | h21
      · have h : 6 * (#(T 0) + #(T 1)) < n :=
          hcall 0 1 2 0 4 (by decide) (by decide) (by decide) h01 h12 rfl hT4
            hJ0_card hU0 hU1 hU2 (by decide) (by decide) (by decide)
            (by change #(T 1) = #(T 1); rfl) (by change #(T 3) = #(T 0); exact hT3)
        exact ⟨⟨0, 1, by decide, h⟩, by omega⟩
      · rcases h02_or with h02 | h20
        · have h : 6 * (#(T 0) + #(T 2)) < n :=
            hcall 0 2 1 3 5 (by decide) (by decide) (by decide) h02 h21 hT3 hT5
              hJ0_021 hU0' hU2' hU1' (by decide) (by decide) (by decide)
              (by change #(T 2) = #(T 2); rfl) (by change #(T 0) = #(T 0); rfl)
          exact ⟨⟨0, 2, by decide, h⟩, by omega⟩
        · have h : 6 * (#(T 2) + #(T 0)) < n :=
            hcall 2 0 1 5 3 (by decide) (by decide) (by decide) h20 h01 hT5 hT3
              hJ0_201 hU2 hU0 hU1 (by decide) (by decide) (by decide)
              (by change #(T 0) = #(T 0); rfl) (by change #(T 2) = #(T 2); rfl)
          exact ⟨⟨2, 0, by decide, h⟩, by omega⟩
    · rcases h02_or with h02 | h20
      · have h : 6 * (#(T 1) + #(T 0)) < n :=
          hcall 1 0 2 4 0 (by decide) (by decide) (by decide) h10 h02 hT4 rfl
            hJ0_102 hU1' hU0' hU2' (by decide) (by decide) (by decide)
            (by change #(T 3) = #(T 0); exact hT3) (by change #(T 1) = #(T 1); rfl)
        exact ⟨⟨1, 0, by decide, h⟩, by omega⟩
      · rcases h12_or with h12 | h21
        · have h : 6 * (#(T 1) + #(T 2)) < n :=
            hcall 1 2 0 4 2 (by decide) (by decide) (by decide) h12 h20 hT4 rfl
              hJ0_120 hU1 hU2 hU0 (by decide) (by decide) (by decide)
              (by change #(T 5) = #(T 2); exact hT5) (by change #(T 1) = #(T 1); rfl)
          exact ⟨⟨1, 2, by decide, h⟩, by omega⟩
        · have h : 6 * (#(T 2) + #(T 1)) < n :=
            hcall 2 1 0 2 4 (by decide) (by decide) (by decide) h21 h10 rfl hT4
              hJ0_210 hU2' hU1' hU0' (by decide) (by decide) (by decide)
              (by change #(T 1) = #(T 1); rfl) (by change #(T 5) = #(T 2); exact hT5)
          exact ⟨⟨2, 1, by decide, h⟩, by omega⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨i, j, hij, hlt⟩ := hmain.1
    exact ⟨i, j, hij, by rwa [hT_nc, hT_nc]⟩
  · rw [hT_nc 0, hT_nc 1, hT_nc 2]; exact hmain.2

-- ============================================================================
-- Section 4: Closure of X_+ and X_- under maximality & Andrásfai/Nested-C6 split
-- ============================================================================

private lemma X_plus_closed {V : Type} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (w : Fin 6 → V)
    (hTF : G.CliqueFree 3)
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)
    (hw_col : ∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val)
    (hw_adj : ∀ i : Fin 6, G.Adj (w i) (w (i + 1)))
    (hdeg2 : ∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard = 2)
    (htwin : ∀ (i : Fin 6) (u : V), G.Adj u (w (i - 1)) → G.Adj u (w (i + 1)) →
      ∀ v : V, G.Adj u v ↔ G.Adj (w i) v)
    (u v : V)
    (hu : ∃ j : Fin 3, c u = j ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 1))) ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 4))))
    (hv : ∃ j : Fin 3, c v = j ∧ G.Adj v (w (Fin.ofNat 6 (j.val + 1))) ∧ G.Adj v (w (Fin.ofNat 6 (j.val + 4))))
    (hcuv : c u ≠ c v) (hna : ¬ G.Adj u v) :
    ∃ z : V,
      (∃ j : Fin 3, c z = j ∧ G.Adj z (w (Fin.ofNat 6 (j.val + 1))) ∧ G.Adj z (w (Fin.ofNat 6 (j.val + 4)))) ∧
      G.Adj u z ∧ G.Adj v z := by
  obtain ⟨ju, hcu, hu1, hu4⟩ := hu
  obtain ⟨jv, hcv, hv1, hv4⟩ := hv
  obtain ⟨z, huz, hvz⟩ := hmax u v hcuv hna
  have hne_ju_jv : ju ≠ jv := fun h => hcuv (by rw [hcu, hcv, h])
  have hcz_ne_u : c z ≠ ju := fun h => c.valid huz (by rw [hcu, h])
  have hcz_ne_v : c z ≠ jv := fun h => c.valid hvz (by rw [hcv, h])
  refine ⟨z, ?_, huz, hvz⟩
  rcases vertex_c6_types G c w hTF hw_col hw_adj hdeg2 z with
    ⟨i, hi1, hi2, hci⟩ | hz_p | ⟨jz, hcz, hz1, hz2⟩
  · -- z ∈ T_i: then Adj z u ↔ Adj (w i) u and Adj z v ↔ Adj (w i) v!
    have hwu : G.Adj (w i) u := (htwin i z hi1 hi2 u).mp huz.symm
    have hwv : G.Adj (w i) v := (htwin i z hi1 hi2 v).mp hvz.symm
    -- One of ju, jv has i ∉ {j+1, j+4}, contradiction with adj_of_two_c6_only!
    fin_cases ju <;> fin_cases jv <;> fin_cases i <;>
      first
      | exact (hne_ju_jv rfl).elim
      | exact (hcz_ne_u (by rw [hci]; decide)).elim
      | exact (hcz_ne_v (by rw [hci]; decide)).elim
      | exact (adj_of_two_c6_only G w hdeg2 u _ _ _ (by decide) (by decide) (by decide) hu1 hu4 hwu.symm).elim
      | exact (adj_of_two_c6_only G w hdeg2 v _ _ _ (by decide) (by decide) (by decide) hv1 hv4 hwv.symm).elim
  · exact hz_p
  · -- z ∈ X_{jz, -}: shares a C6 neighbor with either u or v, forming a triangle!
    have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases hfin3 ju with rfl | rfl | rfl <;>
    rcases hfin3 jv with rfl | rfl | rfl <;>
    rcases hfin3 jz with rfl | rfl | rfl <;>
      first
      | exact (hne_ju_jv rfl).elim
      | exact (hcz_ne_u hcz).elim
      | exact (hcz_ne_v hcz).elim
      | exact (not_adj_of_cliqueFree_three hTF huz hz1 hu1).elim
      | exact (not_adj_of_cliqueFree_three hTF huz hz2 hu1).elim
      | exact (not_adj_of_cliqueFree_three hTF huz hz1 hu4).elim
      | exact (not_adj_of_cliqueFree_three hTF huz hz2 hu4).elim
      | exact (not_adj_of_cliqueFree_three hTF hvz hz1 hv1).elim
      | exact (not_adj_of_cliqueFree_three hTF hvz hz2 hv1).elim

private lemma hom_andrasfai_on_subset {V : Type} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (S : Set V)
    (hTF : G.CliqueFree 3)
    (hSmax : ∀ u v : V, u ∈ S → v ∈ S → c u ≠ c v → ¬ G.Adj u v →
      ∃ z : V, z ∈ S ∧ G.Adj u z ∧ G.Adj v z)
    (hno2K2 : ∀ c1 c2 : Fin 3, c1 ≠ c2 →
      ∀ x1 x2 y1 y2 : V, x1 ∈ S → x2 ∈ S → y1 ∈ S → y2 ∈ S →
        c x1 = c1 → c x2 = c1 → c y1 = c2 → c y2 = c2 →
        G.Adj x1 y1 → G.Adj x2 y2 → ¬ G.Adj x1 y2 → ¬ G.Adj x2 y1 → False) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (φ : V → Fin (3 * d - 1)),
      ∀ u v : V, u ∈ S → v ∈ S → G.Adj u v →
        d ≤ ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) ∧
        ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) < 2 * d := by
  let H := G.induce S
  have hHTF : H.CliqueFree 3 := by
    intro t ht
    apply hTF (t.map ⟨Subtype.val, Subtype.val_injective⟩)
    refine ⟨?_, by simp [ht.card_eq]⟩
    intro x hx y hy hne
    rw [Finset.coe_map, Set.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ht.1 ha hb (fun h => hne (congrArg Subtype.val h))
  obtain ⟨d, hd, φS, hφS⟩ :=
    hom_andrasfai_of_no_induced_twoK2_between_colors H (fun x => c x.val) hHTF
      (fun u v huv => c.valid huv)
      (fun u v hc hna => by
        obtain ⟨z, hzS, huz, hvz⟩ := hSmax u.val v.val u.2 v.2 hc hna
        exact ⟨⟨z, hzS⟩, huz, hvz⟩)
      (fun c1 c2 hne x1 x2 y1 y2 hx1 hx2 hy1 hy2 h1 h2 h3 h4 =>
        hno2K2 c1 c2 hne x1.val x2.val y1.val y2.val x1.2 x2.2 y1.2 y2.2 hx1 hx2 hy1 hy2 h1 h2 h3 h4)
  refine ⟨d, hd, fun v => if hv : v ∈ S then φS ⟨v, hv⟩ else ⟨0, by omega⟩, ?_⟩
  intro u v hu hv huv
  simp only [dif_pos hu, dif_pos hv]
  exact hφS ⟨u, hu⟩ ⟨v, hv⟩ huv

private lemma nested_c6_of_twoK2 {V : Type} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (S : Set V)
    (hSmax : ∀ u v : V, u ∈ S → v ∈ S → c u ≠ c v → ¬ G.Adj u v →
      ∃ z : V, z ∈ S ∧ G.Adj u z ∧ G.Adj v z)
    (c1 c2 : Fin 3) (hne : c1 ≠ c2)
    (x1 x2 y1 y2 : V) (hx1 : x1 ∈ S) (hx2 : x2 ∈ S) (hy1 : y1 ∈ S) (hy2 : y2 ∈ S)
    (hcx1 : c x1 = c1) (hcx2 : c x2 = c1) (hcy1 : c y1 = c2) (hcy2 : c y2 = c2)
    (h11 : G.Adj x1 y1) (h22 : G.Adj x2 y2) (hn12 : ¬ G.Adj x1 y2) (hn21 : ¬ G.Adj x2 y1) :
    ∃ w' : Fin 6 → V,
      (∀ i : Fin 6, w' i ∈ S) ∧
      (∀ i : Fin 6, c (w' i) = Fin.ofNat 3 i.val) ∧
      (∀ i : Fin 6, G.Adj (w' i) (w' (i + 1))) := by
  obtain ⟨z1, hz1S, hx1z1, hy2z1⟩ := hSmax x1 y2 hx1 hy2 (by rw [hcx1, hcy2]; exact hne) hn12
  obtain ⟨z2, hz2S, hx2z2, hy1z2⟩ := hSmax x2 y1 hx2 hy1 (by rw [hcx2, hcy1]; exact hne) hn21
  have hcz1_1 : c z1 ≠ c1 := fun h => c.valid hx1z1 (by rw [hcx1, h])
  have hcz1_2 : c z1 ≠ c2 := fun h => c.valid hy2z1 (by rw [hcy2, h])
  have hcz2_1 : c z2 ≠ c1 := fun h => c.valid hx2z2 (by rw [hcx2, h])
  have hcz2_2 : c z2 ≠ c2 := fun h => c.valid hy1z2 (by rw [hcy1, h])
  -- 6-cycle: x1 - y1 - z2 - x2 - y2 - z1 - x1 with colors c1, c2, c3, c1, c2, c3
  -- Place vertices in Fin 6 order matching Fin.ofNat 3 i.val!
  fin_cases c1 <;> fin_cases c2
  · exact (hne rfl).elim
  · -- c1=0, c2=1, c3=2: 0↦x1, 1↦y1, 2↦z2, 3↦x2, 4↦y2, 5↦z1
    have hcz1 : c z1 = 2 := fin3_third (by decide) (by decide) (by decide) hcz1_1 hcz1_2
    have hcz2 : c z2 = 2 := fin3_third (by decide) (by decide) (by decide) hcz2_1 hcz2_2
    refine ⟨![x1, y1, z2, x2, y2, z1], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i
      · exact h11
      · exact hy1z2
      · exact hx2z2.symm
      · exact h22
      · exact hy2z1
      · exact hx1z1.symm
  · -- c1=0, c2=2, c3=1: reverse cycle: 0↦x1, 1↦z1, 2↦y2, 3↦x2, 4↦z2, 5↦y1
    have hcz1 : c z1 = 1 := fin3_third (by decide) (by decide) (by decide) hcz1_1 hcz1_2
    have hcz2 : c z2 = 1 := fin3_third (by decide) (by decide) (by decide) hcz2_1 hcz2_2
    refine ⟨![x1, z1, y2, x2, z2, y1], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i
      · exact hx1z1
      · exact hy2z1.symm
      · exact h22.symm
      · exact hx2z2
      · exact hy1z2.symm
      · exact h11.symm
  · -- c1=1, c2=0, c3=2: 0↦y1, 1↦x1, 2↦z1, 3↦y2, 4↦x2, 5↦z2
    have hcz1 : c z1 = 2 := fin3_third (by decide) (by decide) (by decide) hcz1_1 hcz1_2
    have hcz2 : c z2 = 2 := fin3_third (by decide) (by decide) (by decide) hcz2_1 hcz2_2
    refine ⟨![y1, x1, z1, y2, x2, z2], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i
      · exact h11.symm
      · exact hx1z1
      · exact hy2z1.symm
      · exact h22.symm
      · exact hx2z2
      · exact hy1z2.symm
  · exact (hne rfl).elim
  · -- c1=1, c2=2, c3=0: 0↦z1, 1↦x1, 2↦y1, 3↦z2, 4↦x2, 5↦y2
    have hcz1 : c z1 = 0 := fin3_third (by decide) (by decide) (by decide) hcz1_1 hcz1_2
    have hcz2 : c z2 = 0 := fin3_third (by decide) (by decide) (by decide) hcz2_1 hcz2_2
    refine ⟨![z1, x1, y1, z2, x2, y2], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i
      · exact hx1z1.symm
      · exact h11
      · exact hy1z2
      · exact hx2z2.symm
      · exact h22
      · exact hy2z1
  · -- c1=2, c2=0, c3=1: 0↦y1, 1↦z2, 2↦x2, 3↦y2, 4↦z1, 5↦x1
    have hcz1 : c z1 = 1 := fin3_third (by decide) (by decide) (by decide) hcz1_1 hcz1_2
    have hcz2 : c z2 = 1 := fin3_third (by decide) (by decide) (by decide) hcz2_1 hcz2_2
    refine ⟨![y1, z2, x2, y2, z1, x1], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i
      · exact hy1z2
      · exact hx2z2.symm
      · exact h22
      · exact hy2z1
      · exact hx1z1.symm
      · exact h11
  · -- c1=2, c2=1, c3=0: 0↦z1, 1↦y2, 2↦x2, 3↦z2, 4↦y1, 5↦x1
    have hcz1 : c z1 = 0 := fin3_third (by decide) (by decide) (by decide) hcz1_1 hcz1_2
    have hcz2 : c z2 = 0 := fin3_third (by decide) (by decide) (by decide) hcz2_1 hcz2_2
    refine ⟨![z1, y2, x2, z2, y1, x1], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i
      · exact hy2z1.symm
      · exact h22.symm
      · exact hx2z2
      · exact hy1z2.symm
      · exact h11.symm
      · exact hx1z1
  · exact (hne rfl).elim

-- ============================================================================
-- Section 5: Main reduction theorem
-- ============================================================================

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R1_H1_R1.H1 := by
  intro hH1 hH2 V _ G c w hn12 h6 hconn hmax hmin hw_col hw_adj hge hwi_deg hdeg2
    hTsym htwin hcross _ _ hindep _ _ _ _ hH hTF
  have hgap := shifted_colorings_twin_gap G c w hTF hw_col hw_adj hwi_deg hdeg2 hTsym htwin hindep
  obtain ⟨htwo_small, h60_19⟩ :=
    elim_large_twins G c w hTF hn12 h6 hw_col hw_adj hwi_deg hdeg2 hTsym htwin hindep hH
  let Xp : Set V := {u : V | ∃ j : Fin 3, c u = j ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 1))) ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 4)))}
  let Xm : Set V := {u : V | ∃ j : Fin 3, c u = j ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 2))) ∧ G.Adj u (w (Fin.ofNat 6 (j.val + 5)))}
  have hXp_closed : ∀ u v : V, u ∈ Xp → v ∈ Xp → c u ≠ c v → ¬ G.Adj u v →
      ∃ z : V, z ∈ Xp ∧ G.Adj u z ∧ G.Adj v z :=
    fun u v hu hv => X_plus_closed G c w hTF hmax hw_col hw_adj hdeg2 htwin u v hu hv
  -- Reversal symmetry (c_rev, w_rev) maps Xm to Xp while preserving every boundary hypothesis!
  let swap12 : Fin 3 ≃ Fin 3 :=
    { toFun := fun j => if j = 0 then 0 else if j = 1 then 2 else 1
      invFun := fun j => if j = 0 then 0 else if j = 1 then 2 else 1
      left_inv := fun j => by fin_cases j <;> decide
      right_inv := fun j => by fin_cases j <;> decide }
  have hswap_inv : ∀ j : Fin 3, swap12 (swap12 j) = j := fun j => swap12.left_inv j
  let c_rev : G.Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk (fun v => swap12 (c v)) (fun huv heq => c.valid huv (swap12.injective heq))
  have hc_rev_apply : ∀ v : V, c_rev v = swap12 (c v) := fun _ => rfl
  let w_rev : Fin 6 → V := fun i => w (-i)
  have hrev_col : ∀ i : Fin 6, c_rev (w_rev i) = Fin.ofNat 3 i.val := by
    intro i; rw [hc_rev_apply]; dsimp only [w_rev]; rw [hw_col (-i)]; fin_cases i <;> decide
  have hrev_adj : ∀ i : Fin 6, G.Adj (w_rev i) (w_rev (i + 1)) := by
    intro i; dsimp only [w_rev]
    have h := hw_adj (-(i + 1))
    rw [show -(i + 1 : Fin 6) + 1 = -i by fin_cases i <;> decide] at h
    exact h.symm
  have hrev_max : ∀ u v : V, c_rev u ≠ c_rev v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z := by
    intro u v hne hna; exact hmax u v (fun h => hne (congrArg swap12 h)) hna
  have hrev_min : ∀ c' : G.Coloring (Fin 3),
      ∑ i : Fin 3, {v : V | c_rev v = i}.ncard ^ 2 ≤ ∑ i : Fin 3, {v : V | c' v = i}.ncard ^ 2 := by
    intro c'
    have hperm : ∑ i : Fin 3, {v : V | c_rev v = i}.ncard ^ 2 = ∑ i : Fin 3, {v : V | c v = i}.ncard ^ 2 := by
      refine Fintype.sum_equiv swap12.symm _ _ fun i => ?_
      congr 2; ext v; simp only [Set.mem_ofPred_eq, hc_rev_apply]
      exact ⟨fun h => by simpa using congrArg swap12.symm h, fun h => by rw [h]; exact swap12.apply_symm_apply _⟩
    rw [hperm]; exact hmin c'
  have hrev_wi_deg : ∀ i : Fin 6, 3 * (G.neighborSet (w_rev i)).ncard = Fintype.card V := fun i => hwi_deg (-i)
  have hrev_deg2 : ∀ u : V, {i : Fin 6 | G.Adj u (w_rev i)}.ncard = 2 := by
    intro u
    have heq : {i : Fin 6 | G.Adj u (w_rev i)}.ncard = {i : Fin 6 | G.Adj u (w i)}.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      refine Finset.card_bij (fun i _ => -i) ?_ ?_ ?_
      · intro i hi; simpa [w_rev] using hi
      · intro i1 _ i2 _ h; exact neg_inj.mp h
      · intro j hj; exact ⟨-j, by simpa [w_rev] using hj, neg_neg j⟩
    rw [heq]; exact hdeg2 u
  have hrev_T_eq_set : ∀ i : Fin 6,
      {u : V | G.Adj u (w_rev (i - 1)) ∧ G.Adj u (w_rev (i + 1))} =
        {u : V | G.Adj u (w (-i - 1)) ∧ G.Adj u (w (-i + 1))} := by
    intro i; ext u; simp only [Set.mem_ofPred_eq, w_rev]
    have h1 : -(i - 1 : Fin 6) = -i + 1 := by fin_cases i <;> decide
    have h2 : -(i + 1 : Fin 6) = -i - 1 := by fin_cases i <;> decide
    rw [h1, h2, and_comm]
  have hrev_Tsym : ∀ i : Fin 6,
      {u : V | G.Adj u (w_rev (i - 1)) ∧ G.Adj u (w_rev (i + 1))}.ncard =
        {u : V | G.Adj u (w_rev (i + 2)) ∧ G.Adj u (w_rev (i + 4))}.ncard := by
    intro i
    rw [hrev_T_eq_set i]
    have h2 : {u : V | G.Adj u (w_rev (i + 2)) ∧ G.Adj u (w_rev (i + 4))} =
        {u : V | G.Adj u (w (-i + 2)) ∧ G.Adj u (w (-i + 4))} := by
      ext u; simp only [Set.mem_ofPred_eq, w_rev]
      have ha : -(i + 2 : Fin 6) = -i + 4 := by fin_cases i <;> decide
      have hb : -(i + 4 : Fin 6) = -i + 2 := by fin_cases i <;> decide
      rw [ha, hb, and_comm]
    rw [h2]; exact hTsym (-i)
  have hrev_twin : ∀ (i : Fin 6) (u : V), G.Adj u (w_rev (i - 1)) → G.Adj u (w_rev (i + 1)) →
      ∀ v : V, G.Adj u v ↔ G.Adj (w_rev i) v := by
    intro i u h1 h2 v
    have hmem : u ∈ {x : V | G.Adj x (w_rev (i - 1)) ∧ G.Adj x (w_rev (i + 1))} := ⟨h1, h2⟩
    rw [hrev_T_eq_set i] at hmem
    exact htwin (-i) u hmem.1 hmem.2 v
  have hrev_cross : ∀ (j : Fin 6) (u v : V),
      c_rev u = Fin.ofNat 3 j.val → G.Adj u (w_rev (j + 1)) → G.Adj u (w_rev (j + 4)) →
      c_rev v = Fin.ofNat 3 (j.val + 1) → G.Adj v (w_rev j) → G.Adj v (w_rev (j + 3)) →
      G.Adj u v := by
    intro j u v hcu hu1 hu4 hcv hv0 hv3
    rw [hc_rev_apply] at hcu hcv
    dsimp only [w_rev] at hu1 hu4 hv0 hv3
    have hcu' : c u = swap12 (Fin.ofNat 3 j.val) := by rw [← hswap_inv (c u), hcu]
    have hcv' : c v = swap12 (Fin.ofNat 3 (j.val + 1)) := by rw [← hswap_inv (c v), hcv]
    -- Apply hcross with j' = -(j+1) (swapping u and v!)
    fin_cases j
    · exact (hcross 2 v u hcv' hv3 hv0 hcu' hu4 hu1).symm
    · exact (hcross 1 v u hcv' hv3 hv0 hcu' hu4 hu1).symm
    · exact (hcross 0 v u hcv' hv3 hv0 hcu' hu4 hu1).symm
    · exact (hcross 5 v u hcv' hv3 hv0 hcu' hu4 hu1).symm
    · exact (hcross 4 v u hcv' hv3 hv0 hcu' hu4 hu1).symm
    · exact (hcross 3 v u hcv' hv3 hv0 hcu' hu4 hu1).symm
  have hXm_eq_revXp : Xm =
      {u : V | ∃ j : Fin 3, c_rev u = j ∧ G.Adj u (w_rev (Fin.ofNat 6 (j.val + 1))) ∧ G.Adj u (w_rev (Fin.ofNat 6 (j.val + 4)))} := by
    ext u; simp only [Xm, Set.mem_ofPred_eq, hc_rev_apply, w_rev]
    constructor
    · rintro ⟨j, hcu, h1, h2⟩
      fin_cases j
      · exact ⟨0, by rw [hcu]; rfl, h2, h1⟩
      · exact ⟨2, by rw [hcu]; rfl, h1, h2⟩
      · exact ⟨1, by rw [hcu]; rfl, h1, h2⟩
    · rintro ⟨j, hcu, h1, h2⟩
      have hcu' : c u = swap12 j := by rw [← hswap_inv (c u), hcu]
      fin_cases j
      · exact ⟨0, hcu', h2, h1⟩
      · exact ⟨2, hcu', h1, h2⟩
      · exact ⟨1, hcu', h1, h2⟩
  have hXm_closed : ∀ u v : V, u ∈ Xm → v ∈ Xm → c u ≠ c v → ¬ G.Adj u v →
      ∃ z : V, z ∈ Xm ∧ G.Adj u z ∧ G.Adj v z := by
    intro u v hu hv hne hna
    rw [hXm_eq_revXp] at hu hv ⊢
    exact X_plus_closed G c_rev w_rev hTF hrev_max hrev_col hrev_adj hrev_deg2 hrev_twin
      u v hu hv (fun h => hne (swap12.injective h)) hna
  -- Branch on whether Xp has an induced 2K_2, then whether Xm has an induced 2K_2!
  by_cases h2k2_p : ∃ (c1 c2 : Fin 3), c1 ≠ c2 ∧
      ∃ x1 x2 y1 y2 : V, x1 ∈ Xp ∧ x2 ∈ Xp ∧ y1 ∈ Xp ∧ y2 ∈ Xp ∧
        c x1 = c1 ∧ c x2 = c1 ∧ c y1 = c2 ∧ c y2 = c2 ∧
        G.Adj x1 y1 ∧ G.Adj x2 y2 ∧ ¬ G.Adj x1 y2 ∧ ¬ G.Adj x2 y1
  · obtain ⟨c1, c2, hne, x1, x2, y1, y2, hx1, hx2, hy1, hy2, hcx1, hcx2, hcy1, hcy2, h11, h22, hna12, hna21⟩ := h2k2_p
    obtain ⟨w', hw'_in, hw'_col, hw'_adj⟩ :=
      nested_c6_of_twoK2 G c Xp hXp_closed c1 c2 hne x1 x2 y1 y2 hx1 hx2 hy1 hy2 hcx1 hcx2 hcy1 hcy2 h11 h22 hna12 hna21
    obtain ⟨hcap', hsum'⟩ := c6_cap_two G c w' hTF hw'_col hw'_adj
    obtain ⟨hwi_deg', hdeg2', hTsym', htwin', _⟩ :=
      exact_third_boundary_c6_structure G c w' hTF hmax hw'_col hw'_adj hcap' hsum' hge
    have hw'_Xp : ∀ i : Fin 6, c (w' i) = Fin.ofNat 3 i.val ∧
        G.Adj (w' i) (w (i + 1)) ∧ G.Adj (w' i) (w (i + 4)) ∧ G.Adj (w' i) (w' (i + 1)) := by
      intro i
      obtain ⟨j, hcj, h1, h4⟩ := hw'_in i
      have hj : j = Fin.ofNat 3 i.val := by rw [← hcj, hw'_col i]
      subst hj
      refine ⟨hw'_col i, ?_, ?_, hw'_adj i⟩ <;> (fin_cases i <;> assumption)
    exact hH2 V G c w w' hn12 h6 hconn hmax hmin hw_col hw_adj hge hwi_deg hdeg2
      (fun i => by
        have h := hTsym i
        have hm : (i + 3 : Fin 6) - 1 = i + 2 := by fin_cases i <;> decide
        have hp : (i + 3 : Fin 6) + 1 = i + 4 := by fin_cases i <;> decide
        simpa [hm, hp] using h)
      (fun i u hu => htwin i u hu.1 hu.2) hcross hw'_Xp hwi_deg' hdeg2'
      (fun i => by
        have h := hTsym' i
        have hm : (i + 3 : Fin 6) - 1 = i + 2 := by fin_cases i <;> decide
        have hp : (i + 3 : Fin 6) + 1 = i + 4 := by fin_cases i <;> decide
        simpa [hm, hp] using h)
      (fun i u hu => htwin' i u hu.1 hu.2) hindep hgap htwo_small h60_19 hH hTF
  · by_cases h2k2_m : ∃ (c1 c2 : Fin 3), c1 ≠ c2 ∧
        ∃ x1 x2 y1 y2 : V, x1 ∈ Xm ∧ x2 ∈ Xm ∧ y1 ∈ Xm ∧ y2 ∈ Xm ∧
          c x1 = c1 ∧ c x2 = c1 ∧ c y1 = c2 ∧ c y2 = c2 ∧
          G.Adj x1 y1 ∧ G.Adj x2 y2 ∧ ¬ G.Adj x1 y2 ∧ ¬ G.Adj x2 y1
    · -- Pass to (c_rev, w_rev) where Xm becomes Xp!
      obtain ⟨c1, c2, hne, x1, x2, y1, y2, hx1, hx2, hy1, hy2, hcx1, hcx2, hcy1, hcy2, h11, h22, hna12, hna21⟩ := h2k2_m
      have hrev_gap := shifted_colorings_twin_gap G c_rev w_rev hTF hrev_col hrev_adj hrev_wi_deg hrev_deg2 hrev_Tsym hrev_twin hindep
      obtain ⟨hrev_two, hrev_60⟩ :=
        elim_large_twins G c_rev w_rev hTF hn12 h6 hrev_col hrev_adj hrev_wi_deg hrev_deg2 hrev_Tsym hrev_twin hindep hH
      let Xp_rev : Set V := {u : V | ∃ j : Fin 3, c_rev u = j ∧ G.Adj u (w_rev (Fin.ofNat 6 (j.val + 1))) ∧ G.Adj u (w_rev (Fin.ofNat 6 (j.val + 4)))}
      have hXp_rev_closed : ∀ u v : V, u ∈ Xp_rev → v ∈ Xp_rev → c_rev u ≠ c_rev v → ¬ G.Adj u v →
          ∃ z : V, z ∈ Xp_rev ∧ G.Adj u z ∧ G.Adj v z :=
        fun u v hu hv => X_plus_closed G c_rev w_rev hTF hrev_max hrev_col hrev_adj hrev_deg2 hrev_twin u v hu hv
      rw [hXm_eq_revXp] at hx1 hx2 hy1 hy2
      obtain ⟨w', hw'_in, hw'_col, hw'_adj⟩ :=
        nested_c6_of_twoK2 G c_rev Xp_rev hXp_rev_closed (swap12 c1) (swap12 c2)
          (fun h => hne (swap12.injective h)) x1 x2 y1 y2 hx1 hx2 hy1 hy2
          (by rw [hc_rev_apply, hcx1]) (by rw [hc_rev_apply, hcx2])
          (by rw [hc_rev_apply, hcy1]) (by rw [hc_rev_apply, hcy2])
          h11 h22 hna12 hna21
      obtain ⟨hcap', hsum'⟩ := c6_cap_two G c_rev w' hTF hw'_col hw'_adj
      obtain ⟨hwi_deg', hdeg2', hTsym', htwin', _⟩ :=
        exact_third_boundary_c6_structure G c_rev w' hTF hrev_max hw'_col hw'_adj hcap' hsum' hge
      have hw'_Xp : ∀ i : Fin 6, c_rev (w' i) = Fin.ofNat 3 i.val ∧
          G.Adj (w' i) (w_rev (i + 1)) ∧ G.Adj (w' i) (w_rev (i + 4)) ∧ G.Adj (w' i) (w' (i + 1)) := by
        intro i
        obtain ⟨j, hcj, h1, h4⟩ := hw'_in i
        have hj : j = Fin.ofNat 3 i.val := by rw [← hcj, hw'_col i]
        subst hj
        refine ⟨hw'_col i, ?_, ?_, hw'_adj i⟩ <;> (fin_cases i <;> assumption)
      exact hH2 V G c_rev w_rev w' hn12 h6 hconn hrev_max hrev_min hrev_col hrev_adj hge hrev_wi_deg hrev_deg2
        (fun i => by
          have h := hrev_Tsym i
          have hm : (i + 3 : Fin 6) - 1 = i + 2 := by fin_cases i <;> decide
          have hp : (i + 3 : Fin 6) + 1 = i + 4 := by fin_cases i <;> decide
          simpa [hm, hp] using h)
        (fun i u hu => hrev_twin i u hu.1 hu.2) hrev_cross hw'_Xp hwi_deg' hdeg2'
        (fun i => by
          have h := hTsym' i
          have hm : (i + 3 : Fin 6) - 1 = i + 2 := by fin_cases i <;> decide
          have hp : (i + 3 : Fin 6) + 1 = i + 4 := by fin_cases i <;> decide
          simpa [hm, hp] using h)
        (fun i u hu => htwin' i u hu.1 hu.2) hindep hrev_gap hrev_two hrev_60 hH hTF
    · -- Neither Xp nor Xm has an induced 2K_2: both are homomorphic to Andrásfai graphs!
      have hno_p : ∀ c1 c2 : Fin 3, c1 ≠ c2 →
          ∀ x1 x2 y1 y2 : V, x1 ∈ Xp → x2 ∈ Xp → y1 ∈ Xp → y2 ∈ Xp →
            c x1 = c1 → c x2 = c1 → c y1 = c2 → c y2 = c2 →
            G.Adj x1 y1 → G.Adj x2 y2 → ¬ G.Adj x1 y2 → ¬ G.Adj x2 y1 → False := by
        intro c1 c2 hne x1 x2 y1 y2 hx1 hx2 hy1 hy2 hcx1 hcx2 hcy1 hcy2 h11 h22 hn12 hn21
        exact h2k2_p ⟨c1, c2, hne, x1, x2, y1, y2, hx1, hx2, hy1, hy2, hcx1, hcx2, hcy1, hcy2, h11, h22, hn12, hn21⟩
      have hno_m : ∀ c1 c2 : Fin 3, c1 ≠ c2 →
          ∀ x1 x2 y1 y2 : V, x1 ∈ Xm → x2 ∈ Xm → y1 ∈ Xm → y2 ∈ Xm →
            c x1 = c1 → c x2 = c1 → c y1 = c2 → c y2 = c2 →
            G.Adj x1 y1 → G.Adj x2 y2 → ¬ G.Adj x1 y2 → ¬ G.Adj x2 y1 → False := by
        intro c1 c2 hne x1 x2 y1 y2 hx1 hx2 hy1 hy2 hcx1 hcx2 hcy1 hcy2 h11 h22 hn12 hn21
        exact h2k2_m ⟨c1, c2, hne, x1, x2, y1, y2, hx1, hx2, hy1, hy2, hcx1, hcx2, hcy1, hcy2, h11, h22, hn12, hn21⟩
      have hAnd_p := hom_andrasfai_on_subset G c Xp hTF hXp_closed hno_p
      have hAnd_m := hom_andrasfai_on_subset G c Xm hTF hXm_closed hno_m
      exact hH1 V G c w hn12 h6 hconn hmax hmin hw_col hw_adj hge hwi_deg hdeg2
        (fun i => by
          have h := hTsym i
          have hm : (i + 3 : Fin 6) - 1 = i + 2 := by fin_cases i <;> decide
          have hp : (i + 3 : Fin 6) + 1 = i + 4 := by fin_cases i <;> decide
          simpa [hm, hp] using h)
        (fun i u hu => htwin i u hu.1 hu.2) hcross hindep hgap htwo_small h60_19 hAnd_p hAnd_m hH hTF

end Proof

end OMA.R_Erdos128_erdos_128_R2_H3_R1_H1_R1_H1_R1
