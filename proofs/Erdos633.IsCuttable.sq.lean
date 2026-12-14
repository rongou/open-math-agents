import FormalConjectures.ErdosProblems.«633»

/-!
Based on the accepted upstream proof and @ashikul's shared barycentric-membership
lemma in https://github.com/lefttosolve2/open-math-agents/pull/174646.
This version additionally combines the containment inequalities and clears the
positive common denominator before polynomial arithmetic.
-/

open Affine
open scoped Congruent EuclideanGeometry

private noncomputable def sc (r : ℝ) (c : ℝ²) : ℝ² →ᵃ[ℝ] ℝ² :=
  ⟨fun p => r • p + c, r • LinearMap.id, fun _ _ => by simp [smul_add]; abel⟩

private noncomputable def b (T : Triangle ℝ ℝ²) (x y : ℝ) : ℝ² :=
  (1 - x - y) • T.points 0 + x • T.points 1 + y • T.points 2

private lemma sw (x y : ℝ) : ∑ i, ![1 - x - y, x, y] i = 1 := by simp [Fin.sum_univ_three]; ring

private lemma bc (T : Triangle ℝ ℝ²) (x y : ℝ) :
    b T x y = Finset.univ.affineCombination ℝ T.points ![1 - x - y, x, y] := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (sw x y)]; simp [b, Fin.sum_univ_three]

private lemma mems (T : Triangle ℝ ℝ²) (p : ℝ²) :
    (p ∈ T.closedInterior ↔ ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ p = b T x y) ∧
    (p ∈ T.interior ↔ ∃ x y, 0 < x ∧ 0 < y ∧ x + y < 1 ∧ p = b T x y) := by
  constructor <;> (
    constructor
    · rintro ⟨w, hw, hwI, rfl⟩
      have h0 := hwI 0; have h1 := hwI 1; have h2 := hwI 2
      rw [Fin.sum_univ_three] at hw
      refine ⟨w 1, w 2, h1.1, h2.1, by linarith [h0.1], ?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (by rw [Fin.sum_univ_three]; exact hw)]
      simp [b, Fin.sum_univ_three, show w 0 = 1 - w 1 - w 2 by linarith]
    · rintro ⟨x, y, hx, hy, hxy, rfl⟩
      refine ⟨![1 - x - y, x, y], sw x y, fun i => ?_, (bc T x y).symm⟩
      fin_cases i <;> exact ⟨by simp; linarith, by simp; linarith⟩)

theorem OMA.solution : type_of% @Erdos633.IsCuttable.sq := by
  intro n T hn
  have hN : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hN' : (n : ℝ) ≠ 0 := hN.ne'
  let r (a c : ℕ) : ℝ := if a + c < n then 1 / n else -(1 / n)
  let α (a c : ℕ) : ℝ := if a + c < n then (a : ℝ) / n else ((n : ℝ) - a) / n
  let β (a c : ℕ) : ℝ := if a + c < n then (c : ℝ) / n else ((n : ℝ) - c) / n
  have hr0 (a c : ℕ) : r a c ≠ 0 := by dsimp [r]; split_ifs <;> simp [hN']
  have habs (a c : ℕ) : |r a c| = 1 / (n : ℝ) := by dsimp [r]; split_ifs <;> simp
  let f (a c : ℕ) : ℝ² →ᵃ[ℝ] ℝ² :=
    sc (r a c) ((1 - r a c) • T.points 0 + α a c • (T.points 1 - T.points 0) + β a c • (T.points 2 - T.points 0))
  have hfi (a c : ℕ) : Function.Injective (f a c) := fun p q h =>
    smul_right_injective _ (hr0 a c) (add_right_cancel h)
  have hfb (a c : ℕ) (x y : ℝ) : f a c (b T x y) = b T (r a c * x + α a c) (r a c * y + β a c) := by
    dsimp [f, sc, b]; module
  let Ts (k : Fin n × Fin n) : Triangle ℝ ℝ² := T.map (f k.1 k.2) (hfi k.1 k.2)
  have hbi {x y x' y'} (h : b T x y = b T x' y') : x = x' ∧ y = y' := by
    rw [bc, bc] at h
    have k := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ T.points).1 T.independent _ _ (sw x y) (sw x' y') h
    exact ⟨by simpa using congrFun k 1, by simpa using congrFun k 2⟩
  let e : Fin (n ^ 2) ≃ Fin n × Fin n := (finCongr (sq n)).trans finProdFinEquiv.symm
  refine ⟨fun k => Ts (e k), fun k l i j => ?_, fun k l hkl => ?_, ?_⟩
  · simp [Ts, f, sc, edist_dist, dist_smul₀, habs]
  · dsimp only
    rw [Set.disjoint_left]
    intro p hp hp'
    have hkl' : e k ≠ e l := fun h => hkl (e.injective h)
    dsimp only [Ts, Simplex.interior] at hp hp'
    rw [Simplex.setInterior_map] at hp hp'
    rcases hp with ⟨q, hq, rfl⟩; rcases hp' with ⟨q', hq', heq⟩
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := (mems T q).2.1 hq
    obtain ⟨s', t', hs', ht', hst', rfl⟩ := (mems T q').2.1 hq'
    rw [hfb, hfb] at heq
    obtain ⟨h1, h2⟩ := hbi heq
    have same {i j : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x < 1) (hy' : y < 1)
        (h : x + i = y + j) : i = j := by
      have : i < j + 1 := by exact_mod_cast (show (i : ℝ) < j + 1 by linarith)
      have : j < i + 1 := by exact_mod_cast (show (j : ℝ) < i + 1 by linarith)
      omega
    have cross {i j : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x < 1) (hy' : y < 1)
        (h : x + i = -y + ((n : ℝ) - j)) : (i : ℝ) + j + 1 = n := by
      have : i + j < n := by exact_mod_cast (show (i : ℝ) + j < n by linarith)
      have : n < i + j + 2 := by exact_mod_cast (show (n : ℝ) < i + j + 2 by linarith)
      exact_mod_cast (show i + j + 1 = n by omega)
    dsimp [r, α, β] at h1 h2
    split_ifs at h1 h2 <;> field_simp [hN'] at h1 h2
    · exact hkl' (Prod.ext (Fin.ext (same hs hs' (by linarith) (by linarith) (by linarith)))
        (Fin.ext (same ht ht' (by linarith) (by linarith) (by linarith))))
    · have := cross hs' hs (by linarith) (by linarith) h1
      have := cross ht' ht (by linarith) (by linarith) h2; linarith
    · have := cross hs hs' (by linarith) (by linarith) h1.symm
      have := cross ht ht' (by linarith) (by linarith) h2.symm; linarith
    · exact hkl' (Prod.ext (Fin.ext (same hs hs' (by linarith) (by linarith) (by linarith)))
        (Fin.ext (same ht ht' (by linarith) (by linarith) (by linarith))))
  · rw [e.surjective.iUnion_comp (fun k => (Ts k).closedInterior)]
    ext p; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨⟨⟨a, ha⟩, ⟨c, hc⟩⟩, hk⟩
      dsimp only [Ts, Simplex.closedInterior] at hk
      rw [Simplex.setInterior_map] at hk
      rcases hk with ⟨q, hq, rfl⟩
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := (mems T q).1.1 hq
      rw [hfb, (mems T _).1]
      have ha' : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
      have hc' : (c : ℝ) + 1 ≤ n := by exact_mod_cast hc
      by_cases h : a + c < n
      · have : (a : ℝ) + c + 1 ≤ n := by exact_mod_cast h
        refine ⟨_, _, ?_, ?_, ?_, rfl⟩ <;>
          simp only [r, α, β, if_pos h] <;> field_simp <;> nlinarith
      · have : (n : ℝ) ≤ a + c := by exact_mod_cast not_lt.1 h
        refine ⟨_, _, ?_, ?_, ?_, rfl⟩ <;>
          simp only [r, α, β, if_neg h] <;> field_simp <;> nlinarith
    · intro hp
      obtain ⟨x, y, hx, hy, hxy, rfl⟩ := (mems T p).1.1 hp
      let X := (n : ℝ) * x; let Y := (n : ℝ) * y
      have hX0 : 0 ≤ X := by positivity
      have hY0 : 0 ≤ Y := by positivity
      have hXY : X + Y ≤ n := by dsimp [X, Y]; nlinarith
      let i := ⌊X⌋₊; let j := ⌊Y⌋₊
      have hi1 : (i : ℝ) ≤ X := Nat.floor_le hX0
      have hi2 : X < i + 1 := Nat.lt_floor_add_one X
      have hj1 : (j : ℝ) ≤ Y := Nat.floor_le hY0
      have hj2 : Y < j + 1 := Nat.lt_floor_add_one Y
      have mk (a c : ℕ) (ha : a < n) (hc : c < n) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1)
          (hx' : x = r a c * s + α a c) (hy' : y = r a c * t + β a c) :
          ∃ k : Fin n × Fin n, b T x y ∈ (Ts k).closedInterior := by
        refine ⟨(⟨a, ha⟩, ⟨c, hc⟩), ?_⟩
        dsimp only [Ts, Simplex.closedInterior]
        rw [Simplex.setInterior_map]
        exact ⟨b T s t, (mems T _).1.2 ⟨s, t, hs, ht, hst, rfl⟩, by rw [hfb, ← hx', ← hy']⟩
      by_cases h1 : (X - i) + (Y - j) ≤ 1
      · by_cases h2 : i + j < n
        · exact mk i j (by omega) (by omega) (X - i) (Y - j) (by linarith) (by linarith) h1
            (by simp only [r, α, X, if_pos h2]; field_simp; ring)
            (by simp only [r, β, Y, if_pos h2]; field_simp; ring)
        · have : (n : ℝ) ≤ i + j := by exact_mod_cast not_lt.1 h2
          have hXi : X = i := by linarith
          have hYj : Y = j := by linarith
          have hij : i + j = n := by
            have : i + j ≤ n := by exact_mod_cast (show ((i + j : ℕ) : ℝ) ≤ n by push_cast; linarith)
            omega
          rcases Nat.eq_zero_or_pos i with hi0 | hipos
          · have h6 : 0 + (n - 1) < n := by omega
            have h7 : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (show n - 1 + 1 = n by omega)
            have hjn : (j : ℝ) = n := by exact_mod_cast (show j = n by omega)
            exact mk 0 (n - 1) (by omega) (by omega) 0 1 le_rfl zero_le_one (by norm_num)
              (by simp only [r, α, if_pos h6]; simp; have : (n : ℝ) * x = 0 := by dsimp [X] at hXi; rw [hi0] at hXi; simpa using hXi
                  nlinarith)
              (by simp only [r, β, if_pos h6]; field_simp; have : (n : ℝ) * y = n := by dsimp [Y] at hYj; linarith
                  linarith)
          · have h6 : (i - 1) + j < n := by omega
            have h7 : ((i - 1 : ℕ) : ℝ) + 1 = i := by exact_mod_cast (show i - 1 + 1 = i by omega)
            exact mk (i - 1) j (by omega) (by omega) 1 0 zero_le_one le_rfl (by norm_num)
              (by simp only [r, α, if_pos h6]; field_simp; nlinarith [show (n : ℝ) * x = i by exact hXi])
              (by simp only [r, β, if_pos h6]; field_simp; nlinarith [show (n : ℝ) * y = j by exact hYj])
      · have h2 : i + j + 2 ≤ n := by
          have : i + j + 1 < n := by exact_mod_cast (show ((i + j + 1 : ℕ) : ℝ) < n by push_cast; linarith)
          omega
        have h5 : ¬ ((n - 1 - i) + (n - 1 - j) < n) := by omega
        have h6 : ((n - 1 - i : ℕ) : ℝ) + i + 1 = n := by exact_mod_cast (show n - 1 - i + i + 1 = n by omega)
        have h7 : ((n - 1 - j : ℕ) : ℝ) + j + 1 = n := by exact_mod_cast (show n - 1 - j + j + 1 = n by omega)
        exact mk (n - 1 - i) (n - 1 - j) (by omega) (by omega) (i + 1 - X) (j + 1 - Y)
          (by linarith) (by linarith) (by linarith)
          (by simp only [r, α, if_neg h5]; field_simp; dsimp [X] at *; linarith)
          (by simp only [r, β, if_neg h5]; field_simp; dsimp [Y] at *; linarith)
