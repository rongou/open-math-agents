import OMAReductions.R_mo_311964_R1

/-!
# Rigidity of Far-Maximum Minimizers for `n = 13`

We prove `OMA.R_mo_311964_R1.H2`: every `2 × 13` real matrix `A` minimizing the maximum
far (`d = 6`) Plücker coordinate subject to `nearNormalized A` has all far Plücker coordinates
equal.

Using the regular `13`-gon star matrix with angle step `3π / 13`, the optimal far value is
`-T` where `T = sin (5π / 13) / sin (3π / 13)`. Ordering the columns in step-`7` star order
gives periodic invariants `t_i ≥ T`, `p_i > 0`, and `u_i` satisfying
`p_i t_{i+1} = t_i t_{i+2} - 1`, `p_i p_{i+2} + u_i t_{i+2} = 1`, and
`p_{i+2} p_{i+10} = u_{i+5} + u_i u_{i+10}`. Expressing `u_i` and `u_{i+10}` in rescaled
coordinates `X_i = (t_i / t_{i+1}) p_{i+2}` and `Y_i = (t_{i+1} / t_i) p_{i+10}` yields a
bilinear lower bound on `p_{i+2} p_{i+10} - u_i u_{i+10} - (u_i + u_{i+10}) / 2` in terms of
`K * log (p_{i+2} p_{i+10} / p_0^2)`, proved via the four bilinear rectangle corners and
`Real.log_le_sub_one_of_pos`. Summing over `Fin 13` forces `∏ p_i ≤ p_0^13`, while
`p_i t_{i+1} = t_i t_{i+2} - 1` gives `∏ p_i ≥ p_0^13` with equality iff `t_i = T` for all `i`.
-/

namespace OMA.P_mo_311964_R1_H2

open OMA.S_mo_311964 Finset

private def det2 (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

private lemma det2_anticomm (a b : ℝ × ℝ) : det2 a b = -det2 b a := by
  unfold det2; ring

private lemma det2_neg_left (a b : ℝ × ℝ) : det2 (-a.1, -a.2) b = -det2 a b := by
  unfold det2; ring

private lemma det2_neg_right (a b : ℝ × ℝ) : det2 a (-b.1, -b.2) = -det2 a b := by
  unfold det2; ring

private lemma det2_plucker (a b c d : ℝ × ℝ) :
    det2 a c * det2 b d = det2 a b * det2 c d + det2 a d * det2 b c := by
  unfold det2; ring

private lemma chord_cases {n k : ℕ} (hk : 0 < k) (hkn : k < n) {p : Fin n × Fin n}
    (hp : p ∈ chordPairs n k) :
    p.1.val < p.2.val ∧ (p.2.val = p.1.val + k ∨ p.2.val + k = p.1.val + n) := by
  unfold chordPairs at hp
  simp only [mem_filter, mem_univ, true_and] at hp
  rcases hp with ⟨hlt, hmod⟩
  refine ⟨hlt, ?_⟩
  have h1 : (p.1.val : ℤ) < n := by exact_mod_cast p.1.isLt
  have h2 : (p.2.val : ℤ) < n := by exact_mod_cast p.2.isLt
  have hlt' : (p.1.val : ℤ) < p.2.val := by exact_mod_cast hlt
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hkn' : (k : ℤ) < n := by exact_mod_cast hkn
  rcases hmod with hpos | hneg
  · rw [Int.modEq_iff_dvd] at hpos
    obtain ⟨m, hm⟩ := hpos
    have hm0 : m = 0 := by nlinarith
    subst hm0
    left; omega
  · rw [Int.modEq_iff_dvd] at hneg
    obtain ⟨m, hm⟩ := hneg
    have hm1 : m = -1 := by nlinarith
    subst hm1
    right; omega

private lemma mem_chordPairs_iff {n k : ℕ} (hk : 0 < k) (hkn : k < n) (i j : Fin n) :
    (i, j) ∈ chordPairs n k ↔
      i.val < j.val ∧ (j.val = i.val + k ∨ j.val + k = i.val + n) := by
  constructor
  · exact chord_cases hk hkn
  · rintro ⟨hlt, hcase⟩
    unfold chordPairs
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨hlt, ?_⟩
    rcases hcase with h1 | h2
    · left
      rw [Int.modEq_iff_dvd]
      exact ⟨0, by omega⟩
    · right
      rw [Int.modEq_iff_dvd]
      exact ⟨-1, by omega⟩

private noncomputable def T13 : ℝ :=
  Real.sin (5 * Real.pi / 13) / Real.sin (3 * Real.pi / 13)

private lemma sin_3pi_13_pos : 0 < Real.sin (3 * Real.pi / 13) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma T13_gt_one : 1 < T13 := by
  unfold T13
  rw [one_lt_div sin_3pi_13_pos]
  apply Real.strictMonoOn_sin
  · constructor <;> linarith [Real.pi_pos]
  · constructor <;> linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

private noncomputable def reg13 : Matrix (Fin 2) (Fin 13) ℝ := fun r j =>
  let θ := (j.val : ℝ) * (3 * Real.pi / 13)
  let s := Real.sqrt (Real.sin (3 * Real.pi / 13))
  if r = 0 then Real.cos θ / s else Real.sin θ / s

private lemma plucker_reg13 (i j : Fin 13) :
    pluckerCoordinate reg13 (i, j) =
      Real.sin (((j.val : ℝ) - (i.val : ℝ)) * (3 * Real.pi / 13)) / Real.sin (3 * Real.pi / 13) := by
  dsimp only [pluckerCoordinate, reg13]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  rw [show ((j.val : ℝ) - (i.val : ℝ)) * (3 * Real.pi / 13) =
      (j.val : ℝ) * (3 * Real.pi / 13) - (i.val : ℝ) * (3 * Real.pi / 13) by ring,
    Real.sin_sub, div_mul_div_comm, div_mul_div_comm, ← sub_div,
    Real.mul_self_sqrt sin_3pi_13_pos.le]
  ring

private lemma reg13_near : nearNormalized reg13 := by
  intro ⟨i, j⟩ hp
  obtain ⟨hlt, hcase⟩ := chord_cases (by decide : 0 < 1) (by decide : 1 < 13) hp
  dsimp only at hlt hcase
  rw [plucker_reg13]
  rcases hcase with h1 | h2
  · have hd : (j.val : ℝ) - (i.val : ℝ) = 1 := by exact_mod_cast (show (j.val : ℤ) - i.val = 1 by omega)
    rw [hd, one_mul, div_self sin_3pi_13_pos.ne']
  · have hi : i.val < 13 := i.isLt
    have hj : j.val < 13 := j.isLt
    have hd : (j.val : ℝ) - (i.val : ℝ) = 12 := by
      exact_mod_cast (show (j.val : ℤ) - i.val = 12 by omega)
    rw [hd]
    have hsin : Real.sin (12 * (3 * Real.pi / 13)) = Real.sin (3 * Real.pi / 13) := by
      have heq : 12 * (3 * Real.pi / 13) = (Real.pi - 3 * Real.pi / 13) + 2 * Real.pi := by ring
      rw [heq, Real.sin_add_two_pi, Real.sin_pi_sub]
    rw [hsin, div_self sin_3pi_13_pos.ne']

private lemma reg13_far (p : Fin 13 × Fin 13) (hp : p ∈ chordPairs 13 6) :
    pluckerCoordinate reg13 p = -T13 := by
  rcases p with ⟨i, j⟩
  obtain ⟨hlt, hcase⟩ := chord_cases (by decide : 0 < 6) (by decide : 6 < 13) hp
  dsimp only at hlt hcase
  rw [plucker_reg13]
  unfold T13
  rcases hcase with h1 | h2
  · have hd : (j.val : ℝ) - (i.val : ℝ) = 6 := by
      exact_mod_cast (show (j.val : ℤ) - i.val = 6 by omega)
    rw [hd]
    have hsin : Real.sin (6 * (3 * Real.pi / 13)) = -Real.sin (5 * Real.pi / 13) := by
      have heq : 6 * (3 * Real.pi / 13) = 5 * Real.pi / 13 + Real.pi := by ring
      rw [heq, Real.sin_add_pi]
    rw [hsin, neg_div]
  · have hd : (j.val : ℝ) - (i.val : ℝ) = 7 := by
      exact_mod_cast (show (j.val : ℤ) - i.val = 7 by omega)
    rw [hd]
    have hsin : Real.sin (7 * (3 * Real.pi / 13)) = -Real.sin (5 * Real.pi / 13) := by
      have heq : 7 * (3 * Real.pi / 13) = -(5 * Real.pi / 13) + 2 * Real.pi := by ring
      rw [heq, Real.sin_add_two_pi, Real.sin_neg]
    rw [hsin, neg_div]

private lemma reg13_greatest : IsGreatest (farValues 6 reg13) (-T13) := by
  constructor
  · exact ⟨(0, 6), by decide, reg13_far (0, 6) (by decide)⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (reg13_far p hp).le

private def wVec (A : Matrix (Fin 2) (Fin 13) ℝ) (k : ℕ) : ℝ × ℝ :=
  let s : ℝ := if (k / 13) % 2 = 0 then 1 else -1
  let j : Fin 13 := ⟨k % 13, Nat.mod_lt _ (by decide)⟩
  (s * A 0 j, s * A 1 j)

private lemma wVec_add_13 (A : Matrix (Fin 2) (Fin 13) ℝ) (k : ℕ) :
    wVec A (k + 13) = (-(wVec A k).1, -(wVec A k).2) := by
  unfold wVec
  have hmod : (k + 13) % 13 = k % 13 := Nat.add_mod_right k 13
  have hdiv : (k + 13) / 13 = k / 13 + 1 := Nat.add_div_right k (by decide)
  simp only [hmod, hdiv]
  by_cases h : (k / 13) % 2 = 0
  · have h' : (k / 13 + 1) % 2 ≠ 0 := by omega
    simp [h, h']
  · have h' : (k / 13 + 1) % 2 = 0 := by omega
    simp [h, h']

private lemma wVec_add_mul_13 (A : Matrix (Fin 2) (Fin 13) ℝ) (k m : ℕ) :
    wVec A (k + 13 * m) =
      if m % 2 = 0 then wVec A k else (-(wVec A k).1, -(wVec A k).2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + 13 * (m + 1) = (k + 13 * m) + 13 by omega, wVec_add_13, ih]
    by_cases h : m % 2 = 0
    · have h' : (m + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (m + 1) % 2 = 0 := by omega
      simp [h, h']

private lemma det2_wVec_succ (A : Matrix (Fin 2) (Fin 13) ℝ) (hnear : nearNormalized A) (k : ℕ) :
    det2 (wVec A k) (wVec A (k + 1)) = 1 := by
  dsimp only [wVec, det2]
  have hlt : k % 13 < 13 := Nat.mod_lt _ (by decide)
  by_cases h12 : k % 13 < 12
  · have hmod : (k + 1) % 13 = k % 13 + 1 := by omega
    have hdiv : (k + 1) / 13 = k / 13 := by omega
    have hs : (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
        (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) = 1 := by split_ifs <;> ring
    have hp : (⟨k % 13, hlt⟩, ⟨(k + 1) % 13, Nat.mod_lt _ (by decide)⟩) ∈ chordPairs 13 1 := by
      rw [mem_chordPairs_iff (by decide) (by decide)]
      exact ⟨by dsimp only; omega, Or.inl (by dsimp only; omega)⟩
    have hpl := hnear _ hp
    dsimp only [pluckerCoordinate] at hpl
    simp only [hdiv]
    calc
      (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨k % 13, hlt⟩ *
          ((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨(k + 1) % 13, _⟩) -
        (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨k % 13, hlt⟩ *
          ((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨(k + 1) % 13, _⟩)
          = ((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
              (if (k / 13) % 2 = 0 then (1 : ℝ) else -1)) *
            (A 0 ⟨k % 13, hlt⟩ * A 1 ⟨(k + 1) % 13, _⟩ -
              A 0 ⟨(k + 1) % 13, _⟩ * A 1 ⟨k % 13, hlt⟩) := by ring
      _ = 1 * 1 := by rw [hs, hpl]
      _ = 1 := one_mul 1
  · have heq12 : k % 13 = 12 := by omega
    have hmod : (k + 1) % 13 = 0 := by omega
    have hdiv : (k + 1) / 13 = k / 13 + 1 := by omega
    have hs : (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
        (if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1) = -1 := by
      by_cases h : (k / 13) % 2 = 0
      · have h' : (k / 13 + 1) % 2 ≠ 0 := by omega
        simp [h, h']
      · have h' : (k / 13 + 1) % 2 = 0 := by omega
        simp [h, h']
    have hp : (⟨(k + 1) % 13, Nat.mod_lt _ (by decide)⟩, ⟨k % 13, hlt⟩) ∈ chordPairs 13 1 := by
      rw [mem_chordPairs_iff (by decide) (by decide)]
      exact ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
    have hpl := hnear _ hp
    dsimp only [pluckerCoordinate] at hpl
    simp only [hdiv]
    calc
      (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨k % 13, hlt⟩ *
          ((if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨(k + 1) % 13, _⟩) -
        (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨k % 13, hlt⟩ *
          ((if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨(k + 1) % 13, _⟩)
          = -((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
              (if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1)) *
            (A 0 ⟨(k + 1) % 13, _⟩ * A 1 ⟨k % 13, hlt⟩ -
              A 0 ⟨k % 13, hlt⟩ * A 1 ⟨(k + 1) % 13, _⟩) := by ring
      _ = -(-1) * 1 := by rw [hs, hpl]
      _ = 1 := by ring

private lemma det2_wVec_add7 (A : Matrix (Fin 2) (Fin 13) ℝ) (k : ℕ) :
    ∃ p ∈ chordPairs 13 6, det2 (wVec A k) (wVec A (k + 7)) = pluckerCoordinate A p := by
  have hlt : k % 13 < 13 := Nat.mod_lt _ (by decide)
  by_cases h5 : k % 13 ≤ 5
  · have hmod : (k + 7) % 13 = k % 13 + 7 := by omega
    have hdiv : (k + 7) / 13 = k / 13 := by omega
    refine ⟨(⟨k % 13, hlt⟩, ⟨(k + 7) % 13, Nat.mod_lt _ (by decide)⟩), ?_, ?_⟩
    · rw [mem_chordPairs_iff (by decide) (by decide)]
      exact ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
    · dsimp only [wVec, det2, pluckerCoordinate]
      have hs : (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
          (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) = 1 := by split_ifs <;> ring
      simp only [hdiv]
      calc
        (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨k % 13, hlt⟩ *
            ((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨(k + 7) % 13, _⟩) -
          (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨k % 13, hlt⟩ *
            ((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨(k + 7) % 13, _⟩)
            = ((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
                (if (k / 13) % 2 = 0 then (1 : ℝ) else -1)) *
              (A 0 ⟨k % 13, hlt⟩ * A 1 ⟨(k + 7) % 13, _⟩ -
                A 0 ⟨(k + 7) % 13, _⟩ * A 1 ⟨k % 13, hlt⟩) := by ring
        _ = _ := by rw [hs, one_mul]
  · have hmod : (k + 7) % 13 = k % 13 - 6 := by omega
    have hdiv : (k + 7) / 13 = k / 13 + 1 := by omega
    refine ⟨(⟨(k + 7) % 13, Nat.mod_lt _ (by decide)⟩, ⟨k % 13, hlt⟩), ?_, ?_⟩
    · rw [mem_chordPairs_iff (by decide) (by decide)]
      exact ⟨by dsimp only; omega, Or.inl (by dsimp only; omega)⟩
    · dsimp only [wVec, det2, pluckerCoordinate]
      have hs : (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
          (if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1) = -1 := by
        by_cases h : (k / 13) % 2 = 0
        · have h' : (k / 13 + 1) % 2 ≠ 0 := by omega
          simp [h, h']
        · have h' : (k / 13 + 1) % 2 = 0 := by omega
          simp [h, h']
      simp only [hdiv]
      calc
        (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨k % 13, hlt⟩ *
            ((if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨(k + 7) % 13, _⟩) -
          (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨k % 13, hlt⟩ *
            ((if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨(k + 7) % 13, _⟩)
            = -((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
                (if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1)) *
              (A 0 ⟨(k + 7) % 13, _⟩ * A 1 ⟨k % 13, hlt⟩ -
                A 0 ⟨k % 13, hlt⟩ * A 1 ⟨(k + 7) % 13, _⟩) := by ring
        _ = _ := by rw [hs]; ring

private lemma plucker_far_eq_det2_wVec (A : Matrix (Fin 2) (Fin 13) ℝ) (p : Fin 13 × Fin 13)
    (hp : p ∈ chordPairs 13 6) :
    ∃ i : Fin 13, pluckerCoordinate A p = det2 (wVec A (7 * i.val)) (wVec A (7 * i.val + 7)) := by
  rcases p with ⟨a, b⟩
  obtain ⟨hlt, hcase⟩ := chord_cases (by decide : 0 < 6) (by decide : 6 < 13) hp
  dsimp only at hlt hcase
  have hex : ∃ i : Fin 13, (7 * i.val) % 13 = if b.val = a.val + 6 then b.val else a.val := by
    let target : ℕ := if b.val = a.val + 6 then b.val else a.val
    have hlt_t : target < 13 := by
      dsimp only [target]; split_ifs <;> [exact b.isLt; exact a.isLt]
    refine ⟨⟨(2 * target) % 13, Nat.mod_lt _ (by decide)⟩, ?_⟩
    dsimp only [target]
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  let k := 7 * i.val
  have hk_mod : k % 13 = if b.val = a.val + 6 then b.val else a.val := hi
  dsimp only [wVec, det2, pluckerCoordinate]
  rcases hcase with h6 | h7
  · have hk : k % 13 = b.val := by rw [hk_mod, if_pos h6]
    have hb6 : 6 ≤ b.val := by omega
    have hmod7 : (k + 7) % 13 = a.val := by omega
    have hdiv7 : (k + 7) / 13 = k / 13 + 1 := by omega
    have hs : (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
        (if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1) = -1 := by
      by_cases h : (k / 13) % 2 = 0
      · have h' : (k / 13 + 1) % 2 ≠ 0 := by omega
        simp [h, h']
      · have h' : (k / 13 + 1) % 2 = 0 := by omega
        simp [h, h']
    have ha_fin : (⟨(k + 7) % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = a := Fin.ext hmod7
    have hb_fin : (⟨k % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = b := Fin.ext hk
    change A 0 a * A 1 b - A 0 b * A 1 a =
      (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨k % 13, _⟩ *
        ((if (k + 7) / 13 % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨(k + 7) % 13, _⟩) -
      (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨k % 13, _⟩ *
        ((if (k + 7) / 13 % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨(k + 7) % 13, _⟩)
    rw [ha_fin, hb_fin, hdiv7]
    calc
      A 0 a * A 1 b - A 0 b * A 1 a
          = -(-1) * (A 0 a * A 1 b - A 0 b * A 1 a) := by ring
      _ = -((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
            (if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1)) *
          (A 0 a * A 1 b - A 0 b * A 1 a) := by rw [hs]
      _ = _ := by ring
  · have hne : b.val ≠ a.val + 6 := by omega
    have hk : k % 13 = a.val := by rw [hk_mod, if_neg hne]
    have ha5 : a.val ≤ 5 := by omega
    have hmod7 : (k + 7) % 13 = b.val := by omega
    have hdiv7 : (k + 7) / 13 = k / 13 := by omega
    have hs : (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
        (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) = 1 := by split_ifs <;> ring
    have ha_fin : (⟨k % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = a := Fin.ext hk
    have hb_fin : (⟨(k + 7) % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = b := Fin.ext hmod7
    change A 0 a * A 1 b - A 0 b * A 1 a =
      (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨k % 13, _⟩ *
        ((if (k + 7) / 13 % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨(k + 7) % 13, _⟩) -
      (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨k % 13, _⟩ *
        ((if (k + 7) / 13 % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨(k + 7) % 13, _⟩)
    rw [ha_fin, hb_fin, hdiv7]
    calc
      A 0 a * A 1 b - A 0 b * A 1 a
          = 1 * (A 0 a * A 1 b - A 0 b * A 1 a) := by ring
      _ = ((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
            (if (k / 13) % 2 = 0 then (1 : ℝ) else -1)) *
          (A 0 a * A 1 b - A 0 b * A 1 a) := by rw [hs]
      _ = _ := by ring

private def yVec (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) : ℝ × ℝ := wVec A (7 * i)

private lemma yVec_add_13 (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) :
    yVec A (i + 13) = (-(yVec A i).1, -(yVec A i).2) := by
  unfold yVec
  rw [show 7 * (i + 13) = 7 * i + 13 * 7 by ring, wVec_add_mul_13]
  simp

private def tSeq (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) : ℝ :=
  -det2 (yVec A i) (yVec A (i + 1))

private def pSeq (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) : ℝ :=
  det2 (yVec A i) (yVec A (i + 3))

private def uSeq (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) : ℝ :=
  det2 (yVec A i) (yVec A (i + 5))

private lemma det2_yVec_add2 (A : Matrix (Fin 2) (Fin 13) ℝ) (hnear : nearNormalized A) (i : ℕ) :
    det2 (yVec A i) (yVec A (i + 2)) = -1 := by
  unfold yVec
  rw [show 7 * (i + 2) = (7 * i + 1) + 13 by ring, wVec_add_13, det2_neg_right,
    det2_wVec_succ A hnear (7 * i)]

private lemma tSeq_add_13 (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) :
    tSeq A (i + 13) = tSeq A i := by
  unfold tSeq
  rw [show i + 13 + 1 = (i + 1) + 13 by omega, yVec_add_13, yVec_add_13,
    det2_neg_left, det2_neg_right, neg_neg]

private lemma pSeq_add_13 (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) :
    pSeq A (i + 13) = pSeq A i := by
  unfold pSeq
  rw [show i + 13 + 3 = (i + 3) + 13 by omega, yVec_add_13, yVec_add_13,
    det2_neg_left, det2_neg_right, neg_neg]

private lemma uSeq_add_13 (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) :
    uSeq A (i + 13) = uSeq A i := by
  unfold uSeq
  rw [show i + 13 + 5 = (i + 5) + 13 by omega, yVec_add_13, yVec_add_13,
    det2_neg_left, det2_neg_right, neg_neg]

private lemma plucker_p (A : Matrix (Fin 2) (Fin 13) ℝ) (hnear : nearNormalized A) (i : ℕ) :
    pSeq A i * tSeq A (i + 1) = tSeq A i * tSeq A (i + 2) - 1 := by
  have h := det2_plucker (yVec A i) (yVec A (i + 1)) (yVec A (i + 2)) (yVec A (i + 3))
  have h02 := det2_yVec_add2 A hnear i
  have h13 := det2_yVec_add2 A hnear (i + 1)
  have ht0 : det2 (yVec A i) (yVec A (i + 1)) = -tSeq A i := by unfold tSeq; ring
  have ht1 : det2 (yVec A (i + 1)) (yVec A (i + 2)) = -tSeq A (i + 1) := by unfold tSeq; ring
  have ht2 : det2 (yVec A (i + 2)) (yVec A (i + 3)) = -tSeq A (i + 2) := by unfold tSeq; ring
  have hp0 : det2 (yVec A i) (yVec A (i + 3)) = pSeq A i := rfl
  rw [show i + 1 + 2 = i + 3 by omega] at h13
  rw [h02, h13, ht0, ht1, ht2, hp0] at h
  linarith

private lemma plucker_u (A : Matrix (Fin 2) (Fin 13) ℝ) (hnear : nearNormalized A) (i : ℕ) :
    pSeq A i * pSeq A (i + 2) + uSeq A i * tSeq A (i + 2) = 1 := by
  have h := det2_plucker (yVec A i) (yVec A (i + 2)) (yVec A (i + 3)) (yVec A (i + 5))
  have h02 := det2_yVec_add2 A hnear i
  have h35 := det2_yVec_add2 A hnear (i + 3)
  have ht2 : det2 (yVec A (i + 2)) (yVec A (i + 3)) = -tSeq A (i + 2) := by unfold tSeq; ring
  have hp0 : det2 (yVec A i) (yVec A (i + 3)) = pSeq A i := rfl
  have hp2 : det2 (yVec A (i + 2)) (yVec A (i + 5)) = pSeq A (i + 2) := by
    unfold pSeq; rw [show i + 2 + 3 = i + 5 by omega]
  have hu0 : det2 (yVec A i) (yVec A (i + 5)) = uSeq A i := rfl
  rw [show i + 3 + 2 = i + 5 by omega] at h35
  rw [h02, h35, ht2, hp0, hp2, hu0] at h
  linarith

private lemma plucker_main (A : Matrix (Fin 2) (Fin 13) ℝ) (hnear : nearNormalized A) (i : ℕ) :
    pSeq A (i + 2) * pSeq A (i + 10) = uSeq A (i + 5) + uSeq A i * uSeq A (i + 10) := by
  have h := det2_plucker (yVec A i) (yVec A (i + 2)) (yVec A (i + 5)) (yVec A (i + 10))
  have h02 := det2_yVec_add2 A hnear i
  have hu0 : det2 (yVec A i) (yVec A (i + 5)) = uSeq A i := rfl
  have hu5 : det2 (yVec A (i + 5)) (yVec A (i + 10)) = uSeq A (i + 5) := by
    unfold uSeq; rw [show i + 5 + 5 = i + 10 by omega]
  have hp2 : det2 (yVec A (i + 2)) (yVec A (i + 5)) = pSeq A (i + 2) := by
    unfold pSeq; rw [show i + 2 + 3 = i + 5 by omega]
  have hu10 : det2 (yVec A (i + 2)) (yVec A (i + 10)) = uSeq A (i + 10) := by
    rw [det2_anticomm, ← det2_neg_right, ← yVec_add_13]
    unfold uSeq
    rw [show i + 10 + 5 = i + 2 + 13 by omega]
  have hp10 : det2 (yVec A i) (yVec A (i + 10)) = pSeq A (i + 10) := by
    rw [det2_anticomm, ← det2_neg_right, ← yVec_add_13]
    unfold pSeq
    rw [show i + 10 + 3 = i + 13 by omega]
  rw [h02, hu0, hu5, hp2, hu10, hp10] at h
  linarith

private lemma tSeq_reg13 (i : ℕ) : tSeq reg13 i = T13 := by
  unfold tSeq yVec
  obtain ⟨p, hp, hdet⟩ := det2_wVec_add7 reg13 (7 * i)
  rw [show 7 * (i + 1) = 7 * i + 7 by omega, hdet, reg13_far p hp, neg_neg]

private noncomputable def p0 : ℝ := (T13 ^ 2 - 1) / T13
private noncomputable def u0 : ℝ := (1 - p0 ^ 2) / T13

private lemma T13_pos : 0 < T13 := by linarith [T13_gt_one]

private lemma p0_eq_reg (i : ℕ) : pSeq reg13 i = p0 := by
  have hp := plucker_p reg13 reg13_near i
  rw [tSeq_reg13, tSeq_reg13, tSeq_reg13] at hp
  unfold p0
  rw [eq_div_iff T13_pos.ne']
  linarith

private lemma u0_eq_reg (i : ℕ) : uSeq reg13 i = u0 := by
  have hu := plucker_u reg13 reg13_near i
  rw [p0_eq_reg, p0_eq_reg, tSeq_reg13] at hu
  unfold u0
  rw [eq_div_iff T13_pos.ne']
  linarith

private lemma reg13_identity : p0 ^ 2 = u0 + u0 ^ 2 := by
  have hm := plucker_main reg13 reg13_near 0
  rw [p0_eq_reg, p0_eq_reg, u0_eq_reg, u0_eq_reg, u0_eq_reg] at hm
  linarith

private lemma T13_poly :
    T13 ^ 6 + 3 * T13 ^ 5 - 6 * T13 ^ 4 - 4 * T13 ^ 3 + 5 * T13 ^ 2 + T13 - 1 = 0 := by
  have hT : T13 ≠ 0 := T13_pos.ne'
  have h1 : p0 * T13 = T13 ^ 2 - 1 := div_mul_cancel₀ _ hT
  have h2 : u0 * T13 = 1 - p0 ^ 2 := div_mul_cancel₀ _ hT
  have h3 := reg13_identity
  have hdeg7 :
      (T13 + 1) * (T13 ^ 6 + 3 * T13 ^ 5 - 6 * T13 ^ 4 - 4 * T13 ^ 3 + 5 * T13 ^ 2 + T13 - 1) =
        0 := by
    have h4 : u0 * T13 ^ 3 = -T13 ^ 4 + 3 * T13 ^ 2 - 1 := by
      have : p0 ^ 2 * T13 ^ 2 = (T13 ^ 2 - 1) ^ 2 := by linear_combination (p0 * T13 + T13 ^ 2 - 1) * h1
      linear_combination T13 ^ 2 * h2 - this
    have h5 : (u0 * T13 ^ 3) ^ 2 + T13 ^ 3 * (u0 * T13 ^ 3) - T13 ^ 4 * (p0 * T13) ^ 2 = 0 := by
      linear_combination -T13 ^ 6 * h3
    rw [h4, h1] at h5
    linear_combination -h5
  rcases mul_eq_zero.mp hdeg7 with hpos | hzero
  · linarith [T13_gt_one]
  · exact hzero

private lemma T13_bounds : (141 / 100 : ℝ) < T13 ∧ T13 < 142 / 100 := by
  have hpoly := T13_poly
  have hgt1 := T13_gt_one
  constructor
  · by_contra! hle
    by_cases hmid : T13 ≤ 5 / 4
    · set y : ℝ := T13 - 1
      have hy0 : 0 < y := by linarith
      have hy1 : y ≤ 1 / 4 := by linarith
      have hy2 : y ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
      have hy3 : y ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := by nlinarith
      have hy4 : y ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := by nlinarith
      have hy5 : y ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := by nlinarith
      have hy6 : y ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := by nlinarith
      have hexp :
          T13 ^ 6 + 3 * T13 ^ 5 - 6 * T13 ^ 4 - 4 * T13 ^ 3 + 5 * T13 ^ 2 + T13 - 1 =
            -1 - 4 * y + 2 * y ^ 2 + 22 * y ^ 3 + 24 * y ^ 4 + 9 * y ^ 5 + y ^ 6 := by
        dsimp only [y]; ring
      linarith
    · let t : ℝ := 141 / 100 - T13
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have ht1 : t ≤ 16 / 100 := by dsimp only [t]; linarith
      have hexp :
          T13 ^ 6 + 3 * T13 ^ 5 - 6 * T13 ^ 4 - 4 * T13 ^ 3 + 5 * T13 ^ 2 + T13 - 1 =
            ((141 / 100 : ℝ) ^ 6 + 3 * (141 / 100) ^ 5 - 6 * (141 / 100) ^ 4 -
              4 * (141 / 100) ^ 3 + 5 * (141 / 100) ^ 2 + 141 / 100 - 1) -
            t * ((6 * (141 / 100 : ℝ) ^ 5 + 15 * (141 / 100) ^ 4 - 24 * (141 / 100) ^ 3 -
                12 * (141 / 100) ^ 2 + 10 * (141 / 100) + 1) -
              (15 * (141 / 100 : ℝ) ^ 4 + 30 * (141 / 100) ^ 3 - 36 * (141 / 100) ^ 2 -
                12 * (141 / 100) + 5) * t) -
            t ^ 3 * ((20 * (141 / 100 : ℝ) ^ 3 + 30 * (141 / 100) ^ 2 - 24 * (141 / 100) - 4) -
              (15 * (141 / 100 : ℝ) ^ 2 + 15 * (141 / 100) - 6) * t) -
            t ^ 5 * ((6 * (141 / 100 : ℝ) + 3) - t) := by
        dsimp only [t]; ring
      have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
      have ht5 : 0 ≤ t ^ 5 := pow_nonneg ht0 5
      have ha1 : 0 ≤ t * ((6 * (141 / 100 : ℝ) ^ 5 + 15 * (141 / 100) ^ 4 -
          24 * (141 / 100) ^ 3 - 12 * (141 / 100) ^ 2 + 10 * (141 / 100) + 1) -
          (15 * (141 / 100 : ℝ) ^ 4 + 30 * (141 / 100) ^ 3 - 36 * (141 / 100) ^ 2 -
            12 * (141 / 100) + 5) * t) := by
        apply mul_nonneg ht0; linarith only [ht1]
      have ha3 : 0 ≤ t ^ 3 * ((20 * (141 / 100 : ℝ) ^ 3 + 30 * (141 / 100) ^ 2 -
          24 * (141 / 100) - 4) -
          (15 * (141 / 100 : ℝ) ^ 2 + 15 * (141 / 100) - 6) * t) := by
        apply mul_nonneg ht3; linarith only [ht1]
      have ha5 : 0 ≤ t ^ 5 * ((6 * (141 / 100 : ℝ) + 3) - t) := by
        apply mul_nonneg ht5; linarith only [ht1]
      have hc0 :
          (141 / 100 : ℝ) ^ 6 + 3 * (141 / 100) ^ 5 - 6 * (141 / 100) ^ 4 -
            4 * (141 / 100) ^ 3 + 5 * (141 / 100) ^ 2 + 141 / 100 - 1 < 0 := by
        norm_num
      linarith only [hpoly, hexp, ha1, ha3, ha5, hc0]
  · by_contra! hge
    let z : ℝ := T13 - 142 / 100
    have hz0 : 0 ≤ z := by dsimp only [z]; linarith only [hge]
    have hexp :
        T13 ^ 6 + 3 * T13 ^ 5 - 6 * T13 ^ 4 - 4 * T13 ^ 3 + 5 * T13 ^ 2 + T13 - 1 =
          ((142 / 100 : ℝ) ^ 6 + 3 * (142 / 100) ^ 5 - 6 * (142 / 100) ^ 4 -
            4 * (142 / 100) ^ 3 + 5 * (142 / 100) ^ 2 + 142 / 100 - 1) +
          (6 * (142 / 100 : ℝ) ^ 5 + 15 * (142 / 100) ^ 4 - 24 * (142 / 100) ^ 3 -
            12 * (142 / 100) ^ 2 + 10 * (142 / 100) + 1) * z +
          (15 * (142 / 100 : ℝ) ^ 4 + 30 * (142 / 100) ^ 3 - 36 * (142 / 100) ^ 2 -
            12 * (142 / 100) + 5) * z ^ 2 +
          (20 * (142 / 100 : ℝ) ^ 3 + 30 * (142 / 100) ^ 2 - 24 * (142 / 100) - 4) * z ^ 3 +
          (15 * (142 / 100 : ℝ) ^ 2 + 15 * (142 / 100) - 6) * z ^ 4 +
          (6 * (142 / 100 : ℝ) + 3) * z ^ 5 + z ^ 6 := by
      dsimp only [z]; ring
    have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
    have hz3 : 0 ≤ z ^ 3 := pow_nonneg hz0 3
    have hz4 : 0 ≤ z ^ 4 := pow_nonneg hz0 4
    have hz5 : 0 ≤ z ^ 5 := pow_nonneg hz0 5
    have hz6 : 0 ≤ z ^ 6 := pow_nonneg hz0 6
    linarith only [hpoly, hexp, hz0, hz2, hz3, hz4, hz5, hz6]

private lemma p0_pos : 0 < p0 := by
  unfold p0
  have h1 := T13_gt_one
  exact div_pos (by nlinarith) T13_pos

private noncomputable def c1 : ℝ := 1 / T13
private noncomputable def c2 : ℝ := 1 - 1 / T13 ^ 2
private noncomputable def K13 : ℝ := p0 * (p0 + c2 * (u0 + 1 / 2))

private lemma c1_c2_identities :
    p0 = c2 * T13 ∧ u0 = c1 - c2 * p0 ∧ 0 < c1 ∧ 0 < c2 ∧ c2 < 1 ∧ 0 < K13 := by
  have hT := T13_pos
  have hgt := T13_gt_one
  have hp0 := p0_pos
  have hp : p0 = c2 * T13 := by unfold p0 c2; field_simp [hT.ne']
  have hu : u0 = c1 - c2 * p0 := by
    unfold u0 c1 c2 p0
    field_simp [hT.ne']
  have hc1 : 0 < c1 := by unfold c1; positivity
  have hc2_pos : 0 < c2 := by
    unfold c2
    have h1 : 1 < T13 ^ 2 := by nlinarith
    have h2 : 1 / T13 ^ 2 < 1 := (div_lt_one (by positivity)).mpr h1
    linarith
  have hc2_lt : c2 < 1 := by unfold c2; linarith [show (0 : ℝ) < 1 / T13 ^ 2 by positivity]
  have hu0_pos : 0 < u0 := by
    obtain ⟨hlo, hhi⟩ := T13_bounds
    have hp_lt : p0 < 1 := by
      unfold p0
      rw [div_lt_one hT]
      nlinarith
    unfold u0
    exact div_pos (by nlinarith) hT
  have hK : 0 < K13 := by unfold K13; positivity
  exact ⟨hp, hu, hc1, hc2_pos, hc2_lt, hK⟩

private lemma quad_log_bound {A B s r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < s) (hr : 0 < r) :
    (2 * A * r ^ 2 + B * r) * Real.log (s / r) ≤ A * (s ^ 2 - r ^ 2) + B * (s - r) := by
  have h1 : Real.log (s / r) ≤ s / r - 1 := Real.log_le_sub_one_of_pos (div_pos hs hr)
  have h2 : Real.log ((s / r) ^ 2) ≤ (s / r) ^ 2 - 1 :=
    Real.log_le_sub_one_of_pos (sq_pos_of_pos (div_pos hs hr))
  rw [Real.log_pow] at h2
  push_cast at h2
  have hb1 : B * r * Real.log (s / r) ≤ B * (s - r) := by
    have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg hB hr.le)
    have heq : B * r * (s / r - 1) = B * (s - r) := by field_simp [hr.ne']
    linarith
  have hb2 : A * r ^ 2 * (2 * Real.log (s / r)) ≤ A * (s ^ 2 - r ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left h2 (mul_nonneg hA (sq_nonneg r))
    have heq : A * r ^ 2 * ((s / r) ^ 2 - 1) = A * (s ^ 2 - r ^ 2) := by field_simp [hr.ne']
    linarith
  linarith

private lemma corner_UU {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    K13 * Real.log (X * Y / p0 ^ 2) ≤
      X * Y - (c1 - c2 * X) * (c1 - c2 * Y) - ((c1 - c2 * X) + (c1 - c2 * Y)) / 2 := by
  obtain ⟨_, hu, hc1, hc2, hc2_lt, _⟩ := c1_c2_identities
  have hp0 := p0_pos
  set s := Real.sqrt (X * Y)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hX hY)
  have hs2 : s ^ 2 = X * Y := Real.sq_sqrt (mul_pos hX hY).le
  have hlog : Real.log (X * Y / p0 ^ 2) = 2 * Real.log (s / p0) := by
    rw [show X * Y / p0 ^ 2 = (s / p0) ^ 2 by rw [div_pow, hs2], Real.log_pow]
    push_cast; ring
  have hamgm : 2 * s ≤ X + Y := by
    have hsq : 0 ≤ (Real.sqrt X - Real.sqrt Y) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt X * Real.sqrt Y = s := (Real.sqrt_mul hX.le Y).symm
    nlinarith [Real.sq_sqrt hX.le, Real.sq_sqrt hY.le]
  set A : ℝ := 1 - c2 ^ 2
  set B : ℝ := 2 * c2 * (c1 + 1 / 2)
  have hA : 0 ≤ A := by dsimp only [A]; nlinarith
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hcoef : 2 * A * p0 ^ 2 + B * p0 = 2 * K13 := by
    dsimp only [A, B]; unfold K13
    rw [hu]; ring
  have hconst : A * p0 ^ 2 + B * p0 - (c1 ^ 2 + c1) = 0 := by
    have hreg := reg13_identity
    rw [hu] at hreg
    dsimp only [A, B]
    linarith
  have hql := quad_log_bound hA hB hs hp0
  rw [hcoef] at hql
  have hrhs :
      X * Y - (c1 - c2 * X) * (c1 - c2 * Y) - ((c1 - c2 * X) + (c1 - c2 * Y)) / 2 =
        A * s ^ 2 + c2 * (c1 + 1 / 2) * (X + Y) - (c1 ^ 2 + c1) := by
    dsimp only [A]; rw [hs2]; ring
  have hBstep : B * s ≤ c2 * (c1 + 1 / 2) * (X + Y) := by
    have hpos : 0 ≤ c2 * (c1 + 1 / 2) := by positivity
    dsimp only [B]
    nlinarith
  rw [hlog, hrhs]
  linarith

private lemma corner_LL {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    K13 * Real.log (X * Y / p0 ^ 2) ≤
      X * Y - (-X) * (-Y) - (-X + -Y) / 2 := by
  obtain ⟨_, hu, hc1, hc2, hc2_lt, hK⟩ := c1_c2_identities
  obtain ⟨hlo, hhi⟩ := T13_bounds
  have hp0 := p0_pos
  set s := Real.sqrt (X * Y)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hX hY)
  have hs2 : s ^ 2 = X * Y := Real.sq_sqrt (mul_pos hX hY).le
  have hlog : Real.log (X * Y / p0 ^ 2) = 2 * Real.log (s / p0) := by
    rw [show X * Y / p0 ^ 2 = (s / p0) ^ 2 by rw [div_pow, hs2], Real.log_pow]
    push_cast; ring
  have hamgm : 2 * s ≤ X + Y := by
    have hsq : 0 ≤ (Real.sqrt X - Real.sqrt Y) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt X * Real.sqrt Y = s := (Real.sqrt_mul hX.le Y).symm
    nlinarith [Real.sq_sqrt hX.le, Real.sq_sqrt hY.le]
  have hratio : 2 * K13 / p0 ≤ (133 / 100 : ℝ) ^ 3 := by
    have hT := T13_pos
    have h1 : 2 * K13 / p0 = 2 * (p0 + c2 * (u0 + 1 / 2)) := by
      unfold K13; field_simp [hp0.ne']
    rw [h1]
    have hp_ub : p0 ≤ 716 / 1000 := by
      unfold p0; rw [div_le_iff₀ hT]; nlinarith only [hlo, hhi]
    have hp_lb : 700 / 1000 ≤ p0 := by
      unfold p0; rw [le_div_iff₀ hT]; nlinarith only [hlo, hhi]
    have hc2_ub : c2 ≤ 505 / 1000 := by
      unfold c2
      have hsq2 : T13 ^ 2 ≤ (142 / 100 : ℝ) ^ 2 := by nlinarith only [hlo, hhi]
      have hinv : 1 / (142 / 100 : ℝ) ^ 2 ≤ 1 / T13 ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hsq2
      linarith
    have hu_ub : u0 ≤ 362 / 1000 := by
      unfold u0; rw [div_le_iff₀ hT]; nlinarith only [hp_lb, hlo]
    have hu_pos : 0 ≤ u0 + 1 / 2 := by
      have : 0 < u0 := by unfold u0; exact div_pos (by nlinarith only [hp_ub, hp_lb]) hT
      linarith
    nlinarith only [hp_ub, hc2, hc2_ub, hu_ub, hu_pos]
  have hlog_ratio : Real.log (2 * K13 / p0) ≤ 99 / 100 := by
    have hstep1 : Real.log (2 * K13 / p0) ≤ Real.log ((133 / 100 : ℝ) ^ 3) :=
      Real.log_le_log (by positivity) hratio
    have hstep2 : Real.log ((133 / 100 : ℝ) ^ 3) = 3 * Real.log (133 / 100) := by
      rw [Real.log_pow]; push_cast; ring
    have hstep3 : Real.log (133 / 100 : ℝ) ≤ 133 / 100 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hlog_split : Real.log (s / p0) = Real.log (s / (2 * K13)) + Real.log (2 * K13 / p0) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp [hp0.ne', hK.ne']
  have hlog_s : Real.log (s / (2 * K13)) ≤ s / (2 * K13) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hmul : 2 * K13 * Real.log (s / p0) ≤ s := by
    rw [hlog_split]
    have hle : Real.log (s / (2 * K13)) + Real.log (2 * K13 / p0) ≤ s / (2 * K13) - 1 / 100 := by
      linarith
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * K13)
    have heq : 2 * K13 * (s / (2 * K13) - 1 / 100) = s - (2 / 100) * K13 := by
      field_simp [hK.ne']
    linarith
  have hrhs : X * Y - (-X) * (-Y) - (-X + -Y) / 2 = (X + Y) / 2 := by ring
  rw [hlog, hrhs]
  linarith

private lemma corner_LU {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    K13 * Real.log (X * Y / p0 ^ 2) ≤
      X * Y - (-X) * (c1 - c2 * Y) - (-X + (c1 - c2 * Y)) / 2 := by
  obtain ⟨_, hu, hc1, hc2, hc2_lt, hK⟩ := c1_c2_identities
  obtain ⟨hlo, hhi⟩ := T13_bounds
  have hp0 := p0_pos
  have hT := T13_pos
  set s := Real.sqrt (X * Y)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hX hY)
  have hs2 : s ^ 2 = X * Y := Real.sq_sqrt (mul_pos hX hY).le
  have hlog : Real.log (X * Y / p0 ^ 2) = 2 * Real.log (s / p0) := by
    rw [show X * Y / p0 ^ 2 = (s / p0) ^ 2 by rw [div_pow, hs2], Real.log_pow]
    push_cast; ring
  set A : ℝ := 1 - c2
  let r : ℝ := 9 / 10
  have hr : 0 < r := by norm_num [r]
  set B : ℝ := (2 * K13 - 2 * A * r ^ 2) / r
  have hp_lb : 700 / 1000 ≤ p0 := by unfold p0; rw [le_div_iff₀ hT]; nlinarith only [hlo, hhi]
  have hp_ub : p0 ≤ 716 / 1000 := by unfold p0; rw [div_le_iff₀ hT]; nlinarith only [hlo, hhi]
  have hc1_lb : 704 / 1000 ≤ c1 := by
    unfold c1; rw [le_div_iff₀ hT]; nlinarith only [hlo, hhi]
  have hc1_ub : c1 ≤ 710 / 1000 := by
    unfold c1; rw [div_le_iff₀ hT]; nlinarith only [hlo, hhi]
  have hc2_lb : 496 / 1000 ≤ c2 := by
    unfold c2
    have hsq : (141 / 100 : ℝ) ^ 2 ≤ T13 ^ 2 := by nlinarith only [hlo, hhi]
    have hinv : 1 / T13 ^ 2 ≤ 1 / (141 / 100 : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hsq
    linarith
  have hc2_ub : c2 ≤ 505 / 1000 := by
    unfold c2
    have hsq2 : T13 ^ 2 ≤ (142 / 100 : ℝ) ^ 2 := by nlinarith only [hlo, hhi]
    have hinv : 1 / (142 / 100 : ℝ) ^ 2 ≤ 1 / T13 ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hsq2
    linarith
  have hu_lb : 340 / 1000 ≤ u0 := by unfold u0; rw [le_div_iff₀ hT]; nlinarith only [hp_ub, hp_lb, hhi]
  have hu_ub : u0 ≤ 362 / 1000 := by unfold u0; rw [div_le_iff₀ hT]; nlinarith only [hp_lb, hlo]
  have hK_lb : 780 / 1000 ≤ K13 := by
    unfold K13
    have h1 : 700 / 1000 + (496 / 1000) * (340 / 1000 + 1 / 2) ≤ p0 + c2 * (u0 + 1 / 2) := by
      nlinarith only [hp_lb, hc2_lb, hu_lb]
    nlinarith only [hp_lb, h1]
  have hK_ub : K13 ≤ 826 / 1000 := by
    unfold K13
    have h1 : p0 + c2 * (u0 + 1 / 2) ≤ 716 / 1000 + (505 / 1000) * (362 / 1000 + 1 / 2) := by
      nlinarith only [hp_ub, hc2, hc2_ub, hu_ub, hu_lb]
    nlinarith only [hp_ub, hp_lb, h1]
  have hB_nonneg : 0 ≤ B := by
    dsimp only [B, A, r]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 9 / 10)]
    linarith only [hK_lb, hc2_lb]
  have hB_ub : B ≤ 105 / 100 := by
    dsimp only [B, A, r]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 9 / 10)]
    linarith only [hK_ub, hc2_ub]
  have hamgm : B * s ≤ (c1 + 1 / 2) * X + (c2 / 2) * Y := by
    have h4 : B ^ 2 ≤ 4 * (c1 + 1 / 2) * (c2 / 2) := by
      nlinarith only [hB_nonneg, hB_ub, hc1_lb, hc2_lb]
    have hsq : 0 ≤ (Real.sqrt ((c1 + 1 / 2) * X) - Real.sqrt ((c2 / 2) * Y)) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt ((c1 + 1 / 2) * X) ^ 2 = (c1 + 1 / 2) * X :=
      Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt ((c2 / 2) * Y) ^ 2 = (c2 / 2) * Y :=
      Real.sq_sqrt (by positivity)
    have hprod : Real.sqrt ((c1 + 1 / 2) * X) * Real.sqrt ((c2 / 2) * Y) =
        Real.sqrt ((c1 + 1 / 2) * (c2 / 2)) * s := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hB_le : B ≤ 2 * Real.sqrt ((c1 + 1 / 2) * (c2 / 2)) := by
      have hsq_rhs : (2 * Real.sqrt ((c1 + 1 / 2) * (c2 / 2))) ^ 2 =
          4 * (c1 + 1 / 2) * (c2 / 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      nlinarith only [h4, hsq_rhs, hB_nonneg, Real.sqrt_nonneg ((c1 + 1 / 2) * (c2 / 2))]
    have hmul_s : B * s ≤ 2 * Real.sqrt ((c1 + 1 / 2) * (c2 / 2)) * s :=
      mul_le_mul_of_nonneg_right hB_le hs.le
    nlinarith only [hsq, h1, h2, hprod, hmul_s]
  have hcoef : 2 * A * r ^ 2 + B * r = 2 * K13 := by
    dsimp only [B]; field_simp [hr.ne']; ring
  have hql := quad_log_bound (by dsimp only [A]; linarith : 0 ≤ A) hB_nonneg hs hr
  rw [hcoef] at hql
  have hlog_split : Real.log (s / p0) = Real.log (s / r) + Real.log (r / p0) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp [hp0.ne', hr.ne']
  have hlog_rp : Real.log (r / p0) ≤ r / p0 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hrp_ub : r / p0 ≤ 9 / 7 := by
    dsimp only [r]; rw [div_le_iff₀ hp0]; linarith only [hp_lb]
  have h2Klog : 2 * K13 * Real.log (r / p0) ≤ 2 * K13 * (2 / 7) := by
    apply mul_le_mul_of_nonneg_left (by linarith only [hlog_rp, hrp_ub]) (by positivity)
  have hconst : 2 * K13 * (2 / 7) ≤ A * r ^ 2 + B * r - c1 / 2 := by
    have hBr : B * r = 2 * K13 - 2 * A * r ^ 2 := by linarith only [hcoef]
    rw [hBr]
    dsimp only [A, r]
    linarith only [hK_lb, hc2_lb, hc1_ub]
  have hrhs :
      X * Y - (-X) * (c1 - c2 * Y) - (-X + (c1 - c2 * Y)) / 2 =
        A * s ^ 2 + ((c1 + 1 / 2) * X + (c2 / 2) * Y) - c1 / 2 := by
    dsimp only [A]; rw [hs2]; ring
  rw [hlog, hlog_split, hrhs]
  linarith only [hql, h2Klog, hconst, hamgm]

private lemma affine_seg_min {a b x xL xU M : ℝ} (hL : xL ≤ x) (hU : x ≤ xU)
    (ha : M ≤ a * xL + b) (hb : M ≤ a * xU + b) : M ≤ a * x + b := by
  by_cases ha0 : 0 ≤ a
  · nlinarith only [ha0, hL, ha]
  · nlinarith only [ha0, hU, hb]

private lemma bilinear_rect_min {u uL uU v vL vU M : ℝ}
    (huL : uL ≤ u) (huU : u ≤ uU) (hvL : vL ≤ v) (hvU : v ≤ vU)
    (hLL : M ≤ -(uL * vL) - (uL + vL) / 2)
    (hLU : M ≤ -(uL * vU) - (uL + vU) / 2)
    (hUL : M ≤ -(uU * vL) - (uU + vL) / 2)
    (hUU : M ≤ -(uU * vU) - (uU + vU) / 2) :
    M ≤ -(u * v) - (u + v) / 2 := by
  have hL : M ≤ -(uL * v) - (uL + v) / 2 := by
    have h := affine_seg_min (a := -uL - 1 / 2) (b := -uL / 2) (M := M) hvL hvU
      (by linarith only [hLL]) (by linarith only [hLU])
    linarith only [h]
  have hU : M ≤ -(uU * v) - (uU + v) / 2 := by
    have h := affine_seg_min (a := -uU - 1 / 2) (b := -uU / 2) (M := M) hvL hvU
      (by linarith only [hUL]) (by linarith only [hUU])
    linarith only [h]
  have h := affine_seg_min (a := -v - 1 / 2) (b := -v / 2) (M := M) huL huU
    (by linarith only [hL]) (by linarith only [hU])
  linarith only [h]

private lemma term_bound {X Y t0 t1 t2 t12 : ℝ}
    (hX : 0 < X) (hY : 0 < Y)
    (ht0 : T13 ≤ t0) (ht1 : T13 ≤ t1) (ht2 : T13 ≤ t2) (ht12 : T13 ≤ t12) :
    let u := 1 / t2 - (1 - 1 / (t0 * t2)) * X
    let v := 1 / t12 - (1 - 1 / (t12 * t1)) * Y
    K13 * Real.log (X * Y / p0 ^ 2) ≤ X * Y - u * v - (u + v) / 2 := by
  intro u v
  have hT := T13_pos
  have ht0_pos : 0 < t0 := lt_of_lt_of_le hT ht0
  have ht1_pos : 0 < t1 := lt_of_lt_of_le hT ht1
  have ht2_pos : 0 < t2 := lt_of_lt_of_le hT ht2
  have ht12_pos : 0 < t12 := lt_of_lt_of_le hT ht12
  have huL : -X ≤ u := by
    have h1 : 0 < 1 / t2 := by positivity
    have h2 : 0 < 1 / (t0 * t2) * X := by positivity
    have heq : u = -X + 1 / t2 + 1 / (t0 * t2) * X := by dsimp only [u]; ring
    linarith
  have huU : u ≤ c1 - c2 * X := by
    have h1 : 1 / t2 ≤ 1 / T13 := one_div_le_one_div_of_le hT ht2
    have h2 : 1 / (t0 * t2) ≤ 1 / T13 ^ 2 := by
      rw [sq]
      exact one_div_le_one_div_of_le (mul_pos hT hT) (mul_le_mul ht0 ht2 hT.le ht0_pos.le)
    have h2x : 1 / (t0 * t2) * X ≤ 1 / T13 ^ 2 * X := mul_le_mul_of_nonneg_right h2 hX.le
    have heq1 : u = -X + 1 / t2 + 1 / (t0 * t2) * X := by dsimp only [u]; ring
    have heq2 : c1 - c2 * X = -X + 1 / T13 + 1 / T13 ^ 2 * X := by unfold c1 c2; ring
    linarith
  have hvL : -Y ≤ v := by
    have h1 : 0 < 1 / t12 := by positivity
    have h2 : 0 < 1 / (t12 * t1) * Y := by positivity
    have heq : v = -Y + 1 / t12 + 1 / (t12 * t1) * Y := by dsimp only [v]; ring
    linarith
  have hvU : v ≤ c1 - c2 * Y := by
    have h1 : 1 / t12 ≤ 1 / T13 := one_div_le_one_div_of_le hT ht12
    have h2 : 1 / (t12 * t1) ≤ 1 / T13 ^ 2 := by
      rw [sq]
      exact one_div_le_one_div_of_le (mul_pos hT hT) (mul_le_mul ht12 ht1 hT.le ht12_pos.le)
    have h2y : 1 / (t12 * t1) * Y ≤ 1 / T13 ^ 2 * Y := mul_le_mul_of_nonneg_right h2 hY.le
    have heq1 : v = -Y + 1 / t12 + 1 / (t12 * t1) * Y := by dsimp only [v]; ring
    have heq2 : c1 - c2 * Y = -Y + 1 / T13 + 1 / T13 ^ 2 * Y := by unfold c1 c2; ring
    linarith
  have hLL := corner_LL hX hY
  have hLU := corner_LU hX hY
  have hUL : K13 * Real.log (X * Y / p0 ^ 2) ≤
      X * Y - (c1 - c2 * X) * (-Y) - ((c1 - c2 * X) + -Y) / 2 := by
    have h := corner_LU hY hX
    rw [mul_comm Y X] at h
    linarith
  have hUU := corner_UU hX hY
  have hrect := bilinear_rect_min huL huU hvL hvU
    (M := K13 * Real.log (X * Y / p0 ^ 2) - X * Y)
    (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

private lemma fin13_sum_shift (f : ℕ → ℝ) (hper : ∀ k, f (k + 13) = f k) (s : ℕ) :
    ∑ i ∈ range 13, f (i + s) = ∑ i ∈ range 13, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    have h1 : ∑ i ∈ range 13, f (i + (s + 1)) = ∑ i ∈ range 13, f ((i + 1) + s) := by
      apply sum_congr rfl; intro i _; rw [show i + (s + 1) = i + 1 + s by omega]
    rw [h1]
    have hstep : ∀ g : ℕ → ℝ, (∀ k, g (k + 13) = g k) →
        ∑ i ∈ range 13, g (i + 1) = ∑ i ∈ range 13, g i := by
      intro g hg
      have hsucc := sum_range_succ g 13
      have hsucc' := sum_range_succ' g 13
      rw [hg 0] at hsucc
      linarith
    exact hstep (fun k => f (k + s)) (fun k => by rw [show k + 13 + s = (k + s) + 13 by omega, hper])

private lemma fin13_prod_shift (f : ℕ → ℝ) (hper : ∀ k, f (k + 13) = f k)
    (hne : ∀ k, f k ≠ 0) (s : ℕ) :
    ∏ i ∈ range 13, f (i + s) = ∏ i ∈ range 13, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    have h1 : ∏ i ∈ range 13, f (i + (s + 1)) = ∏ i ∈ range 13, f ((i + 1) + s) := by
      apply prod_congr rfl; intro i _; rw [show i + (s + 1) = i + 1 + s by omega]
    rw [h1]
    have hstep : ∀ g : ℕ → ℝ, (∀ k, g (k + 13) = g k) → g 0 ≠ 0 →
        ∏ i ∈ range 13, g (i + 1) = ∏ i ∈ range 13, g i := by
      intro g hg hg0
      have hsucc := prod_range_succ g 13
      have hsucc' := prod_range_succ' g 13
      rw [hg 0] at hsucc
      exact mul_right_cancel₀ hg0 (hsucc'.symm.trans hsucc)
    exact hstep (fun k => f (k + s))
      (fun k => by rw [show k + 13 + s = (k + s) + 13 by omega, hper]) (hne (0 + s))

private theorem main_proof : OMA.R_mo_311964_R1.H2 := by
  intro A ⟨hnear, e, he, hleast⟩
  have hbest : e ≤ -T13 := hleast reg13 reg13_near (-T13) reg13_greatest
  have hcap : ∀ p ∈ chordPairs 13 6, pluckerCoordinate A p ≤ -T13 :=
    fun p hp => (he.2 ⟨p, hp, rfl⟩).trans hbest
  have ht_ge : ∀ i : ℕ, T13 ≤ tSeq A i := by
    intro i
    unfold tSeq yVec
    obtain ⟨p, hp, hdet⟩ := det2_wVec_add7 A (7 * i)
    rw [show 7 * (i + 1) = 7 * i + 7 by omega, hdet]
    linarith [hcap p hp]
  have hT := T13_pos
  have hT1 := T13_gt_one
  have hp0 := p0_pos
  have ht_pos : ∀ i : ℕ, 0 < tSeq A i := fun i => lt_of_lt_of_le hT (ht_ge i)
  have hp_pos : ∀ i : ℕ, 0 < pSeq A i := by
    intro i
    have hp := plucker_p A hnear i
    have hmul : 1 < tSeq A i * tSeq A (i + 2) := by
      have hi := ht_ge i
      have hi2 := ht_ge (i + 2)
      nlinarith
    have hpt : 0 < pSeq A i * tSeq A (i + 1) := by linarith
    exact pos_of_mul_pos_left hpt (ht_pos (i + 1)).le
  have hterm : ∀ i : ℕ,
      K13 * Real.log (pSeq A (i + 2) * pSeq A (i + 10) / p0 ^ 2) ≤
        pSeq A (i + 2) * pSeq A (i + 10) - uSeq A i * uSeq A (i + 10) -
          (uSeq A i + uSeq A (i + 10)) / 2 := by
    intro i
    set X := tSeq A i / tSeq A (i + 1) * pSeq A (i + 2)
    set Y := tSeq A (i + 1) / tSeq A i * pSeq A (i + 10)
    have hX : 0 < X := mul_pos (div_pos (ht_pos i) (ht_pos (i + 1))) (hp_pos (i + 2))
    have hY : 0 < Y := mul_pos (div_pos (ht_pos (i + 1)) (ht_pos i)) (hp_pos (i + 10))
    have hXY : X * Y = pSeq A (i + 2) * pSeq A (i + 10) := by
      dsimp only [X, Y]
      field_simp [(ht_pos i).ne', (ht_pos (i + 1)).ne']
    have hu_eq : uSeq A i = 1 / tSeq A (i + 2) - (1 - 1 / (tSeq A i * tSeq A (i + 2))) * X := by
      have hpu := plucker_u A hnear i
      have hpp := plucker_p A hnear i
      dsimp only [X]
      have ht0ne := (ht_pos i).ne'
      have ht1ne := (ht_pos (i + 1)).ne'
      have ht2ne := (ht_pos (i + 2)).ne'
      have h1 : uSeq A i = (1 - pSeq A i * pSeq A (i + 2)) / tSeq A (i + 2) := by
        rw [eq_div_iff ht2ne]; linarith
      have h2 : pSeq A i = (tSeq A i * tSeq A (i + 2) - 1) / tSeq A (i + 1) := by
        rw [eq_div_iff ht1ne]; linarith
      rw [h1, h2]
      field_simp [ht0ne, ht1ne, ht2ne]
    have hv_eq : uSeq A (i + 10) =
        1 / tSeq A (i + 12) - (1 - 1 / (tSeq A (i + 12) * tSeq A (i + 1))) * Y := by
      have hpu := plucker_u A hnear (i + 10)
      have hpp := plucker_p A hnear (i + 12)
      rw [show i + 10 + 2 = i + 12 by omega] at hpu
      rw [show i + 12 + 1 = i + 13 by omega, show i + 12 + 2 = (i + 1) + 13 by omega,
        tSeq_add_13, tSeq_add_13] at hpp
      dsimp only [Y]
      have ht0ne := (ht_pos i).ne'
      have ht1ne := (ht_pos (i + 1)).ne'
      have ht12ne := (ht_pos (i + 12)).ne'
      have h1 : uSeq A (i + 10) =
          (1 - pSeq A (i + 10) * pSeq A (i + 12)) / tSeq A (i + 12) := by
        rw [eq_div_iff ht12ne]; linarith
      have h2 : pSeq A (i + 12) = (tSeq A (i + 12) * tSeq A (i + 1) - 1) / tSeq A i := by
        rw [eq_div_iff ht0ne]; linarith
      rw [h1, h2]
      field_simp [ht0ne, ht1ne, ht12ne]
    have hb := term_bound hX hY (ht_ge i) (ht_ge (i + 1)) (ht_ge (i + 2)) (ht_ge (i + 12))
    rw [hXY, ← hu_eq, ← hv_eq] at hb
    exact hb
  have hsum_le :
      ∑ i ∈ range 13, K13 * Real.log (pSeq A (i + 2) * pSeq A (i + 10) / p0 ^ 2) ≤
        ∑ i ∈ range 13,
          (pSeq A (i + 2) * pSeq A (i + 10) - uSeq A i * uSeq A (i + 10) -
            (uSeq A i + uSeq A (i + 10)) / 2) :=
    sum_le_sum (fun i _ => hterm i)
  have hrhs_zero :
      ∑ i ∈ range 13,
        (pSeq A (i + 2) * pSeq A (i + 10) - uSeq A i * uSeq A (i + 10) -
          (uSeq A i + uSeq A (i + 10)) / 2) = 0 := by
    have hmain : ∀ i ∈ range 13,
        pSeq A (i + 2) * pSeq A (i + 10) - uSeq A i * uSeq A (i + 10) -
          (uSeq A i + uSeq A (i + 10)) / 2 =
          uSeq A (i + 5) - (uSeq A i + uSeq A (i + 10)) / 2 := by
      intro i _
      linarith [plucker_main A hnear i]
    rw [sum_congr rfl hmain, sum_sub_distrib]
    have hdiv : ∑ i ∈ range 13, (uSeq A i + uSeq A (i + 10)) / 2 =
        ((∑ i ∈ range 13, uSeq A i) + ∑ i ∈ range 13, uSeq A (i + 10)) / 2 := by
      rw [← sum_add_distrib, ← sum_div]
    rw [hdiv, fin13_sum_shift (uSeq A) (uSeq_add_13 A) 5,
      fin13_sum_shift (uSeq A) (uSeq_add_13 A) 10]
    ring
  have hlhs_eq :
      ∑ i ∈ range 13, K13 * Real.log (pSeq A (i + 2) * pSeq A (i + 10) / p0 ^ 2) =
        2 * K13 * ∑ i ∈ range 13, Real.log (pSeq A i / p0) := by
    rw [← mul_sum]
    have hsplit : ∀ i ∈ range 13,
        Real.log (pSeq A (i + 2) * pSeq A (i + 10) / p0 ^ 2) =
          Real.log (pSeq A (i + 2) / p0) + Real.log (pSeq A (i + 10) / p0) := by
      intro i _
      rw [← Real.log_mul (div_pos (hp_pos (i + 2)) hp0).ne' (div_pos (hp_pos (i + 10)) hp0).ne']
      congr 1; ring
    rw [sum_congr rfl hsplit, sum_add_distrib,
      fin13_sum_shift (fun k => Real.log (pSeq A k / p0)) (fun k => by rw [pSeq_add_13]) 2,
      fin13_sum_shift (fun k => Real.log (pSeq A k / p0)) (fun k => by rw [pSeq_add_13]) 10]
    ring
  have hlog_le_zero : ∑ i ∈ range 13, Real.log (pSeq A i / p0) ≤ 0 := by
    have hK := c1_c2_identities.2.2.2.2.2
    rw [hlhs_eq, hrhs_zero] at hsum_le
    nlinarith
  have hprod_le : ∏ i ∈ range 13, (pSeq A i / p0) ≤ 1 := by
    have hlog_prod : Real.log (∏ i ∈ range 13, (pSeq A i / p0)) =
        ∑ i ∈ range 13, Real.log (pSeq A i / p0) :=
      Real.log_prod (fun i _ => (div_pos (hp_pos i) hp0).ne')
    rw [← hlog_prod] at hlog_le_zero
    have hpos_prod : 0 < ∏ i ∈ range 13, (pSeq A i / p0) :=
      prod_pos (fun i _ => div_pos (hp_pos i) hp0)
    have hexp := Real.exp_le_exp.mpr hlog_le_zero
    rwa [Real.exp_log hpos_prod, Real.exp_zero] at hexp
  have hfactor : ∀ i : ℕ,
      pSeq A i * tSeq A (i + 1) = (tSeq A i * tSeq A (i + 2)) * (1 - 1 / (tSeq A i * tSeq A (i + 2))) := by
    intro i
    have hne1 : tSeq A i ≠ 0 := (ht_pos i).ne'
    have hne2 : tSeq A (i + 2) ≠ 0 := (ht_pos (i + 2)).ne'
    rw [plucker_p A hnear i]
    field_simp [hne1, hne2]
  have hprod_p :
      ∏ i ∈ range 13, pSeq A i =
        (∏ i ∈ range 13, tSeq A i) *
          ∏ i ∈ range 13, (1 - 1 / (tSeq A i * tSeq A (i + 2))) := by
    have hmul :
        (∏ i ∈ range 13, pSeq A i) * ∏ i ∈ range 13, tSeq A (i + 1) =
          (∏ i ∈ range 13, tSeq A i) * (∏ i ∈ range 13, tSeq A (i + 2)) *
            ∏ i ∈ range 13, (1 - 1 / (tSeq A i * tSeq A (i + 2))) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      exact hfactor i
    rw [fin13_prod_shift (tSeq A) (tSeq_add_13 A) (fun k => (ht_pos k).ne') 1,
      fin13_prod_shift (tSeq A) (tSeq_add_13 A) (fun k => (ht_pos k).ne') 2] at hmul
    have htp : ∏ i ∈ range 13, tSeq A i ≠ 0 := (prod_pos (fun i _ => ht_pos i)).ne'
    have hmul' :
        (∏ i ∈ range 13, pSeq A i) * ∏ i ∈ range 13, tSeq A i =
          ((∏ i ∈ range 13, tSeq A i) * ∏ i ∈ range 13, (1 - 1 / (tSeq A i * tSeq A (i + 2)))) *
            ∏ i ∈ range 13, tSeq A i := by linarith
    exact mul_right_cancel₀ htp hmul'
  have hprod_p0 : ∏ i ∈ range 13, p0 = T13 ^ 13 * (1 - 1 / T13 ^ 2) ^ 13 := by
    rw [prod_const, card_range, ← mul_pow]
    congr 1
    unfold p0
    field_simp [hT.ne']
  have hprod_p_le : ∏ i ∈ range 13, pSeq A i ≤ T13 ^ 13 * (1 - 1 / T13 ^ 2) ^ 13 := by
    rw [← hprod_p0]
    rw [prod_div_distrib, div_le_one (prod_pos (fun _ _ => hp0))] at hprod_le
    exact hprod_le
  have hprod_t_ge : T13 ^ 13 ≤ ∏ i ∈ range 13, tSeq A i := by
    calc T13 ^ 13 = ∏ _i ∈ range 13, T13 := by rw [prod_const, card_range]
      _ ≤ ∏ i ∈ range 13, tSeq A i := prod_le_prod (fun _ _ => hT.le) (fun i _ => ht_ge i)
  have hprod_fac_ge : (1 - 1 / T13 ^ 2) ^ 13 ≤
      ∏ i ∈ range 13, (1 - 1 / (tSeq A i * tSeq A (i + 2))) := by
    have hbase : 0 < 1 - 1 / T13 ^ 2 := c1_c2_identities.2.2.2.1
    calc (1 - 1 / T13 ^ 2) ^ 13 = ∏ _i ∈ range 13, (1 - 1 / T13 ^ 2) := by
          rw [prod_const, card_range]
      _ ≤ ∏ i ∈ range 13, (1 - 1 / (tSeq A i * tSeq A (i + 2))) := by
          apply prod_le_prod (fun _ _ => hbase.le)
          intro i _
          have hmul_ge : T13 ^ 2 ≤ tSeq A i * tSeq A (i + 2) := by
            rw [sq]; exact mul_le_mul (ht_ge i) (ht_ge (i + 2)) hT.le (ht_pos i).le
          have hinv : 1 / (tSeq A i * tSeq A (i + 2)) ≤ 1 / T13 ^ 2 :=
            one_div_le_one_div_of_le (sq_pos_of_pos hT) hmul_ge
          linarith
  have hprod_t_eq : ∏ i ∈ range 13, tSeq A i = T13 ^ 13 := by
    have hfac_pos : 0 < (1 - 1 / T13 ^ 2) ^ 13 := pow_pos c1_c2_identities.2.2.2.1 13
    have hmul_ge : T13 ^ 13 * (1 - 1 / T13 ^ 2) ^ 13 ≤
        (∏ i ∈ range 13, tSeq A i) * (1 - 1 / T13 ^ 2) ^ 13 :=
      mul_le_mul_of_nonneg_right hprod_t_ge hfac_pos.le
    have hmul_ge2 : (∏ i ∈ range 13, tSeq A i) * (1 - 1 / T13 ^ 2) ^ 13 ≤
        (∏ i ∈ range 13, tSeq A i) * ∏ i ∈ range 13, (1 - 1 / (tSeq A i * tSeq A (i + 2))) :=
      mul_le_mul_of_nonneg_left hprod_fac_ge (prod_pos (fun i _ => ht_pos i)).le
    have heq : (∏ i ∈ range 13, tSeq A i) * (1 - 1 / T13 ^ 2) ^ 13 =
        T13 ^ 13 * (1 - 1 / T13 ^ 2) ^ 13 := by linarith [hprod_p, hprod_p_le]
    exact mul_right_cancel₀ hfac_pos.ne' heq
  have ht_eq : ∀ i ∈ range 13, tSeq A i = T13 := by
    intro i hi
    by_contra hne
    have hlt : T13 < tSeq A i := lt_of_le_of_ne (ht_ge i) (Ne.symm hne)
    have hstrict : T13 ^ 13 < ∏ j ∈ range 13, tSeq A j := by
      have h1 : ∏ j ∈ range 13, T13 = T13 * ∏ j ∈ (range 13).erase i, T13 :=
        (mul_prod_erase (range 13) (fun _ => T13) hi).symm
      have h2 : ∏ j ∈ range 13, tSeq A j = tSeq A i * ∏ j ∈ (range 13).erase i, tSeq A j :=
        (mul_prod_erase (range 13) (tSeq A) hi).symm
      have hrest : ∏ j ∈ (range 13).erase i, T13 ≤ ∏ j ∈ (range 13).erase i, tSeq A j :=
        prod_le_prod (fun _ _ => hT.le) (fun j _ => ht_ge j)
      have hrest_pos : 0 < ∏ j ∈ (range 13).erase i, T13 := prod_pos (fun _ _ => hT)
      have hlt1 : T13 * ∏ j ∈ (range 13).erase i, T13 <
          tSeq A i * ∏ j ∈ (range 13).erase i, T13 :=
        mul_lt_mul_of_pos_right hlt hrest_pos
      have hle2 : tSeq A i * ∏ j ∈ (range 13).erase i, T13 ≤
          tSeq A i * ∏ j ∈ (range 13).erase i, tSeq A j :=
        mul_le_mul_of_nonneg_left hrest (ht_pos i).le
      rw [show T13 ^ 13 = ∏ _j ∈ range 13, T13 by rw [prod_const, card_range], h1, h2]
      linarith
    linarith
  refine ⟨-T13, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := plucker_far_eq_det2_wVec A p hp
  have hti := ht_eq i.val (mem_range.mpr i.isLt)
  unfold tSeq yVec at hti
  rw [show 7 * (i.val + 1) = 7 * i.val + 7 by omega] at hti
  linarith

end OMA.P_mo_311964_R1_H2

theorem OMA.solution : OMA.R_mo_311964_R1.H2 := OMA.P_mo_311964_R1_H2.main_proof
