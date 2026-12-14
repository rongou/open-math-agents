import OMAStatements.S_oeis_a267470
open PowerSeries

-- Problem: A267470: Number of length-n 0..7 arrays with no following elements larger than the first repeated value.
-- Upstream: formal-conjectures statements/oeis-a267470.lean:0 (declaration OMA.S_oeis_a267470.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea (as for A267465 and A267466): split an array of length m+1 into its first entry v
-- and the rest (Fin.consEquiv). Let V(m, v) count the admissible arrays of length m+1 that start
-- with v, and B(m, v) the arrays of length m with all entries at most v, so B(m, v) = (v+1)^m.
-- Looking at the second entry u: if u = v, the first repeated value is v and the rest must be at
-- most v; otherwise the array is admissible iff its tail is. So
-- V(m+1, v) = B(m, v) + Sum_{u != v} V(m, u), and summing over v,
-- a(m+2) = 7a(m+1) + 1 + 2^m + ... + 8^m with a(1) = 8. This gives the closed form by induction,
-- the closed form is annihilated by (1 - x)(1 - 2x)...(1 - 6x)(1 - 7x)^2(1 - 8x) (a ring
-- identity), and the g.f. follows by comparing coefficients.

namespace P1A267470

open OMA.S_oeis_a267470

theorem ok_cc (x y : ℕ) (t : List ℕ) :
    ok (x :: y :: t) = if x = y then t.all (fun c => decide (c ≤ x)) else ok (y :: t) := by
  rw [ok.eq_1]

theorem ok_one (x : ℕ) : ok [x] = true := by
  simp [ok]

theorem hL (m : ℕ) (x : Fin (m + 1) → Fin 8) :
    List.ofFn (fun i => ((x i : Fin 8) : ℕ)) =
      ((x 0 : Fin 8) : ℕ) :: List.ofFn (fun i => ((Fin.tail x i : Fin 8) : ℕ)) :=
  List.ofFn_succ

theorem consSplit (m : ℕ) (P : List ℕ → Bool) :
    (∑ x : Fin (m + 1) → Fin 8,
        if P (List.ofFn (fun i => ((x i : Fin 8) : ℕ))) = true then (1 : ℕ) else 0) =
      ∑ v : Fin 8, ∑ t : Fin m → Fin 8,
        if P ((v : ℕ) :: List.ofFn (fun i => ((t i : Fin 8) : ℕ))) = true then (1 : ℕ) else 0 := by
  have h1 := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 8)).symm
    (fun x : Fin (m + 1) → Fin 8 =>
      if P (List.ofFn (fun i => ((x i : Fin 8) : ℕ))) = true then (1 : ℕ) else 0)
    (fun p : Fin 8 × (Fin m → Fin 8) =>
      if P ((p.1 : ℕ) :: List.ofFn (fun i => ((p.2 i : Fin 8) : ℕ))) = true then (1 : ℕ) else 0)
    (fun x => congrArg (fun l => if P l = true then (1 : ℕ) else 0) (hL m x))
  exact h1.trans (Fintype.sum_prod_type _)

theorem hB (v : ℕ) (m : ℕ) : (∑ s : Fin m → Fin 8,
    if (List.ofFn (fun i => ((s i : Fin 8) : ℕ))).all (fun c => decide (c ≤ v)) = true
      then (1 : ℕ) else 0) =
    (∑ u : Fin 8, if (u : ℕ) ≤ v then (1 : ℕ) else 0) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, Fintype.sum_unique, List.ofFn_zero, List.all_nil,
      if_pos (show true = true from rfl)]
  | succ m ih =>
    rw [consSplit m (fun l => l.all (fun c => decide (c ≤ v)))]
    have hpt : ∀ (u : Fin 8) (t : Fin m → Fin 8),
        (if (((u : ℕ) :: List.ofFn (fun i => ((t i : Fin 8) : ℕ))).all
          (fun c => decide (c ≤ v))) = true then (1 : ℕ) else 0) =
        (if (u : ℕ) ≤ v then (1 : ℕ) else 0) *
          (if (List.ofFn (fun i => ((t i : Fin 8) : ℕ))).all (fun c => decide (c ≤ v)) = true
            then (1 : ℕ) else 0) := by
      intro u t
      rw [ite_zero_mul_ite_zero, one_mul]
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
    simp only [hpt, ← Finset.mul_sum]
    rw [ih, ← Finset.sum_mul]
    ring

end P1A267470

open OMA.S_oeis_a267470 P1A267470 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267470.main := by
  obtain ⟨B, hBd⟩ : ∃ B : ℕ → Fin 8 → ℕ, ∀ m v, B m v = ∑ s : Fin m → Fin 8,
      (if (List.ofFn (fun i => ((s i : Fin 8) : ℕ))).all (fun c => decide (c ≤ (v : ℕ))) = true
        then (1 : ℕ) else 0) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V : ℕ → Fin 8 → ℕ, ∀ m v, V m v = ∑ t : Fin m → Fin 8,
      (if ok ((v : ℕ) :: List.ofFn (fun i => ((t i : Fin 8) : ℕ))) = true then (1 : ℕ) else 0) :=
    ⟨_, fun _ _ => rfl⟩
  have hV0 : ∀ v, V 0 v = 1 := by
    intro v
    rw [hVd, Fintype.sum_unique, List.ofFn_zero, if_pos (ok_one (v : ℕ))]
  have hV1 : ∀ m v, V (m + 1) v = ∑ u : Fin 8, (if v = u then B m v else V m u) := by
    intro m v
    rw [hVd, consSplit m (fun l => ok ((v : ℕ) :: l))]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases h : v = u
    · rw [if_pos h, hBd]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [ok_cc, if_pos (show (v : ℕ) = (u : ℕ) from congrArg Fin.val h)]
    · rw [if_neg h, hVd]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [ok_cc, if_neg (show ¬ ((v : ℕ) = (u : ℕ)) from fun h' => h (Fin.ext h'))]
  have hV2 : ∀ m v, V (m + 1) v + V m v = B m v + ∑ u : Fin 8, V m u := by
    intro m v
    have hpt : ∀ u ∈ (Finset.univ : Finset (Fin 8)),
        (if v = u then B m v else V m u) + (if v = u then V m u else 0) =
          (if v = u then B m v else 0) + V m u := by
      intro u _
      by_cases h : v = u
      · rw [if_pos h, if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, if_neg h, zero_add, add_zero]
    have hs := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ v), if_pos (Finset.mem_univ v), ← hV1 m v] at hs
    exact hs
  have hA : ∀ m, ∑ v : Fin 8, V (m + 1) v = 7 * ∑ v : Fin 8, V m v + ∑ v : Fin 8, B m v := by
    intro m
    have hpt : ∀ v ∈ (Finset.univ : Finset (Fin 8)),
        V (m + 1) v + V m v = B m v + ∑ u : Fin 8, V m u := fun v _ => hV2 m v
    have hs := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hs
    omega
  have hBs : ∀ m, ∑ v : Fin 8, B m v =
      1 + 2 ^ m + 3 ^ m + 4 ^ m + 5 ^ m + 6 ^ m + 7 ^ m + 8 ^ m := by
    intro m
    have c0 : (∑ u : Fin 8, if (u : ℕ) ≤ ((0 : Fin 8) : ℕ) then (1 : ℕ) else 0) = 1 := by
      rw [Fin.sum_univ_eight]
      decide
    have c1 : (∑ u : Fin 8, if (u : ℕ) ≤ ((1 : Fin 8) : ℕ) then (1 : ℕ) else 0) = 2 := by
      rw [Fin.sum_univ_eight]
      decide
    have c2 : (∑ u : Fin 8, if (u : ℕ) ≤ ((2 : Fin 8) : ℕ) then (1 : ℕ) else 0) = 3 := by
      rw [Fin.sum_univ_eight]
      decide
    have c3 : (∑ u : Fin 8, if (u : ℕ) ≤ ((3 : Fin 8) : ℕ) then (1 : ℕ) else 0) = 4 := by
      rw [Fin.sum_univ_eight]
      decide
    have c4 : (∑ u : Fin 8, if (u : ℕ) ≤ ((4 : Fin 8) : ℕ) then (1 : ℕ) else 0) = 5 := by
      rw [Fin.sum_univ_eight]
      decide
    have c5 : (∑ u : Fin 8, if (u : ℕ) ≤ ((5 : Fin 8) : ℕ) then (1 : ℕ) else 0) = 6 := by
      rw [Fin.sum_univ_eight]
      decide
    have c6 : (∑ u : Fin 8, if (u : ℕ) ≤ ((6 : Fin 8) : ℕ) then (1 : ℕ) else 0) = 7 := by
      rw [Fin.sum_univ_eight]
      decide
    have c7 : (∑ u : Fin 8, if (u : ℕ) ≤ ((7 : Fin 8) : ℕ) then (1 : ℕ) else 0) = 8 := by
      rw [Fin.sum_univ_eight]
      decide
    rw [Fin.sum_univ_eight, hBd, hBd, hBd, hBd, hBd, hBd, hBd, hBd,
      hB ((0 : Fin 8) : ℕ) m, hB ((1 : Fin 8) : ℕ) m, hB ((2 : Fin 8) : ℕ) m,
      hB ((3 : Fin 8) : ℕ) m, hB ((4 : Fin 8) : ℕ) m, hB ((5 : Fin 8) : ℕ) m,
      hB ((6 : Fin 8) : ℕ) m, hB ((7 : Fin 8) : ℕ) m, c0, c1, c2, c3, c4, c5, c6, c7, one_pow]
  have hAa : ∀ m, a (m + 1) = ∑ v : Fin 8, V m v := by
    intro m
    unfold a
    rw [Finset.card_filter, consSplit m ok]
    exact Finset.sum_congr rfl (fun v _ => (hVd m v).symm)
  have a1 : a 1 = 8 := by
    have h := hAa 0
    rw [Fin.sum_univ_eight, hV0, hV0, hV0, hV0, hV0, hV0, hV0, hV0] at h
    exact h
  have hrec : ∀ m, a (m + 1 + 1) =
      7 * a (m + 1) + (1 + 2 ^ m + 3 ^ m + 4 ^ m + 5 ^ m + 6 ^ m + 7 ^ m + 8 ^ m) := by
    intro m
    rw [hAa (m + 1), hA m, hBs m, hAa m]
  have hq : ∀ m : ℕ, (a (m + 1) : ℚ) = (-980 - 147 * 2 ^ (m + 3) - 245 * 2 ^ (2 * m + 3) -
      490 * 3 ^ (m + 1) - 245 * 2 ^ (m + 3) * 3 ^ (m + 1) - 588 * 5 ^ (m + 1) +
      7818 * 7 ^ (m + 1) + 735 * 8 ^ (m + 1) + 120 * 7 ^ (m + 1) * ((m : ℚ) + 1)) / 5880 := by
    intro m
    induction m with
    | zero => norm_num [a1]
    | succ k ih =>
      have hc : (a (k + 1 + 1) : ℚ) = 7 * (a (k + 1) : ℚ) +
          (1 + 2 ^ k + 3 ^ k + 4 ^ k + 5 ^ k + 6 ^ k + 7 ^ k + 8 ^ k) := by
        exact_mod_cast hrec k
      have h4 : (4 : ℚ) ^ k = 2 ^ k * 2 ^ k := by
        rw [← mul_pow]
        norm_num
      have h6 : (6 : ℚ) ^ k = 2 ^ k * 3 ^ k := by
        rw [← mul_pow]
        norm_num
      rw [hc, ih]
      push_cast
      linear_combination h4 + h6
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b : ℕ → ℚ, ∀ n, b n = (a (n + 1) : ℚ) := ⟨_, fun _ => rfl⟩
    have hmk : mk (fun n => (a (n + 1) : ℚ)) = mk b := by
      congr 1
      funext n
      exact (hb n).symm
    have hbq : ∀ m, b m = (-980 - 147 * 2 ^ (m + 3) - 245 * 2 ^ (2 * m + 3) -
        490 * 3 ^ (m + 1) - 245 * 2 ^ (m + 3) * 3 ^ (m + 1) - 588 * 5 ^ (m + 1) +
        7818 * 7 ^ (m + 1) + 735 * 8 ^ (m + 1) + 120 * 7 ^ (m + 1) * ((m : ℚ) + 1)) / 5880 :=
      fun m => (hb m).trans (hq m)
    have hr9 : ∀ m, 9 ≤ m →
        b m - 43 * b (m - 1) + 798 * b (m - 2) - 8358 * b (m - 3) + 54201 * b (m - 4) -
          224427 * b (m - 5) + 589112 * b (m - 6) - 936452 * b (m - 7) +
          807408 * b (m - 8) - 282240 * b (m - 9) = 0 := by
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
      rw [show k + 9 - 1 = k + 8 by omega, show k + 9 - 2 = k + 7 by omega,
        show k + 9 - 3 = k + 6 by omega, show k + 9 - 4 = k + 5 by omega,
        show k + 9 - 5 = k + 4 by omega, show k + 9 - 6 = k + 3 by omega,
        show k + 9 - 7 = k + 2 by omega, show k + 9 - 8 = k + 1 by omega,
        show k + 9 - 9 = k by omega,
        hbq (k + 9), hbq (k + 8), hbq (k + 7), hbq (k + 6), hbq (k + 5), hbq (k + 4),
        hbq (k + 3), hbq (k + 2), hbq (k + 1), hbq k]
      push_cast
      ring
    have gfb : mk b *
        ((1 - X) * (1 - 2 * X) * (1 - 3 * X) *
          (1 - 4 * X) * (1 - 5 * X) * (1 - 6 * X) *
          (1 - 7 * X) ^ 2 * (1 - 8 * X)) =
        4 * (2 - 70 * X + 1029 * X ^ 2 -
          8253 * X ^ 3 + 39228 * X ^ 4 - 112119 * X ^ 5 +
          185785 * X ^ 6 - 160106 * X ^ 7 +
          53244 * X ^ 8) := by
      have e : mk b *
          ((1 - X) * (1 - 2 * X) * (1 - 3 * X) *
            (1 - 4 * X) * (1 - 5 * X) * (1 - 6 * X) *
            (1 - 7 * X) ^ 2 * (1 - 8 * X)) =
          mk b
            - (C : ℚ →+* PowerSeries ℚ) 43 * (mk b * X ^ 1)
            + (C : ℚ →+* PowerSeries ℚ) 798 * (mk b * X ^ 2)
            - (C : ℚ →+* PowerSeries ℚ) 8358 *
              (mk b * X ^ 3)
            + (C : ℚ →+* PowerSeries ℚ) 54201 *
              (mk b * X ^ 4)
            - (C : ℚ →+* PowerSeries ℚ) 224427 *
              (mk b * X ^ 5)
            + (C : ℚ →+* PowerSeries ℚ) 589112 *
              (mk b * X ^ 6)
            - (C : ℚ →+* PowerSeries ℚ) 936452 *
              (mk b * X ^ 7)
            + (C : ℚ →+* PowerSeries ℚ) 807408 *
              (mk b * X ^ 8)
            - (C : ℚ →+* PowerSeries ℚ) 282240 *
              (mk b * X ^ 9) := by
        rw [map_ofNat (C : ℚ →+* PowerSeries ℚ) 43,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 798,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 8358,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 54201,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 224427,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 589112,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 936452,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 807408,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 282240]
        ring
      have e2 : (4 * (2 - 70 * X + 1029 * X ^ 2 -
          8253 * X ^ 3 + 39228 * X ^ 4 - 112119 * X ^ 5 +
          185785 * X ^ 6 - 160106 * X ^ 7 +
          53244 * X ^ 8) : PowerSeries ℚ) =
          (C : ℚ →+* PowerSeries ℚ) 8 * X ^ 0
            - (C : ℚ →+* PowerSeries ℚ) 280 * X ^ 1
            + (C : ℚ →+* PowerSeries ℚ) 4116 * X ^ 2
            - (C : ℚ →+* PowerSeries ℚ) 33012 * X ^ 3
            + (C : ℚ →+* PowerSeries ℚ) 156912 * X ^ 4
            - (C : ℚ →+* PowerSeries ℚ) 448476 * X ^ 5
            + (C : ℚ →+* PowerSeries ℚ) 743140 * X ^ 6
            - (C : ℚ →+* PowerSeries ℚ) 640424 * X ^ 7
            + (C : ℚ →+* PowerSeries ℚ) 212976 * X ^ 8 := by
        rw [map_ofNat (C : ℚ →+* PowerSeries ℚ) 8,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 280,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 4116,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 33012,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 156912,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 448476,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 743140,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 640424,
          map_ofNat (C : ℚ →+* PowerSeries ℚ) 212976]
        ring
      rw [e, e2]
      ext m
      simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow',
        coeff_mk, coeff_C]
      rcases Nat.lt_or_ge m 9 with hm | hm
      · interval_cases m
        · norm_num [hbq]
        · norm_num [hbq]
        · norm_num [hbq]
        · norm_num [hbq]
        · norm_num [hbq]
        · norm_num [hbq]
        · norm_num [hbq]
        · norm_num [hbq]
        · norm_num [hbq]
      · simp (disch := omega) only [if_pos, if_neg]
        linarith [hr9 m hm]
    rw [hmk]
    calc X * mk b *
          ((1 - X) * (1 - 2 * X) * (1 - 3 * X) *
            (1 - 4 * X) * (1 - 5 * X) * (1 - 6 * X) *
            (1 - 7 * X) ^ 2 * (1 - 8 * X))
        = X * (mk b *
          ((1 - X) * (1 - 2 * X) * (1 - 3 * X) *
            (1 - 4 * X) * (1 - 5 * X) * (1 - 6 * X) *
            (1 - 7 * X) ^ 2 * (1 - 8 * X))) := by
          ring
      _ = X * (4 * (2 - 70 * X + 1029 * X ^ 2 -
          8253 * X ^ 3 + 39228 * X ^ 4 - 112119 * X ^ 5 +
          185785 * X ^ 6 - 160106 * X ^ 7 +
          53244 * X ^ 8)) := by
          rw [gfb]
      _ = 4 * X * (2 - 70 * X + 1029 * X ^ 2 -
          8253 * X ^ 3 + 39228 * X ^ 4 - 112119 * X ^ 5 +
          185785 * X ^ 6 - 160106 * X ^ 7 +
          53244 * X ^ 8) := by
          ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hq m]
    push_cast
    ring
