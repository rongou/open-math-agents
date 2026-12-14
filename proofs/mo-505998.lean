import OMAStatements.S_mo_505998
import Mathlib

-- Problem: mo-505998
-- Upstream: https://mathoverflow.net/questions/505998
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_505998

open OMA.S_mo_505998

private theorem solves_dvd (n x k s : ℤ) (p : ℕ) :
    Solves n x k s p ↔
      Admissible n x ∧ p.Prime ∧ (p : ℤ) ∣ cubicDefect n x k ∧
        s ^ 2 = k * (p : ℤ) + 4 * n ^ 2 - 3 * x ^ 2 ∧
        (s - 3 * x) ∣ quadraticDefect n x k := by
  simp only [Solves, cubicDefect, quadraticDefect, Int.modEq_iff_dvd, abs_dvd]
  rw [← Int.dvd_neg (a := (p : ℤ)), ← Int.dvd_neg (a := s - 3 * x)]
  simp only [neg_sub]

theorem shift (n x k d : ℤ) (p : ℕ) :
    Solves n x k (d + 3*x) p ↔
      Admissible n x ∧ p.Prime ∧ (p : ℤ) ∣ cubicDefect n x k ∧
        d ∣ quadraticDefect n x k ∧ k*(p : ℤ) = primeNumerator n x d := by
  rw [solves_dvd, add_sub_cancel_right]
  constructor
  · rintro ⟨ha, hp, hc, hs, hd⟩
    exact ⟨ha, hp, hc, hd, by unfold primeNumerator; linear_combination -hs⟩
  · rintro ⟨ha, hp, hc, hd, he⟩
    refine ⟨ha, hp, hc, ?_, hd⟩
    unfold primeNumerator at he
    linear_combination -he

theorem search (n x k : ℤ) (p : ℕ) (hk : k ≠ 0) :
    (∃ s, Solves n x k s p) ↔
      Admissible n x ∧ p.Prime ∧ (p : ℤ) ∣ cubicDefect n x k ∧
      ∃ d : ℤ, d ∣ quadraticDefect n x k ∧
        k ∣ primeNumerator n x d ∧ (p : ℤ) = primeNumerator n x d / k := by
  constructor
  · rintro ⟨s, hs⟩
    have h := (shift n x k (s - 3*x) p).mp (by simpa only [sub_add_cancel] using hs)
    obtain ⟨ha, hp, hc, hd, hq⟩ := h
    exact ⟨ha, hp, hc, s - 3*x, hd, ⟨(p : ℤ), hq.symm⟩,
      by rw [← hq, Int.mul_ediv_cancel_left _ hk]⟩
  · rintro ⟨ha, hp, hc, d, hd, hn, hq⟩
    refine ⟨d + 3*x, (shift n x k d p).mpr ⟨ha, hp, hc, hd, ?_⟩⟩
    rw [hq, mul_comm, Int.ediv_mul_cancel hn]

theorem zeroDefect (n x k : ℤ) :
    cubicDefect n x k = 0 ↔ ∃ y : ℤ, k = 8*y ∧ IntegralPoint n x y := by
  unfold cubicDefect
  constructor
  · intro h
    have hs : k ^ 2 = 64 * cubic n x := sub_eq_zero.mp h
    have h64 : (64 : ℤ) ∣ k ^ 2 := ⟨cubic n x, hs⟩
    have hn : (8 : ℕ) ^ 2 ∣ k.natAbs ^ 2 := by
      have hh := Int.natAbs_dvd_natAbs.mpr h64
      rw [Int.natAbs_pow] at hh
      exact hh
    have h8 : (8 : ℕ) ∣ k.natAbs := by
      have hd := (Nat.dvd_pow_iff_ceilRoot_dvd (n := 2) (by decide)).mp hn
      simpa only [Nat.ceilRoot_pow_self (by decide : 2 ≠ 0)] using hd
    obtain ⟨y, hy⟩ : (8 : ℤ) ∣ k := Int.natAbs_dvd_natAbs.mp h8
    refine ⟨y, hy, ?_⟩
    change y ^ 2 = cubic n x
    rw [hy] at hs
    nlinarith only [hs]
  · rintro ⟨y, rfl, hy⟩
    change y ^ 2 = cubic n x at hy
    linear_combination 64 * hy

theorem bounds (n x k s : ℤ) (p : ℕ) (hs : Solves n x k s p) :
    (cubicDefect n x k ≠ 0 → p ≤ (cubicDefect n x k).natAbs) ∧
      (quadraticDefect n x k ≠ 0 →
        (s - 3*x).natAbs ≤ (quadraticDefect n x k).natAbs) := by
  obtain ⟨_, _, hc, _, hd⟩ := (solves_dvd n x k s p).mp hs
  constructor <;> intro hn
  · exact Nat.le_of_dvd (by simpa using hn) (Int.natAbs_dvd_natAbs.mpr hc)
  · exact Nat.le_of_dvd (by simpa using hn) (Int.natAbs_dvd_natAbs.mpr hd)

theorem onCurve (n x y s : ℤ) (p : ℕ) (hy : IntegralPoint n x y) :
    Solves n x (8*y) s p ↔
      Admissible n x ∧ p.Prime ∧
        s^2 = (8*y)*(p : ℤ) + 4*n^2 - 3*x^2 ∧ (s - 3*x) ∣ 64*x^2*(x - 1) := by
  have hc := (zeroDefect n x (8*y)).mpr ⟨y, rfl, hy⟩
  have hq : quadraticDefect n x (8*y) = 64*x^2*(x - 1) := by
    change y ^ 2 = cubic n x at hy
    unfold quadraticDefect cubic at *
    linear_combination 64 * hy
  simp only [solves_dvd, hc, hq, dvd_zero, true_and]

theorem unbounded (n bound : ℤ) :
    ∃ x k s : ℤ, bound < x ∧ 0 < k ∧ 0 < s ∧ Solves n x k s 2 := by
  let x := max (|n|) (max bound 0) + 1
  have hnx : |n| < x := by dsimp [x]; have := le_max_left (|n|) (max bound 0); omega
  have hbx : bound < x := by
    dsimp [x]
    have := le_max_left bound (0 : ℤ)
    have := le_max_right (|n|) (max bound 0)
    omega
  have hpos : 0 < x := lt_of_le_of_lt (abs_nonneg n) hnx
  have hxsq : n ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs n]
    exact pow_le_pow_left₀ (abs_nonneg n) hnx.le _
  have hn := (abs_lt.mp hnx)
  let a := 3*x^2 + 3*x + 1 - n^2
  have ha : 0 < a := by dsimp [a]; nlinarith
  refine ⟨x, 2*a, 2 + 3*x, hbx, by omega, by omega, (shift n x (2*a) 2 2).mpr ?_⟩
  refine ⟨⟨by omega, by omega, by omega⟩, Nat.prime_two, ?_, ?_, ?_⟩
  · change (2 : ℤ) ∣ cubicDefect n x (2*a)
    refine ⟨2*a^2 - 32*cubic n x, ?_⟩
    unfold cubicDefect
    ring
  · refine ⟨2*a^2 - 32*(x^2 - n^2*x), ?_⟩
    unfold quadraticDefect
    ring
  · dsimp [a, primeNumerator]
    ring

private def signedDivisors (m : ℕ) : List ℤ :=
  (List.range' 1 m.sqrt).flatMap fun i =>
    if i ∣ m then [i, -(i : ℤ), (m / i : ℕ), -((m / i : ℕ) : ℤ)] else []

private theorem mem_signedDivisors {m : ℕ} (hm : m ≠ 0) {d : ℤ}
    (hd : d.natAbs ∣ m) : d ∈ signedDivisors m := by
  rcases hd with ⟨q, hq⟩
  have hn : d.natAbs ≠ 0 := by intro h; simp [h, hm] at hq
  have hq₀ : q ≠ 0 := by intro h; simp [h, hm] at hq
  have hr (i : ℕ) (hi : i ≠ 0) (hil : i ≤ m.sqrt) : i ∈ List.range' 1 m.sqrt :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  rw [signedDivisors, List.mem_flatMap]
  by_cases h : d.natAbs ≤ m.sqrt
  · refine ⟨d.natAbs, hr _ hn h, ?_⟩
    rw [if_pos ⟨q, hq⟩]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact (Int.natAbs_eq d).imp_right Or.inl
  · have hl : q ≤ m.sqrt := by
      by_contra! h'
      have hs := Nat.sqrt_lt.mp (show m.sqrt < m.sqrt + 1 by omega)
      have h₁ : m.sqrt + 1 ≤ d.natAbs := by omega
      have h₂ : m.sqrt + 1 ≤ q := by omega
      have hm' := Nat.mul_le_mul h₁ h₂
      rw [← hq] at hm'
      omega
    refine ⟨q, hr _ hq₀ hl, ?_⟩
    have hdiv : m / q = d.natAbs := Nat.div_eq_of_eq_mul_left (by omega) hq
    rw [if_pos ⟨d.natAbs, by simpa [mul_comm] using hq⟩, hdiv]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Int.natAbs_eq d))

private def candidates (row : Observation) : List (ℕ × ℤ) :=
  (signedDivisors (64*row.x^2*(row.x - 1)).natAbs).filterMap fun d =>
    let numerator := primeNumerator row.n row.x d
    let q := numerator / row.k
    if 0 ≤ q ∧ q ≤ 5000 ∧ row.k * q = numerator ∧ 2 ≤ q.toNat ∧ q.toNat.minFac = q.toNat then
      some (q.toNat, d + 3*row.x)
    else none

private theorem listed (row : Observation) (hk : row.k ≠ 0)
    (hx : (64*row.x^2*(row.x - 1) : ℤ).natAbs ≠ 0)
    (hy : row.k = 8*row.y) (hi : IntegralPoint row.n row.x row.y)
    (hc : (candidates row).all (fun ps => row.solutions.contains ps) = true)
    (p : ℕ) (s : ℤ) (hp : p ≤ 5000) (hs : Solves row.n row.x row.k s p) :
    (p, s) ∈ row.solutions := by
  apply List.contains_iff_mem.mp (List.all_eq_true.mp hc _ ?_)
  let d := s - 3*row.x
  have hds : d + 3*row.x = s := sub_add_cancel _ _
  have hs' := (shift row.n row.x row.k d p).mp (hds ▸ hs)
  rw [hy] at hs
  have hd := ((onCurve row.n row.x row.y s p hi).mp hs).2.2.2
  have hq : primeNumerator row.n row.x d / row.k = (p : ℤ) := by
    rw [← hs'.2.2.2.2, Int.mul_ediv_cancel_left _ hk]
  apply List.mem_filterMap.mpr
  refine ⟨d, mem_signedDivisors hx (Int.natAbs_dvd_natAbs.mpr hd), ?_⟩
  dsimp only
  rw [hq, hds]
  have hp' : (p : ℤ) ≤ 5000 := by exact_mod_cast hp
  simp [hp', hs'.2.1.two_le, hs'.2.1.minFac_eq, hs'.2.2.2.2]

private theorem rows (row : Observation) (hr : row ∈ observations) :
    row.k = 8*row.y ∧ IntegralPoint row.n row.x row.y ∧
    ∀ (p : ℕ) (s : ℤ), (p ≤ 5000 ∧ Solves row.n row.x row.k s p) ↔
      (p, s) ∈ row.solutions := by
  have hy : row.k = 8*row.y := by
    simp only [observations, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hi : IntegralPoint row.n row.x row.y := by
    simp only [observations, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨hy, hi, fun p s => ⟨?_, ?_⟩⟩
  · rintro ⟨hp, hs⟩
    refine listed row ?_ ?_ hy hi ?_ p s hp hs
    all_goals
      simp only [observations, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | decide +kernel
  · intro hm
    simp only [observations, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    all_goals
      repeat' first
        | (rcases hm with ⟨rfl, rfl⟩; norm_num [Solves, Admissible, cubic, Int.ModEq]; done)
        | rcases hm with hm | hm

theorem examplesAndRows :
    ((∃ y : ℤ, IntegralPoint 5 (-4) y) ∧ (¬ ∃ y : ℤ, IntegralPoint 5 (-7) y) ∧
      Solves 5 (-7) 24 (-1) 2 ∧ Solves 5 (-7) 24 (-5) 3 ∧ Solves 5 (-7) 24 (-37) 59) ∧
    ((∃ y : ℤ, IntegralPoint 34 (-2) y) ∧ (¬ ∃ y : ℤ, IntegralPoint 34 (-12) y) ∧
      Solves 34 (-12) 528 76 3 ∧ Solves 34 (-12) 528 188 59) ∧
    ((¬ ∃ y : ℤ, IntegralPoint 17 10 y) ∧ Solves 17 10 84 32 2 ∧ Solves 17 10 84 38 7) ∧
    (∀ n bound : ℤ, ∃ x k s : ℤ, bound < x ∧ 0 < k ∧ 0 < s ∧ Solves n x k s 2) ∧
    (∀ row ∈ observations,
      row.k = 8*row.y ∧ IntegralPoint row.n row.x row.y ∧
      ∀ (p : ℕ) (s : ℤ), (p ≤ 5000 ∧ Solves row.n row.x row.k s p) ↔
        (p, s) ∈ row.solutions) := by
  refine ⟨⟨⟨6, by decide⟩, ?_, ?_⟩, ⟨⟨48, by decide⟩, ?_, ?_⟩, ⟨?_, ?_⟩,
    unbounded, rows⟩
  · rintro ⟨y, hy⟩
    change y ^ 2 = cubic _ _ at hy
    norm_num [cubic] at hy
    nlinarith [sq_nonneg y]
  · norm_num [Solves, Admissible, cubic, Int.ModEq]
  · change ¬ ∃ y : ℤ, y ^ 2 = cubic 34 (-12)
    rintro ⟨y, hy⟩
    norm_num [cubic] at hy
    have hu : y.natAbs ≤ (110 : ℤ).natAbs :=
      by
        by_contra! h
        have hh := Int.natAbs_le_iff_sq_le.mp
          (show (111 : ℤ).natAbs ≤ y.natAbs by omega)
        norm_num at hh
        omega
    have hl : (111 : ℤ).natAbs ≤ y.natAbs := by
      by_contra! h
      have hh := Int.natAbs_le_iff_sq_le.mp
        (show y.natAbs ≤ (110 : ℤ).natAbs by omega)
      norm_num at hh
      omega
    omega
  · norm_num [Solves, Admissible, cubic, Int.ModEq]
  · rintro ⟨y, hy⟩
    change y ^ 2 = cubic _ _ at hy
    norm_num [cubic] at hy
    nlinarith [sq_nonneg y]
  · norm_num [Solves, Admissible, cubic, Int.ModEq]

end OMA.Aux_mo_505998

open OMA.Aux_mo_505998 in
theorem OMA.solution : type_of% @OMA.S_mo_505998.main := by
  exact ⟨shift, search, zeroDefect, bounds, onCurve, examplesAndRows⟩
