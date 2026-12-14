import OMAStatements.S_mo_425004
import Mathlib

namespace OMA.W209C

open Filter
open scoped BigOperators Topology

noncomputable def cc (l : ℕ) (n : ℝ) : ℝ := (2 * n + 1) * (n ^ 2 + n + 1 + 2 * (l : ℝ) * ((l : ℝ) + 1))

noncomputable def qq (l : ℕ) (n : ℝ) : ℝ :=
  (n - l) * (n ^ 2 - ((l : ℝ) - 1) * n + (l : ℝ) ^ 2 + l + 1)

noncomputable def u (l : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 + 2 * (l : ℝ) * ((l : ℝ) + 1)
  | m + 2 => (cc l ((m : ℝ) + 1) * u l (m + 1) - ((m : ℝ) + 1) ^ 3 * u l m) / ((m : ℝ) + 2) ^ 3

theorem u0 (l : ℕ) : u l 0 = 1 := by simp [u]

theorem u1 (l : ℕ) : u l 1 = 1 + 2 * (l : ℝ) * ((l : ℝ) + 1) := by simp [u]

theorem u2 (l m : ℕ) : u l (m + 2) =
    (cc l ((m : ℝ) + 1) * u l (m + 1) - ((m : ℝ) + 1) ^ 3 * u l m) / ((m : ℝ) + 2) ^ 3 := by
  simp [u]

theorem u_mono (l : ℕ) : ∀ m, 1 ≤ u l m ∧ u l m ≤ u l (m + 1) := by
  intro m
  induction m with
  | zero =>
    rw [u0, u1]
    constructor
    · exact le_rfl
    · have : (0:ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      nlinarith
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨le_trans h1 h2, ?_⟩
    rw [u2]
    have hm : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hl : (0:ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    have hp : (0:ℝ) < ((m:ℝ) + 2) ^ 3 := by positivity
    rw [le_div_iff₀ hp]
    push_cast
    unfold cc
    have hx : 0 ≤ (2 * ((m:ℝ) + 1) + 1) * (2 * (l:ℝ) * ((l:ℝ) + 1)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ ((m:ℝ) + 1) ^ 3),
      mul_nonneg hx (le_trans zero_le_one (le_trans h1 h2))]

theorem u_pos (l m : ℕ) : 0 < u l m := lt_of_lt_of_le zero_lt_one (u_mono l m).1

theorem u_grow (l : ℕ) : ∀ m : ℕ, (m : ℝ) + 1 ≤ u (l + 1) m ∧ u (l + 1) m + 1 ≤ u (l + 1) (m + 1) := by
  intro m
  induction m with
  | zero =>
    rw [u0, u1]
    have hl : (0:ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    push_cast
    constructor
    · norm_num
    · nlinarith
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    push_cast
    refine ⟨by linarith, ?_⟩
    rw [u2]
    have hm : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hl : (0:ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    have hp : (0:ℝ) < ((m:ℝ) + 2) ^ 3 := by positivity
    rw [le_div_iff₀ hp]
    unfold cc
    push_cast
    have hw : (m:ℝ) + 2 ≤ u (l + 1) (m + 1) := by linarith
    have hL : 4 ≤ 2 * ((l:ℝ) + 1) * ((l:ℝ) + 1 + 1) := by nlinarith
    have k1 : ((m:ℝ) + 1) ^ 3 ≤ ((m:ℝ) + 1) ^ 3 * (u (l + 1) (m + 1) - u (l + 1) m) := by
      have : (1:ℝ) ≤ u (l + 1) (m + 1) - u (l + 1) m := by linarith
      nlinarith [pow_pos (show (0:ℝ) < (m:ℝ) + 1 by positivity) 3]
    have k2 : 4 * (2 * (m:ℝ) + 3) * ((m:ℝ) + 2) ≤
        (2 * ((m:ℝ) + 1) + 1) * (2 * ((l:ℝ) + 1) * ((l:ℝ) + 1 + 1)) * u (l + 1) (m + 1) := by
      have a1 : 4 * (2 * (m:ℝ) + 3) ≤ (2 * ((m:ℝ) + 1) + 1) * (2 * ((l:ℝ) + 1) * ((l:ℝ) + 1 + 1)) := by
        nlinarith
      exact mul_le_mul a1 hw (by positivity) (by positivity)
    nlinarith

theorem contig (l : ℕ) : ∀ m : ℕ, ((l : ℝ) + 1) ^ 3 * u (l + 1) m =
    ((m : ℝ) + 1) ^ 3 * u l (m + 1) - qq l m * u l m := by
  have key : ∀ m : ℕ, (((l : ℝ) + 1) ^ 3 * u (l + 1) m =
      ((m : ℝ) + 1) ^ 3 * u l (m + 1) - qq l m * u l m) ∧
      (((l : ℝ) + 1) ^ 3 * u (l + 1) (m + 1) =
      (((m + 1 : ℕ) : ℝ) + 1) ^ 3 * u l (m + 1 + 1) - qq l ((m + 1 : ℕ) : ℝ) * u l (m + 1)) := by
    intro m
    induction m with
    | zero =>
      constructor
      · rw [u0, u0, u1]; unfold qq; push_cast; ring
      · rw [u1, u2, u1, u0]; unfold qq cc; push_cast; ring
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have hl : (0:ℝ) < (l : ℝ) + 1 := by positivity
      have hm2 : (0:ℝ) < (m : ℝ) + 2 := by positivity
      have hm3 : (0:ℝ) < (m : ℝ) + 3 := by positivity
      have e1 : u (l + 1) m = (((m : ℝ) + 1) ^ 3 * u l (m + 1) - qq l m * u l m) / ((l : ℝ) + 1) ^ 3 := by
        rw [eq_div_iff (by positivity)]; linarith
      have e2 : u (l + 1) (m + 1) = ((((m + 1 : ℕ) : ℝ) + 1) ^ 3 * u l (m + 1 + 1) -
          qq l ((m + 1 : ℕ) : ℝ) * u l (m + 1)) / ((l : ℝ) + 1) ^ 3 := by
        rw [eq_div_iff (by positivity)]; linarith
      have e3 := u2 (l + 1) m
      have e4 := u2 l (m + 1)
      have e5 := u2 l m
      rw [show m + 1 + 1 = m + 2 by ring, e3, e2, e1, e4]
      rw [show m + 1 + 1 = m + 2 by ring] at e2
      simp only [e5]
      unfold qq cc
      push_cast
      field_simp
      ring
  exact fun m => (key m).1

theorem cross (l m : ℕ) : ((l : ℝ) + 1) ^ 3 * (u (l + 1) m * u (l + 1) (m + 1) - u l m * u l (m + 1)) =
    ((m : ℝ) + 1) ^ 3 * (u l (m + 1) * u (l + 1) (m + 1) - u l m * u (l + 1) m) := by
  have hl : (0:ℝ) < (l : ℝ) + 1 := by positivity
  have hm2 : (0:ℝ) < (m : ℝ) + 2 := by positivity
  have c1 := contig l m
  have c2 := contig l (m + 1)
  have e1 : u (l + 1) m = (((m : ℝ) + 1) ^ 3 * u l (m + 1) - qq l m * u l m) / ((l : ℝ) + 1) ^ 3 := by
    rw [eq_div_iff (by positivity)]; linarith
  have e2 : u (l + 1) (m + 1) = ((((m + 1 : ℕ) : ℝ) + 1) ^ 3 * u l (m + 1 + 1) -
      qq l ((m + 1 : ℕ) : ℝ) * u l (m + 1)) / ((l : ℝ) + 1) ^ 3 := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [e1, e2, show m + 1 + 1 = m + 2 by ring, u2]
  unfold qq cc
  push_cast
  field_simp
  ring

noncomputable def s (l n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, (((m : ℝ) + 1) ^ 3 * u l m * u l (m + 1))⁻¹

theorem s_step (l : ℕ) : ∀ n, s (l + 1) n =
    s l n - (((l : ℝ) + 1) ^ 3)⁻¹ * (1 - (u l n * u (l + 1) n)⁻¹) := by
  intro n
  induction n with
  | zero => simp [s, u0]
  | succ n ih =>
    rw [show s (l + 1) (n + 1) = s (l + 1) n + (((n : ℝ) + 1) ^ 3 * u (l + 1) n * u (l + 1) (n + 1))⁻¹ by
      simp only [s, Finset.sum_range_succ],
      show s l (n + 1) = s l n + (((n : ℝ) + 1) ^ 3 * u l n * u l (n + 1))⁻¹ by
      simp only [s, Finset.sum_range_succ], ih]
    have a1 := u_pos l n
    have a2 := u_pos l (n + 1)
    have a3 := u_pos (l + 1) n
    have a4 := u_pos (l + 1) (n + 1)
    have hl : (0:ℝ) < (l : ℝ) + 1 := by positivity
    have hc := cross l n
    field_simp
    linear_combination (-1 : ℝ) * hc

noncomputable def T (l : ℕ) : ℝ := ∑' j : ℕ, (((((l + 1 : ℕ) : ℝ)) + (j : ℝ)) ^ 3)⁻¹

theorem summ1 : Summable (fun j : ℕ => (((j : ℝ) + 1) ^ 3)⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3))
  simpa using h

theorem summ (l : ℕ) : Summable (fun j : ℕ => (((((l + 1 : ℕ) : ℝ)) + (j : ℝ)) ^ 3)⁻¹) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) summ1
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  have : (0:ℝ) ≤ l := Nat.cast_nonneg l
  linarith

theorem T_succ (l : ℕ) : T l = (((l : ℝ) + 1) ^ 3)⁻¹ + T (l + 1) := by
  unfold T
  rw [(summ l).tsum_eq_zero_add]
  congr 1
  · push_cast; ring_nf
  · congr 1; ext j; push_cast; ring_nf

theorem T_pos (l : ℕ) : 0 < T l :=
  (summ l).tsum_pos (fun j => by positivity) 0 (by positivity)

theorem u_zero_l : ∀ m : ℕ, u 0 m = 1 ∧ u 0 (m + 1) = 1 := by
  intro m
  induction m with
  | zero => exact ⟨u0 0, by rw [u1]; simp⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [show m + 1 + 1 = m + 2 by ring, u2, ih.1, ih.2]
    unfold cc
    have : (0:ℝ) < (m:ℝ) + 2 := by positivity
    field_simp
    push_cast
    ring

theorem s_lim : ∀ l : ℕ, Tendsto (s l) atTop (𝓝 (T l)) := by
  intro l
  induction l with
  | zero =>
    have h := (summ 0).hasSum.tendsto_sum_nat
    refine h.congr (fun n => ?_)
    unfold s
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [(u_zero_l m).1, (u_zero_l m).2]
    push_cast
    ring_nf
  | succ l ih =>
    have hev : s (l + 1) = fun n => s l n - (((l : ℝ) + 1) ^ 3)⁻¹ * (1 - (u l n * u (l + 1) n)⁻¹) := by
      ext n; exact s_step l n
    rw [hev]
    have hinf : Tendsto (fun n : ℕ => u l n * u (l + 1) n) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
      have a1 := (u_mono l n).1
      have a2 := (u_grow l n).1
      nlinarith
    have h0 := hinf.inv_tendsto_atTop
    have h1 : Tendsto (fun n => s l n - (((l : ℝ) + 1) ^ 3)⁻¹ * (1 - (u l n * u (l + 1) n)⁻¹)) atTop
        (𝓝 (T l - (((l : ℝ) + 1) ^ 3)⁻¹ * (1 - 0))) :=
      ih.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub h0))
    rw [T_succ l] at h1
    convert h1 using 2
    ring

theorem s_pos (l n : ℕ) (hn : 1 ≤ n) : 0 < s l n := by
  unfold s
  apply Finset.sum_pos (fun m _ => ?_) ⟨0, Finset.mem_range.2 hn⟩
  have := u_pos l m
  have := u_pos l (m + 1)
  positivity

theorem parts_eq (l : ℕ) (a : ℝ → ℝ) (ha1 : a 1 = 1 + 2 * (l : ℝ) * ((l : ℝ) + 1))
    (ha2 : ∀ n : ℕ, a ((n : ℝ) + 2) = cc l ((n : ℝ) + 1)) : ∀ n : ℕ,
    ((OMA.S_mo_425004.parts a n).1 = ((n.factorial : ℕ) : ℝ) ^ 3 * u l n ∧
      (OMA.S_mo_425004.parts a n).2 = ((n.factorial : ℕ) : ℝ) ^ 3 * u l n * s l n) ∧
    ((OMA.S_mo_425004.parts a (n + 1)).1 = (((n + 1).factorial : ℕ) : ℝ) ^ 3 * u l (n + 1) ∧
      (OMA.S_mo_425004.parts a (n + 1)).2 = (((n + 1).factorial : ℕ) : ℝ) ^ 3 * u l (n + 1) * s l (n + 1)) := by
  intro n
  induction n with
  | zero =>
    have hu := u_pos l 1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp [OMA.S_mo_425004.parts, u0]
    · simp [OMA.S_mo_425004.parts, s]
    · simp [OMA.S_mo_425004.parts, u1, ha1]
    · norm_num [OMA.S_mo_425004.parts, s, u0]
      field_simp
  | succ n ih =>
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := ih
    refine ⟨⟨h3, h4⟩, ?_⟩
    have p0 := u_pos l n
    have p1 := u_pos l (n + 1)
    have p2 := u_pos l (n + 2)
    have hF1 : (((n + 1).factorial : ℕ) : ℝ) = ((n : ℝ) + 1) * ((n.factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hF2 : (((n + 1 + 1).factorial : ℕ) : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((n.factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hs1 : s l (n + 1) = s l n + (((n : ℝ) + 1) ^ 3 * u l n * u l (n + 1))⁻¹ := by
      simp only [s, Finset.sum_range_succ]
    have hs2 : s l (n + 1 + 1) = s l (n + 1) + (((n : ℝ) + 2) ^ 3 * u l (n + 1) * u l (n + 2))⁻¹ := by
      simp only [s, Finset.sum_range_succ]; push_cast; ring_nf
    have hF0 : (0:ℝ) < ((n.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hP : OMA.S_mo_425004.parts a (n + 2) =
        (a ((n : ℝ) + 2) * (OMA.S_mo_425004.parts a (n + 1)).1 - ((n : ℝ) + 1) ^ 6 * (OMA.S_mo_425004.parts a n).1,
         a ((n : ℝ) + 2) * (OMA.S_mo_425004.parts a (n + 1)).2 - ((n : ℝ) + 1) ^ 6 * (OMA.S_mo_425004.parts a n).2) := by
      rw [OMA.S_mo_425004.parts]
    have hu2 := u2 l n
    rw [show n + 1 + 1 = n + 2 by ring] at hF2 hs2
    have hcc : cc l ((n : ℝ) + 1) = (((n : ℝ) + 2) ^ 3 * u l (n + 2) + ((n : ℝ) + 1) ^ 3 * u l n) / u l (n + 1) := by
      rw [eq_div_iff p1.ne', hu2]
      field_simp
      ring
    rw [show n + 1 + 1 = n + 2 by ring, hP, h1, h2, h3, h4, hF1, hF2, hs2, hs1, ha2, hcc]
    constructor
    · field_simp
      ring_nf
    · field_simp
      ring_nf

theorem conv (l : ℕ) (a : ℝ → ℝ) (ha1 : a 1 = 1 + 2 * (l : ℝ) * ((l : ℝ) + 1))
    (ha2 : ∀ n : ℕ, a ((n : ℝ) + 2) = cc l ((n : ℝ) + 1)) :
    Tendsto (fun n : ℕ => (OMA.S_mo_425004.parts a n).1 / (OMA.S_mo_425004.parts a n).2) atTop
      (𝓝 (T l)⁻¹) := by
  have h := (s_lim l).inv₀ (T_pos l).ne'
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨⟨h1, h2⟩, -⟩ := parts_eq l a ha1 ha2 n
  rw [h1, h2]
  have := u_pos l n
  have := s_pos l n hn
  have hF0 : (0:ℝ) < ((n.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos n
  field_simp

end OMA.W209C

open OMA.W209C in
theorem OMA.solution : type_of% @OMA.S_mo_425004.main := by
  intro k hk
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  intro K tail zeta3 initialSum converges
  have hl : (0:ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    have h := summ1.sum_add_tsum_nat_add l
    show T l = zeta3 - initialSum
    simp only [zeta3, initialSum, Nat.add_sub_cancel]
    rw [← h, T]
    have : (fun i : ℕ => ((((i + l : ℕ) : ℝ) + 1) ^ 3)⁻¹) =
        (fun j : ℕ => (((((l + 1 : ℕ) : ℝ)) + (j : ℝ)) ^ 3)⁻¹) := by
      ext j; push_cast; ring_nf
    rw [this]
    ring
  · exact conv l _ (by simp only [K]; push_cast; ring) (fun n => by simp only [K, cc]; push_cast; ring)
  · exact conv l _ (by simp only [K]; push_cast; ring) (fun n => by simp only [K, cc]; push_cast; ring)
