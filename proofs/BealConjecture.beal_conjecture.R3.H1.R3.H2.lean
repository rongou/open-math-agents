import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

private structure C2 where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

private theorem C2.ext {x y : C2} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp only at ha hb hc; rw [ha, hb, hc]

private instance : Zero C2 := ⟨⟨0, 0, 0⟩⟩
private instance : One C2 := ⟨⟨1, 0, 0⟩⟩
private instance : Add C2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
private instance : Neg C2 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
private instance : Mul C2 :=
  ⟨fun x y => ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
               x.a * y.b + x.b * y.a + 2 * x.c * y.c,
               x.a * y.c + x.b * y.b + x.c * y.a⟩⟩

private theorem c2_z : (0 : C2) = ⟨0, 0, 0⟩ := rfl
private theorem c2_o : (1 : C2) = ⟨1, 0, 0⟩ := rfl
private theorem c2_a (x y : C2) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩ := rfl
private theorem c2_n (x : C2) : -x = ⟨-x.a, -x.b, -x.c⟩ := rfl
private theorem c2_m (x y : C2) : x * y =
    ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
     x.a * y.b + x.b * y.a + 2 * x.c * y.c,
     x.a * y.c + x.b * y.b + x.c * y.a⟩ := rfl

private instance : CommRing C2 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by simp only [c2_a, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  zero_add := fun ⟨_, _, _⟩ => by simp [c2_z, c2_a]
  add_zero := fun ⟨_, _, _⟩ => by simp [c2_z, c2_a]
  neg_add_cancel _ := by simp only [c2_z, c2_a, c2_n, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  add_comm _ _ := by simp only [c2_a, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  left_distrib _ _ _ := by simp only [c2_a, c2_m, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  right_distrib _ _ _ := by simp only [c2_a, c2_m, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  zero_mul _ := by simp only [c2_z, c2_m, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  mul_zero _ := by simp only [c2_z, c2_m, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  mul_assoc _ _ _ := by simp only [c2_m, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  one_mul := fun ⟨_, _, _⟩ => by simp [c2_o, c2_m]
  mul_one := fun ⟨_, _, _⟩ => by simp [c2_o, c2_m]
  mul_comm _ _ := by simp only [c2_m, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩

private instance : Nontrivial C2 := ⟨⟨0, 1, by decide⟩⟩

private theorem c2_s (x y : C2) : x - y = ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩ := by
  rw [sub_eq_add_neg, c2_a, c2_n]; exact C2.ext (by ring) (by ring) (by ring)

private def C2.ofInt (n : ℤ) : C2 := ⟨n, 0, 0⟩
private def C2.norm (x : C2) : ℤ := x.a ^ 3 + 2 * x.b ^ 3 + 4 * x.c ^ 3 - 6 * x.a * x.b * x.c
private def C2.adj (x : C2) : C2 :=
  ⟨x.a ^ 2 - 2 * x.b * x.c, 2 * x.c ^ 2 - x.a * x.b, x.b ^ 2 - x.a * x.c⟩
private def nr (x y z : ℝ) : ℝ := x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z

private theorem c2_nm (x y : C2) : (x * y).norm = x.norm * y.norm := by rw [c2_m]; dsimp [C2.norm]; ring
private theorem c2_na (x : C2) : x.adj.norm = x.norm ^ 2 := by dsimp [C2.norm, C2.adj]; ring
private theorem c2_ma (x : C2) : x * x.adj = C2.ofInt x.norm := by
  rw [c2_m]; dsimp [C2.adj, C2.ofInt, C2.norm]; exact C2.ext (by ring) (by ring) (by ring)

private theorem c2_norm_pow (x : C2) (n : ℕ) : (x ^ n).norm = x.norm ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ, pow_succ, c2_nm, ih]

private theorem c2_ofInt_nat (n : ℕ) : (n : C2) = C2.ofInt n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.cast_succ, ih, c2_o, c2_a]
    exact C2.ext (by dsimp [C2.ofInt]) rfl rfl

private theorem c2_nz (x : C2) : x.norm = 0 ↔ x = 0 := by
  have st : ∀ p q r : ℤ, p ^ 3 + 2 * q ^ 3 + 4 * r ^ 3 - 6 * p * q * r = 0 →
      ∃ p', p = 2 * p' ∧ q ^ 3 + 2 * r ^ 3 + 4 * p' ^ 3 - 6 * q * r * p' = 0 := fun p q r h0 => by
    have h2p3 : (2 : ℤ) ∣ p ^ 3 := ⟨-(q ^ 3 + 2 * r ^ 3 - 3 * p * q * r), by linear_combination h0⟩
    obtain ⟨p', rfl⟩ := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2p3
    refine ⟨p', rfl, ?_⟩
    have h1 : 2 * (q ^ 3 + 2 * r ^ 3 + 4 * p' ^ 3 - 6 * q * r * p') = 0 := by linear_combination h0
    linarith
  have aux : ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs = n →
      a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b c hs h0
      by_cases hz : a = 0 ∧ b = 0 ∧ c = 0
      · exact hz
      · obtain ⟨a', rfl, h1⟩ := st a b c h0; obtain ⟨b', rfl, h2⟩ := st b c a' h1
        obtain ⟨c', rfl, h3⟩ := st c a' b' h2
        obtain ⟨ha', hb', hc'⟩ := ih _ (by omega) a' b' c' rfl h3
        exact ⟨by rw [ha']; rfl, by rw [hb']; rfl, by rw [hc']; rfl⟩
  exact ⟨fun h => by obtain ⟨ha, hb, hc⟩ := aux _ x.a x.b x.c rfl h; exact C2.ext ha hb hc, by rintro rfl; rfl⟩

private instance : NoZeroDivisors C2 where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have hn : x.norm * y.norm = 0 := by rw [← c2_nm, h]; rfl
    rcases mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((c2_nz x).mp hx)
    · exact Or.inr ((c2_nz y).mp hy)

private instance : IsDomain C2 := NoZeroDivisors.to_isDomain C2

private theorem c2_ebox {x y z : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2) :
    ∃ d : ℤ, |nr (x + d) y z| < 1 := by
  have half : ∀ {x y z : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → |z| ≤ 1 / 2 → 1 ≤ nr x y z →
      ∃ d : ℤ, |nr (x + d) y z| < 1 := by
    intro x y z hx hy hz hN
    rw [abs_le] at hx hy hz; dsimp only [nr] at hN
    have hc : ∀ r : ℝ, r ≤ 1 / 2 → r ^ 3 ≤ 1 / 8 := fun r hr => by
      have h1 : (1 : ℝ) / 8 - r ^ 3 = (1 / 2 - r) * ((r + 1 / 4) ^ 2 + 3 / 16) := by ring
      have h2 : 0 ≤ (1 / 2 - r) * ((r + 1 / 4) ^ 2 + 3 / 16) :=
        mul_nonneg (by linarith) (by nlinarith [sq_nonneg (r + 1 / 4)])
      linarith
    have h8x := hc x hx.2; have h8y := hc y hy.2; have h8z := hc z hz.2
    have hzp : 0 < z := by
      by_contra hle; set w := -z
      have h6 : 6 * x * y * w ≤ 3 / 2 * w := by
        have hxy : x * y ≤ 1 / 4 := by nlinarith [sq_nonneg (x - y)]
        nlinarith [show 0 ≤ w by linarith]
      have hid : 5 / 8 - 3 / 2 * w + 4 * w ^ 3 = (4 * w - 1) ^ 2 * (2 * w + 1) / 8 + (2 - 3 * w) / 4 := by ring
      have hNw : x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z = x ^ 3 + 2 * y ^ 3 - 4 * w ^ 3 + 6 * x * y * w := by
        dsimp [w]; ring
      have hp1 : 0 ≤ (4 * w - 1) ^ 2 * (2 * w + 1) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith [hN, hNw, h8x, h8y, h6, hid, hp1]
    have hxy : x * y < 0 := by by_contra h0; nlinarith [hN, h8x, h8y, h8z, hzp]
    rcases lt_or_gt_of_ne (show x ≠ 0 by intro h; rw [h, zero_mul] at hxy; linarith) with hxn | hxp
    · have hyp : 0 < y := by nlinarith
      have h6yz : 6 * y * z ≤ 3 / 2 := by nlinarith
      refine ⟨1, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> dsimp only [nr] <;> push_cast
      · have hid : ((x + 1) ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * (x + 1) * y * z) -
            (x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z) =
            3 * (x + 1 / 2) ^ 2 + 1 / 4 - 6 * y * z := by ring
        linarith [hN, hid, h6yz, sq_nonneg (x + 1 / 2)]
      · have hx3 : x ^ 3 < 0 := by
          rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hxn.ne) hxn
        have h6xyz : 6 * x * y * z < -1 / 4 := by linarith [hN, hx3, h8y, h8z]
        have h6yz_gt : 1 / 2 < 6 * y * z := by
          have h1 := mul_le_mul_of_nonneg_right (show -x ≤ 1 / 2 by linarith) (show 0 ≤ 6 * y * z by nlinarith)
          have h2 : (-x) * (6 * y * z) = -(6 * x * y * z) := by ring
          linarith
        have hq : x ^ 2 + x + 1 - 6 * y * z < 1 / 2 := by
          have hx1 : x * (x + 1) < 0 := mul_neg_of_neg_of_pos hxn (by linarith)
          linarith [h6yz_gt, show x ^ 2 + x = x * (x + 1) by ring]
        have hprod : (2 * x + 1) * (x ^ 2 + x + 1 - 6 * y * z) < 1 / 2 := by
          by_cases hqn : x ^ 2 + x + 1 - 6 * y * z ≤ 0
          · linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * x + 1 by linarith) hqn]
          · have := mul_le_mul_of_nonneg_right (show 2 * x + 1 ≤ 1 by linarith)
              (show 0 ≤ x ^ 2 + x + 1 - 6 * y * z by linarith)
            linarith
        have hid : ((x + 1) ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * (x + 1) * y * z) +
            (x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z) =
            (2 * x + 1) * (x ^ 2 + x + 1 - 6 * y * z) + 4 * y ^ 3 + 8 * z ^ 3 := by ring
        linarith [hN, hid, hprod, h8y, h8z]
    · have hyn : y < 0 := by nlinarith
      have h6yz_le : -(6 * y * z) ≤ 3 / 2 := by nlinarith
      have hy3 : y ^ 3 < 0 := by
        rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hyn.ne) hyn
      have hx14 : 1 / 4 < x := by
        have h1 : 3 / 8 < -(6 * x * y * z) := by linarith [hN, h8x, hy3, h8z]
        have h2 := mul_le_mul_of_nonneg_left h6yz_le hxp.le
        have h3 : x * -(6 * y * z) = -(6 * x * y * z) := by ring
        linarith
      refine ⟨-1, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> dsimp only [nr] <;> push_cast
      · have hid : (x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z) -
            ((x + -1) ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * (x + -1) * y * z) =
            1 / 4 + 3 * (1 / 2 - x) ^ 2 - 6 * y * z := by ring
        have hsq : (1 / 2 - x) ^ 2 < 1 / 16 := by nlinarith [hx14, hx.2]
        linarith [hN, hid, hsq, h6yz_le]
      · have hx1n : x + -1 < 0 := by linarith
        have hx13 : (x + -1) ^ 3 < 0 := by
          rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx1n.ne) hx1n
        have h6pos : 0 < 6 * (x + -1) * y * z := by
          have : 0 < (x + -1) * y := mul_pos_of_neg_of_neg hx1n hyn
          nlinarith [mul_pos this hzp]
        linarith [hx13, hy3, h8z, h6pos]
  by_cases h1 : 1 ≤ nr x y z
  · exact half hx hy hz h1
  · by_cases h2 : nr x y z ≤ -1
    · have hnegN : 1 ≤ nr (-x) (-y) (-z) := by
        have : nr (-x) (-y) (-z) = -nr x y z := by dsimp [nr]; ring
        linarith
      obtain ⟨d, hd⟩ := half (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]) hnegN
      refine ⟨-d, ?_⟩
      have hsym : nr (x + (-d : ℤ)) y z = -nr (-x + d) (-y) (-z) := by dsimp [nr]; push_cast; ring
      rwa [hsym, abs_neg]
    · exact ⟨0, by push_cast; rw [add_zero]; exact abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private theorem c2_div (x y : C2) (hy : y ≠ 0) :
    ∃ q : C2, (x - y * q).norm.natAbs < y.norm.natAbs := by
  set m := y.norm.natAbs
  have hmp : 0 < m := Int.natAbs_pos.mpr (mt (c2_nz y).mp hy)
  let s : ℤ := if 0 < y.norm then 1 else -1
  have hsy : y.norm * s = m := by dsimp [s, m]; rcases Int.natAbs_eq y.norm with h | h <;> split_ifs <;> omega
  let e := x * y.adj
  let A := e.a - m * e.a.bdiv m; let B := e.b - m * e.b.bdiv m; let C := e.c - m * e.c.bdiv m
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmp
  have hb : ∀ t : ℤ, |((t - m * t.bdiv m : ℤ) : ℝ) / m| ≤ 1 / 2 := fun t => by
    rw [← Int.bmod_eq_self_sub_mul_bdiv, abs_le, le_div_iff₀ hmR, div_le_iff₀ hmR]
    have h1 : -(m : ℤ) ≤ 2 * t.bmod m ∧ 2 * t.bmod m ≤ m := by
      have := Int.le_bmod (x := t) hmp; have := Int.bmod_le (x := t) hmp; omega
    exact ⟨by linarith [show -(m : ℝ) ≤ 2 * (t.bmod m : ℝ) by exact_mod_cast h1.1],
      by linarith [show 2 * (t.bmod m : ℝ) ≤ m by exact_mod_cast h1.2]⟩
  obtain ⟨d, hd⟩ := c2_ebox (hb e.a) (hb e.b) (hb e.c)
  let q : C2 := ⟨s * e.a.bdiv m - s * d, s * e.b.bdiv m, s * e.c.bdiv m⟩
  refine ⟨q, ?_⟩
  have hmul : (x - y * q) * y.adj = ⟨A + d * m, B, C⟩ := by
    have h1 : (x - y * q) * y.adj = e - C2.ofInt y.norm * q := by dsimp [e]; rw [← c2_ma]; ring
    rw [h1, c2_s, c2_m]; dsimp [C2.ofInt, q, A, B, C]
    exact C2.ext (by linear_combination (d - e.a.bdiv m) * hsy)
      (by linear_combination -e.b.bdiv m * hsy) (by linear_combination -e.c.bdiv m * hsy)
  have hsc : ((C2.norm ⟨A + d * m, B, C⟩ : ℤ) : ℝ) = (m : ℝ) ^ 3 * nr ((A : ℝ) / m + d) ((B : ℝ) / m) ((C : ℝ) / m) := by
    dsimp [C2.norm, nr]; push_cast; field_simp [hmR.ne']
  have hlt : (C2.norm ⟨A + d * m, B, C⟩).natAbs < m ^ 3 := by
    have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
    rw [abs_lt] at hd
    have h1 : -(((m ^ 3 : ℕ) : ℤ)) < C2.norm ⟨A + d * m, B, C⟩ :=
      (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith [hsc, hd.1, hm3])
    have h2 : C2.norm ⟨A + d * m, B, C⟩ < ((m ^ 3 : ℕ) : ℤ) :=
      (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith [hsc, hd.2, hm3])
    omega
  have hn : (x - y * q).norm.natAbs * m ^ 2 = (C2.norm ⟨A + d * m, B, C⟩).natAbs := by
    have := congrArg (fun z : C2 => z.norm.natAbs) hmul
    rw [c2_nm, c2_na, Int.natAbs_mul, Int.natAbs_pow] at this; exact this
  rw [show m ^ 3 = m * m ^ 2 by ring, ← hn] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

private noncomputable instance : EuclideanDomain C2 := by
  let q (x y : C2) : C2 := if h : y = 0 then 0 else (c2_div x y h).choose
  exact {
    quotient := q, quotient_zero := fun _ => dif_pos rfl
    remainder := fun x y => x - y * q x y, quotient_mul_add_remainder_eq := fun _ _ => by ring
    r := fun x y => x.norm.natAbs < y.norm.natAbs
    r_wellFounded := (measure fun x : C2 => x.norm.natAbs).wf
    remainder_lt := fun x y hy => by simp only [q, dif_neg hy]; exact (c2_div x y hy).choose_spec
    mul_left_not_lt := fun x y hy => by
      rw [c2_nm, Int.natAbs_mul]
      exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left x.norm.natAbs (Int.natAbs_pos.mpr (mt (c2_nz y).mp hy))) }

private def eps : C2 := ⟨-1, 1, 0⟩
private def einv : C2 := ⟨1, 1, 1⟩
private theorem eps_einv : eps * einv = 1 := by rw [c2_m]; rfl

private lemma c2_box_coord {σv Qv : ℝ} (hv_lo : 1 ≤ σv) (hv_hi : σv < 4) (hQv : Qv ≤ 1)
    {k : ℤ} {s p q : ℝ} (hs : 1 ≤ s) (hs1 : (k : ℝ) * s + p + q = σv)
    (hq1 : (k : ℝ) ^ 2 * s ^ 2 + p ^ 2 + q ^ 2 - k * s * p - k * s * q - p * q = Qv) :
    k = 0 ∨ k = 1 := by
  have hsq : (3 * (k : ℝ) * s - σv) ^ 2 ≤ 4 := by
    have h4 : (3 * (k : ℝ) * s - (k * s + p + q)) ^ 2 + 3 * (p - q) ^ 2 =
        4 * ((k : ℝ) ^ 2 * s ^ 2 + p ^ 2 + q ^ 2 - k * s * p - k * s * q - p * q) := by ring
    rw [hs1, hq1] at h4; nlinarith [sq_nonneg (p - q)]
  have hbd : -2 ≤ 3 * (k : ℝ) * s - σv ∧ 3 * (k : ℝ) * s - σv ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have h1 : (-1 : ℤ) < k := (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith [hbd.1, hv_lo, hs])
  have h2 : k < 2 := (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith [hbd.2, hv_hi, hs])
  omega

private theorem c2_ofInt_pow (k : ℤ) (n : ℕ) : C2.ofInt (k ^ n) = C2.ofInt k ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih, c2_m]
    dsimp [C2.ofInt]
    exact C2.ext (by ring) (by ring) (by ring)

private theorem c2_unit_mod5_pos {x : C2} (hx : x.norm = 1) :
    ∃ (r : ℕ) (v : C2), r < 5 ∧ x = eps ^ r * v ^ 5 := by
  set t : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have htpos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht3 : t ^ 3 = 2 := by dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ht_lo : (5 : ℝ) / 4 < t := by by_contra h; linarith [ht3, pow_le_pow_left₀ htpos.le (by linarith : t ≤ 5 / 4) 3]
  have ht_hi : t < (13 : ℝ) / 10 := by by_contra h; linarith [ht3, pow_le_pow_left₀ (by norm_num) (by linarith : (13 : ℝ) / 10 ≤ t) 3]
  let σ (z : C2) : ℝ := z.a + z.b * t + z.c * t ^ 2
  let Q (z : C2) : ℝ := z.a ^ 2 + z.b ^ 2 * t ^ 2 + z.c ^ 2 * t ^ 4 - z.a * z.b * t - z.a * z.c * t ^ 2 - z.b * z.c * t ^ 3
  have hσm : ∀ y z : C2, σ (y * z) = σ y * σ z := fun y z => by
    rw [c2_m]; dsimp [σ]; push_cast
    linear_combination -((y.b : ℝ) * z.c + y.c * z.b + y.c * z.c * t) * ht3
  have hσQ : ∀ z : C2, σ z * Q z = z.norm := fun z => by
    dsimp [σ, Q, C2.norm]; push_cast
    linear_combination ((z.b : ℝ) ^ 3 + (z.c : ℝ) ^ 3 * (t ^ 3 + 2) - 3 * z.a * z.b * z.c) * ht3
  have hQn : ∀ z : C2, 0 ≤ Q z := fun z => by
    have h2 : 2 * Q z = (z.a - z.b * t) ^ 2 + (z.b * t - z.c * t ^ 2) ^ 2 + (z.c * t ^ 2 - z.a) ^ 2 := by dsimp [Q]; ring
    nlinarith [sq_nonneg ((z.a : ℝ) - z.b * t), sq_nonneg ((z.b : ℝ) * t - z.c * t ^ 2), sq_nonneg ((z.c : ℝ) * t ^ 2 - z.a)]
  have hSe : σ einv = 1 + t + t ^ 2 := by dsimp [σ, einv]; push_cast; ring
  have hS3 : (3 : ℝ) < σ einv := by nlinarith
  have hS4 : σ einv < 4 := by nlinarith
  have hSp : σ eps * σ einv = 1 := by rw [← hσm, eps_einv]; dsimp [σ]; simp [c2_o]
  have hσp : ∀ (z : C2) (n : ℕ), σ (z ^ n) = (σ z) ^ n := fun z n => by
    induction n with | zero => dsimp [σ]; simp [c2_o] | succ m ih => rw [pow_succ, pow_succ, hσm, ih]
  have hpg : ∀ n : ℕ, 1 + (n : ℝ) ≤ (σ einv) ^ n := fun n => by
    induction n with | zero => norm_num | succ m ih => rw [pow_succ]; push_cast; nlinarith
  have hsh : ∀ n : ℕ, ∀ y : C2, 1 ≤ σ y → σ y < (σ einv) ^ n →
      ∃ m : ℕ, 1 ≤ σ (y * eps ^ m) ∧ σ (y * eps ^ m) < σ einv := by
    intro n; induction n with
    | zero => intro y h1 h2; norm_num at h2; linarith
    | succ n ih =>
      intro y h1 h2
      by_cases hlt : σ y < σ einv
      · exact ⟨0, by simpa using ⟨h1, hlt⟩⟩
      · have hye : σ (y * eps) * σ einv = σ y := by rw [hσm, mul_assoc, hSp, mul_one]
        obtain ⟨m, hm⟩ := ih (y * eps) (by nlinarith) (by rw [pow_succ] at h2; nlinarith)
        exact ⟨m + 1, by rwa [pow_succ', ← mul_assoc]⟩
  have hσx : 0 < σ x := by have h1 := hσQ x; rw [hx] at h1; norm_num at h1; nlinarith [hQn x]
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / σ x)
  have h1y : 1 ≤ σ (x * einv ^ n) := by
    rw [hσm, hσp]
    have := mul_lt_mul_of_pos_left (by linarith [hpg n] : 1 / σ x < (σ einv) ^ n) hσx
    rw [mul_one_div_cancel hσx.ne'] at this; exact this.le
  obtain ⟨N, hN⟩ := exists_nat_gt (σ (x * einv ^ n))
  obtain ⟨m, hv_lo, hv_hi⟩ := hsh N (x * einv ^ n) h1y (by linarith [hpg N])
  set v := x * einv ^ n * eps ^ m
  have hnp : ∀ (z : C2) (k : ℕ), z.norm = 1 → (z ^ k).norm = 1 := fun z k hz => by
    induction k with | zero => rfl | succ i ih => rw [pow_succ, c2_nm, ih, hz, mul_one]
  have hvn : v.norm = 1 := by dsimp [v]; rw [c2_nm, c2_nm, hx, hnp einv n rfl, hnp eps m rfl]; ring
  have hQv : Q v ≤ 1 := by have h1 := hσQ v; rw [hvn] at h1; norm_num at h1; nlinarith [hQn v]
  have hv4 : σ v < 4 := hv_hi.trans hS4
  have ha01 := c2_box_coord hv_lo hv4 hQv (k := v.a) (s := 1) (p := v.b * t) (q := v.c * t ^ 2) le_rfl (by dsimp [σ]; ring) (by dsimp [Q]; ring)
  have hb01 := c2_box_coord hv_lo hv4 hQv (k := v.b) (s := t) (p := v.a) (q := v.c * t ^ 2) (by linarith) (by dsimp [σ]; ring) (by dsimp [Q]; ring)
  have hc01 := c2_box_coord hv_lo hv4 hQv (k := v.c) (s := t ^ 2) (p := v.a) (q := v.b * t) (by nlinarith) (by dsimp [σ]; ring) (by dsimp [Q]; ring)
  have hv1 : v = 1 := by
    rcases ha01 with ha | ha <;> rcases hb01 with hb | hb <;> rcases hc01 with hc | hc <;>
      try (exfalso; dsimp [C2.norm] at hvn; rw [ha, hb, hc] at hvn; omega)
    · rw [c2_o]; exact C2.ext ha hb hc
    · exfalso; rw [hSe] at hv_hi; dsimp [σ] at hv_hi; rw [ha, hb, hc] at hv_hi; push_cast at hv_hi; linarith
  have hxe : x = eps ^ (n + 4 * m) * (einv ^ m) ^ 5 := by
    have he : einv = eps ^ 4 * einv ^ 5 := by
      calc einv = (eps * einv) ^ 4 * einv := by rw [eps_einv, one_pow, one_mul]
        _ = eps ^ 4 * einv ^ 5 := by rw [mul_pow, mul_assoc, ← pow_succ]
    calc x = x * (einv ^ n * eps ^ n) * (eps ^ m * einv ^ m) := by
          rw [← mul_pow, ← mul_pow, mul_comm einv eps, eps_einv, one_pow, one_pow, mul_one, mul_one]
      _ = v * (eps ^ n * einv ^ m) := by dsimp [v]; ring
      _ = eps ^ n * (eps ^ 4 * einv ^ 5) ^ m := by rw [hv1, one_mul, ← he]
      _ = eps ^ (n + 4 * m) * (einv ^ m) ^ 5 := by
          rw [mul_pow, ← pow_mul eps, ← pow_mul einv, mul_comm 5 m, pow_mul einv, ← mul_assoc, ← pow_add]
  set k := n + 4 * m
  refine ⟨k % 5, eps ^ (k / 5) * einv ^ m, Nat.mod_lt k (by decide : 0 < 5), ?_⟩
  rw [hxe, mul_pow, ← pow_mul eps, ← mul_assoc, ← pow_add, show k % 5 + k / 5 * 5 = k by omega]

private theorem c2_unit_mod5 {x : C2} (hx : x.norm = 1 ∨ x.norm = -1) :
    ∃ (r : ℕ) (v : C2), r < 5 ∧ x = eps ^ r * v ^ 5 := by
  rcases hx with h1 | hm1
  · exact c2_unit_mod5_pos h1
  · have hneg : (-x).norm = 1 := by
      have : (-x).norm = -x.norm := by rw [c2_n]; dsimp [C2.norm]; ring
      omega
    obtain ⟨r, v, hr, hv⟩ := c2_unit_mod5_pos hneg
    refine ⟨r, -v, hr, ?_⟩
    have h5 : (-v) ^ 5 = -(v ^ 5) := Odd.neg_pow ⟨2, rfl⟩ v
    rw [h5, show x = -(-x) by ring, hv]; ring

private theorem int_pow5_inj {a b : ℤ} (h : a ^ 5 = b ^ 5) : a = b := by
  have habs : a.natAbs = b.natAbs := (Nat.pow_left_inj (by decide : 5 ≠ 0)).mp
    (by simpa only [Int.natAbs_pow] using congrArg Int.natAbs h)
  rcases Int.natAbs_eq a with ha | ha <;> rcases Int.natAbs_eq b with hb | hb
  · rw [ha, hb, habs]
  · rw [ha, hb, habs] at h
    have h2 : 2 * (b.natAbs : ℤ) ^ 5 = 0 := by linear_combination h
    have hb0 : (b.natAbs : ℤ) = 0 := eq_zero_of_pow_eq_zero (by omega : (b.natAbs : ℤ) ^ 5 = 0)
    rw [ha, hb, habs, hb0]; ring
  · rw [ha, hb, habs] at h
    have h2 : 2 * (b.natAbs : ℤ) ^ 5 = 0 := by linear_combination -h
    have hb0 : (b.natAbs : ℤ) = 0 := eq_zero_of_pow_eq_zero (by omega : (b.natAbs : ℤ) ^ 5 = 0)
    rw [ha, hb, habs, hb0]; ring
  · rw [ha, hb, habs]

private theorem mod9_no_sol :
    ∀ b y : ZMod 9, (3 : ZMod 9) * b ≠ 0 → b ^ 3 ≠ 4 * y ^ 3 := by decide

private theorem c2_descent_5 {a b Y : ℤ} (hcop : IsCoprime a b)
    (heq : a ^ 5 + b ^ 3 = 4 * Y ^ 3) :
    ∃ (r : ℕ) (β : C2), r < 5 ∧ (⟨-b, 0, Y⟩ : C2) = eps ^ r * β ^ 5 ∧ β.norm = a := by
  have h3a : ¬ (3 : ℤ) ∣ a := by
    intro ⟨k, hk⟩
    subst hk
    have h3b : ¬ (3 : ℤ) ∣ b := fun ⟨m, hm⟩ => by
      obtain ⟨u, v, huv⟩ := hcop
      have h1 : (3 : ℤ) ∣ 1 := ⟨u * k + v * m, by rw [hm] at huv; linear_combination -huv⟩
      obtain ⟨t, ht⟩ := h1; omega
    have hZ : (b : ZMod 9) ^ 3 = 4 * (Y : ZMod 9) ^ 3 := by
      have h0 := congrArg (Int.cast : ℤ → ZMod 9) heq
      push_cast at h0
      rw [mul_pow, show (3 : ZMod 9) ^ 5 = 0 by decide, zero_mul, zero_add] at h0
      exact h0
    have hb3 : (3 : ZMod 9) * (b : ZMod 9) ≠ 0 := fun h => by
      have hd : (9 : ℤ) ∣ 3 * b := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * b) 9).mp (by push_cast; exact h)
      obtain ⟨t, ht⟩ := hd; exact h3b ⟨t, by omega⟩
    exact mod9_no_sol (b : ZMod 9) (Y : ZMod 9) hb3 hZ
  set γ : C2 := ⟨-b, 0, Y⟩
  have hγn : γ.norm = a ^ 5 := by dsimp only [C2.norm, γ]; linear_combination -heq
  have hcop_γ : IsCoprime γ γ.adj := by
    have ha3 : IsCoprime a (3 : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hd : Int.gcd a 3 ∣ 3 := Int.ofNat_dvd.mp (by simpa using Int.gcd_dvd_right a 3)
      rcases (Nat.dvd_prime Nat.prime_three).mp hd with h1 | h3
      · exact h1
      · exfalso; exact h3a (by have h := Int.gcd_dvd_left a 3; rwa [h3] at h)
    obtain ⟨s0, u0, hbez⟩ : IsCoprime (a ^ 5) (3 * b ^ 2) := (ha3.mul_right (hcop.pow_right (n := 2))).pow_left
    have hX : (⟨-2 * b, 0, -Y⟩ : C2) * γ + γ.adj = C2.ofInt (3 * b ^ 2) := by
      rw [c2_a, c2_m]; dsimp only [C2.adj, C2.ofInt, γ]; exact C2.ext (by ring) (by ring) (by ring)
    refine ⟨C2.ofInt s0 * γ.adj + C2.ofInt u0 * ⟨-2 * b, 0, -Y⟩, C2.ofInt u0, ?_⟩
    have h1 : (C2.ofInt s0 * γ.adj + C2.ofInt u0 * ⟨-2 * b, 0, -Y⟩) * γ + C2.ofInt u0 * γ.adj =
        C2.ofInt s0 * (γ * γ.adj) + C2.ofInt u0 * (⟨-2 * b, 0, -Y⟩ * γ + γ.adj) := by ring
    rw [h1, c2_ma, hγn, hX, c2_a, c2_m, c2_m, c2_o]; dsimp only [C2.ofInt]
    exact C2.ext (by linarith only [hbez]) (by ring) (by ring)
  let : GCDMonoid C2 := EuclideanDomain.gcdMonoid C2
  have hprod : γ * γ.adj = C2.ofInt a ^ 5 := by rw [c2_ma, hγn, c2_ofInt_pow]
  obtain ⟨α, w, hw⟩ :=
    exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hcop_γ.isRelPrime) hprod
  have hwn : (w : C2).norm = 1 ∨ (w : C2).norm = -1 :=
    Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨w.inv.norm, by rw [← c2_nm, w.val_inv]; rfl⟩)
  obtain ⟨r, v, hr, hv⟩ := c2_unit_mod5 hwn
  set β : C2 := α * v
  have hγ_eq : γ = eps ^ r * β ^ 5 := by dsimp only [β]; rw [← hw, hv, mul_pow]; ring
  have hβn : β.norm = a := by
    apply int_pow5_inj
    have h1 := congrArg C2.norm hγ_eq
    rw [hγn, c2_nm, c2_norm_pow, c2_norm_pow, show eps.norm = 1 from rfl, one_pow, one_mul] at h1
    exact h1.symm
  exact ⟨r, β, hr, hγ_eq, hβn⟩

private def mul25 (x y : ZMod 25 × ZMod 25 × ZMod 25) : ZMod 25 × ZMod 25 × ZMod 25 :=
  (x.1 * y.1 + 2 * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + 2 * x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

private def pow25_5 (u : ZMod 25 × ZMod 25 × ZMod 25) : ZMod 25 × ZMod 25 × ZMod 25 :=
  let u2 := mul25 u u; mul25 (mul25 u2 u2) u

private def red25 (x : C2) : ZMod 25 × ZMod 25 × ZMod 25 :=
  ((x.a : ZMod 25), (x.b : ZMod 25), (x.c : ZMod 25))

private theorem red25_mul (x y : C2) : red25 (x * y) = mul25 (red25 x) (red25 y) := by
  rw [c2_m]; dsimp only [red25, mul25]
  exact Prod.ext (by push_cast; ring) (Prod.ext (by push_cast; ring) (by push_cast; ring))

private theorem red25_pow5 (x : C2) : red25 (x ^ 5) = pow25_5 (red25 x) := by
  rw [show x ^ 5 = (x * x) * (x * x) * x by ring, red25_mul, red25_mul, red25_mul]; rfl

private theorem red25_add_25 (x y : C2) : red25 (x + (25 : C2) * y) = red25 x := by
  change red25 (x + ((25 : ℕ) : C2) * y) = red25 x
  rw [c2_ofInt_nat 25, c2_a, c2_m]; dsimp only [red25, C2.ofInt]
  have h25 : (25 : ZMod 25) = 0 := by decide
  exact Prod.ext (by push_cast; linear_combination (y.a : ZMod 25) * h25)
    (Prod.ext (by push_cast; linear_combination (y.b : ZMod 25) * h25)
      (by push_cast; linear_combination (y.c : ZMod 25) * h25))

private def eps25 : Fin 5 → ZMod 25 × ZMod 25 × ZMod 25
  | ⟨0, _⟩ => (1, 0, 0)
  | ⟨1, _⟩ => (24, 1, 0)
  | ⟨2, _⟩ => (1, 23, 1)
  | ⟨3, _⟩ => (1, 3, 22)
  | ⟨4, _⟩ => (18, 23, 6)

private theorem red25_eps_pow (r : Fin 5) : red25 (eps ^ r.1) = eps25 r := by
  have he : red25 eps = (24, 1, 0) := by dsimp [red25, eps]; decide
  have h0 : red25 (eps ^ 0) = (1, 0, 0) := by rw [pow_zero]; dsimp [red25, c2_o]; decide
  have h1 : red25 (eps ^ 1) = (24, 1, 0) := by rw [pow_one]; exact he
  have h2 : red25 (eps ^ 2) = (1, 23, 1) := by rw [pow_succ, red25_mul, h1, he]; decide
  have h3 : red25 (eps ^ 3) = (1, 3, 22) := by rw [pow_succ, red25_mul, h2, he]; decide
  have h4 : red25 (eps ^ 4) = (18, 23, 6) := by rw [pow_succ, red25_mul, h3, he]; decide
  fin_cases r <;> assumption

private theorem red25_pow5_mod5 (β : C2) :
    ∃ x y z : Fin 5, red25 (β ^ 5) = pow25_5 ((x.1 : ZMod 25), (y.1 : ZMod 25), (z.1 : ZMod 25)) := by
  let β₀ : C2 := ⟨β.a % 5, β.b % 5, β.c % 5⟩
  let δ : C2 := ⟨β.a / 5, β.b / 5, β.c / 5⟩
  have hβ : β = β₀ + (5 : C2) * δ := by
    change β = β₀ + ((5 : ℕ) : C2) * δ
    rw [c2_ofInt_nat 5, c2_a, c2_m]; dsimp only [β₀, C2.ofInt, δ]
    exact C2.ext (by dsimp only; push_cast; omega) (by dsimp only; push_cast; omega) (by dsimp only; push_cast; omega)
  have hdiff : β ^ 5 = β₀ ^ 5 + (25 : C2) * (β₀ ^ 4 * δ + 10 * β₀ ^ 3 * δ ^ 2 +
      50 * β₀ ^ 2 * δ ^ 3 + 125 * β₀ * δ ^ 4 + 125 * δ ^ 5) := by rw [hβ]; ring
  have hr : red25 (β ^ 5) = pow25_5 (red25 β₀) := by rw [hdiff, red25_add_25, red25_pow5]
  refine ⟨⟨(β.a % 5).toNat, by omega⟩, ⟨(β.b % 5).toNat, by omega⟩, ⟨(β.c % 5).toNat, by omega⟩, ?_⟩
  have hc : ∀ t : ℤ, (((t % 5).toNat : ℕ) : ZMod 25) = ((t % 5 : ℤ) : ZMod 25) := fun t => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg t (by decide))]
  rw [hr]; dsimp only [red25, β₀]; rw [hc β.a, hc β.b, hc β.c]

private theorem y_mod25_classes :
    ∀ (q20 : Fin 20) (d : ZMod 25), q20.1 % 5 ≠ 1 →
      let y := (2 : ZMod 25) ^ q20.1 * d ^ 5
      (q20.1 % 5 ≠ 2 →
        y = 0 ∨ y = 1 ∨ y = 7 ∨ y = 18 ∨ y = 24 ∨
        y = 6 ∨ y = 8 ∨ y = 17 ∨ y = 19 ∨
        y = 9 ∨ y = 12 ∨ y = 13 ∨ y = 16) ∧
      (q20.1 % 5 = 2 → y = 0 ∨ y = 3 ∨ y = 4 ∨ y = 21 ∨ y = 22) := by decide

private theorem mod25_force_r :
    ∀ x y z : Fin 5,
      let q := pow25_5 ((x.1 : ZMod 25), (y.1 : ZMod 25), (z.1 : ZMod 25))
      ∀ r : Fin 5,
        let p := mul25 (eps25 r) q
        p.2.1 = 0 →
        ((5 : ZMod 25) * p.1 ≠ 0 ∨ (5 : ZMod 25) * p.2.2 ≠ 0) →
        ((p.2.2 = 0 ∨ p.2.2 = 1 ∨ p.2.2 = 7 ∨ p.2.2 = 18 ∨ p.2.2 = 24 ∨
          p.2.2 = 6 ∨ p.2.2 = 8 ∨ p.2.2 = 17 ∨ p.2.2 = 19 ∨
          p.2.2 = 9 ∨ p.2.2 = 12 ∨ p.2.2 = 13 ∨ p.2.2 = 16) → r.1 = 0) ∧
        ((p.2.2 = 0 ∨ p.2.2 = 3 ∨ p.2.2 = 4 ∨ p.2.2 = 21 ∨ p.2.2 = 22) →
          r.1 = 0 ∨ r.1 = 3) := by decide

private def phi31 (rt : ZMod 31) (x : C2) : ZMod 31 :=
  (x.a : ZMod 31) + rt * (x.b : ZMod 31) + rt ^ 2 * (x.c : ZMod 31)

private theorem phi31_mul {rt : ZMod 31} (hrt : rt ^ 3 = 2) (x y : C2) :
    phi31 rt (x * y) = phi31 rt x * phi31 rt y := by
  rw [c2_m]; dsimp only [phi31]; push_cast
  linear_combination -((x.b : ZMod 31) * y.c + x.c * y.b + x.c * y.c * rt) * hrt

private theorem phi31_pow5 {rt : ZMod 31} (hrt : rt ^ 3 = 2) (x : C2) :
    phi31 rt (x ^ 5) = (phi31 rt x) ^ 5 := by
  rw [show x ^ 5 = (x * x) * (x * x) * x by ring, phi31_mul hrt, phi31_mul hrt, phi31_mul hrt]; ring

private theorem phi31_eps3 {rt : ZMod 31} (hrt : rt ^ 3 = 2) :
    phi31 rt (eps ^ 3) = (rt - 1) ^ 3 := by
  have he : phi31 rt eps = rt - 1 := by dsimp only [phi31, eps]; push_cast; ring
  rw [show eps ^ 3 = eps * eps * eps by ring, phi31_mul hrt, phi31_mul hrt, he]; ring

private theorem zmod31_pow5_6 : ∀ u : ZMod 31, (u ^ 5) ^ 6 = 0 ∨ (u ^ 5) ^ 6 = 1 := by decide

private theorem y_mod31_q2 :
    ∀ d : ZMod 31,
      4 * d ^ 5 = 0 ∨ 4 * d ^ 5 = 4 ∨ 4 * d ^ 5 = 7 ∨ 4 * d ^ 5 = 11 ∨
      4 * d ^ 5 = 20 ∨ 4 * d ^ 5 = 24 ∨ 4 * d ^ 5 = 27 := by decide

private theorem mod31_kill_r3 :
    ∀ b Y : ZMod 31,
      (Y = 0 ∨ Y = 4 ∨ Y = 7 ∨ Y = 11 ∨ Y = 20 ∨ Y = 24 ∨ Y = 27) →
      (b ≠ 0 ∨ Y ≠ 0) →
      ¬ ((((-b + 16 * Y) ^ 6 = 0 ∨ (-b + 16 * Y) ^ 6 = 4) ∧
          ((-b + 18 * Y) ^ 6 = 0 ∨ (-b + 18 * Y) ^ 6 = 1)) ∧
         ((-b + 28 * Y) ^ 6 = 0 ∨ (-b + 28 * Y) ^ 6 = 8)) := by decide

private theorem c2_pow5_coords (β : C2) :
    (β ^ 5).a = β.a ^ 5 + 40 * β.a ^ 3 * β.b * β.c + 20 * β.a ^ 2 * β.b ^ 3 +
      40 * β.a ^ 2 * β.c ^ 3 + 120 * β.a * β.b ^ 2 * β.c ^ 2 +
      20 * β.b ^ 4 * β.c + 40 * β.b * β.c ^ 4 ∧
    (β ^ 5).b = 5 * β.a ^ 4 * β.b + 20 * β.a ^ 3 * β.c ^ 2 + 60 * β.a ^ 2 * β.b ^ 2 * β.c +
      10 * β.a * β.b ^ 4 + 80 * β.a * β.b * β.c ^ 3 + 40 * β.b ^ 3 * β.c ^ 2 + 8 * β.c ^ 5 ∧
    (β ^ 5).c = 5 * β.a ^ 4 * β.c + 10 * β.a ^ 3 * β.b ^ 2 + 60 * β.a ^ 2 * β.b * β.c ^ 2 +
      40 * β.a * β.b ^ 3 * β.c + 20 * β.a * β.c ^ 4 + 2 * β.b ^ 5 + 40 * β.b ^ 2 * β.c ^ 3 := by
  rw [show β ^ 5 = (β * β) * (β * β) * β by ring, c2_m, c2_m, c2_m]
  exact ⟨by ring, by ring, by ring⟩

private theorem int_extract_two : ∀ (n : ℕ) (z : ℤ), z.natAbs = n → z ≠ 0 →
    ∃ (m : ℕ) (z₀ : ℤ), Odd z₀ ∧ z = (2 : ℤ) ^ m * z₀ := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hn hz
    by_cases h2 : (2 : ℤ) ∣ z
    · obtain ⟨z', rfl⟩ := h2
      have hz' : z' ≠ 0 := fun h => hz (by rw [h, mul_zero])
      have hlt : z'.natAbs < n := by
        have : (2 * z').natAbs = 2 * z'.natAbs := by rw [Int.natAbs_mul]; rfl
        have : 0 < z'.natAbs := Int.natAbs_pos.mpr hz'
        omega
      obtain ⟨m, z₀, ho, hm⟩ := ih z'.natAbs hlt z' rfl hz'
      exact ⟨m + 1, z₀, ho, by rw [pow_succ', mul_assoc, ← hm]⟩
    · exact ⟨0, z, Int.not_even_iff_odd.mp fun e => h2 (even_iff_two_dvd.mp e), by rw [pow_zero, one_mul]⟩

private lemma two_pow_le {k e : ℕ} {t : ℤ} (hle : k ≤ e) (h : (2 : ℤ) ^ e ∣ t) : (2 : ℤ) ^ k ∣ t :=
  dvd_trans (pow_dvd_pow 2 hle) h

private lemma two_pow_mul {a b : ℕ} {c d : ℤ} (hc : (2 : ℤ) ^ a ∣ c) (hd : (2 : ℤ) ^ b ∣ d) :
    (2 : ℤ) ^ (a + b) ∣ c * d := by rw [pow_add]; exact mul_dvd_mul hc hd

private lemma two_pow_pow {a : ℕ} {c : ℤ} (hc : (2 : ℤ) ^ a ∣ c) (k : ℕ) :
    (2 : ℤ) ^ (a * k) ∣ c ^ k := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hc k

private lemma two_pow_cop_odd {k : ℕ} {u : ℤ} (ho : Odd u) : IsCoprime ((2 : ℤ) ^ k) u := by
  obtain ⟨t, rfl⟩ := ho; exact IsCoprime.pow_left (⟨-t, 1, by ring⟩ : IsCoprime (2 : ℤ) (2 * t + 1))

private theorem untwisted_to_curve {a b Y : ℤ} {β : C2}
    (ha : 0 < a) (hY : 0 < Y) (hb_odd : Odd b)
    (hγ : (⟨-b, 0, Y⟩ : C2) = β ^ 5) (hβn : β.norm = a) :
    ∃ T V : ℚ, V ^ 2 = 300 * T ^ 5 - 600 * T ^ 3 + 540 * T ^ 2 - 180 * T + 21 ∧
      (∃ k l : ℤ, Odd l ∧ T = 1 + 4 * (k : ℚ) / (l : ℚ)) ∧ T ≠ 1 := by
  set x : ℤ := β.a; set y : ℤ := β.b; set z : ℤ := β.c
  have hco := c2_pow5_coords β
  have hc0 : -b = x ^ 5 + 40 * x ^ 3 * y * z + 20 * x ^ 2 * y ^ 3 + 40 * x ^ 2 * z ^ 3 +
      120 * x * y ^ 2 * z ^ 2 + 20 * y ^ 4 * z + 40 * y * z ^ 4 := by
    have := congrArg C2.a hγ; simpa only [hco.1] using this
  have hc1 : 5 * x ^ 4 * y + 20 * x ^ 3 * z ^ 2 + 60 * x ^ 2 * y ^ 2 * z + 10 * x * y ^ 4 +
      80 * x * y * z ^ 3 + 40 * y ^ 3 * z ^ 2 + 8 * z ^ 5 = 0 := by
    have := congrArg C2.b hγ; simpa only [hco.2.1] using this.symm
  have hc2 : Y = 5 * x ^ 4 * z + 10 * x ^ 3 * y ^ 2 + 60 * x ^ 2 * y * z ^ 2 +
      40 * x * y ^ 3 * z + 20 * x * z ^ 4 + 2 * y ^ 5 + 40 * y ^ 2 * z ^ 3 := by
    have := congrArg C2.c hγ; simpa only [hco.2.2] using this
  have hx_odd : Odd x := by
    refine Int.not_even_iff_odd.mp fun he => ?_
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mp he
    have h2b : (2 : ℤ) ∣ b := ⟨-(16 * t ^ 5 + 20 * x ^ 3 * y * z + 10 * x ^ 2 * y ^ 3 +
        20 * x ^ 2 * z ^ 3 + 60 * x * y ^ 2 * z ^ 2 + 10 * y ^ 4 * z + 20 * y * z ^ 4), by
      rw [ht] at hc0 ⊢; linear_combination -hc0⟩
    exact Int.not_even_iff_odd.mpr hb_odd (even_iff_two_dvd.mpr h2b)
  have h2y : (2 : ℤ) ∣ y := by
    have h5x4_odd : Odd (5 * x ^ 4) := (by decide : Odd (5 : ℤ)).mul hx_odd.pow
    have hd : (2 : ℤ) ∣ 5 * x ^ 4 * y :=
      ⟨-(10 * x ^ 3 * z ^ 2 + 30 * x ^ 2 * y ^ 2 * z + 5 * x * y ^ 4 +
        40 * x * y * z ^ 3 + 20 * y ^ 3 * z ^ 2 + 4 * z ^ 5), by linear_combination hc1⟩
    exact (two_pow_cop_odd (k := 1) h5x4_odd).dvd_of_dvd_mul_left (by simpa using hd)
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hprod : 5 * x * y * (x ^ 3 + 2 * y ^ 3) = 0 := by rw [hz0] at hc1; linear_combination hc1
    have hx_ne : x ≠ 0 := fun h0 => by obtain ⟨t, ht⟩ := hx_odd; omega
    have hn_ne : x ^ 3 + 2 * y ^ 3 ≠ 0 := by
      have hn : x ^ 3 + 2 * y ^ 3 = a := by
        dsimp only [C2.norm] at hβn; change x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z = a at hβn
        rw [hz0] at hβn; linarith only [hβn]
      omega
    have hy0 : y = 0 := by
      rcases mul_eq_zero.mp hprod with h1 | h2
      · rcases mul_eq_zero.mp h1 with h3 | hy0
        · rcases mul_eq_zero.mp h3 with h5 | hx0
          · norm_num at h5
          · exact absurd hx0 hx_ne
        · exact hy0
      · exact absurd h2 hn_ne
    rw [hy0, hz0] at hc2; norm_num at hc2; omega
  obtain ⟨m, z₀, hz₀_odd, hz_eq⟩ := int_extract_two z.natAbs z rfl hz_ne
  have hzm : (2 : ℤ) ^ m ∣ z := ⟨z₀, hz_eq⟩
  have h20 : (2 : ℤ) ^ 2 ∣ 20 := ⟨5, by norm_num⟩
  have h60 : (2 : ℤ) ^ 2 ∣ 60 := ⟨15, by norm_num⟩
  have h10 : (2 : ℤ) ^ 1 ∣ 10 := ⟨5, by norm_num⟩
  have h80 : (2 : ℤ) ^ 4 ∣ 80 := ⟨5, by norm_num⟩
  have h40 : (2 : ℤ) ^ 3 ∣ 40 := ⟨5, by norm_num⟩
  have h8 : (2 : ℤ) ^ 3 ∣ 8 := ⟨1, by norm_num⟩
  have hy_dvd : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m + 2 → (2 : ℤ) ^ j ∣ y := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; simpa using h2y
    | succ j hj1 ih =>
      intro hle
      have hyj : (2 : ℤ) ^ j ∣ y := ih (by omega)
      have ht1 : (2 : ℤ) ^ (j + 1) ∣ 20 * x ^ 3 * z ^ 2 :=
        two_pow_le (by omega) (two_pow_mul (dvd_mul_of_dvd_left h20 _) (two_pow_pow hzm 2))
      have ht2 : (2 : ℤ) ^ (j + 1) ∣ 60 * x ^ 2 * y ^ 2 * z :=
        two_pow_le (by omega) (two_pow_mul (two_pow_mul (dvd_mul_of_dvd_left h60 _) (two_pow_pow hyj 2)) hzm)
      have ht3 : (2 : ℤ) ^ (j + 1) ∣ 10 * x * y ^ 4 :=
        two_pow_le (by omega) (two_pow_mul (dvd_mul_of_dvd_left h10 _) (two_pow_pow hyj 4))
      have ht4 : (2 : ℤ) ^ (j + 1) ∣ 80 * x * y * z ^ 3 :=
        two_pow_le (by omega) (two_pow_mul (two_pow_mul (dvd_mul_of_dvd_left h80 _) hyj) (two_pow_pow hzm 3))
      have ht5 : (2 : ℤ) ^ (j + 1) ∣ 40 * y ^ 3 * z ^ 2 :=
        two_pow_le (by omega) (two_pow_mul (two_pow_mul h40 (two_pow_pow hyj 3)) (two_pow_pow hzm 2))
      have ht6 : (2 : ℤ) ^ (j + 1) ∣ 8 * z ^ 5 :=
        two_pow_le (by omega) (two_pow_mul h8 (two_pow_pow hzm 5))
      have hsum : (2 : ℤ) ^ (j + 1) ∣ 5 * x ^ 4 * y := by
        have hrew : 5 * x ^ 4 * y = -(20 * x ^ 3 * z ^ 2 + 60 * x ^ 2 * y ^ 2 * z +
            10 * x * y ^ 4 + 80 * x * y * z ^ 3 + 40 * y ^ 3 * z ^ 2 + 8 * z ^ 5) := by
          linear_combination hc1
        rw [hrew]
        exact dvd_neg.mpr (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add ht1 ht2) ht3) ht4) ht5) ht6)
      exact (two_pow_cop_odd ((by decide : Odd (5 : ℤ)).mul (hx_odd.pow (n := 4)))).dvd_of_dvd_mul_left hsum
  have hy2m2 : (2 : ℤ) ^ (2 * m + 2) ∣ y := hy_dvd (2 * m + 2) (by omega) le_rfl
  have hxy4z : (2 : ℤ) ^ (2 * m + 3) ∣ x * y + 4 * z ^ 2 := by
    have ht2 : (2 : ℤ) ^ (2 * m + 3) ∣ 60 * x ^ 2 * y ^ 2 * z :=
      two_pow_le (by omega) (two_pow_mul (two_pow_mul (dvd_mul_of_dvd_left h60 _) (two_pow_pow hy2m2 2)) hzm)
    have ht3 : (2 : ℤ) ^ (2 * m + 3) ∣ 10 * x * y ^ 4 :=
      two_pow_le (by omega) (two_pow_mul (dvd_mul_of_dvd_left h10 _) (two_pow_pow hy2m2 4))
    have ht4 : (2 : ℤ) ^ (2 * m + 3) ∣ 80 * x * y * z ^ 3 :=
      two_pow_le (by omega) (two_pow_mul (two_pow_mul (dvd_mul_of_dvd_left h80 _) hy2m2) (two_pow_pow hzm 3))
    have ht5 : (2 : ℤ) ^ (2 * m + 3) ∣ 40 * y ^ 3 * z ^ 2 :=
      two_pow_le (by omega) (two_pow_mul (two_pow_mul h40 (two_pow_pow hy2m2 3)) (two_pow_pow hzm 2))
    have ht6 : (2 : ℤ) ^ (2 * m + 3) ∣ 8 * z ^ 5 :=
      two_pow_le (by omega) (two_pow_mul h8 (two_pow_pow hzm 5))
    have hsum : (2 : ℤ) ^ (2 * m + 3) ∣ 5 * x ^ 3 * (x * y + 4 * z ^ 2) := by
      have hrew : 5 * x ^ 3 * (x * y + 4 * z ^ 2) = -(60 * x ^ 2 * y ^ 2 * z +
          10 * x * y ^ 4 + 80 * x * y * z ^ 3 + 40 * y ^ 3 * z ^ 2 + 8 * z ^ 5) := by
        linear_combination hc1
      rw [hrew]
      exact dvd_neg.mpr (dvd_add (dvd_add (dvd_add (dvd_add ht2 ht3) ht4) ht5) ht6)
    exact (two_pow_cop_odd ((by decide : Odd (5 : ℤ)).mul (hx_odd.pow (n := 3)))).dvd_of_dvd_mul_left hsum
  obtain ⟨k', hk'⟩ := hxy4z
  let T : ℚ := (2 * (z : ℚ) ^ 2 - (x : ℚ) * (y : ℚ)) / (6 * (z : ℚ) ^ 2)
  let V : ℚ := 5 * ((x : ℚ) ^ 3 - 2 * (y : ℚ) ^ 3) * ((x : ℚ) * (y : ℚ) + 4 * (z : ℚ) ^ 2) / (72 * (z : ℚ) ^ 5)
  have hzQ : (z : ℚ) ≠ 0 := by exact_mod_cast hz_ne
  have hc1Q : 5 * (x : ℚ) ^ 4 * y + 20 * x ^ 3 * z ^ 2 + 60 * x ^ 2 * y ^ 2 * z + 10 * x * y ^ 4 +
      80 * x * y * z ^ 3 + 40 * y ^ 3 * z ^ 2 + 8 * z ^ 5 = 0 := by exact_mod_cast hc1
  refine ⟨T, V, ?_, ?_, ?_⟩
  · have h1 : (V ^ 2 - (300 * T ^ 5 - 600 * T ^ 3 + 540 * T ^ 2 - 180 * T + 21)) * (72 * (z : ℚ) ^ 5) ^ 2 =
        (5 * (x : ℚ) ^ 4 * y + 20 * x ^ 3 * z ^ 2 - 60 * x ^ 2 * y ^ 2 * z + 10 * x * y ^ 4 -
          80 * x * y * z ^ 3 + 40 * y ^ 3 * z ^ 2 - 8 * z ^ 5) *
        (5 * (x : ℚ) ^ 4 * y + 20 * x ^ 3 * z ^ 2 + 60 * x ^ 2 * y ^ 2 * z + 10 * x * y ^ 4 +
          80 * x * y * z ^ 3 + 40 * y ^ 3 * z ^ 2 + 8 * z ^ 5) := by
      dsimp only [T, V]; field_simp [hzQ]; ring
    rw [hc1Q, mul_zero] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right
      (pow_ne_zero 2 (mul_ne_zero (by norm_num) (pow_ne_zero 5 hzQ))))
  · refine ⟨-k', 3 * z₀ ^ 2, (by decide : Odd (3 : ℤ)).mul hz₀_odd.pow, ?_⟩
    have hz₀Q : (z₀ : ℚ) ≠ 0 := by
      exact_mod_cast (show z₀ ≠ 0 from fun h0 => hz_ne (by rw [hz_eq, h0, mul_zero]))
    have hz_eqQ : (z : ℚ) = (2 : ℚ) ^ m * (z₀ : ℚ) := by exact_mod_cast hz_eq
    have hxyQ' : (x : ℚ) * (y : ℚ) = 8 * ((2 : ℚ) ^ m) ^ 2 * (k' : ℚ) - 4 * (z : ℚ) ^ 2 := by
      have h0 : (x : ℚ) * (y : ℚ) + 4 * (z : ℚ) ^ 2 = (2 : ℚ) ^ (2 * m + 3) * (k' : ℚ) := by
        exact_mod_cast hk'
      have h1 : (2 : ℚ) ^ (2 * m + 3) = 8 * ((2 : ℚ) ^ m) ^ 2 := by
        rw [pow_add, show 2 * m = m * 2 by omega, pow_mul]; ring
      rw [h1] at h0; linear_combination h0
    dsimp only [T]; push_cast
    rw [hxyQ', hz_eqQ]
    have h2m : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [h2m, hz₀Q]; ring
  · intro hT1
    dsimp only [T] at hT1
    have h1 : 2 * (z : ℚ) ^ 2 - (x : ℚ) * y = 6 * (z : ℚ) ^ 2 :=
      (div_eq_one_iff_eq (mul_ne_zero (by norm_num) (pow_ne_zero 2 hzQ))).mp hT1
    have hxy0 : (x : ℚ) * y + 4 * z ^ 2 = 0 := by linear_combination -h1
    have h648 : 648 * (z : ℚ) ^ 5 = 0 := by
      linear_combination hc1Q - (5 * (x : ℚ) ^ 3 + 10 * y ^ 3 + 60 * x * y * z - 160 * z ^ 3) * hxy0
    exact hzQ (eq_zero_of_pow_eq_zero (show (z : ℚ) ^ 5 = 0 by linarith only [h648]))

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R3.H2 := by
  intro a b n d ha _ hd hab hn3 hn5 heq
  set q : ℕ := n / 3
  have hnq : n = q * 3 + 2 := by omega
  have hq5 : q % 5 ≠ 1 := fun h => hn5 (Nat.dvd_of_mod_eq_zero (by omega))
  set Y : ℤ := (2 : ℤ) ^ q * (d : ℤ) ^ 5
  have hYpos : 0 < Y := by dsimp only [Y]; positivity
  have heqZ : (a : ℤ) ^ 5 + (b : ℤ) ^ 3 = 4 * Y ^ 3 := by
    have hN : a ^ 5 + b ^ 3 = 4 * (2 ^ q * d ^ 5) ^ 3 := by
      rw [heq, hnq, pow_add, pow_mul, mul_pow, ← pow_mul]; ring
    dsimp only [Y]; exact_mod_cast hN
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hab.gcd_eq_one
  obtain ⟨r, β, hr, hγ, hβn⟩ := c2_descent_5 hcopZ heqZ
  obtain ⟨x0, y0, z0, hβ25⟩ := red25_pow5_mod5 β
  have hred : (-(b : ZMod 25), (0 : ZMod 25), (Y : ZMod 25)) =
      mul25 (eps25 ⟨r, hr⟩) (pow25_5 ((x0.1 : ZMod 25), (y0.1 : ZMod 25), (z0.1 : ZMod 25))) := by
    have h1 := congrArg red25 hγ
    rw [red25_mul, red25_eps_pow ⟨r, hr⟩, hβ25] at h1
    dsimp only [red25] at h1
    rw [Int.cast_neg, Int.cast_natCast, Int.cast_zero] at h1
    exact h1
  have hcop25 : (5 : ZMod 25) * -(b : ZMod 25) ≠ 0 ∨ (5 : ZMod 25) * (Y : ZMod 25) ≠ 0 := by
    by_contra h; push Not at h
    have h5bZ : (5 : ℤ) ∣ (b : ℤ) := by
      have hd' : (25 : ℤ) ∣ 5 * -(b : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (5 * -(b : ℤ)) 25).mp (by push_cast; exact h.1)
      obtain ⟨k, hk⟩ := hd'; exact ⟨-k, by omega⟩
    have h5YZ : (5 : ℤ) ∣ Y := by
      have hd' : (25 : ℤ) ∣ 5 * Y :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (5 * Y) 25).mp (by push_cast; exact h.2)
      obtain ⟨k, hk⟩ := hd'; exact ⟨k, by omega⟩
    have h5aZ : (5 : ℤ) ∣ (a : ℤ) ^ 5 := by
      obtain ⟨kb, hkb⟩ := h5bZ; obtain ⟨kY, hkY⟩ := h5YZ
      exact ⟨4 * 25 * kY ^ 3 - 25 * kb ^ 3, by rw [hkb, hkY] at heqZ; linear_combination heqZ⟩
    have h5b : 5 ∣ b := Int.ofNat_dvd.mp h5bZ
    have h5a : 5 ∣ a := (by decide : Nat.Prime 5).dvd_of_dvd_pow (Int.ofNat_dvd.mp (by exact_mod_cast h5aZ))
    exact (by decide : ¬ 5 ∣ 1) (hab.gcd_eq_one ▸ Nat.dvd_gcd h5a h5b)
  have h25 := mod25_force_r x0 y0 z0 ⟨r, hr⟩ (by rw [← hred]) (by rw [← hred]; exact hcop25)
  rw [← hred] at h25
  let q20 : Fin 20 := ⟨q % 20, Nat.mod_lt q (by decide)⟩
  have hY25 : (Y : ZMod 25) = (2 : ZMod 25) ^ q20.1 * (d : ZMod 25) ^ 5 := by
    dsimp only [Y, q20]; push_cast
    conv_lhs => rw [← Nat.div_add_mod q 20]
    rw [pow_add, pow_mul, show (2 : ZMod 25) ^ 20 = 1 by decide, one_pow, one_mul]
  have hy25 := y_mod25_classes q20 (d : ZMod 25) (by dsimp only [q20]; omega)
  have hr0 : r = 0 := by
    by_cases hq2 : q % 5 = 2
    · have h03 : r = 0 ∨ r = 3 := h25.2 (hY25.symm ▸ hy25.2 (by dsimp only [q20]; omega))
      rcases h03 with rfl | rfl
      · rfl
      · exfalso
        have hY31 : (Y : ZMod 31) = 4 * (d : ZMod 31) ^ 5 := by
          dsimp only [Y]; push_cast
          rw [← Nat.div_add_mod q 5, pow_add, pow_mul, show (2 : ZMod 31) ^ 5 = 1 by decide,
            one_pow, one_mul, hq2, show (2 : ZMod 31) ^ 2 = 4 by decide]
        have hcop31 : (b : ZMod 31) ≠ 0 ∨ (Y : ZMod 31) ≠ 0 := by
          by_contra h; push Not at h
          have h31b : 31 ∣ b := (ZMod.natCast_eq_zero_iff b 31).mp h.1
          have h31YZ : (31 : ℤ) ∣ Y := (ZMod.intCast_zmod_eq_zero_iff_dvd Y 31).mp h.2
          have h31aZ : (31 : ℤ) ∣ (a : ℤ) ^ 5 := by
            obtain ⟨kb, hkb⟩ := h31b; obtain ⟨kY, hkY⟩ := h31YZ
            exact ⟨4 * 31 ^ 2 * kY ^ 3 - 31 ^ 2 * (kb : ℤ) ^ 3, by
              rw [hkb, hkY] at heqZ; push_cast at heqZ; linear_combination heqZ⟩
          have h31a : 31 ∣ a := (by decide : Nat.Prime 31).dvd_of_dvd_pow
            (Int.ofNat_dvd.mp (by exact_mod_cast h31aZ))
          exact (by decide : ¬ 31 ∣ 1) (hab.gcd_eq_one ▸ Nat.dvd_gcd h31a h31b)
        have hrt : ∀ (rt : ZMod 31), rt ^ 3 = 2 →
            (-(b : ZMod 31) + rt ^ 2 * (Y : ZMod 31)) ^ 6 = 0 ∨
            (-(b : ZMod 31) + rt ^ 2 * (Y : ZMod 31)) ^ 6 = (rt - 1) ^ 18 := fun rt hrt3 => by
          have h1 := congrArg (phi31 rt) hγ
          rw [phi31_mul hrt3, phi31_eps3 hrt3, phi31_pow5 hrt3] at h1
          dsimp only [phi31] at h1; push_cast at h1; rw [mul_zero, add_zero] at h1
          rw [h1, mul_pow, ← pow_mul (rt - 1)]
          rcases zmod31_pow5_6 (phi31 rt β) with hz | ho
          · left; dsimp only [phi31] at hz; rw [hz, mul_zero]
          · right; dsimp only [phi31] at ho; rw [ho, mul_one]
        have h4 := hrt 4 (by decide); have h7 := hrt 7 (by decide); have h20 := hrt 20 (by decide)
        rw [show (4 : ZMod 31) ^ 2 = 16 by decide, show ((4 : ZMod 31) - 1) ^ 18 = 4 by decide] at h4
        rw [show (7 : ZMod 31) ^ 2 = 18 by decide, show ((7 : ZMod 31) - 1) ^ 18 = 1 by decide] at h7
        rw [show (20 : ZMod 31) ^ 2 = 28 by decide, show ((20 : ZMod 31) - 1) ^ 18 = 8 by decide] at h20
        exact mod31_kill_r3 (b : ZMod 31) (Y : ZMod 31) (hY31.symm ▸ y_mod31_q2 (d : ZMod 31))
          hcop31 ⟨⟨h4, h7⟩, h20⟩
    · exact h25.1 (hY25.symm ▸ hy25.1 (by dsimp only [q20]; omega))
  rw [hr0, pow_zero, one_mul] at hγ
  have hb_odd : Odd (b : ℤ) := by
    refine Int.not_even_iff_odd.mp fun he => ?_
    have h2b : 2 ∣ b := Int.ofNat_dvd.mp (even_iff_two_dvd.mp he)
    have h2a5 : 2 ∣ a ^ 5 := by
      have h2rhs : 2 ∣ 2 ^ n * d ^ 15 := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      exact (Nat.dvd_add_left (dvd_pow h2b (by decide : 3 ≠ 0))).mp (heq.symm ▸ h2rhs)
    exact (by decide : ¬ 2 ∣ 1) (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.prime_two.dvd_of_dvd_pow h2a5) h2b)
  exact untwisted_to_curve (by exact_mod_cast ha) hYpos hb_odd hγ hβn
