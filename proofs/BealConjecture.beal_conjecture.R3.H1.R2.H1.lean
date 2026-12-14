import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2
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

private theorem mod9_no_sol :
    ∀ b y : ZMod 9, (3 : ZMod 9) * b ≠ 0 → b ^ 3 ≠ 4 * y ^ 3 := by decide

private theorem c2_descent_5 {a b Y : ℤ} (hcop : IsCoprime a b)
    (heq : a ^ 5 + b ^ 3 = 4 * Y ^ 3) :
    ∃ (r : ℕ) (β : C2), r < 5 ∧ (⟨-b, 0, Y⟩ : C2) = eps ^ r * β ^ 5 := by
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
  refine ⟨r, α * v, hr, ?_⟩
  rw [← hw, hv, mul_pow]; ring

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

private theorem mod25_table :
    ∀ x y z : Fin 5,
      let q := pow25_5 ((x.1 : ZMod 25), (y.1 : ZMod 25), (z.1 : ZMod 25))
      ∀ r : Fin 5,
        let p := mul25 (eps25 r) q
        p.2.1 = 0 →
        ((5 : ZMod 25) * p.1 ≠ 0 ∨ (5 : ZMod 25) * p.2.2 ≠ 0) →
        (p.2.2 ≠ 6 ∧ p.2.2 ≠ 8 ∧ p.2.2 ≠ 17 ∧ p.2.2 ≠ 19) ∧
        (p.2.2 = 0 → r.1 = 0) := by decide

private theorem s_mod25 :
    ∀ s : ZMod 25, (5 : ZMod 25) * s ≠ 0 →
      8 * s ^ 55 = 6 ∨ 8 * s ^ 55 = 8 ∨ 8 * s ^ 55 = 17 ∨ 8 * s ^ 55 = 19 := by decide

private def phi11 (x : C2) : ZMod 11 := (x.a : ZMod 11) + 7 * (x.b : ZMod 11) + 5 * (x.c : ZMod 11)

private theorem phi11_mul (x y : C2) : phi11 (x * y) = phi11 x * phi11 y := by
  rw [c2_m]; dsimp only [phi11]; push_cast
  have h11 : (11 : ZMod 11) = 0 := by decide
  linear_combination (-4 * (x.b : ZMod 11) * y.b - 3 * x.b * y.c - 3 * x.c * y.b - x.c * y.c) * h11

private theorem phi11_pow5 (x : C2) : phi11 (x ^ 5) = (phi11 x) ^ 5 := by
  rw [show x ^ 5 = (x * x) * (x * x) * x by ring, phi11_mul, phi11_mul, phi11_mul]; ring

private def mul121 (u v : ZMod 11 × ZMod 11) : ZMod 11 × ZMod 11 :=
  (u.1 * v.1 + 6 * u.2 * v.2, u.1 * v.2 + u.2 * v.1 + 4 * u.2 * v.2)

private def pow121_5 (u : ZMod 11 × ZMod 11) : ZMod 11 × ZMod 11 :=
  let u2 := mul121 u u; mul121 (mul121 u2 u2) u

private def pow121_24 (u : ZMod 11 × ZMod 11) : ZMod 11 × ZMod 11 :=
  let u2 := mul121 u u; let u4 := mul121 u2 u2; let u8 := mul121 u4 u4; mul121 u8 (mul121 u8 u8)

private def psi11 (x : C2) : ZMod 11 × ZMod 11 :=
  ((x.a : ZMod 11) + 6 * (x.c : ZMod 11), (x.b : ZMod 11) + 4 * (x.c : ZMod 11))

private theorem psi11_mul (x y : C2) : psi11 (x * y) = mul121 (psi11 x) (psi11 y) := by
  rw [c2_m]; dsimp only [psi11, mul121]
  have h11 : (11 : ZMod 11) = 0 := by decide
  exact Prod.ext
    (by push_cast; linear_combination (-2 * (x.b : ZMod 11) * y.c - 2 * x.c * y.b - 12 * x.c * y.c) * h11)
    (by push_cast; linear_combination (-2 * (x.b : ZMod 11) * y.c - 2 * x.c * y.b - 10 * x.c * y.c) * h11)

private theorem psi11_pow5 (x : C2) : psi11 (x ^ 5) = pow121_5 (psi11 x) := by
  rw [show x ^ 5 = (x * x) * (x * x) * x by ring, psi11_mul, psi11_mul, psi11_mul]; rfl

private theorem zmod11_pow5_2 : ∀ u : ZMod 11, (u ^ 5) ^ 2 = 0 ∨ (u ^ 5) ^ 2 = 1 := by decide

private theorem f121_pow5_24 :
    ∀ u v : ZMod 11, pow121_24 (pow121_5 (u, v)) = (0, 0) ∨ pow121_24 (pow121_5 (u, v)) = (1, 0) := by
  decide

private theorem mod11_kill :
    ∀ b Y : ZMod 11, (Y = 3 ∨ Y = 8) →
      ¬ (((-b + 5 * Y) ^ 2 = 0 ∨ (-b + 5 * Y) ^ 2 = 1) ∧
         (pow121_24 (-b + 6 * Y, 4 * Y) = (0, 0) ∨ pow121_24 (-b + 6 * Y, 4 * Y) = (1, 0))) := by
  decide

private theorem s_mod11 :
    ∀ s : ZMod 11, s ≠ 0 → 8 * s ^ 55 = 3 ∨ 8 * s ^ 55 = 8 := by decide

private def phi31 (rt : ZMod 31) (x : C2) : ZMod 31 :=
  (x.a : ZMod 31) + rt * (x.b : ZMod 31) + rt ^ 2 * (x.c : ZMod 31)

private theorem phi31_mul {rt : ZMod 31} (hrt : rt ^ 3 = 2) (x y : C2) :
    phi31 rt (x * y) = phi31 rt x * phi31 rt y := by
  rw [c2_m]; dsimp only [phi31]; push_cast
  linear_combination -((x.b : ZMod 31) * y.c + x.c * y.b + x.c * y.c * rt) * hrt

private theorem phi31_pow5 {rt : ZMod 31} (hrt : rt ^ 3 = 2) (x : C2) :
    phi31 rt (x ^ 5) = (phi31 rt x) ^ 5 := by
  rw [show x ^ 5 = (x * x) * (x * x) * x by ring, phi31_mul hrt, phi31_mul hrt, phi31_mul hrt]; ring

private theorem zmod31_pow5_6 : ∀ u : ZMod 31, (u ^ 5) ^ 6 = 0 ∨ (u ^ 5) ^ 6 = 1 := by decide

private theorem s_mod31 :
    ∀ s : ZMod 31, s ≠ 0 →
      8 * s ^ 55 = 8 ∨ 8 * s ^ 55 = 9 ∨ 8 * s ^ 55 = 14 ∨
      8 * s ^ 55 = 17 ∨ 8 * s ^ 55 = 22 ∨ 8 * s ^ 55 = 23 := by
  have h5 : ∀ s : ZMod 31, s ≠ 0 →
      8 * (s ^ 5) ^ 5 = 8 ∨ 8 * (s ^ 5) ^ 5 = 9 ∨ 8 * (s ^ 5) ^ 5 = 14 ∨
      8 * (s ^ 5) ^ 5 = 17 ∨ 8 * (s ^ 5) ^ 5 = 22 ∨ 8 * (s ^ 5) ^ 5 = 23 := by decide
  intro s hs
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  have h30 : s ^ 30 = 1 := ZMod.pow_card_sub_one_eq_one hs
  have h55 : s ^ 55 = (s ^ 5) ^ 5 := by
    calc s ^ 55 = s ^ 30 * (s ^ 5) ^ 5 := by ring
      _ = (s ^ 5) ^ 5 := by rw [h30, one_mul]
  rw [h55]; exact h5 s hs

private theorem mod31_kill :
    ∀ b Y : ZMod 31, (Y = 8 ∨ Y = 9 ∨ Y = 14 ∨ Y = 17 ∨ Y = 22 ∨ Y = 23) →
      ¬ ((((-b + 16 * Y) ^ 6 = 0 ∨ (-b + 16 * Y) ^ 6 = 1) ∧
          ((-b + 18 * Y) ^ 6 = 0 ∨ (-b + 18 * Y) ^ 6 = 1)) ∧
         ((-b + 28 * Y) ^ 6 = 0 ∨ (-b + 28 * Y) ^ 6 = 1)) := by decide

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R2.H1 := by
  intro a b s _ _ hab heq
  set Y : ℤ := 8 * (s : ℤ) ^ 55
  have heqZ : (a : ℤ) ^ 5 + (b : ℤ) ^ 3 = 4 * Y ^ 3 := by
    have hN : a ^ 5 + b ^ 3 = 4 * (8 * s ^ 55) ^ 3 := by rw [heq]; ring
    dsimp only [Y]; exact_mod_cast hN
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hab.gcd_eq_one
  obtain ⟨r, β, hr, hγ⟩ := c2_descent_5 hcopZ heqZ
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
      have hd : (25 : ℤ) ∣ 5 * -(b : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (5 * -(b : ℤ)) 25).mp (by push_cast; exact h.1)
      obtain ⟨k, hk⟩ := hd; exact ⟨-k, by omega⟩
    have h5YZ : (5 : ℤ) ∣ Y := by
      have hd : (25 : ℤ) ∣ 5 * Y :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (5 * Y) 25).mp (by push_cast; exact h.2)
      obtain ⟨k, hk⟩ := hd; exact ⟨k, by omega⟩
    have h5aZ : (5 : ℤ) ∣ (a : ℤ) ^ 5 := by
      obtain ⟨kb, hkb⟩ := h5bZ; obtain ⟨kY, hkY⟩ := h5YZ
      exact ⟨4 * 25 * kY ^ 3 - 25 * kb ^ 3, by rw [hkb, hkY] at heqZ; linear_combination heqZ⟩
    have h5b : 5 ∣ b := Int.ofNat_dvd.mp h5bZ
    have h5a : 5 ∣ a := (by decide : Nat.Prime 5).dvd_of_dvd_pow (Int.ofNat_dvd.mp (by exact_mod_cast h5aZ))
    exact (by decide : ¬ 5 ∣ 1) (hab.gcd_eq_one ▸ Nat.dvd_gcd h5a h5b)
  have h25 := mod25_table x0 y0 z0 ⟨r, hr⟩ (by rw [← hred]) (by rw [← hred]; exact hcop25)
  rw [← hred] at h25
  have h5s : 5 ∣ s := by
    by_contra hns
    have hs5 : (5 : ZMod 25) * (s : ZMod 25) ≠ 0 := fun h0 => by
      have hd : (25 : ℤ) ∣ 5 * (s : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (5 * (s : ℤ)) 25).mp (by push_cast; exact h0)
      obtain ⟨k, hk⟩ := hd; exact hns (Int.ofNat_dvd.mp ⟨k, by omega⟩)
    have hY25 : (Y : ZMod 25) = 8 * (s : ZMod 25) ^ 55 := by dsimp only [Y]; push_cast; rfl
    rcases s_mod25 (s : ZMod 25) hs5 with h | h | h | h <;> rw [← hY25] at h
    · exact h25.1.1 h
    · exact h25.1.2.1 h
    · exact h25.1.2.2.1 h
    · exact h25.1.2.2.2 h
  have hY0_25 : (Y : ZMod 25) = 0 := by
    obtain ⟨s', rfl⟩ := h5s
    have hd : (25 : ℤ) ∣ Y := ⟨8 * 5 ^ 53 * (s' : ℤ) ^ 55, by dsimp only [Y]; push_cast; ring⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd Y 25).mpr hd
  have hr0 : r = 0 := h25.2 hY0_25
  rw [hr0, pow_zero, one_mul] at hγ
  have h11s : 11 ∣ s := by
    by_contra hns
    have hs11 : (s : ZMod 11) ≠ 0 := fun h0 => hns ((ZMod.natCast_eq_zero_iff s 11).mp h0)
    have hY11 : (Y : ZMod 11) = 8 * (s : ZMod 11) ^ 55 := by dsimp only [Y]; push_cast; rfl
    have hφ : (-(b : ZMod 11) + 5 * (Y : ZMod 11)) = (phi11 β) ^ 5 := by
      have h1 := congrArg phi11 hγ; rw [phi11_pow5] at h1
      dsimp only [phi11] at h1; push_cast at h1; rw [mul_zero, add_zero] at h1; exact h1
    have hψ : (-(b : ZMod 11) + 6 * (Y : ZMod 11), 4 * (Y : ZMod 11)) = pow121_5 (psi11 β) := by
      have h1 := congrArg psi11 hγ; rw [psi11_pow5] at h1
      dsimp only [psi11] at h1; push_cast at h1; rw [zero_add] at h1; exact h1
    exact mod11_kill (b : ZMod 11) (Y : ZMod 11) (hY11.symm ▸ s_mod11 (s : ZMod 11) hs11)
      ⟨by rw [hφ]; exact zmod11_pow5_2 (phi11 β), by rw [hψ]; exact f121_pow5_24 (psi11 β).1 (psi11 β).2⟩
  have h31s : 31 ∣ s := by
    by_contra hns
    have hs31 : (s : ZMod 31) ≠ 0 := fun h0 => hns ((ZMod.natCast_eq_zero_iff s 31).mp h0)
    have hY31 : (Y : ZMod 31) = 8 * (s : ZMod 31) ^ 55 := by dsimp only [Y]; push_cast; rfl
    have hrt : ∀ (rt : ZMod 31), rt ^ 3 = 2 →
        (-(b : ZMod 31) + rt ^ 2 * (Y : ZMod 31)) ^ 6 = 0 ∨
        (-(b : ZMod 31) + rt ^ 2 * (Y : ZMod 31)) ^ 6 = 1 := fun rt hrt3 => by
      have h1 := congrArg (phi31 rt) hγ; rw [phi31_pow5 hrt3] at h1
      dsimp only [phi31] at h1; push_cast at h1; rw [mul_zero, add_zero] at h1
      rw [h1]; exact zmod31_pow5_6 (phi31 rt β)
    have h4 := hrt 4 (by decide); have h7 := hrt 7 (by decide); have h20 := hrt 20 (by decide)
    rw [show (4 : ZMod 31) ^ 2 = 16 by decide] at h4
    rw [show (7 : ZMod 31) ^ 2 = 18 by decide] at h7
    rw [show (20 : ZMod 31) ^ 2 = 28 by decide] at h20
    exact mod31_kill (b : ZMod 31) (Y : ZMod 31) (hY31.symm ▸ s_mod31 (s : ZMod 31) hs31) ⟨⟨h4, h7⟩, h20⟩
  have h55 : 55 ∣ s := (by decide : Nat.Coprime 5 11).mul_dvd_of_dvd_of_dvd h5s h11s
  exact (by decide : Nat.Coprime 55 31).mul_dvd_of_dvd_of_dvd h55 h31s
