import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

private structure C2 where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

private lemma g0 {x y : C2} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; cases ha; cases hb; cases hc; rfl

private instance : Zero C2 := ⟨⟨0, 0, 0⟩⟩
private instance : One C2 := ⟨⟨1, 0, 0⟩⟩
private instance : Add C2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
private instance : Neg C2 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
private instance : Mul C2 :=
  ⟨fun x y => ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
    x.a * y.b + x.b * y.a + 2 * x.c * y.c,
    x.a * y.c + x.b * y.b + x.c * y.a⟩⟩

private lemma p3 : (0 : C2) = ⟨0, 0, 0⟩ := rfl
private lemma q1 : (1 : C2) = ⟨1, 0, 0⟩ := rfl
private lemma f7 (x y : C2) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩ := rfl
private lemma r5 (x : C2) : -x = ⟨-x.a, -x.b, -x.c⟩ := rfl
private lemma d6 (x y : C2) : x * y =
    ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
     x.a * y.b + x.b * y.a + 2 * x.c * y.c,
     x.a * y.c + x.b * y.b + x.c * y.a⟩ := rfl

private instance : CommRing C2 where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by simp only [f7, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  zero_add := fun ⟨_, _, _⟩ => by simp [p3, f7]
  add_zero := fun ⟨_, _, _⟩ => by simp [p3, f7]
  neg_add_cancel _ := by simp only [p3, f7, r5, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  add_comm _ _ := by simp only [f7, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  left_distrib _ _ _ := by simp only [f7, d6, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  right_distrib _ _ _ := by simp only [f7, d6, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  zero_mul _ := by simp only [p3, d6, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  mul_zero _ := by simp only [p3, d6, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  mul_assoc _ _ _ := by simp only [d6, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  one_mul := fun ⟨_, _, _⟩ => by simp [q1, d6]
  mul_one := fun ⟨_, _, _⟩ => by simp [q1, d6]
  mul_comm _ _ := by simp only [d6, C2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩

private instance : Nontrivial C2 := ⟨⟨0, 1, by decide⟩⟩

private lemma t3 (x y : C2) : x - y = ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩ := by
  rw [sub_eq_add_neg, f7, r5]; exact g0 (by ring) (by ring) (by ring)

private lemma k8 (n : ℤ) : (n : C2) = ⟨n, 0, 0⟩ := by
  refine Int.induction_on n rfl (fun i ih => ?_) (fun i ih => ?_)
  · rw [Int.cast_add, Int.cast_one, ih, f7, q1]; exact g0 rfl (by ring) (by ring)
  · rw [Int.cast_sub, Int.cast_one, ih, t3, q1]; exact g0 rfl (by ring) (by ring)

private def C2.N (x : C2) : ℤ := x.a ^ 3 + 2 * x.b ^ 3 + 4 * x.c ^ 3 - 6 * x.a * x.b * x.c
private def C2.adj (x : C2) : C2 :=
  ⟨x.a ^ 2 - 2 * x.b * x.c, 2 * x.c ^ 2 - x.a * x.b, x.b ^ 2 - x.a * x.c⟩
private def nr (x y z : ℝ) : ℝ := x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z

private lemma g7 (x y : C2) : (x * y).N = x.N * y.N := by simp only [C2.N, d6]; ring
private lemma q5 (x : C2) (n : ℕ) : (x ^ n).N = x.N ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ, g7, ih, pow_succ]
private lemma t6 (x : C2) : x.adj.N = x.N ^ 2 := by simp only [C2.N, C2.adj]; ring
private lemma s4 (x : C2) : x * x.adj = (x.N : C2) := by
  rw [k8, d6]; exact g0 (by simp only [C2.N, C2.adj]; ring) (by simp only [C2.adj]; ring) (by simp only [C2.adj]; ring)

private lemma u3 (x : C2) : x.N = 0 ↔ x = 0 := by
  have st : ∀ p q r : ℤ, p ^ 3 + 2 * q ^ 3 + 4 * r ^ 3 - 6 * p * q * r = 0 →
      ∃ p', p = 2 * p' ∧ q ^ 3 + 2 * r ^ 3 + 4 * p' ^ 3 - 6 * q * r * p' = 0 := fun p q r h0 => by
    have h2p : (2 : ℤ) ∣ p := Int.prime_two.dvd_of_dvd_pow (n := 3)
      (⟨-(q ^ 3 + 2 * r ^ 3 - 3 * p * q * r), by linear_combination h0⟩ : (2 : ℤ) ∣ p ^ 3)
    obtain ⟨p', rfl⟩ := h2p
    refine ⟨p', rfl, ?_⟩
    have : 2 * (q ^ 3 + 2 * r ^ 3 + 4 * p' ^ 3 - 6 * q * r * p') = 0 := by linear_combination h0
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
  exact ⟨fun h => by obtain ⟨ha, hb, hc⟩ := aux _ x.a x.b x.c rfl h; exact g0 ha hb hc, by rintro rfl; rfl⟩

private lemma u1 {x y z : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2) :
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
            (x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z) = 3 * (x + 1 / 2) ^ 2 + 1 / 4 - 6 * y * z := by ring
        linarith [hN, hid, h6yz, sq_nonneg (x + 1 / 2)]
      · have hx3 : x ^ 3 < 0 := by rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hxn.ne) hxn
        have h89 : 6 * x * y * z < -1 / 4 := by linarith [hN, hx3, h8y, h8z]
        have h30 : 1 / 2 < 6 * y * z := by
          have h1 := mul_le_mul_of_nonneg_right (show -x ≤ 1 / 2 by linarith) (show 0 ≤ 6 * y * z by nlinarith)
          have h2 : (-x) * (6 * y * z) = -(6 * x * y * z) := by ring
          linarith
        have hq : x ^ 2 + x + 1 - 6 * y * z < 1 / 2 := by
          have hx1 : x * (x + 1) < 0 := mul_neg_of_neg_of_pos hxn (by linarith)
          linarith [h30, show x ^ 2 + x = x * (x + 1) by ring]
        have hf : (2 * x + 1) * (x ^ 2 + x + 1 - 6 * y * z) < 1 / 2 := by
          by_cases hqn : x ^ 2 + x + 1 - 6 * y * z ≤ 0
          · linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * x + 1 by linarith) hqn]
          · have := mul_le_mul_of_nonneg_right (show 2 * x + 1 ≤ 1 by linarith) (show 0 ≤ x ^ 2 + x + 1 - 6 * y * z by linarith)
            linarith
        have hid : ((x + 1) ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * (x + 1) * y * z) +
            (x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z) =
            (2 * x + 1) * (x ^ 2 + x + 1 - 6 * y * z) + 4 * y ^ 3 + 8 * z ^ 3 := by ring
        linarith [hN, hid, hf, h8y, h8z]
    · have hyn : y < 0 := by nlinarith
      have h11 : -(6 * y * z) ≤ 3 / 2 := by nlinarith
      have hy3 : y ^ 3 < 0 := by rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hyn.ne) hyn
      have hx14 : 1 / 4 < x := by
        have h1 : 3 / 8 < -(6 * x * y * z) := by linarith [hN, h8x, hy3, h8z]
        have h2 := mul_le_mul_of_nonneg_left h11 hxp.le
        have h3 : x * -(6 * y * z) = -(6 * x * y * z) := by ring
        linarith
      refine ⟨-1, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> dsimp only [nr] <;> push_cast
      · have hid : (x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * x * y * z) -
            ((x + -1) ^ 3 + 2 * y ^ 3 + 4 * z ^ 3 - 6 * (x + -1) * y * z) =
            1 / 4 + 3 * (1 / 2 - x) ^ 2 - 6 * y * z := by ring
        have hsq : (1 / 2 - x) ^ 2 < 1 / 16 := by nlinarith [hx14, hx.2]
        linarith [hN, hid, hsq, h11]
      · have hx1n : x + -1 < 0 := by linarith
        have hx13 : (x + -1) ^ 3 < 0 := by rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx1n.ne) hx1n
        have h70 : 0 < 6 * (x + -1) * y * z := by
          have : 0 < (x + -1) * y := mul_pos_of_neg_of_neg hx1n hyn
          nlinarith [mul_pos this hzp]
        linarith [hx13, hy3, h8z, h70]
  by_cases h1 : 1 ≤ nr x y z
  · exact half hx hy hz h1
  · by_cases h2 : nr x y z ≤ -1
    · have h59 : 1 ≤ nr (-x) (-y) (-z) := by
        have : nr (-x) (-y) (-z) = -nr x y z := by dsimp [nr]; ring
        linarith
      obtain ⟨d, hd⟩ := half (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]) h59
      refine ⟨-d, ?_⟩
      have hsym : nr (x + (-d : ℤ)) y z = -nr (-x + d) (-y) (-z) := by dsimp [nr]; push_cast; ring
      rwa [hsym, abs_neg]
    · exact ⟨0, by push_cast; rw [add_zero]; exact abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma t4 (x y : C2) (hy : y ≠ 0) :
    ∃ q : C2, (x - y * q).N.natAbs < y.N.natAbs := by
  set m := y.N.natAbs
  have hmp : 0 < m := Int.natAbs_pos.mpr (mt (u3 y).mp hy)
  let s : ℤ := if 0 < y.N then 1 else -1
  have hsy : y.N * s = m := by dsimp [s, m]; rcases Int.natAbs_eq y.N with h | h <;> split_ifs <;> omega
  let e := x * y.adj
  let A := e.a - m * e.a.bdiv m; let B := e.b - m * e.b.bdiv m; let C := e.c - m * e.c.bdiv m
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmp
  have hb : ∀ t : ℤ, |((t - m * t.bdiv m : ℤ) : ℝ) / m| ≤ 1 / 2 := fun t => by
    rw [← Int.bmod_eq_self_sub_mul_bdiv, abs_le, le_div_iff₀ hmR, div_le_iff₀ hmR]
    have h1 : -(m : ℤ) ≤ 2 * t.bmod m ∧ 2 * t.bmod m ≤ m := by
      have := Int.le_bmod (x := t) hmp; have := Int.bmod_le (x := t) hmp; omega
    exact ⟨by linarith [show -(m : ℝ) ≤ 2 * (t.bmod m : ℝ) by exact_mod_cast h1.1],
      by linarith [show 2 * (t.bmod m : ℝ) ≤ m by exact_mod_cast h1.2]⟩
  obtain ⟨d, hd⟩ := u1 (hb e.a) (hb e.b) (hb e.c)
  let q : C2 := ⟨s * e.a.bdiv m - s * d, s * e.b.bdiv m, s * e.c.bdiv m⟩
  refine ⟨q, ?_⟩
  have hmul : (x - y * q) * y.adj = ⟨A + d * m, B, C⟩ := by
    have h1 : (x - y * q) * y.adj = e - (y.N : C2) * q := by dsimp [e]; rw [← s4]; ring
    rw [h1, t3, k8, d6]; dsimp [q, A, B, C]
    exact g0 (by linear_combination (d - e.a.bdiv m) * hsy)
      (by linear_combination -e.b.bdiv m * hsy) (by linear_combination -e.c.bdiv m * hsy)
  have hsc : ((C2.N ⟨A + d * m, B, C⟩ : ℤ) : ℝ) = (m : ℝ) ^ 3 * nr ((A : ℝ) / m + d) ((B : ℝ) / m) ((C : ℝ) / m) := by
    dsimp [C2.N, nr]; push_cast; field_simp [hmR.ne']
  have hlt : (C2.N ⟨A + d * m, B, C⟩).natAbs < m ^ 3 := by
    have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
    rw [abs_lt] at hd
    have h1 : -(((m ^ 3 : ℕ) : ℤ)) < C2.N ⟨A + d * m, B, C⟩ :=
      (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith [hsc, hd.1, hm3])
    have h2 : C2.N ⟨A + d * m, B, C⟩ < ((m ^ 3 : ℕ) : ℤ) :=
      (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith [hsc, hd.2, hm3])
    omega
  have hn : (x - y * q).N.natAbs * m ^ 2 = (C2.N ⟨A + d * m, B, C⟩).natAbs := by
    have := congrArg (fun z : C2 => z.N.natAbs) hmul
    rw [g7, t6, Int.natAbs_mul, Int.natAbs_pow] at this; exact this
  rw [show m ^ 3 = m * m ^ 2 by ring, ← hn] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

private noncomputable instance : EuclideanDomain C2 := by
  let q (x y : C2) : C2 := if h : y = 0 then 0 else (t4 x y h).choose
  exact {
    quotient := q, quotient_zero := fun _ => dif_pos rfl
    remainder := fun x y => x - y * q x y, quotient_mul_add_remainder_eq := fun _ _ => by ring
    r := fun x y => x.N.natAbs < y.N.natAbs, r_wellFounded := (measure fun x : C2 => x.N.natAbs).wf
    remainder_lt := fun x y hy => by simp only [q, dif_neg hy]; exact (t4 x y hy).choose_spec
    mul_left_not_lt := fun x y hy => by
      rw [g7, Int.natAbs_mul]
      exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left x.N.natAbs (Int.natAbs_pos.mpr (mt (u3 y).mp hy)))
  }

private def eps : C2 := ⟨-1, 1, 0⟩
private def j7 : C2 := ⟨1, 1, 1⟩
private lemma s8 : eps * j7 = 1 := g0 (by decide) (by decide) (by decide)

private lemma k9 {R : Type*} [CommRing R] (φ : R →+* ℝ) (e eI : R)
    (heI : e * eI = 1) (h2 : (2 : ℝ) < φ e) (P : R → Prop) (hPe : P e) (hPeI : P eI)
    (hPm : ∀ a b, P a → P b → P (a * b)) (hbox : ∀ w, P w → 1 ≤ φ w → φ w < φ e → w = 1)
    (x : R) (hx : P x) (hpos : 0 < φ x) : ∃ n m : ℕ, x = e ^ m * eI ^ n := by
  have hpg : ∀ k : ℕ, 1 + (k : ℝ) ≤ (φ e) ^ k := fun k => by
    induction k with | zero => norm_num | succ j ih => rw [pow_succ]; push_cast; nlinarith
  have hsh : ∀ k : ℕ, ∀ y : R, P y → 1 ≤ φ y → φ y < (φ e) ^ k → ∃ m : ℕ, y = e ^ m := by
    intro k; induction k with
    | zero => intro y _ h1 h2; norm_num at h2; linarith
    | succ k ih =>
      intro y hy h1 h2
      by_cases hlt : φ y < φ e
      · exact ⟨0, by rw [pow_zero]; exact hbox y hy h1 hlt⟩
      · have hee : φ e * φ eI = 1 := by rw [← map_mul, heI, map_one]
        have hye : φ (y * eI) * φ e = φ y := by rw [map_mul, mul_assoc, mul_comm (φ eI), hee, mul_one]
        obtain ⟨m, hm⟩ := ih (y * eI) (hPm y eI hy hPeI) (by nlinarith) (by rw [pow_succ] at h2; nlinarith)
        exact ⟨m + 1, by calc y = (y * eI) * e := by rw [mul_assoc, mul_comm eI, heI, mul_one]
          _ = e ^ (m + 1) := by rw [hm, pow_succ]⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / φ x)
  have h1y : 1 ≤ φ (x * e ^ n) := by
    rw [map_mul, map_pow]
    have := mul_lt_mul_of_pos_left (by linarith [hpg n] : 1 / φ x < (φ e) ^ n) hpos
    rw [mul_one_div_cancel hpos.ne'] at this; exact this.le
  obtain ⟨N, hN⟩ := exists_nat_gt (φ (x * e ^ n))
  have hPn : ∀ j : ℕ, P (e ^ j) := fun j => by
    induction j with
    | zero => rw [pow_zero]; have h := hPm e eI hPe hPeI; rwa [heI] at h
    | succ j ih => rw [pow_succ]; exact hPm _ _ ih hPe
  obtain ⟨m, hm⟩ := hsh N (x * e ^ n) (hPm x _ hx (hPn n)) h1y (by linarith [hpg N])
  exact ⟨n, m, by calc x = (x * e ^ n) * eI ^ n := by rw [mul_assoc, ← mul_pow, heI, one_pow, mul_one]
    _ = e ^ m * eI ^ n := by rw [hm]⟩

private lemma j3 {σv Qv : ℝ} (h53 : 1 ≤ σv) (h54 : σv < 4) (hQv : Qv ≤ 1)
    {k : ℤ} {s p q : ℝ} (hs : 1 ≤ s) (hs1 : (k : ℝ) * s + p + q = σv)
    (hq1 : (k : ℝ) ^ 2 * s ^ 2 + p ^ 2 + q ^ 2 - k * s * p - k * s * q - p * q = Qv) :
    k = 0 ∨ k = 1 := by
  have hsq : (3 * (k : ℝ) * s - σv) ^ 2 ≤ 4 := by
    have h4 : (3 * (k : ℝ) * s - (k * s + p + q)) ^ 2 + 3 * (p - q) ^ 2 =
        4 * ((k : ℝ) ^ 2 * s ^ 2 + p ^ 2 + q ^ 2 - k * s * p - k * s * q - p * q) := by ring
    rw [hs1, hq1] at h4; nlinarith [sq_nonneg (p - q)]
  have hbd : -2 ≤ 3 * (k : ℝ) * s - σv ∧ 3 * (k : ℝ) * s - σv ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have h1 : (-1 : ℤ) < k := (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith [hbd.1, h53, hs])
  have h2 : k < 2 := (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith [hbd.2, h54, hs])
  omega

private lemma n8 (n : ℕ) (hn0 : 0 < n) (u : C2) (hu : u.N = 1 ∨ u.N = -1) :
    ∃ (s : ℤ) (r : Fin n) (v : C2), (s = 1 ∨ s = -1) ∧ u = (s : C2) * eps ^ r.val * v ^ n := by
  let t : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have ht0 : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht3 : t ^ 3 = 2 := by dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hF : (5 : ℝ) / 4 < t := by by_contra h; linarith [ht3, pow_le_pow_left₀ ht0.le (by linarith : t ≤ 5 / 4) 3]
  have hG : t < (13 : ℝ) / 10 := by by_contra h; linarith [ht3, pow_le_pow_left₀ (by norm_num) (by linarith : (13 : ℝ) / 10 ≤ t) 3]
  let σ : C2 →+* ℝ := {
    toFun := fun x => (x.a : ℝ) + x.b * t + x.c * t ^ 2
    map_one' := by simp [q1]
    map_zero' := by simp [p3]
    map_add' := fun x y => by simp only [f7]; push_cast; ring
    map_mul' := fun x y => by
      simp only [d6]; push_cast
      linear_combination -((x.b : ℝ) * y.c + x.c * y.b + x.c * y.c * t) * ht3
  }
  let Q (x : C2) : ℝ :=
    (x.a : ℝ) ^ 2 + x.b ^ 2 * t ^ 2 + x.c ^ 2 * t ^ 4 - x.a * x.b * t - x.a * x.c * t ^ 2 - x.b * x.c * t ^ 3
  have hσQ : ∀ x : C2, σ x * Q x = (x.N : ℝ) := fun x => by
    dsimp [σ, Q, C2.N]; push_cast
    linear_combination ((x.b : ℝ) ^ 3 + x.c ^ 3 * (t ^ 3 + 2) - 3 * x.a * x.b * x.c) * ht3
  have h37 : ∀ x : C2, 0 ≤ Q x := fun x => by
    have h4 : 4 * Q x = (3 * (x.a : ℝ) - σ x) ^ 2 + 3 * (x.b * t - x.c * t ^ 2) ^ 2 := by dsimp [σ, Q]; ring
    nlinarith [sq_nonneg (3 * (x.a : ℝ) - σ x), sq_nonneg (x.b * t - x.c * t ^ 2)]
  have hbox : ∀ w : C2, (w.N = 1 ∨ w.N = -1) → 1 ≤ σ w → σ w < σ j7 → w = 1 := fun w hw hlo hhi => by
    have hN1 : w.N = 1 := hw.resolve_right fun h1 => by have := hσQ w; have := h37 w; rw [h1] at *; push_cast at *; nlinarith
    have hQ1 : Q w ≤ 1 := by have := hσQ w; rw [hN1] at this; push_cast at this; nlinarith [h37 w]
    have hσu : σ w < 4 := hhi.trans (by dsimp [σ, j7]; push_cast; nlinarith)
    have ha01 := j3 hlo hσu hQ1 (k := w.a) (s := 1) (p := w.b * t) (q := w.c * t ^ 2) le_rfl (by dsimp [σ]; ring) (by dsimp [Q]; ring)
    have hb01 := j3 hlo hσu hQ1 (k := w.b) (s := t) (p := w.a) (q := w.c * t ^ 2) (by linarith) (by dsimp [σ]; ring) (by dsimp [Q]; ring)
    have hc01 := j3 hlo hσu hQ1 (k := w.c) (s := t ^ 2) (p := w.a) (q := w.b * t) (by nlinarith) (by dsimp [σ]; ring) (by dsimp [Q]; ring)
    rcases ha01 with ha | ha <;> rcases hb01 with hb | hb <;> rcases hc01 with hc | hc <;>
      try (exfalso; dsimp [C2.N] at hN1; rw [ha, hb, hc] at hN1; omega)
    · exact g0 ha hb hc
    · exfalso; have : w = j7 := g0 ha hb hc; rw [this] at hhi; linarith
  have hpos : ∀ w : C2, (w.N = 1 ∨ w.N = -1) → 0 < σ w → ∃ (r : Fin n) (v : C2), w = eps ^ r.val * v ^ n := fun w hw h0 => by
    have hPm : ∀ a b : C2, (a.N = 1 ∨ a.N = -1) → (b.N = 1 ∨ b.N = -1) → (a * b).N = 1 ∨ (a * b).N = -1 := fun a b ha hb => by
      rw [g7]; rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rw [h1, h2] <;> decide
    obtain ⟨a, b, hab⟩ := k9 σ j7 eps (by rw [mul_comm]; exact s8)
      (by dsimp [σ, j7]; push_cast; nlinarith) (fun z => z.N = 1 ∨ z.N = -1) (Or.inl (by decide))
      (Or.inl (by decide)) hPm hbox w hw h0
    have he1 : j7 = eps ^ (n - 1) * j7 ^ n := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_rhs => rhs; rw [hn1, pow_succ]
      rw [← mul_assoc, ← mul_pow, s8, one_pow, one_mul]
    let N := a + (n - 1) * b
    refine ⟨⟨N % n, Nat.mod_lt _ hn0⟩, eps ^ (N / n) * j7 ^ b, ?_⟩
    have hpow : j7 ^ b * eps ^ a = eps ^ N * (j7 ^ b) ^ n := by
      calc j7 ^ b * eps ^ a = (eps ^ (n - 1) * j7 ^ n) ^ b * eps ^ a := by rw [← he1]
        _ = eps ^ ((n - 1) * b) * (j7 ^ b) ^ n * eps ^ a := by
          rw [mul_pow, ← pow_mul, show (j7 ^ n) ^ b = (j7 ^ b) ^ n by rw [← pow_mul, mul_comm, pow_mul]]
        _ = eps ^ N * (j7 ^ b) ^ n := by rw [mul_right_comm, ← pow_add, add_comm ((n - 1) * b) a]
    rw [hab, hpow, mul_pow, ← mul_assoc]; congr 1
    rw [← pow_mul, ← pow_add, show N % n + N / n * n = N by rw [mul_comm, Nat.mod_add_div]]
  have hσ_ne : σ u ≠ 0 := fun h0 => by
    have := hσQ u; rw [h0, zero_mul] at this; rcases hu with h1 | h1 <;> rw [h1] at this <;> norm_num at this
  rcases lt_or_gt_of_ne hσ_ne with hneg | hgt
  · have hNu : (-u).N = 1 ∨ (-u).N = -1 := by
      have : (-u).N = -u.N := by simp only [C2.N, r5]; ring
      rw [this]; rcases hu with h1 | h1 <;> [right; left] <;> omega
    obtain ⟨r, v, hv⟩ := hpos (-u) hNu (by rw [map_neg]; linarith)
    exact ⟨-1, r, v, Or.inr rfl, by rw [show u = -(-u) by ring, hv, Int.cast_neg, Int.cast_one]; ring⟩
  · obtain ⟨r, v, hv⟩ := hpos u hu hgt
    exact ⟨1, r, v, Or.inl rfl, by rw [Int.cast_one, one_mul]; exact hv⟩

private lemma g8 {R : Type*} [EuclideanDomain R] [DecidableEq R] {n : ℕ} (N : R → ℤ)
    (hN1 : N 1 = 1) (hNm : ∀ x y, N (x * y) = N x * N y) {γ ad c1 c2 : R} {b M : ℤ}
    (hf : γ * ad = (b : R) ^ n) (hbez : c1 * γ + c2 * ad = (M : R)) (hcop : IsCoprime b M) :
    ∃ (w u : R), (N u = 1 ∨ N u = -1) ∧ w ^ n * u = γ := by
  obtain ⟨s0, t0, hst⟩ := hcop.pow_left (m := n)
  have h67 : IsCoprime γ ad :=
    ⟨(s0 : R) * ad + (t0 : R) * c1, (t0 : R) * c2, by
      have h1 : (s0 : R) * (b : R) ^ n + (t0 : R) * (M : R) = 1 := by
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one] using congrArg (Int.cast (R := R)) hst
      rw [← hf, ← hbez] at h1; linear_combination h1⟩
  let _ := IsBezout.toGCDDomain R
  obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr h67.isRelPrime) hf
  have hun : N u.val = 1 ∨ N u.val = -1 := by
    have hm : N (u.val * u.inv) = 1 := by rw [u.val_inv, hN1]
    rw [hNm] at hm
    have h1 : (N u.val).natAbs = 1 :=
      Nat.eq_one_of_dvd_one ⟨_, (by simpa [Int.natAbs_mul] using congrArg Int.natAbs hm : _ = 1).symm⟩
    rcases Int.natAbs_eq (N u.val) with h | h <;> [left; right] <;> omega
  exact ⟨w, u.val, hun, hu⟩

private lemma n4 (n : ℕ) (hn0 : 0 < n) (γ ad c1 c2 : C2) (b M : ℤ)
    (hf : γ * ad = (b : C2) ^ n) (hbez : c1 * γ + c2 * ad = (M : C2))
    (hcop : IsCoprime b M) :
    ∃ (s : ℤ) (r : Fin n) (x : C2), (s = 1 ∨ s = -1) ∧ γ = (s : C2) * eps ^ r.val * x ^ n := by
  obtain ⟨w, u, hun, hu⟩ := g8 C2.N rfl g7 hf hbez hcop
  obtain ⟨s, r, v, hs, hv⟩ := n8 n hn0 u hun
  exact ⟨s, r, w * v, hs, by rw [← hu, hv, mul_pow]; ring⟩

private lemma k7 (γ ad c1 c2 : C2) (b M : ℤ)
    (hf : γ * ad = (b : C2) ^ 23) (hbez : c1 * γ + c2 * ad = (M : C2))
    (hcop : IsCoprime b M) : ∃ (r : Fin 23) (x : C2), γ = eps ^ r.val * x ^ 23 := by
  obtain ⟨s, r, x, hs, hx⟩ := n4 23 (by decide) γ ad c1 c2 b M hf hbez hcop
  rcases hs with rfl | rfl
  · exact ⟨r, x, by simpa using hx⟩
  · exact ⟨r, -x, by rw [hx, Int.cast_neg, Int.cast_one, (show Odd 23 from ⟨11, rfl⟩).neg_pow]; ring⟩

private lemma k6 (γ ad c1 c2 : C2) (b M : ℤ) (hb : b ≠ 0)
    (hf : γ * ad = (b : C2) ^ 2) (hbez : c1 * γ + c2 * ad = (M : C2))
    (hcop : IsCoprime b M) (hN : γ.N = b ^ 2) :
    ∃ (r : Fin 2) (x : C2), γ = eps ^ r.val * x ^ 2 := by
  obtain ⟨s, r, x, hs, hx⟩ := n4 2 (by decide) γ ad c1 c2 b M hf hbez hcop
  rcases hs with rfl | rfl
  · exact ⟨r, x, by simpa using hx⟩
  · exfalso
    have hNx : γ.N = -(x.N ^ 2) := by
      have h1 := congrArg C2.N hx
      rw [g7, g7, q5, q5,
        show ((-1 : ℤ) : C2).N = -1 by rw [k8]; decide,
        show eps.N = 1 by decide, one_pow] at h1
      linarith
    have hb2 : 0 < b ^ 2 := by positivity
    nlinarith [sq_nonneg x.N]

private lemma m6 {a b : ℤ} {k n : ℕ} (hk : k = 3 * (k / 3) + 1)
    (h2b : ¬ (2 : ℤ) ∣ b) (h3b : ¬ (3 : ℤ) ∣ b) (heq : a ^ 3 + b ^ n = (2 : ℤ) ^ k) :
    let z : ℤ := (2 : ℤ) ^ (k / 3)
    (⟨-a, z, 0⟩ : C2) * ⟨a ^ 2, a * z, z ^ 2⟩ = (b : C2) ^ n ∧
    (⟨-a ^ 2, 0, z ^ 2⟩ : C2) * ⟨-a, z, 0⟩ + ⟨-a, 2 * z, 0⟩ * ⟨a ^ 2, a * z, z ^ 2⟩ = ((6 * z ^ 3 : ℤ) : C2) ∧
    IsCoprime b (6 * z ^ 3) ∧ (⟨-a, z, 0⟩ : C2).N = b ^ n := by
  intro z
  have hpow : (2 : ℤ) ^ k = 2 * z ^ 3 := by
    dsimp [z]; conv_lhs => rw [hk, pow_add, mul_comm 3, pow_mul]
    ring
  have hcb2 : IsCoprime b 2 := (Int.prime_two.coprime_iff_not_dvd.mpr h2b).symm
  have hcb3 : IsCoprime b 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3b).symm
  have hc6 : IsCoprime b 6 := by rw [show (6 : ℤ) = 2 * 3 by decide]; exact hcb2.mul_right hcb3
  refine ⟨?_, ?_, hc6.mul_right (hcb2.pow_right.pow_right), by dsimp [C2.N]; linarith [hpow]⟩
  · rw [← Int.cast_pow, k8, d6]; exact g0 (by linarith [hpow]) (by ring) (by ring)
  · rw [k8, f7, d6, d6]; exact g0 (by ring) (by ring) (by ring)

private lemma m5 {a b : ℤ} {k n : ℕ} (hk : k = 3 * (k / 3) + 2)
    (h2b : ¬ (2 : ℤ) ∣ b) (h3b : ¬ (3 : ℤ) ∣ b) (heq : a ^ 3 + b ^ n = (2 : ℤ) ^ k) :
    let z : ℤ := (2 : ℤ) ^ (k / 3)
    (⟨-a, 0, z⟩ : C2) * ⟨a ^ 2, 2 * z ^ 2, a * z⟩ = (b : C2) ^ n ∧
    (⟨2 * a ^ 2, 8 * z ^ 2, 3 * a * z⟩ : C2) * ⟨-a, 0, z⟩ + ⟨2 * a, 0, -z⟩ * ⟨a ^ 2, 2 * z ^ 2, a * z⟩ =
      ((12 * z ^ 3 : ℤ) : C2) ∧
    IsCoprime b (12 * z ^ 3) ∧ (⟨-a, 0, z⟩ : C2).N = b ^ n := by
  intro z
  have hpow : (2 : ℤ) ^ k = 4 * z ^ 3 := by
    dsimp [z]; conv_lhs => rw [hk, pow_add, mul_comm 3, pow_mul]
    ring
  have hcb2 : IsCoprime b 2 := (Int.prime_two.coprime_iff_not_dvd.mpr h2b).symm
  have hcb3 : IsCoprime b 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3b).symm
  have hc12 : IsCoprime b 12 := by rw [show (12 : ℤ) = 2 * 2 * 3 by decide]; exact (hcb2.mul_right hcb2).mul_right hcb3
  refine ⟨?_, ?_, hc12.mul_right (hcb2.pow_right.pow_right), by dsimp [C2.N]; linarith [hpow]⟩
  · rw [← Int.cast_pow, k8, d6]; exact g0 (by linarith [hpow]) (by ring) (by ring)
  · rw [k8, f7, d6, d6]; exact g0 (by ring) (by ring) (by ring)

-- ============================================================================
-- Part 1: IsCoprime a b → a^3 + b^23 = 2^k → 3 ∣ k ∨ 23 ∣ k ∨ k % 69 = 1
-- ============================================================================

private instance : Fact (Nat.Prime 47) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 277) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 691) := ⟨by norm_num⟩

private def d4 {p : ℕ} (r : ZMod p) (hr : r ^ 3 = 2) : C2 →+* ZMod p where
  toFun x := (x.a : ZMod p) + (x.b : ZMod p) * r + (x.c : ZMod p) * r ^ 2
  map_one' := by simp [q1]
  map_zero' := by simp [p3]
  map_add' x y := by simp only [f7]; push_cast; ring
  map_mul' x y := by
    simp only [d6]; push_cast
    linear_combination -((x.b : ZMod p) * y.c + x.c * y.b + x.c * y.c * r) * hr

private lemma g2 {p : ℕ} (r : ZMod p) (hr : r ^ 3 = 2) (x : C2) :
    d4 r hr x = (x.a : ZMod p) + (x.b : ZMod p) * r + (x.c : ZMod p) * r ^ 2 := rfl

private structure F2 where
  a : ZMod 47
  b : ZMod 47
  deriving DecidableEq

private lemma f6 {x y : F2} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl

private instance : Zero F2 := ⟨⟨0, 0⟩⟩
private instance : One F2 := ⟨⟨1, 0⟩⟩
private instance : Add F2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Neg F2 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
private instance : Mul F2 :=
  ⟨fun x y => ⟨x.a * y.a + 29 * x.b * y.b, x.a * y.b + x.b * y.a + 26 * x.b * y.b⟩⟩

private lemma m2 : (0 : F2) = ⟨0, 0⟩ := rfl
private lemma q2 : (1 : F2) = ⟨1, 0⟩ := rfl
private lemma f3 (x y : F2) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
private lemma t9 (x : F2) : -x = ⟨-x.a, -x.b⟩ := rfl
private lemma d8 (x y : F2) : x * y =
    ⟨x.a * y.a + 29 * x.b * y.b, x.a * y.b + x.b * y.a + 26 * x.b * y.b⟩ := rfl

private instance : CommRing F2 where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by simp only [f3, F2.mk.injEq]; exact ⟨by ring, by ring⟩
  zero_add := fun ⟨_, _⟩ => by simp [m2, f3]
  add_zero := fun ⟨_, _⟩ => by simp [m2, f3]
  neg_add_cancel _ := by simp only [m2, f3, t9, F2.mk.injEq]; exact ⟨by ring, by ring⟩
  add_comm _ _ := by simp only [f3, F2.mk.injEq]; exact ⟨by ring, by ring⟩
  left_distrib _ _ _ := by simp only [f3, d8, F2.mk.injEq]; exact ⟨by ring, by ring⟩
  right_distrib _ _ _ := by simp only [f3, d8, F2.mk.injEq]; exact ⟨by ring, by ring⟩
  zero_mul _ := by simp only [m2, d8, F2.mk.injEq]; exact ⟨by ring, by ring⟩
  mul_zero _ := by simp only [m2, d8, F2.mk.injEq]; exact ⟨by ring, by ring⟩
  mul_assoc _ _ _ := by simp only [d8, F2.mk.injEq]; exact ⟨by ring, by ring⟩
  one_mul := fun ⟨_, _⟩ => by simp [q2, d8]
  mul_one := fun ⟨_, _⟩ => by simp [q2, d8]
  mul_comm _ _ := by simp only [d8, F2.mk.injEq]; exact ⟨by ring, by ring⟩

private lemma r4 (n : ℕ) : (n : F2) = ⟨(n : ZMod 47), 0⟩ := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.cast_succ, ih, f3, q2]; exact f6 (by rw [Nat.cast_succ]) (by ring)

private instance : CharP F2 47 := ⟨fun n => by
  rw [r4, ← ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => congrArg F2.a h, fun h => f6 h rfl⟩⟩

private lemma l0 (z : ZMod 47) (n : ℕ) : (⟨z, 0⟩ : F2) ^ n = ⟨z ^ n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, d8, pow_succ]; exact f6 (by ring) (by ring)

private lemma r3 (x : F2) : (x ^ 23) ^ 96 = 0 ∨ (x ^ 23) ^ 96 = 1 := by
  have hx : x = ⟨x.a, 0⟩ + ⟨x.b, 0⟩ * ⟨0, 1⟩ := f6 (by simp [f3, d8]) (by simp [f3, d8])
  have hT47 : (⟨0, 1⟩ : F2) ^ 47 = ⟨26, 46⟩ := by
    let T : F2 := ⟨0, 1⟩
    have h2 : T ^ 2 = ⟨29, 26⟩ := by decide
    have h4 : T ^ 4 = ⟨0, 2⟩ := by rw [show T ^ 4 = T ^ 2 * T ^ 2 by ring, h2]; decide
    have h8 : T ^ 8 = ⟨22, 10⟩ := by rw [show T ^ 8 = T ^ 4 * T ^ 4 by ring, h4]; decide
    have h16 : T ^ 16 = ⟨0, 32⟩ := by rw [show T ^ 16 = T ^ 8 * T ^ 8 by ring, h8]; decide
    have h32 : T ^ 32 = ⟨39, 22⟩ := by rw [show T ^ 32 = T ^ 16 * T ^ 16 by ring, h16]; decide
    rw [show T ^ 47 = T * (T ^ 2 * (T ^ 4 * (T ^ 8 * T ^ 32))) by ring, h2, h4, h8, h32]; decide
  have hx47 : x ^ 47 = ⟨x.a + 26 * x.b, -x.b⟩ := by
    conv_lhs => rw [hx]
    rw [add_pow_char, mul_pow, l0, l0, ZMod.pow_card, ZMod.pow_card, hT47, f3, d8,
      show (46 : ZMod 47) = -1 by decide]
    exact f6 (by ring) (by ring)
  have hx48 : x ^ 48 = ⟨x.a ^ 2 + 26 * x.a * x.b - 29 * x.b ^ 2, 0⟩ := by
    rw [show (48 : ℕ) = 1 + 47 by decide, pow_add, pow_one, hx47, d8]; exact f6 (by ring) (by ring)
  rw [show (x ^ 23) ^ 96 = (x ^ 48) ^ 46 by rw [← pow_mul, ← pow_mul], hx48, l0]
  set z : ZMod 47 := x.a ^ 2 + 26 * x.a * x.b - 29 * x.b ^ 2
  by_cases hz : z = 0
  · left; exact f6 (by simp [hz, m2]) rfl
  · right; exact f6 (ZMod.pow_card_sub_one_eq_one hz) rfl

private def f0 : C2 →+* F2 where
  toFun x := ⟨(x.a : ZMod 47) + 29 * (x.c : ZMod 47), (x.b : ZMod 47) + 26 * (x.c : ZMod 47)⟩
  map_one' := f6 (by simp [q1, q2]) (by simp [q1, q2])
  map_zero' := f6 (by simp [p3, m2]) (by simp [p3, m2])
  map_add' x y := f6 (by simp only [f7, f3]; push_cast; ring) (by simp only [f7, f3]; push_cast; ring)
  map_mul' x y := by
    have h47 : (47 : ZMod 47) = 0 := by decide
    refine f6 ?_ ?_
    · simp only [d6, d8]; push_cast
      linear_combination -(16 * (x.b : ZMod 47) * y.c + 16 * x.c * y.b + 435 * x.c * y.c) * h47
    · simp only [d6, d8]; push_cast
      linear_combination -(15 * (x.b : ZMod 47) * y.c + 15 * x.c * y.b + 406 * x.c * y.c) * h47

private lemma q4 (x : C2) : (f0 x).a = (x.a : ZMod 47) + 29 * (x.c : ZMod 47) := rfl
private lemma q3 (x : C2) : (f0 x).b = (x.b : ZMod 47) + 26 * (x.c : ZMod 47) := rfl

private def g6 (m a : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n + 1 => (g6 m a n * a) % m

private lemma d7 {p : ℕ} [NeZero p] (a n : ℕ) :
    ((g6 p a n : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n with
  | zero => rw [g6, ZMod.natCast_mod, Nat.cast_one, pow_zero]
  | succ k ih => rw [g6, ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ]

private lemma t5 {p : ℕ} [NeZero p] (a n : ℕ) : ((a : ZMod p) ^ n).val = g6 p a n := by
  rw [← d7, ZMod.val_natCast, Nat.mod_eq_of_lt (by cases n <;> exact Nat.mod_lt _ (NeZero.pos p))]

private def p7 (m x : ℕ) : ℕ := let x2 := (x * x) % m; let x4 := (x2 * x2) % m; (x4 * ((x4 * x4) % m)) % m
private def p6 (m x : ℕ) : ℕ :=
  let x2 := (x * x) % m; let x4 := (x2 * x2) % m; let x8 := (x4 * x4) % m; let x16 := (x8 * x8) % m
  (x * ((x2 * ((x4 * x16) % m)) % m)) % m
private def p5 (m x : ℕ) : ℕ :=
  let x2 := (x * x) % m; let x4 := (x2 * x2) % m; let x8 := (x4 * x4) % m; let x16 := (x8 * x8) % m
  (((x2 * x4) % m) * ((x8 * x16) % m)) % m

private lemma n3 {p : ℕ} [NeZero p] (x : ZMod p) : (x ^ 12).val = p7 p x.val := by
  dsimp [p7]; rw [← ZMod.val_natCast]; congr 1
  simp only [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]; ring

private lemma n2 {p : ℕ} [NeZero p] (x : ZMod p) : (x ^ 23).val = p6 p x.val := by
  dsimp [p6]; rw [← ZMod.val_natCast]; congr 1
  simp only [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]; ring

private lemma r6 {p : ℕ} [NeZero p] (x : ZMod p) : (x ^ 30).val = p5 p x.val := by
  dsimp [p5]; rw [← ZMod.val_natCast]; congr 1
  simp only [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]; ring

private def e9 (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + 29 * x.2 * y.2) % 47, (x.1 * y.2 + x.2 * y.1 + 26 * x.2 * y.2) % 47)
private def l3 (x : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => e9 (l3 x n) x
private def k3 (x : ℕ × ℕ) : ℕ × ℕ :=
  let x2 := e9 x x; let x4 := e9 x2 x2; let x8 := e9 x4 x4
  let x16 := e9 x8 x8; let x32 := e9 x16 x16; let x64 := e9 x32 x32
  e9 x32 x64

private lemma d9 (x y : F2) :
    ((x * y).a.val, (x * y).b.val) = e9 (x.a.val, x.b.val) (y.a.val, y.b.val) :=
  Prod.ext
    (by dsimp [e9]; rw [← ZMod.val_natCast]; congr 1; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, d8])
    (by dsimp [e9]; rw [← ZMod.val_natCast]; congr 1; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, d8])

private lemma q9 (x : F2) (n : ℕ) :
    ((x ^ n).a.val, (x ^ n).b.val) = l3 (x.a.val, x.b.val) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, d9, ih]; rfl

private lemma n9 (x : F2) :
    ((x ^ 96).a.val, (x ^ 96).b.val) = k3 (x.a.val, x.b.val) := by
  have h2 : x ^ 2 = x * x := by ring
  have h4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
  have h8 : x ^ 8 = x ^ 4 * x ^ 4 := by ring
  have h16 : x ^ 16 = x ^ 8 * x ^ 8 := by ring
  have h32 : x ^ 32 = x ^ 16 * x ^ 16 := by ring
  have h64 : x ^ 64 = x ^ 32 * x ^ 32 := by ring
  have h96 : x ^ 96 = x ^ 32 * x ^ 64 := by ring
  rw [h96, d9, h64, d9, h32, d9, h16, d9, h8, d9,
    h4, d9, h2, d9]; rfl

private def s6 : List ℕ := [0, 1, 35, 60, 95, 116, 117, 160, 161, 182, 217, 242, 276]
private def s5 : List ℕ :=
  [0, 1, 89, 113, 132, 149, 159, 197, 228, 253, 254, 258, 286, 308, 320, 331, 360, 371, 383,
   405, 433, 437, 438, 463, 494, 532, 542, 559, 578, 602, 690]

private lemma m1 (x : ZMod 47) : (x ^ 23).val ∈ ([0, 1, 46] : List ℕ) := by
  rw [n2]; exact (by decide : ∀ n : Fin 47, p6 47 n.1 ∈ ([0, 1, 46] : List ℕ)) ⟨x.val, ZMod.val_lt x⟩

private lemma j4 {p s : ℕ} [NeZero p] {L : List ℕ} (hs : 0 < s) (hsq : p ≤ s * s)
    (h : ∀ a b : Fin s, s * a.1 + b.1 < p → p6 p (s * a.1 + b.1) ∈ L) (x : ZMod p) : (x ^ 23).val ∈ L := by
  rw [n2]
  have hx := ZMod.val_lt x
  have hq : x.val / s < s := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx hsq)
  have h1 := h ⟨x.val / s, hq⟩ ⟨x.val % s, Nat.mod_lt _ hs⟩ (by rw [Nat.div_add_mod]; exact hx)
  rwa [Nat.div_add_mod] at h1

private lemma l9 (x : ZMod 277) : (x ^ 23).val ∈ s6 :=
  j4 (s := 17) (by decide) (by decide) (by decide) x

private lemma l8 (x : ZMod 691) : (x ^ 23).val ∈ s5 :=
  j4 (s := 27) (by decide) (by decide) (by decide) x

private def p4 (is2 : Bool) (r q : Fin 23) : Bool :=
  let z := g6 47 2 q.1; let e1 := g6 47 20 r.1; let e2i := l3 (30, 27) r.1
  ([0, 1, 46] : List ℕ).any fun u0 =>
    let na := (e1 * u0 + (if is2 then 29 else 26) * z) % 47
    let v := if is2 then ((na + 29 * z) % 47, (26 * z) % 47) else (na, z)
    let w := k3 (e9 e2i v)
    decide (w = (0, 0) ∨ w = (1, 0))

private def n0 (is2 : Bool) (r q : Fin 23) : Bool :=
  let e0 := g6 277 151 r.1; let e1i := g6 277 257 r.1; let e2i := g6 277 34 r.1
  let z0 := g6 277 2 q.1
  ([0, 1, 2, 3] : List ℕ).any fun m =>
    let z := (z0 * g6 277 217 m) % 277
    s6.any fun u0 =>
      let na := (e0 * u0 + (if is2 then 164 else 125) * z) % 277
      let w1 := p7 277 ((e1i * (na + (if is2 then 75 else 181) * z)) % 277)
      let w2 := p7 277 ((e2i * (na + (if is2 then 89 else 221) * z)) % 277)
      decide ((w1 = 0 ∨ w1 = 1) ∧ (w2 = 0 ∨ w2 = 1))

private def j2 : Bool :=
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).any fun m =>
    let z := (641 * g6 691 559 m) % 691
    s5.any fun u0 =>
      let na := (305 * u0 + 147 * z) % 691
      let w1 := p5 691 ((606 * (na + 24 * z)) % 691)
      let w2 := p5 691 ((159 * (na + 123 * z)) % 691)
      decide ((w1 = 0 ∨ w1 = 1) ∧ (w2 = 0 ∨ w2 = 1))

private lemma q7 : ∀ r q : Fin 23,
    (p4 false r q && n0 false r q) = true → (r.1 = 0 ∧ q.1 = 15) ∨ (r.1 = 1 ∧ q.1 = 0) := by decide
private lemma q6 : ∀ r q : Fin 23,
    (p4 true r q && n0 true r q) = true → q.1 = 7 ∨ (r.1 = 4 ∧ q.1 = 12) := by decide
private lemma m7 : j2 = false := by decide

private lemma g5 {p : ℕ} (a : ZMod p) (d q : ℕ) (h : a ^ d = 1) : a ^ q = a ^ (q % d) := by
  conv_lhs => rw [← Nat.div_add_mod q d]
  rw [pow_add, pow_mul, h, one_pow, one_mul]

private lemma f4 (q : ℕ) : (2 : ZMod 47) ^ q = (2 : ZMod 47) ^ (q % 23) :=
  g5 2 23 q (by decide)

private lemma n6 (q : ℕ) :
    (2 : ZMod 277) ^ q = (2 : ZMod 277) ^ (q % 23) * (217 : ZMod 277) ^ ((q / 23) % 4) := by
  conv_lhs => rw [show q = q % 23 + 23 * (q / 23) by omega, pow_add, pow_mul, show (2 : ZMod 277) ^ 23 = 217 by decide]
  rw [g5 217 4 (q / 23) (by decide)]

private lemma n5 (q : ℕ) (hq : q % 23 = 12) :
    (2 : ZMod 691) ^ q = (641 : ZMod 691) * (559 : ZMod 691) ^ ((q / 23) % 10) := by
  conv_lhs => rw [show q = 12 + 23 * (q / 23) by omega, pow_add, pow_mul,
    show (2 : ZMod 691) ^ 12 = 641 by decide, show (2 : ZMod 691) ^ 23 = 559 by decide]
  rw [g5 559 10 (q / 23) (by decide)]

private lemma m9 {p : ℕ} [NeZero p] (a b c d : ℕ) (x : ZMod p)
    (h : x = (a : ZMod p) * (b : ZMod p) + (c : ZMod p) * (d : ZMod p)) :
    x.val = (a * b + c * d) % p := by
  rw [← ZMod.val_natCast]; congr 1; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h]

private lemma m3 {p : ℕ} [NeZero p] (a b c d : ℕ) (x : ZMod p)
    (h : x = (a : ZMod p) * ((b : ZMod p) + (c : ZMod p) * (d : ZMod p))) :
    x.val = (a * (b + c * d)) % p := by
  rw [← ZMod.val_natCast]; congr 1; rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, h]

private lemma l6 (is2 : Bool) (a : ℤ) (q : ℕ) (r : Fin 23) (α : C2)
    (heq : (if is2 then (⟨-a, 0, (2 : ℤ) ^ q⟩ : C2) else ⟨-a, (2 : ℤ) ^ q, 0⟩) = eps ^ r.1 * α ^ 23) :
    p4 is2 r ⟨q % 23, Nat.mod_lt q (by decide)⟩ = true := by
  let φ1 := d4 (21 : ZMod 47) (by decide)
  have h1 := congrArg φ1 heq; rw [map_mul, map_pow, map_pow, show φ1 eps = 20 by decide] at h1
  let u0 : ZMod 47 := (φ1 α) ^ 23
  let γ : C2 := if is2 then ⟨-a, 0, (2 : ℤ) ^ q⟩ else ⟨-a, (2 : ℤ) ^ q, 0⟩
  have h2 := congrArg f0 heq; rw [map_mul, map_pow, map_pow, show f0 eps = ⟨46, 1⟩ by decide] at h2
  have hinv : (⟨30, 27⟩ : F2) ^ r.1 * f0 γ = (f0 α) ^ 23 := by
    dsimp only [γ]; rw [h2, ← mul_assoc, ← mul_pow, show (⟨30, 27⟩ : F2) * ⟨46, 1⟩ = 1 by decide, one_pow, one_mul]
  have h96p : k3 (e9 (l3 (30, 27) r.1) ((f0 γ).a.val, (f0 γ).b.val)) = (0, 0) ∨
      k3 (e9 (l3 (30, 27) r.1) ((f0 γ).a.val, (f0 γ).b.val)) = (1, 0) := by
    have hp := q9 (⟨30, 27⟩ : F2) r.1
    rw [show (⟨30, 27⟩ : F2).a.val = 30 from rfl, show (⟨30, 27⟩ : F2).b.val = 27 from rfl] at hp
    rw [← hp, ← d9, ← n9, hinv]
    rcases r3 (f0 α) with h0 | h0 <;> rw [h0]
    · left; rfl
    · right; rfl
  have h47 : (47 : ZMod 47) = 0 := by decide
  let zN := g6 47 2 (q % 23); let eN := g6 47 20 r.1
  dsimp only [p4]; rw [List.any_eq_true]
  refine ⟨u0.val, m1 (φ1 α), decide_eq_true ?_⟩
  have hna : ((-a : ℤ) : ZMod 47).val = (eN * u0.val + (if is2 then 29 else 26) * zN) % 47 := by
    apply m9; dsimp only [eN, zN]; rw [d7, d7, ZMod.natCast_zmod_val]
    cases is2
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢; rw [g2] at h1
      simp only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat, zero_mul, add_zero, f4 q] at h1 ⊢
      linear_combination h1 - (2 : ZMod 47) ^ (q % 23) * h47
    · simp only [↓reduceIte] at h1 ⊢; rw [g2] at h1
      simp only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat, zero_mul, add_zero, f4 q,
        show (21 : ZMod 47) ^ 2 = 18 by decide] at h1 ⊢
      linear_combination h1 - (2 : ZMod 47) ^ (q % 23) * h47
  cases is2
  · simp only [Bool.false_eq_true, ↓reduceIte, γ] at hna h96p ⊢
    have hv : ((f0 ⟨-a, (2 : ℤ) ^ q, 0⟩).a.val, (f0 ⟨-a, (2 : ℤ) ^ q, 0⟩).b.val) = ((eN * u0.val + 26 * zN) % 47, zN) :=
      Prod.ext (by rw [q4, Int.cast_zero, mul_zero, add_zero]; exact hna)
        (by rw [q3, Int.cast_zero, mul_zero, add_zero, Int.cast_pow, Int.cast_ofNat, f4 q]
            simpa only [Nat.cast_ofNat] using t5 (p := 47) 2 (q % 23))
    rwa [← hv]
  · simp only [↓reduceIte, γ] at hna h96p ⊢
    have hv : ((f0 ⟨-a, 0, (2 : ℤ) ^ q⟩).a.val, (f0 ⟨-a, 0, (2 : ℤ) ^ q⟩).b.val) =
        (((eN * u0.val + 29 * zN) % 47 + 29 * zN) % 47, (26 * zN) % 47) := Prod.ext
      (by rw [← hna]
          simpa only [one_mul] using m9 (p := 47) 1 (((-a : ℤ) : ZMod 47).val) 29 zN (f0 ⟨-a, 0, (2 : ℤ) ^ q⟩).a (by
            dsimp only [zN]; simp only [q4, Nat.cast_one, one_mul, ZMod.natCast_zmod_val, d7, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat, f4 q]))
      (by simpa only [zero_mul, zero_add] using m9 (p := 47) 0 0 26 zN (f0 ⟨-a, 0, (2 : ℤ) ^ q⟩).b (by
            dsimp only [zN]; simp only [q3, Int.cast_zero, zero_add, Int.cast_pow, Int.cast_ofNat, f4 q, Nat.cast_zero, zero_mul, d7, Nat.cast_ofNat]))
    rwa [← hv]

private lemma g1 {p : ℕ} [Fact (Nat.Prime p)] (is2 : Bool)
    {r0 r1 r2 : ZMod p} (hr0 : r0 ^ 3 = 2) (hr1 : r1 ^ 3 = 2) (hr2 : r2 ^ 3 = 2)
    {a : ℤ} {q k : ℕ} {α : C2} {e0 e1 e2 e1i e2i c0 c1 c2 zN d : ℕ}
    {powFn : ℕ → ℕ} (hd : 23 * d = p - 1) (hc0 : c0 ≤ p)
    (hpow : ∀ x : ZMod p, (x ^ d).val = powFn x.val) (hzC : (zN : ZMod p) = (2 : ZMod p) ^ q)
    (he0 : (d4 r0 hr0 eps) ^ k = (e0 : ZMod p))
    (he1 : (d4 r1 hr1 eps) ^ k = (e1 : ZMod p))
    (he2 : (d4 r2 hr2 eps) ^ k = (e2 : ZMod p))
    (he1i : (e1i : ZMod p) * (e1 : ZMod p) = 1) (he2i : (e2i : ZMod p) * (e2 : ZMod p) = 1)
    (hc0' : (if is2 then r0 ^ 2 else r0) = ((p - c0 : ℕ) : ZMod p))
    (hc1' : (if is2 then r1 ^ 2 else r1) = (c1 : ZMod p))
    (hc2' : (if is2 then r2 ^ 2 else r2) = (c2 : ZMod p))
    (heq : (if is2 then (⟨-a, 0, (2 : ℤ) ^ q⟩ : C2) else ⟨-a, (2 : ℤ) ^ q, 0⟩) = eps ^ k * α ^ 23) :
    let na := (e0 * ((d4 r0 hr0 α) ^ 23).val + c0 * zN) % p
    let w1 := powFn ((e1i * (na + c1 * zN)) % p)
    let w2 := powFn ((e2i * (na + c2 * zN)) % p)
    (w1 = 0 ∨ w1 = 1) ∧ (w2 = 0 ∨ w2 = 1) := by
  have ev : ∀ (r : ZMod p) (hr : r ^ 3 = 2) (e c : ℕ),
      (d4 r hr eps) ^ k = (e : ZMod p) → (if is2 then r ^ 2 else r) = (c : ZMod p) →
      ((-a : ℤ) : ZMod p) + (c : ZMod p) * (2 : ZMod p) ^ q = (e : ZMod p) * (d4 r hr α) ^ 23 := by
    intro r hr e c he hc
    have h := congrArg (d4 r hr) heq
    rw [map_mul, map_pow, map_pow, he] at h
    cases is2
    · simp only [Bool.false_eq_true, ↓reduceIte] at h hc
      rw [g2] at h; simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_pow, Int.cast_ofNat] at h
      conv_lhs at h => rw [hc, mul_comm ((2 : ZMod p) ^ q)]
      exact h
    · simp only [↓reduceIte] at h hc
      rw [g2] at h; simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_pow, Int.cast_ofNat] at h
      conv_lhs at h => rw [hc, mul_comm ((2 : ZMod p) ^ q)]
      exact h
  have h0 := ev r0 hr0 e0 (p - c0) he0 hc0'
  have h1 := ev r1 hr1 e1 c1 he1 hc1'
  have h2 := ev r2 hr2 e2 c2 he2 hc2'
  have hp0 : ((p - c0 : ℕ) : ZMod p) = -(c0 : ZMod p) := by rw [Nat.cast_sub hc0, ZMod.natCast_self, zero_sub]
  have hna : ((-a : ℤ) : ZMod p).val = (e0 * ((d4 r0 hr0 α) ^ 23).val + c0 * zN) % p := by
    apply m9; rw [ZMod.natCast_zmod_val, hzC]; rw [hp0] at h0; linear_combination h0
  have he1' : ((d4 r1 hr1 α) ^ 23).val = (e1i * (((-a : ℤ) : ZMod p).val + c1 * zN)) % p := by
    apply m3; rw [ZMod.natCast_zmod_val, hzC, h1, ← mul_assoc, he1i, one_mul]
  have he2' : ((d4 r2 hr2 α) ^ 23).val = (e2i * (((-a : ℤ) : ZMod p).val + c2 * zN)) % p := by
    apply m3; rw [ZMod.natCast_zmod_val, hzC, h2, ← mul_assoc, he2i, one_mul]
  have hd0 : d ≠ 0 := by have := (Fact.out : Nat.Prime p).two_le; omega
  have hflt : ∀ y : ZMod p, ((y ^ 23) ^ d).val = 0 ∨ ((y ^ 23) ^ d).val = 1 := fun y => by
    by_cases hy : y = 0
    · left; simp [hy, zero_pow hd0]
    · right; rw [← pow_mul, hd, ZMod.pow_card_sub_one_eq_one hy]; exact ZMod.val_one p
  dsimp only; rw [← hna, ← he1', ← he2', ← hpow, ← hpow]
  exact ⟨hflt _, hflt _⟩

private lemma k4 (is2 : Bool) (a : ℤ) (q : ℕ) (r : Fin 23) (α : C2)
    (heq : (if is2 then (⟨-a, 0, (2 : ℤ) ^ q⟩ : C2) else ⟨-a, (2 : ℤ) ^ q, 0⟩) = eps ^ r.1 * α ^ 23) :
    n0 is2 r ⟨q % 23, Nat.mod_lt q (by decide)⟩ = true := by
  let hr0 : (152 : ZMod 277) ^ 3 = 2 := by decide
  let hr1 : (181 : ZMod 277) ^ 3 = 2 := by decide
  let hr2 : (221 : ZMod 277) ^ 3 = 2 := by decide
  let m : ℕ := (q / 23) % 4
  let zN : ℕ := (g6 277 2 (q % 23) * g6 277 217 m) % 277
  have hzC : (zN : ZMod 277) = (2 : ZMod 277) ^ q := by
    dsimp only [zN, m]; rw [ZMod.natCast_mod, Nat.cast_mul, d7, d7, Nat.cast_ofNat, Nat.cast_ofNat, ← n6 q]
  have h08 : ∀ (b c : ℕ), (b : ZMod 277) * (c : ZMod 277) = 1 →
      ((g6 277 b r.1 : ℕ) : ZMod 277) * ((g6 277 c r.1 : ℕ) : ZMod 277) = 1 := fun b c hbc => by
    rw [d7, d7, ← mul_pow, hbc, one_pow]
  have he0 : d4 152 hr0 eps ^ r.1 = (g6 277 151 r.1 : ZMod 277) := by
    rw [d7, Nat.cast_ofNat, show d4 152 hr0 eps = 151 by decide]
  have he1 : d4 181 hr1 eps ^ r.1 = (g6 277 180 r.1 : ZMod 277) := by
    rw [d7, Nat.cast_ofNat, show d4 181 hr1 eps = 180 by decide]
  have he2 : d4 221 hr2 eps ^ r.1 = (g6 277 220 r.1 : ZMod 277) := by
    rw [d7, Nat.cast_ofNat, show d4 221 hr2 eps = 220 by decide]
  dsimp only [n0]; rw [List.any_eq_true]
  refine ⟨m, (by decide : ∀ k : Fin 4, k.1 ∈ ([0, 1, 2, 3] : List ℕ)) ⟨m, Nat.mod_lt _ (by decide)⟩,
    List.any_eq_true.mpr ⟨((d4 152 hr0 α) ^ 23).val, l9 _, decide_eq_true ?_⟩⟩
  cases is2
  · exact g1 false hr0 hr1 hr2 (by decide) (by decide : 125 ≤ 277) n3 hzC
      he0 he1 he2 (h08 257 180 (by decide)) (h08 34 220 (by decide)) (by decide) (by decide) (by decide) heq
  · exact g1 true hr0 hr1 hr2 (by decide) (by decide : 164 ≤ 277) n3 hzC
      he0 he1 he2 (h08 257 180 (by decide)) (h08 34 220 (by decide)) (by decide) (by decide) (by decide) heq

private lemma l1 (a : ℤ) (q : ℕ) (hq : q % 23 = 12) (α : C2)
    (heq : (⟨-a, 0, (2 : ℤ) ^ q⟩ : C2) = eps ^ 4 * α ^ 23) : j2 = true := by
  let hr0 : (94 : ZMod 691) ^ 3 = 2 := by decide
  let hr1 : (288 : ZMod 691) ^ 3 = 2 := by decide
  let hr2 : (309 : ZMod 691) ^ 3 = 2 := by decide
  let m : ℕ := (q / 23) % 10
  let zN : ℕ := (641 * g6 691 559 m) % 691
  have hzC : (zN : ZMod 691) = (2 : ZMod 691) ^ q := by
    dsimp only [zN, m]; rw [ZMod.natCast_mod, Nat.cast_mul, d7, Nat.cast_ofNat, Nat.cast_ofNat, ← n5 q hq]
  dsimp only [j2]; rw [List.any_eq_true]
  refine ⟨m, (by decide : ∀ k : Fin 10, k.1 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ)) ⟨m, Nat.mod_lt _ (by decide)⟩,
    List.any_eq_true.mpr ⟨((d4 94 hr0 α) ^ 23).val, l8 _, decide_eq_true ?_⟩⟩
  exact g1 true hr0 hr1 hr2 (e1 := 252) (e2 := 113) (by decide) (by decide : 147 ≤ 691) r6 hzC
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) heq

private lemma e8 {a b : ℤ} {k n : ℕ} (hn : 2 ≤ n) (h3k : ¬ 3 ∣ k)
    (heq : a ^ 3 + b ^ n = (2 : ℤ) ^ k) : ¬ (3 : ℤ) ∣ b := fun ⟨t, ht⟩ => by
  have hZ := congrArg (fun x : ℤ => (x : ZMod 9)) heq
  simp only [Int.cast_add, Int.cast_pow, Int.cast_ofNat] at hZ
  have hbZ : (b : ZMod 9) ^ n = 0 := by
    simpa only [Int.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd (b ^ n) 9).mpr
      (by rw [ht]; exact dvd_trans ⟨t ^ 2, by ring⟩ (pow_dvd_pow (3 * t) hn))
  rw [hbZ, add_zero, g5 2 6 k (by decide)] at hZ
  have : k % 3 ≠ 0 := fun h => h3k (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨h91, h92, h94, h95⟩ :=
    (by decide : ∀ x : ZMod 9, x ^ 3 ≠ 2 ^ 1 ∧ x ^ 3 ≠ 2 ^ 2 ∧ x ^ 3 ≠ 2 ^ 4 ∧ x ^ 3 ≠ 2 ^ 5) (a : ZMod 9)
  rcases (by omega : k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 4 ∨ k % 6 = 5) with hk' | hk' | hk' | hk' <;> rw [hk'] at hZ
  · exact h91 hZ
  · exact h92 hZ
  · exact h94 hZ
  · exact h95 hZ

private lemma u5 {a b : ℤ} {k : ℕ} (hcop : IsCoprime a b) (heq : a ^ 3 + b ^ 23 = (2 : ℤ) ^ k) :
    3 ∣ k ∨ 23 ∣ k ∨ k % 69 = 1 := by
  by_cases h3k : 3 ∣ k
  · exact Or.inl h3k
  by_cases hk1 : k = 1
  · right; right; rw [hk1]
  have hk2 : 2 ≤ k := by have : k ≠ 0 := fun h => h3k (by rw [h]; decide); omega
  have h2b : ¬ (2 : ℤ) ∣ b := fun h2 => by
    have h2a : (2 : ℤ) ∣ a := Int.prime_two.dvd_of_dvd_pow (n := 3)
      (by rw [show a ^ 3 = (2 : ℤ) ^ k - b ^ 23 by linarith]; exact dvd_sub (dvd_pow_self _ (by omega)) (dvd_pow h2 (by decide)))
    obtain ⟨u, v, huv⟩ := hcop
    exact (by decide : ¬ (2 : ℤ) ∣ 1) (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h2a u) (dvd_mul_of_dvd_right h2 v))
  have h3b : ¬ (3 : ℤ) ∣ b := e8 (by decide) h3k heq
  have h60 : k % 3 = 1 ∨ k % 3 = 2 := by have : k % 3 ≠ 0 := fun h => h3k (Nat.dvd_of_mod_eq_zero h); omega
  rcases h60 with h82 | h81
  · obtain ⟨hp, hb, hc, _⟩ := m6 (by omega) h2b h3b heq
    obtain ⟨r, α, hα⟩ := k7 _ _ _ _ b _ hp hb hc
    have h47 := l6 false a (k / 3) r α (by simpa using hα)
    have h277 := k4 false a (k / 3) r α (by simpa using hα)
    rcases q7 r ⟨(k / 3) % 23, Nat.mod_lt _ (by decide)⟩ (by simp [h47, h277]) with ⟨_, hq15⟩ | ⟨_, hq0⟩
    · right; left; dsimp only at hq15; exact ⟨3 * ((k / 3) / 23) + 2, by have := Nat.div_add_mod (k / 3) 23; omega⟩
    · right; right; dsimp only at hq0; have := Nat.div_add_mod (k / 3) 23; omega
  · obtain ⟨hp, hb, hc, _⟩ := m5 (by omega) h2b h3b heq
    obtain ⟨r, α, hα⟩ := k7 _ _ _ _ b _ hp hb hc
    have h47 := l6 true a (k / 3) r α (by simpa using hα)
    have h277 := k4 true a (k / 3) r α (by simpa using hα)
    rcases q6 r ⟨(k / 3) % 23, Nat.mod_lt _ (by decide)⟩ (by simp [h47, h277]) with hq7 | ⟨hr4, hq12⟩
    · right; left; dsimp only at hq7; exact ⟨3 * ((k / 3) / 23) + 1, by have := Nat.div_add_mod (k / 3) 23; omega⟩
    · exfalso
      have h691 := l1 a (k / 3) hq12 α (by simpa [hr4] using hα)
      rw [m7] at h691; exact Bool.false_ne_true h691


-- ============================================================================
-- Part 2: Odd a → Odd b → 2 < k → a^3 + b^2 = 2^k → (7,13,9) | (-1,3,3) | (-17,71,7)
-- ============================================================================

private lemma e3 {x : ℤ} (h : Odd (x ^ 2)) : Odd x := by
  by_contra he; rw [Int.not_odd_iff_even] at he; obtain ⟨t, rfl⟩ := he
  have : (t + t) ^ 2 = 2 * (2 * t ^ 2) := by ring
  obtain ⟨m, hm⟩ := h; omega

private lemma d2 {x : ℤ} (h : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨m, rfl⟩ := h
  rcases Int.even_or_odd m with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · have : (2 * (c + c) + 1) ^ 2 = 8 * (2 * c ^ 2 + c) + 1 := by ring
    omega
  · have : (2 * (2 * c + 1) + 1) ^ 2 = 8 * (2 * c ^ 2 + 3 * c + 1) + 1 := by ring
    omega

private lemma k0 {x : ℤ} (h : Odd x) : x ^ 4 % 16 = 1 := by
  have := d2 h; set k := x ^ 2 / 8
  have : x ^ 4 = 16 * (4 * k ^ 2 + k) + 1 := by linear_combination (x ^ 2 + 8 * k + 1) * (by omega : x ^ 2 = 8 * k + 1)
  omega

private lemma e5 {x : ℤ} {n : ℕ} (h : x ∣ (2 : ℤ) ^ n) : x.natAbs ∣ 2 ^ n := by
  simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h

private lemma f8 {x : ℤ} {n : ℕ} (hx : Odd x) (hd : x ∣ (2 : ℤ) ^ n) : x = 1 ∨ x = -1 := by
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (e5 hd)
  have : x.natAbs % 2 = 1 := by obtain ⟨t, rfl⟩ := hx; omega
  cases j with | zero => rw [pow_zero] at hj; omega | succ m => rw [pow_succ] at hj; omega

private lemma d5 {u s1 s2 : ℤ} {n : ℕ} (hu : Odd u)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hn : 2 ≤ n)
    (heq : u ^ 3 + s1 = s2 * (2 : ℤ) ^ n) : False := by
  have h33 : s1 ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> decide
  have h55 : s2 ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> decide
  have hfac : (u + s1) * (u ^ 2 - s1 * u + 1) = s2 * (2 : ℤ) ^ n := by rw [← heq]; linear_combination -u * h33
  have hodd : Odd (u ^ 2 - s1 * u + 1) := by
    obtain ⟨t, rfl⟩ := hu; rcases hs1 with rfl | rfl
    · exact ⟨2 * t ^ 2 + t, by ring⟩
    · exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  have hpos : 0 < u ^ 2 - s1 * u + 1 := by
    have : 4 * (u ^ 2 - s1 * u + 1) = (2 * u - s1) ^ 2 + 3 := by linear_combination -h33
    nlinarith [sq_nonneg (2 * u - s1)]
  have h1 : u ^ 2 - s1 * u + 1 = 1 :=
    (f8 hodd ⟨s2 * (u + s1), by linear_combination -(2 : ℤ) ^ n * h55 - s2 * hfac⟩).resolve_right (by omega)
  have hu0 : u ≠ 0 := by obtain ⟨t, rfl⟩ := hu; omega
  have hus : u = s1 := by rcases mul_eq_zero.mp (by linarith : u * (u - s1) = 0) with h | h; exact absurd h hu0; linarith
  have h2 : (u ^ 3 + s1).natAbs = 2 := by rw [hus]; rcases hs1 with rfl | rfl <;> decide
  have h2n : (s2 * (2 : ℤ) ^ n).natAbs = 2 ^ n := by rw [Int.natAbs_mul, Int.natAbs_pow]; rcases hs2 with rfl | rfl <;> simp
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  rw [heq] at h2; omega

private lemma e6 {n : ℕ} {x y z : ℤ} (hc : IsCoprime x y) (h : x * y = z ^ n) :
    ∃ (a : ℤ) (u : ℤˣ), a ^ n * (u : ℤ) = x :=
  exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hc.isRelPrime) h

private lemma j1 {x y z : ℤ} (hcop : IsCoprime x y) (heq : x * y = z ^ 3) :
    ∃ u v : ℤ, x = u ^ 3 ∧ y = v ^ 3 := by
  obtain ⟨a, ua, hua⟩ := e6 hcop heq
  obtain ⟨b, ub, hub⟩ := e6 hcop.symm (by rw [mul_comm]; exact heq)
  have hu3 : ∀ u : ℤˣ, (u : ℤ) = (u : ℤ) ^ 3 := fun u => by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  exact ⟨a * ua, b * ub, by rw [← hua, mul_pow, ← hu3 ua], by rw [← hub, mul_pow, ← hu3 ub]⟩

private lemma d0 {n : ℕ} (hn : Even n) (hn0 : 0 < n) {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hcop : IsCoprime x y) (heq : x * y = z ^ n) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ x = u ^ n ∧ y = v ^ n := by
  obtain ⟨a, ua, hua⟩ := e6 hcop heq
  obtain ⟨b, ub, hub⟩ := e6 hcop.symm (by rw [mul_comm]; exact heq)
  have h1 : ∀ (w t : ℤ) (u : ℤˣ), 0 < w → t ^ n * (u : ℤ) = w → ∃ r : ℤ, 0 < r ∧ w = r ^ n := fun w t u hw htu => by
    have h78 : 0 ≤ t ^ n := hn.pow_nonneg t
    have hu1 : (u : ℤ) = 1 := by
      rcases Int.units_eq_one_or u with rfl | rfl
      · rfl
      · exfalso; simp only [Units.val_neg, Units.val_one] at htu; linarith
    rw [hu1, mul_one] at htu
    refine ⟨|t|, abs_pos.mpr fun h0 => by rw [h0, zero_pow (by omega)] at htu; omega, by rw [← htu]; exact (hn.pow_abs t).symm⟩
  obtain ⟨u, hu0, hux⟩ := h1 x a ua hx hua; obtain ⟨v, hv0, hvy⟩ := h1 y b ub hy hub
  exact ⟨u, v, hu0, hv0, hux, hvy⟩

private lemma g9 {x y w : ℤ} (hw : w ≠ 0) (hcop : IsCoprime x y)
    (heq : x * y = -w ^ 2) : ∃ s u v : ℤ, (s = 1 ∨ s = -1) ∧ x = s * u ^ 2 ∧ y = -s * v ^ 2 := by
  have heq' : (-x) * y = w ^ 2 := by linarith
  obtain ⟨a, ua, hua⟩ := e6 hcop.neg_left heq'
  obtain ⟨b, ub, hub⟩ := e6 hcop.neg_left.symm (by rw [mul_comm]; exact heq')
  have hf : (a * b) ^ 2 * ((ua : ℤ) * (ub : ℤ)) = w ^ 2 := by rw [← heq', ← hua, ← hub]; ring
  have hpos : 0 < w ^ 2 := by positivity
  have h77 : 0 ≤ (a * b) ^ 2 := sq_nonneg (a * b)
  rcases Int.units_eq_one_or ua with rfl | rfl <;> rcases Int.units_eq_one_or ub with rfl | rfl
  · exact ⟨-1, a, b, Or.inr rfl, by simp only [Units.val_one] at hua; linarith, by simp only [Units.val_one] at hub; linarith⟩
  · exfalso; simp only [Units.val_one, Units.val_neg] at hf; nlinarith
  · exfalso; simp only [Units.val_one, Units.val_neg] at hf; nlinarith
  · exact ⟨1, a, b, Or.inl rfl, by simp only [Units.val_neg, Units.val_one] at hua; linarith, by simp only [Units.val_neg, Units.val_one] at hub; linarith⟩

private lemma f9 {x y : ℤ} {q : ℕ} (hx : Odd x)
    (hd : ∀ g : ℕ, (g : ℤ) ∣ x → (g : ℤ) ∣ y → g ∣ 2 ^ q) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one]; set g := Int.gcd x y
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hd g (Int.gcd_dvd_left x y) (Int.gcd_dvd_right x y))
  cases j with
  | zero => simpa using hj
  | succ m =>
    have h2x : (2 : ℤ) ∣ x :=
      dvd_trans (⟨(2 ^ m : ℕ), by exact_mod_cast (by rw [hj, pow_succ, mul_comm])⟩ : (2 : ℤ) ∣ (g : ℤ)) (Int.gcd_dvd_left x y)
    obtain ⟨t, rfl⟩ := hx; obtain ⟨s, hs⟩ := h2x; omega

private lemma j5 {n : ℕ} (hn : Even n) (hn0 : 0 < n) {A B C : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hcop : IsCoprime A B) (hB3 : B % 4 = 3) (heq : A * B = 3 * C ^ n) :
    ∃ s r : ℤ, 0 < s ∧ 0 < r ∧ A = s ^ n ∧ B = 3 * r ^ n := by
  have h3B : (3 : ℤ) ∣ B := by
    rcases Int.prime_three.dvd_or_dvd (⟨C ^ n, heq⟩ : (3 : ℤ) ∣ A * B) with ⟨t, ht⟩ | h
    · exfalso
      have h01 : IsCoprime t B := by obtain ⟨s1, s2, hst⟩ := hcop; exact ⟨3 * s1, s2, by linear_combination hst - s1 * ht⟩
      obtain ⟨_, s, _, _, _, hs⟩ := d0 hn hn0 (z := C) (by omega) hB h01 (by rw [ht] at heq; linarith)
      obtain ⟨m, rfl⟩ := hn; rw [pow_add, ← sq] at hs
      rcases Int.even_or_odd (s ^ m) with ⟨c, hc⟩ | hc
      · have : (s ^ m) ^ 2 = 4 * c ^ 2 := by linear_combination (s ^ m + 2 * c) * hc
        omega
      · have := d2 hc; omega
    · exact h
  obtain ⟨t, ht⟩ := h3B
  have h01 : IsCoprime A t := by obtain ⟨s1, s2, hst⟩ := hcop; exact ⟨s1, 3 * s2, by linear_combination hst - s2 * ht⟩
  obtain ⟨s, r, hs0, hr0, hV, hW⟩ := d0 hn hn0 (z := C) hA (by omega) h01 (by rw [ht] at heq; linarith)
  exact ⟨s, r, hs0, hr0, hV, by rw [ht, hW]⟩

private lemma k5 {v w : ℤ} (h41 : Odd w) (hcop : IsCoprime w v) :
    IsCoprime (2 * v - w) (2 * v + w) := by
  rw [Int.isCoprime_iff_gcd_eq_one]; set g := Int.gcd (2 * v - w) (2 * v + w)
  have hgm := Int.gcd_dvd_left (2 * v - w) (2 * v + w); have hgp := Int.gcd_dvd_right (2 * v - w) (2 * v + w)
  have hcp2 : IsCoprime (g : ℤ) 2 := (Int.prime_two.coprime_iff_not_dvd.mpr fun h2 => by
    obtain ⟨c, hc⟩ := h2.trans hgm; obtain ⟨t, rfl⟩ := h41; omega).symm
  have hgv : (g : ℤ) ∣ v := (by rw [show (4 : ℤ) = 2 ^ 2 by decide]; exact hcp2.pow_right : IsCoprime (g : ℤ) 4).dvd_of_dvd_mul_left
    (by rw [show 4 * v = (2 * v - w) + (2 * v + w) by ring]; exact dvd_add hgm hgp)
  have hgw : (g : ℤ) ∣ w := hcp2.dvd_of_dvd_mul_left
    (by rw [show 2 * w = (2 * v + w) - (2 * v - w) by ring]; exact dvd_sub hgp hgm)
  obtain ⟨s, t, hst⟩ := hcop
  have hg1 : (g : ℤ) ∣ 1 := by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hgw s) (dvd_mul_of_dvd_right hgv t)
  exact Nat.eq_one_of_dvd_one (by simpa using Int.natAbs_dvd_natAbs.mpr hg1)

private lemma l7 {x y w : ℤ} {n : ℕ} (hw : w ≠ 0) (hx : Odd x)
    (hxy : x * y = -w ^ 2) (hd : ∀ g : ℕ, (g : ℤ) ∣ x → (g : ℤ) ∣ y → (g : ℤ) ∣ w → g ∣ 2 ^ n) :
    ∃ s u v t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ Odd u ∧
      x = s * u ^ 2 ∧ y = -s * v ^ 2 ∧ w = t * u * v := by
  have hcop : IsCoprime x y := by
    apply f9 (q := n) hx
    intro g hgx hgy
    have hgw2 : (g : ℤ) ^ 2 ∣ w ^ 2 := dvd_neg.mp (by rw [← hxy, sq]; exact mul_dvd_mul hgx hgy)
    have hgw : (g : ℤ) ∣ w := Int.natCast_dvd.mpr
      ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hgw2))
    exact hd g hgx hgy hgw
  obtain ⟨s, u, v, hs, hE, hU⟩ := g9 hw hcop hxy
  have hu : Odd u := e3 (by
    rcases hs with rfl | rfl
    · rw [hE, one_mul] at hx; exact hx
    · rw [hE, neg_one_mul] at hx; simpa using hx.neg)
  have hw2 : w ^ 2 = (u * v) ^ 2 := by
    rw [hE, hU] at hxy; rcases hs with rfl | rfl <;> linear_combination hxy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw2 with h | h
  · exact ⟨s, u, v, 1, hs, Or.inl rfl, hu, hE, hU, by linarith⟩
  · exact ⟨s, u, v, -1, hs, Or.inr rfl, hu, hE, hU, by linarith⟩

private lemma m4 {u v σ : ℤ} {c e : ℕ} (hu : Odd u) (hσ : σ = 1 ∨ σ = -1)
    (hc : 1 ≤ c) (he : 1 ≤ e) (heq : v * ((2 : ℤ) ^ c * v ^ 3 + σ * u ^ 3) = (2 : ℤ) ^ e) : False := by
  have h2c : (2 : ℤ) ∣ (2 : ℤ) ^ c := dvd_pow_self (2 : ℤ) (by omega)
  have h00 : Odd ((2 : ℤ) ^ c * v ^ 3 + σ * u ^ 3) := by
    obtain ⟨m, hm⟩ := h2c; obtain ⟨r, rfl⟩ := hu; rcases hσ with rfl | rfl
    · exact ⟨m * v ^ 3 + 4 * r ^ 3 + 6 * r ^ 2 + 3 * r, by rw [hm]; ring⟩
    · exact ⟨m * v ^ 3 - 4 * r ^ 3 - 6 * r ^ 2 - 3 * r - 1, by rw [hm]; ring⟩
  have hτ : (2 : ℤ) ^ c * v ^ 3 + σ * u ^ 3 = 1 ∨ (2 : ℤ) ^ c * v ^ 3 + σ * u ^ 3 = -1 :=
    f8 h00 ⟨v, by linarith⟩
  have h07 : (2 : ℤ) ^ c * ((2 : ℤ) ^ e) ^ 3 = (2 : ℤ) ^ (c + 3 * e) := by
    rw [← pow_mul, mul_comm e 3, ← pow_add]
  rcases hτ with hτ1 | hτ1 <;> rcases hσ with rfl | rfl
  · have hv : v = (2 : ℤ) ^ e := by rw [hτ1, mul_one] at heq; exact heq
    exact d5 (n := c + 3 * e) hu (Or.inr rfl) (Or.inr rfl) (by omega)
      (by rw [hv] at hτ1; linear_combination hτ1 - h07)
  · have hv : v = (2 : ℤ) ^ e := by rw [hτ1, mul_one] at heq; exact heq
    exact d5 (n := c + 3 * e) hu (Or.inl rfl) (Or.inl rfl) (by omega)
      (by rw [hv] at hτ1; linear_combination -hτ1 + h07)
  · have hv : v = -(2 : ℤ) ^ e := by rw [hτ1] at heq; linarith
    exact d5 (n := c + 3 * e) hu (Or.inl rfl) (Or.inl rfl) (by omega)
      (by rw [hv] at hτ1; linear_combination hτ1 + h07)
  · have hv : v = -(2 : ℤ) ^ e := by rw [hτ1] at heq; linarith
    exact d5 (n := c + 3 * e) hu (Or.inr rfl) (Or.inr rfl) (by omega)
      (by rw [hv] at hτ1; linear_combination -hτ1 - h07)

private lemma s3 {a b : ℤ} {k : ℕ} (hb : Odd b) (hk : 2 < k) (h63 : Even k)
    (heq : a ^ 3 + b ^ 2 = (2 : ℤ) ^ k) : False := by
  obtain ⟨m, rfl⟩ := h63
  have hfac : ((2 : ℤ) ^ m - b) * ((2 : ℤ) ^ m + b) = a ^ 3 := by
    have h2m : (2 : ℤ) ^ (m + m) = ((2 : ℤ) ^ m) ^ 2 := by rw [pow_add, sq]
    linear_combination -heq + h2m
  have h20 : (2 : ℤ) ∣ (2 : ℤ) ^ m := dvd_pow_self (2 : ℤ) (by omega)
  have h2m1 : (2 : ℤ) ^ (m + 1) = ((2 : ℤ) ^ m - b) + ((2 : ℤ) ^ m + b) := by rw [pow_succ]; ring
  have hodd : ¬ (2 : ℤ) ∣ ((2 : ℤ) ^ m - b) := fun ⟨r, hr⟩ => by obtain ⟨t, rfl⟩ := hb; obtain ⟨s, hs⟩ := h20; omega
  have hcop : IsCoprime ((2 : ℤ) ^ m - b) ((2 : ℤ) ^ m + b) := by
    obtain ⟨s, t, hst⟩ := ((Int.prime_two.coprime_iff_not_dvd.mpr hodd).symm).pow_right (n := m + 1)
    exact ⟨s + t, t, by linear_combination hst + t * h2m1⟩
  obtain ⟨u, v, hu, hv⟩ := j1 hcop hfac
  have hg : Odd u := by
    by_contra h; rw [Int.not_odd_iff_even] at h; obtain ⟨t, rfl⟩ := h; exact hodd ⟨4 * t ^ 3, by rw [hu]; ring⟩
  have hK : Odd v := by
    by_contra h; rw [Int.not_odd_iff_even] at h; obtain ⟨t, rfl⟩ := h
    have : (t + t) ^ 3 = 2 * (4 * t ^ 3) := by ring
    obtain ⟨r, rfl⟩ := hb; obtain ⟨s, hs⟩ := h20; omega
  have hsum : (u + v) * (u ^ 2 - u * v + v ^ 2) = (2 : ℤ) ^ (m + 1) := by linear_combination h2m1.symm - hu - hv
  have h45 : Odd (u ^ 2 - u * v + v ^ 2) := by
    obtain ⟨s, rfl⟩ := hg; obtain ⟨t, rfl⟩ := hK
    exact ⟨2 * s ^ 2 - 2 * s * t + 2 * t ^ 2 + s + t, by ring⟩
  have hv0 : v ≠ 0 := by obtain ⟨t, rfl⟩ := hK; omega
  have hH : 0 < u ^ 2 - u * v + v ^ 2 := by
    have : 0 < v ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * u - v)]
  have hq1 : u ^ 2 - u * v + v ^ 2 = 1 := (f8 h45 ⟨u + v, by linarith⟩).resolve_right (by omega)
  have h43 : u = v := by
    have h4 : (2 * u - v) ^ 2 + 3 * v ^ 2 = 4 := by linarith
    have hv1 : v = 1 ∨ v = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by
      have : 0 < v ^ 2 := by positivity
      have : v ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * u - v)]
      linarith : v ^ 2 = 1 ^ 2)
    rcases hv1 with rfl | rfl
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : (2 * u - 1) ^ 2 = 1 ^ 2) with h | h <;> (obtain ⟨t, rfl⟩ := hg; omega)
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : (2 * u + 1) ^ 2 = 1 ^ 2) with h | h <;> (obtain ⟨t, rfl⟩ := hg; omega)
  have hb0 : b = 0 := by rw [h43] at hu; linarith
  obtain ⟨t, ht⟩ := hb; omega

private lemma r7 {a b : ℤ} {k : ℕ} (ha : Odd a) (hb : Odd b) (hk : 2 < k) (hko : Odd k)
    (hk2 : k % 3 = 2) (heq : a ^ 3 + b ^ 2 = (2 : ℤ) ^ k) : False := by
  set q : ℕ := k / 3 with h46
  have hqo : Odd q := by obtain ⟨t, ht⟩ := hko; exact ⟨(q - 1) / 2, by omega⟩
  have h2b : ¬ (2 : ℤ) ∣ b := fun ⟨s, hs⟩ => by obtain ⟨t, rfl⟩ := hb; omega
  obtain ⟨hp, hbz, hc, hN⟩ := m5 (by omega) h2b (e8 (by decide) (by omega) heq) heq
  obtain ⟨r, ⟨x, y, w⟩, hα⟩ := k6 _ _ _ _ b _ (by obtain ⟨t, rfl⟩ := hb; omega) hp hbz hc hN
  fin_cases r
  · simp only [pow_zero, one_mul, sq, d6] at hα
    have hca : -a = x ^ 2 + 4 * y * w := by have := congrArg C2.a hα; linarith
    have hcb : 0 = 2 * x * y + 2 * w ^ 2 := by have := congrArg C2.b hα; linarith
    have hcc : (2 : ℤ) ^ q = 2 * x * w + y ^ 2 := by have := congrArg C2.c hα; linarith
    have hh : Odd x := e3 (by obtain ⟨t, rfl⟩ := ha; exact ⟨-t - 2 * y * w - 1, by linarith⟩)
    have hxy : x * y = -w ^ 2 := by linarith
    have hw0 : w ≠ 0 := fun h0 => by
      rw [h0] at hxy hcc
      have hx0 : x ≠ 0 := by obtain ⟨t, rfl⟩ := hh; omega
      have hy0 : y = 0 := (mul_eq_zero.mp (by linarith : x * y = 0)).resolve_left hx0
      rw [hy0] at hcc
      have : (0 : ℤ) < (2 : ℤ) ^ q := by positivity
      linarith
    obtain ⟨s, u, v, t, hs, ht, hg, hE, hU, h04⟩ :=
      l7 (y := y) (n := q) hw0 hh hxy fun g _ hgy hgw => e5 (x := (g : ℤ)) (by
        rw [hcc]; exact dvd_add (dvd_mul_of_dvd_right hgw (2 * x)) (by rw [sq]; exact dvd_mul_of_dvd_right hgy y))
    have hssq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> decide
    let σ : ℤ := s * t
    have hσ : σ = 1 ∨ σ = -1 := by rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> decide
    have hl : v * (v ^ 3 + 2 * σ * u ^ 3) = (2 : ℤ) ^ q := by
      rw [hE, hU, h04] at hcc; dsimp only [σ]; linear_combination -hcc - v ^ 4 * hssq
    have h23 : Even v := by
      by_contra h; rw [Int.not_even_iff_odd] at h
      have h31 : Odd ((2 : ℤ) ^ q) := by
        rw [← hl]; exact h.mul (by obtain ⟨r, rfl⟩ := h; exact ⟨4 * r ^ 3 + 6 * r ^ 2 + 3 * r + σ * u ^ 3, by ring⟩)
      obtain ⟨r, hr⟩ := h31; obtain ⟨m, hm⟩ := dvd_pow_self (2 : ℤ) (show q ≠ 0 by omega); omega
    obtain ⟨v1, rfl⟩ := h23
    have h42 : 4 * v1 * (4 * v1 ^ 3 + σ * u ^ 3) = (2 : ℤ) ^ q := by linear_combination hl
    have hq3 : 3 ≤ q := by
      by_contra hlt; have hqeq : q = 1 := by obtain ⟨r, hr⟩ := hqo; omega
      rw [hqeq] at h42; exact (by decide : ¬ (4 : ℤ) ∣ 2) ⟨v1 * (4 * v1 ^ 3 + σ * u ^ 3), by linarith⟩
    have hq2 : (2 : ℤ) ^ q = 4 * (2 : ℤ) ^ (q - 2) := by
      rw [show (4 : ℤ) = 2 ^ 2 by decide, ← pow_add, show 2 + (q - 2) = q by omega]
    exact m4 (v := v1) (c := 2) (e := q - 2) hg hσ (by decide) (by omega) (by norm_num; linarith)
  · simp only [pow_one, sq, d6, eps] at hα
    have hca : -a = -(x ^ 2 + 4 * y * w) + 2 * (2 * x * w + y ^ 2) := by have := congrArg C2.a hα; linarith
    have hcb : 0 = (x ^ 2 + 4 * y * w) - (2 * x * y + 2 * w ^ 2) := by have := congrArg C2.b hα; linarith
    obtain ⟨t, rfl⟩ := ha
    have : -(2 * t + 1) = 2 * (2 * x * w + y ^ 2 - x * y - w ^ 2) := by linarith
    omega

private lemma r8 {a b : ℤ} {k : ℕ} (ha : Odd a) (hb : Odd b) (hk : 2 < k) (hko : Odd k)
    (hk1 : k % 3 = 1) (heq : a ^ 3 + b ^ 2 = (2 : ℤ) ^ k) : a = -17 ∧ b.natAbs = 71 ∧ k = 7 := by
  set q : ℕ := k / 3 with h46
  have hqe : Even q := by obtain ⟨t, ht⟩ := hko; exact ⟨q / 2, by omega⟩
  have hq2 : 2 ≤ q := by obtain ⟨t, ht⟩ := hqe; omega
  have h2b : ¬ (2 : ℤ) ∣ b := fun ⟨s, hs⟩ => by obtain ⟨t, rfl⟩ := hb; omega
  obtain ⟨hp, hbz, hc, hN⟩ := m6 (by omega) h2b (e8 (by decide) (by omega) heq) heq
  obtain ⟨r, ⟨x, y, w⟩, hα⟩ := k6 _ _ _ _ b _ (by obtain ⟨t, rfl⟩ := hb; omega) hp hbz hc hN
  fin_cases r
  · simp only [pow_zero, one_mul, sq, d6] at hα
    have hca : -a = x ^ 2 + 4 * y * w := by have := congrArg C2.a hα; linarith
    have hcb : (2 : ℤ) ^ q = 2 * x * y + 2 * w ^ 2 := by have := congrArg C2.b hα; linarith
    have hcc : 0 = 2 * x * w + y ^ 2 := by have := congrArg C2.c hα; linarith
    have hh : Odd x := e3 (by obtain ⟨t, rfl⟩ := ha; exact ⟨-t - 2 * y * w - 1, by linarith⟩)
    obtain ⟨y1, rfl⟩ : Even y := by
      by_contra h; rw [Int.not_even_iff_odd] at h; have := d2 h
      have : y ^ 2 = 2 * (-(x * w)) := by linarith
      omega
    obtain ⟨w1, rfl⟩ : Even w := by
      by_contra h; rw [Int.not_even_iff_odd] at h; obtain ⟨s, rfl⟩ := h; obtain ⟨t, ht⟩ := hh
      have : 2 * (2 * t + 1) * (2 * s + 1) + (y1 + y1) ^ 2 = 4 * (2 * t * s + t + s + y1 ^ 2) + 2 := by ring
      rw [ht] at hcc; omega
    have hxw : x * w1 = -y1 ^ 2 := by linarith
    have hz4 : (2 : ℤ) ^ q = 4 * (2 : ℤ) ^ (q - 2) := by
      rw [show (4 : ℤ) = 2 ^ 2 by decide, ← pow_add, show 2 + (q - 2) = q by omega]
    have ho : x * y1 + 2 * w1 ^ 2 = (2 : ℤ) ^ (q - 2) := by linarith
    have h40 : y1 ≠ 0 := fun h0 => by
      rw [h0] at hxw ho
      have hx0 : x ≠ 0 := by obtain ⟨t, rfl⟩ := hh; omega
      have hw0 : w1 = 0 := (mul_eq_zero.mp (by linarith : x * w1 = 0)).resolve_left hx0
      rw [hw0] at ho
      have : (0 : ℤ) < (2 : ℤ) ^ (q - 2) := by positivity
      linarith
    obtain ⟨s, u, v, t, hs, ht, hg, hE, h04, h19⟩ :=
      l7 (y := w1) (n := q - 2) h40 hh hxw fun g hgx hgw _ => e5 (x := (g : ℤ)) (by
        rw [← ho]; exact dvd_add (dvd_mul_of_dvd_left hgx y1) (dvd_mul_of_dvd_right (by rw [sq]; exact dvd_mul_of_dvd_right hgw w1) 2))
    have hssq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> decide
    let σ : ℤ := s * t
    have hσ : σ = 1 ∨ σ = -1 := by rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> decide
    have hl : v * (2 * v ^ 3 + σ * u ^ 3) = (2 : ℤ) ^ (q - 2) := by
      rw [hE, h04, h19] at ho; dsimp only [σ]; linear_combination ho - 2 * v ^ 4 * hssq
    have h00 : Odd (2 * v ^ 3 + σ * u ^ 3) := by
      obtain ⟨r, rfl⟩ := hg; rcases hσ with h | h <;> rw [h]
      · exact ⟨v ^ 3 + 4 * r ^ 3 + 6 * r ^ 2 + 3 * r, by ring⟩
      · exact ⟨v ^ 3 - 4 * r ^ 3 - 6 * r ^ 2 - 3 * r - 1, by ring⟩
    by_cases h05 : Even v
    · exfalso
      have hq4 : 4 ≤ q := by
        by_contra hlt; have hqeq : q = 2 := by obtain ⟨r, hr⟩ := hqe; omega
        rw [hqeq, Nat.sub_self, pow_zero] at hl; obtain ⟨r, rfl⟩ := h05
        have : 2 * (r * (2 * (r + r) ^ 3 + σ * u ^ 3)) = 1 := by linear_combination hl
        omega
      exact m4 (c := 1) (e := q - 2) hg hσ (by decide) (by omega) (by norm_num; exact hl)
    · rw [Int.not_even_iff_odd] at h05
      have h51 : Odd ((2 : ℤ) ^ (q - 2)) := by rw [← hl]; exact h05.mul h00
      have hqeq : q = 2 := by
        by_contra hne; obtain ⟨r, hr⟩ := h51; obtain ⟨m, hm⟩ := dvd_pow_self (2 : ℤ) (show q - 2 ≠ 0 by omega); omega
      have hk7 : k = 7 := by omega
      rw [hqeq, Nat.sub_self, pow_zero] at hl
      have hv1 : v = 1 ∨ v = -1 := f8 (n := 0) h05 ⟨2 * v ^ 3 + σ * u ^ 3, by linarith⟩
      have hv2 : v ^ 2 = 1 := by rcases hv1 with rfl | rfl <;> decide
      have hvu3 : v * σ * u ^ 3 = -1 := by linear_combination hl - 2 * (v ^ 2 + 1) * hv2
      have hu1 : u = 1 ∨ u = -1 := by
        have h1 : (u - 1) * (u + 1) * (u ^ 4 + u ^ 2 + 1) = 0 := by
          have hvs : (v * σ) ^ 2 = 1 := by rcases hv1 with rfl | rfl <;> rcases hσ with h | h <;> rw [h] <;> decide
          linear_combination (v * σ * u ^ 3 - 1) * hvu3 - u ^ 6 * hvs
        rcases mul_eq_zero.mp h1 with h2 | h2
        · rcases mul_eq_zero.mp h2 with h | h <;> [left; right] <;> omega
        · exfalso; have : (0 : ℤ) < u ^ 4 + u ^ 2 + 1 := by positivity
          linarith only [h2, this]
      have hu2 : u ^ 2 = 1 := by rcases hu1 with rfl | rfl <;> decide
      have hvu : v * σ * u = -1 := by linear_combination hvu3 - v * σ * u * hu2
      have ha17 : a = -17 := by
        rw [hE, h04, h19] at hca; dsimp only [σ] at hvu
        linear_combination -hca - u ^ 4 * hssq - (u ^ 2 + 1) * hu2 + 16 * v ^ 2 * hvu - 16 * hv2
      have hb71 : b.natAbs = 71 := by
        rw [ha17, hk7] at heq; have := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : b ^ 2 = 71 ^ 2); omega
      exact ⟨ha17, hb71, hk7⟩
  · simp only [pow_one, sq, d6, eps] at hα
    have hca : -a = -(x ^ 2 + 4 * y * w) + 2 * (2 * x * w + y ^ 2) := by have := congrArg C2.a hα; linarith
    have hcb : (2 : ℤ) ^ q = (x ^ 2 + 4 * y * w) - (2 * x * y + 2 * w ^ 2) := by have := congrArg C2.b hα; linarith
    obtain ⟨t, rfl⟩ := ha; obtain ⟨m, hm⟩ := dvd_pow_self (2 : ℤ) (show q ≠ 0 by omega)
    have : -(2 * t + 1) + 2 * m = 2 * (2 * x * w + y ^ 2 - x * y - w ^ 2) := by linarith
    omega

private lemma h5 {A B r : ℤ} {q : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hAe : Even A) (hBe : Even B) (hr : Odd r) (hq : 1 ≤ q)
    (hf : A * B = (2 : ℤ) ^ (q + 2)) (hsum : A + B = 4 * r) :
    3 ≤ q ∧ 2 ≤ (2 : ℤ) ^ (q - 2) ∧
      ((A = 4 ∧ B = 4 * (2 : ℤ) ^ (q - 2)) ∨ (A = 4 * (2 : ℤ) ^ (q - 2) ∧ B = 4)) := by
  have hpow : ∀ {X Y : ℤ}, 0 < X → Even X → X * Y = (2 : ℤ) ^ (q + 2) → ∃ i : ℕ, 1 ≤ i ∧ X = (2 : ℤ) ^ i := fun {X Y} hX hXe hXY => by
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (e5 ⟨Y, hXY.symm⟩)
    have hXi : X = (2 : ℤ) ^ i := by rw [← Int.natAbs_of_nonneg hX.le, hi]; push_cast; rfl
    exact ⟨i, by cases i with | zero => rw [hXi, pow_zero] at hXe; obtain ⟨t, ht⟩ := hXe; omega | succ _ => omega, hXi⟩
  obtain ⟨i, hi1, hAi⟩ := hpow hA hAe hf; obtain ⟨j, hj1, hBj⟩ := hpow (Y := A) hB hBe (by linarith)
  have hij : i + j = q + 2 := Nat.pow_right_injective (by decide : 1 < 2)
    (by exact_mod_cast (by rw [pow_add, ← hAi, ← hBj, hf] : (2 : ℤ) ^ (i + j) = (2 : ℤ) ^ (q + 2)))
  have hne1 : ∀ {u v : ℕ}, u + v = q + 2 → (2 : ℤ) ^ u + (2 : ℤ) ^ v = 4 * r → u ≠ 1 := fun {u v} huv hs h1 => by
    obtain ⟨m, hm⟩ : (4 : ℤ) ∣ (2 : ℤ) ^ v := (show (4 : ℤ) = 2 ^ 2 by decide) ▸ pow_dvd_pow (2 : ℤ) (by omega)
    rw [h1] at hs; omega
  have h76 : i ≠ 1 := hne1 hij (by rwa [← hAi, ← hBj])
  have h75 : j ≠ 1 := hne1 (u := j) (v := i) (by omega) (by rw [add_comm, ← hAi, ← hBj]; exact hsum)
  have hij2 : i = 2 ∨ j = 2 := by
    by_contra hne
    obtain ⟨s, hs⟩ : (8 : ℤ) ∣ A := by rw [hAi]; exact (show (8 : ℤ) = 2 ^ 3 by decide) ▸ pow_dvd_pow (2 : ℤ) (by omega)
    obtain ⟨t, ht⟩ : (8 : ℤ) ∣ B := by rw [hBj]; exact (show (8 : ℤ) = 2 ^ 3 by decide) ▸ pow_dvd_pow (2 : ℤ) (by omega)
    obtain ⟨m, rfl⟩ := hr; omega
  have hq3 : 3 ≤ q := by
    by_contra hlt; have h22 : i = 2 ∧ j = 2 := by omega
    rw [h22.1] at hAi; rw [h22.2] at hBj; obtain ⟨m, rfl⟩ := hr; omega
  have hzq : (2 : ℤ) ^ q = 4 * (2 : ℤ) ^ (q - 2) := by
    rw [show (4 : ℤ) = 2 ^ 2 by decide, ← pow_add, show 2 + (q - 2) = q by omega]
  refine ⟨hq3, by exact_mod_cast (show 2 ^ 1 ≤ 2 ^ (q - 2) from Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)), ?_⟩
  rcases hij2 with h2 | h2
  · left; exact ⟨by rw [hAi, h2]; rfl, by rw [hBj, show j = q by omega, hzq]⟩
  · right; exact ⟨by rw [hAi, show i = q by omega, hzq], by rw [hBj, h2]; rfl⟩

private lemma w0 {x y : ℤ} (h : Odd (x * y)) : Odd y := by
  by_contra he; rw [Int.not_odd_iff_even] at he; obtain ⟨t, rfl⟩ := he; obtain ⟨m, hm⟩ := h
  have : x * (t + t) = 2 * (x * t) := by ring
  omega

private lemma r9a (hk3 : ∀ {a b : ℤ}, Odd a → Odd b → a ^ 3 + b ^ 2 = 8 → a = -1 ∧ b.natAbs = 3)
    {a b z : ℤ} {q : ℕ} (ha : Odd a) (hb : Odd b) (hq1 : 1 ≤ q) (hz : z = (2 : ℤ) ^ q)
    (heq : a ^ 3 + b ^ 2 = (2 : ℤ) ^ (3 * q)) (hfac : (z - a) * (z ^ 2 + z * a + a ^ 2) = b ^ 2)
    (hH : 0 < z ^ 2 + z * a + a ^ 2) (hJ : 0 < z - a) (h03 : (2 : ℤ) ∣ z)
    (hD : Odd (z - a)) (hQ : z ^ 2 + z * a + a ^ 2 = (z - a) * (-a - 2 * z) + 3 * z ^ 2)
    (h3 : (3 : ℤ) ∣ z - a) : a = -1 ∧ b.natAbs = 3 ∧ 3 * q = 3 := by
  obtain ⟨x, hx⟩ := h3
  obtain ⟨y, hy⟩ : (3 : ℤ) ∣ (z ^ 2 + z * a + a ^ 2) := by rw [hQ, hx]; exact ⟨x * (-a - 2 * z) + z ^ 2, by ring⟩
  obtain ⟨b1, rfl⟩ : (3 : ℤ) ∣ b := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨3 * x * y, by rw [← hfac, hx, hy]; ring⟩
  have ho : x * y = b1 ^ 2 := by nlinarith [hfac, hx, hy]
  have hh : Odd x := ⟨(x - 1) / 2, by obtain ⟨t, ht⟩ := hD; omega⟩
  have h52 : y = z ^ 2 - 3 * z * x + 3 * x ^ 2 := by
    have : 3 * y = 3 * (z ^ 2 - 3 * z * x + 3 * x ^ 2) := by rw [← hy, show a = z - 3 * x by linarith]; ring
    linarith
  have h10 : IsCoprime x y := f9 (q := 2 * q) hh fun g hgx hgy => by
    have hgz2 : (g : ℤ) ∣ (2 : ℤ) ^ (2 * q) := by
      rw [show (2 : ℤ) ^ (2 * q) = z ^ 2 by rw [hz, ← pow_mul, mul_comm],
        show z ^ 2 = y + 3 * z * x - 3 * x ^ 2 by linarith]
      exact dvd_sub (dvd_add hgy (dvd_mul_of_dvd_right hgx (3 * z)))
        (dvd_mul_of_dvd_right (by rw [sq]; exact dvd_mul_of_dvd_right hgx x) 3)
    exact e5 hgz2
  obtain ⟨u, v, hu0, hv0, rfl, rfl⟩ := d0 (n := 2) ⟨1, rfl⟩ (by decide) (by omega) (by omega) h10 ho
  have hg : Odd u := e3 hh
  have hK : Odd v := e3 (w0 (by rw [ho]; exact (w0 hb).pow))
  have hT : IsCoprime u v := by obtain ⟨s, t, hst⟩ := h10; exact ⟨s * u, t * v, by linear_combination hst⟩
  set W : ℤ := 2 * z - 3 * u ^ 2
  have hC : (2 * v - W) * (2 * v + W) = 3 * u ^ 4 := by dsimp only [W]; linear_combination 4 * h52
  have h24 : 0 < u ^ 4 := by positivity
  have hY : 0 < 2 * v + W := by
    have : W ^ 2 < (2 * v) ^ 2 := by linarith
    nlinarith [hv0]
  have h13 : 0 < 2 * v - W := by nlinarith [hC, h24, hY]
  have h74 : W % 4 = 1 := by have := d2 hg; obtain ⟨s, hs⟩ := h03; dsimp only [W]; omega
  have h72 : (2 * v) % 4 = 2 := by obtain ⟨t, rfl⟩ := hK; omega
  have h26 : IsCoprime W v := by
    rw [Int.isCoprime_iff_gcd_eq_one]; set g := Int.gcd W v
    have hgW := Int.gcd_dvd_left W v; have hgv := Int.gcd_dvd_right W v
    have hg3 : ¬ (3 : ℤ) ∣ (g : ℤ) := fun h3g => (by decide : ¬ (3 : ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow
      (by rw [pow_succ, mul_comm, ← hz, show 2 * z = W + 3 * u ^ 2 by dsimp [W]; ring]; exact dvd_add (h3g.trans hgW) ⟨u ^ 2, rfl⟩ : (3 : ℤ) ∣ (2 : ℤ) ^ (q + 1)))
    have hgu4 : (g : ℤ) ∣ u ^ 4 := (Int.prime_three.coprime_iff_not_dvd.mpr hg3).symm.dvd_of_dvd_mul_left
      (by rw [← hC]; exact dvd_mul_of_dvd_left (dvd_sub (dvd_mul_of_dvd_right hgv 2) hgW) _)
    obtain ⟨s, t, hst⟩ := hT.pow_left (m := 4)
    have hg1 : (g : ℤ) ∣ 1 := by rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hgu4 s) (dvd_mul_of_dvd_right hgv t)
    exact Nat.eq_one_of_dvd_one (by simpa using Int.natAbs_dvd_natAbs.mpr hg1)
  obtain ⟨s, r, hs0, hr0, hV, hW⟩ :=
    j5 (n := 4) ⟨2, rfl⟩ (by decide) h13 hY (k5 ⟨(W - 1) / 2, by omega⟩ h26) (by omega) hC
  have h17 : r * s = u := by
    have h3 : 3 * (r * s) ^ 4 = 3 * u ^ 4 := by rw [← hC, hV, hW]; ring
    have h4 : (r * s) ^ 4 = u ^ 4 := by linarith
    have h2 : (r * s) ^ 2 = u ^ 2 :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination h4 : ((r * s) ^ 2) ^ 2 = (u ^ 2) ^ 2)).resolve_right (by nlinarith [sq_pos_of_pos hu0])
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h2).resolve_right (by nlinarith [mul_pos hr0 hs0])
  have hS : Odd s := w0 (by rwa [h17])
  have hO : Odd r := w0 (by rwa [mul_comm, h17])
  have h4z : 4 * z = 3 * r ^ 4 + 6 * r ^ 2 * s ^ 2 - s ^ 4 := by
    have : 4 * z = 2 * W + 6 * (r * s) ^ 2 := by rw [h17]; dsimp only [W]; ring
    linear_combination this + (by linarith : 2 * W = 3 * r ^ 4 - s ^ 4)
  have h48 : (3 * r ^ 4 + 6 * r ^ 2 * s ^ 2 - s ^ 4) % 16 = 8 := by
    have := k0 hO; have := k0 hS
    have : (r ^ 2 * s ^ 2) % 8 = 1 := by rw [Int.mul_emod, d2 hO, d2 hS]; decide
    have : 3 * r ^ 4 + 6 * r ^ 2 * s ^ 2 - s ^ 4 = 3 * r ^ 4 + 6 * (r ^ 2 * s ^ 2) - s ^ 4 := by ring
    omega
  have hqeq : q = 1 := by
    by_contra hne
    have h16 : (16 : ℤ) ∣ 4 * z := by
      rw [show 4 * z = (2 : ℤ) ^ (q + 2) by rw [hz, pow_add]; ring]
      exact (show (16 : ℤ) = 2 ^ 4 by decide) ▸ pow_dvd_pow (2 : ℤ) (by omega)
    have h0 := Int.emod_eq_zero_of_dvd h16
    rw [h4z, h48] at h0; exact (by decide : (8 : ℤ) ≠ 0) h0
  rw [hqeq] at heq ⊢; obtain ⟨ha1, hb3⟩ := hk3 ha hb (by norm_num at heq; exact heq); exact ⟨ha1, hb3, rfl⟩

private lemma r9b {a b z : ℤ} {q : ℕ} (hb : Odd b) (hq1 : 1 ≤ q) (hz : z = (2 : ℤ) ^ q)
    (heq : a ^ 3 + b ^ 2 = (2 : ℤ) ^ (3 * q)) (hfac : (z - a) * (z ^ 2 + z * a + a ^ 2) = b ^ 2)
    (hH : 0 < z ^ 2 + z * a + a ^ 2) (hJ : 0 < z - a)
    (hD : Odd (z - a)) (_ : z ^ 2 + z * a + a ^ 2 = (z - a) * (-a - 2 * z) + 3 * z ^ 2)
    (h3 : ¬ (3 : ℤ) ∣ z - a) : a = 7 ∧ b.natAbs = 13 ∧ 3 * q = 9 := by
  have h09 : IsCoprime (z - a) (z ^ 2 + z * a + a ^ 2) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; set g := Int.gcd (z - a) (z ^ 2 + z * a + a ^ 2)
    have hg1 := Int.gcd_dvd_left (z - a) (z ^ 2 + z * a + a ^ 2); have hg2 := Int.gcd_dvd_right (z - a) (z ^ 2 + z * a + a ^ 2)
    have h50 : Odd (g : ℤ) := by
      rw [← Int.not_even_iff_odd]; intro ⟨m, hm⟩
      obtain ⟨c, hc⟩ := dvd_trans (⟨m, by omega⟩ : (2 : ℤ) ∣ (g : ℤ)) hg1; obtain ⟨t, ht⟩ := hD; omega
    have hgz2 : (g : ℤ) ∣ (2 : ℤ) ^ (2 * q) := by
      rw [show (2 : ℤ) ^ (2 * q) = z ^ 2 by rw [hz, ← pow_mul, mul_comm]]
      exact (Int.prime_three.coprime_iff_not_dvd.mpr fun h3g => h3 (h3g.trans hg1)).symm.dvd_of_dvd_mul_left
        (by rw [show 3 * z ^ 2 = (z ^ 2 + z * a + a ^ 2) - (z - a) * (-a - 2 * z) by ring]; exact dvd_sub hg2 (dvd_mul_of_dvd_left hg1 _))
    have := f8 h50 hgz2; omega
  obtain ⟨u, v, hu0, hv0, h06, hl⟩ := d0 (n := 2) ⟨1, rfl⟩ (by decide) hJ hH h09 hfac
  have hg : Odd u := e3 (by rwa [← h06])
  have hK : Odd v := e3 (w0 (x := u ^ 2) (by rw [← h06, ← hl, hfac]; exact hb.pow))
  have hT : IsCoprime u v := by obtain ⟨s, t, hst⟩ := h09; exact ⟨s * u, t * v, by linear_combination hst - s * h06 - t * hl⟩
  have hC : (2 * v - u ^ 2) * (2 * v + u ^ 2) = 3 * (2 * z - u ^ 2) ^ 2 := by
    have hv2 : v ^ 2 = z ^ 2 + z * (z - u ^ 2) + (z - u ^ 2) ^ 2 := by rw [← hl, show a = z - u ^ 2 by linarith]
    linear_combination 4 * hv2
  have : 2 * z - u ^ 2 ≠ 0 := by have := d2 hg; omega
  have h38 : 0 < 2 * v + u ^ 2 := by positivity
  have h71 : 0 < 2 * v - u ^ 2 := by
    have h0 : 0 < 3 * (2 * z - u ^ 2) ^ 2 := by positivity
    nlinarith only [hC, h38, h0]
  obtain ⟨s, r, hs0, hr0, hV, hW⟩ := j5 (n := 2) ⟨1, rfl⟩ (by decide) h71 h38
    (k5 hg.pow hT.pow_left) (by have := d2 hg; obtain ⟨t, rfl⟩ := hK; omega) hC
  have h2u2 : 2 * u ^ 2 = 3 * r ^ 2 - s ^ 2 := by linarith
  have h44 : (2 * z - u ^ 2) ^ 2 = (r * s) ^ 2 := by
    have : 3 * (2 * z - u ^ 2) ^ 2 = 3 * (r * s) ^ 2 := by rw [← hC, hV, hW]; ring
    linarith
  have h25 : Odd r ∧ Odd s := by
    rcases Int.even_or_odd r with ⟨m, rfl⟩ | hr <;> rcases Int.even_or_odd s with ⟨n, rfl⟩ | hs
    · exfalso; have := d2 hg
      have : 2 * u ^ 2 = 4 * (3 * m ^ 2 - n ^ 2) := by linear_combination h2u2
      omega
    · exfalso; have := d2 hs
      have : s ^ 2 = 12 * m ^ 2 - 2 * u ^ 2 := by linear_combination h2u2
      omega
    · exfalso; have := d2 hr
      have : 3 * r ^ 2 = 2 * u ^ 2 + 4 * n ^ 2 := by linear_combination -h2u2
      omega
    · exact ⟨hr, hs⟩
  obtain ⟨hO, hS⟩ := h25; have ⟨mr, hmr⟩ := hO; have ⟨ms, hms⟩ := hS
  have h12 : 4 * z = (2 : ℤ) ^ (q + 2) := by rw [hz, pow_add]; ring
  set X : ℤ := (2 : ℤ) ^ (q - 2) with h02
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h44 with h58 | h49
  · have hf : (3 * r - s) * (r + s) = (2 : ℤ) ^ (q + 2) := by linear_combination h12 - 2 * h58 - h2u2
    have h57 : 0 < 3 * r - s := by
      have h0 : (0 : ℤ) < (2 : ℤ) ^ (q + 2) := by positivity
      nlinarith only [hf, h0, hr0, hs0]
    obtain ⟨hq3, hX2, hP⟩ := h5 h57 (by omega)
      ⟨3 * mr - ms + 1, by rw [hmr, hms]; ring⟩ ⟨mr + ms + 1, by rw [hmr, hms]; ring⟩ hO hq1 hf (by ring)
    rw [← h02] at hX2 hP
    rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have huX : 2 * u ^ 2 = -6 * X ^ 2 + 12 * X + 2 := by
        rw [show r = X + 1 by linarith, show s = 3 * X - 1 by linarith] at h2u2; linear_combination h2u2
      have : X ≤ 2 := by
        by_contra hgt
        have hX3 : 3 ≤ X := by omega
        nlinarith only [huX, sq_pos_of_pos hu0, hX3]
      have h36 : X = 2 := by omega
      have hqeq : q = 3 := by
        have hX2N : (2 : ℤ) ^ (q - 2) = 2 := by rw [← h02]; exact h36
        have := Nat.pow_right_injective (by decide : 1 < 2) (by exact_mod_cast hX2N : (2 : ℕ) ^ (q - 2) = 2 ^ 1)
        omega
      have hu1 : u = 1 := by rw [h36] at huX; nlinarith only [huX, hu0]
      have ha7 : a = 7 := by rw [hu1, show z = 8 by rw [hz, hqeq]; decide] at h06; linarith
      have hb13 : b.natAbs = 13 := by
        rw [ha7, hqeq] at heq; norm_num at heq
        have := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : b ^ 2 = 13 ^ 2); omega
      exact ⟨ha7, hb13, by omega⟩
    · exfalso; have : X = 2 := by omega
      rw [show r = 3 by linarith, show s = 1 by linarith] at h2u2; norm_num at h2u2
      have hu13 : u ^ 2 = 13 := by linarith
      rcases (by omega : u ≤ 3 ∨ 4 ≤ u) with h | h <;> nlinarith only [hu13, hu0, h]
  · exfalso
    have hf : (3 * r + s) * (r - s) = (2 : ℤ) ^ (q + 2) := by linear_combination h12 - 2 * h49 - h2u2
    have h56 : 0 < r - s := by
      have h0 : (0 : ℤ) < (2 : ℤ) ^ (q + 2) := by positivity
      nlinarith only [hf, h0, hr0, hs0]
    obtain ⟨hq3, hX2, hP⟩ := h5 (by omega) h56
      ⟨3 * mr + ms + 2, by rw [hmr, hms]; ring⟩ ⟨mr - ms, by rw [hmr, hms]; ring⟩ hO hq1 hf (by ring)
    rw [← h02] at hX2 hP
    rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · have hX4 : 4 ≤ X := by omega
      have huX : (X + 3 - u) * (X + 3 + u) = 12 := by
        have h2 : 2 * ((X + 3 - u) * (X + 3 + u)) = 24 := by
          rw [show r = X + 1 by linarith, show s = X - 3 by linarith] at h2u2; linear_combination -h2u2
        linarith
      have : 0 < X + 3 - u := by nlinarith only [huX, hu0, hX4]
      have : X + 3 - u < 2 := by nlinarith only [huX, hu0, hX4]
      have hd : X + 3 - u = 1 := by omega
      rw [hd, one_mul] at huX; omega

private lemma r9 (hk3 : ∀ {a b : ℤ}, Odd a → Odd b → a ^ 3 + b ^ 2 = 8 → a = -1 ∧ b.natAbs = 3)
    {a b : ℤ} {k : ℕ} (ha : Odd a) (hb : Odd b) (hk : 2 < k) (_ : Odd k) (hk0 : 3 ∣ k)
    (heq : a ^ 3 + b ^ 2 = (2 : ℤ) ^ k) :
    (a = 7 ∧ b.natAbs = 13 ∧ k = 9) ∨ (a = -1 ∧ b.natAbs = 3 ∧ k = 3) := by
  obtain ⟨q, rfl⟩ := hk0; have hq1 : 1 ≤ q := by omega
  set z : ℤ := (2 : ℤ) ^ q with hz
  have hfac : (z - a) * (z ^ 2 + z * a + a ^ 2) = b ^ 2 := by
    have : (2 : ℤ) ^ (3 * q) = z ^ 3 := by rw [hz, mul_comm, pow_mul]
    linear_combination -heq + this
  have h39 : 0 < z := by positivity
  have hH : 0 < z ^ 2 + z * a + a ^ 2 := by
    have : 4 * (z ^ 2 + z * a + a ^ 2) = (2 * a + z) ^ 2 + 3 * z ^ 2 := by ring
    nlinarith [sq_nonneg (2 * a + z), sq_pos_of_pos h39]
  have h27 : 0 < b ^ 2 := by
    have : b ≠ 0 := by obtain ⟨t, rfl⟩ := hb; omega
    positivity
  have hJ : 0 < z - a := by nlinarith [hfac, hH, h27]
  have h03 : (2 : ℤ) ∣ z := dvd_pow_self (2 : ℤ) (by omega)
  have hD : Odd (z - a) := by obtain ⟨s, hs⟩ := h03; obtain ⟨t, rfl⟩ := ha; exact ⟨s - t - 1, by omega⟩
  have hQ : z ^ 2 + z * a + a ^ 2 = (z - a) * (-a - 2 * z) + 3 * z ^ 2 := by ring
  by_cases h3 : (3 : ℤ) ∣ z - a
  · exact Or.inr (r9a hk3 ha hb hq1 hz heq hfac hH hJ h03 hD hQ h3)
  · exact Or.inl (r9b hb hq1 hz heq hfac hH hJ hD hQ h3)

private lemma q8
    (hk3 : ∀ {a b : ℤ}, Odd a → Odd b → a ^ 3 + b ^ 2 = 8 → a = -1 ∧ b.natAbs = 3)
    {a b : ℤ} {k : ℕ} (ha : Odd a) (hb : Odd b) (hk : 2 < k) (heq : a ^ 3 + b ^ 2 = (2 : ℤ) ^ k) :
    (a = 7 ∧ b.natAbs = 13 ∧ k = 9) ∨ (a = -1 ∧ b.natAbs = 3 ∧ k = 3) ∨
      (a = -17 ∧ b.natAbs = 71 ∧ k = 7) := by
  rcases Nat.even_or_odd k with hev | hko
  · exact False.elim (s3 hb hk hev heq)
  · rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
    · rcases r9 hk3 ha hb hk hko (Nat.dvd_of_mod_eq_zero h0) heq with h9 | h3
      · exact Or.inl h9
      · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (r8 ha hb hk hko h1 heq))
    · exact False.elim (r7 ha hb hk hko h2 heq)

-- ============================================================================
-- Part 3 (Cert A): Odd a → Odd b → a^3 + b^2 = 8 → a = -1 ∧ b.natAbs = 3
-- Zsqrtd 2 descent → OK3 = ℤ[1, t, (t + t^2)/2] (t^3 = 3t + 6) → p = 29 Skolem
-- ============================================================================

private lemma l5 : ∀ n : ℕ, ∀ x : Zsqrtd 2, x.re.natAbs = n → x.norm = 0 → x = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hxn hN
    rw [Zsqrtd.norm_def] at hN
    by_cases hx0 : x.re = 0
    · have hy0 : x.im = 0 := by nlinarith
      exact Zsqrtd.ext hx0 hy0
    · have h2r : (2 : ℤ) ∣ x.re :=
        Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨x.im * x.im, by linarith⟩
      obtain ⟨r', hr'⟩ := h2r
      have h2i : (2 : ℤ) ∣ x.im :=
        Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨r' * r', by rw [hr'] at hN; linarith⟩
      obtain ⟨i', hi'⟩ := h2i
      have hx' : (⟨r', i'⟩ : Zsqrtd 2) = 0 := ih r'.natAbs (by omega) ⟨r', i'⟩ rfl
        (by rw [Zsqrtd.norm_def]; rw [hr', hi'] at hN; linarith)
      have : r' = 0 := congrArg Zsqrtd.re hx'
      omega

private lemma t2 (x y : Zsqrtd 2) (hy : y ≠ 0) :
    ∃ q : Zsqrtd 2, (x - y * q).norm.natAbs < y.norm.natAbs := by
  set m := y.norm.natAbs
  have hmp : 0 < m := Int.natAbs_pos.mpr fun h => hy (l5 _ y rfl h)
  let s : ℤ := if 0 < y.norm then 1 else -1
  have hsy : y.norm * s = m := by dsimp [s, m]; rcases Int.natAbs_eq y.norm with h | h <;> split_ifs <;> omega
  let e := x * star y; let q : Zsqrtd 2 := ⟨s * e.re.bdiv m, s * e.im.bdiv m⟩
  let r0 : ℤ := e.re.bmod m; let r1 : ℤ := e.im.bmod m
  have hb : ∀ z : ℤ, 4 * (z.bmod m) ^ 2 ≤ (m : ℤ) ^ 2 := fun z => by
    have h1 : -(m : ℤ) ≤ 2 * z.bmod m ∧ 2 * z.bmod m ≤ m := by
      have := Int.le_bmod (x := z) hmp; have := Int.bmod_le (x := z) hmp; omega
    nlinarith [h1.1, h1.2]
  have hmul : (x - y * q) * star y = ⟨r0, r1⟩ := by
    rw [show (x - y * q) * star y = e - (y.norm : Zsqrtd 2) * q by dsimp [e]; rw [sub_mul, mul_right_comm, ← Zsqrtd.norm_eq_mul_conj]]
    exact Zsqrtd.ext
      (by simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
          dsimp only [q, r0]; rw [Int.bmod_eq_self_sub_mul_bdiv]; linear_combination -(e.re.bdiv m) * hsy)
      (by simp only [Zsqrtd.im_sub, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
          dsimp only [q, r1]; rw [Int.bmod_eq_self_sub_mul_bdiv]; linear_combination -(e.im.bdiv m) * hsy)
  have hlt : (r0 ^ 2 - 2 * r1 ^ 2).natAbs < m ^ 2 := by
    have hm2 : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
    have : -((m : ℤ) ^ 2) < r0 ^ 2 - 2 * r1 ^ 2 ∧ r0 ^ 2 - 2 * r1 ^ 2 < (m : ℤ) ^ 2 := ⟨by nlinarith [hb e.re, hb e.im], by nlinarith [hb e.re, hb e.im]⟩
    have : (r0 ^ 2 - 2 * r1 ^ 2).natAbs < ((m : ℤ) ^ 2).natAbs := by omega
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  have hn : (x - y * q).norm.natAbs * m = (r0 ^ 2 - 2 * r1 ^ 2).natAbs := by
    have h := congrArg (fun z : Zsqrtd 2 => z.norm.natAbs) hmul
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, Int.natAbs_mul, show (⟨r0, r1⟩ : Zsqrtd 2).norm = r0 ^ 2 - 2 * r1 ^ 2 by rw [Zsqrtd.norm_def]; ring] at h
    exact h
  rw [← hn, sq] at hlt; exact ⟨q, Nat.lt_of_mul_lt_mul_right hlt⟩

private noncomputable instance : EuclideanDomain (Zsqrtd 2) := by
  let q (x y : Zsqrtd 2) : Zsqrtd 2 := if h : y = 0 then 0 else (t2 x y h).choose
  exact {
    quotient := q, quotient_zero := fun _ => dif_pos rfl
    remainder := fun x y => x - y * q x y, quotient_mul_add_remainder_eq := fun _ _ => by ring
    r := fun x y => x.norm.natAbs < y.norm.natAbs, r_wellFounded := (measure fun x : Zsqrtd 2 => x.norm.natAbs).wf
    remainder_lt := fun x y hy => by simp only [q, dif_neg hy]; exact (t2 x y hy).choose_spec
    mul_left_not_lt := fun x y hy => by
      rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      have hpos : 1 ≤ y.norm.natAbs := Int.natAbs_pos.mpr fun h => hy (l5 _ y rfl h)
      exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left x.norm.natAbs hpos)
  }

private lemma p8 (u : Zsqrtd 2) (hu : u.norm = 1 ∨ u.norm = -1) :
    ∃ (ε v : Zsqrtd 2), (ε = 1 ∨ ε = ⟨3, 2⟩ ∨ ε = ⟨3, -2⟩) ∧ u = ε * v ^ 3 := by
  let r : ℝ := Real.sqrt 2
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h79 : (7 : ℝ) / 5 < r := by nlinarith [Real.sqrt_nonneg 2]
  have h80 : r < (3 : ℝ) / 2 := by nlinarith [Real.sqrt_nonneg 2]
  let φ : Zsqrtd 2 →+* ℝ := {
    toFun := fun x => (x.re : ℝ) + x.im * r, map_one' := by simp, map_zero' := by simp
    map_add' := fun x y => by simp only [Zsqrtd.re_add, Zsqrtd.im_add]; push_cast; ring
    map_mul' := fun x y => by simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; push_cast; linear_combination -((x.im : ℝ) * y.im) * hr2
  }
  have hφψ : ∀ x : Zsqrtd 2, φ x * ((x.re : ℝ) - x.im * r) = (x.norm : ℝ) := fun x => by
    dsimp [φ]; rw [Zsqrtd.norm_def]; push_cast; linear_combination -((x.im : ℝ) ^ 2) * hr2
  let η : Zsqrtd 2 := ⟨1, 1⟩; let ηI : Zsqrtd 2 := ⟨-1, 1⟩
  have hη_inv : η * ηI = 1 := Zsqrtd.ext (by decide) (by decide)
  have hbox : ∀ w : Zsqrtd 2, (w.norm = 1 ∨ w.norm = -1) → 1 ≤ φ w → φ w < φ η → w = 1 := fun w hw hlo hhi => by
    have hψb : -1 ≤ (w.re : ℝ) - w.im * r ∧ (w.re : ℝ) - w.im * r ≤ 1 := by
      have h1 := hφψ w; rcases hw with h | h <;> rw [h] at h1 <;> push_cast at h1 <;> exact ⟨by nlinarith, by nlinarith⟩
    dsimp [φ, η] at hlo hhi; push_cast at hhi
    have h1 : (-1 : ℤ) < w.re := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
    have h2 : w.re < 2 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
    have h3 : (-1 : ℤ) < w.im := (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith)
    have h4 : w.im < 2 := (Int.cast_lt (R := ℝ)).mp (by push_cast; nlinarith)
    rcases (by omega : w.re = 0 ∨ w.re = 1) with hre | hre <;>
      rcases (by omega : w.im = 0 ∨ w.im = 1) with him | him <;>
      try (exfalso; rw [Zsqrtd.norm_def, hre, him] at hw; omega)
    · exact Zsqrtd.ext hre him
    · exfalso; rw [hre, him] at hhi; push_cast at hhi; linarith
  have hpos : ∀ w : Zsqrtd 2, (w.norm = 1 ∨ w.norm = -1) → 0 < φ w →
      ∃ (ε v : Zsqrtd 2), (ε = 1 ∨ ε = ⟨3, 2⟩ ∨ ε = ⟨3, -2⟩) ∧ w = ε * v ^ 3 := fun w hw h0 => by
    obtain ⟨n, m, hnm⟩ := k9 φ η ηI hη_inv (by dsimp [φ, η]; push_cast; linarith) (fun z => z.norm = 1 ∨ z.norm = -1)
      (Or.inr (by decide)) (Or.inr (by decide))
      (fun a b ha hb => by rw [Zsqrtd.norm_mul]; rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rw [h1, h2] <;> decide)
      hbox w hw h0
    let N : ℕ := m + 2 * n
    have hN : w = η ^ (N % 3) * (η ^ (N / 3) * ηI ^ n) ^ 3 := by
      have hηI_eq : ηI = η ^ 2 * ηI ^ 3 := by
        rw [show η ^ 2 * ηI ^ 3 = (η * ηI) ^ 2 * ηI by ring, hη_inv, one_pow, one_mul]
      conv_lhs =>
        rw [hnm, hηI_eq, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add,
          show m + 2 * n = N % 3 + 3 * (N / 3) by dsimp [N]; omega, pow_add, mul_comm 3 (N / 3), pow_mul,
          mul_comm 3 n, pow_mul, mul_assoc, ← mul_pow]
    rcases (by omega : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2) with h | h | h
    · exact ⟨1, η ^ (N / 3) * ηI ^ n, Or.inl rfl, by rw [hN, h, pow_zero]⟩
    · exact ⟨⟨3, -2⟩, η * (η ^ (N / 3) * ηI ^ n), Or.inr (Or.inr rfl), by
        rw [hN, h, pow_one, mul_pow]; nth_rw 1 [show η = ⟨3, -2⟩ * η ^ 3 from Zsqrtd.ext (by decide) (by decide)]; ring⟩
    · exact ⟨⟨3, 2⟩, η ^ (N / 3) * ηI ^ n, Or.inr (Or.inl rfl), by rw [hN, h, show η ^ 2 = ⟨3, 2⟩ from Zsqrtd.ext (by decide) (by decide)]⟩
  have hφ_ne : φ u ≠ 0 := fun h0 => by
    have := hφψ u; rw [h0, zero_mul] at this; rcases hu with h1 | h1 <;> rw [h1] at this <;> norm_num at this
  rcases lt_or_gt_of_ne hφ_ne with hneg | hgt
  · obtain ⟨ε, v, hε, hv⟩ := hpos (-u) (by rwa [Zsqrtd.norm_neg]) (by rw [map_neg]; linarith)
    exact ⟨ε, -v, hε, by rw [show u = -(-u) by ring, hv]; ring⟩
  · exact hpos u hu hgt

private structure O3 where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

private lemma f2 {x y : O3} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; cases ha; cases hb; cases hc; rfl

private instance : Zero O3 := ⟨⟨0, 0, 0⟩⟩
private instance : One O3 := ⟨⟨1, 0, 0⟩⟩
private instance : Add O3 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
private instance : Neg O3 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
private instance : Mul O3 :=
  ⟨fun x y => ⟨x.a * y.a + 3 * (x.b * y.c + x.c * y.b) + 3 * x.c * y.c,
    x.a * y.b + x.b * y.a - x.b * y.b + (x.b * y.c + x.c * y.b) + 2 * x.c * y.c,
    x.a * y.c + x.c * y.a + 2 * x.b * y.b + (x.b * y.c + x.c * y.b) + 2 * x.c * y.c⟩⟩

private lemma p0 : (0 : O3) = ⟨0, 0, 0⟩ := rfl
private lemma l2 : (1 : O3) = ⟨1, 0, 0⟩ := rfl
private lemma d3 (x y : O3) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩ := rfl
private lemma s7 (x : O3) : -x = ⟨-x.a, -x.b, -x.c⟩ := rfl
private lemma f5 (x y : O3) : x * y =
    ⟨x.a * y.a + 3 * (x.b * y.c + x.c * y.b) + 3 * x.c * y.c,
     x.a * y.b + x.b * y.a - x.b * y.b + (x.b * y.c + x.c * y.b) + 2 * x.c * y.c,
     x.a * y.c + x.c * y.a + 2 * x.b * y.b + (x.b * y.c + x.c * y.b) + 2 * x.c * y.c⟩ := rfl

private instance : CommRing O3 where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by simp only [d3, O3.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  zero_add := fun ⟨_, _, _⟩ => by simp [p0, d3]
  add_zero := fun ⟨_, _, _⟩ => by simp [p0, d3]
  neg_add_cancel _ := by simp only [p0, d3, s7, O3.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  add_comm _ _ := by simp only [d3, O3.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  left_distrib _ _ _ := by simp only [d3, f5, O3.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  right_distrib _ _ _ := by simp only [d3, f5, O3.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  zero_mul _ := by simp only [p0, f5, O3.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  mul_zero _ := by simp only [p0, f5, O3.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  mul_assoc _ _ _ := by simp only [f5, O3.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  one_mul := fun ⟨_, _, _⟩ => by simp [l2, f5]
  mul_one := fun ⟨_, _, _⟩ => by simp [l2, f5]
  mul_comm _ _ := by simp only [f5, O3.mk.injEq]; exact ⟨by ring, by ring, by ring⟩

private lemma t7 (x y : O3) : x - y = ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩ := by
  rw [sub_eq_add_neg, d3, s7]; exact f2 (by ring) (by ring) (by ring)

private lemma t8 (n : ℤ) : (n : O3) = ⟨n, 0, 0⟩ := by
  refine Int.induction_on n rfl (fun i ih => ?_) (fun i ih => ?_)
  · rw [Int.cast_add, Int.cast_one, ih, d3, l2]; exact f2 rfl (by ring) (by ring)
  · rw [Int.cast_sub, Int.cast_one, ih, t7, l2]; exact f2 rfl (by ring) (by ring)

private lemma d1 (m : ℤ) (x : O3) : ((m : ℤ) : O3) * x = ⟨m * x.a, m * x.b, m * x.c⟩ := by
  rw [t8, f5]; exact f2 (by ring) (by ring) (by ring)

private def O3.N (x : O3) : ℤ :=
  x.a ^ 3 + 3 * x.a ^ 2 * x.c - 3 * x.a * x.b ^ 2 - 12 * x.a * x.b * x.c - 3 * x.a * x.c ^ 2 +
    6 * x.b ^ 3 + 9 * x.b ^ 2 * x.c + 3 * x.c ^ 3

private lemma t1 (x y : O3) : (x * y).N = x.N * y.N := by simp only [O3.N, f5]; ring

private def k2 : O3 := ⟨4, 2, 3⟩
private def l4 : O3 := ⟨4, 0, -1⟩
private lemma j8 : k2 * l4 = 1 := f2 (by decide) (by decide) (by decide)

private lemma p2 (t : ℝ) (ht3 : t ^ 3 = 3 * t + 6) (u : O3) :
    let emb := (u.a : ℝ) + u.b * t + u.c * ((t + t ^ 2) / 2)
    let R := (u.a : ℝ) - u.b * t / 2 + u.c * (6 - t - t ^ 2) / 4
    let I := (u.b : ℝ) + u.c * (1 - t) / 2
    emb * (R ^ 2 + (3 * t ^ 2 - 12) / 4 * I ^ 2) = (u.N : ℝ) := by
  dsimp only [O3.N]; push_cast
  linear_combination (-(3 : ℝ) / 2 * u.a * u.b * u.c - 3 / 4 * u.a * u.c ^ 2 + u.b ^ 3 +
    3 / 2 * u.b ^ 2 * u.c + (4 - 3 * t + t ^ 3) / 8 * u.c ^ 3) * ht3

private def m0 (a b c : ℤ) : ℤ :=
  a * a * a + 3 * a * a * c - 3 * a * b * b - 12 * a * b * c - 3 * a * c * c +
    6 * b * b * b + 9 * b * b * c + 3 * c * c * c

private lemma s9 : ∀ (c : Fin 4) (db : Fin 2) (da : Fin 4),
    let b : ℤ := (c.1 : ℤ) - db.1; let a : ℤ := b + c.1 + da.1 - 2
    m0 a b c.1 = 1 → (a = 1 ∧ b = 0 ∧ (c.1 : ℤ) = 0) ∨ (a = 4 ∧ b = 2 ∧ (c.1 : ℤ) = 3) := by decide

private lemma p9 (t : ℝ) (ht3 : t ^ 3 = 3 * t + 6) (hF : (235 : ℝ) / 100 < t)
    (hG : t < (236 : ℝ) / 100) (u : O3) (hu : u.N = 1)
    (hlo : 1 ≤ (u.a : ℝ) + u.b * t + u.c * ((t + t ^ 2) / 2))
    (hhi : (u.a : ℝ) + u.b * t + u.c * ((t + t ^ 2) / 2) < 4 + 2 * t + 3 * ((t + t ^ 2) / 2)) :
    u = 1 := by
  set emb : ℝ := (u.a : ℝ) + u.b * t + u.c * ((t + t ^ 2) / 2)
  set R : ℝ := (u.a : ℝ) - u.b * t / 2 + u.c * (6 - t - t ^ 2) / 4
  set I : ℝ := (u.b : ℝ) + u.c * (1 - t) / 2
  have ht2 : (552 : ℝ) / 100 < t ^ 2 ∧ t ^ 2 < (557 : ℝ) / 100 := ⟨by nlinarith only [hF], by nlinarith only [hF, hG]⟩
  have hQ1 : R ^ 2 + (3 * t ^ 2 - 12) / 4 * I ^ 2 ≤ 1 := by
    have hf : emb * (R ^ 2 + (3 * t ^ 2 - 12) / 4 * I ^ 2) = 1 := by
      have h := p2 t ht3 u; rw [hu, Int.cast_one] at h; exact h
    have hnn : 0 ≤ R ^ 2 + (3 * t ^ 2 - 12) / 4 * I ^ 2 :=
      add_nonneg (sq_nonneg R) (mul_nonneg (by linarith only [ht2.1]) (sq_nonneg I))
    nlinarith only [hf, hlo, hnn]
  have hR : -1 ≤ R ∧ R ≤ 1 := by
    have hR2 : R ^ 2 ≤ 1 := by linarith only [hQ1, mul_nonneg (show (0 : ℝ) ≤ (3 * t ^ 2 - 12) / 4 by linarith only [ht2.1]) (sq_nonneg I)]
    exact ⟨by nlinarith only [hR2], by nlinarith only [hR2]⟩
  have hI : -1 < I ∧ I < 1 := by
    have hI2 : I ^ 2 < 1 := by nlinarith only [hQ1, sq_nonneg R, sq_nonneg I, ht2.1]
    exact ⟨by nlinarith only [hI2], by nlinarith only [hI2]⟩
  have h34 : emb - R - 3 / 2 * t * I = 3 / 2 * (t ^ 2 - 1) * (u.c : ℝ) := by dsimp [emb, R, I]; ring
  have hti : -(36 : ℝ) / 10 < 3 / 2 * t * I ∧ 3 / 2 * t * I < 36 / 10 :=
    ⟨by nlinarith only [hI.1, hF, hG], by nlinarith only [hI.2, hF, hG]⟩
  have h83 : (-1 : ℤ) < u.c := (Int.cast_lt (R := ℝ)).mp (by
    have h1 : -((3 : ℝ) / 2 * (t ^ 2 - 1)) < 3 / 2 * (t ^ 2 - 1) * (u.c : ℝ) := by linarith only [hlo, hR.2, hti.2, h34, ht2.1]
    push_cast; nlinarith only [h1, ht2.1])
  have h84 : u.c < 4 := (Int.cast_lt (R := ℝ)).mp (by
    have h1 : 3 / 2 * (t ^ 2 - 1) * (u.c : ℝ) < 4 * (3 / 2 * (t ^ 2 - 1)) := by linarith only [hhi, hR.1, hti.1, h34, hG, ht2.1, ht2.2]
    push_cast; nlinarith only [h1, ht2.1])
  have hc0 : (0 : ℝ) ≤ u.c := by exact_mod_cast (by omega : (0 : ℤ) ≤ u.c)
  have hc3 : (u.c : ℝ) ≤ 3 := by exact_mod_cast (by omega : u.c ≤ 3)
  have hb0 : (-1 : ℤ) < u.b := (Int.cast_lt (R := ℝ)).mp (by
    dsimp [I] at hI; push_cast; linarith only [hI.1, mul_nonneg hc0 (show (0 : ℝ) ≤ (t - 1) / 2 by linarith only [hF])])
  have h85 : u.c - 2 < u.b := (Int.cast_lt (R := ℝ)).mp (by
    dsimp [I] at hI; have h1 : -(3 : ℝ) * (33 / 100) ≤ (u.c : ℝ) * ((t - 3) / 2) := by nlinarith only [hc0, hc3, hF]
    push_cast; linarith only [hI.1, h1])
  have h86 : u.b < u.c + 1 := (Int.cast_lt (R := ℝ)).mp (by
    dsimp [I] at hI; push_cast; linarith only [hI.2, mul_nonpos_of_nonneg_of_nonpos hc0 (show (t - 3) / 2 ≤ 0 by linarith only [hG])])
  have hb0R : (0 : ℝ) ≤ u.b := by exact_mod_cast (by omega : (0 : ℤ) ≤ u.b)
  have hb3R : (u.b : ℝ) ≤ 3 := by exact_mod_cast (by omega : u.b ≤ 3)
  have hbt : (0 : ℝ) ≤ (u.b : ℝ) * (t / 2 - 1) ∧ (u.b : ℝ) * (t / 2 - 1) ≤ 3 * (18 / 100) :=
    ⟨mul_nonneg hb0R (by linarith only [hF]), by nlinarith only [hb0R, hb3R, hG]⟩
  have hct : -(3 * ((213 : ℝ) / 400)) ≤ (u.c : ℝ) * ((t ^ 2 + t - 10) / 4) ∧ (u.c : ℝ) * ((t ^ 2 + t - 10) / 4) ≤ 0 :=
    ⟨by nlinarith only [hc0, hc3, hF, ht2.1], mul_nonpos_of_nonneg_of_nonpos hc0 (by linarith only [hG, ht2.2])⟩
  have h35 : (u.a : ℝ) - u.b - u.c = R + u.b * (t / 2 - 1) + u.c * ((t ^ 2 + t - 10) / 4) := by dsimp [R]; ring
  have h87 : (-3 : ℤ) < u.a - u.b - u.c := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith only [hR.1, hbt.1, hct.1, h35])
  have h88 : u.a - u.b - u.c < 2 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith only [hR.2, hbt.2, hct.2, h35])
  have hN' : m0 (((u.c.toNat : ℤ) - (u.c - u.b).toNat) + u.c.toNat + (u.a - u.b - u.c + 2).toNat - 2)
      ((u.c.toNat : ℤ) - (u.c - u.b).toNat) u.c.toNat = 1 := by
    rw [show (u.c.toNat : ℤ) = u.c by omega, show u.c - ((u.c - u.b).toNat : ℤ) = u.b by omega,
      show u.b + u.c + ((u.a - u.b - u.c + 2).toNat : ℤ) - 2 = u.a by omega]
    rw [← hu]; dsimp [m0, O3.N]; ring
  rcases s9 ⟨u.c.toNat, by omega⟩ ⟨(u.c - u.b).toNat, by omega⟩ ⟨(u.a - u.b - u.c + 2).toNat, by omega⟩ hN' with h | h
  · dsimp only at h; rw [l2]; exact f2 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  · exfalso; dsimp only at h
    have ha4 : u.a = 4 := by omega
    have hb2 : u.b = 2 := by omega
    have hc3' : u.c = 3 := by omega
    dsimp only [emb] at hhi; rw [ha4, hb2, hc3'] at hhi; push_cast at hhi; linarith

private lemma m8 (u : O3) (hu : u.N = 1) :
    ∃ m : ℕ, u = k2 ^ m ∨ u = l4 ^ m := by
  let f : ℝ → ℝ := fun x => x ^ 3 - 3 * x - 6
  have h68 : ContinuousOn f (Set.Icc ((235 : ℝ) / 100) (236 / 100)) :=
    ((continuous_pow 3).sub (continuous_const.mul continuous_id) |>.sub continuous_const).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (f (235 / 100)) (f (236 / 100)) := ⟨by dsimp [f]; norm_num, by dsimp [f]; norm_num⟩
  obtain ⟨t, htI, hft⟩ := intermediate_value_Icc (by norm_num : ((235 : ℝ) / 100) ≤ 236 / 100) h68 hmem
  have ht3 : t ^ 3 = 3 * t + 6 := by dsimp [f] at hft; linarith
  have hF : (235 : ℝ) / 100 < t := lt_of_le_of_ne htI.1 fun h => by
    rw [← h] at hft; dsimp [f] at hft; norm_num at hft
  have hG : t < (236 : ℝ) / 100 := lt_of_le_of_ne htI.2 fun h => by
    rw [h] at hft; dsimp [f] at hft; norm_num at hft
  let emb : O3 →+* ℝ := {
    toFun := fun x => (x.a : ℝ) + x.b * t + x.c * ((t + t ^ 2) / 2)
    map_one' := by simp [l2]
    map_zero' := by simp [p0]
    map_add' := fun x y => by simp only [d3]; push_cast; ring
    map_mul' := fun x y => by
      simp only [f5]; push_cast
      linear_combination -(((x.b : ℝ) * y.c + x.c * y.b + x.c * y.c) / 2 + x.c * y.c * t / 4) * ht3
  }
  have h21 : 0 < emb u := by
    set R : ℝ := (u.a : ℝ) - u.b * t / 2 + u.c * (6 - t - t ^ 2) / 4
    set I : ℝ := (u.b : ℝ) + u.c * (1 - t) / 2
    have hf : emb u * (R ^ 2 + (3 * t ^ 2 - 12) / 4 * I ^ 2) = 1 := by
      have h := p2 t ht3 u; rw [hu, Int.cast_one] at h; exact h
    have hnn : 0 ≤ R ^ 2 + (3 * t ^ 2 - 12) / 4 * I ^ 2 := by nlinarith [sq_nonneg R, sq_nonneg I]
    nlinarith
  obtain ⟨n, m, hnm⟩ := k9 emb k2 l4 j8
    (by dsimp [emb, k2]; push_cast; nlinarith) (fun z => z.N = 1) (by decide) (by decide)
    (fun a b ha hb => by rw [t1, ha, hb]; rfl)
    (fun w hw hlo hhi => p9 t ht3 hF hG w hw hlo (by dsimp [emb, k2] at hhi; push_cast at hhi; exact hhi))
    u hu h21
  rcases le_total n m with hle | hle
  · exact ⟨m - n, Or.inl (by conv_lhs => rw [hnm, show m = (m - n) + n by omega, pow_add, mul_assoc, ← mul_pow, j8, one_pow, mul_one])⟩
  · exact ⟨n - m, Or.inr (by conv_lhs => rw [hnm, show n = m + (n - m) by omega, pow_add, ← mul_assoc, ← mul_pow, j8, one_pow, one_mul])⟩

private def g3 (m : ℕ) (x y : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let xa := x.1; let xb := x.2.1; let xc := x.2.2
  let ya := y.1; let yb := y.2.1; let yc := y.2.2
  ((xa * ya + 3 * (xb * yc + xc * yb) + 3 * xc * yc) % m,
   (xa * yb + xb * ya + (m - 1) * xb * yb + (xb * yc + xc * yb) + 2 * xc * yc) % m,
   (xa * yc + xc * ya + 2 * xb * yb + (xb * yc + xc * yb) + 2 * xc * yc) % m)

private def n1 (m : ℕ) (x : ℕ × ℕ × ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1 % m, 0, 0)
  | n + 1 => g3 m (n1 m x n) x

private def p1 (e : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let e2 := g3 841 e e; let e4 := g3 841 e2 e2
  let e7 := g3 841 e (g3 841 e2 e4); let e14 := g3 841 e7 e7
  g3 841 e14 e14

private def j0 (p : ℕ × ℕ × ℕ) : O3 := ⟨p.1, p.2.1, p.2.2⟩
private def g4 (m : ℕ) (x : O3) (p : ℕ × ℕ × ℕ) : Prop :=
  ∃ t : O3, x = j0 p + ((m : ℤ) : O3) * t

private lemma f1 (m : ℕ) (hm : 1 ≤ m) {x y : O3} {xn yn : ℕ × ℕ × ℕ}
    (hx : g4 m x xn) (hy : g4 m y yn) : g4 m (x * y) (g3 m xn yn) := by
  obtain ⟨tx, rfl⟩ := hx; obtain ⟨ty, rfl⟩ := hy
  rcases xn with ⟨a, b, c⟩; rcases yn with ⟨d, e, f⟩
  let aN := a * d + 3 * (b * f + c * e) + 3 * c * f
  let bN := a * e + b * d + (m - 1) * b * e + (b * f + c * e) + 2 * c * f
  let cN := a * f + c * d + 2 * b * e + (b * f + c * e) + 2 * c * f
  have h0 : j0 (a, b, c) * j0 (d, e, f) = j0 (aN % m, bN % m, cN % m) +
      ((m : ℤ) : O3) * ⟨(aN / m : ℕ), (bN / m : ℕ) - (b : ℤ) * e, (cN / m : ℕ)⟩ := by
    rw [d1, d3, f5]
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have ha : (a : ℤ) * d + 3 * (b * f + c * e) + 3 * c * f = (aN % m : ℕ) + (m : ℤ) * (aN / m : ℕ) := by
      have h : (aN : ℤ) = (aN % m : ℕ) + (m : ℤ) * (aN / m : ℕ) := by exact_mod_cast (Nat.mod_add_div aN m).symm
      rw [← h]; dsimp only [aN]; push_cast; ring
    have hb : (a : ℤ) * e + b * d + (m - 1) * b * e + (b * f + c * e) + 2 * c * f = (bN % m : ℕ) + (m : ℤ) * (bN / m : ℕ) := by
      have h : (bN : ℤ) = (bN % m : ℕ) + (m : ℤ) * (bN / m : ℕ) := by exact_mod_cast (Nat.mod_add_div bN m).symm
      rw [← h]; dsimp only [bN]; push_cast; rw [hm1]
    have hc : (a : ℤ) * f + c * d + 2 * b * e + (b * f + c * e) + 2 * c * f = (cN % m : ℕ) + (m : ℤ) * (cN / m : ℕ) := by
      have h : (cN : ℤ) = (cN % m : ℕ) + (m : ℤ) * (cN / m : ℕ) := by exact_mod_cast (Nat.mod_add_div cN m).symm
      rw [← h]; dsimp only [cN]; push_cast; ring
    exact f2 (by dsimp only [j0]; linear_combination ha)
      (by dsimp only [j0]; linear_combination hb)
      (by dsimp only [j0]; linear_combination hc)
  refine ⟨⟨(aN / m : ℕ), (bN / m : ℕ) - (b : ℤ) * e, (cN / m : ℕ)⟩ + j0 (a, b, c) * ty + tx * j0 (d, e, f) + ((m : ℤ) : O3) * tx * ty, ?_⟩
  rw [show g3 m (a, b, c) (d, e, f) = (aN % m, bN % m, cN % m) from rfl]; linear_combination h0

private lemma q0 (m : ℕ) (hm : 1 ≤ m) (x : O3) (xn : ℕ × ℕ × ℕ)
    (hx : g4 m x xn) (n : ℕ) : g4 m (x ^ n) (n1 m xn n) := by
  induction n with
  | zero =>
    refine ⟨⟨(1 / m : ℕ), 0, 0⟩, ?_⟩
    rw [pow_zero, d1, d3, l2, n1, j0]
    have h1m : (1 : ℤ) = (1 % m : ℕ) + (m : ℤ) * (1 / m : ℕ) := by exact_mod_cast (Nat.mod_add_div 1 m).symm
    exact f2 h1m (by ring) (by ring)
  | succ k ih => rw [pow_succ]; exact f1 m hm ih hx

private lemma n7 (x : O3) (xn : ℕ × ℕ × ℕ)
    (hx : g4 841 x xn) : g4 841 (x ^ 28) (p1 xn) := by
  have h2 := f1 841 (by decide) hx hx; rw [← sq] at h2
  have h4 := f1 841 (by decide) h2 h2; rw [show x ^ 2 * x ^ 2 = x ^ 4 by ring] at h4
  have h7 := f1 841 (by decide) hx (f1 841 (by decide) h2 h4)
  rw [show x * (x ^ 2 * x ^ 4) = x ^ 7 by ring] at h7
  have h14 := f1 841 (by decide) h7 h7; rw [show x ^ 7 * x ^ 7 = x ^ 14 by ring] at h14
  have h28 := f1 841 (by decide) h14 h14; rwa [show x ^ 14 * x ^ 14 = x ^ 28 by ring] at h28

private lemma j6 {R : Type*} [CommRing R] (d v : R) (n : ℕ) :
    ∃ t : R, (1 + d * v) ^ n = 1 + (n : R) * d * v + ((n * (n - 1) / 2 : ℕ) : R) * d ^ 2 * v ^ 2 + d ^ 3 * t := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + d * v * t + ((k * (k - 1) / 2 : ℕ) : R) * v ^ 3, ?_⟩
    rw [pow_succ, ht]
    have htr : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => rfl
      | succ j =>
        have h1 : (j + 1 + 1) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by ring
        simp only [Nat.add_sub_cancel]; omega
    have htrR : (((k + 1) * k / 2 : ℕ) : R) = ((k * (k - 1) / 2 : ℕ) : R) + (k : R) := by rw [htr, Nat.cast_add]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [htrR]; ring

private lemma j9 (e : O3) (eN841 eN29 : ℕ × ℕ × ℕ) (v0a v0b v0c : ℕ)
    (h65 : g4 841 e eN841) (he29 : g4 29 e eN29)
    (he28 : p1 eN841 = (1 + 29 * v0a, 29 * v0b, 29 * v0c))
    (hv0 : v0c % 29 ≠ 0)
    (hr28 : ∀ r : Fin 28, (n1 29 eN29 r.1).2.2 % 29 = 0 → r.1 = 0)
    (m : ℕ) (hm : (e ^ m).c = 0) : m = 0 := by
  let P : O3 := ((29 : ℤ) : O3)
  obtain ⟨t0, ht0⟩ := n7 e eN841 h65; rw [he28] at ht0; dsimp only [j0] at ht0
  set v0 : O3 := ⟨v0a, v0b, v0c⟩
  set w : O3 := v0 + P * t0
  have hw : e ^ 28 = 1 + P * w := by
    have h1 : (⟨((1 + 29 * v0a : ℕ) : ℤ), ((29 * v0b : ℕ) : ℤ), ((29 * v0c : ℕ) : ℤ)⟩ : O3) = 1 + P * v0 := by
      dsimp only [P, v0]; rw [d1, d3, l2]
      exact f2 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    have h841 : (((841 : ℕ) : ℤ) : O3) = P * P := by dsimp only [P]; rw [Nat.cast_ofNat, ← Int.cast_mul]; rfl
    rw [ht0, h1, h841]; dsimp only [w]; ring
  have hwc : ¬ (29 : ℤ) ∣ w.c := fun ⟨c, hc⟩ => by
    have : w.c = (v0c : ℤ) + 29 * t0.c := by dsimp only [w, v0, P]; rw [d1, d3]
    omega
  have h28m : m % 28 = 0 := by
    let r : Fin 28 := ⟨m % 28, Nat.mod_lt m (by decide)⟩
    have h1p : ∀ n : ℕ, ∃ z : O3, (1 + P * w) ^ n = 1 + P * z := fun n => by
      induction n with | zero => exact ⟨0, by simp⟩ | succ j ih => obtain ⟨z, hz⟩ := ih; exact ⟨z + w + P * z * w, by rw [pow_succ, hz]; ring⟩
    obtain ⟨z1, hq⟩ := h1p (m / 28); rw [← hw] at hq
    obtain ⟨u2, hu2⟩ := q0 29 (by decide) e eN29 he29 r.1
    rw [show (((29 : ℕ) : ℤ) : O3) = P from by dsimp only [P]; rw [Nat.cast_ofNat]] at hu2
    set pr := n1 29 eN29 r.1
    have hem : e ^ m = j0 pr + P * (u2 + z1 * j0 pr + P * z1 * u2) := by
      calc e ^ m = (e ^ 28) ^ (m / 28) * e ^ r.1 := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        _ = (1 + P * z1) * (j0 pr + P * u2) := by rw [hq, hu2]
        _ = _ := by ring
    have hc0 : (e ^ m).c = (pr.2.2 : ℤ) + 29 * (u2 + z1 * j0 pr + P * z1 * u2).c := by
      rw [hem]; dsimp only [P, j0]; rw [d1, d3]
    dsimp only [pr] at hc0; exact hr28 r (by omega)
  by_contra hm0
  have hfac : ∀ n : ℕ, 0 < n → ∃ k s : ℕ, n = 29 ^ k * s ∧ ¬ 29 ∣ s := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn; by_cases h29 : 29 ∣ n
      · obtain ⟨n', rfl⟩ := h29; obtain ⟨k, s, hns, hs⟩ := ih n' (by omega) (by omega)
        exact ⟨k + 1, s, by rw [pow_succ', mul_assoc, ← hns], hs⟩
      · exact ⟨0, n, by simp, h29⟩
  obtain ⟨k, s, hqs, hs29⟩ := hfac (m / 28) (by omega)
  have h61 : ∀ j : ℕ, ∃ v : O3, (e ^ 28) ^ (29 ^ j) = 1 + P ^ (j + 1) * v ∧ ¬ (29 : ℤ) ∣ v.c := by
    intro j; induction j with
    | zero => exact ⟨w, by rw [pow_zero, pow_one, zero_add, pow_one]; exact hw, hwc⟩
    | succ j ih =>
      obtain ⟨v, hv, hvc⟩ := ih; obtain ⟨t, ht⟩ := j6 (P ^ (j + 1)) v 29
      set tail : O3 := ((14 : ℕ) : O3) * P ^ j * v ^ 2 + P ^ (2 * j) * t
      refine ⟨v + P * tail, ?_, fun ⟨c, hc⟩ => ?_⟩
      · have h29 : ((29 : ℕ) : O3) = P := by dsimp [P]; simp only [Int.cast_ofNat]
        have h406 : ((406 : ℕ) : O3) = ((14 : ℕ) : O3) * P := by rw [← h29, ← Nat.cast_mul]
        have hP2 : P * (P ^ (j + 1)) ^ 2 = P ^ (j + 2) * P * P ^ j := by
          rw [← pow_mul, ← pow_succ', ← pow_succ, ← pow_add]; congr 1; omega
        have hP3 : (P ^ (j + 1)) ^ 3 = P ^ (j + 2) * P * P ^ (2 * j) := by
          rw [← pow_mul, ← pow_succ, ← pow_add]; congr 1; omega
        rw [show (e ^ 28) ^ (29 ^ (j + 1)) = ((e ^ 28) ^ (29 ^ j)) ^ 29 by rw [pow_succ (29 : ℕ) j, pow_mul],
          hv, ht, show (29 * (29 - 1) / 2 : ℕ) = 406 by decide, h29, h406]
        dsimp only [tail]
        linear_combination v * (pow_succ' P (j + 1)).symm + ((14 : ℕ) : O3) * v ^ 2 * hP2 + t * hP3
      · have : (v + P * tail).c = v.c + 29 * tail.c := by dsimp only [P]; rw [d1, d3]
        exact hvc ⟨c - tail.c, by linarith⟩
  obtain ⟨v, hv, hvc⟩ := h61 k
  obtain ⟨t, ht⟩ := j6 (P ^ (k + 1)) v s
  set M : ℤ := (29 : ℤ) ^ (k + 1)
  set u' : O3 := ((s * (s - 1) / 2 : ℕ) : O3) * v ^ 2 + (M : O3) * t
  have hPk : P ^ (k + 1) = (M : O3) := by dsimp [P, M]; rw [Int.cast_pow]
  have h62 : e ^ m = 1 + (M : O3) * (((s : ℤ) : O3) * v + (M : O3) * u') := by
    rw [← hPk]
    calc e ^ m = ((e ^ 28) ^ (29 ^ k)) ^ s := by rw [← pow_mul, ← hqs, ← pow_mul, show 28 * (m / 28) = m by omega]
      _ = (1 + P ^ (k + 1) * v) ^ s := by rw [hv]
      _ = _ := by rw [ht, Int.cast_natCast]; dsimp only [u']; rw [← hPk]; ring
  have h73 : (e ^ m).c = M * (s * v.c + M * u'.c) := by
    rw [h62, d1, d1, d1, d3, d3, l2]; ring
  have hM : 0 < M := by positivity
  have h15 : (s : ℤ) * v.c + M * u'.c = 0 := by nlinarith
  have hdvd : (29 : ℤ) ∣ (s : ℤ) * v.c :=
    ⟨-((29 : ℤ) ^ k * u'.c), by dsimp [M] at h15; rw [pow_succ'] at h15; linear_combination h15⟩
  have hpr : Prime (29 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rcases hpr.dvd_or_dvd hdvd with hds | hdv
  · exact hs29 (Int.ofNat_dvd.mp hds)
  · exact hvc hdv

private lemma k1 {a b x y : ℤ} (hb : Odd b) (heq : a ^ 3 + b ^ 2 = 8)
    (hxy : (⟨b, 2⟩ : Zsqrtd 2) = ⟨3, 2⟩ * ⟨x, y⟩ ^ 3) : a = -1 ∧ b.natAbs = 3 := by
  have h18 : (⟨3, 2⟩ : Zsqrtd 2) * ⟨x, y⟩ ^ 3 =
      ⟨3 * x ^ 3 + 12 * x ^ 2 * y + 18 * x * y ^ 2 + 8 * y ^ 3,
       2 * x ^ 3 + 9 * x ^ 2 * y + 12 * x * y ^ 2 + 6 * y ^ 3⟩ := by
    rw [pow_succ, pow_succ, pow_one]
    exact Zsqrtd.ext (by simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring)
      (by simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring)
  rw [h18] at hxy
  have hre := congrArg Zsqrtd.re hxy; have him := congrArg Zsqrtd.im hxy; dsimp only at hre him
  have hh : Odd x := by
    by_contra h; rw [Int.not_odd_iff_even] at h; obtain ⟨t, rfl⟩ := h; obtain ⟨m, rfl⟩ := hb
    have : 2 * m + 1 = 2 * (12 * t ^ 3 + 24 * t ^ 2 * y + 18 * t * y ^ 2 + 4 * y ^ 3) := by linear_combination hre
    omega
  obtain ⟨z, rfl⟩ : Even y := by
    by_contra h; rw [Int.not_even_iff_odd] at h; obtain ⟨s, rfl⟩ := h; obtain ⟨k, hk⟩ := hh.pow (n := 2)
    have : 2 = 2 * (x ^ 3 + 18 * k * s + 9 * k + 9 * s + 6 * x * (2 * s + 1) ^ 2 + 3 * (2 * s + 1) ^ 3 + 4) + 1 := by
      linear_combination him + 9 * (2 * s + 1) * hk
    omega
  set X : ℤ := x + 3 * z
  have hNu : (⟨X, z, 0⟩ : O3).N = 1 := by
    have : 2 * (⟨X, z, 0⟩ : O3).N = 2 := by dsimp [X, O3.N]; linear_combination -him
    omega
  obtain ⟨m, hm⟩ := m8 ⟨X, z, 0⟩ hNu
  have hm0 : m = 0 := by
    rcases hm with h | h
    · exact j9 k2 (4, 2, 3) (4, 2, 3) 3 14 26
        ⟨0, by rw [mul_zero, add_zero, j0]; exact f2 rfl rfl rfl⟩
        ⟨0, by rw [mul_zero, add_zero, j0]; exact f2 rfl rfl rfl⟩
        (by decide) (by decide) (by decide) m (by rw [← h])
    · exact j9 l4 (4, 0, 840) (4, 0, 28) 26 15 3
        ⟨⟨0, 0, -1⟩, by rw [d1, d3, j0]; exact f2 (by decide) (by decide) (by decide)⟩
        ⟨⟨0, 0, -1⟩, by rw [d1, d3, j0]; exact f2 (by decide) (by decide) (by decide)⟩
        (by decide) (by decide) (by decide) m (by rw [← h])
  have hu1 : (⟨X, z, 0⟩ : O3) = ⟨1, 0, 0⟩ := by rcases hm with h | h <;> rw [hm0, pow_zero] at h <;> exact h
  have hx1 : x = 1 := by have := congrArg O3.a hu1; have := congrArg O3.b hu1; dsimp [X] at *; omega
  have hz0 : z = 0 := congrArg O3.b hu1
  have hb3 : b = 3 := by rw [hx1, hz0] at hre; norm_num at hre; exact hre
  have ha1 : a = -1 := by
    rw [hb3] at heq
    rcases mul_eq_zero.mp (by linarith : (a + 1) * (a ^ 2 - a + 1) = 0) with h | h <;> nlinarith [sq_nonneg (2 * a - 1)]
  exact ⟨ha1, by rw [hb3]; decide⟩

private lemma u4 {a b : ℤ} (ha : Odd a) (hb : Odd b) (heq : a ^ 3 + b ^ 2 = 8) :
    a = -1 ∧ b.natAbs = 3 := by
  let γ : Zsqrtd 2 := ⟨b, 2⟩; let γc : Zsqrtd 2 := ⟨b, -2⟩
  have hf : γ * γc = ((-a : ℤ) : Zsqrtd 2) ^ 3 := by
    rw [← Int.cast_pow]
    exact Zsqrtd.ext (by simp only [γ, γc, Zsqrtd.re_mul, Zsqrtd.re_intCast]; linarith)
      (by simp only [γ, γc, Zsqrtd.im_mul, Zsqrtd.im_intCast]; ring)
  have hbez : (⟨0, 4⟩ : Zsqrtd 2) * γ + ⟨0, -4⟩ * γc = ((32 : ℤ) : Zsqrtd 2) :=
    Zsqrtd.ext (by simp only [γ, γc, Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_intCast]; ring)
      (by simp only [γ, γc, Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.im_intCast]; ring)
  have h66 : IsCoprime (-a) 32 := by
    rw [show (32 : ℤ) = 2 ^ 5 by decide]
    exact (Int.prime_two.coprime_iff_not_dvd.mpr fun ⟨s, hs⟩ => by obtain ⟨t, rfl⟩ := ha; omega).symm.pow_right
  obtain ⟨w, u, hun, hu⟩ := g8 Zsqrtd.norm (by decide) Zsqrtd.norm_mul hf hbez h66
  obtain ⟨ε, v, hε, hv⟩ := p8 u hun
  set z : Zsqrtd 2 := w * v
  have hγ : (⟨b, 2⟩ : Zsqrtd 2) = ε * z ^ 3 := by dsimp only [γ] at hu; dsimp only [z]; rw [← hu, hv, mul_pow]; ring
  rcases hε with rfl | rfl | rfl
  · exfalso; rw [one_mul] at hγ
    have h18 : z ^ 3 = ⟨z.re * (z.re ^ 2 + 6 * z.im ^ 2), z.im * (3 * z.re ^ 2 + 2 * z.im ^ 2)⟩ := by
      rw [pow_succ, pow_succ, pow_one]
      exact Zsqrtd.ext (by simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring) (by simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring)
    rw [h18] at hγ
    have hre := congrArg Zsqrtd.re hγ; have him := congrArg Zsqrtd.im hγ; dsimp only at hre him
    have hzr : z.re ≠ 0 := fun h0 => by rw [h0, zero_mul] at hre; obtain ⟨t, rfl⟩ := hb; omega
    have hzr2 : 1 ≤ z.re ^ 2 := by nlinarith [sq_pos_of_ne_zero hzr]
    by_cases hzi : 1 ≤ z.im <;> nlinarith [sq_nonneg z.im]
  · exact k1 hb heq hγ
  · have h69 : (⟨-b, 2⟩ : Zsqrtd 2) = ⟨3, 2⟩ * (-star z) ^ 3 := by
      have hs := congrArg (fun q : Zsqrtd 2 => -star q) hγ
      have hL : -star (⟨b, 2⟩ : Zsqrtd 2) = ⟨-b, 2⟩ := Zsqrtd.ext (by simp) (by simp)
      have hR : -star ((⟨3, -2⟩ : Zsqrtd 2) * z ^ 3) = ⟨3, 2⟩ * (-star z) ^ 3 := by
        rw [star_mul, star_pow, show star (⟨3, -2⟩ : Zsqrtd 2) = ⟨3, 2⟩ from Zsqrtd.ext (by simp) (by simp)]; ring
      rw [hL, hR] at hs; exact hs
    obtain ⟨ha1, hb3⟩ := k1 (a := a) hb.neg (by linear_combination heq) h69
    exact ⟨ha1, by rwa [Int.natAbs_neg] at hb3⟩

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H2_R1.H4 := by
  intro a b k
  exact ⟨fun hcop heq => u5 hcop heq, fun ha hb hk heq => q8 u4 ha hb hk heq⟩
