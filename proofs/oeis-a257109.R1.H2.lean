import OMAReductions.R_oeis_a257109_R1

namespace OMA.R_oeis_a257109_R1_H2

structure Sym3 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

structure Mat3 where
  m11 : ℤ
  m12 : ℤ
  m13 : ℤ
  m21 : ℤ
  m22 : ℤ
  m23 : ℤ
  m31 : ℤ
  m32 : ℤ
  m33 : ℤ

def Sym3.eval (G : Sym3) (x y z : ℤ) : ℤ :=
  G.a * x ^ 2 + G.b * y ^ 2 + G.c * z ^ 2 +
    2 * G.d * x * y + 2 * G.e * x * z + 2 * G.f * y * z

def Sym3.det (G : Sym3) : ℤ :=
  G.a * G.b * G.c + 2 * G.d * G.e * G.f - G.a * G.f ^ 2 - G.b * G.e ^ 2 - G.c * G.d ^ 2

def Sym3.posDef (G : Sym3) : Prop :=
  0 < G.a ∧ 0 < G.a * G.b - G.d ^ 2 ∧ 0 < G.det

def Mat3.det (M : Mat3) : ℤ :=
  M.m11 * (M.m22 * M.m33 - M.m23 * M.m32) -
  M.m12 * (M.m21 * M.m33 - M.m23 * M.m31) +
  M.m13 * (M.m21 * M.m32 - M.m22 * M.m31)

def Mat3.mul (A B : Mat3) : Mat3 where
  m11 := A.m11 * B.m11 + A.m12 * B.m21 + A.m13 * B.m31
  m12 := A.m11 * B.m12 + A.m12 * B.m22 + A.m13 * B.m32
  m13 := A.m11 * B.m13 + A.m12 * B.m23 + A.m13 * B.m33
  m21 := A.m21 * B.m11 + A.m22 * B.m21 + A.m23 * B.m31
  m22 := A.m21 * B.m12 + A.m22 * B.m22 + A.m23 * B.m32
  m23 := A.m21 * B.m13 + A.m22 * B.m23 + A.m23 * B.m33
  m31 := A.m31 * B.m11 + A.m32 * B.m21 + A.m33 * B.m31
  m32 := A.m31 * B.m12 + A.m32 * B.m22 + A.m33 * B.m32
  m33 := A.m31 * B.m13 + A.m32 * B.m23 + A.m33 * B.m33

def Sym3.bilin (G : Sym3) (x1 y1 z1 x2 y2 z2 : ℤ) : ℤ :=
  G.a * x1 * x2 + G.b * y1 * y2 + G.c * z1 * z2 +
    G.d * (x1 * y2 + y1 * x2) + G.e * (x1 * z2 + z1 * x2) + G.f * (y1 * z2 + z1 * y2)

def Sym3.conj (G : Sym3) (M : Mat3) : Sym3 where
  a := G.eval M.m11 M.m21 M.m31
  b := G.eval M.m12 M.m22 M.m32
  c := G.eval M.m13 M.m23 M.m33
  d := G.bilin M.m11 M.m21 M.m31 M.m12 M.m22 M.m32
  e := G.bilin M.m11 M.m21 M.m31 M.m13 M.m23 M.m33
  f := G.bilin M.m12 M.m22 M.m32 M.m13 M.m23 M.m33

lemma Mat3.det_mul (A B : Mat3) : (A.mul B).det = A.det * B.det := by
  unfold Mat3.mul Mat3.det
  ring

lemma Sym3.eval_conj (G : Sym3) (M : Mat3) (x y z : ℤ) :
    (G.conj M).eval x y z =
      G.eval (M.m11 * x + M.m12 * y + M.m13 * z)
             (M.m21 * x + M.m22 * y + M.m23 * z)
             (M.m31 * x + M.m32 * y + M.m33 * z) := by
  unfold Sym3.conj Sym3.eval Sym3.bilin
  ring

lemma Sym3.det_conj (G : Sym3) (M : Mat3) : (G.conj M).det = M.det ^ 2 * G.det := by
  unfold Sym3.conj Sym3.det Sym3.eval Sym3.bilin Mat3.det
  ring

lemma Sym3.conj_mul (G : Sym3) (A B : Mat3) : (G.conj A).conj B = G.conj (A.mul B) := by
  cases G; cases A; cases B
  simp only [Sym3.conj, Sym3.eval, Sym3.bilin, Mat3.mul, Sym3.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

lemma Sym3.eval_pos {G : Sym3} (hG : G.posDef) {x y z : ℤ}
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : 0 < G.eval x y z := by
  obtain ⟨ha, hab, hdet⟩ := hG
  have hid : G.a * (G.a * G.b - G.d ^ 2) * G.eval x y z =
      (G.a * G.b - G.d ^ 2) * (G.a * x + G.d * y + G.e * z) ^ 2 +
      ((G.a * G.b - G.d ^ 2) * y + (G.a * G.f - G.d * G.e) * z) ^ 2 +
      G.a * G.det * z ^ 2 := by
    unfold Sym3.eval Sym3.det
    ring
  have hnonneg : 0 ≤ G.a * (G.a * G.b - G.d ^ 2) * G.eval x y z := by
    rw [hid]
    positivity
  have hpos_coef : 0 < G.a * (G.a * G.b - G.d ^ 2) := mul_pos ha hab
  by_contra hle
  push Not at hle
  have h0 : G.a * (G.a * G.b - G.d ^ 2) * G.eval x y z = 0 := by nlinarith
  rw [hid] at h0
  have hz : z = 0 := by
    have t1 : 0 ≤ (G.a * G.b - G.d ^ 2) * (G.a * x + G.d * y + G.e * z) ^ 2 := by positivity
    have t2 : 0 ≤ ((G.a * G.b - G.d ^ 2) * y + (G.a * G.f - G.d * G.e) * z) ^ 2 := by positivity
    have t3 : 0 < G.a * G.det := mul_pos ha hdet
    nlinarith
  subst hz
  simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at h0
  have hy : y = 0 := by
    have t1 : 0 ≤ (G.a * G.b - G.d ^ 2) * (G.a * x + G.d * y) ^ 2 := by positivity
    have hy0 : (G.a * G.b - G.d ^ 2) * y = 0 := by nlinarith
    exact (mul_eq_zero.mp hy0).resolve_left (ne_of_gt hab)
  subst hy
  simp only [mul_zero, add_zero] at h0
  have hx : x = 0 := by
    have hx0 : (G.a * G.b - G.d ^ 2) * (G.a * x) ^ 2 = 0 := by linarith
    have hx1 : (G.a * x) ^ 2 = 0 := (mul_eq_zero.mp hx0).resolve_left (ne_of_gt hab)
    have hx2 : G.a * x = 0 := by rwa [sq, mul_self_eq_zero] at hx1
    exact (mul_eq_zero.mp hx2).resolve_left (ne_of_gt ha)
  subst hx
  rcases hne with h | h | h <;> exact h rfl

lemma Sym3.posDef_conj {G : Sym3} (hG : G.posDef) {M : Mat3} (hM : M.det ^ 2 = 1) :
    (G.conj M).posDef := by
  have hMne : M.det ≠ 0 := by intro h; rw [h] at hM; norm_num at hM
  have hpos_eval : ∀ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → 0 < (G.conj M).eval x y z := by
    intro x y z hne
    rw [Sym3.eval_conj]
    apply Sym3.eval_pos hG
    by_contra h0
    push Not at h0
    obtain ⟨h1, h2, h3⟩ := h0
    have hx : M.det * x = 0 := by
      unfold Mat3.det
      linear_combination (M.m22 * M.m33 - M.m23 * M.m32) * h1 -
        (M.m12 * M.m33 - M.m13 * M.m32) * h2 + (M.m12 * M.m23 - M.m13 * M.m22) * h3
    have hy : M.det * y = 0 := by
      unfold Mat3.det
      linear_combination -(M.m21 * M.m33 - M.m23 * M.m31) * h1 +
        (M.m11 * M.m33 - M.m13 * M.m31) * h2 - (M.m11 * M.m23 - M.m13 * M.m21) * h3
    have hz : M.det * z = 0 := by
      unfold Mat3.det
      linear_combination (M.m21 * M.m32 - M.m22 * M.m31) * h1 -
        (M.m11 * M.m32 - M.m12 * M.m31) * h2 + (M.m11 * M.m22 - M.m12 * M.m21) * h3
    rcases hne with h | h | h
    · exact h ((mul_eq_zero.mp hx).resolve_left hMne)
    · exact h ((mul_eq_zero.mp hy).resolve_left hMne)
    · exact h ((mul_eq_zero.mp hz).resolve_left hMne)
  have ha : 0 < (G.conj M).a := by
    have := hpos_eval 1 0 0 (Or.inl one_ne_zero)
    unfold Sym3.eval at this
    linarith
  have hab : 0 < (G.conj M).a * (G.conj M).b - (G.conj M).d ^ 2 := by
    have := hpos_eval (-(G.conj M).d) (G.conj M).a 0 (Or.inr (Or.inl (ne_of_gt ha)))
    have hcalc : (G.conj M).eval (-(G.conj M).d) (G.conj M).a 0 =
        (G.conj M).a * ((G.conj M).a * (G.conj M).b - (G.conj M).d ^ 2) := by
      unfold Sym3.eval; ring
    rw [hcalc] at this
    nlinarith
  have hdet : 0 < (G.conj M).det := by
    rw [Sym3.det_conj, hM, one_mul]
    exact hG.2.2
  exact ⟨ha, hab, hdet⟩

lemma diag113_adjugate {G : Sym3} {M : Mat3} (hM : M.det ^ 2 = 1)
    (hconj : G.conj M = ⟨1, 1, 3, 0, 0, 0⟩) :
    3 * M.m31 ^ 2 + 3 * M.m32 ^ 2 + M.m33 ^ 2 = G.a * G.b - G.d ^ 2 := by
  let A : Mat3 := {
    m11 := M.m22 * M.m33 - M.m23 * M.m32
    m12 := -(M.m12 * M.m33 - M.m13 * M.m32)
    m13 := M.m12 * M.m23 - M.m13 * M.m22
    m21 := -(M.m21 * M.m33 - M.m23 * M.m31)
    m22 := M.m11 * M.m33 - M.m13 * M.m31
    m23 := -(M.m11 * M.m23 - M.m13 * M.m21)
    m31 := M.m21 * M.m32 - M.m22 * M.m31
    m32 := -(M.m11 * M.m32 - M.m12 * M.m31)
    m33 := M.m11 * M.m22 - M.m12 * M.m21
  }
  have hMA : M.mul A = ⟨M.det, 0, 0, 0, M.det, 0, 0, 0, M.det⟩ := by
    simp only [Mat3.mul, Mat3.det, A, Mat3.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  have h1 : (G.conj M).conj A = G.conj (M.mul A) := Sym3.conj_mul G M A
  rw [hconj, hMA] at h1
  have hGa : (⟨1, 1, 3, 0, 0, 0⟩ : Sym3).conj A = ⟨M.det ^ 2 * G.a, M.det ^ 2 * G.b,
      M.det ^ 2 * G.c, M.det ^ 2 * G.d, M.det ^ 2 * G.e, M.det ^ 2 * G.f⟩ := by
    rw [h1]
    simp only [Sym3.conj, Sym3.eval, Sym3.bilin, Sym3.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  rw [hM, one_mul, one_mul, one_mul, one_mul, one_mul, one_mul] at hGa
  have ha : G.a = A.m11 ^ 2 + A.m21 ^ 2 + 3 * A.m31 ^ 2 := by
    have h := congrArg Sym3.a hGa.symm
    dsimp [Sym3.conj, Sym3.eval] at h
    linarith
  have hb : G.b = A.m12 ^ 2 + A.m22 ^ 2 + 3 * A.m32 ^ 2 := by
    have h := congrArg Sym3.b hGa.symm
    dsimp [Sym3.conj, Sym3.eval] at h
    linarith
  have hd : G.d = A.m11 * A.m12 + A.m21 * A.m22 + 3 * A.m31 * A.m32 := by
    have h := congrArg Sym3.d hGa.symm
    dsimp [Sym3.conj, Sym3.bilin] at h
    linarith
  rw [ha, hb, hd]
  have hid : (A.m11 ^ 2 + A.m21 ^ 2 + 3 * A.m31 ^ 2) * (A.m12 ^ 2 + A.m22 ^ 2 + 3 * A.m32 ^ 2) -
      (A.m11 * A.m12 + A.m21 * A.m22 + 3 * A.m31 * A.m32) ^ 2 =
      M.det ^ 2 * (3 * M.m31 ^ 2 + 3 * M.m32 ^ 2 + M.m33 ^ 2) := by
    simp only [A, Mat3.det]
    ring
  rw [hid, hM, one_mul]

lemma exists_nearest_mul {a : ℤ} (ha : 0 < a) (b : ℤ) :
    ∃ k : ℤ, 4 * (b + k * a) ^ 2 ≤ a ^ 2 := by
  let r := b % a
  have hr0 : 0 ≤ r := Int.emod_nonneg b (ne_of_gt ha)
  have hrl : r < a := Int.emod_lt_of_pos b ha
  have hdiv : a * (b / a) + r = b := Int.mul_ediv_add_emod b a
  by_cases h2 : 2 * r ≤ a
  · refine ⟨-(b / a), ?_⟩
    have hval : b + (-(b / a)) * a = r := by linarith
    rw [hval]
    nlinarith
  · refine ⟨-(b / a) - 1, ?_⟩
    have hval : b + (-(b / a) - 1) * a = r - a := by linarith
    rw [hval]
    nlinarith

lemma binary_reduce (n : ℕ) :
    ∀ A B C : ℤ, A.toNat ≤ n → 0 < A → 0 < A * C - B ^ 2 →
      ∃ p q r s : ℤ, p * s - q * r = 1 ∧
        let A' := A * p ^ 2 + 2 * B * p * r + C * r ^ 2
        let B' := A * p * q + B * (p * s + q * r) + C * r * s
        let C' := A * q ^ 2 + 2 * B * q * s + C * s ^ 2
        0 < A' ∧ 4 * B' ^ 2 ≤ A' ^ 2 ∧ A' ≤ C' ∧ A' * C' - B' ^ 2 = A * C - B ^ 2 := by
  induction n with
  | zero =>
    intro A B C hn hA
    omega
  | succ n ih =>
    intro A B C hn hA hD
    obtain ⟨k, hk⟩ := exists_nearest_mul hA B
    let B1 := B + k * A
    let C1 := A * k ^ 2 + 2 * B * k + C
    have hD1 : A * C1 - B1 ^ 2 = A * C - B ^ 2 := by dsimp [B1, C1]; ring
    have hC1pos : 0 < C1 := by nlinarith
    by_cases hle : A ≤ C1
    · refine ⟨1, k, 0, 1, by ring, ?_⟩
      dsimp only
      refine ⟨by linarith, ?_, ?_, ?_⟩
      · have : A * 1 * k + B * (1 * 1 + k * 0) + C * 0 * 1 = B1 := by dsimp [B1]; ring
        have h1 : A * 1 ^ 2 + 2 * B * 1 * 0 + C * 0 ^ 2 = A := by ring
        rw [this, h1]; exact hk
      · have h1 : A * 1 ^ 2 + 2 * B * 1 * 0 + C * 0 ^ 2 = A := by ring
        have h2 : A * k ^ 2 + 2 * B * k * 1 + C * 1 ^ 2 = C1 := by dsimp [C1]; ring
        rw [h1, h2]; exact hle
      · ring
    · have hlt : C1 < A := by omega
      have hC1n : C1.toNat ≤ n := by omega
      obtain ⟨p, q, r, s, hdet, hA', hB', hAC', hD'⟩ := ih C1 (-B1) A hC1n hC1pos (by linarith)
      refine ⟨k * p - r, k * q - s, p, q, by linear_combination hdet, ?_⟩
      have e1 : A * (k * p - r) ^ 2 + 2 * B * (k * p - r) * p + C * p ^ 2 =
          C1 * p ^ 2 + 2 * (-B1) * p * r + A * r ^ 2 := by dsimp [B1, C1]; ring
      have e2 : A * (k * p - r) * (k * q - s) + B * ((k * p - r) * q + (k * q - s) * p) + C * p * q =
          C1 * p * q + (-B1) * (p * s + q * r) + A * r * s := by dsimp [B1, C1]; ring
      have e3 : A * (k * q - s) ^ 2 + 2 * B * (k * q - s) * q + C * q ^ 2 =
          C1 * q ^ 2 + 2 * (-B1) * q * s + A * s ^ 2 := by dsimp [B1, C1]; ring
      rw [e1, e2, e3]
      exact ⟨hA', hB', hAC', by linarith⟩

lemma extend_primitive_vec {x y z : ℤ} (hgcd : Int.gcd x (Int.gcd y z) = 1) :
    ∃ M : Mat3, M.m11 = x ∧ M.m21 = y ∧ M.m31 = z ∧ M.det = 1 := by
  let g : ℕ := Int.gcd y z
  by_cases hg0 : g = 0
  · have hy0 : y = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.1
    have hz0 : z = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.2
    have hx1 : x.natAbs = 1 := by simpa [g, hg0] using hgcd
    have hxpm : x = 1 ∨ x = -1 := by omega
    rcases hxpm with rfl | rfl
    · exact ⟨⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩, rfl, hy0.symm, hz0.symm, by unfold Mat3.det; ring⟩
    · exact ⟨⟨-1, 0, 0, 0, -1, 0, 0, 0, 1⟩, rfl, hy0.symm, hz0.symm, by unfold Mat3.det; ring⟩
  · have hgpos : (0 : ℤ) < g := by omega
    have hgy : (g : ℤ) ∣ y := Int.gcd_dvd_left y z
    have hgz : (g : ℤ) ∣ z := Int.gcd_dvd_right y z
    obtain ⟨y', hy'⟩ := hgy
    obtain ⟨z', hz'⟩ := hgz
    have hbez1 : (g : ℤ) = y * Int.gcdA y z + z * Int.gcdB y z := Int.gcd_eq_gcd_ab y z
    set s := Int.gcdA y z
    set t := Int.gcdB y z
    have hst : y' * s + z' * t = 1 := by
      have : (g : ℤ) * (y' * s + z' * t) = (g : ℤ) * 1 := by
        calc (g : ℤ) * (y' * s + z' * t) = (g : ℤ) * y' * s + (g : ℤ) * z' * t := by ring
          _ = y * s + z * t := by rw [← hy', ← hz']
          _ = (g : ℤ) := hbez1.symm
          _ = (g : ℤ) * 1 := by ring
      exact mul_left_cancel₀ (ne_of_gt hgpos) this
    have hbez2 : (1 : ℤ) = x * Int.gcdA x (g : ℤ) + (g : ℤ) * Int.gcdB x (g : ℤ) := by
      have h1 := Int.gcd_eq_gcd_ab x (g : ℤ)
      have h2 : Int.gcd x (g : ℤ) = 1 := by simpa [g] using hgcd
      rw [h2] at h1
      simpa using h1
    set u := Int.gcdA x (g : ℤ)
    set v := Int.gcdB x (g : ℤ)
    refine ⟨⟨x, -v, 0, y, u * y', -t, z, u * z', s⟩, rfl, rfl, rfl, ?_⟩
    unfold Mat3.det
    calc
      x * (u * y' * s - -t * (u * z')) - -v * (y * s - -t * z) + 0 * (y * (u * z') - u * y' * z)
        = x * u * (y' * s + z' * t) + v * (y * s + z * t) := by ring
      _ = x * u * 1 + v * (g : ℤ) := by rw [hst, ← hbez1]
      _ = x * u + (g : ℤ) * v := by ring
      _ = 1 := hbez2.symm

lemma det3_min_eq_one {G' : Sym3} {a : ℕ} (ha_pos : 0 < a) (hG'pos : G'.posDef)
    (hG'det : G'.det = 3) (hG'a : G'.a = (a : ℤ))
    (hG'min : ∀ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → (a : ℤ) ≤ G'.eval x y z) :
    a = 1 := by
  let A2 := G'.a * G'.b - G'.d ^ 2
  let B2 := G'.a * G'.f - G'.d * G'.e
  let C2 := G'.a * G'.c - G'.e ^ 2
  have hA2pos : 0 < A2 := hG'pos.2.1
  have hD2 : A2 * C2 - B2 ^ 2 = 3 * (a : ℤ) := by
    have hschur : A2 * C2 - B2 ^ 2 = G'.a * G'.det := by
      dsimp [A2, B2, C2, Sym3.det]; ring
    rw [hschur, hG'a, hG'det]
    ring
  obtain ⟨p, q, r, s, hdet2, hA2', hB2', hAC2', hD2'⟩ :=
    binary_reduce A2.toNat A2 B2 C2 le_rfl hA2pos (by omega)
  set u := A2 * p ^ 2 + 2 * B2 * p * r + C2 * r ^ 2
  set v_b := A2 * p * q + B2 * (p * s + q * r) + C2 * r * s
  set w_c := A2 * q ^ 2 + 2 * B2 * q * s + C2 * s ^ 2
  have hu_bound : u ^ 2 ≤ 4 * (a : ℤ) := by
    have h1 : 3 * u ^ 2 ≤ 4 * (u * w_c - v_b ^ 2) := by
      nlinarith only [hA2', hB2', hAC2']
    have h2 : u * w_c - v_b ^ 2 = 3 * (a : ℤ) := by linarith only [hD2', hD2]
    nlinarith only [h1, h2]
  have hpr_ne : p ≠ 0 ∨ r ≠ 0 := by
    by_contra h0
    push Not at h0
    obtain ⟨rfl, rfl⟩ := h0
    ring_nf at hdet2
    omega
  obtain ⟨x, hx⟩ := exists_nearest_mul (show (0 : ℤ) < a by omega) (G'.d * p + G'.e * r)
  have hv_min : (a : ℤ) ≤ G'.eval x p r := hG'min x p r (by tauto)
  have hv_id : (a : ℤ) * G'.eval x p r = u + (G'.d * p + G'.e * r + x * (a : ℤ)) ^ 2 := by
    rw [← hG'a]
    dsimp [u, A2, B2, C2, Sym3.eval]
    ring
  have ha_z : (0 : ℤ) < (a : ℤ) := by omega
  have h3a2 : 3 * (a : ℤ) ^ 2 ≤ 4 * u := by
    have h1 : (a : ℤ) ^ 2 ≤ (a : ℤ) * G'.eval x p r := by nlinarith only [ha_z, hv_min]
    nlinarith only [h1, hv_id, hx]
  have h9a3 : 9 * (a : ℤ) ^ 3 ≤ 64 := by
    have h9a4 : 9 * (a : ℤ) ^ 4 ≤ 16 * u ^ 2 := by nlinarith only [h3a2, ha_z]
    have h64a : 9 * (a : ℤ) ^ 4 ≤ 64 * (a : ℤ) := by nlinarith only [h9a4, hu_bound]
    nlinarith only [h64a, ha_z]
  have hle1 : (a : ℤ) ≤ 1 := by
    by_contra hgt
    have h2 : (2 : ℤ) ≤ (a : ℤ) := by omega
    have h4 : (4 : ℤ) ≤ (a : ℤ) ^ 2 := by nlinarith only [h2]
    have h8 : (8 : ℤ) ≤ (a : ℤ) ^ 3 := by nlinarith only [h2, h4]
    nlinarith only [h9a3, h8]
  omega

lemma det3_represents_one {G : Sym3} (hG : G.posDef) (hdet : G.det = 3) :
    ∃ x y z : ℤ, G.eval x y z = 1 := by
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ G.eval x y z = (n : ℤ) := by
    refine ⟨G.a.toNat, ?_, 1, 0, 0, Or.inl one_ne_zero, ?_⟩
    · have := hG.1; omega
    · unfold Sym3.eval; have := hG.1; omega
  classical
  let a := Nat.find hex
  have ha_spec := Nat.find_spec hex
  have ha_pos : 0 < a := ha_spec.1
  obtain ⟨x0, y0, z0, hne0, heval0⟩ := ha_spec.2
  have ha_min : ∀ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → (a : ℤ) ≤ G.eval x y z := by
    intro x y z hne
    have hpos := Sym3.eval_pos hG hne
    by_contra hlt
    push Not at hlt
    have hm : (G.eval x y z).toNat < a := by omega
    have hfind := Nat.find_min hex hm
    apply hfind
    exact ⟨by omega, x, y, z, hne, by omega⟩
  let g : ℕ := Int.gcd x0 (Int.gcd y0 z0)
  have hg_ne : g ≠ 0 := by
    intro h0
    have hx : x0 = 0 := (Int.gcd_eq_zero_iff.mp h0).1
    have hyz : Int.gcd y0 z0 = 0 := by
      have := (Int.gcd_eq_zero_iff.mp h0).2
      omega
    have hy : y0 = 0 := (Int.gcd_eq_zero_iff.mp hyz).1
    have hz : z0 = 0 := (Int.gcd_eq_zero_iff.mp hyz).2
    rcases hne0 with h | h | h <;> exact h (by assumption)
  have hgx : (g : ℤ) ∣ x0 := Int.gcd_dvd_left x0 (Int.gcd y0 z0 : ℤ)
  have hgyz : (g : ℤ) ∣ (Int.gcd y0 z0 : ℤ) := Int.gcd_dvd_right x0 (Int.gcd y0 z0 : ℤ)
  have hgy : (g : ℤ) ∣ y0 := dvd_trans hgyz (Int.gcd_dvd_left y0 z0)
  have hgz : (g : ℤ) ∣ z0 := dvd_trans hgyz (Int.gcd_dvd_right y0 z0)
  obtain ⟨x1, hx1⟩ := hgx
  obtain ⟨y1, hy1⟩ := hgy
  obtain ⟨z1, hz1⟩ := hgz
  have hne1 : x1 ≠ 0 ∨ y1 ≠ 0 ∨ z1 ≠ 0 := by
    by_contra h0
    push Not at h0
    obtain ⟨rfl, rfl, rfl⟩ := h0
    simp only [mul_zero] at hx1 hy1 hz1
    rcases hne0 with h | h | h <;> exact h (by assumption)
  have heval_scale : G.eval x0 y0 z0 = (g : ℤ) ^ 2 * G.eval x1 y1 z1 := by
    rw [hx1, hy1, hz1]
    unfold Sym3.eval
    ring
  have hg1 : g = 1 := by
    have hmin1 := ha_min x1 y1 z1 hne1
    have ha_z : (0 : ℤ) < (a : ℤ) := by omega
    have ha_eq : G.eval x0 y0 z0 = (a : ℤ) := heval0
    by_contra hne
    have h2 : (2 : ℤ) ≤ (g : ℤ) := by omega
    have h4 : (4 : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith only [h2]
    nlinarith only [heval_scale, hmin1, ha_z, ha_eq, h4]
  have hprim : Int.gcd x0 (Int.gcd y0 z0) = 1 := hg1
  obtain ⟨P, hP1, hP2, hP3, hPdet⟩ := extend_primitive_vec hprim
  have hG'pos : (G.conj P).posDef := Sym3.posDef_conj hG (by rw [hPdet]; norm_num)
  have hG'det : (G.conj P).det = 3 := by
    rw [Sym3.det_conj, hPdet, hdet]
    norm_num
  have hG'a : (G.conj P).a = (a : ℤ) := by
    dsimp [Sym3.conj]
    rw [hP1, hP2, hP3]
    exact heval0
  have hG'min : ∀ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → (a : ℤ) ≤ (G.conj P).eval x y z := by
    intro x y z hne
    rw [Sym3.eval_conj]
    apply ha_min
    by_contra h0
    push Not at h0
    obtain ⟨h1, h2, h3⟩ := h0
    have hPne : P.det ≠ 0 := by rw [hPdet]; norm_num
    have hx : P.det * x = 0 := by
      unfold Mat3.det
      linear_combination (P.m22 * P.m33 - P.m23 * P.m32) * h1 -
        (P.m12 * P.m33 - P.m13 * P.m32) * h2 + (P.m12 * P.m23 - P.m13 * P.m22) * h3
    have hy : P.det * y = 0 := by
      unfold Mat3.det
      linear_combination -(P.m21 * P.m33 - P.m23 * P.m31) * h1 +
        (P.m11 * P.m33 - P.m13 * P.m31) * h2 - (P.m11 * P.m23 - P.m13 * P.m21) * h3
    have hz : P.det * z = 0 := by
      unfold Mat3.det
      linear_combination (P.m21 * P.m32 - P.m22 * P.m31) * h1 -
        (P.m11 * P.m32 - P.m12 * P.m31) * h2 + (P.m11 * P.m22 - P.m12 * P.m21) * h3
    rcases hne with h | h | h
    · exact h ((mul_eq_zero.mp hx).resolve_left hPne)
    · exact h ((mul_eq_zero.mp hy).resolve_left hPne)
    · exact h ((mul_eq_zero.mp hz).resolve_left hPne)
  have ha1 : a = 1 := det3_min_eq_one ha_pos hG'pos hG'det hG'a hG'min
  have heval1 : G.eval x0 y0 z0 = 1 := by
    change G.eval x0 y0 z0 = (a : ℤ) at heval0
    rw [heval0, ha1]
    norm_num
  exact ⟨x0, y0, z0, heval1⟩

lemma form122_ne_five_mod_eight (x y z : ℤ) :
    (x ^ 2 + 2 * y ^ 2 + 2 * y * z + 2 * z ^ 2) % 8 ≠ 5 := by
  have hx : x ^ 2 % 8 = (x % 4) ^ 2 % 8 := by
    have h := Int.mul_ediv_add_emod x 4
    have : x ^ 2 = 8 * (2 * (x / 4) ^ 2 + (x / 4) * (x % 4)) + (x % 4) ^ 2 := by
      linear_combination (x + (4 * (x / 4) + x % 4)) * h.symm
    omega
  have hyz : (2 * y ^ 2 + 2 * y * z + 2 * z ^ 2) % 8 =
      (2 * (y % 4) ^ 2 + 2 * (y % 4) * (z % 4) + 2 * (z % 4) ^ 2) % 8 := by
    have hy := Int.mul_ediv_add_emod y 4
    have hz := Int.mul_ediv_add_emod z 4
    have : 2 * y ^ 2 + 2 * y * z + 2 * z ^ 2 =
        8 * (4 * (y / 4) ^ 2 + 2 * (y / 4) * (y % 4) + 4 * (y / 4) * (z / 4) +
          (y / 4) * (z % 4) + (y % 4) * (z / 4) + 4 * (z / 4) ^ 2 + 2 * (z / 4) * (z % 4)) +
        (2 * (y % 4) ^ 2 + 2 * (y % 4) * (z % 4) + 2 * (z % 4) ^ 2) := by
      linear_combination (2 * y + 2 * (4 * (y / 4) + y % 4) + 2 * z) * hy.symm +
        (2 * (4 * (y / 4) + y % 4) + 2 * z + 2 * (4 * (z / 4) + z % 4)) * hz.symm
    omega
  have rx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have ry : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  have rz : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  rcases rx with hx0 | hx0 | hx0 | hx0 <;>
  rcases ry with hy0 | hy0 | hy0 | hy0 <;>
  rcases rz with hz0 | hz0 | hz0 | hz0 <;>
  simp [hx0, hy0, hz0] at hx hyz <;> omega

lemma det3_adj_rep {G : Sym3} (hG : G.posDef) (hdet : G.det = 3) (ha5 : G.a % 8 = 5) :
    ∃ X Y Z : ℤ, 3 * X ^ 2 + 3 * Y ^ 2 + Z ^ 2 = G.a * G.b - G.d ^ 2 := by
  obtain ⟨x0, y0, z0, heval0⟩ := det3_represents_one hG hdet
  have hprim : Int.gcd x0 (Int.gcd y0 z0) = 1 := by
    let g := Int.gcd x0 (Int.gcd y0 z0)
    have hgx : (g : ℤ) ∣ x0 := Int.gcd_dvd_left x0 (Int.gcd y0 z0 : ℤ)
    have hgyz : (g : ℤ) ∣ (Int.gcd y0 z0 : ℤ) := Int.gcd_dvd_right x0 (Int.gcd y0 z0 : ℤ)
    have hgy : (g : ℤ) ∣ y0 := dvd_trans hgyz (Int.gcd_dvd_left y0 z0)
    have hgz : (g : ℤ) ∣ z0 := dvd_trans hgyz (Int.gcd_dvd_right y0 z0)
    obtain ⟨x1, hx1⟩ := hgx
    obtain ⟨y1, hy1⟩ := hgy
    obtain ⟨z1, hz1⟩ := hgz
    have h1 : (g : ℤ) ^ 2 * G.eval x1 y1 z1 = 1 := by
      have : G.eval x0 y0 z0 = (g : ℤ) ^ 2 * G.eval x1 y1 z1 := by
        rw [hx1, hy1, hz1]; unfold Sym3.eval; ring
      linarith
    have hg2 : (g : ℤ) ^ 2 = 1 := by
      have hdvd : (g : ℤ) ^ 2 ∣ 1 := ⟨G.eval x1 y1 z1, h1.symm⟩
      have hne0 : (g : ℤ) ^ 2 ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; norm_num at h1
      have hpos : 0 < (g : ℤ) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne0)
      have hle : (g : ℤ) ^ 2 ≤ 1 := Int.le_of_dvd one_pos hdvd
      omega
    nlinarith
  obtain ⟨P1, hP1a, hP1b, hP1c, hP1det⟩ := extend_primitive_vec hprim
  let G1 := G.conj P1
  have hG1a : G1.a = 1 := by
    dsimp [G1, Sym3.conj]
    rw [hP1a, hP1b, hP1c]
    exact heval0
  have hG1det : G1.det = 3 := by
    dsimp [G1]
    rw [Sym3.det_conj, hP1det, hdet]
    norm_num
  have hG1pos : G1.posDef := Sym3.posDef_conj hG (by rw [hP1det]; norm_num)
  let P2 : Mat3 := ⟨1, -G1.d, -G1.e, 0, 1, 0, 0, 0, 1⟩
  have hP2det : P2.det = 1 := by unfold Mat3.det P2; ring
  let G2 := G1.conj P2
  have hG2a : G2.a = 1 := by dsimp [G2, P2, Sym3.conj, Sym3.eval]; rw [hG1a]; ring
  have hG2d : G2.d = 0 := by dsimp [G2, P2, Sym3.conj, Sym3.bilin]; rw [hG1a]; ring
  have hG2e : G2.e = 0 := by dsimp [G2, P2, Sym3.conj, Sym3.bilin]; rw [hG1a]; ring
  have hG2det : G2.det = 3 := by
    dsimp [G2]; rw [Sym3.det_conj, hP2det, hG1det]; norm_num
  have hG2pos : G2.posDef := Sym3.posDef_conj hG1pos (by rw [hP2det]; norm_num)
  have hBdet : G2.b * G2.c - G2.f ^ 2 = 3 := by
    have : G2.det = G2.a * (G2.b * G2.c - G2.f ^ 2) := by
      unfold Sym3.det; rw [hG2d, hG2e]; ring
    rw [hG2a, one_mul] at this
    linarith
  have hG2b : 0 < G2.b := by
    have := hG2pos.2.1
    rw [hG2a, hG2d] at this
    nlinarith
  obtain ⟨p, q, r, s, hdet2, hA', hB', hAC', hD'⟩ :=
    binary_reduce G2.b.toNat G2.b G2.f G2.c le_rfl hG2b (by omega)
  set A' := G2.b * p ^ 2 + 2 * G2.f * p * r + G2.c * r ^ 2
  set B' := G2.b * p * q + G2.f * (p * s + q * r) + G2.c * r * s
  set C' := G2.b * q ^ 2 + 2 * G2.f * q * s + G2.c * s ^ 2
  have hD3 : A' * C' - B' ^ 2 = 3 := by linarith only [hD', hBdet]
  have hA'le : A' ≤ 2 := by
    have h1 : 3 * A' ^ 2 ≤ 12 := by nlinarith only [hA', hB', hAC', hD3]
    nlinarith only [h1]
  have hA'cases : A' = 1 ∨ A' = 2 := by omega
  rcases hA'cases with hA1 | hA2
  · have hB0 : B' = 0 := by nlinarith only [hA1, hB']
    have hC3 : C' = 3 := by nlinarith only [hA1, hB0, hD3]
    let P3 : Mat3 := ⟨1, 0, 0, 0, p, q, 0, r, s⟩
    have hP3det : P3.det = 1 := by unfold Mat3.det P3; linear_combination hdet2
    let M := (P1.mul P2).mul P3
    have hMdet : M.det ^ 2 = 1 := by
      dsimp [M]
      rw [Mat3.det_mul, Mat3.det_mul, hP1det, hP2det, hP3det]
      norm_num
    have hconj : G.conj M = ⟨1, 1, 3, 0, 0, 0⟩ := by
      dsimp [M]
      rw [← Sym3.conj_mul, ← Sym3.conj_mul]
      change G2.conj P3 = ⟨1, 1, 3, 0, 0, 0⟩
      simp only [Sym3.conj, Sym3.eval, Sym3.bilin, P3, Sym3.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hG2a]; ring
      · have h_eq : G2.b * p ^ 2 + G2.c * r ^ 2 + 2 * G2.f * p * r = A' := by dsimp [A']; ring
        rw [hG2a, hG2d, hG2e]; linarith only [h_eq, hA1]
      · have h_eq : G2.b * q ^ 2 + G2.c * s ^ 2 + 2 * G2.f * q * s = C' := by dsimp [C']; ring
        rw [hG2a, hG2d, hG2e]; linarith only [h_eq, hC3]
      · rw [hG2a, hG2d, hG2e]; ring
      · rw [hG2a, hG2d, hG2e]; ring
      · have h_eq : G2.b * p * q + G2.c * r * s + G2.f * (p * s + r * q) = B' := by dsimp [B']; ring
        rw [hG2a, hG2d, hG2e]; linarith only [h_eq, hB0]
    exact ⟨M.m31, M.m32, M.m33, diag113_adjugate hMdet hconj⟩
  ·
    have hBpm : B' = 1 ∨ B' = -1 := by
      have h1 : B' ^ 2 ≤ 1 := by nlinarith only [hA2, hB']
      have h2 : 2 * C' - B' ^ 2 = 3 := by nlinarith only [hA2, hD3]
      have h3 : B' ^ 2 = 1 := by omega
      have h4 : (B' - 1) * (B' + 1) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp h4 with h | h <;> omega
    have hC2 : C' = 2 := by
      rcases hBpm with h | h <;> nlinarith only [hA2, h, hD3]
    let eps : ℤ := B'
    have heps2 : eps ^ 2 = 1 := by rcases hBpm with h | h <;> simp [eps, h]
    let P3 : Mat3 := ⟨1, 0, 0, 0, p, eps * q, 0, r, eps * s⟩
    have hP3det : P3.det = eps := by unfold Mat3.det P3; linear_combination eps * hdet2
    let M := (P1.mul P2).mul P3
    have hMdet2 : M.det ^ 2 = 1 := by
      dsimp [M]
      rw [Mat3.det_mul, Mat3.det_mul, hP1det, hP2det, hP3det]
      nlinarith only [heps2]
    let v1 := M.det * (M.m22 * M.m33 - M.m23 * M.m32)
    let v2 := M.det * (-(M.m21 * M.m33 - M.m23 * M.m31))
    let v3 := M.det * (M.m21 * M.m32 - M.m22 * M.m31)
    have hMv1 : M.m11 * v1 + M.m12 * v2 + M.m13 * v3 = 1 := by
      have h1 : M.m11 * v1 + M.m12 * v2 + M.m13 * v3 = M.det ^ 2 := by
        dsimp [v1, v2, v3, Mat3.det]; ring
      rw [h1, hMdet2]
    have hMv2 : M.m21 * v1 + M.m22 * v2 + M.m23 * v3 = 0 := by
      dsimp [v1, v2, v3]; ring
    have hMv3 : M.m31 * v1 + M.m32 * v2 + M.m33 * v3 = 0 := by
      dsimp [v1, v2, v3]; ring
    have hGval : (G.conj M).eval v1 v2 v3 = G.a := by
      rw [Sym3.eval_conj, hMv1, hMv2, hMv3]
      unfold Sym3.eval
      ring
    have hconj2 : G.conj M = ⟨1, 2, 2, 0, 0, 1⟩ := by
      dsimp [M]
      rw [← Sym3.conj_mul, ← Sym3.conj_mul]
      change G2.conj P3 = ⟨1, 2, 2, 0, 0, 1⟩
      simp only [Sym3.conj, Sym3.eval, Sym3.bilin, P3, Sym3.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hG2a]; ring
      · have h_eq : G2.b * p ^ 2 + G2.c * r ^ 2 + 2 * G2.f * p * r = A' := by dsimp [A']; ring
        rw [hG2a, hG2d, hG2e]; linarith only [h_eq, hA2]
      · have h_eq : G2.b * (eps * q) ^ 2 + G2.c * (eps * s) ^ 2 + 2 * G2.f * (eps * q) * (eps * s) =
            eps ^ 2 * C' := by dsimp [C']; ring
        rw [hG2a, hG2d, hG2e]
        have h_val : eps ^ 2 * C' = 2 := by rw [heps2, hC2]; norm_num
        linarith only [h_eq, h_val]
      · rw [hG2a, hG2d, hG2e]; ring
      · rw [hG2a, hG2d, hG2e]; ring
      · have h_eq : G2.b * p * (eps * q) + G2.c * r * (eps * s) +
            G2.f * (p * (eps * s) + r * (eps * q)) = eps * B' := by dsimp [B']; ring
        rw [hG2a, hG2d, hG2e]
        have hBB : eps * B' = 1 := by dsimp [eps]; linarith only [heps2]
        linarith only [h_eq, hBB]
    rw [hconj2] at hGval
    have h5 : (v1 ^ 2 + 2 * v2 ^ 2 + 2 * v2 * v3 + 2 * v3 ^ 2) % 8 = 5 := by
      have : v1 ^ 2 + 2 * v2 ^ 2 + 2 * v2 * v3 + 2 * v3 ^ 2 = G.a := by
        unfold Sym3.eval at hGval
        linarith only [hGval]
      rw [this]
      exact ha5
    exact absurd h5 (form122_ne_five_mod_eight v1 v2 v3)

abbrev Det3AdjProp : Prop :=
  ∀ G : Sym3, G.posDef → G.det = 3 → G.a % 8 = 5 →
    ∃ X Y Z : ℤ, 3 * X ^ 2 + 3 * Y ^ 2 + Z ^ 2 = G.a * G.b - G.d ^ 2

abbrev Rep113Prop : Prop :=
  ∀ m : ℕ, m % 3 = 2 → ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (m : ℤ)

lemma exists_dirichlet_prime {m : ℕ} (hm5 : 5 ≤ m) (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ 6 * m + 10 < q ∧ q % 24 = 5 ∧ (m : ℤ) ∣ (q : ℤ) + 3 := by
  have hcop24m : Nat.Coprime 24 m := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num]
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.pow_left
      exact Nat.Coprime.symm (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hm2))
    · exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)
  let r := Nat.chineseRemainder hcop24m 5 (m - 3)
  have hr24 : r.1 % 24 = 5 := by
    have h := r.2.1
    rw [Nat.ModEq] at h
    omega
  have hrm : r.1 % m = m - 3 := by
    have h := r.2.2
    rw [Nat.ModEq] at h
    have hlt : m - 3 < m := by omega
    rw [Nat.mod_eq_of_lt hlt] at h
    exact h
  have hcop_r24 : r.1.Coprime 24 := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hr24]
    norm_num
  have hcop_rm : r.1.Coprime m := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hrm]
    have h3 : Nat.Coprime 3 m :=
      (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)
    have hsub : Nat.gcd (m - 3) m = Nat.gcd 3 m := by
      have heq : m = 3 + (m - 3) := by omega
      calc Nat.gcd (m - 3) m = Nat.gcd (m - 3) (3 + (m - 3)) := by nth_rw 2 [heq]
        _ = Nat.gcd (m - 3) 3 := Nat.gcd_add_self_right (m - 3) 3
        _ = Nat.gcd 3 (m - 3) := Nat.gcd_comm _ _
        _ = Nat.gcd 3 ((m - 3) + 3) := (Nat.gcd_add_self_right 3 (m - 3)).symm
        _ = Nat.gcd 3 m := by rw [add_comm, ← heq]
    rw [hsub]
    exact h3
  have hcop_r : r.1.Coprime (24 * m) := Nat.Coprime.mul_right hcop_r24 hcop_rm
  obtain ⟨q, hqgt, hqp, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (6 * m + 10) (by omega : 24 * m ≠ 0) hcop_r
  have hq24 : q % 24 = 5 := by
    have h1 : q ≡ r.1 [MOD 24] := Nat.ModEq.of_mul_right m hqmod
    rw [Nat.ModEq] at h1
    omega
  have hqm : q % m = m - 3 := by
    have h1 : q ≡ r.1 [MOD m] := Nat.ModEq.of_mul_left 24 hqmod
    rw [Nat.ModEq] at h1
    omega
  have hdvd : (m : ℤ) ∣ (q : ℤ) + 3 := by
    have hdiv : (q + 3) % m = 0 := by
      rw [Nat.add_mod, hqm]
      have h1 : m - 3 + 3 % m = m := by
        rw [Nat.mod_eq_of_lt (by omega : 3 < m)]
        omega
      rw [h1, Nat.mod_self]
    exact Int.dvd_of_emod_eq_zero (by exact_mod_cast hdiv)
  exact ⟨q, hqp, hqgt, hq24, hdvd⟩

lemma jacobiSym_neg_three_of_odd {m : ℕ} (hm2 : m % 2 = 1) :
    (m % 3 = 1 → jacobiSym (-3) m = 1) ∧ (m % 3 = 2 → jacobiSym (-3) m = -1) := by
  have hodd : Odd m := Nat.odd_iff.mpr hm2
  have hmod : jacobiSym (-3) m = jacobiSym (-3) (m % 12) := by
    have h := jacobiSym.mod_right (-3) hodd
    simpa using h
  have h12 : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
  constructor
  · intro hm3
    rw [hmod]
    have hcases : m % 12 = 1 ∨ m % 12 = 7 := by omega
    rcases hcases with h | h <;> rw [h]
    · exact jacobiSym.one_right (-3)
    · rw [jacobiSym.mod_left]
      change jacobiSym 4 7 = 1
      exact jacobiSym.at_four ⟨3, rfl⟩
  · intro hm3
    rw [hmod]
    have hcases : m % 12 = 5 ∨ m % 12 = 11 := by omega
    rcases hcases with h | h <;> rw [h]
    · rw [jacobiSym.mod_left]
      change jacobiSym 2 5 = -1
      rw [jacobiSym.at_two (show Odd 5 from ⟨2, rfl⟩), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num
    · rw [jacobiSym.mod_left]
      change jacobiSym (2 * 4) 11 = -1
      rw [jacobiSym.mul_left, jacobiSym.at_two (show Odd 11 from ⟨5, rfl⟩),
        jacobiSym.at_four (show Odd 11 from ⟨5, rfl⟩), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num

lemma jacobiSym_aux_values {q m : ℕ} (hq24 : q % 24 = 5) (hm2 : m % 2 = 1)
    (hdvd : (m : ℤ) ∣ (q : ℤ) + 3) :
    jacobiSym (-1) q = 1 ∧ jacobiSym 2 q = -1 ∧ jacobiSym 3 q = -1 ∧
      jacobiSym (m : ℤ) q = jacobiSym (-3) m := by
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm_odd : Odd m := Nat.odd_iff.mpr hm2
  have hneg1 : jacobiSym (-1) q = 1 := by
    rw [jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four (by omega)]
  have h2 : jacobiSym 2 q = -1 := by
    rw [jacobiSym.at_two hqodd, ZMod.χ₈_nat_eq_if_mod_eight]
    have hq8 : q % 8 = 5 := by omega
    have hq2 : q % 2 = 1 := by omega
    simp [hq8, hq2]
  have h3 : jacobiSym 3 q = -1 := by
    change jacobiSym ((3 : ℕ) : ℤ) q = -1
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (show Odd 3 from ⟨1, rfl⟩) (by omega : q % 4 = 1)]
    rw [jacobiSym.mod_left]
    have hq3 : ((q : ℤ) % (3 : ℕ)) = 2 := by omega
    rw [hq3, jacobiSym.at_two (show Odd 3 from ⟨1, rfl⟩), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  have hm_val : jacobiSym (m : ℤ) q = jacobiSym (-3) m := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd (by omega : q % 4 = 1)]
    apply jacobiSym.mod_left'
    obtain ⟨k, hk⟩ := hdvd
    have : (q : ℤ) = (m : ℤ) * k + (-3) := by linarith
    rw [this, Int.mul_add_emod_self_left]
  exact ⟨hneg1, h2, h3, hm_val⟩

lemma exists_sq_sub_dvd_of_jacobiSym_eq_one {q : ℕ} (hq : q.Prime) {c : ℤ}
    (hJ : jacobiSym c q = 1) : ∃ a : ℤ, (q : ℤ) ∣ a ^ 2 - c := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  refine ⟨(r.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hr' : ((r.val : ℕ) : ZMod q) = r := ZMod.natCast_zmod_val r
  rw [hr', sq, ← hr, sub_self]

lemma exists_113_of_prime (hdet3 : Det3AdjProp) {M q : ℕ} (hM : 0 < M)
    (hq : q.Prime) (hqgt : 3 * M < q) (hq8 : q % 8 = 5)
    (hdvdM : (M : ℤ) ∣ (q : ℤ) + 3) (hJ : jacobiSym (-(3 * (M : ℤ))) q = 1) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (M : ℤ) := by
  obtain ⟨a, ha⟩ := exists_sq_sub_dvd_of_jacobiSym_eq_one hq hJ
  have ha' : (q : ℤ) ∣ a ^ 2 + 3 * (M : ℤ) := by
    convert ha using 1; ring
  have hq_not_dvd_a : ¬ ((q : ℤ) ∣ a) := by
    intro hqa
    have hq3M : (q : ℤ) ∣ 3 * (M : ℤ) := by
      have h1 : (q : ℤ) ∣ a ^ 2 := dvd_pow hqa (by norm_num)
      have h2 := dvd_sub ha' h1
      have h3 : a ^ 2 + 3 * (M : ℤ) - a ^ 2 = 3 * (M : ℤ) := by ring
      rwa [h3] at h2
    have hle := Int.le_of_dvd (by omega : (0 : ℤ) < 3 * (M : ℤ)) hq3M
    omega
  have hcop_qa : Int.gcd a (q : ℤ) = 1 := by
    have h1 : Nat.Coprime q a.natAbs :=
      (Nat.Prime.coprime_iff_not_dvd hq).mpr (fun hdiv => hq_not_dvd_a (Int.natCast_dvd.mpr hdiv))
    have h2 : a.natAbs.gcd q = 1 := Nat.Coprime.symm h1
    simpa [Int.gcd] using h2
  have hbez := Int.gcd_eq_gcd_ab a (q : ℤ)
  rw [hcop_qa] at hbez
  let b : ℤ := -3 * Int.gcdA a (q : ℤ)
  have hab : (q : ℤ) ∣ a * b + 3 := by
    refine ⟨3 * Int.gcdB a (q : ℤ), ?_⟩
    dsimp [b]
    linear_combination 3 * hbez
  obtain ⟨g22, hg22⟩ := ha'
  obtain ⟨g23, hg23⟩ := hab
  have hdiv_M : (M : ℤ) ∣ (M : ℤ) * b ^ 2 + 3 + (q : ℤ) := by
    have h1 : (M : ℤ) ∣ (M : ℤ) * b ^ 2 := dvd_mul_right _ _
    have h2 := dvd_add h1 hdvdM
    have h3 : (M : ℤ) * b ^ 2 + ((q : ℤ) + 3) = (M : ℤ) * b ^ 2 + 3 + (q : ℤ) := by ring
    rwa [h3] at h2
  have hdiv_q : (q : ℤ) ∣ (M : ℤ) * b ^ 2 + 3 + (q : ℤ) := by
    have h3 : (q : ℤ) ∣ 3 * ((M : ℤ) * b ^ 2 + 3 + (q : ℤ)) := by
      have hid : 3 * ((M : ℤ) * b ^ 2 + 3 + (q : ℤ)) =
          (a ^ 2 + 3 * (M : ℤ)) * b ^ 2 + (3 - a * b) * (a * b + 3) + 3 * (q : ℤ) := by ring
      rw [hid, hg22, hg23]
      exact ⟨g22 * b ^ 2 + (3 - a * b) * g23 + 3, by ring⟩
    have hcop_q3 : IsCoprime (q : ℤ) 3 := by
      have h3q : Nat.Coprime q 3 :=
        (Nat.Prime.coprime_iff_not_dvd hq).mpr (by intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
      exact_mod_cast h3q.isCoprime
    exact hcop_q3.dvd_of_dvd_mul_left h3
  have hcop_qM : IsCoprime (q : ℤ) (M : ℤ) := by
    have hqM : Nat.Coprime q M :=
      (Nat.Prime.coprime_iff_not_dvd hq).mpr (by intro h; have := Nat.le_of_dvd hM h; omega)
    exact_mod_cast hqM.isCoprime
  have hdiv_qM : ((q : ℤ) * (M : ℤ)) ∣ (M : ℤ) * b ^ 2 + 3 + (q : ℤ) :=
    hcop_qM.mul_dvd hdiv_q hdiv_M
  obtain ⟨g33, hg33⟩ := hdiv_qM
  let G : Sym3 := ⟨q, g22, g33, a, b, g23⟩
  have hGab : G.a * G.b - G.d ^ 2 = 3 * (M : ℤ) := by
    dsimp [G]; linarith
  have hGdet : G.det = 3 := by
    have hqMne : (q : ℤ) * (M : ℤ) ≠ 0 := by
      have : (0 : ℤ) < q := by omega
      have : (0 : ℤ) < M := by omega
      positivity
    have hmul : (q : ℤ) * (M : ℤ) * G.det = (q : ℤ) * (M : ℤ) * 3 := by
      dsimp [G, Sym3.det]
      linear_combination
        -(3 * (M : ℤ)) * hg33 +
        ((M : ℤ) * b ^ 2 - (q : ℤ) * (M : ℤ) * g33) * hg22 +
        ((M : ℤ) * (q : ℤ) * g23 - (M : ℤ) * (a * b - 3)) * hg23
    exact mul_left_cancel₀ hqMne hmul
  have hGpos : G.posDef := ⟨by dsimp [G]; omega, by rw [hGab]; omega, by rw [hGdet]; norm_num⟩
  have hGa5 : G.a % 8 = 5 := by dsimp [G]; omega
  obtain ⟨X, Y, Z, hXYZ⟩ := hdet3 G hGpos hGdet hGa5
  rw [hGab] at hXYZ
  have hZ3 : 3 ∣ Z := by
    have hZ2 : Z ^ 2 % 3 = 0 := by omega
    have hz : Z % 3 = 0 ∨ Z % 3 = 1 ∨ Z % 3 = 2 := by omega
    have hz2 : Z ^ 2 % 3 = (Z % 3) ^ 2 % 3 := by
      have h := Int.mul_ediv_add_emod Z 3
      have : Z ^ 2 = 3 * (3 * (Z / 3) ^ 2 + 2 * (Z / 3) * (Z % 3)) + (Z % 3) ^ 2 := by
        linear_combination (Z + (3 * (Z / 3) + Z % 3)) * h.symm
      omega
    rcases hz with h | h | h
    · exact Int.dvd_of_emod_eq_zero h
    · simp [h] at hz2; omega
    · simp [h] at hz2; omega
  obtain ⟨z, rfl⟩ := hZ3
  refine ⟨X, Y, z, ?_⟩
  linarith

lemma exists_113_of_mod_three_eq_two (hdet3 : Det3AdjProp) (n : ℕ) :
    ∀ m : ℕ, m ≤ n → m % 3 = 2 → ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (m : ℤ) := by
  induction n with
  | zero =>
    intro m hm h3; omega
  | succ n ih =>
    intro m hm h3
    by_cases h4 : m % 4 = 0
    · obtain ⟨x, y, z, hxyz⟩ := ih (m / 4) (by omega) (by omega)
      refine ⟨2 * x, 2 * y, 2 * z, ?_⟩
      have hm4 : (m : ℤ) = 4 * ((m / 4 : ℕ) : ℤ) := by omega
      linarith
    · by_cases h2 : m % 2 = 1
      · by_cases hm5 : 5 ≤ m
        · obtain ⟨q, hqp, hqgt, hq24, hdvd⟩ := exists_dirichlet_prime hm5 h2 (by omega)
          obtain ⟨hneg1, _, h3q, hmq⟩ := jacobiSym_aux_values hq24 h2 hdvd
          have hJm3 : jacobiSym (-3) m = -1 := (jacobiSym_neg_three_of_odd h2).2 h3
          have hJ : jacobiSym (-(3 * (m : ℤ))) q = 1 := by
            have hid : -(3 * (m : ℤ)) = (-1) * (3 * (m : ℤ)) := by ring
            rw [hid, jacobiSym.mul_left, jacobiSym.mul_left, hneg1, h3q, hmq, hJm3]
            norm_num
          exact exists_113_of_prime hdet3 (by omega) hqp (by omega) (by omega) hdvd hJ
        · have hm2 : m = 2 := by omega
          subst hm2
          exact ⟨1, 1, 0, by norm_num⟩
      · let m0 := m / 2
        have hm0_odd : m0 % 2 = 1 := by omega
        have hm0_3 : m0 % 3 = 1 := by omega
        by_cases hm0_5 : 5 ≤ m0
        · obtain ⟨q, hqp, hqgt, hq24, hdvd0⟩ := exists_dirichlet_prime hm0_5 hm0_odd (by omega)
          obtain ⟨hneg1, h2q, h3q, hmq⟩ := jacobiSym_aux_values hq24 hm0_odd hdvd0
          have hJm3 : jacobiSym (-3) m0 = 1 := (jacobiSym_neg_three_of_odd hm0_odd).1 hm0_3
          have hdvd_m : (m : ℤ) ∣ (q : ℤ) + 3 := by
            have h2dvd : (2 : ℤ) ∣ (q : ℤ) + 3 := by omega
            have hcop : IsCoprime (2 : ℤ) (m0 : ℤ) := by
              have : Nat.Coprime 2 m0 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm0_odd)
              exact_mod_cast this.isCoprime
            have hmul := hcop.mul_dvd h2dvd hdvd0
            have : (m : ℤ) = 2 * (m0 : ℤ) := by omega
            rwa [this]
          have hJ : jacobiSym (-(3 * (m : ℤ))) q = 1 := by
            have hid : -(3 * (m : ℤ)) = (-1) * (2 * (3 * (m0 : ℤ))) := by omega
            rw [hid, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left,
              hneg1, h2q, h3q, hmq, hJm3]
            norm_num
          exact exists_113_of_prime hdet3 (by omega) hqp (by omega) (by omega) hdvd_m hJ
        · have hm0_1 : m0 = 1 := by omega
          have hm2 : m = 2 := by omega
          subst hm2
          exact ⟨1, 1, 0, by norm_num⟩

lemma rep113_all : Rep113Prop := by
  intro m hm3
  exact exists_113_of_mod_three_eq_two (fun _ h1 h2 h3 => det3_adj_rep h1 h2 h3) m m le_rfl hm3

def conjA (w x y z a b c : ℤ) : ℤ :=
  (w ^ 2 + x ^ 2 - 3 * y ^ 2 - 3 * z ^ 2) * a + 2 * w * (y * c - z * b) +
    2 * x * (y * b + z * c)

def conjB (w x y z a b c : ℤ) : ℤ :=
  (w ^ 2 - x ^ 2 + 3 * y ^ 2 - 3 * z ^ 2) * b + 6 * w * z * a - 2 * w * x * c +
    6 * x * y * a + 6 * y * z * c

def conjC (w x y z a b c : ℤ) : ℤ :=
  (w ^ 2 - x ^ 2 - 3 * y ^ 2 + 3 * z ^ 2) * c + 2 * w * (x * b - 3 * y * a) +
    6 * x * z * a + 6 * y * z * b

lemma conj_norm (w x y z a b c : ℤ) :
    3 * (conjA w x y z a b c) ^ 2 + (conjB w x y z a b c) ^ 2 + (conjC w x y z a b c) ^ 2 =
      (w ^ 2 + x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2) ^ 2 * (3 * a ^ 2 + b ^ 2 + c ^ 2) := by
  unfold conjA conjB conjC
  ring

lemma sq_emod_three (u : ℤ) : u ^ 2 % 3 = 0 ∨ u ^ 2 % 3 = 1 := by
  have h := Int.mul_ediv_add_emod u 3
  have h2 : u ^ 2 = 3 * (3 * (u / 3) ^ 2 + 2 * (u / 3) * (u % 3)) + (u % 3) ^ 2 := by
    linear_combination (u + (3 * (u / 3) + u % 3)) * h.symm
  have hu : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hu with h0 | h0 | h0 <;> rw [h0] at h2 <;> omega

lemma three_dvd_of_conjA_swap {w x y z a b c : ℤ} (ha : (3 : ℤ) ∣ a)
    (hwx : ¬ (3 : ℤ) ∣ w ^ 2 + x ^ 2) (hyz : ¬ (3 : ℤ) ∣ y ^ 2 + z ^ 2)
    (h1 : (3 : ℤ) ∣ conjA w x y z a b c) (h2 : (3 : ℤ) ∣ conjA (-x) w y z a b c) :
    (3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c := by
  obtain ⟨a0, rfl⟩ := ha
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  unfold conjA at hk1 hk2
  have hP : (3 : ℤ) ∣ (w ^ 2 + x ^ 2) * (y * c - z * b) := by
    refine ⟨2 * (w * k1 - x * k2 - (w ^ 2 + x ^ 2 - 3 * y ^ 2 - 3 * z ^ 2) * a0 * (w - x)) -
      (w ^ 2 + x ^ 2) * (y * c - z * b), ?_⟩
    linear_combination (2 * w) * hk1 - (2 * x) * hk2
  have hQ : (3 : ℤ) ∣ (w ^ 2 + x ^ 2) * (y * b + z * c) := by
    refine ⟨2 * (x * k1 + w * k2 - (w ^ 2 + x ^ 2 - 3 * y ^ 2 - 3 * z ^ 2) * a0 * (x + w)) -
      (w ^ 2 + x ^ 2) * (y * b + z * c), ?_⟩
    linear_combination (2 * x) * hk1 + (2 * w) * hk2
  obtain ⟨p1, hp1⟩ := (Int.prime_three.dvd_or_dvd hP).resolve_left hwx
  obtain ⟨q1, hq1⟩ := (Int.prime_three.dvd_or_dvd hQ).resolve_left hwx
  have hb : (3 : ℤ) ∣ (y ^ 2 + z ^ 2) * b :=
    ⟨y * q1 - z * p1, by linear_combination y * hq1 - z * hp1⟩
  have hc : (3 : ℤ) ∣ (y ^ 2 + z ^ 2) * c :=
    ⟨y * p1 + z * q1, by linear_combination y * hp1 + z * hq1⟩
  exact ⟨(Int.prime_three.dvd_or_dvd hb).resolve_left hyz,
    (Int.prime_three.dvd_or_dvd hc).resolve_left hyz⟩

lemma exists_quat_rep {p : ℕ} (hp3 : 3 < p) (hp : p % 3 ≠ 0) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = (p : ℤ) ∧
      ¬ (3 : ℤ) ∣ y ^ 2 + z ^ 2 := by
  by_cases h2 : p % 3 = 2
  · have hm : (p - 3) % 3 = 2 := by omega
    obtain ⟨s, t, u, h⟩ := rep113_all (p - 3) hm
    have hc : ((p - 3 : ℕ) : ℤ) = (p : ℤ) - 3 := by omega
    refine ⟨s, t, u, 1, by linear_combination h + hc, ?_⟩
    intro hd
    have hu := sq_emod_three u
    omega
  · by_cases h4 : p = 4
    · subst h4
      exact ⟨1, 0, 1, 0, by norm_num, by norm_num⟩
    · by_cases h13 : p = 13
      · subst h13
        exact ⟨3, 1, 1, 0, by norm_num, by norm_num⟩
      · have h9 : p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7 := by omega
        rcases h9 with h9 | h9 | h9
        · have hm : (p - 4) / 3 % 3 = 2 := by omega
          obtain ⟨s, t, u, h⟩ := rep113_all ((p - 4) / 3) hm
          have hc : (((p - 4) / 3 : ℕ) : ℤ) * 3 = (p : ℤ) - 4 := by omega
          have hm' : (((p - 4) / 3 : ℕ) : ℤ) % 3 = 2 := by omega
          refine ⟨2, 3 * u, s, t, by linear_combination 3 * h + hc, ?_⟩
          intro hd
          omega
        · have hm : (p - 16) / 3 % 3 = 2 := by omega
          obtain ⟨s, t, u, h⟩ := rep113_all ((p - 16) / 3) hm
          have hc : (((p - 16) / 3 : ℕ) : ℤ) * 3 = (p : ℤ) - 16 := by omega
          have hm' : (((p - 16) / 3 : ℕ) : ℤ) % 3 = 2 := by omega
          refine ⟨4, 3 * u, s, t, by linear_combination 3 * h + hc, ?_⟩
          intro hd
          omega
        · have hm : (p - 1) / 3 % 3 = 2 := by omega
          obtain ⟨s, t, u, h⟩ := rep113_all ((p - 1) / 3) hm
          have hc : (((p - 1) / 3 : ℕ) : ℤ) * 3 = (p : ℤ) - 1 := by omega
          have hm' : (((p - 1) / 3 : ℕ) : ℤ) % 3 = 2 := by omega
          refine ⟨1, 3 * u, s, t, by linear_combination 3 * h + hc, ?_⟩
          intro hd
          omega

lemma lift_rep {p : ℕ} (hp3 : 3 < p) (hp : p % 3 ≠ 0) {e : ℕ} {a b c : ℤ}
    (ha : (3 : ℤ) ∣ a) (hbc : ¬ ((3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c))
    (he : 3 * a ^ 2 + b ^ 2 + c ^ 2 = (e : ℤ)) :
    ∃ x y z : ℕ, Nat.gcd 3 x = 1 ∧ p ^ 2 * e = 3 * x ^ 2 + y ^ 2 + z ^ 2 := by
  obtain ⟨w, x, y, z, hq, hyz⟩ := exists_quat_rep hp3 hp
  have hwx : ¬ (3 : ℤ) ∣ w ^ 2 + x ^ 2 := by
    intro hd
    omega
  have key : ∀ w' x' : ℤ, w' ^ 2 + x' ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = (p : ℤ) →
      ¬ (3 : ℤ) ∣ conjA w' x' y z a b c →
      ∃ x y z : ℕ, Nat.gcd 3 x = 1 ∧ p ^ 2 * e = 3 * x ^ 2 + y ^ 2 + z ^ 2 := by
    intro w' x' hq' hnd
    refine ⟨(conjA w' x' y z a b c).natAbs, (conjB w' x' y z a b c).natAbs,
      (conjC w' x' y z a b c).natAbs, ?_, ?_⟩
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
        (fun h => hnd (Int.natCast_dvd.mpr h))
    · have hn := conj_norm w' x' y z a b c
      rw [hq', he] at hn
      zify
      simp only [sq_abs]
      linarith
  by_cases h1 : (3 : ℤ) ∣ conjA w x y z a b c
  · by_cases h2 : (3 : ℤ) ∣ conjA (-x) w y z a b c
    · exact absurd (three_dvd_of_conjA_swap ha hwx hyz h1 h2) hbc
    · exact key (-x) w (by linear_combination hq) h2
  · exact key w x hq h1

lemma base_rep {e : ℕ} (he : e ∈ ({1, 2, 10, 26, 31, 34, 47, 59, 166, 278, 451} : Finset ℕ)) :
    ∃ a b c : ℤ, (3 : ℤ) ∣ a ∧ ¬ ((3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c) ∧
      3 * a ^ 2 + b ^ 2 + c ^ 2 = (e : ℤ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 1, 0, ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨0, 3, 1, ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨0, 5, 1, ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 0, ⟨1, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨0, 5, 3, ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 2, ⟨1, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 4, ⟨1, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 3, ⟨2, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨6, 13, 1, ⟨2, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 10, ⟨1, by norm_num⟩, by norm_num, by norm_num⟩

end OMA.R_oeis_a257109_R1_H2

theorem OMA.solution : OMA.R_oeis_a257109_R1.H2 := by
  intro e he p hp hp3
  have hpm : p % 3 ≠ 0 := by
    intro h
    have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨a, b, c, ha, hbc, hrep⟩ := OMA.R_oeis_a257109_R1_H2.base_rep he
  exact OMA.R_oeis_a257109_R1_H2.lift_rep hp3 hpm ha hbc hrep
