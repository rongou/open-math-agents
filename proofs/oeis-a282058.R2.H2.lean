import OMAReductions.R_oeis_a282058_R2
import Mathlib

/-!
An integral quaternion of norm p rotates a ternary vector and multiplies
its squared norm by p². Two small base tables provide the starting parity
types. If a one-odd norm quaternion has all even coordinates equal modulo
four, norm-three moves give a mixed-parity representative. The only
possible obstruction would make all three vector coordinates divisible by
every power of three, and hence make the prime norm a square.
-/

namespace A282058

open OMA.S_oeis_a282058

theorem prime_square_target {p m : ℕ} (hp : Odd p) :
    8 * (p ^ 2 * (8 * m + 1) / 8) + 1 = p ^ 2 * (8 * m + 1) := by
  obtain ⟨k, rfl⟩ := hp
  let t := k * (k + 1) / 2
  have hsq : (2 * k + 1) ^ 2 = 8 * t + 1 := (OMA.R_oeis_a282058_R2.eight_tri k).symm
  have hprod : (2 * k + 1) ^ 2 * (8 * m + 1) =
      8 * (8 * t * m + t + m) + 1 := by
    rw [hsq]
    ring
  rw [hprod]
  omega

theorem prime_square_target_int {p m : ℕ} (hp : Odd p) :
    8 * ((p ^ 2 * (8 * m + 1) / 8 : ℕ) : ℤ) + 1 =
      (p : ℤ) ^ 2 * (8 * (m : ℤ) + 1) := by
  exact_mod_cast (prime_square_target (m := m) hp)

theorem triPlusTwoOddSq_of_squares {n : ℕ} {X Y Z : ℤ}
    (hX : Odd X) (hYZ : Odd (Y + Z))
    (h : 8 * (n : ℤ) + 1 = X ^ 2 + 16 * (Y ^ 2 + Z ^ 2)) :
    IsTriPlusTwoOddSq n := by
  have hdiff : Odd (Y - Z) := by
    obtain ⟨b, hb⟩ := hYZ
    exact ⟨b - Z, by omega⟩
  obtain ⟨k, hk⟩ := hX.natAbs
  obtain ⟨i, hi⟩ := hYZ.natAbs
  obtain ⟨j, hj⟩ := hdiff.natAbs
  have hkSq : ((↑(2 * k + 1) : ℤ) ^ 2) = X ^ 2 := by
    rw [← hk, Int.natCast_natAbs, sq_abs]
  have hiSq : ((↑(2 * i + 1) : ℤ) ^ 2) = (Y + Z) ^ 2 := by
    rw [← hi, Int.natCast_natAbs, sq_abs]
  have hjSq : ((↑(2 * j + 1) : ℤ) ^ 2) = (Y - Z) ^ 2 := by
    rw [← hj, Int.natCast_natAbs, sq_abs]
  have hsum : 8 * (n : ℤ) + 1 =
      (↑(2 * k + 1) : ℤ) ^ 2 + 8 * ((↑(2 * i + 1) : ℤ) ^ 2 + (↑(2 * j + 1) : ℤ) ^ 2) := by
    rw [hkSq, hiSq, hjSq, h]
    ring
  have hnat : 8 * n + 1 = (2 * k + 1) ^ 2 + 8 * ((2 * i + 1) ^ 2 + (2 * j + 1) ^ 2) := by
    exact_mod_cast hsum
  rw [← OMA.R_oeis_a282058_R2.eight_tri k] at hnat
  exact ⟨k, i, j, by omega⟩

end A282058

namespace A282058

open OMA.S_oeis_a282058

theorem base_four {m : ℕ} (hm : m ∈ known) :
    ∃ x y z : ℤ, x % 2 = 1 ∧ y % 2 = z % 2 ∧
      x^2 + (4*y)^2+(4*z)^2 = 8*(m:ℤ)+1 := by
  have hcases : m = 4 ∨ m = 7 ∨ m = 9 ∨ m = 14 ∨ m = 22 ∨
    m = 42 ∨ m = 43 ∨ m = 48 ∨ m = 52 ∨ m = 67 ∨
    m = 69 ∨ m = 72 ∨ m = 87 ∨ m = 114 ∨ m = 144 ∨
    m = 157 ∨ m = 159 ∨ m = 169 ∨ m = 357 ∨ m = 402 ∨
    m = 489 ∨ m = 507 ∨ m = 939 ∨ m = 952 ∨ m = 1029 := by
    simpa only [known, Finset.mem_insert, Finset.mem_singleton] using hm
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, 1, by decide, by decide, by decide⟩
  · exact ⟨5, 1, 1, by decide, by decide, by decide⟩
  · exact ⟨3, 0, 2, by decide, by decide, by decide⟩
  · exact ⟨7, 0, 2, by decide, by decide, by decide⟩
  · exact ⟨7, 2, 2, by decide, by decide, by decide⟩
  · exact ⟨7, 3, 3, by decide, by decide, by decide⟩
  · exact ⟨5, 2, 4, by decide, by decide, by decide⟩
  · exact ⟨15, 1, 3, by decide, by decide, by decide⟩
  · exact ⟨1, 1, 5, by decide, by decide, by decide⟩
  · exact ⟨5, 4, 4, by decide, by decide, by decide⟩
  · exact ⟨3, 3, 5, by decide, by decide, by decide⟩
  · exact ⟨1, 0, 6, by decide, by decide, by decide⟩
  · exact ⟨11, 0, 6, by decide, by decide, by decide⟩
  · exact ⟨9, 4, 6, by decide, by decide, by decide⟩
  · exact ⟨1, 6, 6, by decide, by decide, by decide⟩
  · exact ⟨13, 2, 8, by decide, by decide, by decide⟩
  · exact ⟨11, 6, 6, by decide, by decide, by decide⟩
  · exact ⟨13, 5, 7, by decide, by decide, by decide⟩
  · exact ⟨3, 3, 13, by decide, by decide, by decide⟩
  · exact ⟨9, 0, 14, by decide, by decide, by decide⟩
  · exact ⟨3, 10, 12, by decide, by decide, by decide⟩
  · exact ⟨21, 1, 15, by decide, by decide, by decide⟩
  · exact ⟨5, 12, 18, by decide, by decide, by decide⟩
  · exact ⟨17, 13, 17, by decide, by decide, by decide⟩
  · exact ⟨3, 15, 17, by decide, by decide, by decide⟩

theorem base_two {m : ℕ} (hm : m ∈ known) :
    ∃ x y z : ℤ, x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 ∧
      x^2 + (2*y)^2+(2*z)^2 = 8*(m:ℤ)+1 := by
  have hcases : m = 4 ∨ m = 7 ∨ m = 9 ∨ m = 14 ∨ m = 22 ∨
    m = 42 ∨ m = 43 ∨ m = 48 ∨ m = 52 ∨ m = 67 ∨
    m = 69 ∨ m = 72 ∨ m = 87 ∨ m = 114 ∨ m = 144 ∨
    m = 157 ∨ m = 159 ∨ m = 169 ∨ m = 357 ∨ m = 402 ∨
    m = 489 ∨ m = 507 ∨ m = 939 ∨ m = 952 ∨ m = 1029 := by
    simpa only [known, Finset.mem_insert, Finset.mem_singleton] using hm
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, 1, 1, by decide, by decide, by decide, by decide⟩
  · exact ⟨7, 1, 1, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 3, 3, by decide, by decide, by decide, by decide⟩
  · exact ⟨3, 1, 5, by decide, by decide, by decide, by decide⟩
  · exact ⟨13, 1, 1, by decide, by decide, by decide, by decide⟩
  · exact ⟨3, 1, 9, by decide, by decide, by decide, by decide⟩
  · exact ⟨7, 5, 7, by decide, by decide, by decide, by decide⟩
  · exact ⟨5, 3, 9, by decide, by decide, by decide, by decide⟩
  · exact ⟨5, 7, 7, by decide, by decide, by decide, by decide⟩
  · exact ⟨7, 1, 11, by decide, by decide, by decide, by decide⟩
  · exact ⟨15, 1, 9, by decide, by decide, by decide, by decide⟩
  · exact ⟨21, 3, 5, by decide, by decide, by decide, by decide⟩
  · exact ⟨7, 9, 9, by decide, by decide, by decide, by decide⟩
  · exact ⟨3, 1, 15, by decide, by decide, by decide, by decide⟩
  · exact ⟨21, 3, 13, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 5, 17, by decide, by decide, by decide, by decide⟩
  · exact ⟨7, 9, 15, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 7, 17, by decide, by decide, by decide, by decide⟩
  · exact ⟨33, 1, 21, by decide, by decide, by decide, by decide⟩
  · exact ⟨3, 19, 21, by decide, by decide, by decide, by decide⟩
  · exact ⟨15, 9, 29, by decide, by decide, by decide, by decide⟩
  · exact ⟨23, 21, 21, by decide, by decide, by decide, by decide⟩
  · exact ⟨9, 3, 43, by decide, by decide, by decide, by decide⟩
  · exact ⟨5, 7, 43, by decide, by decide, by decide, by decide⟩
  · exact ⟨31, 27, 33, by decide, by decide, by decide, by decide⟩

end A282058

/- Norm-three quaternion moves for the prime-square lifts in A282058. -/

namespace A282058NormThree

private abbrev Quad := ℤ × ℤ × ℤ × ℤ

private def normSq : Quad → ℤ
  | (a, b, c, d) => a^2 + b^2 + c^2 + d^2

private def mul : Quad → Quad → Quad
  | (a, b, c, d), (x, y, z, w) =>
    (a*x - b*y - c*z - d*w, a*y + b*x + c*w - d*z,
      a*z - b*w + c*x + d*y, a*w + b*z - c*y + d*x)

private theorem normSq_mul (q r : Quad) : normSq (mul q r) = normSq q * normSq r := by
  rcases q with ⟨a, b, c, d⟩
  rcases r with ⟨x, y, z, w⟩
  exact euler_four_squares a b c d x y z w

private abbrev coordModEq (m : ℤ) (q r : Quad) : Prop :=
  (q.1 ≡ r.1 [ZMOD m]) ∧ (q.2.1 ≡ r.2.1 [ZMOD m]) ∧
  (q.2.2.1 ≡ r.2.2.1 [ZMOD m]) ∧ (q.2.2.2 ≡ r.2.2.2 [ZMOD m])

private theorem coordModEq_refl (m : ℤ) (q : Quad) : coordModEq m q q :=
  ⟨.rfl, .rfl, .rfl, .rfl⟩

private theorem normSq_modEq {m : ℤ} {q r : Quad} (h : coordModEq m q r) :
    normSq q ≡ normSq r [ZMOD m] := by
  rcases q with ⟨a, b, c, d⟩
  rcases r with ⟨x, y, z, w⟩
  rcases h with ⟨ha, hb, hc, hd⟩
  exact (((ha.pow 2).add (hb.pow 2)).add (hc.pow 2)).add (hd.pow 2)

private theorem mul_modEq {m : ℤ} {q q' r r' : Quad}
    (hq : coordModEq m q q') (hr : coordModEq m r r') :
    coordModEq m (mul q r) (mul q' r') := by
  rcases q with ⟨a, b, c, d⟩
  rcases q' with ⟨a', b', c', d'⟩
  rcases r with ⟨x, y, z, w⟩
  rcases r' with ⟨x', y', z', w'⟩
  rcases hq with ⟨ha, hb, hc, hd⟩
  rcases hr with ⟨hx, hy, hz, hw⟩
  exact ⟨(((ha.mul hx).sub (hb.mul hy)).sub (hc.mul hz)).sub (hd.mul hw),
    (((ha.mul hy).add (hb.mul hx)).add (hc.mul hw)).sub (hd.mul hz),
    (((ha.mul hz).sub (hb.mul hw)).add (hc.mul hx)).add (hd.mul hy),
    (((ha.mul hw).add (hb.mul hz)).sub (hc.mul hy)).add (hd.mul hx)⟩

-- Both multipliers have norm three. The list covers every admissible mod-three input.
private def multiplier (i : Fin 6) : Quad × Quad :=
  match i.val with
  | 0 => ((0, 1, 1, 1), (0, 1, 1, -1))
  | 1 => ((0, 1, 1, 1), (0, 1, -1, 1))
  | 2 => ((0, 1, 1, 1), (0, 1, -1, -1))
  | 3 => ((0, 1, 1, -1), (0, 1, -1, 1))
  | 4 => ((0, 1, 1, -1), (0, 1, -1, -1))
  | _ => ((0, 1, -1, 1), (0, 1, -1, -1))

private theorem multiplier_norm :
    ∀ i : Fin 6, normSq (multiplier i).1 = 3 ∧ normSq (multiplier i).2 = 3 := by
  decide +kernel

private def transform (i : Fin 6) (q : Quad) : Quad :=
  mul (mul (multiplier i).1 q) (multiplier i).2

private theorem transform_modEq (i : Fin 6) {m : ℤ} {q r : Quad}
    (h : coordModEq m q r) : coordModEq m (transform i q) (transform i r) :=
  mul_modEq (mul_modEq (coordModEq_refl m _) h) (coordModEq_refl m _)

private theorem normSq_transform (i : Fin 6) (q : Quad) :
    normSq (transform i q) = 9 * normSq q := by
  rw [transform, normSq_mul, normSq_mul, (multiplier_norm i).1, (multiplier_norm i).2]
  ring

private abbrev vanishes (q : Quad) : Prop :=
  q.1 % 3 = 0 ∧ q.2.1 % 3 = 0 ∧ q.2.2.1 % 3 = 0 ∧ q.2.2.2 % 3 = 0

private abbrev vectorNonzero (q : Quad) : Prop :=
  q.2.1 % 3 ≠ 0 ∨ q.2.2.1 % 3 ≠ 0 ∨ q.2.2.2 % 3 ≠ 0

private theorem transform_divisible_small :
    ∀ a b c d : Fin 3,
      let q : Quad := (a.val, b.val, c.val, d.val)
      normSq q % 3 ≠ 0 → vectorNonzero q → ∃ i : Fin 6, vanishes (transform i q) := by
  decide +kernel

private def reduce (m : ℕ) (hm : 0 < m) (z : ℤ) : Fin m :=
  ⟨(z % m).toNat, by
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    have hlt := Int.emod_lt_of_pos z hm'
    omega⟩

private theorem reduce_val (m : ℕ) (hm : 0 < m) (z : ℤ) :
    ((reduce m hm z).val : ℤ) = z % m := by
  change ((z % (m : ℤ)).toNat : ℤ) = z % (m : ℤ)
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  exact Int.toNat_of_nonneg (Int.emod_nonneg z hm')

private theorem reduce_modEq (m : ℕ) (hm : 0 < m) (z : ℤ) :
    (reduce m hm z).val ≡ z [ZMOD (m : ℤ)] := by
  rw [reduce_val]
  exact Int.mod_modEq z m

private theorem transform_divisible (q : Quad)
    (hnorm : normSq q % 3 ≠ 0) (hv : vectorNonzero q) :
    ∃ i : Fin 6, vanishes (transform i q) := by
  let f := reduce 3 (by decide)
  let r : Quad := ((f q.1).val, (f q.2.1).val, (f q.2.2.1).val, (f q.2.2.2).val)
  have hr : coordModEq 3 r q :=
    ⟨reduce_modEq 3 (by decide) _, reduce_modEq 3 (by decide) _,
      reduce_modEq 3 (by decide) _, reduce_modEq 3 (by decide) _⟩
  have hrnorm : normSq r % 3 ≠ 0 := by
    rw [(normSq_modEq hr).eq]
    exact hnorm
  have hrv : vectorNonzero r := by
    simpa only [vectorNonzero, hr.2.1.eq, hr.2.2.1.eq, hr.2.2.2.eq] using hv
  obtain ⟨i, hi⟩ :=
    transform_divisible_small (f q.1) (f q.2.1) (f q.2.2.1) (f q.2.2.2) hrnorm hrv
  have he := transform_modEq i hr
  exact ⟨i, he.1.eq ▸ hi.1, he.2.1.eq ▸ hi.2.1, he.2.2.1.eq ▸ hi.2.2.1,
    he.2.2.2.eq ▸ hi.2.2.2⟩

private def triple : Quad → Quad
  | (a, b, c, d) => (3*a, 3*b, 3*c, 3*d)

private theorem triple_modEq {m : ℤ} {q r : Quad} (h : coordModEq m q r) :
    coordModEq m (triple q) (triple r) := by
  rcases q with ⟨a, b, c, d⟩
  rcases r with ⟨x, y, z, w⟩
  exact ⟨Int.ModEq.rfl.mul h.1, Int.ModEq.rfl.mul h.2.1,
    Int.ModEq.rfl.mul h.2.2.1, Int.ModEq.rfl.mul h.2.2.2⟩

private abbrev good (q : Quad) : Prop :=
  q.1 % 2 = 1 ∧ q.2.1 % 2 = 0 ∧ q.2.2.1 % 2 = 0 ∧ q.2.2.2 % 2 = 0 ∧
    (q.2.1 % 4 ≠ q.2.2.1 % 4 ∨ q.2.1 % 4 ≠ q.2.2.2 % 4)

private theorem good_congr {q r : Quad} (h : coordModEq 4 q r) (hg : good q) :
    good r := by
  have h24 : (2 : ℤ) ∣ 4 := by decide
  have ha := (h.1.of_dvd h24).eq
  have hb := (h.2.1.of_dvd h24).eq
  have hc := (h.2.2.1.of_dvd h24).eq
  have hd := (h.2.2.2.of_dvd h24).eq
  simpa only [good, ha, hb, hc, hd, h.2.1.eq, h.2.2.1.eq, h.2.2.2.eq] using hg

private theorem transform_good_small :
    ∀ (i : Fin 6) (a b : Fin 4), (a.val : ℤ) % 2 = 1 → (b.val : ℤ) % 2 = 0 →
      good (triple (transform i (a.val, b.val, b.val, b.val))) := by
  decide +kernel

private theorem transform_good (a b c d : ℤ) (ha : a%2 = 1) (hb : b%2 = 0)
    (hbc : b%4 = c%4) (hbd : b%4 = d%4) (i : Fin 6) :
    good (triple (transform i (a, b, c, d))) := by
  let f := reduce 4 (by decide)
  let r : Quad := ((f a).val, (f b).val, (f b).val, (f b).val)
  have ra : ((f a).val : ℤ) ≡ a [ZMOD 4] := reduce_modEq 4 (by decide) a
  have rb : ((f b).val : ℤ) ≡ b [ZMOD 4] := reduce_modEq 4 (by decide) b
  have rc : ((f b).val : ℤ) ≡ c [ZMOD 4] := rb.trans hbc
  have rd : ((f b).val : ℤ) ≡ d [ZMOD 4] := rb.trans hbd
  have h24 : (2 : ℤ) ∣ 4 := by decide
  have har : ((f a).val : ℤ) % 2 = 1 := by
    rw [(ra.of_dvd h24).eq]
    exact ha
  have hbr : ((f b).val : ℤ) % 2 = 0 := by
    rw [(rb.of_dvd h24).eq]
    exact hb
  have hr := transform_good_small i (f a) (f b) har hbr
  have hrq : coordModEq 4 r (a, b, c, d) := ⟨ra, rb, rc, rd⟩
  exact good_congr (triple_modEq (transform_modEq i hrq)) hr

private theorem ediv_modEq_triple {z : ℤ} (h : z % 3 = 0) :
    z / 3 ≡ 3*z [ZMOD 4] := by
  change (z / 3) % 4 = (3*z) % 4
  omega

private theorem div_three_preserves_norm (q : Quad) {A B C D : ℤ}
    (hnorm : normSq (A, B, C, D) = 9 * normSq q) (hv : vanishes (A, B, C, D)) :
    normSq (A / 3, B / 3, C / 3, D / 3) = normSq q := by
  have ha : A = 3 * (A / 3) := by
    have hzero : A % 3 = 0 := hv.1
    omega
  have hb : B = 3 * (B / 3) := by
    have hzero : B % 3 = 0 := hv.2.1
    omega
  have hc : C = 3 * (C / 3) := by
    have hzero : C % 3 = 0 := hv.2.2.1
    omega
  have hd : D = 3 * (D / 3) := by
    have hzero : D % 3 = 0 := hv.2.2.2
    omega
  apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by decide)
  calc
    9 * normSq (A/3, B/3, C/3, D/3) = normSq (3*(A/3), 3*(B/3), 3*(C/3), 3*(D/3)) := by
      simp only [normSq]
      ring
    _ = normSq (A, B, C, D) := by rw [← ha, ← hb, ← hc, ← hd]
    _ = 9 * normSq q := hnorm

/-- Replace a bad odd-scalar quaternion by one of the same norm with mixed even residues. -/
theorem repair (a b c d : ℤ) (ha : a%2 = 1) (hb : b%2 = 0)
    (hbc : b%4 = c%4) (hbd : b%4 = d%4)
    (hnorm : (a^2+b^2+c^2+d^2)%3 ≠ 0) (hv : b%3 ≠ 0 ∨ c%3 ≠ 0 ∨ d%3 ≠ 0) :
    ∃ a' b' c' d' : ℤ, a'^2+b'^2+c'^2+d'^2 = a^2+b^2+c^2+d^2 ∧
      a'%2 = 1 ∧ b'%2 = 0 ∧ c'%2 = 0 ∧ d'%2 = 0 ∧
        (b'%4 ≠ c'%4 ∨ b'%4 ≠ d'%4) := by
  let q : Quad := (a, b, c, d)
  obtain ⟨i, hi⟩ := transform_divisible q hnorm hv
  have hgood := transform_good a b c d ha hb hbc hbd i
  have hs := normSq_transform i q
  obtain ⟨A, B, C, D, hABCD⟩ : ∃ A B C D, transform i q = (A, B, C, D) :=
    ⟨(transform i q).1, (transform i q).2.1, (transform i q).2.2.1,
      (transform i q).2.2.2, rfl⟩
  change good (triple (transform i q)) at hgood
  rw [hABCD] at hi hgood hs
  have hmod : coordModEq 4 (A/3, B/3, C/3, D/3) (triple (A, B, C, D)) :=
    ⟨ediv_modEq_triple hi.1, ediv_modEq_triple hi.2.1,
      ediv_modEq_triple hi.2.2.1, ediv_modEq_triple hi.2.2.2⟩
  have hgood' := good_congr ⟨hmod.1.symm, hmod.2.1.symm, hmod.2.2.1.symm, hmod.2.2.2.symm⟩ hgood
  exact ⟨A/3, B/3, C/3, D/3, div_three_preserves_norm q hs hi, hgood'⟩

end A282058NormThree

namespace A282058

private theorem reflection_mod_four {v t w : ℤ}
    (hv : v % 2 = 0) (ht : t % 2 = 0) (heq : 3 * w = 2 * t - 3 * v) :
    w % 4 = v % 4 := by
  omega

/-- A reflection of the vector coordinates of the quaternion, using the axis
`(1,e,f)`. The known factor of 3 in the vector lets us define it integrally. -/
private theorem reflection_sum_divisible {p : ℕ} {n : ℕ}
    (all_vectors : ∀ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) →
      a % 2 = 1 → b % 2 = 0 → c % 2 = 0 → d % 2 = 0 →
      b % 4 = c % 4 → c % 4 = d % 4 → (3 : ℤ) ^ (n + 1) ∣ b)
    {a b c d x y z e f : ℤ}
    (hnorm : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ))
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 0) (hd : d % 2 = 0)
    (hbc : b % 4 = c % 4) (hcd : c % 4 = d % 4)
    (hx : b = (3 : ℤ) ^ (n + 1) * x)
    (hy : c = (3 : ℤ) ^ (n + 1) * y)
    (hz : d = (3 : ℤ) ^ (n + 1) * z)
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) :
    (x + e * y + f * z) % 3 = 0 := by
  let s := x + e * y + f * z
  let t := b + e * c + f * d
  let b' := (3 : ℤ) ^ n * (2 * s - 3 * x)
  let c' := (3 : ℤ) ^ n * (2 * (e * s) - 3 * y)
  let d' := (3 : ℤ) ^ n * (2 * (f * s) - 3 * z)
  have ht : t % 2 = 0 := by
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
      dsimp only [t] <;> omega
  have het : (e * t) % 2 = 0 := by rcases he with rfl | rfl <;> omega
  have hft : (f * t) % 2 = 0 := by rcases hf with rfl | rfl <;> omega
  have hbeq : 3 * b' = 2 * t - 3 * b := by
    dsimp only [b', s, t]
    rw [hx, hy, hz]
    simp only [pow_succ (3 : ℤ) n]
    ring
  have hceq : 3 * c' = 2 * (e * t) - 3 * c := by
    dsimp only [c', s, t]
    rw [hx, hy, hz]
    simp only [pow_succ (3 : ℤ) n]
    ring
  have hdeq : 3 * d' = 2 * (f * t) - 3 * d := by
    dsimp only [d', s, t]
    rw [hx, hy, hz]
    simp only [pow_succ (3 : ℤ) n]
    ring
  have hbmod := reflection_mod_four hb ht hbeq
  have hcmod := reflection_mod_four hc het hceq
  have hdmod := reflection_mod_four hd hft hdeq
  have hnorm_scaled :
      (2 * s - 3 * x) ^ 2 + (2 * (e * s) - 3 * y) ^ 2 +
        (2 * (f * s) - 3 * z) ^ 2 = 9 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
      dsimp only [s] <;> ring
  have hnorm_vector : b' ^ 2 + c' ^ 2 + d' ^ 2 = b ^ 2 + c ^ 2 + d ^ 2 := by
    calc
      _ = ((3 : ℤ) ^ n) ^ 2 *
          ((2 * s - 3 * x) ^ 2 + (2 * (e * s) - 3 * y) ^ 2 +
            (2 * (f * s) - 3 * z) ^ 2) := by
              dsimp only [b', c', d']
              ring
      _ = ((3 : ℤ) ^ n) ^ 2 * (9 * (x ^ 2 + y ^ 2 + z ^ 2)) := by rw [hnorm_scaled]
      _ = _ := by
        rw [hx, hy, hz]
        simp only [pow_succ (3 : ℤ) n]
        ring
  have hnorm' : a ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 = (p : ℤ) := by
    linear_combination hnorm + hnorm_vector
  obtain ⟨u, hu⟩ := all_vectors a b' c' d' hnorm' ha
    (by omega) (by omega) (by omega) (hbmod.trans (hbc.trans hcmod.symm))
    (hcmod.trans (hcd.trans hdmod.symm))
  have hscaled : 2 * s - 3 * x = 3 * u := by
    apply mul_left_cancel₀ (pow_ne_zero n (by decide : (3 : ℤ) ≠ 0))
    calc
      (3 : ℤ) ^ n * (2 * s - 3 * x) = (3 : ℤ) ^ (n + 1) * u := hu
      _ = (3 : ℤ) ^ n * (3 * u) := by rw [pow_succ, mul_assoc]
  change s % 3 = 0
  omega

private theorem next_power_dvd {n : ℕ} {v w : ℤ}
    (hvw : v = (3 : ℤ) ^ (n + 1) * w) (hw : w % 3 = 0) :
    (3 : ℤ) ^ (n + 2) ∣ v := by
  refine ⟨w / 3, ?_⟩
  have heq : w = 3 * (w / 3) := by omega
  calc
    v = (3 : ℤ) ^ (n + 1) * w := hvw
    _ = (3 : ℤ) ^ (n + 1) * (3 * (w / 3)) := congrArg _ heq
    _ = _ := by rw [show n + 2 = (n + 1) + 1 by omega, pow_succ (3 : ℤ) (n + 1), mul_assoc]

private theorem zero_of_all_three_powers {v : ℤ}
    (h : ∀ n : ℕ, (3 : ℤ) ^ (n + 1) ∣ v) : v = 0 := by
  by_contra hv
  have hpos : 0 < v.natAbs := Nat.pos_of_ne_zero (fun heq => hv (Int.natAbs_eq_zero.mp heq))
  have hdvd : (3 : ℕ) ^ (v.natAbs + 1) ∣ v.natAbs := by
    have hAbs := Int.natAbs_dvd_natAbs.mpr (h v.natAbs)
    rw [Int.natAbs_pow] at hAbs
    exact hAbs
  have hlarge : v.natAbs + 1 < (3 : ℕ) ^ (v.natAbs + 1) :=
    Nat.lt_pow_self (by decide : 1 < (3 : ℕ))
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd hpos hdvd)) (by omega)

/-- If every quaternion of prime norm with this parity pattern has its three
vector coordinates divisible by 3, then the parity pattern never occurs. -/
theorem no_bad_quaternion_of_mod3 {p : ℕ} (hp : p.Prime)
    (hmod : ∀ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) →
      a % 2 = 1 → b % 2 = 0 → c % 2 = 0 → d % 2 = 0 →
      b % 4 = c % 4 → c % 4 = d % 4 → 3 ∣ b ∧ 3 ∣ c ∧ 3 ∣ d)
    {a b c d : ℤ} (hnorm : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ))
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 0) (hd : d % 2 = 0)
    (hbc : b % 4 = c % 4) (hcd : c % 4 = d % 4) : False := by
  have hdvd (n : ℕ) : ∀ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) →
      a % 2 = 1 → b % 2 = 0 → c % 2 = 0 → d % 2 = 0 →
      b % 4 = c % 4 → c % 4 = d % 4 →
        (3 : ℤ) ^ (n + 1) ∣ b ∧ (3 : ℤ) ^ (n + 1) ∣ c ∧ (3 : ℤ) ^ (n + 1) ∣ d := by
    induction n with
    | zero => simpa only [Nat.zero_add, pow_one] using hmod
    | succ n ih =>
      intro a b c d hnorm ha hb hc hd hbc hcd
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := ih a b c d hnorm ha hb hc hd hbc hcd
      have hfirst (a b c d : ℤ) (hnorm : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ))
          (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 0) (hd : d % 2 = 0)
          (hbc : b % 4 = c % 4) (hcd : c % 4 = d % 4) : (3 : ℤ) ^ (n + 1) ∣ b :=
        (ih a b c d hnorm ha hb hc hd hbc hcd).1
      have hs₁ := reflection_sum_divisible hfirst hnorm ha hb hc hd hbc hcd hx hy hz
        (Or.inl rfl : (1 : ℤ) = 1 ∨ 1 = -1) (Or.inl rfl : (1 : ℤ) = 1 ∨ 1 = -1)
      have hs₂ := reflection_sum_divisible hfirst hnorm ha hb hc hd hbc hcd hx hy hz
        (Or.inl rfl : (1 : ℤ) = 1 ∨ 1 = -1) (Or.inr rfl : (-1 : ℤ) = 1 ∨ -1 = -1)
      have hs₃ := reflection_sum_divisible hfirst hnorm ha hb hc hd hbc hcd hx hy hz
        (Or.inr rfl : (-1 : ℤ) = 1 ∨ -1 = -1) (Or.inl rfl : (1 : ℤ) = 1 ∨ 1 = -1)
      simp only [one_mul, neg_one_mul] at hs₁ hs₂ hs₃
      exact ⟨next_power_dvd hx (by omega), next_power_dvd hy (by omega),
        next_power_dvd hz (by omega)⟩
  have hb0 := zero_of_all_three_powers fun n => (hdvd n a b c d hnorm ha hb hc hd hbc hcd).1
  have hc0 := zero_of_all_three_powers fun n => (hdvd n a b c d hnorm ha hb hc hd hbc hcd).2.1
  have hd0 := zero_of_all_three_powers fun n => (hdvd n a b c d hnorm ha hb hc hd hbc hcd).2.2
  have hnat : a.natAbs ^ 2 = p := by
    simpa [hb0, hc0, hd0, Int.natAbs_pow] using congrArg Int.natAbs hnorm
  exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (hnat.symm ▸ hp)

end A282058

namespace A282058Rotation

def rotate (a b c d x y z : ℤ) : ℤ × ℤ × ℤ :=
  ((a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z,
   2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z,
   2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z)

theorem squares_rotate (a b c d x y z : ℤ) :
    let v := rotate a b c d x y z
    v.1^2 + v.2.1^2 + v.2.2^2 =
      (a^2+b^2+c^2+d^2)^2 * (x^2+y^2+z^2) := by
  simp only [rotate]
  ring

abbrev Desired (v : ℤ × ℤ × ℤ) : Prop :=
  v.1 % 2 = 1 ∧ v.2.1 % 4 = 0 ∧ v.2.2 % 4 = 0 ∧ (v.2.1+v.2.2)%8=4

private theorem move_residues
    {a b c d x y z a' b' c' d' x' y' z' : ℤ}
    (ha : a ≡ a' [ZMOD 8]) (hb : b ≡ b' [ZMOD 8])
    (hc : c ≡ c' [ZMOD 8]) (hd : d ≡ d' [ZMOD 8])
    (hx : x ≡ x' [ZMOD 8]) (hy : y ≡ y' [ZMOD 8]) (hz : z ≡ z' [ZMOD 8]) :
    let v := rotate a b c d x y z
    let w := rotate a' b' c' d' x' y' z'
    (v.1 ≡ w.1 [ZMOD 8]) ∧ (v.2.1 ≡ w.2.1 [ZMOD 8]) ∧
      (v.2.2 ≡ w.2.2 [ZMOD 8]) := by
  dsimp only [rotate]
  refine ⟨?_, ?_, ?_⟩
  · exact ((((ha.pow 2).add (hb.pow 2)).sub (hc.pow 2)).sub (hd.pow 2)).mul hx
      |>.add (((hb.mul hc).sub (ha.mul hd)).mul_left 2 |>.mul hy)
      |>.add (((hb.mul hd).add (ha.mul hc)).mul_left 2 |>.mul hz)
  · exact (((hb.mul hc).add (ha.mul hd)).mul_left 2 |>.mul hx)
      |>.add ((((ha.pow 2).sub (hb.pow 2)).add (hc.pow 2)).sub (hd.pow 2) |>.mul hy)
      |>.add (((hc.mul hd).sub (ha.mul hb)).mul_left 2 |>.mul hz)
  · exact (((hb.mul hd).sub (ha.mul hc)).mul_left 2 |>.mul hx)
      |>.add (((hc.mul hd).add (ha.mul hb)).mul_left 2 |>.mul hy)
      |>.add ((((ha.pow 2).sub (hb.pow 2)).sub (hc.pow 2)).add (hd.pow 2) |>.mul hz)

private theorem smaller_mod {a b m : ℤ} (h : a ≡ b [ZMOD 8]) (hm : m ∣ (8 : ℤ)) :
    a % m = b % m :=
  (Int.modEq_of_dvd (hm.trans h.dvd)).eq

private theorem desired_of_congr {v w : ℤ × ℤ × ℤ}
    (hX : v.1 ≡ w.1 [ZMOD 8]) (hY : v.2.1 ≡ w.2.1 [ZMOD 8])
    (hZ : v.2.2 ≡ w.2.2 [ZMOD 8]) (hw : Desired w) : Desired v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (smaller_mod hX (by decide)).trans hw.1
  · exact (smaller_mod hY (by decide)).trans hw.2.1
  · exact (smaller_mod hZ (by decide)).trans hw.2.2.1
  · exact (hY.add hZ).eq.trans hw.2.2.2

private theorem residue_parity (v s : ℤ) (hs0 : 0 ≤ s) (hs2 : s < 2) (hv : v % 2 = s) :
    ∃ i : Fin 4, v ≡ 2*(i.val : ℤ)+s [ZMOD 8] := by
  have hv0 := Int.emod_nonneg v (by decide : (8 : ℤ) ≠ 0)
  have hv8 := Int.emod_lt_of_pos v (by decide : (0 : ℤ) < 8)
  have hq : 0 ≤ v%8/2 := by omega
  let i : Fin 4 := ⟨(v%8/2).toNat, by omega⟩
  refine ⟨i, ?_⟩
  have hi : (i.val : ℤ) = v%8/2 := Int.toNat_of_nonneg hq
  rw [hi, show 2*(v%8/2)+s=v%8 by omega]
  exact (Int.mod_modEq v 8).symm

private theorem residue_even (v : ℤ) (h : v % 2 = 0) :
    ∃ i : Fin 4, v ≡ 2*(i.val : ℤ) [ZMOD 8] := by
  simpa using residue_parity v 0 (by decide) (by decide) h

private theorem residue_odd (v : ℤ) (h : v % 2 = 1) :
    ∃ i : Fin 4, v ≡ 2*(i.val : ℤ)+1 [ZMOD 8] :=
  residue_parity v 1 (by decide) (by decide) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem one_odd_table :
    ∀ a b c d x : Fin 4, ∀ e : Fin 2,
      (2*(c.val : ℤ)) % 4 ≠ (2*(d.val : ℤ)) % 4 →
      Desired (rotate (2*(a.val:ℤ)+1) (2*(b.val:ℤ)) (2*(c.val:ℤ)) (2*(d.val:ℤ))
        (2*(x.val:ℤ)+1) (4*(e.val:ℤ)) (4*(e.val:ℤ))) := by
  decide +kernel

theorem one_odd (a b c d x y z : ℤ)
    (ha : a%2=1) (hb : b%2=0) (hc : c%2=0) (hd : d%2=0) (hx : x%2=1)
    (hcd : c%4≠d%4) (hyz : y%2=z%2) :
    Desired (rotate a b c d x (4*y) (4*z)) := by
  obtain ⟨A,hA⟩ := residue_odd a ha
  obtain ⟨B,hB⟩ := residue_even b hb
  obtain ⟨C,hC⟩ := residue_even c hc
  obtain ⟨D,hD⟩ := residue_even d hd
  obtain ⟨X,hX⟩ := residue_odd x hx
  have he0 := Int.emod_nonneg y (by decide : (2 : ℤ) ≠ 0)
  have he2 := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 2)
  let E : Fin 2 := ⟨(y%2).toNat, by omega⟩
  have he : (E.val : ℤ) = y%2 := Int.toNat_of_nonneg he0
  have scale (v : ℤ) (h : v%2=y%2) : 4*v ≡ 4*(E.val : ℤ) [ZMOD 8] := by
    apply Int.modEq_of_dvd
    exact ⟨-(v/2), by rw [he, ← h]; omega⟩
  obtain ⟨pX,pY,pZ⟩ := move_residues hA hB hC hD hX (scale y rfl) (scale z hyz.symm)
  have hcd' : (2*(C.val : ℤ))%4 ≠ (2*(D.val : ℤ))%4 := by
    rw [← smaller_mod hC (by decide), ← smaller_mod hD (by decide)]
    exact hcd
  exact desired_of_congr pX pY pZ (one_odd_table A B C D X E hcd')

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem three_odd_table (a : Fin 4) :
    ∀ b c d x y z : Fin 4,
      Desired (rotate (2*(a.val:ℤ)+1) (2*(b.val:ℤ)+1) (2*(c.val:ℤ)+1) (2*(d.val:ℤ))
        (2*(x.val:ℤ)+1) (2*(2*(y.val:ℤ)+1)) (2*(2*(z.val:ℤ)+1))) ∨
      Desired (rotate (2*(a.val:ℤ)+1) (-(2*(b.val:ℤ)+1)) (2*(c.val:ℤ)+1) (2*(d.val:ℤ))
        (2*(x.val:ℤ)+1) (2*(2*(y.val:ℤ)+1)) (2*(2*(z.val:ℤ)+1))) := by
  fin_cases a
  all_goals decide +kernel

theorem three_odd (a b c d x y z : ℤ)
    (ha : a%2=1) (hb : b%2=1) (hc : c%2=1) (hd : d%2=0)
    (hx : x%2=1) (hy : y%2=1) (hz : z%2=1) :
    Desired (rotate a b c d x (2*y) (2*z)) ∨
      Desired (rotate a (-b) c d x (2*y) (2*z)) := by
  obtain ⟨A,hA⟩ := residue_odd a ha
  obtain ⟨B,hB⟩ := residue_odd b hb
  obtain ⟨C,hC⟩ := residue_odd c hc
  obtain ⟨D,hD⟩ := residue_even d hd
  obtain ⟨X,hX⟩ := residue_odd x hx
  obtain ⟨Y,hY⟩ := residue_odd y hy
  obtain ⟨Z,hZ⟩ := residue_odd z hz
  rcases three_odd_table A B C D X Y Z with h | h
  · obtain ⟨pX,pY,pZ⟩ := move_residues hA hB hC hD hX (hY.mul_left 2) (hZ.mul_left 2)
    exact Or.inl (desired_of_congr pX pY pZ h)
  · have hB' := (Int.neg_modEq_neg).mpr hB
    obtain ⟨pX,pY,pZ⟩ := move_residues hA hB' hC hD hX (hY.mul_left 2) (hZ.mul_left 2)
    exact Or.inr (desired_of_congr pX pY pZ h)

theorem decode_rotation (v : ℤ × ℤ × ℤ) (hv : Desired v) :
    Odd v.1 ∧ Odd (v.2.1/4 + v.2.2/4) ∧
      v.1^2+v.2.1^2+v.2.2^2 =
        v.1^2 + 16*((v.2.1/4)^2 + (v.2.2/4)^2) := by
  rcases hv with ⟨h1,h2,h3,h4⟩
  have hY : v.2.1 = 4*(v.2.1/4) := by omega
  have hZ : v.2.2 = 4*(v.2.2/4) := by omega
  refine ⟨Int.odd_iff.mpr h1, Int.odd_iff.mpr (by omega), ?_⟩
  calc
    _ = v.1^2 + (4*(v.2.1/4))^2+(4*(v.2.2/4))^2 := by
      nth_rw 1 [hY]
      nth_rw 1 [hZ]
    _ = _ := by ring

end A282058Rotation

namespace A282058

open OMA.S_oeis_a282058
open A282058Rotation

private theorem sq_mod_four (x : ℤ) : x ^ 2 ≡ x % 2 [ZMOD 4] := by
  change x ^ 2 % 4 = (x % 2) % 4
  have hs : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by
    simp only [pow_two]
    rw [← Int.mul_emod]
  have h2 : (x % 2) % 4 = (x % 4) % 2 := by omega
  rw [hs, h2]
  have hlo := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
  interval_cases hx : x % 4 using hlo, hhi <;> norm_num [hx]

private theorem odd_square_count (a b c d : ℤ) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 4 =
      (a % 2 + b % 2 + c % 2 + d % 2) % 4 :=
  (((sq_mod_four a).add (sq_mod_four b)).add (sq_mod_four c)).add (sq_mod_four d)

private theorem int_four_squares (p : ℕ) :
    ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares p
  exact ⟨a, b, c, d, by exact_mod_cast h⟩

private theorem one_odd_shape (p : ℕ) (hp : (p : ℤ) % 4 = 1) :
    ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ∧
      a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 := by
  obtain ⟨a, b, c, d, h⟩ := int_four_squares p
  have hs := odd_square_count a b c d
  rw [h, hp] at hs
  rcases (show a % 2 = 1 ∨ b % 2 = 1 ∨ c % 2 = 1 ∨ d % 2 = 1 from by omega) with
    ha | hb | hc | hd
  · exact ⟨a, b, c, d, h, ha, by omega, by omega, by omega⟩
  · exact ⟨b, a, c, d, by simpa only [add_comm, add_left_comm, add_assoc] using h,
      hb, by omega, by omega, by omega⟩
  · exact ⟨c, a, b, d, by simpa only [add_comm, add_left_comm, add_assoc] using h,
      hc, by omega, by omega, by omega⟩
  · exact ⟨d, a, b, c, by simpa only [add_comm, add_left_comm, add_assoc] using h,
      hd, by omega, by omega, by omega⟩

private theorem three_odd_shape (p : ℕ) (hp : (p : ℤ) % 4 = 3) :
    ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ∧
      a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 0 := by
  obtain ⟨a, b, c, d, h⟩ := int_four_squares p
  have hs := odd_square_count a b c d
  rw [h, hp] at hs
  rcases (show a % 2 = 0 ∨ b % 2 = 0 ∨ c % 2 = 0 ∨ d % 2 = 0 from by omega) with
    ha | hb | hc | hd
  · exact ⟨b, c, d, a, by simpa only [add_comm, add_left_comm, add_assoc] using h,
      by omega, by omega, by omega, ha⟩
  · exact ⟨a, c, d, b, by simpa only [add_comm, add_left_comm, add_assoc] using h,
      by omega, by omega, by omega, hb⟩
  · exact ⟨a, b, d, c, by simpa only [add_comm, add_left_comm, add_assoc] using h,
      by omega, by omega, by omega, hc⟩
  · exact ⟨a, b, c, d, h, by omega, by omega, by omega, hd⟩

private theorem place_distinct_residues {a b c d u : ℤ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = u)
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 0) (hd : d % 2 = 0)
    (hmix : b % 4 ≠ c % 4 ∨ b % 4 ≠ d % 4) :
    ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = u ∧
      a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 ∧ c % 4 ≠ d % 4 := by
  rcases hmix with hbc | hbd
  · exact ⟨a, d, b, c, by simpa only [add_comm, add_left_comm, add_assoc] using h,
      ha, hd, hb, hc, hbc⟩
  · exact ⟨a, c, b, d, by simpa only [add_comm, add_left_comm, add_assoc] using h,
      ha, hc, hb, hd, hbd⟩

private theorem one_odd_mixed_residues {p : ℕ}
    (hp : p.Prime) (hlarge : 11 < p) (hp4 : (p : ℤ) % 4 = 1) :
    ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ∧
      a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 ∧ c % 4 ≠ d % 4 := by
  by_contra hnone
  have hp3 : (p : ℤ) % 3 ≠ 0 := by
    intro hzero
    have hthree : (3 : ℤ) ∣ (p : ℤ) := Int.dvd_iff_emod_eq_zero.mpr hzero
    have hdvd : (3 : ℕ) ∣ p := by exact_mod_cast hthree
    rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
  have hsame (a b c d : ℤ) (hnorm : a^2+b^2+c^2+d^2 = (p : ℤ))
      (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 0) (hd : d % 2 = 0) :
      b % 4 = c % 4 ∧ c % 4 = d % 4 := by
    constructor
    · by_contra hbc
      exact hnone (place_distinct_residues hnorm ha hb hc hd (Or.inl hbc))
    · by_contra hcd
      exact hnone ⟨a, b, c, d, hnorm, ha, hb, hc, hd, hcd⟩
  have hmod (a b c d : ℤ) (hnorm : a^2+b^2+c^2+d^2 = (p : ℤ))
      (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 0) (hd : d % 2 = 0)
      (hbc : b % 4 = c % 4) (hcd : c % 4 = d % 4) :
      3 ∣ b ∧ 3 ∣ c ∧ 3 ∣ d := by
    by_contra hnot
    have hv : b % 3 ≠ 0 ∨ c % 3 ≠ 0 ∨ d % 3 ≠ 0 := by
      simpa only [Int.dvd_iff_emod_eq_zero, not_and_or] using hnot
    obtain ⟨a', b', c', d', hh, ha', hb', hc', hd', hmixed⟩ :=
      A282058NormThree.repair a b c d ha hb hbc (hbc.trans hcd) (by rwa [hnorm]) hv
    exact hnone (place_distinct_residues (hh.trans hnorm) ha' hb' hc' hd' hmixed)
  obtain ⟨a, b, c, d, hnorm, ha, hb, hc, hd⟩ := one_odd_shape p hp4
  obtain ⟨hbc, hcd⟩ := hsame a b c d hnorm ha hb hc hd
  exact no_bad_quaternion_of_mod3 hp hmod hnorm ha hb hc hd hbc hcd

private theorem representation_of_rotation {n : ℕ} {v : ℤ × ℤ × ℤ}
    (hv : Desired v) (h : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 8 * (n : ℤ) + 1) :
    IsTriPlusTwoOddSq n := by
  obtain ⟨hx, hyz, hd⟩ := decode_rotation v hv
  exact triPlusTwoOddSq_of_squares hx hyz (h.symm.trans hd)

private theorem finish_rotation {m p : ℕ} {a b c d x y z : ℤ}
    (hp : Odd p) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ))
    (hbase : x ^ 2 + y ^ 2 + z ^ 2 = 8 * (m : ℤ) + 1)
    (hv : Desired (rotate a b c d x y z)) :
    IsTriPlusTwoOddSq (p ^ 2 * (8 * m + 1) / 8) := by
  apply representation_of_rotation hv
  have hrot := squares_rotate a b c d x y z
  dsimp only at hrot
  rw [h, hbase, ← prime_square_target_int (m := m) hp] at hrot
  exact hrot

theorem prime_square_lifts : OMA.R_oeis_a282058_R2.H2 := by
  intro m hm p hp hlarge
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  have hp2 : (p : ℤ) % 2 = 1 := Int.odd_iff.mp (by exact_mod_cast hodd)
  rcases (show (p : ℤ) % 4 = 1 ∨ (p : ℤ) % 4 = 3 from by omega) with hp4 | hp4
  · obtain ⟨a, b, c, d, hn, ha, hb, hc, hd, hcd⟩ := one_odd_mixed_residues hp hlarge hp4
    obtain ⟨x, y, z, hx, hyz, hbase⟩ := base_four hm
    exact finish_rotation hodd hn hbase (one_odd a b c d x y z ha hb hc hd hx hcd hyz)
  · obtain ⟨a, b, c, d, hn, ha, hb, hc, hd⟩ := three_odd_shape p hp4
    obtain ⟨x, y, z, hx, hy, hz, hbase⟩ := base_two hm
    rcases three_odd a b c d x y z ha hb hc hd hx hy hz with hgood | hgood
    · exact finish_rotation hodd hn hbase hgood
    · exact finish_rotation hodd (by simpa only [neg_sq] using hn) hbase hgood

end A282058

theorem OMA.solution : OMA.R_oeis_a282058_R2.H2 := A282058.prime_square_lifts
