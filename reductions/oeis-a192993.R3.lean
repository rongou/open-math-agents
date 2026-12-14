import OMAStatements.S_oeis_a192993

/-!
OEIS A192993. Reduction by exact multiplicity of a decimal square cut.
Credit: @OnyxZeroCool
Source: https://oeis.org/A192993

The unconditional lemmas below imply that multiplicities above six are
impossible. The sixth cut requires divisibility by 25. This leaves four
disjoint multiplicities to exclude. No finite search is assumed.

The argument builds on the suffix congruences and the trailing-zero
normalization of reductions/oeis-a192993.R1.lean, and the even-width
square gap idea of reductions/oeis-a192993.R2.lean.
-/

namespace OMA.R_oeis_a192993_R3

/-!
A192993. Bounds for three distinct square suffixes with widths m, m+c, m+c+b.
We keep the extra c digits shared by the two larger squares.
The variables x,y,z are roots, after stripping common trailing pairs of zeros.
-/
namespace SquareCuts

-- Two products divisible by the same prime power admit a divisible cross product.
private lemma crossNat {p m a b c d : ℕ} (hp : p.Prime)
    (h : p^m ∣ a*b) (k : p^m ∣ c*d) : p^m ∣ a*d ∨ p^m ∣ c*b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hc : c = 0
  · simp [hc]
  by_cases hd : d = 0
  · simp [hd]
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero ha hb), Nat.factorization_mul ha hb,
    Finsupp.add_apply] at h
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hc hd), Nat.factorization_mul hc hd,
    Finsupp.add_apply] at k
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero ha hd),
    hp.pow_dvd_iff_le_factorization (mul_ne_zero hc hb),
    Nat.factorization_mul ha hd, Nat.factorization_mul hc hb, Finsupp.add_apply,
    Finsupp.add_apply]
  omega

private lemma cross {m : ℕ} {u v w : ℤ}
    (hu : (5:ℤ)^m ∣ u^2-v^2) (hw : (5:ℤ)^m ∣ u^2-w^2) :
    (5:ℤ)^m ∣ (u-v)*(w-v) ∨ (5:ℤ)^m ∣ (u-w)*(w-v) := by
  rw [sq_sub_sq, mul_comm] at hu hw
  have huv := Int.natAbs_dvd_natAbs.mpr hu
  have huw := Int.natAbs_dvd_natAbs.mpr hw
  simp only [Int.natAbs_mul, Int.natAbs_pow, show (5:ℤ).natAbs = 5 from rfl] at huv huw
  rcases crossNat (by decide : Nat.Prime 5) huv huw with h | h
  · left
    have H : (5:ℤ)^m ∣ (u-v)*(u+w) := by
      apply Int.natAbs_dvd_natAbs.mp
      simpa only [Int.natAbs_mul, Int.natAbs_pow, show (5:ℤ).natAbs = 5 from rfl] using h
    rw [show (u-v)*(w-v) = (u-v)*(u+w) - (u-v)*(u+v) by ring]
    exact dvd_sub H hu
  · right
    have H : (5:ℤ)^m ∣ (u-w)*(u+v) := by
      apply Int.natAbs_dvd_natAbs.mp
      simpa only [Int.natAbs_mul, Int.natAbs_pow, show (5:ℤ).natAbs = 5 from rfl] using h
    rw [show (u-w)*(w-v) = (u-w)*(u+w) - (u-w)*(u+v) by ring]
    exact dvd_sub hw H

private lemma two {r s n : ℕ} (hrs : r < s) (ho : ¬ 2 ∣ r)
    (h : 2^(n+1) ∣ (s-r)*(s+r)) : 2^n ∣ s-r ∨ 2^n ∣ s+r := by
  have h1 : s-r ≠ 0 := by omega
  have h2 : s+r ≠ 0 := by omega
  have hp := Nat.prime_two
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero h1 h2),
    Nat.factorization_mul h1 h2, Finsupp.add_apply] at h
  rw [hp.pow_dvd_iff_le_factorization h1, hp.pow_dvd_iff_le_factorization h2]
  have : ¬ (2 ≤ (s-r).factorization 2 ∧ 2 ≤ (s+r).factorization 2) := by
    rw [← hp.pow_dvd_iff_le_factorization h1, ← hp.pow_dvd_iff_le_factorization h2]
    norm_num
    omega
  omega

private lemma five {r s n : ℕ} (hrs : r < s) (ho : ¬ 5 ∣ r)
    (h : 5^n ∣ (s-r)*(s+r)) : 5^n ∣ s-r ∨ 5^n ∣ s+r := by
  by_cases hd : 5 ∣ s-r
  · left
    exact (Nat.prime_iff.mp (by decide : Nat.Prime 5)).pow_dvd_of_dvd_mul_right n (by omega) h
  · right
    exact (Nat.prime_iff.mp (by decide : Nat.Prime 5)).pow_dvd_of_dvd_mul_left n hd h

private lemma factors {m r s : ℕ} (e : 10^m ∣ s^2-r^2) :
    10^m ∣ (s-r)*(s+r) := by
  rw [mul_comm, ← Nat.sq_sub_sq]
  exact e

private lemma oddProduct {x y z m c : ℕ} (hxy : x < y) (hyz : y < z)
    (oddx : ¬2 ∣ x) (oddy : ¬2 ∣ y)
    (hx : 10^(m+1) ∣ y^2 - x^2) (hz : 10^(m+1+c) ∣ z^2 - y^2) :
    2^(m+(m+c))*5^(m+1) ≤ (y+z)^2 ∧
      2^(m+m)*5^(m+1) ≤ (y+z)*(x+y) := by
  have tx := two hxy oddx ((pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _).trans (factors hx))
  rw [show m+1+c = m+c+1 by omega] at hz
  have tz := two hyz oddy ((pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _).trans (factors hz))
  obtain ⟨X,hX,eX⟩ : ∃ X : ℤ, X.natAbs=x ∧ (2:ℤ)^m ∣ X-y := by
    rcases tx with h|h
    · refine ⟨x, by simp, ?_⟩
      have hh : (2:ℤ)^m ∣ (y:ℤ)-x := by
        rw [← Int.natCast_sub hxy.le]
        exact_mod_cast h
      rw [← neg_sub]
      exact dvd_neg.mpr hh
    · refine ⟨-(x:ℤ), by simp, ?_⟩
      rw [show -(x:ℤ)-y = -((y:ℤ)+x) by ring, dvd_neg]
      exact_mod_cast h
  obtain ⟨Z,hZ,eZ⟩ : ∃ Z : ℤ, Z.natAbs=z ∧ (2:ℤ)^(m+c) ∣ Z-y := by
    rcases tz with h|h
    · exact ⟨z, by simp, by rw [← Int.natCast_sub hyz.le]; exact_mod_cast h⟩
    · refine ⟨-(z:ℤ), by simp, ?_⟩
      rw [show -(z:ℤ)-y = -((z:ℤ)+y) by ring, dvd_neg]
      exact_mod_cast h
  have fx : (5:ℤ)^(m+1) ∣ (y:ℤ)^2-X^2 := by
    have H := (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _).trans hx
    rw [← Int.natAbs_sq X, hX, ← Int.natCast_pow y, ← Int.natCast_pow x,
      ← Int.natCast_sub (Nat.pow_le_pow_left hxy.le 2)]
    exact_mod_cast H
  have fz : (5:ℤ)^(m+1) ∣ Z^2-(y:ℤ)^2 := by
    have H := (Nat.pow_dvd_pow 5 (show m+1 ≤ m+c+1 by omega)).trans
      ((pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _).trans hz)
    rw [← Int.natAbs_sq Z, hZ, ← Int.natCast_pow z, ← Int.natCast_pow y,
      ← Int.natCast_sub (Nat.pow_le_pow_left hyz.le 2)]
    exact_mod_cast H
  have fx' : (5:ℤ)^(m+1) ∣ X^2-(y:ℤ)^2 := by rw [← neg_sub]; exact dvd_neg.mpr fx
  have fxz : (5:ℤ)^(m+1) ∣ X^2-Z^2 := by
    rw [show X^2-Z^2 = (X^2-(y:ℤ)^2)-(Z^2-(y:ℤ)^2) by ring]
    exact dvd_sub fx' fz
  have core {u v : ℤ} {j : ℕ} (eu : (2:ℤ)^m ∣ u) (ev : (2:ℤ)^j ∣ v)
      (hu : 0 < u.natAbs) (hv : 0 < v.natAbs)
      (f : (5:ℤ)^(m+1) ∣ u*v) : 2^(m+j)*5^(m+1) ≤ u.natAbs*v.natAbs := by
    have e : (2:ℤ)^(m+j) ∣ u*v := by rw [pow_add]; exact mul_dvd_mul eu ev
    have cop : IsCoprime ((2:ℤ)^(m+j)) ((5:ℤ)^(m+1)) :=
      (show IsCoprime (2:ℤ) 5 by norm_num).pow
    have d := Int.natAbs_dvd_natAbs.mpr (cop.mul_dvd e f)
    simp only [Int.natAbs_pow, Int.natAbs_mul, show (2:ℤ).natAbs = 2 from rfl,
      show (5:ℤ).natAbs = 5 from rfl] at d
    exact Nat.le_of_dvd (Nat.mul_pos hu hv) d
  have ez := (pow_dvd_pow (2:ℤ) (show m ≤ m+c by omega)).trans eZ
  have exz : (2:ℤ)^m ∣ X-Z := by
    rw [show X-Z = (X-y)-(Z-y) by ring]
    exact dvd_sub eX ez
  have ezx : (2:ℤ)^m ∣ Z-X := by rw [← neg_sub]; exact dvd_neg.mpr exz
  have a : (X-y).natAbs ≤ x+y := by have := Int.natAbs_sub_le X y; omega
  have b : (Z-y).natAbs ≤ y+z := by have := Int.natAbs_sub_le Z y; omega
  have d : (X-Z).natAbs ≤ y+z := by have := Int.natAbs_sub_le X Z; omega
  have d' : (Z-X).natAbs ≤ y+z := by have := Int.natAbs_sub_le Z X; omega
  constructor
  · rw [sq]
    rcases cross fx' fxz with h|h
    · exact (core eX eZ (by omega) (by omega) h).trans (Nat.mul_le_mul (by omega) b)
    · exact (core exz eZ (by omega) (by omega) h).trans (Nat.mul_le_mul d b)
  · have fzx : (5:ℤ)^(m+1) ∣ Z^2-X^2 := by rw [← neg_sub]; exact dvd_neg.mpr fxz
    rcases cross fz fzx with h|h
    · exact (core ez eX (by omega) (by omega) h).trans (Nat.mul_le_mul b a)
    · exact (core ezx eX (by omega) (by omega) h).trans (Nat.mul_le_mul d' a)

/-- The extra c digits shared by y² and z² enter the exponent on the left. -/
theorem product_bound {x y z m c : ℕ} (hm : 0 < m) (hxy : x < y) (hyz : y < z)
    (primitive : ¬10 ∣ x)
    (hx : 10^m ∣ y^2 - x^2) (hz : 10^(m+c) ∣ z^2 - y^2) :
    10^m * 2^(m+c) ≤ 4 * (y+z)^2 ∧ 10^m * 2^m ≤ 4 * ((y+z)*(x+y)) := by
  by_cases h : 5 ∣ x
  · have ox : ¬2 ∣ x := by omega
    have d := (dvd_pow_self 10 hm.ne').trans (factors hx)
    have oy : ¬2 ∣ y := by
      have hh := Nat.prime_two.dvd_mul.mp (dvd_trans (by decide : 2 ∣ 10) d)
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have key := oddProduct hxy hyz ox oy hx hz
    have rearrange (i : ℕ) :
        10^(m+1) * 2^(i+1) = 4 * (2^(m+i)*5^(m+1)) := by
      rw [show (10:ℕ) = 2*5 from rfl, mul_pow, pow_add 2 m i, pow_succ 2, pow_succ 2]
      ring
    rw [show m.succ+c = m+c+1 by omega, rearrange (m+c), rearrange m]
    exact ⟨Nat.mul_le_mul_left _ key.1, Nat.mul_le_mul_left _ key.2⟩
  · have d := (dvd_pow_self 10 hm.ne').trans (factors hx)
    have oy : ¬5 ∣ y := by
      have hh := (show Nat.Prime 5 by decide).dvd_mul.mp (dvd_trans (by decide : 5 ∣ 10) d)
      omega
    have f := five hyz oy ((pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _).trans (factors hz))
    have L : 5^(m+c) ≤ y+z := by
      rcases f with f|f
      · exact (Nat.le_of_dvd (by omega) f).trans (by omega)
      · rw [Nat.add_comm y z]; exact Nat.le_of_dvd (by omega) f
    have R : 5^m ≤ x+y := by
      rcases five hxy h ((pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _).trans (factors hx)) with f|f
      · exact (Nat.le_of_dvd (by omega) f).trans (by omega)
      · rw [Nat.add_comm x y]; exact Nat.le_of_dvd (by omega) f
    have w (j : ℕ) : 10^j * 2^j ≤ 5^j * 5^j := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) j
    constructor
    · rw [sq]
      exact (Nat.mul_le_mul_right (2^(m+c)) (Nat.pow_le_pow_right (by decide : 0<10)
        (show m ≤ m+c by omega))).trans ((w _).trans ((Nat.mul_le_mul L L).trans (by omega)))
    · have R' : 5^m ≤ y+z := by omega
      exact (w _).trans ((Nat.mul_le_mul R' R).trans (by omega))

/-- For D=x², CD=y² and BCD=z² this implies 2^(m+c) < 7 · 10^(b+c). -/
theorem width_bound {x y z m c b : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hxy : x < y) (hyz : y < z) (primitive : ¬10 ∣ x)
    (hx : 10^m ∣ y^2 - x^2) (hz : 10^(m+c) ∣ z^2 - y^2)
    (ys : y^2 < 10^(m+c)) (zs : z^2 < 10^(m+c+b)) :
    2^(m+c) < 7 * 10^(b+c) := by
  have Y : 10*y^2 < 10^(m+c+b) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 10) (show m+c+1 ≤ m+c+b by omega)
    rw [pow_succ'] at h
    exact (Nat.mul_lt_mul_of_pos_left ys (by decide)).trans_le h
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (10^m))
  refine (product_bound hm hxy hyz primitive hx hz).1.trans_lt ?_
  rw [show 10^m * (7 * 10^(b+c)) = 7 * 10^(m+c+b) by ring]
  nlinarith [sq_nonneg ((3:ℤ)*y-z)]

/-- A direct application to three square suffixes of N. The corresponding
prefixes may even be arbitrary positive integers. -/
theorem of_three_cuts {N x y z m c b : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hxy : x < y) (hyz : y < z) (primitive : ¬10 ∣ x)
    (dx : (Nat.digits 10 (x^2)).length = m)
    (dy : (Nat.digits 10 (y^2)).length = m+c)
    (dz : (Nat.digits 10 (z^2)).length = m+c+b)
    (sx : N % 10^m = x^2) (sy : N % 10^(m+c) = y^2)
    (sz : N % 10^(m+c+b) = z^2) :
    2^(m+c) < 7 * 10^(b+c) := by
  have fit (u : ℕ) := Nat.lt_base_pow_length_digits (m:=u^2) (by decide : 1 < 10)
  have ex := fit x
  have ey := fit y
  have ez := fit z
  rw [dx] at ex
  rw [dy] at ey
  rw [dz] at ez
  have pair (a d i j : ℕ) (h : i ≤ j) (ha : a^2 < 10^i)
      (sa : N % 10^i = a^2) (sd : N % 10^j = d^2) : 10^i ∣ d^2-a^2 := by
    have e : d^2 ≡ a^2 [MOD 10^i] := by
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt ha, ← sd, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ h), sa]
    exact e.symm.dvd'
  exact width_bound hm hb hxy hyz primitive (pair _ _ _ _ (by omega) ex sx sy)
    (pair _ _ _ _ (by omega) ey sy sz) ey ez

end SquareCuts

/-! Any positive integer admits at most six square cuts.
The proof uses only the definition of ways from the problem statement.
Order the seven hypothetical cuts by increasing width of the suffix.
The prefixes force cut 5 far to the left. The suffixes force it to the right.
-/
namespace SquareCuts
open OMA.S_oeis_a192993

-- The two inequalities from the last three suffixes, with integer exponents.
private lemma squeeze {m n l x y z : ℕ} (hm : 0 < m) (mn : m < n) (nl : n < l)
    (xy : x < y) (yz : y < z) (px : ¬10 ∣ x)
    (fy : y^2 < 10^n) (fz : z^2 < 10^l)
    (a : 10^m ∣ y^2-x^2) (b : 10^n ∣ z^2-y^2) : 4*m < 3*l+4 := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le mn.le
  have P := product_bound (c:=c) hm xy yz px a (by rwa [← hc])
  rw [← hc] at P
  have f : 10*y^2 < 10^l := by
    have q := Nat.pow_le_pow_right (by decide : 0<10) (show n+1 ≤ l by omega)
    rw [pow_succ'] at q
    exact (Nat.mul_lt_mul_of_pos_left fy (by decide)).trans_le q
  have lo (i j : ℕ) : 10^(10*i+3*j) ≤ (10^i * 2^j)^10 := by
    rw [pow_add, mul_pow, mul_comm 10 i, pow_mul, pow_mul, ← pow_mul 2, mul_comm j, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
  have f1 : 10*m+3*n < 10*(l+1) := by
    apply Nat.lt_of_not_ge
    intro he
    have q := Nat.pow_le_pow_right (by decide : 0<10) he
    rw [mul_comm 10 (l+1), pow_mul] at q
    have r : 10^m * 2^n < 10^(l+1) := by
      rw [pow_succ]
      nlinarith [P.1, sq_nonneg ((3:ℤ)*y-z)]
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left r (by decide : 10 ≠ 0))) (q.trans (lo m n))
  have small : (10^m*2^m)^2 ≤ 256 * 10^(n+l) := by
    calc
      _ ≤ (4*((y+z)*(x+y)))^2 := Nat.pow_le_pow_left P.2 _
      _ ≤ (4*((2*z)*(2*y)))^2 := Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))) _
      _ = 256*(y^2*z^2) := by ring
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul fy.le fz.le)
  have f2 : 10*m+3*m < 13 + (n+l)*5 := by
    have q : 10^(10*m+3*m) < 10^(13+(n+l)*5) := calc
      _ ≤ (10^m*2^m)^10 := lo m m
      _ = ((10^m*2^m)^2)^5 := by rw [← pow_mul]
      _ ≤ (256*10^(n+l))^5 := Nat.pow_le_pow_left small _
      _ < _ := by
        rw [mul_pow, pow_add 10 13, pow_mul]
        exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    exact lt_of_not_ge fun h => (Nat.not_le_of_lt q) (Nat.pow_le_pow_right (by decide) h)
  omega


private lemma fit (x : ℕ) : x^2 < 10^((Nat.digits 10 (x^2)).length) :=
  Nat.lt_base_pow_length_digits (by decide)

private lemma residue {N x : ℕ} (hx : (0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (x^2)).length) + x^2 = N)) : N % 10^((Nat.digits 10 (x^2)).length) = x^2 := by
  obtain ⟨_, a, _, rfl⟩ := hx
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (fit x)]

private lemma increasing {N x y : ℕ} (hx : (0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (x^2)).length) + x^2 = N)) (hy : (0 < y ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (y^2)).length) + y^2 = N)) (lt : x < y) :
    (Nat.digits 10 (x^2)).length < (Nat.digits 10 (y^2)).length := by
  have e := Nat.le_length_digits_le 10 _ _ (Nat.pow_le_pow_left lt.le 2)
  change (Nat.digits 10 (x^2)).length ≤ (Nat.digits 10 (y^2)).length at e
  apply lt_of_le_of_ne e
  intro eq
  have t := residue hx
  rw [eq, residue hy] at t
  exact (Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)).ne t.symm

private lemma below {N x : ℕ} (hx : (0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (x^2)).length) + x^2 = N)) : 10^((Nat.digits 10 (x^2)).length) ≤ N := by
  obtain ⟨_, a, ha, rfl⟩ := hx
  have t : 1 ≤ a^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact le_add_right (by simpa using Nat.mul_le_mul_right (10^((Nat.digits 10 (x^2)).length)) t)

-- When two widths have equal parity, the next larger square forces a gap.
private lemma jump {N x y L : ℕ} (hx : (0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (x^2)).length) + x^2 = N)) (hy : (0 < y ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (y^2)).length) + y^2 = N))
    (low : 10^L ≤ N) (lt : (Nat.digits 10 (x^2)).length < (Nat.digits 10 (y^2)).length) (hp : (Nat.digits 10 (x^2)).length % 2 = (Nat.digits 10 (y^2)).length % 2) :
    L + (Nat.digits 10 (x^2)).length < 2 * (Nat.digits 10 (y^2)).length := by
  let k := ((Nat.digits 10 (y^2)).length - (Nat.digits 10 (x^2)).length)/2
  have eq : (Nat.digits 10 (y^2)).length = 2*k + (Nat.digits 10 (x^2)).length := by dsimp [k]; omega
  obtain ⟨_,a,ha,ea⟩ := hx
  obtain ⟨_,d,hd,ed⟩ := hy
  have xy : x^2 < y^2 := by
    by_contra! h
    have H := Nat.le_length_digits_le 10 _ _ h
    exact (Nat.not_le_of_lt lt) H
  have e : (d * 10^k)^2 * 10^((Nat.digits 10 (x^2)).length) + y^2 = N := by
    rw [eq,pow_add] at ed
    convert ed using 1
    ring
  have r : d * 10^k < a := by
    by_contra! h
    have t := Nat.mul_le_mul_right (10^((Nat.digits 10 (x^2)).length)) (Nat.pow_le_pow_left h 2)
    omega
  have top : a^2 < (d * 10^k)^2 + (10^k)^2 := by
    by_contra! h
    have t := Nat.mul_le_mul_right (10^((Nat.digits 10 (x^2)).length)) h
    rw [add_mul] at t
    have f := fit y
    rw [eq,pow_add,mul_comm 2 k,pow_mul] at f
    omega
  have ltD : d < 10^k := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right (10^k) h, Nat.pow_le_pow_left (show d*10^k+1 ≤ a by omega) 2]
  by_contra! h
  have z := Nat.pow_le_pow_right (by decide : 0<10) (show 2*k+(Nat.digits 10 (y^2)).length ≤ L by omega)
  rw [pow_add,mul_comm 2 k,pow_mul] at z
  have t := Nat.mul_le_mul_right (10^((Nat.digits 10 (y^2)).length))
    (show d^2+1 ≤ (10^k)^2 from Nat.pow_lt_pow_left ltD (by decide))
  rw [add_mul,one_mul] at t
  have := fit y
  omega

private lemma width_pos {N x : ℕ} (h : (0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (x^2)).length) + x^2 = N)) : 0 < (Nat.digits 10 (x^2)).length := by
  by_contra! hz
  have t := fit x
  rw [show (Nat.digits 10 (x^2)).length = 0 by omega, pow_zero] at t
  have := Nat.pow_pos h.1 (n:=2)
  omega

private lemma everyOther {N x y z L : ℕ} (hx : (0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (x^2)).length) + x^2 = N)) (hy : (0 < y ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (y^2)).length) + y^2 = N)) (hz : (0 < z ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (z^2)).length) + z^2 = N))
    (low : 10^L ≤ N) (xy : x < y) (yz : y < z) : L + (Nat.digits 10 (x^2)).length < 2 * (Nat.digits 10 (z^2)).length := by
  have i := increasing hx hy xy
  have j := increasing hy hz yz
  by_cases a : (Nat.digits 10 (x^2)).length % 2 = (Nat.digits 10 (y^2)).length % 2
  · have := jump hx hy low i a
    omega
  by_cases b : (Nat.digits 10 (x^2)).length % 2 = (Nat.digits 10 (z^2)).length % 2
  · exact jump hx hz low (i.trans j) b
  have := jump hy hz low j (by omega)
  omega

private lemma divides {N x y : ℕ} (hx : (0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (x^2)).length) + x^2 = N)) (hy : (0 < y ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (y^2)).length) + y^2 = N)) (lt : x < y) :
    10^((Nat.digits 10 (x^2)).length) ∣ y^2 - x^2 := by
  have h : y^2 ≡ x^2 [MOD 10^((Nat.digits 10 (x^2)).length)] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (fit x), ← residue hy,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (increasing hx hy lt).le), residue hx]
  exact h.symm.dvd'

-- If the suffix root ends in 0, the entire number ends in 00. Every other
-- admissible suffix then has a root ending in 0 too. Remove these two digits.
private lemma dropZeros {N x : ℕ} (hx : (0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (x^2)).length) + x^2 = N)) (h : 10 ∣ x) :
    (0 < (x/10) ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 ((x/10)^2)).length) + (x/10)^2 = (N/100)) ∧ 100 ∣ N := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨hu,a,ha,e⟩ := hx
  have up : 0 < u := by omega
  have len : (Nat.digits 10 ((10*u)^2)).length = 2+(Nat.digits 10 (u^2)).length := by
    rw [mul_pow,Nat.digits_base_pow_mul (by decide : 1<10) (by positivity : 0<u^2)]
    simp
    omega
  rw [len, pow_add, mul_pow] at e
  have eq : N = (a^2 * 10^((Nat.digits 10 (u^2)).length) + u^2)*100 := by rw [← e]; ring
  rw [eq, Nat.mul_div_left _ (by decide : 0<100), Nat.mul_div_cancel_left _ (by decide : 0<10)]
  exact ⟨⟨up,a,ha,rfl⟩, dvd_mul_left _ _⟩

private lemma noSeven (N : ℕ) (r : Fin 7 → ℕ) (inc : StrictMono r)
    (cut : ∀ i, (0 < (r i) ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 ((r i)^2)).length) + (r i)^2 = N)) : False := by
  by_cases hp : 10 ∣ r 4
  · have h100 := (dropZeros (cut 4) hp).2
    have div (i : Fin 7) : 10 ∣ r i := by
      have hN : 10 ∣ N := (by decide : 10 ∣ 100).trans h100
      have e := (cut i).2.choose_spec.2
      have d := dvd_mul_of_dvd_right (dvd_pow_self 10 (width_pos (cut i)).ne')
        ((cut i).2.choose^2)
      have dd : 10 ∣ (r i)^2 := (Nat.dvd_add_right d).mp (e.symm ▸ hN)
      have h2 := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 10).trans dd)
      have h5 := (show Nat.Prime 5 by decide).dvd_of_dvd_pow ((by decide : 5 ∣ 10).trans dd)
      omega
    have Npos := lt_of_lt_of_le (by positivity : 0 < 10^((Nat.digits 10 ((r 4)^2)).length)) (below (cut 4))
    exact noSeven (N/100) (fun i => r i / 10)
      (by intro i j ij; dsimp; have := inc ij; have := div i; have := div j; omega)
      (fun i => (dropZeros (cut i) (div i)).1)
  have low := below (cut 6)
  have s1 := everyOther (cut 0) (cut 1) (cut 2) low (inc (by decide)) (inc (by decide))
  have s2 := everyOther (cut 2) (cut 3) (cut 4) low (inc (by decide)) (inc (by decide))
  have positive := width_pos (cut 0)
  have xy : r 4 < r 5 := inc (by decide)
  have yz : r 5 < r 6 := inc (by decide)
  have edge := squeeze (width_pos (cut 4)) (increasing (cut 4) (cut 5) xy)
    (increasing (cut 5) (cut 6) yz) xy yz hp (fit _) (fit _)
    (divides (cut 4) (cut 5) xy) (divides (cut 5) (cut 6) yz)
  omega
termination_by N
decreasing_by exact Nat.div_lt_self Npos (by decide)

private lemma ordered {N k : ℕ} (hk : 0 < k) (many : k ≤ ways N) :
    ∃ r : Fin k → ℕ, StrictMono r ∧ ∀ i, (0 < (r i) ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 ((r i)^2)).length) + (r i)^2 = N) := by
  classical
  let S : Set (ℕ × ℕ) := {t | 0 < t.1 ∧ 0 < t.2 ∧
    t.1^2 * 10^((Nat.digits 10 (t.2^2)).length) + t.2^2 = N}
  change k ≤ S.ncard at many
  have inj : Set.InjOn Prod.snd S := by
    rintro ⟨a,x⟩ ⟨_,_,e⟩ ⟨d,y⟩ ⟨_,_,f⟩ eq
    change x = y at eq
    subst y
    have h := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 10^((Nat.digits 10 (x^2)).length))
      (Nat.add_right_cancel (e.trans f.symm))
    change a^2=d^2 at h
    have : a = d := by nlinarith
    rw [this]
  have finite := (Set.finite_of_ncard_pos (show S.ncard > 0 by omega)).image Prod.snd
  rw [← inj.ncard_image, Set.ncard_eq_toFinset_card _ finite] at many
  let f := finite.toFinset.orderEmbOfCardLe (show k ≤ finite.toFinset.card from many)
  refine ⟨f, f.strictMono, ?_⟩
  intro i
  have mem : f i ∈ Prod.snd '' S := finite.mem_toFinset.mp
    (Finset.orderEmbOfCardLe_mem _ _ i)
  obtain ⟨⟨a,x⟩,⟨ha,hx,e⟩,eq⟩ := mem
  rw [← eq]
  exact ⟨hx,a,ha,e⟩

/-- Every decimal integer admits at most six cuts into two nonzero squares. -/
theorem ways_le_six (N : ℕ) : ways N ≤ 6 := by
  by_contra! h
  obtain ⟨r,inc,cut⟩ := ordered (k:=7) (by decide) h
  exact noSeven N r inc cut

/-- Six distinct cuts would force the entire number to be a multiple of 25. -/
theorem ways_le_five (N : ℕ) (hn : ¬25 ∣ N) : ways N ≤ 5 := by
  by_contra! h
  obtain ⟨r,inc,cut⟩ := ordered (k:=6) (by decide) h
  have low := below (cut 5)
  have s1 := everyOther (cut 0) (cut 1) (cut 2) low (inc (by decide)) (inc (by decide))
  have s2 := everyOther (cut 2) (cut 3) (cut 4) low (inc (by decide)) (inc (by decide))
  have positive := width_pos (cut 0)
  let x := r 4
  let y := r 5
  let n := (Nat.digits 10 (x^2)).length
  let l := (Nat.digits 10 (y^2)).length
  have large : 3*l+4 ≤ 4*n := by dsimp [l,n,x,y]; omega
  have xy : x < y := inc (by decide)
  have hx : (0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (x^2)).length) + x^2 = N) := cut 4
  have hy : (0 < y ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^((Nat.digits 10 (y^2)).length) + y^2 = N) := cut 5
  have pn : ¬5 ∣ x := by
    intro hd
    apply hn
    obtain ⟨_,a,_,e⟩ := hx
    rw [← e]
    apply dvd_add
    · exact dvd_mul_of_dvd_right ((by decide : 25 ∣ 10^2).trans
        (pow_dvd_pow _ (show 2 ≤ n by have : 0 < l := width_pos hy; omega))) _
    · exact pow_dvd_pow_of_dvd hd 2
  have prod := divides hx hy xy
  rw [Nat.sq_sub_sq, mul_comm] at prod
  have f : 5^n ∣ (y-x)*(y+x) := (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _).trans prod
  have limit : 5^n ≤ 2*y := by
    by_cases hd : 5 ∣ y-x
    · have h' := (Nat.prime_iff.mp (by decide : Nat.Prime 5)).pow_dvd_of_dvd_mul_right
        n (show ¬5 ∣ y+x by omega) f
      exact (Nat.le_of_dvd (by omega) h').trans (by omega)
    · have h' := (Nat.prime_iff.mp (by decide : Nat.Prime 5)).pow_dvd_of_dvd_mul_left n hd f
      exact (Nat.le_of_dvd (by omega) h').trans (by omega)
  have false_bound : 5^(4*n) < 5^(3*l+4) := calc
    _ = (5^n)^4 := by rw [mul_comm 4 n, pow_mul]
    _ ≤ (2*y)^4 := Nat.pow_le_pow_left limit _
    _ = 16 * (y^2)^2 := by ring
    _ ≤ 16 * (10^l)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fit y).le _)
    _ = 16 * 100^l := by rw [← pow_mul, mul_comm l, pow_mul]; rfl
    _ < 5^4 * (5^3)^l := Nat.mul_lt_mul_of_lt_of_le (by decide)
      (Nat.pow_le_pow_left (by decide) _) (by positivity)
    _ = _ := by rw [pow_add, pow_mul, mul_comm]
  exact (Nat.not_le_of_lt false_bound) (Nat.pow_le_pow_right (by decide) large)

end SquareCuts

open OMA.S_oeis_a192993

def H1 : Prop := ∀ n : ℕ, ways n ≠ 3
def H2 : Prop := ∀ n : ℕ, ways n ≠ 4
def H3 : Prop := ∀ n : ℕ, ways n ≠ 5
def H4 : Prop := ∀ n : ℕ, 25 ∣ n → ways n ≠ 6

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a192993.main := by
  intro three four five six
  have bound (n : ℕ) : ways n ≤ 2 := by
    have h := SquareCuts.ways_le_six n
    have h3 := three n
    have h4 := four n
    have h5 := five n
    by_cases hd : 25 ∣ n
    · have h6 := six n hd
      omega
    · have h6 := SquareCuts.ways_le_five n hd
      omega
  have eq : (fun n => 1 < ways n) = (fun n => ways n = 2) := by
    funext n
    apply propext
    have := bound n
    omega
  intro n _
  rw [eq]

end OMA.R_oeis_a192993_R3
