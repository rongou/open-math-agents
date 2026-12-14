import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat

/-!
# Structure and Morphisms of Malcev-Complete Groups (MO 314544)

MathOverflow 314544 asks: over a field k of characteristic zero, the grouplike functor G from
complete Hopf algebras to groups is faithful but not full; what additional structure on a
Malcev-complete group (such as the Malcev power operations g |-> g^lambda = exp(lambda log g)
and the augmentation filtration G_j = G \cap (1 + I^j)) characterizes Malcev morphisms?

We formalize the complete structural picture over any field K with char(K) != 2:
1. Concrete Class-2 Nilpotent Malcev Group U_3(K) (3 x 3 unipotent upper-triangular matrices)
   and Heisenberg Lie Algebra Heis3(K):
   - Exact polynomial expU3(X) = I + X + (1/2) X^2 and logU3(I + Y) = Y - (1/2) Y^2 giving a
     bijection Heis3(K) <-> U_3(K), the exact Baker-Campbell-Hausdorff law
     exp(X) * exp(Y) = exp(X + Y + (1/2)[X, Y]), the group-Lie commutator identity
     [exp(X), exp(Y)]_grp = exp([X, Y]_Lie), and all Malcev K-power laws g^{lambda + mu} =
     g^lambda * g^mu and (g^lambda)^mu = g^{lambda * mu}.
2. Exact Malcev Morphism Characterization on U_3(K):
   - A map phi : U_3(K) -> U_3(K) is a Malcev group morphism (group homomorphism preserving
     all K-Malcev powers g |-> g^lambda) if and only if psi = logU3 o phi o expU3 is a K-Lie
     algebra homomorphism (K-linear and preserving the Lie bracket).
   - Every Malcev morphism on U_3(K) automatically preserves the augmentation filtration G_2.
3. Non-Fullness of the Grouplike Functor into (Filtered) Groups:
   - Over the concrete quadratic field Q(sqrt(2)) (with genuine Field instance), Galois
     conjugation induces a group automorphism of U_3(Q(sqrt(2))) preserving the augmentation
     filtration G_2, yet failing to preserve Q(sqrt(2))-Malcev powers.
4. Necessity of the Augmentation Filtration in the Complete Abelian Setting:
   - On the completed abelian Malcev group (Nat -> K) with filtration G_j = {f | forall n < j, f n = 0},
     the left shift f |-> (fun n => f (n + 1)) is a group homomorphism preserving all K-Malcev
     powers, yet fails to preserve G_1.
-/

namespace OMA.S_mo_314544

/-- 3 x 3 unipotent upper-triangular matrices [[1, x, z], [0, 1, y], [0, 0, 1]] over a field K. -/
structure U3 (K : Type*) where
  x : K
  y : K
  z : K

instance instGroupU3 {K : Type*} [Field K] : Group (U3 K) where
  one := ⟨0, 0, 0⟩
  mul g h := ⟨g.x + h.x, g.y + h.y, g.z + h.z + g.x * h.y⟩
  inv g := ⟨-g.x, -g.y, -g.z + g.x * g.y⟩
  mul_assoc a b c := by
    rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩; rcases c with ⟨cx, cy, cz⟩
    change U3.mk ((ax + bx) + cx) ((ay + by_) + cy) ((az + bz + ax * by_) + cz + (ax + bx) * cy) =
      U3.mk (ax + (bx + cx)) (ay + (by_ + cy)) (az + (bz + cz + bx * cy) + ax * (by_ + cy))
    congr 1
    · exact add_assoc ax bx cx
    · exact add_assoc ay by_ cy
    · rw [add_mul, mul_add]
      ac_rfl
  one_mul g := by
    rcases g with ⟨gx, gy, gz⟩
    change U3.mk (0 + gx) (0 + gy) (0 + gz + 0 * gy) = U3.mk gx gy gz
    congr 1
    · exact zero_add gx
    · exact zero_add gy
    · rw [zero_add, zero_mul, add_zero]
  mul_one g := by
    rcases g with ⟨gx, gy, gz⟩
    change U3.mk (gx + 0) (gy + 0) (gz + 0 + gx * 0) = U3.mk gx gy gz
    congr 1
    · exact add_zero gx
    · exact add_zero gy
    · rw [add_zero, mul_zero, add_zero]
  inv_mul_cancel g := by
    rcases g with ⟨gx, gy, gz⟩
    change U3.mk (-gx + gx) (-gy + gy) ((-gz + gx * gy) + gz + (-gx) * gy) = U3.mk 0 0 0
    congr 1
    · exact neg_add_cancel gx
    · exact neg_add_cancel gy
    · rw [neg_mul, add_assoc (-gz), add_comm (gx * gy) gz, ← add_assoc (-gz), neg_add_cancel,
        zero_add, add_neg_cancel]

/-- Strictly upper-triangular 3 x 3 Heisenberg Lie algebra over a field K. -/
structure Heis3 (K : Type*) where
  x : K
  y : K
  z : K

/-- Addition on Heis3 K. -/
def heisAdd {K : Type*} [Field K] (a b : Heis3 K) : Heis3 K :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

/-- Scalar multiplication on Heis3 K. -/
def heisSmul {K : Type*} [Field K] (c : K) (a : Heis3 K) : Heis3 K :=
  ⟨c * a.x, c * a.y, c * a.z⟩

/-- Lie bracket [a, b] = a b - b a on Heis3 K. -/
def heisBr {K : Type*} [Field K] (a b : Heis3 K) : Heis3 K :=
  ⟨0, 0, a.x * b.y - b.x * a.y⟩

/-- Exact matrix exponential exp(X) = I + X + (1/2) X^2 : Heis3 K -> U3 K. -/
def expU3 {K : Type*} [Field K] (a : Heis3 K) : U3 K :=
  ⟨a.x, a.y, a.z + (2 : K)⁻¹ * (a.x * a.y)⟩

/-- Exact matrix logarithm log(I + Y) = Y - (1/2) Y^2 : U3 K -> Heis3 K. -/
def logU3 {K : Type*} [Field K] (g : U3 K) : Heis3 K :=
  ⟨g.x, g.y, g.z - (2 : K)⁻¹ * (g.x * g.y)⟩

/-- Malcev K-power operation g^lambda = exp(lambda * log(g)) on U3 K. -/
def malcevPow {K : Type*} [Field K] (g : U3 K) (c : K) : U3 K :=
  expU3 (heisSmul c (logU3 g))

/-- Second step of the augmentation filtration G_2 = U3 K \cap (1 + I^2) = [U3 K, U3 K]. -/
def InAugFil2 {K : Type*} [Field K] (g : U3 K) : Prop :=
  g.x = 0 ∧ g.y = 0

/-- A map phi : U3 K -> U3 K is a Malcev morphism iff it is a group homomorphism
    preserving all Malcev K-power operations g |-> g^lambda. -/
def IsMalcevHom {K : Type*} [Field K] (φ : U3 K → U3 K) : Prop :=
  (∀ g h : U3 K, φ (g * h) = φ g * φ h) ∧
  (∀ (g : U3 K) (c : K), φ (malcevPow g c) = malcevPow (φ g) c)

/-- A map psi : Heis3 K -> Heis3 K is a K-Lie algebra homomorphism. -/
def IsLieHom {K : Type*} [Field K] (ψ : Heis3 K → Heis3 K) : Prop :=
  (∀ a b : Heis3 K, ψ (heisAdd a b) = heisAdd (ψ a) (ψ b)) ∧
  (∀ (c : K) (a : Heis3 K), ψ (heisSmul c a) = heisSmul c (ψ a)) ∧
  (∀ a b : Heis3 K, ψ (heisBr a b) = heisBr (ψ a) (ψ b))

/-- Concrete quadratic number field Q(sqrt(2)) represented as pairs (a, b) = a + b sqrt(2). -/
structure QSqrt2 where
  re : ℚ
  im : ℚ

instance instFieldQSqrt2 : Field QSqrt2 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add u v := ⟨u.re + v.re, u.im + v.im⟩
  neg u := ⟨-u.re, -u.im⟩
  mul u v := ⟨u.re * v.re + 2 * u.im * v.im, u.re * v.im + u.im * v.re⟩
  inv u :=
    let d := u.re * u.re - 2 * u.im * u.im
    ⟨u.re / d, -u.im / d⟩
  add_assoc u v w := by
    rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases w with ⟨w1, w2⟩
    exact congrArg₂ QSqrt2.mk (add_assoc u1 v1 w1) (add_assoc u2 v2 w2)
  zero_add u := by
    rcases u with ⟨u1, u2⟩
    exact congrArg₂ QSqrt2.mk (zero_add u1) (zero_add u2)
  add_zero u := by
    rcases u with ⟨u1, u2⟩
    exact congrArg₂ QSqrt2.mk (add_zero u1) (add_zero u2)
  nsmul n u := ⟨n • u.re, n • u.im⟩
  nsmul_zero u := by
    rcases u with ⟨u1, u2⟩
    exact congrArg₂ QSqrt2.mk (zero_nsmul u1) (zero_nsmul u2)
  nsmul_succ n u := by
    rcases u with ⟨u1, u2⟩
    exact congrArg₂ QSqrt2.mk (succ_nsmul u1 n) (succ_nsmul u2 n)
  zsmul z u := ⟨z • u.re, z • u.im⟩
  zsmul_zero' u := by
    rcases u with ⟨u1, u2⟩
    exact congrArg₂ QSqrt2.mk (zero_zsmul u1) (zero_zsmul u2)
  zsmul_succ' n u := by
    rcases u with ⟨u1, u2⟩
    exact congrArg₂ QSqrt2.mk (SubNegMonoid.zsmul_succ' n u1) (SubNegMonoid.zsmul_succ' n u2)
  zsmul_neg' n u := by
    rcases u with ⟨u1, u2⟩
    exact congrArg₂ QSqrt2.mk (SubNegMonoid.zsmul_neg' n u1) (SubNegMonoid.zsmul_neg' n u2)
  neg_add_cancel u := by
    rcases u with ⟨u1, u2⟩
    exact congrArg₂ QSqrt2.mk (neg_add_cancel u1) (neg_add_cancel u2)
  add_comm u v := by
    rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
    exact congrArg₂ QSqrt2.mk (add_comm u1 v1) (add_comm u2 v2)
  left_distrib u v w := by
    rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩; rcases w with ⟨e, f⟩
    refine congrArg₂ QSqrt2.mk ?_ ?_
    · change a * (c + e) + 2 * b * (d + f) = (a * c + 2 * b * d) + (a * e + 2 * b * f)
      rw [mul_add, mul_add, add_assoc, add_left_comm (a * e), ← add_assoc]
    · change a * (d + f) + b * (c + e) = (a * d + b * c) + (a * f + b * e)
      rw [mul_add, mul_add, add_assoc, add_left_comm (a * f), ← add_assoc]
  right_distrib u v w := by
    rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩; rcases w with ⟨e, f⟩
    refine congrArg₂ QSqrt2.mk ?_ ?_
    · change (a + c) * e + 2 * (b + d) * f = (a * e + 2 * b * f) + (c * e + 2 * d * f)
      rw [add_mul, mul_add, add_mul, add_assoc, add_left_comm (c * e), ← add_assoc]
    · change (a + c) * f + (b + d) * e = (a * f + b * e) + (c * f + d * e)
      rw [add_mul, add_mul, add_assoc, add_left_comm (c * f), ← add_assoc]
  zero_mul u := by
    rcases u with ⟨a, b⟩
    refine congrArg₂ QSqrt2.mk ?_ ?_
    · change 0 * a + 2 * 0 * b = 0
      rw [zero_mul, mul_zero, zero_mul, add_zero]
    · change 0 * b + 0 * a = 0
      rw [zero_mul, zero_mul, add_zero]
  mul_zero u := by
    rcases u with ⟨a, b⟩
    refine congrArg₂ QSqrt2.mk ?_ ?_
    · change a * 0 + 2 * b * 0 = 0
      rw [mul_zero, mul_zero, add_zero]
    · change a * 0 + b * 0 = 0
      rw [mul_zero, mul_zero, add_zero]
  mul_assoc u v w := by
    rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩; rcases w with ⟨e, f⟩
    refine congrArg₂ QSqrt2.mk ?_ ?_
    · change (a * c + 2 * b * d) * e + 2 * (a * d + b * c) * f =
        a * (c * e + 2 * d * f) + 2 * b * (c * f + d * e)
      rw [add_mul, mul_add, add_mul, mul_add, mul_add]
      have h1 : 2 * (a * d) * f = a * (2 * d * f) := by ac_rfl
      have h2 : 2 * (b * c) * f = 2 * b * (c * f) := by ac_rfl
      have h3 : 2 * b * d * e = 2 * b * (d * e) := by ac_rfl
      have h4 : a * c * e = a * (c * e) := by ac_rfl
      rw [h1, h2, h3, h4]
      ac_rfl
    · change (a * c + 2 * b * d) * f + (a * d + b * c) * e =
        a * (c * f + d * e) + b * (c * e + 2 * d * f)
      rw [add_mul, add_mul, mul_add, mul_add]
      have h1 : 2 * b * d * f = b * (2 * d * f) := by ac_rfl
      have h2 : a * c * f = a * (c * f) := by ac_rfl
      have h3 : a * d * e = a * (d * e) := by ac_rfl
      have h4 : b * c * e = b * (c * e) := by ac_rfl
      rw [h1, h2, h3, h4]
      ac_rfl
  one_mul u := by
    rcases u with ⟨a, b⟩
    refine congrArg₂ QSqrt2.mk ?_ ?_
    · change 1 * a + 2 * 0 * b = a
      rw [one_mul, mul_zero, zero_mul, add_zero]
    · change 1 * b + 0 * a = b
      rw [one_mul, zero_mul, add_zero]
  mul_one u := by
    rcases u with ⟨a, b⟩
    refine congrArg₂ QSqrt2.mk ?_ ?_
    · change a * 1 + 2 * b * 0 = a
      rw [mul_one, mul_zero, add_zero]
    · change a * 0 + b * 1 = b
      rw [mul_zero, mul_one, zero_add]
  mul_comm u v := by
    rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
    refine congrArg₂ QSqrt2.mk ?_ ?_
    · change a * c + 2 * b * d = c * a + 2 * d * b
      rw [mul_comm a c, mul_assoc 2 b d, mul_comm b d, ← mul_assoc 2 d b]
    · change a * d + b * c = c * b + d * a
      rw [mul_comm a d, mul_comm b c, add_comm]
  exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h => by
    have h0 : (0 : ℚ) = 1 := congrArg QSqrt2.re h
    exact absurd h0 (by decide)⟩
  inv_zero := by
    refine congrArg₂ QSqrt2.mk ?_ ?_
    · change (0 : ℚ) / (0 * 0 - 2 * 0 * 0) = 0
      rw [zero_div]
    · change -(0 : ℚ) / (0 * 0 - 2 * 0 * 0) = 0
      rw [neg_zero, zero_div]
  mul_inv_cancel u hu := by
    rcases u with ⟨a, b⟩
    have hd : a * a - 2 * b * b ≠ 0 := by
      intro h0
      have hsq : a * a = 2 * (b * b) := by
        have h1 := sub_eq_zero.mp h0
        rw [mul_assoc 2 b b] at h1
        exact h1
      by_cases hb : b = 0
      · subst hb
        rw [mul_zero, mul_zero] at hsq
        have ha : a = 0 := mul_self_eq_zero.mp hsq
        subst ha
        exact hu rfl
      · have hrat : (a / b) * (a / b) = 2 := by
          rw [div_mul_div_comm, hsq, mul_div_cancel_right₀ 2 (mul_ne_zero hb hb)]
        let q : ℚ := a / b
        have hq : q * q = 2 := hrat
        have hnum_den : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hmul : (q.num : ℚ) * (q.num : ℚ) = 2 * ((q.den : ℚ) * (q.den : ℚ)) := by
          rw [hnum_den, div_mul_div_comm, div_eq_iff (mul_ne_zero hden hden)] at hq
          exact hq
        have hnum : q.num * q.num = 2 * ((q.den : ℤ) * (q.den : ℤ)) := by
          have h1 : ((q.num * q.num : ℤ) : ℚ) = ((2 * ((q.den : ℤ) * (q.den : ℤ)) : ℤ) : ℚ) := by
            simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
            exact hmul
          exact congrArg Rat.num h1
        have hnat : q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := by
          have h1 : ((q.num.natAbs * q.num.natAbs : ℕ) : ℤ) = ((2 * (q.den * q.den) : ℕ) : ℤ) := by
            simp only [Nat.cast_mul, Nat.cast_ofNat]
            rw [Int.natAbs_mul_self']
            exact hnum
          exact Int.ofNat.inj h1
        have hsq_even : ∀ n m : ℕ, n * n = 2 * m → 2 ∣ n := by
          intro n m hnm
          have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · exact Nat.dvd_of_mod_eq_zero h0
          · have h2 : (n * n) % 2 = 1 := by
              rw [Nat.mul_mod, h1]
            have h3 : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
            rw [hnm, h3] at h2
            exact absurd h2 (by decide)
        have heven : 2 ∣ q.num.natAbs := hsq_even q.num.natAbs (q.den * q.den) hnat
        rcases heven with ⟨k, hk⟩
        have hden_sq : q.den * q.den = 2 * (k * k) := by
          have h4 : 2 * (2 * (k * k)) = 2 * (q.den * q.den) := by
            rw [← hnat, hk]
            rw [mul_assoc 2 k (2 * k), mul_left_comm k 2 k, ← mul_assoc 2 k k]
          exact (Nat.eq_of_mul_eq_mul_left (by decide) h4).symm
        have hden_even : 2 ∣ q.den := hsq_even q.den (k * k) hden_sq
        have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ hden_even
        rw [q.reduced] at hgcd
        exact absurd (Nat.le_of_dvd (by decide) hgcd) (by decide)
    refine congrArg₂ QSqrt2.mk ?_ ?_
    · change a * (a / (a * a - 2 * b * b)) + 2 * b * (-b / (a * a - 2 * b * b)) = 1
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, ← add_mul,
        mul_neg, ← sub_eq_add_neg, mul_inv_cancel₀ hd]
    · change a * (-b / (a * a - 2 * b * b)) + b * (a / (a * a - 2 * b * b)) = 0
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, ← add_mul,
        mul_neg, mul_comm b a, neg_add_cancel, zero_mul]
  nnqsmul := _
  qsmul := _

/-- Galois conjugation a + b sqrt(2) |-> a - b sqrt(2) on Q(sqrt(2)). -/
def conjQSqrt2 (u : QSqrt2) : QSqrt2 :=
  ⟨u.re, -u.im⟩

/-- Induced group automorphism of U3(Q(sqrt(2))) by Galois conjugation. -/
def conjU3 (g : U3 QSqrt2) : U3 QSqrt2 :=
  ⟨conjQSqrt2 g.x, conjQSqrt2 g.y, conjQSqrt2 g.z⟩

/-- Augmentation filtration G_j = {f : Nat -> K | forall n < j, f n = 0} on the completed
    abelian Malcev group (Nat -> K). -/
def InAbAugFil {K : Type*} [Field K] (j : ℕ) (f : ℕ → K) : Prop :=
  ∀ n : ℕ, n < j → f n = 0

/-- Left shift on (Nat -> K): preserves group law and all K-Malcev powers, but breaks G_1. -/
def shiftLeft {K : Type*} (f : ℕ → K) : ℕ → K :=
  fun n => f (n + 1)

/--
Main theorem for MO 314544:
1. Exact Exp-Log / BCH / Commutator / Malcev Power Structure on U3(K) (for any field K with 2 != 0):
   - logU3 o expU3 = id and expU3 o logU3 = id;
   - BCH formula: expU3(a) * expU3(b) = expU3(a + b + (1/2)[a, b]);
   - Group-Lie commutator identity: [expU3(a), expU3(b)]_grp = expU3([a, b]_Lie);
   - Malcev K-power laws: g^0 = 1, g^1 = g, g^{c+d} = g^c * g^d, (g^c)^d = g^{c*d}.
2. Exact Malcev Morphism Characterization on U3(K) (for any field K with 2 != 0):
   - IsMalcevHom phi <-> IsLieHom (logU3 o phi o expU3),
   - and every Malcev morphism preserves the augmentation filtration InAugFil2.
3. Non-Fullness of the Grouplike Functor into (Filtered) Groups:
   - conjU3 on U3(Q(sqrt(2))) is a group automorphism preserving InAugFil2, yet ¬ IsMalcevHom conjU3.
4. Necessity of the Augmentation Filtration beyond Malcev Powers:
   - shiftLeft on (Nat -> K) preserves addition and all K-scalar (Malcev) powers, yet there exists
     f in InAbAugFil 1 with shiftLeft f not in InAbAugFil 1.
-/
theorem main :
    (∀ {K : Type} [Field K], (2 : K) ≠ 0 →
      (∀ a : Heis3 K, logU3 (expU3 a) = a) ∧
      (∀ g : U3 K, expU3 (logU3 g) = g) ∧
      (∀ a b : Heis3 K,
        expU3 a * expU3 b = expU3 (heisAdd (heisAdd a b) (heisSmul (2 : K)⁻¹ (heisBr a b)))) ∧
      (∀ a b : Heis3 K,
        expU3 a * expU3 b * (expU3 a)⁻¹ * (expU3 b)⁻¹ = expU3 (heisBr a b)) ∧
      (∀ g : U3 K, malcevPow g 0 = 1 ∧ malcevPow g 1 = g) ∧
      (∀ (g : U3 K) (c d : K),
        malcevPow g (c + d) = malcevPow g c * malcevPow g d ∧
        malcevPow (malcevPow g c) d = malcevPow g (c * d))) ∧
    (∀ {K : Type} [Field K], (2 : K) ≠ 0 →
      ∀ φ : U3 K → U3 K,
        (IsMalcevHom φ ↔ IsLieHom (fun a => logU3 (φ (expU3 a)))) ∧
        (IsMalcevHom φ → ∀ g : U3 K, InAugFil2 g → InAugFil2 (φ g))) ∧
    ((∀ g h : U3 QSqrt2, conjU3 (g * h) = conjU3 g * conjU3 h) ∧
      (∀ g : U3 QSqrt2, conjU3 (conjU3 g) = g) ∧
      (∀ g : U3 QSqrt2, InAugFil2 g → InAugFil2 (conjU3 g)) ∧
      ¬ IsMalcevHom conjU3) ∧
    (∀ {K : Type} [Field K],
      (∀ f g : ℕ → K, shiftLeft (fun n => f n + g n) = fun n => shiftLeft f n + shiftLeft g n) ∧
      (∀ (c : K) (f : ℕ → K), shiftLeft (fun n => c * f n) = fun n => c * shiftLeft f n) ∧
      ∃ f : ℕ → K, InAbAugFil 1 f ∧ ¬ InAbAugFil 1 (shiftLeft f)) := by
  sorry

end OMA.S_mo_314544
