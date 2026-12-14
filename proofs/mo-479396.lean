import OMAStatements.S_mo_479396

namespace OMA.S_mo_479396.Proof

open OMA.S_mo_479396

/-! ## Section 1: Basic Abelian Group, Homomorphism, and Arithmetic Lemmas -/

private theorem abHom_ext {A B : AbGrp} {f g : AbHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private theorem commaHom_ext {p : Nat} {F : RatFunctor p} {X Y : CommaObj p F}
    {f g : CommaHom p F X Y}
    (h1 : f.locMap = g.locMap) (h2 : f.invMap = g.invMap) : f = g := by
  cases f; cases g; cases h1; cases h2; rfl

private theorem ab_add_right_neg (A : AbGrp) (a : A.carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_add_left_cancel (A : AbGrp) {a b c : A.carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_add_right_cancel (A : AbGrp) {a b c : A.carrier}
    (h : A.add a c = A.add b c) : a = b := by
  rw [A.add_comm a c, A.add_comm b c] at h
  exact ab_add_left_cancel A h

private theorem ab_neg_unique (A : AbGrp) {a b : A.carrier}
    (h : A.add b a = A.zero) : b = A.neg a := by
  apply ab_add_right_cancel A (c := a)
  rw [h, A.add_left_neg]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero :=
  (ab_neg_unique A (A.zero_add A.zero)).symm

private theorem ab_neg_neg (A : AbGrp) (a : A.carrier) : A.neg (A.neg a) = a :=
  (ab_neg_unique A (ab_add_right_neg A a)).symm

private theorem ab_neg_add (A : AbGrp) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_neg_unique A
  calc A.add (A.add (A.neg a) (A.neg b)) (A.add a b)
      = A.add (A.neg a) (A.add (A.neg b) (A.add b a)) := by
        rw [A.add_assoc, A.add_comm a b]
    _ = A.add (A.neg a) (A.add (A.add (A.neg b) b) a) := by
        rw [← A.add_assoc (A.neg b) b a]
    _ = A.add (A.neg a) a := by rw [A.add_left_neg, A.zero_add]
    _ = A.zero := A.add_left_neg a

private theorem ab_sub_eq_zero (A : AbGrp) {a b : A.carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun x => A.add x b) h
  rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
  exact h1

private theorem abHom_map_zero {A B : AbGrp} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  apply ab_add_left_cancel B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, B.add_zero]

private theorem abHom_map_neg {A B : AbGrp} (f : AbHom A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply ab_neg_unique B
  rw [← f.map_add, A.add_left_neg, abHom_map_zero]

private theorem abHom_comp_assoc {A B C D : AbGrp}
    (h : AbHom C D) (g : AbHom B C) (f : AbHom A B) :
    AbHom.comp (AbHom.comp h g) f = AbHom.comp h (AbHom.comp g f) := rfl

private theorem abHom_id_comp {A B : AbGrp} (f : AbHom A B) :
    AbHom.comp (AbHom.id B) f = f := rfl

private theorem abHom_comp_id {A B : AbGrp} (f : AbHom A B) :
    AbHom.comp f (AbHom.id A) = f := rfl

private theorem nsmul_zero_elem (A : AbGrp) (n : Nat) : nsmul A n A.zero = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nsmul, ih, A.zero_add]

private theorem nsmul_one (A : AbGrp) (x : A.carrier) : nsmul A 1 x = x := by
  simp only [nsmul, A.zero_add]

private theorem nsmul_add_nat (A : AbGrp) (m n : Nat) (x : A.carrier) :
    nsmul A (m + n) x = A.add (nsmul A m x) (nsmul A n x) := by
  induction n with
  | zero => simp only [Nat.add_zero, nsmul, A.add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [nsmul, ih, A.add_assoc]

private theorem nsmul_mul_nat (A : AbGrp) (m n : Nat) (x : A.carrier) :
    nsmul A (m * n) x = nsmul A n (nsmul A m x) := by
  induction n with
  | zero => simp only [Nat.mul_zero, nsmul]
  | succ n ih =>
    rw [Nat.mul_succ, nsmul_add_nat, ih]
    rfl

private theorem nsmul_mul_comm (A : AbGrp) (m n : Nat) (x : A.carrier) :
    nsmul A m (nsmul A n x) = nsmul A n (nsmul A m x) := by
  rw [← nsmul_mul_nat, ← nsmul_mul_nat, Nat.mul_comm]

private theorem nsmul_add_elem (A : AbGrp) (n : Nat) (x y : A.carrier) :
    nsmul A n (A.add x y) = A.add (nsmul A n x) (nsmul A n y) := by
  induction n with
  | zero => simp only [nsmul, A.zero_add]
  | succ n ih =>
    simp only [nsmul, ih]
    calc A.add (A.add (nsmul A n x) (nsmul A n y)) (A.add x y)
        = A.add (nsmul A n x) (A.add (nsmul A n y) (A.add x y)) := A.add_assoc _ _ _
      _ = A.add (nsmul A n x) (A.add x (A.add (nsmul A n y) y)) := by
          rw [← A.add_assoc (nsmul A n y) x y, A.add_comm (nsmul A n y) x, A.add_assoc]
      _ = A.add (A.add (nsmul A n x) x) (A.add (nsmul A n y) y) := (A.add_assoc _ _ _).symm

private theorem nsmul_neg (A : AbGrp) (n : Nat) (x : A.carrier) :
    nsmul A n (A.neg x) = A.neg (nsmul A n x) := by
  induction n with
  | zero => simp only [nsmul, ab_neg_zero]
  | succ n ih => simp only [nsmul, ih, ab_neg_add]

private theorem abHom_map_nsmul {A B : AbGrp} (f : AbHom A B) (n : Nat) (x : A.carrier) :
    f.toFun (nsmul A n x) = nsmul B n (f.toFun x) := by
  induction n with
  | zero => exact abHom_map_zero f
  | succ n ih => simp only [nsmul, f.map_add, ih]

private theorem zsmul_zero_elem (A : AbGrp) (k : Int) : zsmul A k A.zero = A.zero := by
  cases k with
  | ofNat n => exact nsmul_zero_elem A n
  | negSucc n => simp only [zsmul, nsmul_zero_elem, ab_neg_zero]

private theorem zsmul_one (A : AbGrp) (x : A.carrier) : zsmul A 1 x = x :=
  nsmul_one A x

private theorem zsmul_neg_int (A : AbGrp) (k : Int) (x : A.carrier) :
    zsmul A (-k) x = A.neg (zsmul A k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact (ab_neg_zero A).symm
    | succ n => rfl
  | negSucc n =>
    change nsmul A (n + 1) x = A.neg (A.neg (nsmul A (n + 1) x))
    exact (ab_neg_neg A _).symm

private theorem zsmul_add_elem (A : AbGrp) (k : Int) (x y : A.carrier) :
    zsmul A k (A.add x y) = A.add (zsmul A k x) (zsmul A k y) := by
  cases k with
  | ofNat n => exact nsmul_add_elem A n x y
  | negSucc n => simp only [zsmul, nsmul_add_elem, ab_neg_add]

private theorem zsmul_add_int (A : AbGrp) (k l : Int) (x : A.carrier) :
    zsmul A (k + l) x = A.add (zsmul A k x) (zsmul A l x) := by
  have sub_nat : ∀ m n : Nat,
      zsmul A ((m : Int) - (n : Int)) x = A.add (nsmul A m x) (A.neg (nsmul A n x)) := by
    intro m n
    by_cases h : n ≤ m
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      have hsub : (m : Int) - (n : Int) = Int.ofNat d := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [hsub]
      change nsmul A d x = A.add (nsmul A m x) (A.neg (nsmul A n x))
      rw [hd, nsmul_add_nat, A.add_comm (nsmul A n x) (nsmul A d x), A.add_assoc,
        ab_add_right_neg, A.add_zero]
    · have hlt : m < n := Nat.lt_of_not_ge h
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have hsub : (m : Int) - (n : Int) = Int.negSucc d := by
        rw [Int.negSucc_eq]; omega
      rw [hsub]
      change A.neg (nsmul A (d + 1) x) = A.add (nsmul A m x) (A.neg (nsmul A n x))
      have hd' : n = m + (d + 1) := by omega
      rw [hd', nsmul_add_nat A m (d + 1) x, ab_neg_add, ← A.add_assoc, ab_add_right_neg, A.zero_add]
  cases k with
  | ofNat m =>
    cases l with
    | ofNat n => exact nsmul_add_nat A m n x
    | negSucc n =>
      have h1 : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h1]
      exact sub_nat m (n + 1)
  | negSucc m =>
    cases l with
    | ofNat n =>
      have h1 : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h1, sub_nat n (m + 1), A.add_comm]
      rfl
    | negSucc n =>
      have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [h1]
      change A.neg (nsmul A (m + n + 2) x) =
        A.add (A.neg (nsmul A (m + 1) x)) (A.neg (nsmul A (n + 1) x))
      have h2 : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [h2, nsmul_add_nat, ab_neg_add]

private theorem zsmul_mul_int (A : AbGrp) (k l : Int) (x : A.carrier) :
    zsmul A (k * l) x = zsmul A l (zsmul A k x) := by
  cases k with
  | ofNat m =>
    cases l with
    | ofNat n => exact nsmul_mul_nat A m n x
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.negSucc_eq, Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.mul_neg]
      rw [h1, zsmul_neg_int]
      change A.neg (nsmul A (m * (n + 1)) x) = A.neg (nsmul A (n + 1) (nsmul A m x))
      rw [nsmul_mul_nat]
  | negSucc m =>
    cases l with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.negSucc_eq, Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.neg_mul]
      rw [h1, zsmul_neg_int]
      change A.neg (nsmul A ((m + 1) * n) x) = nsmul A n (A.neg (nsmul A (m + 1) x))
      rw [nsmul_neg, nsmul_mul_nat]
    | negSucc n =>
      have h1 : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_add, Int.natCast_one]
      rw [h1]
      change nsmul A ((m + 1) * (n + 1)) x = A.neg (nsmul A (n + 1) (A.neg (nsmul A (m + 1) x)))
      rw [nsmul_neg, ab_neg_neg, nsmul_mul_nat]

private theorem abHom_map_zsmul {A B : AbGrp} (f : AbHom A B) (k : Int) (x : A.carrier) :
    f.toFun (zsmul A k x) = zsmul B k (f.toFun x) := by
  cases k with
  | ofNat n => exact abHom_map_nsmul f n x
  | negSucc n => simp only [zsmul, abHom_map_neg, abHom_map_nsmul]

private theorem zsmul_intAbGrp (k x : Int) : zsmul intAbGrp k x = k * x := by
  have hnat : ∀ n : Nat, nsmul intAbGrp n x = (n : Int) * x := by
    intro n
    induction n with
    | zero => simp [nsmul, intAbGrp]
    | succ n ih =>
      change Int.add (nsmul intAbGrp n x) x = ((n + 1 : Nat) : Int) * x
      rw [ih, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      rfl
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast]
    exact hnat n
  | negSucc n =>
    change Int.neg (nsmul intAbGrp (n + 1) x) = Int.negSucc n * x
    rw [hnat (n + 1), Int.negSucc_eq, Int.neg_mul]
    rfl

private theorem nsmul_zModP_inj {p : Nat} (N : ZModP p) {s : Nat} (hs : 1 ≤ s)
    (hg : Nat.gcd s p = 1) {x y : N.carrier}
    (h : nsmul N.toAbGrp s x = nsmul N.toAbGrp s y) : x = y := by
  have h1 := congrArg (N.divCoprime s hs hg) h
  rw [N.divCoprime_nsmul, N.divCoprime_nsmul] at h1
  exact h1

private theorem nsmul_zInvP_inj {p : Nat} (M : ZInvP p) {x y : M.carrier}
    (h : nsmul M.toAbGrp p x = nsmul M.toAbGrp p y) : x = y := by
  have h1 := congrArg M.divP h
  rw [M.divP_nsmul, M.divP_nsmul] at h1
  exact h1

private theorem nsmul_zInvP_pow_inj {p : Nat} (M : ZInvP p) (k : Nat) {x y : M.carrier}
    (h : nsmul M.toAbGrp (p ^ k) x = nsmul M.toAbGrp (p ^ k) y) : x = y := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, nsmul_one] at h
    exact h
  | succ k ih =>
    rw [Nat.pow_succ, nsmul_mul_nat, nsmul_mul_nat] at h
    exact ih (nsmul_zInvP_inj M h)

private theorem nsmul_qMod_inj (V : QMod) {d : Nat} (hd : 1 ≤ d) {x y : V.carrier}
    (h : nsmul V.toAbGrp d x = nsmul V.toAbGrp d y) : x = y := by
  have h1 := congrArg (V.divPos d hd) h
  rw [V.divPos_nsmul, V.divPos_nsmul] at h1
  exact h1

private def divPPow {p : Nat} (M : ZInvP p) : Nat → M.carrier → M.carrier
  | 0, x => x
  | k + 1, x => M.divP (divPPow M k x)

private theorem nsmul_divPPow {p : Nat} (M : ZInvP p) (k : Nat) (x : M.carrier) :
    nsmul M.toAbGrp (p ^ k) (divPPow M k x) = x := by
  induction k with
  | zero => simp only [Nat.pow_zero, divPPow, nsmul_one]
  | succ k ih =>
    rw [Nat.pow_succ, nsmul_mul_nat, nsmul_mul_comm]
    change nsmul M.toAbGrp (p ^ k) (nsmul M.toAbGrp p (M.divP (divPPow M k x))) = x
    rw [M.nsmul_divP, ih]

private theorem divPPow_nsmul {p : Nat} (M : ZInvP p) (k : Nat) (x : M.carrier) :
    divPPow M k (nsmul M.toAbGrp (p ^ k) x) = x := by
  apply nsmul_zInvP_pow_inj M k
  rw [nsmul_divPPow]

/-! ### Prime and Bézout Arithmetic Helpers -/

private theorem prime_not_dvd_of_gcd_one {p s : Nat} (hp : IsPrime p) (h : Nat.gcd s p = 1) :
    ¬ (p ∣ s) := by
  intro hd
  have h1 : p ∣ Nat.gcd s p := Nat.dvd_gcd hd (Nat.dvd_refl p)
  rw [h] at h1
  have h2 := Nat.le_of_dvd (by omega) h1
  have := hp.1
  omega

private theorem gcd_one_of_prime_not_dvd {p s : Nat} (hp : IsPrime p) (h : ¬ p ∣ s) :
    Nat.gcd s p = 1 := by
  have hd : Nat.gcd s p ∣ p := Nat.gcd_dvd_right s p
  obtain ⟨q, hq⟩ := hd
  have hmul : p ∣ Nat.gcd s p * q := ⟨1, by rw [Nat.mul_one]; exact hq.symm⟩
  cases hp.2 (Nat.gcd s p) q hmul with
  | inl hgp =>
    exfalso
    exact h (Nat.dvd_trans hgp (Nat.gcd_dvd_left s p))
  | inr hqp =>
    obtain ⟨r, hr⟩ := hqp
    have hpos : 0 < p := by have := hp.1; omega
    have hmul1 : p * 1 = p * (Nat.gcd s p * r) := by
      calc p * 1 = p := Nat.mul_one p
        _ = Nat.gcd s p * (p * r) := by rw [← hr]; exact hq
        _ = p * (Nat.gcd s p * r) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (Nat.gcd s p) p, Nat.mul_assoc]
    have hgr : Nat.gcd s p * r = 1 := (Nat.mul_left_cancel hpos hmul1).symm
    exact Nat.eq_one_of_mul_eq_one_right hgr

private theorem gcd_mul_prime {p a b : Nat} (hp : IsPrime p)
    (ha : Nat.gcd a p = 1) (hb : Nat.gcd b p = 1) : Nat.gcd (a * b) p = 1 := by
  apply gcd_one_of_prime_not_dvd hp
  intro hd
  cases hp.2 a b hd with
  | inl h1 => exact prime_not_dvd_of_gcd_one hp ha h1
  | inr h2 => exact prime_not_dvd_of_gcd_one hp hb h2

private theorem gcd_pow_coprime {p s : Nat} (hs : Nat.gcd s p = 1) (k : Nat) :
    Nat.gcd s (p ^ k) = 1 := by
  induction k with
  | zero => simp [Nat.pow_zero]
  | succ k ih =>
    rw [Nat.pow_succ]
    have hcop : Nat.Coprime s (p ^ k) := ih
    have hcop2 : Nat.Coprime s p := hs
    exact Nat.Coprime.mul_right hcop hcop2

private theorem bezout_aux : ∀ (n a b : Nat), a + b ≤ n →
    ∃ u v : Int, u * (a : Int) + v * (b : Int) = (Nat.gcd a b : Int) := by
  intro n
  induction n with
  | zero =>
    intro a b h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    exact ⟨0, 0, by simp⟩
  | succ n ih =>
    intro a b h
    by_cases ha : a = 0
    · subst ha
      refine ⟨0, 1, ?_⟩
      simp
    · by_cases hb : b = 0
      · subst hb
        refine ⟨1, 0, ?_⟩
        simp
      · by_cases hle : a ≤ b
        · obtain ⟨u, v, huv⟩ := ih a (b - a) (by omega)
          have h1 : b = (b - a) + a := by omega
          have hgcd : Nat.gcd a b = Nat.gcd a (b - a) := by
            calc Nat.gcd a b = Nat.gcd a ((b - a) + a) := congrArg (Nat.gcd a) h1
              _ = Nat.gcd a (b - a) := Nat.gcd_add_self_right a (b - a)
          refine ⟨u - v, v, ?_⟩
          rw [hgcd, ← huv]
          have hba : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := by omega
          rw [hba, Int.sub_mul, Int.mul_sub]
          omega
        · obtain ⟨u, v, huv⟩ := ih (a - b) b (by omega)
          have h1 : a = (a - b) + b := by omega
          have hgcd : Nat.gcd a b = Nat.gcd (a - b) b := by
            calc Nat.gcd a b = Nat.gcd ((a - b) + b) b := congrArg (fun t => Nat.gcd t b) h1
              _ = Nat.gcd b ((a - b) + b) := Nat.gcd_comm _ _
              _ = Nat.gcd b (a - b) := Nat.gcd_add_self_right b (a - b)
              _ = Nat.gcd (a - b) b := Nat.gcd_comm _ _
          refine ⟨u, v - u, ?_⟩
          rw [hgcd, ← huv]
          have hab : ((a - b : Nat) : Int) = (a : Int) - (b : Int) := by omega
          rw [hab, Int.sub_mul, Int.mul_sub]
          omega

private theorem bezout_coprime {a b : Nat} (h : Nat.gcd a b = 1) :
    ∃ u v : Int, u * (a : Int) + v * (b : Int) = 1 := by
  obtain ⟨u, v, huv⟩ := bezout_aux (a + b) a b (Nat.le_refl _)
  rw [h] at huv
  exact ⟨u, v, huv⟩

private theorem factor_prime_pow_aux (p : Nat) (hp : IsPrime p) :
    ∀ (n d : Nat), d ≤ n → 1 ≤ d →
      ∃ r t : Nat, 1 ≤ t ∧ Nat.gcd t p = 1 ∧ d = p ^ r * t := by
  intro n
  induction n with
  | zero => intro d h1 h2; omega
  | succ n ih =>
    intro d hle hd
    by_cases hdvd : p ∣ d
    · obtain ⟨q, hq⟩ := hdvd
      have hqpos : 1 ≤ q := by
        cases q with
        | zero => simp at hq; omega
        | succ _ => omega
      have hqlt : q ≤ n := by
        have hp2 := hp.1
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
        omega
      obtain ⟨r, t, ht1, htg, hqt⟩ := ih q hqlt hqpos
      refine ⟨r + 1, t, ht1, htg, ?_⟩
      rw [hq, hqt, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm p (p ^ r), Nat.mul_assoc]
    · exact ⟨0, d, hd, gcd_one_of_prime_not_dvd hp hdvd, by simp⟩

private theorem factor_prime_pow {p d : Nat} (hp : IsPrime p) (hd : 1 ≤ d) :
    ∃ r t : Nat, 1 ≤ t ∧ Nat.gcd t p = 1 ∧ d = p ^ r * t :=
  factor_prime_pow_aux p hp d d (Nat.le_refl d) hd

/-! ## Section 2: Part 1 — Non-Conservativity of `Mod(ℤ) → Mod(𝔽_p) × Mod(ℤ[p⁻¹])` -/

private theorem nsmul_finModAbGrp (m : Nat) (hm : 1 ≤ m) (k : Nat) (x : Fin m) :
    (nsmul (finModAbGrp m hm) k x).val = (k * x.val) % m := by
  induction k with
  | zero => simp [nsmul, finModAbGrp]
  | succ k ih =>
    change ((nsmul (finModAbGrp m hm) k x).val + x.val) % m = ((k + 1) * x.val) % m
    rw [ih, Nat.add_mod ((k * x.val) % m) x.val m, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul]

private theorem finMod_torsion (m : Nat) (hm : 1 ≤ m) (x : (finModAbGrp m hm).carrier) :
    nsmul (finModAbGrp m hm) m x = (finModAbGrp m hm).zero := by
  apply Fin.ext
  have h := nsmul_finModAbGrp m hm m x
  rw [Nat.mul_mod_right] at h
  exact h

private theorem part1_non_conservative
    (p n : Nat) (hp : IsPrime p) (hn : 2 ≤ n)
    (hp1 : 1 ≤ p) (hpn : 1 ≤ p ^ n) (hdvd : p ∣ p ^ n) :
    let π := powModProj p n hp1 hpn hdvd
    ¬ IsAbIso π ∧
    (∀ (B₁ B₂ : AbGrp) (η₁ : AbHom (finModAbGrp (p ^ n) hpn) B₁)
        (η₂ : AbHom (finModAbGrp p hp1) B₂),
      IsTensorFp p (finModAbGrp (p ^ n) hpn) B₁ η₁ →
      IsTensorFp p (finModAbGrp p hp1) B₂ η₂ →
      ∃ f : AbHom B₁ B₂, AbHom.comp f η₁ = AbHom.comp η₂ π ∧ IsAbIso f) ∧
    (∀ (M₁ M₂ : ZInvP p) (ι₁ : AbHom (finModAbGrp (p ^ n) hpn) M₁.toAbGrp)
        (ι₂ : AbHom (finModAbGrp p hp1) M₂.toAbGrp),
      IsLocInvP p (finModAbGrp (p ^ n) hpn) M₁ ι₁ →
      IsLocInvP p (finModAbGrp p hp1) M₂ ι₂ →
      ∃ g : AbHom M₁.toAbGrp M₂.toAbGrp, AbHom.comp g ι₁ = AbHom.comp ι₂ π ∧ IsAbIso g) := by
  intro π
  have hp2 : 2 ≤ p := hp.1
  have hlt : p < p ^ n := by
    have h2 : p ^ 2 ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
    have h1 : p < p * p := by
      have : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      simpa using this
    rw [Nat.pow_two] at h2
    omega
  refine ⟨?_, ?_, ?_⟩
  · -- π is not an isomorphism: p ∈ Fin (p^n) is nonzero in ker(π)
    rintro ⟨g, hgf, _⟩
    let x : Fin (p ^ n) := ⟨p, hlt⟩
    have hπx : π.toFun x = (finModAbGrp p hp1).zero := by
      apply Fin.ext
      exact Nat.mod_self p
    have hgx : g.toFun (π.toFun x) = x := congrArg (fun h => h.toFun x) hgf
    rw [hπx, abHom_map_zero] at hgx
    have hval : (0 : Nat) = p := congrArg Fin.val hgx
    omega
  · -- Base change to 𝔽_p makes π an isomorphism
    intro B₁ B₂ η₁ η₂ hB₁ hB₂
    have hπ_univ : IsTensorFp p (finModAbGrp (p ^ n) hpn) (finModAbGrp p hp1) π := by
      refine ⟨finMod_torsion p hp1, ?_⟩
      intro C hC g
      have h1lt : 1 < p ^ n := by omega
      let c1 : C.carrier := g.toFun ⟨1, h1lt⟩
      have hrem : ∀ k : Nat, nsmul C k c1 = nsmul C (k % p) c1 := by
        intro k
        have hdm := (Nat.div_add_mod k p).symm
        calc nsmul C k c1 = nsmul C (p * (k / p) + k % p) c1 := congrArg (fun t => nsmul C t c1) hdm
          _ = C.add (nsmul C (p * (k / p)) c1) (nsmul C (k % p) c1) := nsmul_add_nat C _ _ c1
          _ = C.add (nsmul C (k / p) (nsmul C p c1)) (nsmul C (k % p) c1) := by rw [nsmul_mul_nat]
          _ = nsmul C (k % p) c1 := by rw [hC c1, nsmul_zero_elem, C.zero_add]
      have hmod : ∀ a b : Nat, a % p = b % p → nsmul C a c1 = nsmul C b c1 := by
        intro a b hab
        rw [hrem a, hrem b, hab]
      let h : AbHom (finModAbGrp p hp1) C := {
        toFun := fun a => nsmul C a.val c1
        map_add := fun a b => by
          change nsmul C ((a.val + b.val) % p) c1 = C.add (nsmul C a.val c1) (nsmul C b.val c1)
          rw [← nsmul_add_nat]
          exact hmod ((a.val + b.val) % p) (a.val + b.val) (Nat.mod_mod _ _)
      }
      have hcomp : AbHom.comp h π = g := by
        apply abHom_ext
        intro x
        change nsmul C (x.val % p) c1 = g.toFun x
        rw [← hmod x.val (x.val % p) (Nat.mod_mod _ _).symm]
        have hx : x = nsmul (finModAbGrp (p ^ n) hpn) x.val ⟨1, h1lt⟩ := by
          apply Fin.ext
          have := nsmul_finModAbGrp (p ^ n) hpn x.val ⟨1, h1lt⟩
          rw [Nat.mul_one, Nat.mod_eq_of_lt x.isLt] at this
          exact this.symm
        calc nsmul C x.val (g.toFun ⟨1, h1lt⟩)
            = g.toFun (nsmul (finModAbGrp (p ^ n) hpn) x.val ⟨1, h1lt⟩) := (abHom_map_nsmul g _ _).symm
          _ = g.toFun x := congrArg g.toFun hx.symm
      refine ⟨h, hcomp, ?_⟩
      intro h' hh'
      apply abHom_ext
      intro y
      have hy : y = π.toFun ⟨y.val, Nat.lt_trans y.isLt hlt⟩ := by
        apply Fin.ext
        exact (Nat.mod_eq_of_lt y.isLt).symm
      rw [hy]
      have h1 := congrArg (fun f => f.toFun ⟨y.val, Nat.lt_trans y.isLt hlt⟩) hh'
      have h2 := congrArg (fun f => f.toFun ⟨y.val, Nat.lt_trans y.isLt hlt⟩) hcomp
      exact Eq.trans h1 h2.symm
    obtain ⟨f, hf, _⟩ := hB₁.2 B₂ hB₂.1 (AbHom.comp η₂ π)
    obtain ⟨k₁, hk₁, _⟩ := hπ_univ.2 B₁ hB₁.1 η₁
    obtain ⟨f', hf', _⟩ := hB₂.2 B₁ hB₁.1 k₁
    refine ⟨f, hf, ⟨f', ?_, ?_⟩⟩
    · have h1 : AbHom.comp (AbHom.comp f' f) η₁ = η₁ := by
        rw [abHom_comp_assoc, hf, ← abHom_comp_assoc, hf', hk₁]
      obtain ⟨u, _, hu⟩ := hB₁.2 B₁ hB₁.1 η₁
      exact Eq.trans (hu _ h1) (hu _ rfl).symm
    · have h1 : AbHom.comp (AbHom.comp f f') η₂ = η₂ := by
        have hcomp_π : AbHom.comp (AbHom.comp (AbHom.comp f f') η₂) π = AbHom.comp η₂ π := by
          calc AbHom.comp (AbHom.comp (AbHom.comp f f') η₂) π
              = AbHom.comp f (AbHom.comp (AbHom.comp f' η₂) π) := rfl
            _ = AbHom.comp f (AbHom.comp k₁ π) := by rw [hf']
            _ = AbHom.comp f η₁ := by rw [hk₁]
            _ = AbHom.comp η₂ π := hf
        obtain ⟨u, _, hu⟩ := hπ_univ.2 B₂ hB₂.1 (AbHom.comp η₂ π)
        exact Eq.trans (hu _ hcomp_π) (hu _ rfl).symm
      obtain ⟨u, _, hu⟩ := hB₂.2 B₂ hB₂.1 η₂
      exact Eq.trans (hu _ h1) (hu _ rfl).symm
  · -- Localization inverting p kills both ℤ/p^nℤ and ℤ/pℤ, making π an isomorphism
    intro M₁ M₂ ι₁ ι₂ hM₁ hM₂
    have kill_zInvP : ∀ (m k : Nat) (hm : 1 ≤ m), m = p ^ k → ∀ (M : ZInvP p)
        (g : AbHom (finModAbGrp m hm) M.toAbGrp),
        g = AbHom.zero (finModAbGrp m hm) M.toAbGrp := by
      intro m k hm hmk M g
      apply abHom_ext
      intro x
      apply nsmul_zInvP_pow_inj M k
      change nsmul M.toAbGrp (p ^ k) (g.toFun x) = nsmul M.toAbGrp (p ^ k) M.zero
      rw [← hmk, ← abHom_map_nsmul, finMod_torsion m hm x, abHom_map_zero, nsmul_zero_elem]
    have is_zero_loc : ∀ (m k : Nat) (hm : 1 ≤ m), m = p ^ k → ∀ (M : ZInvP p)
        (ι : AbHom (finModAbGrp m hm) M.toAbGrp),
        IsLocInvP p (finModAbGrp m hm) M ι →
        ∀ x : M.carrier, x = M.zero := by
      intro m k hm hmk M ι hM x
      have h2 : AbHom.comp (AbHom.zero M.toAbGrp M.toAbGrp) ι = ι := by
        rw [kill_zInvP m k hm hmk M (AbHom.comp (AbHom.zero M.toAbGrp M.toAbGrp) ι),
            kill_zInvP m k hm hmk M ι]
      obtain ⟨u, _, hu⟩ := hM M ι
      have heq : AbHom.id M.toAbGrp = AbHom.zero M.toAbGrp M.toAbGrp :=
        Eq.trans (hu _ rfl) (hu _ h2).symm
      exact congrArg (fun f => f.toFun x) heq
    have hM₁z := is_zero_loc (p ^ n) n hpn rfl M₁ ι₁ hM₁
    have hM₂z := is_zero_loc p 1 hp1 (Nat.pow_one p).symm M₂ ι₂ hM₂
    refine ⟨AbHom.zero M₁.toAbGrp M₂.toAbGrp, ?_, ⟨AbHom.zero M₂.toAbGrp M₁.toAbGrp, ?_, ?_⟩⟩
    · apply abHom_ext; intro x; exact (hM₂z _).symm
    · apply abHom_ext; intro x; exact (hM₁z x).symm
    · apply abHom_ext; intro x; exact (hM₂z x).symm

/-! ## Section 3: Generic Multiplicative Localization and Existence of Functors -/

private structure MultSub where
  mem : Nat → Prop
  one_mem : mem 1
  pos : ∀ s, mem s → 1 ≤ s
  mul_mem : ∀ a b, mem a → mem b → mem (a * b)

private def locRel (A : AbGrp) (S : MultSub)
    (x y : A.carrier × { s : Nat // S.mem s }) : Prop :=
  ∃ t : Nat, S.mem t ∧ nsmul A (t * y.2.val) x.1 = nsmul A (t * x.2.val) y.1

private theorem locRel_refl (A : AbGrp) (S : MultSub)
    (x : A.carrier × { s : Nat // S.mem s }) : locRel A S x x :=
  ⟨1, S.one_mem, rfl⟩

private theorem locRel_symm (A : AbGrp) (S : MultSub)
    {x y : A.carrier × { s : Nat // S.mem s }}
    (h : locRel A S x y) : locRel A S y x := by
  obtain ⟨t, ht, heq⟩ := h
  exact ⟨t, ht, heq.symm⟩

private theorem locRel_trans (A : AbGrp) (S : MultSub)
    {x y z : A.carrier × { s : Nat // S.mem s }}
    (h1 : locRel A S x y) (h2 : locRel A S y z) : locRel A S x z := by
  obtain ⟨t1, ht1, heq1⟩ := h1
  obtain ⟨t2, ht2, heq2⟩ := h2
  refine ⟨t1 * t2 * y.2.val, S.mul_mem _ _ (S.mul_mem _ _ ht1 ht2) y.2.2, ?_⟩
  have hA : t1 * t2 * y.2.val * z.2.val = (t1 * y.2.val) * (t2 * z.2.val) := by
    simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm t2 y.2.val]
  have hB : t1 * t2 * y.2.val * x.2.val = (t2 * y.2.val) * (t1 * x.2.val) := by
    rw [Nat.mul_comm t1 t2]; simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm t1 y.2.val]
  rw [hA, nsmul_mul_nat, heq1, ← nsmul_mul_nat, Nat.mul_comm (t1 * x.2.val),
    nsmul_mul_nat, heq2, ← nsmul_mul_nat, hB]

private def locSetoid (A : AbGrp) (S : MultSub) :
    Setoid (A.carrier × { s : Nat // S.mem s }) where
  r := locRel A S
  iseqv := ⟨locRel_refl A S, locRel_symm A S, locRel_trans A S⟩

private def locAddPair (A : AbGrp) (S : MultSub)
    (x y : A.carrier × { s : Nat // S.mem s }) : A.carrier × { s : Nat // S.mem s } :=
  (A.add (nsmul A y.2.val x.1) (nsmul A x.2.val y.1),
   ⟨x.2.val * y.2.val, S.mul_mem _ _ x.2.2 y.2.2⟩)

private def locNegPair (A : AbGrp) (S : MultSub)
    (x : A.carrier × { s : Nat // S.mem s }) : A.carrier × { s : Nat // S.mem s } :=
  (A.neg x.1, x.2)

private theorem nat_mul_rearr1 (tx ty x2 y1 y2 : Nat) :
    y1 * (tx * ty * (x2 * y2)) = (tx * x2) * (ty * y1 * y2) := by
  calc y1 * (tx * ty * (x2 * y2))
      = tx * (y1 * (ty * (x2 * y2))) := by rw [Nat.mul_assoc tx ty, Nat.mul_left_comm y1 tx]
    _ = tx * (x2 * (y1 * (ty * y2))) := by rw [Nat.mul_left_comm ty x2, Nat.mul_left_comm y1 x2]
    _ = tx * (x2 * (ty * (y1 * y2))) := by rw [Nat.mul_left_comm y1 ty]
    _ = (tx * x2) * (ty * y1 * y2) := by simp only [Nat.mul_assoc]

private theorem nat_mul_rearr2 (tx ty x1 y1 y2 : Nat) :
    y2 * (tx * ty * (x1 * y1)) = (tx * x1) * (ty * y1 * y2) := by
  calc y2 * (tx * ty * (x1 * y1))
      = tx * (y2 * (ty * (x1 * y1))) := by rw [Nat.mul_assoc tx ty, Nat.mul_left_comm y2 tx]
    _ = tx * (x1 * (y2 * (ty * y1))) := by rw [Nat.mul_left_comm ty x1, Nat.mul_left_comm y2 x1]
    _ = tx * (x1 * (ty * (y1 * y2))) := by rw [Nat.mul_left_comm y2 ty, Nat.mul_comm y2 y1]
    _ = (tx * x1) * (ty * y1 * y2) := by simp only [Nat.mul_assoc]

private theorem locAddPair_wd (A : AbGrp) (S : MultSub)
    {x₁ x₂ y₁ y₂ : A.carrier × { s : Nat // S.mem s }}
    (hx : locRel A S x₁ x₂) (hy : locRel A S y₁ y₂) :
    locRel A S (locAddPair A S x₁ y₁) (locAddPair A S x₂ y₂) := by
  obtain ⟨tx, htx, heqx⟩ := hx
  obtain ⟨ty, hty, heqy⟩ := hy
  refine ⟨tx * ty, S.mul_mem _ _ htx hty, ?_⟩
  simp only [locAddPair, nsmul_add_elem, ← nsmul_mul_nat]
  have hL : nsmul A (y₁.2.val * (tx * ty * (x₂.2.val * y₂.2.val))) x₁.1 =
      nsmul A (y₂.2.val * (tx * ty * (x₁.2.val * y₁.2.val))) x₂.1 := by
    rw [nat_mul_rearr1, nat_mul_rearr2, nsmul_mul_nat A (tx * x₂.2.val), nsmul_mul_nat A (tx * x₁.2.val), heqx]
  have hR : nsmul A (x₁.2.val * (tx * ty * (x₂.2.val * y₂.2.val))) y₁.1 =
      nsmul A (x₂.2.val * (tx * ty * (x₁.2.val * y₁.2.val))) y₂.1 := by
    have hr1 : x₁.2.val * (tx * ty * (x₂.2.val * y₂.2.val)) =
        (ty * y₂.2.val) * (tx * x₁.2.val * x₂.2.val) := by
      rw [Nat.mul_comm tx ty, Nat.mul_comm x₂.2.val y₂.2.val]
      exact nat_mul_rearr1 ty tx y₂.2.val x₁.2.val x₂.2.val
    have hr2 : x₂.2.val * (tx * ty * (x₁.2.val * y₁.2.val)) =
        (ty * y₁.2.val) * (tx * x₁.2.val * x₂.2.val) := by
      rw [Nat.mul_comm tx ty, Nat.mul_comm x₁.2.val y₁.2.val]
      exact nat_mul_rearr2 ty tx y₁.2.val x₁.2.val x₂.2.val
    rw [hr1, hr2, nsmul_mul_nat A (ty * y₂.2.val), nsmul_mul_nat A (ty * y₁.2.val), heqy]
  rw [hL, hR]

private theorem locNegPair_wd (A : AbGrp) (S : MultSub)
    {x₁ x₂ : A.carrier × { s : Nat // S.mem s }}
    (hx : locRel A S x₁ x₂) : locRel A S (locNegPair A S x₁) (locNegPair A S x₂) := by
  obtain ⟨t, ht, heq⟩ := hx
  refine ⟨t, ht, ?_⟩
  simp only [locNegPair, nsmul_neg, heq]

private def locAbGrp (A : AbGrp) (S : MultSub) : AbGrp where
  carrier := Quotient (locSetoid A S)
  zero := Quotient.mk (locSetoid A S) (A.zero, ⟨1, S.one_mem⟩)
  add := Quotient.lift₂ (fun x y => Quotient.mk (locSetoid A S) (locAddPair A S x y))
    (fun _ _ _ _ hx hy => Quotient.sound (locAddPair_wd A S hx hy))
  neg := Quotient.lift (fun x => Quotient.mk (locSetoid A S) (locNegPair A S x))
    (fun _ _ hx => Quotient.sound (locNegPair_wd A S hx))
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    refine ⟨1, S.one_mem, ?_⟩
    simp only [locAddPair, Nat.one_mul, nsmul_add_elem, ← nsmul_mul_nat, A.add_assoc]
    have h1 : y.2.val * z.2.val * (x.2.val * (y.2.val * z.2.val)) =
        y.2.val * z.2.val * (x.2.val * y.2.val * z.2.val) := by rw [Nat.mul_assoc x.2.val]
    have h2 : x.2.val * z.2.val * (x.2.val * (y.2.val * z.2.val)) =
        z.2.val * x.2.val * (x.2.val * y.2.val * z.2.val) := by
      rw [Nat.mul_comm x.2.val z.2.val, Nat.mul_assoc x.2.val]
    have h3 : x.2.val * y.2.val * (x.2.val * (y.2.val * z.2.val)) =
        y.2.val * x.2.val * (x.2.val * y.2.val * z.2.val) := by
      calc x.2.val * y.2.val * (x.2.val * (y.2.val * z.2.val))
          = y.2.val * x.2.val * (x.2.val * (y.2.val * z.2.val)) := by rw [Nat.mul_comm x.2.val y.2.val]
        _ = y.2.val * x.2.val * (x.2.val * y.2.val * z.2.val) := by rw [← Nat.mul_assoc x.2.val y.2.val z.2.val]
    rw [h1, h2, h3]
  zero_add := fun a => Quotient.inductionOn a fun x => by
    apply Quotient.sound
    refine ⟨1, S.one_mem, ?_⟩
    simp only [locAddPair, Nat.one_mul, nsmul_zero_elem, A.zero_add, nsmul_one]
  add_zero := fun a => Quotient.inductionOn a fun x => by
    apply Quotient.sound
    refine ⟨1, S.one_mem, ?_⟩
    simp only [locAddPair, Nat.one_mul, Nat.mul_one, nsmul_zero_elem, A.add_zero, nsmul_one]
  add_left_neg := fun a => Quotient.inductionOn a fun x => by
    apply Quotient.sound
    refine ⟨1, S.one_mem, ?_⟩
    simp only [locAddPair, locNegPair, Nat.one_mul, nsmul_neg, A.add_left_neg, nsmul_zero_elem]
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    refine ⟨1, S.one_mem, ?_⟩
    simp only [locAddPair, A.add_comm, Nat.mul_comm]

private theorem nsmul_locAbGrp (A : AbGrp) (S : MultSub) (k : Nat)
    (x : A.carrier × { s : Nat // S.mem s }) :
    nsmul (locAbGrp A S) k (Quotient.mk (locSetoid A S) x) =
      Quotient.mk (locSetoid A S) (nsmul A k x.1, x.2) := by
  induction k with
  | zero =>
    apply Quotient.sound
    refine ⟨1, S.one_mem, ?_⟩
    simp only [nsmul, Nat.one_mul, nsmul_zero_elem]
  | succ k ih =>
    change (locAbGrp A S).add (nsmul (locAbGrp A S) k (Quotient.mk (locSetoid A S) x))
      (Quotient.mk (locSetoid A S) x) = _
    rw [ih]
    apply Quotient.sound
    refine ⟨1, S.one_mem, ?_⟩
    simp only [locAddPair, Nat.one_mul, nsmul, nsmul_add_elem, ← nsmul_mul_nat]
    rw [Nat.mul_assoc]

private def locDiv (A : AbGrp) (S : MultSub) (s : Nat) (hs : S.mem s) :
    (locAbGrp A S).carrier → (locAbGrp A S).carrier :=
  Quotient.lift
    (fun x => Quotient.mk (locSetoid A S) (x.1, ⟨s * x.2.val, S.mul_mem _ _ hs x.2.2⟩))
    (fun x y hxy => by
      apply Quotient.sound
      obtain ⟨t, ht, heq⟩ := hxy
      refine ⟨t, ht, ?_⟩
      change nsmul A (t * (s * y.2.val)) x.1 = nsmul A (t * (s * x.2.val)) y.1
      have h1 : t * (s * y.2.val) = (t * y.2.val) * s := by
        rw [Nat.mul_left_comm t s y.2.val, Nat.mul_comm s]
      have h2 : t * (s * x.2.val) = (t * x.2.val) * s := by
        rw [Nat.mul_left_comm t s x.2.val, Nat.mul_comm s]
      rw [h1, h2, nsmul_mul_nat A (t * y.2.val) s, nsmul_mul_nat A (t * x.2.val) s, heq])

private theorem nsmul_locDiv (A : AbGrp) (S : MultSub) (s : Nat) (hs : S.mem s)
    (q : (locAbGrp A S).carrier) :
    nsmul (locAbGrp A S) s (locDiv A S s hs q) = q := by
  refine Quotient.inductionOn q fun x => ?_
  change nsmul (locAbGrp A S) s (Quotient.mk (locSetoid A S) (x.1, ⟨s * x.2.val, _⟩)) = _
  rw [nsmul_locAbGrp]
  apply Quotient.sound
  refine ⟨1, S.one_mem, ?_⟩
  simp only [Nat.one_mul, ← nsmul_mul_nat]

private theorem locDiv_nsmul (A : AbGrp) (S : MultSub) (s : Nat) (hs : S.mem s)
    (q : (locAbGrp A S).carrier) :
    locDiv A S s hs (nsmul (locAbGrp A S) s q) = q := by
  refine Quotient.inductionOn q fun x => ?_
  rw [nsmul_locAbGrp]
  apply Quotient.sound
  refine ⟨1, S.one_mem, ?_⟩
  simp only [Nat.one_mul, ← nsmul_mul_nat]

private def locUnit (A : AbGrp) (S : MultSub) : AbHom A (locAbGrp A S) where
  toFun a := Quotient.mk (locSetoid A S) (a, ⟨1, S.one_mem⟩)
  map_add a b := by
    apply Quotient.sound
    refine ⟨1, S.one_mem, ?_⟩
    simp only [locAddPair, Nat.one_mul, nsmul_one]

private def locExtend (A B : AbGrp) (S : MultSub)
    (divB : ∀ s, S.mem s → B.carrier → B.carrier)
    (h1 : ∀ s hs x, nsmul B s (divB s hs x) = x)
    (h2 : ∀ s hs x, divB s hs (nsmul B s x) = x)
    (g : AbHom A B) : AbHom (locAbGrp A S) B :=
  have inj : ∀ s (hs : S.mem s) {x y : B.carrier}, nsmul B s x = nsmul B s y → x = y := by
    intro s hs x y heq
    have := congrArg (divB s hs) heq
    rw [h2, h2] at this
    exact this
  have div_mul : ∀ s₁ s₂ (hs₁ : S.mem s₁) (hs₂ : S.mem s₂) x,
      divB (s₁ * s₂) (S.mul_mem _ _ hs₁ hs₂) x = divB s₂ hs₂ (divB s₁ hs₁ x) := by
    intro s₁ s₂ hs₁ hs₂ x
    apply inj (s₁ * s₂) (S.mul_mem _ _ hs₁ hs₂)
    rw [h1, nsmul_mul_nat, nsmul_mul_comm, h1, h1]
  have div_add : ∀ s (hs : S.mem s) x y,
      divB s hs (B.add x y) = B.add (divB s hs x) (divB s hs y) := by
    intro s hs x y
    apply inj s hs
    rw [h1, nsmul_add_elem, h1, h1]
  { toFun := Quotient.lift (fun x => divB x.2.val x.2.2 (g.toFun x.1)) (fun x y hxy => by
      obtain ⟨t, ht, heq⟩ := hxy
      apply inj (t * x.2.val * y.2.val) (S.mul_mem _ _ (S.mul_mem _ _ ht x.2.2) y.2.2)
      have hL : nsmul B (t * x.2.val * y.2.val) (divB x.2.val x.2.2 (g.toFun x.1)) =
          nsmul B (t * y.2.val) (g.toFun x.1) := by
        have hm : t * x.2.val * y.2.val = x.2.val * (t * y.2.val) := by
          rw [Nat.mul_comm t x.2.val, Nat.mul_assoc]
        rw [hm, nsmul_mul_nat, h1]
      have hR : nsmul B (t * x.2.val * y.2.val) (divB y.2.val y.2.2 (g.toFun y.1)) =
          nsmul B (t * x.2.val) (g.toFun y.1) := by
        have hm : t * x.2.val * y.2.val = y.2.val * (t * x.2.val) := Nat.mul_comm _ _
        rw [hm, nsmul_mul_nat, h1]
      rw [hL, hR, ← abHom_map_nsmul, ← abHom_map_nsmul, heq])
    map_add := fun a b => Quotient.inductionOn₂ a b fun x y => by
      change divB (x.2.val * y.2.val) (S.mul_mem _ _ x.2.2 y.2.2)
          (g.toFun (A.add (nsmul A y.2.val x.1) (nsmul A x.2.val y.1))) =
        B.add (divB x.2.val x.2.2 (g.toFun x.1)) (divB y.2.val y.2.2 (g.toFun y.1))
      rw [g.map_add, abHom_map_nsmul, abHom_map_nsmul, div_add]
      congr 1
      · rw [div_mul x.2.val y.2.val x.2.2 y.2.2]
        have hstep : divB x.2.val x.2.2 (nsmul B y.2.val (g.toFun x.1)) =
            nsmul B y.2.val (divB x.2.val x.2.2 (g.toFun x.1)) := by
          apply inj x.2.val x.2.2
          rw [h1, nsmul_mul_comm, h1]
        rw [hstep, h2]
      · rw [div_mul x.2.val y.2.val x.2.2 y.2.2, h2] }

private theorem locExtend_unit (A B : AbGrp) (S : MultSub)
    (divB : ∀ s, S.mem s → B.carrier → B.carrier)
    (h1 : ∀ s hs x, nsmul B s (divB s hs x) = x)
    (h2 : ∀ s hs x, divB s hs (nsmul B s x) = x)
    (g : AbHom A B) :
    AbHom.comp (locExtend A B S divB h1 h2 g) (locUnit A S) = g := by
  apply abHom_ext
  intro a
  change divB 1 S.one_mem (g.toFun a) = g.toFun a
  have := h2 1 S.one_mem (g.toFun a)
  rwa [nsmul_one] at this

private theorem locExtend_unique (A B : AbGrp) (S : MultSub)
    (divB : ∀ s, S.mem s → B.carrier → B.carrier)
    (h1 : ∀ s hs x, nsmul B s (divB s hs x) = x)
    (h2 : ∀ s hs x, divB s hs (nsmul B s x) = x)
    (g : AbHom A B) (h : AbHom (locAbGrp A S) B)
    (hh : AbHom.comp h (locUnit A S) = g) :
    h = locExtend A B S divB h1 h2 g := by
  apply abHom_ext
  intro q
  refine Quotient.inductionOn q fun x => ?_
  let qx : (locAbGrp A S).carrier := Quotient.mk (locSetoid A S) x
  have h1' : nsmul B x.2.val (h.toFun qx) = g.toFun x.1 := by
    rw [← abHom_map_nsmul h x.2.val qx, nsmul_locAbGrp]
    have heq : Quotient.mk (locSetoid A S) (nsmul A x.2.val x.1, x.2) =
        (locUnit A S).toFun x.1 := by
      apply Quotient.sound
      refine ⟨1, S.one_mem, ?_⟩
      simp only [Nat.one_mul, nsmul_one]
    rw [heq]
    exact congrArg (fun f => f.toFun x.1) hh
  have h2' := congrArg (divB x.2.val x.2.2) h1'
  rw [h2] at h2'
  exact h2'

private def locMap {A B : AbGrp} (S : MultSub) (g : AbHom A B) :
    AbHom (locAbGrp A S) (locAbGrp B S) where
  toFun := Quotient.lift (fun x => Quotient.mk (locSetoid B S) (g.toFun x.1, x.2))
    (fun x y hxy => by
      apply Quotient.sound
      obtain ⟨t, ht, heq⟩ := hxy
      refine ⟨t, ht, ?_⟩
      rw [← abHom_map_nsmul, ← abHom_map_nsmul, heq])
  map_add a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    refine ⟨1, S.one_mem, ?_⟩
    simp only [locAddPair, Nat.one_mul, g.map_add, abHom_map_nsmul]

private def multSubAtP (p : Nat) (hp : IsPrime p) : MultSub where
  mem s := 1 ≤ s ∧ Nat.gcd s p = 1
  one_mem := ⟨Nat.le_refl 1, Nat.gcd_one_left p⟩
  pos _ h := h.1
  mul_mem _ _ ha hb := ⟨Nat.mul_le_mul ha.1 hb.1, gcd_mul_prime hp ha.2 hb.2⟩

private def multSubInvP (p : Nat) (hp : IsPrime p) : MultSub where
  mem s := ∃ k : Nat, s = p ^ k
  one_mem := ⟨0, (Nat.pow_zero p).symm⟩
  pos s hs := by
    obtain ⟨k, rfl⟩ := hs
    have hp1 : 1 ≤ p := by have := hp.1; omega
    exact Nat.one_le_pow k p (by omega)
  mul_mem _ _ ha hb := by
    obtain ⟨k1, rfl⟩ := ha
    obtain ⟨k2, rfl⟩ := hb
    exact ⟨k1 + k2, (Nat.pow_add p k1 k2).symm⟩

private def multSubPos : MultSub where
  mem s := 1 ≤ s
  one_mem := Nat.le_refl 1
  pos _ h := h
  mul_mem _ _ ha hb := Nat.mul_le_mul ha hb

private def buildLocAtPFunctor (p : Nat) (hp : IsPrime p) : LocAtPFunctor p :=
  let S := multSubAtP p hp
  { obj := fun A => {
      toAbGrp := locAbGrp A S
      divCoprime := fun s hs hg => locDiv A S s ⟨hs, hg⟩
      nsmul_divCoprime := fun s hs hg => nsmul_locDiv A S s ⟨hs, hg⟩
      divCoprime_nsmul := fun s hs hg => locDiv_nsmul A S s ⟨hs, hg⟩
    }
    unit := fun A => locUnit A S
    extend := fun A N' g =>
      locExtend A N'.toAbGrp S (fun s hs => N'.divCoprime s hs.1 hs.2)
        (fun s hs => N'.nsmul_divCoprime s hs.1 hs.2)
        (fun s hs => N'.divCoprime_nsmul s hs.1 hs.2) g
    extend_unit := fun A N' g =>
      locExtend_unit A N'.toAbGrp S (fun s hs => N'.divCoprime s hs.1 hs.2)
        (fun s hs => N'.nsmul_divCoprime s hs.1 hs.2)
        (fun s hs => N'.divCoprime_nsmul s hs.1 hs.2) g
    extend_unique := fun A N' g h hh =>
      locExtend_unique A N'.toAbGrp S (fun s hs => N'.divCoprime s hs.1 hs.2)
        (fun s hs => N'.nsmul_divCoprime s hs.1 hs.2)
        (fun s hs => N'.divCoprime_nsmul s hs.1 hs.2) g h hh
    map := fun g => locMap S g
    map_unit := fun _ => by apply abHom_ext; intro _; rfl }

private noncomputable def buildLocInvPFunctor (p : Nat) (hp : IsPrime p) : LocInvPFunctor p :=
  let S := multSubInvP p hp
  let divM : ∀ (M' : ZInvP p) (s : Nat), S.mem s → M'.carrier → M'.carrier :=
    fun M' s hs =>
      let k := Classical.choose hs
      divPPow M' k
  have h1 : ∀ (M' : ZInvP p) s (hs : S.mem s) x,
      nsmul M'.toAbGrp s (divM M' s hs x) = x := by
    intro M' s hs x
    dsimp only [divM]
    have hspec := Classical.choose_spec hs
    calc nsmul M'.toAbGrp s (divPPow M' (Classical.choose hs) x)
        = nsmul M'.toAbGrp (p ^ Classical.choose hs) (divPPow M' (Classical.choose hs) x) :=
          congrArg (fun t => nsmul M'.toAbGrp t _) hspec
      _ = x := nsmul_divPPow M' _ x
  have h2 : ∀ (M' : ZInvP p) s (hs : S.mem s) x,
      divM M' s hs (nsmul M'.toAbGrp s x) = x := by
    intro M' s hs x
    dsimp only [divM]
    have hspec := Classical.choose_spec hs
    calc divPPow M' (Classical.choose hs) (nsmul M'.toAbGrp s x)
        = divPPow M' (Classical.choose hs) (nsmul M'.toAbGrp (p ^ Classical.choose hs) x) :=
          congrArg (fun t => divPPow M' _ (nsmul M'.toAbGrp t x)) hspec
      _ = x := divPPow_nsmul M' _ x
  { obj := fun A => {
      toAbGrp := locAbGrp A S
      divP := locDiv A S p ⟨1, (Nat.pow_one p).symm⟩
      nsmul_divP := nsmul_locDiv A S p ⟨1, (Nat.pow_one p).symm⟩
      divP_nsmul := locDiv_nsmul A S p ⟨1, (Nat.pow_one p).symm⟩
    }
    unit := fun A => locUnit A S
    extend := fun A M' g => locExtend A M'.toAbGrp S (divM M') (h1 M') (h2 M') g
    extend_unit := fun A M' g => locExtend_unit A M'.toAbGrp S (divM M') (h1 M') (h2 M') g
    extend_unique := fun A M' g h hh => locExtend_unique A M'.toAbGrp S (divM M') (h1 M') (h2 M') g h hh
    map := fun g => locMap S g
    map_unit := fun _ => by apply abHom_ext; intro _; rfl }

private def buildRatFunctor (p : Nat) : RatFunctor p :=
  let S := multSubPos
  { obj := fun M => {
      toAbGrp := locAbGrp M.toAbGrp S
      divPos := fun d hd => locDiv M.toAbGrp S d hd
      nsmul_divPos := fun d hd => nsmul_locDiv M.toAbGrp S d hd
      divPos_nsmul := fun d hd => locDiv_nsmul M.toAbGrp S d hd
    }
    unit := fun M => locUnit M.toAbGrp S
    extend := fun M V' g =>
      locExtend M.toAbGrp V'.toAbGrp S V'.divPos V'.nsmul_divPos V'.divPos_nsmul g
    extend_unit := fun M V' g =>
      locExtend_unit M.toAbGrp V'.toAbGrp S V'.divPos V'.nsmul_divPos V'.divPos_nsmul g
    extend_unique := fun M V' g h hh =>
      locExtend_unique M.toAbGrp V'.toAbGrp S V'.divPos V'.nsmul_divPos V'.divPos_nsmul g h hh
    map := fun g => locMap S g
    map_unit := fun _ => by apply abHom_ext; intro _; rfl
    map_id := fun _ => by
      apply abHom_ext; intro q; refine Quotient.inductionOn q fun _ => rfl
    map_comp := fun _ _ => by
      apply abHom_ext; intro q; refine Quotient.inductionOn q fun _ => rfl }

/-! ## Section 4: Helper Isomorphisms Between Any Localization Functor and `locAbGrp` -/

private theorem ratFunctor_map_zero {p : Nat} (F : RatFunctor p) (M₁ M₂ : ZInvP p) :
    F.map (AbHom.zero M₁.toAbGrp M₂.toAbGrp) =
      AbHom.zero (F.obj M₁).toAbGrp (F.obj M₂).toAbGrp := by
  have h1 := F.map_unit (AbHom.zero M₁.toAbGrp M₂.toAbGrp)
  have h2 : AbHom.comp (AbHom.zero (F.obj M₁).toAbGrp (F.obj M₂).toAbGrp) (F.unit M₁) =
      AbHom.comp (F.unit M₂) (AbHom.zero M₁.toAbGrp M₂.toAbGrp) := by
    apply abHom_ext; intro _; exact (abHom_map_zero (F.unit M₂)).symm
  exact Eq.trans (F.extend_unique M₁ (F.obj M₂) _ _ h1)
    (F.extend_unique M₁ (F.obj M₂) _ _ h2).symm

private theorem ratFunctor_zero_trivial {p : Nat} (F : RatFunctor p)
    (x : (F.obj (zeroZInvP p)).carrier) : x = (F.obj (zeroZInvP p)).zero := by
  have hid : AbHom.id (zeroZInvP p).toAbGrp =
      AbHom.zero (zeroZInvP p).toAbGrp (zeroZInvP p).toAbGrp := by
    apply abHom_ext; intro _; rfl
  have h1 : AbHom.id (F.obj (zeroZInvP p)).toAbGrp =
      AbHom.zero (F.obj (zeroZInvP p)).toAbGrp (F.obj (zeroZInvP p)).toAbGrp := by
    rw [← F.map_id, hid, ratFunctor_map_zero]
  exact congrArg (fun f => f.toFun x) h1

/-- Explicit isomorphism `F.obj M ≃ locAbGrp M.toAbGrp multSubPos`. -/
private def ratToLoc {p : Nat} (F : RatFunctor p) (M : ZInvP p) :
    AbHom (F.obj M).toAbGrp (locAbGrp M.toAbGrp multSubPos) :=
  F.extend M ((buildRatFunctor p).obj M) (locUnit M.toAbGrp multSubPos)

private def locToRat {p : Nat} (F : RatFunctor p) (M : ZInvP p) :
    AbHom (locAbGrp M.toAbGrp multSubPos) (F.obj M).toAbGrp :=
  (buildRatFunctor p).extend M (F.obj M) (F.unit M)

private theorem locToRat_ratToLoc {p : Nat} (F : RatFunctor p) (M : ZInvP p) :
    AbHom.comp (locToRat F M) (ratToLoc F M) = AbHom.id (F.obj M).toAbGrp := by
  have h1 : AbHom.comp (AbHom.comp (locToRat F M) (ratToLoc F M)) (F.unit M) = F.unit M := by
    apply abHom_ext; intro m
    have hA := congrArg (fun h => h.toFun m)
      (F.extend_unit M ((buildRatFunctor p).obj M) (locUnit M.toAbGrp multSubPos))
    have hB := congrArg (fun h => h.toFun m)
      ((buildRatFunctor p).extend_unit M (F.obj M) (F.unit M))
    exact Eq.trans (congrArg (locToRat F M).toFun hA) hB
  exact Eq.trans (F.extend_unique M (F.obj M) (F.unit M) _ h1)
    (F.extend_unique M (F.obj M) (F.unit M) _ rfl).symm

private theorem ratToLoc_locToRat {p : Nat} (F : RatFunctor p) (M : ZInvP p) :
    AbHom.comp (ratToLoc F M) (locToRat F M) = AbHom.id (locAbGrp M.toAbGrp multSubPos) := by
  have h1 : AbHom.comp (AbHom.comp (ratToLoc F M) (locToRat F M)) (locUnit M.toAbGrp multSubPos) =
      locUnit M.toAbGrp multSubPos := by
    apply abHom_ext; intro m
    have hA := congrArg (fun h => h.toFun m)
      ((buildRatFunctor p).extend_unit M (F.obj M) (F.unit M))
    have hB := congrArg (fun h => h.toFun m)
      (F.extend_unit M ((buildRatFunctor p).obj M) (locUnit M.toAbGrp multSubPos))
    exact Eq.trans (congrArg (ratToLoc F M).toFun hA) hB
  exact Eq.trans ((buildRatFunctor p).extend_unique M ((buildRatFunctor p).obj M)
      (locUnit M.toAbGrp multSubPos) _ h1)
    ((buildRatFunctor p).extend_unique M ((buildRatFunctor p).obj M)
      (locUnit M.toAbGrp multSubPos) _ rfl).symm

private theorem ratToLoc_nat {p : Nat} (F : RatFunctor p) {M₁ M₂ : ZInvP p}
    (g : AbHom M₁.toAbGrp M₂.toAbGrp) :
    AbHom.comp (ratToLoc F M₂) (F.map g) =
      AbHom.comp (locMap multSubPos g) (ratToLoc F M₁) := by
  have h1 : AbHom.comp (AbHom.comp (ratToLoc F M₂) (F.map g)) (F.unit M₁) =
      AbHom.comp (locUnit M₂.toAbGrp multSubPos) g := by
    apply abHom_ext; intro m
    have hA := congrArg (fun h => h.toFun m) (F.map_unit g)
    have hB := congrArg (fun h => h.toFun (g.toFun m))
      (F.extend_unit M₂ ((buildRatFunctor p).obj M₂) (locUnit M₂.toAbGrp multSubPos))
    exact Eq.trans (congrArg (ratToLoc F M₂).toFun hA) hB
  have h2 : AbHom.comp (AbHom.comp (locMap multSubPos g) (ratToLoc F M₁)) (F.unit M₁) =
      AbHom.comp (locUnit M₂.toAbGrp multSubPos) g := by
    apply abHom_ext; intro m
    have hA := congrArg (fun h => h.toFun m)
      (F.extend_unit M₁ ((buildRatFunctor p).obj M₁) (locUnit M₁.toAbGrp multSubPos))
    exact congrArg (locMap multSubPos g).toFun hA
  exact Eq.trans (F.extend_unique M₁ ((buildRatFunctor p).obj M₂) _ _ h1)
    (F.extend_unique M₁ ((buildRatFunctor p).obj M₂) _ _ h2).symm

/-! ## Section 5: Part 2 — Kernels, Cokernels, Six-Functor Recollement, and Canonical SES -/

private def kerAbGrp {A B : AbGrp} (f : AbHom A B) : AbGrp where
  carrier := { x : A.carrier // f.toFun x = B.zero }
  zero := ⟨A.zero, abHom_map_zero f⟩
  add a b := ⟨A.add a.1 b.1, by rw [f.map_add, a.2, b.2, B.zero_add]⟩
  neg a := ⟨A.neg a.1, by rw [abHom_map_neg, a.2, ab_neg_zero]⟩
  add_assoc a b c := Subtype.ext (A.add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (A.zero_add a.1)
  add_zero a := Subtype.ext (A.add_zero a.1)
  add_left_neg a := Subtype.ext (A.add_left_neg a.1)
  add_comm a b := Subtype.ext (A.add_comm a.1 b.1)

private theorem nsmul_kerAbGrp {A B : AbGrp} (f : AbHom A B) (k : Nat)
    (a : (kerAbGrp f).carrier) : (nsmul (kerAbGrp f) k a).1 = nsmul A k a.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change A.add (nsmul (kerAbGrp f) k a).1 a.1 = A.add (nsmul A k a.1) a.1
    rw [ih]

private def kerZModP {p : Nat} {N₁ N₂ : ZModP p} (f : AbHom N₁.toAbGrp N₂.toAbGrp) : ZModP p where
  toAbGrp := kerAbGrp f
  divCoprime s hs hg a := ⟨N₁.divCoprime s hs hg a.1, by
    apply nsmul_zModP_inj N₂ hs hg
    rw [← abHom_map_nsmul, N₁.nsmul_divCoprime, a.2, nsmul_zero_elem]⟩
  nsmul_divCoprime s hs hg a := Subtype.ext (by
    have h := nsmul_kerAbGrp f s ⟨N₁.divCoprime s hs hg a.1, by
      apply nsmul_zModP_inj N₂ hs hg
      rw [← abHom_map_nsmul, N₁.nsmul_divCoprime, a.2, nsmul_zero_elem]⟩
    exact Eq.trans h (N₁.nsmul_divCoprime s hs hg a.1))
  divCoprime_nsmul s hs hg a := Subtype.ext (by
    change N₁.divCoprime s hs hg (nsmul (kerAbGrp f) s a).1 = a.1
    rw [nsmul_kerAbGrp f s a, N₁.divCoprime_nsmul])

private def kerZInvP {p : Nat} {M₁ M₂ : ZInvP p} (f : AbHom M₁.toAbGrp M₂.toAbGrp) : ZInvP p where
  toAbGrp := kerAbGrp f
  divP a := ⟨M₁.divP a.1, by
    apply nsmul_zInvP_inj M₂
    rw [← abHom_map_nsmul, M₁.nsmul_divP, a.2, nsmul_zero_elem]⟩
  nsmul_divP a := Subtype.ext (by
    have h := nsmul_kerAbGrp f p ⟨M₁.divP a.1, by
      apply nsmul_zInvP_inj M₂
      rw [← abHom_map_nsmul, M₁.nsmul_divP, a.2, nsmul_zero_elem]⟩
    exact Eq.trans h (M₁.nsmul_divP a.1))
  divP_nsmul a := Subtype.ext (by
    change M₁.divP (nsmul (kerAbGrp f) p a).1 = a.1
    rw [nsmul_kerAbGrp f p a, M₁.divP_nsmul])

private def kerIncl {A B : AbGrp} (f : AbHom A B) : AbHom (kerAbGrp f) A where
  toFun a := a.1
  map_add _ _ := rfl

private theorem locPos_ker_inj {A B : AbGrp} (f : AbHom A B)
    {q₁ q₂ : (locAbGrp (kerAbGrp f) multSubPos).carrier}
    (h : (locMap multSubPos (kerIncl f)).toFun q₁ =
         (locMap multSubPos (kerIncl f)).toFun q₂) : q₁ = q₂ := by
  refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy => ?_) h
  have hrel : locRel A multSubPos (x.1.1, x.2) (y.1.1, y.2) := Quotient.exact hxy
  obtain ⟨t, ht, heq⟩ := hrel
  apply Quotient.sound
  refine ⟨t, ht, Subtype.ext ?_⟩
  rw [nsmul_kerAbGrp, nsmul_kerAbGrp]
  exact heq

private theorem locPos_ker_exact {A B : AbGrp} (f : AbHom A B)
    (q : (locAbGrp A multSubPos).carrier)
    (hq : (locMap multSubPos f).toFun q = (locAbGrp B multSubPos).zero) :
    ∃ u : (locAbGrp (kerAbGrp f) multSubPos).carrier,
      (locMap multSubPos (kerIncl f)).toFun u = q := by
  refine Quotient.inductionOn q (fun x hx => ?_) hq
  have hrel : locRel B multSubPos (f.toFun x.1, x.2) (B.zero, ⟨1, Nat.le_refl 1⟩) :=
    Quotient.exact hx
  obtain ⟨t, ht, heq⟩ := hrel
  rw [Nat.mul_one, nsmul_zero_elem, ← abHom_map_nsmul] at heq
  refine ⟨Quotient.mk (locSetoid (kerAbGrp f) multSubPos)
    (⟨nsmul A t x.1, heq⟩, ⟨t * x.2.val, Nat.mul_le_mul ht x.2.2⟩), ?_⟩
  apply Quotient.sound
  refine ⟨1, Nat.le_refl 1, ?_⟩
  change nsmul A (1 * x.2.val) (nsmul A t x.1) = nsmul A (1 * (t * x.2.val)) x.1
  rw [Nat.one_mul, Nat.one_mul, ← nsmul_mul_nat]

private theorem comma_has_kernel {p : Nat} (F : RatFunctor p)
    (X Y : CommaObj p F) (f : CommaHom p F X Y) :
    ∃ (K : CommaObj p F) (k : CommaHom p F K X), IsCommaKernel k f := by
  let Kloc : ZModP p := kerZModP f.locMap
  let Kinv : ZInvP p := kerZInvP f.invMap
  let kLoc : AbHom Kloc.toAbGrp X.locMod.toAbGrp := kerIncl f.locMap
  let kInv : AbHom Kinv.toAbGrp X.invMod.toAbGrp := kerIncl f.invMap
  have hlift : ∀ a : Kloc.carrier,
      ∃ u : (F.obj Kinv).carrier, (F.map kInv).toFun u = X.glue.toFun a.1 := by
    intro a
    have h0 : (F.map f.invMap).toFun (X.glue.toFun a.1) = (F.obj Y.invMod).zero := by
      have hc : (F.map f.invMap).toFun (X.glue.toFun a.1) = Y.glue.toFun (f.locMap.toFun a.1) :=
        congrArg (fun h => h.toFun a.1) f.comm.symm
      rw [hc, a.2, abHom_map_zero]
    have hloc0 : (locMap multSubPos f.invMap).toFun ((ratToLoc F X.invMod).toFun (X.glue.toFun a.1)) =
        (locAbGrp Y.invMod.toAbGrp multSubPos).zero := by
      have hn : (locMap multSubPos f.invMap).toFun ((ratToLoc F X.invMod).toFun (X.glue.toFun a.1)) =
          (ratToLoc F Y.invMod).toFun ((F.map f.invMap).toFun (X.glue.toFun a.1)) :=
        congrArg (fun h => h.toFun (X.glue.toFun a.1)) (ratToLoc_nat F f.invMap).symm
      rw [hn, h0, abHom_map_zero]
    obtain ⟨u0, hu0⟩ := locPos_ker_exact f.invMap _ hloc0
    refine ⟨(locToRat F Kinv).toFun u0, ?_⟩
    have h1 : (ratToLoc F X.invMod).toFun ((F.map kInv).toFun ((locToRat F Kinv).toFun u0)) =
        (ratToLoc F X.invMod).toFun (X.glue.toFun a.1) := by
      have hn : (ratToLoc F X.invMod).toFun ((F.map kInv).toFun ((locToRat F Kinv).toFun u0)) =
          (locMap multSubPos kInv).toFun ((ratToLoc F Kinv).toFun ((locToRat F Kinv).toFun u0)) :=
        congrArg (fun h => h.toFun ((locToRat F Kinv).toFun u0)) (ratToLoc_nat F kInv)
      have hlr : (ratToLoc F Kinv).toFun ((locToRat F Kinv).toFun u0) = u0 :=
        congrArg (fun h => h.toFun u0) (ratToLoc_locToRat F Kinv)
      rw [hn, hlr]
      exact hu0
    have h2 := congrArg (locToRat F X.invMod).toFun h1
    have hlr1 := congrArg (fun h => h.toFun ((F.map kInv).toFun ((locToRat F Kinv).toFun u0)))
      (locToRat_ratToLoc F X.invMod)
    have hlr2 := congrArg (fun h => h.toFun (X.glue.toFun a.1)) (locToRat_ratToLoc F X.invMod)
    exact Eq.trans hlr1.symm (Eq.trans h2 hlr2)
  have hF_inj : ∀ {u₁ u₂ : (F.obj Kinv).carrier},
      (F.map kInv).toFun u₁ = (F.map kInv).toFun u₂ → u₁ = u₂ := by
    intro u₁ u₂ heq
    have h1 : (locMap multSubPos kInv).toFun ((ratToLoc F Kinv).toFun u₁) =
        (locMap multSubPos kInv).toFun ((ratToLoc F Kinv).toFun u₂) := by
      have hn1 : (locMap multSubPos kInv).toFun ((ratToLoc F Kinv).toFun u₁) =
          (ratToLoc F X.invMod).toFun ((F.map kInv).toFun u₁) :=
        congrArg (fun h => h.toFun u₁) (ratToLoc_nat F kInv).symm
      have hn2 : (locMap multSubPos kInv).toFun ((ratToLoc F Kinv).toFun u₂) =
          (ratToLoc F X.invMod).toFun ((F.map kInv).toFun u₂) :=
        congrArg (fun h => h.toFun u₂) (ratToLoc_nat F kInv).symm
      rw [hn1, hn2]
      exact congrArg (ratToLoc F X.invMod).toFun heq
    have h2 := locPos_ker_inj f.invMap h1
    have h3 := congrArg (locToRat F Kinv).toFun h2
    have hlr1 := congrArg (fun h => h.toFun u₁) (locToRat_ratToLoc F Kinv)
    have hlr2 := congrArg (fun h => h.toFun u₂) (locToRat_ratToLoc F Kinv)
    exact Eq.trans hlr1.symm (Eq.trans h3 hlr2)
  let Kglue : AbHom Kloc.toAbGrp (F.obj Kinv).toAbGrp := {
    toFun := fun a => Classical.choose (hlift a)
    map_add := fun a b => by
      apply hF_inj
      rw [(F.map kInv).map_add,
        Classical.choose_spec (hlift (Kloc.add a b)),
        Classical.choose_spec (hlift a),
        Classical.choose_spec (hlift b)]
      exact X.glue.map_add a.1 b.1
  }
  let K : CommaObj p F := ⟨Kloc, Kinv, Kglue⟩
  let k : CommaHom p F K X := {
    locMap := kLoc
    invMap := kInv
    comm := by
      apply abHom_ext
      intro a
      exact (Classical.choose_spec (hlift a)).symm
  }
  refine ⟨K, k, fun a => a.2, fun m => m.2, ?_⟩
  intro T t ht1 ht2
  let uLoc : AbHom T.locMod.toAbGrp Kloc.toAbGrp := {
    toFun := fun x => ⟨t.locMap.toFun x, ht1 x⟩
    map_add := fun x y => Subtype.ext (t.locMap.map_add x y)
  }
  let uInv : AbHom T.invMod.toAbGrp Kinv.toAbGrp := {
    toFun := fun m => ⟨t.invMap.toFun m, ht2 m⟩
    map_add := fun m₁ m₂ => Subtype.ext (t.invMap.map_add m₁ m₂)
  }
  let u : CommaHom p F T K := {
    locMap := uLoc
    invMap := uInv
    comm := by
      apply abHom_ext
      intro x
      apply hF_inj
      change (F.map kInv).toFun (Kglue.toFun (uLoc.toFun x)) =
        (F.map kInv).toFun ((F.map uInv).toFun (T.glue.toFun x))
      have hc1 : (F.map kInv).toFun (Kglue.toFun (uLoc.toFun x)) =
          X.glue.toFun (t.locMap.toFun x) := Classical.choose_spec (hlift (uLoc.toFun x))
      have hcomp : AbHom.comp kInv uInv = t.invMap := rfl
      have hc2 : (F.map kInv).toFun ((F.map uInv).toFun (T.glue.toFun x)) =
          (F.map t.invMap).toFun (T.glue.toFun x) := by
        have hfm := congrArg (fun h => h.toFun (T.glue.toFun x)) (F.map_comp kInv uInv).symm
        rw [hcomp] at hfm
        exact hfm
      rw [hc1, hc2]
      exact congrArg (fun h => h.toFun x) t.comm
  }
  refine ⟨u, commaHom_ext rfl rfl, ?_⟩
  intro u' hu'
  apply commaHom_ext
  · apply abHom_ext; intro x; apply Subtype.ext
    exact congrArg (fun h => h.locMap.toFun x) hu'
  · apply abHom_ext; intro m; apply Subtype.ext
    exact congrArg (fun h => h.invMap.toFun m) hu'

/-! ### Cokernels in `𝒞` -/

private def cokerRel {A B : AbGrp} (f : AbHom A B) (y₁ y₂ : B.carrier) : Prop :=
  ∃ x : A.carrier, B.add y₁ (B.neg y₂) = f.toFun x

private def cokerSetoid {A B : AbGrp} (f : AbHom A B) : Setoid B.carrier where
  r := cokerRel f
  iseqv :=
    ⟨fun y => ⟨A.zero, by rw [ab_add_right_neg, abHom_map_zero]⟩,
     fun {y₁ y₂} ⟨x, hx⟩ => ⟨A.neg x, by
       rw [abHom_map_neg, ← hx, ab_neg_add, ab_neg_neg, B.add_comm]⟩,
     fun {y₁ y₂ y₃} ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => ⟨A.add x₁ x₂, by
       rw [f.map_add, ← hx₁, ← hx₂]
       calc B.add y₁ (B.neg y₃)
           = B.add y₁ (B.add B.zero (B.neg y₃)) := by rw [B.zero_add]
         _ = B.add y₁ (B.add (B.add (B.neg y₂) y₂) (B.neg y₃)) := by rw [B.add_left_neg]
         _ = B.add (B.add y₁ (B.neg y₂)) (B.add y₂ (B.neg y₃)) := by
             simp only [B.add_assoc]⟩⟩

private def cokerAbGrp {A B : AbGrp} (f : AbHom A B) : AbGrp where
  carrier := Quotient (cokerSetoid f)
  zero := Quotient.mk (cokerSetoid f) B.zero
  add := Quotient.lift₂ (fun y₁ y₂ => Quotient.mk (cokerSetoid f) (B.add y₁ y₂))
    (fun y₁ y₂ z₁ z₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => Quotient.sound ⟨A.add x₁ x₂, by
      rw [f.map_add, ← hx₁, ← hx₂, ab_neg_add]
      calc B.add (B.add y₁ y₂) (B.add (B.neg z₁) (B.neg z₂))
          = B.add y₁ (B.add y₂ (B.add (B.neg z₁) (B.neg z₂))) := B.add_assoc _ _ _
        _ = B.add y₁ (B.add (B.neg z₁) (B.add y₂ (B.neg z₂))) := by
            rw [← B.add_assoc y₂ (B.neg z₁), B.add_comm y₂ (B.neg z₁), B.add_assoc]
        _ = B.add (B.add y₁ (B.neg z₁)) (B.add y₂ (B.neg z₂)) := (B.add_assoc _ _ _).symm⟩)
  neg := Quotient.lift (fun y => Quotient.mk (cokerSetoid f) (B.neg y))
    (fun y₁ y₂ ⟨x, hx⟩ => Quotient.sound ⟨A.neg x, by
      rw [abHom_map_neg, ← hx, ab_neg_add]⟩)
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
    congrArg (Quotient.mk (cokerSetoid f)) (B.add_assoc x y z)
  zero_add := fun a => Quotient.inductionOn a fun x =>
    congrArg (Quotient.mk (cokerSetoid f)) (B.zero_add x)
  add_zero := fun a => Quotient.inductionOn a fun x =>
    congrArg (Quotient.mk (cokerSetoid f)) (B.add_zero x)
  add_left_neg := fun a => Quotient.inductionOn a fun x =>
    congrArg (Quotient.mk (cokerSetoid f)) (B.add_left_neg x)
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y =>
    congrArg (Quotient.mk (cokerSetoid f)) (B.add_comm x y)

private theorem nsmul_cokerAbGrp {A B : AbGrp} (f : AbHom A B) (k : Nat) (y : B.carrier) :
    nsmul (cokerAbGrp f) k (Quotient.mk (cokerSetoid f) y) =
      Quotient.mk (cokerSetoid f) (nsmul B k y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (cokerAbGrp f).add (nsmul (cokerAbGrp f) k _) _ = _
    rw [ih]; rfl

private def cokerProj {A B : AbGrp} (f : AbHom A B) : AbHom B (cokerAbGrp f) where
  toFun y := Quotient.mk (cokerSetoid f) y
  map_add _ _ := rfl

private theorem cokerProj_comp {A B : AbGrp} (f : AbHom A B) (x : A.carrier) :
    (cokerProj f).toFun (f.toFun x) = (cokerAbGrp f).zero :=
  Quotient.sound ⟨x, by rw [ab_neg_zero, B.add_zero]⟩

private def cokerLift {A B C : AbGrp} (f : AbHom A B) (t : AbHom B C)
    (ht : ∀ x, t.toFun (f.toFun x) = C.zero) : AbHom (cokerAbGrp f) C where
  toFun := Quotient.lift t.toFun (fun y₁ y₂ ⟨x, hx⟩ => by
    apply ab_sub_eq_zero C
    rw [← abHom_map_neg, ← t.map_add, hx, ht x])
  map_add a b := Quotient.inductionOn₂ a b fun y₁ y₂ => t.map_add y₁ y₂

private def cokerZModP {p : Nat} {N₁ N₂ : ZModP p} (f : AbHom N₁.toAbGrp N₂.toAbGrp) : ZModP p where
  toAbGrp := cokerAbGrp f
  divCoprime s hs hg := Quotient.lift
    (fun y => Quotient.mk (cokerSetoid f) (N₂.divCoprime s hs hg y))
    (fun y₁ y₂ ⟨x, hx⟩ => Quotient.sound ⟨N₁.divCoprime s hs hg x, by
      apply nsmul_zModP_inj N₂ hs hg
      rw [nsmul_add_elem, nsmul_neg, N₂.nsmul_divCoprime, N₂.nsmul_divCoprime,
        ← abHom_map_nsmul, N₁.nsmul_divCoprime, hx]⟩)
  nsmul_divCoprime s hs hg q := Quotient.inductionOn q fun y => by
    change nsmul (cokerAbGrp f) s (Quotient.mk (cokerSetoid f) (N₂.divCoprime s hs hg y)) = _
    rw [nsmul_cokerAbGrp, N₂.nsmul_divCoprime]
  divCoprime_nsmul s hs hg q := Quotient.inductionOn q fun y => by
    rw [nsmul_cokerAbGrp]
    change Quotient.mk (cokerSetoid f) (N₂.divCoprime s hs hg (nsmul N₂.toAbGrp s y)) = _
    rw [N₂.divCoprime_nsmul]

private def cokerZInvP {p : Nat} {M₁ M₂ : ZInvP p} (f : AbHom M₁.toAbGrp M₂.toAbGrp) : ZInvP p where
  toAbGrp := cokerAbGrp f
  divP := Quotient.lift
    (fun y => Quotient.mk (cokerSetoid f) (M₂.divP y))
    (fun y₁ y₂ ⟨x, hx⟩ => Quotient.sound ⟨M₁.divP x, by
      apply nsmul_zInvP_inj M₂
      rw [nsmul_add_elem, nsmul_neg, M₂.nsmul_divP, M₂.nsmul_divP,
        ← abHom_map_nsmul, M₁.nsmul_divP, hx]⟩)
  nsmul_divP q := Quotient.inductionOn q fun y => by
    change nsmul (cokerAbGrp f) p (Quotient.mk (cokerSetoid f) (M₂.divP y)) = _
    rw [nsmul_cokerAbGrp, M₂.nsmul_divP]
  divP_nsmul q := Quotient.inductionOn q fun y => by
    rw [nsmul_cokerAbGrp]
    change Quotient.mk (cokerSetoid f) (M₂.divP (nsmul M₂.toAbGrp p y)) = _
    rw [M₂.divP_nsmul]

private theorem comma_has_cokernel {p : Nat} (F : RatFunctor p)
    (X Y : CommaObj p F) (f : CommaHom p F X Y) :
    ∃ (Q : CommaObj p F) (q : CommaHom p F Y Q), IsCommaCokernel q f := by
  let Qloc : ZModP p := cokerZModP f.locMap
  let Qinv : ZInvP p := cokerZInvP f.invMap
  let qLoc : AbHom Y.locMod.toAbGrp Qloc.toAbGrp := cokerProj f.locMap
  let qInv : AbHom Y.invMod.toAbGrp Qinv.toAbGrp := cokerProj f.invMap
  have hvan : ∀ x : X.locMod.carrier,
      (AbHom.comp (F.map qInv) Y.glue).toFun (f.locMap.toFun x) = (F.obj Qinv).zero := by
    intro x
    change (F.map qInv).toFun (Y.glue.toFun (f.locMap.toFun x)) = _
    have hc : Y.glue.toFun (f.locMap.toFun x) = (F.map f.invMap).toFun (X.glue.toFun x) :=
      congrArg (fun h => h.toFun x) f.comm
    rw [hc]
    have hcomp : AbHom.comp qInv f.invMap = AbHom.zero X.invMod.toAbGrp Qinv.toAbGrp := by
      apply abHom_ext; intro m; exact cokerProj_comp f.invMap m
    have hfm : AbHom.comp (F.map qInv) (F.map f.invMap) =
        AbHom.zero (F.obj X.invMod).toAbGrp (F.obj Qinv).toAbGrp := by
      rw [← F.map_comp, hcomp, ratFunctor_map_zero]
    exact congrArg (fun h => h.toFun (X.glue.toFun x)) hfm
  let Qglue : AbHom Qloc.toAbGrp (F.obj Qinv).toAbGrp :=
    cokerLift f.locMap (AbHom.comp (F.map qInv) Y.glue) hvan
  let Q : CommaObj p F := ⟨Qloc, Qinv, Qglue⟩
  let q : CommaHom p F Y Q := {
    locMap := qLoc
    invMap := qInv
    comm := by apply abHom_ext; intro _; rfl
  }
  refine ⟨Q, q, cokerProj_comp f.locMap, cokerProj_comp f.invMap, ?_⟩
  intro T t ht1 ht2
  let uLoc : AbHom Qloc.toAbGrp T.locMod.toAbGrp := cokerLift f.locMap t.locMap ht1
  let uInv : AbHom Qinv.toAbGrp T.invMod.toAbGrp := cokerLift f.invMap t.invMap ht2
  let u : CommaHom p F Q T := {
    locMap := uLoc
    invMap := uInv
    comm := by
      apply abHom_ext
      intro yq
      refine Quotient.inductionOn yq fun y => ?_
      change T.glue.toFun (t.locMap.toFun y) =
        (F.map uInv).toFun ((F.map qInv).toFun (Y.glue.toFun y))
      have hcomp : AbHom.comp uInv qInv = t.invMap := rfl
      have hfm := congrArg (fun h => h.toFun (Y.glue.toFun y)) (F.map_comp uInv qInv).symm
      rw [hcomp] at hfm
      exact Eq.trans (congrArg (fun h => h.toFun y) t.comm) hfm.symm
  }
  refine ⟨u, commaHom_ext rfl rfl, ?_⟩
  intro u' hu'
  apply commaHom_ext
  · apply abHom_ext; intro yq; refine Quotient.inductionOn yq fun y => ?_
    exact congrArg (fun h => h.locMap.toFun y) hu'
  · apply abHom_ext; intro mq; refine Quotient.inductionOn mq fun m => ?_
    exact congrArg (fun h => h.invMap.toFun m) hu'

/-! ### Six-Functor Recollement and Canonical SES -/

private def canonSES_i {p : Nat} (F : RatFunctor p) (X : CommaObj p F) :
    CommaHom p F (jShriek p F (jPull p F X)) X where
  locMap := AbHom.zero zeroAbGrp X.locMod.toAbGrp
  invMap := AbHom.id X.invMod.toAbGrp
  comm := by
    apply abHom_ext; intro _
    exact Eq.trans (abHom_map_zero X.glue) (abHom_map_zero (F.map (AbHom.id _))).symm

private def canonSES_q {p : Nat} (F : RatFunctor p) (X : CommaObj p F) :
    CommaHom p F X (iPush p F (iStar p F X)) where
  locMap := AbHom.id X.locMod.toAbGrp
  invMap := AbHom.zero X.invMod.toAbGrp zeroAbGrp
  comm := by apply abHom_ext; intro _; exact (ratFunctor_zero_trivial F _).symm

private theorem canonSES_isSES {p : Nat} (F : RatFunctor p) (X : CommaObj p F) :
    IsCommaSES (canonSES_i F X) (canonSES_q F X) := by
  let i := canonSES_i F X
  let q := canonSES_q F X
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
    intro T t ht1 _
    let u : CommaHom p F T (jShriek p F (jPull p F X)) := {
      locMap := AbHom.zero T.locMod.toAbGrp zeroAbGrp
      invMap := t.invMap
      comm := by
        apply abHom_ext; intro x
        have hc := congrArg (fun h => h.toFun x) t.comm
        have htx : t.locMap.toFun x = X.locMod.zero := ht1 x
        have h0 : X.glue.toFun (t.locMap.toFun x) = (F.obj X.invMod).zero := by
          rw [htx, abHom_map_zero]
        exact (Eq.trans hc.symm h0).symm
    }
    refine ⟨u, commaHom_ext (abHom_ext fun x => (ht1 x).symm) rfl, ?_⟩
    intro u' hu'
    apply commaHom_ext
    · apply abHom_ext; intro _; rfl
    · exact abHom_ext fun m => congrArg (fun h => h.invMap.toFun m) hu'
  · refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
    intro T t _ ht2
    let u : CommaHom p F (iPush p F (iStar p F X)) T := {
      locMap := t.locMap
      invMap := AbHom.zero zeroAbGrp T.invMod.toAbGrp
      comm := by
        apply abHom_ext; intro x
        have hc : T.glue.toFun (t.locMap.toFun x) = (F.map t.invMap).toFun (X.glue.toFun x) :=
          congrArg (fun h => h.toFun x) t.comm
        have ht0 : t.invMap = AbHom.zero X.invMod.toAbGrp T.invMod.toAbGrp :=
          abHom_ext ht2
        change T.glue.toFun (t.locMap.toFun x) =
          (F.map (AbHom.zero zeroAbGrp T.invMod.toAbGrp)).toFun (F.obj (zeroZInvP p)).zero
        rw [hc, ht0, ratFunctor_map_zero]
        exact (abHom_map_zero _).symm
    }
    refine ⟨u, commaHom_ext rfl (abHom_ext fun m => (ht2 m).symm), ?_⟩
    intro u' hu'
    apply commaHom_ext
    · exact abHom_ext fun x => congrArg (fun h => h.locMap.toFun x) hu'
    · exact abHom_ext fun _ => abHom_map_zero u'.invMap

private theorem part2_recollement {p : Nat} (F : RatFunctor p) :
    (∀ (X : CommaObj p F) (N : ZModP p),
      Nonempty (CommaHom p F X (iPush p F N) ≃ AbHom (iStar p F X).toAbGrp N.toAbGrp)) ∧
    (∃ iShriek : CommaObj p F → ZModP p,
      (∀ (N : ZModP p) (X : CommaObj p F),
        Nonempty (CommaHom p F (iPush p F N) X ≃ AbHom N.toAbGrp (iShriek X).toAbGrp)) ∧
      (∀ (M : ZInvP p) (x : (iShriek (jPush p F M)).carrier),
        x = (iShriek (jPush p F M)).zero)) ∧
    (∀ (M : ZInvP p) (X : CommaObj p F),
      Nonempty (CommaHom p F (jShriek p F M) X ≃ AbHom M.toAbGrp (jPull p F X).toAbGrp)) ∧
    (∀ (X : CommaObj p F) (M : ZInvP p),
      Nonempty (CommaHom p F X (jPush p F M) ≃ AbHom (jPull p F X).toAbGrp M.toAbGrp)) ∧
    (∀ (N₁ N₂ : ZModP p),
      Nonempty (AbHom N₁.toAbGrp N₂.toAbGrp ≃ CommaHom p F (iPush p F N₁) (iPush p F N₂))) ∧
    (∀ (M₁ M₂ : ZInvP p),
      Nonempty (AbHom M₁.toAbGrp M₂.toAbGrp ≃ CommaHom p F (jShriek p F M₁) (jShriek p F M₂)) ∧
      Nonempty (AbHom M₁.toAbGrp M₂.toAbGrp ≃ CommaHom p F (jPush p F M₁) (jPush p F M₂))) ∧
    (∀ (X : CommaObj p F),
      ∃ (i : CommaHom p F (jShriek p F (jPull p F X)) X)
        (q : CommaHom p F X (iPush p F (iStar p F X))),
        IsCommaSES i q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- i^* ⊣ i_*
    intro X N
    refine ⟨{
      toFun := fun h => h.locMap
      invFun := fun α => {
        locMap := α
        invMap := AbHom.zero X.invMod.toAbGrp zeroAbGrp
        comm := by
          apply abHom_ext; intro _
          exact (ratFunctor_zero_trivial F _).symm
      }
      left_inv := fun _ => commaHom_ext rfl (abHom_ext fun _ => rfl)
      right_inv := fun _ => rfl
    }⟩
  · -- i_* ⊣ i^! with i^!(X) = ker(X.glue) and i^!(j_*(M)) = 0
    refine ⟨fun X => @kerZModP p X.locMod ((F.obj X.invMod).toZModP p) X.glue, ?_, ?_⟩
    · intro N X
      refine ⟨{
        toFun := fun h => {
          toFun := fun x => ⟨h.locMap.toFun x, by
            have hc : X.glue.toFun (h.locMap.toFun x) =
                (F.map h.invMap).toFun (F.obj (zeroZInvP p)).zero :=
              congrArg (fun f => f.toFun x) h.comm
            exact Eq.trans hc (abHom_map_zero (F.map h.invMap))⟩
          map_add := fun x y => Subtype.ext (h.locMap.map_add x y)
        }
        invFun := fun α => {
          locMap := AbHom.comp (kerIncl X.glue) α
          invMap := AbHom.zero zeroAbGrp X.invMod.toAbGrp
          comm := by
            apply abHom_ext; intro x
            change X.glue.toFun (α.toFun x).1 = (F.map _).toFun (F.obj (zeroZInvP p)).zero
            exact Eq.trans (α.toFun x).2 (abHom_map_zero _).symm
        }
        left_inv := fun h => commaHom_ext rfl (abHom_ext fun _ => (abHom_map_zero h.invMap).symm)
        right_inv := fun _ => abHom_ext fun _ => rfl
      }⟩
    · intro M x
      exact Subtype.ext x.2
  · -- j_! ⊣ j^*
    intro M X
    refine ⟨{
      toFun := fun h => h.invMap
      invFun := fun β => {
        locMap := AbHom.zero zeroAbGrp X.locMod.toAbGrp
        invMap := β
        comm := by
          apply abHom_ext; intro _
          change X.glue.toFun X.locMod.zero = (F.map β).toFun (F.obj M).zero
          rw [abHom_map_zero, abHom_map_zero]
          rfl
      }
      left_inv := fun h => commaHom_ext (abHom_ext fun _ => (abHom_map_zero h.locMap).symm) rfl
      right_inv := fun _ => rfl
    }⟩
  · -- j^* ⊣ j_*
    intro X M
    refine ⟨{
      toFun := fun h => h.invMap
      invFun := fun β => {
        locMap := AbHom.comp (F.map β) X.glue
        invMap := β
        comm := rfl
      }
      left_inv := fun h => commaHom_ext h.comm.symm rfl
      right_inv := fun _ => rfl
    }⟩
  · -- i_* is fully faithful
    intro N₁ N₂
    refine ⟨{
      toFun := fun α => {
        locMap := α
        invMap := AbHom.zero zeroAbGrp zeroAbGrp
        comm := by apply abHom_ext; intro _; exact (ratFunctor_zero_trivial F _).symm
      }
      invFun := fun h => h.locMap
      left_inv := fun _ => rfl
      right_inv := fun _ => commaHom_ext rfl (abHom_ext fun _ => rfl)
    }⟩
  · -- j_! and j_* are fully faithful
    intro M₁ M₂
    refine ⟨⟨{
      toFun := fun β => {
        locMap := AbHom.zero zeroAbGrp zeroAbGrp
        invMap := β
        comm := by
          apply abHom_ext; intro _
          change (F.obj M₂).zero = (F.map β).toFun (F.obj M₁).zero
          exact (abHom_map_zero (F.map β)).symm
      }
      invFun := fun h => h.invMap
      left_inv := fun _ => rfl
      right_inv := fun _ => commaHom_ext (abHom_ext fun _ => rfl) rfl
    }⟩, ⟨{
      toFun := fun β => {
        locMap := F.map β
        invMap := β
        comm := rfl
      }
      invFun := fun h => h.invMap
      left_inv := fun _ => rfl
      right_inv := fun h => commaHom_ext h.comm.symm rfl
    }⟩⟩
  · -- Canonical short exact sequence 0 → j_!(M) → X → i_*(N) → 0
    intro X
    exact ⟨canonSES_i F X, canonSES_q F X, canonSES_isSES F X⟩

/-! ## Section 6: Part 3 — Universality iff Rationalization Isomorphism -/

private theorem part3_univ_iff_iso {p : Nat} (F : RatFunctor p)
    (X : CommaObj p F) (V : QMod) (η : AbHom X.locMod.toAbGrp V.toAbGrp)
    (hV : IsLocQ X.locMod.toAbGrp V η) :
    IsUniversalObj p F X ↔
      ∃ h : AbHom V.toAbGrp (F.obj X.invMod).toAbGrp,
        AbHom.comp h η = X.glue ∧ IsAbIso h := by
  constructor
  · intro hU
    obtain ⟨h, hh, _⟩ := hV (F.obj X.invMod) X.glue
    obtain ⟨g, hg, _⟩ := hU V η
    refine ⟨h, hh, ⟨g, ?_, ?_⟩⟩
    · obtain ⟨u, _, hu⟩ := hV V η
      have h1 : AbHom.comp (AbHom.comp g h) η = η := by
        rw [abHom_comp_assoc, hh, hg]
      exact Eq.trans (hu _ h1) (hu _ rfl).symm
    · obtain ⟨u, _, hu⟩ := hU (F.obj X.invMod) X.glue
      have h1 : AbHom.comp (AbHom.comp h g) X.glue = X.glue := by
        rw [abHom_comp_assoc, hg, hh]
      exact Eq.trans (hu _ h1) (hu _ rfl).symm
  · rintro ⟨h, hh, ⟨g, hgh, hhg⟩⟩
    intro V' f
    obtain ⟨u, hu, hu_uniq⟩ := hV V' f
    refine ⟨AbHom.comp u g, ?_, ?_⟩
    · change AbHom.comp (AbHom.comp u g) X.glue = f
      rw [abHom_comp_assoc, ← hh, ← abHom_comp_assoc g h η, hgh, abHom_id_comp, hu]
    · intro k hk
      have hkh : AbHom.comp (AbHom.comp k h) η = f := by
        rw [abHom_comp_assoc, hh, hk]
      have hkh_eq : AbHom.comp k h = u := hu_uniq _ hkh
      rw [← hkh_eq, abHom_comp_assoc, hhg, abHom_comp_id]

/-! ## Section 7: Part 4 — Flat Descent / Bipullback Equivalence `Mod(ℤ) ≃ 𝒞_univ` -/

/-- Canonical fiber product abelian group `N ×_{F(M)} M`. -/
private def fiberProdAb {p : Nat} (F : RatFunctor p) (X : CommaObj p F) : AbGrp where
  carrier := { pair : X.locMod.carrier × X.invMod.carrier //
    X.glue.toFun pair.1 = (F.unit X.invMod).toFun pair.2 }
  zero := ⟨(X.locMod.zero, X.invMod.zero), by rw [abHom_map_zero, abHom_map_zero]⟩
  add a b := ⟨(X.locMod.add a.1.1 b.1.1, X.invMod.add a.1.2 b.1.2), by
    rw [X.glue.map_add, (F.unit X.invMod).map_add, a.2, b.2]⟩
  neg a := ⟨(X.locMod.neg a.1.1, X.invMod.neg a.1.2), by
    rw [abHom_map_neg, abHom_map_neg, a.2]⟩
  add_assoc a b c := Subtype.ext (Prod.ext (X.locMod.add_assoc _ _ _) (X.invMod.add_assoc _ _ _))
  zero_add a := Subtype.ext (Prod.ext (X.locMod.zero_add _) (X.invMod.zero_add _))
  add_zero a := Subtype.ext (Prod.ext (X.locMod.add_zero _) (X.invMod.add_zero _))
  add_left_neg a := Subtype.ext (Prod.ext (X.locMod.add_left_neg _) (X.invMod.add_left_neg _))
  add_comm a b := Subtype.ext (Prod.ext (X.locMod.add_comm _ _) (X.invMod.add_comm _ _))

private theorem nsmul_fiberProdAb {p : Nat} (F : RatFunctor p) (X : CommaObj p F)
    (k : Nat) (a : (fiberProdAb F X).carrier) :
    (nsmul (fiberProdAb F X) k a).1 =
      (nsmul X.locMod.toAbGrp k a.1.1, nsmul X.invMod.toAbGrp k a.1.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (X.locMod.add (nsmul (fiberProdAb F X) k a).1.1 a.1.1,
            X.invMod.add (nsmul (fiberProdAb F X) k a).1.2 a.1.2) = _
    rw [ih]
    rfl

private def fiberProdFst {p : Nat} (F : RatFunctor p) (X : CommaObj p F) :
    AbHom (fiberProdAb F X) X.locMod.toAbGrp where
  toFun a := a.1.1
  map_add _ _ := rfl

private def fiberProdSnd {p : Nat} (F : RatFunctor p) (X : CommaObj p F) :
    AbHom (fiberProdAb F X) X.invMod.toAbGrp where
  toFun a := a.1.2
  map_add _ _ := rfl

private theorem fiberProdAb_isFiberProd {p : Nat} (F : RatFunctor p) (X : CommaObj p F) :
    IsFiberProd p F X (fiberProdAb F X) (fiberProdFst F X) (fiberProdSnd F X) := by
  refine ⟨abHom_ext fun a => a.2, ?_⟩
  intro T g₁ g₂ hcomm
  let u : AbHom T (fiberProdAb F X) := {
    toFun := fun t => ⟨(g₁.toFun t, g₂.toFun t), congrArg (fun h => h.toFun t) hcomm⟩
    map_add := fun t₁ t₂ => Subtype.ext (Prod.ext (g₁.map_add t₁ t₂) (g₂.map_add t₁ t₂))
  }
  refine ⟨u, ⟨rfl, rfl⟩, ?_⟩
  intro u' ⟨h1, h2⟩
  apply abHom_ext; intro t; apply Subtype.ext; apply Prod.ext
  · exact congrArg (fun h => h.toFun t) h1
  · exact congrArg (fun h => h.toFun t) h2

/-- Transport an `IsFiberProd` along an `IsAbIso`. -/
private theorem isFiberProd_of_iso {p : Nat} {F : RatFunctor p} {X : CommaObj p F}
    {A B : AbGrp} {π₁ : AbHom B X.locMod.toAbGrp} {π₂ : AbHom B X.invMod.toAbGrp}
    (hB : IsFiberProd p F X B π₁ π₂)
    (e : AbHom A B) (he : IsAbIso e) :
    IsFiberProd p F X A (AbHom.comp π₁ e) (AbHom.comp π₂ e) := by
  obtain ⟨eInv, he1, he2⟩ := he
  refine ⟨by rw [← abHom_comp_assoc, hB.1, abHom_comp_assoc], ?_⟩
  intro T g₁ g₂ hcomm
  obtain ⟨u, ⟨hu1, hu2⟩, hu_uniq⟩ := hB.2 T g₁ g₂ hcomm
  refine ⟨AbHom.comp eInv u, ?_, ?_⟩
  · constructor
    · rw [abHom_comp_assoc, ← abHom_comp_assoc e eInv u, he2, abHom_id_comp, hu1]
    · rw [abHom_comp_assoc, ← abHom_comp_assoc e eInv u, he2, abHom_id_comp, hu2]
  · intro v ⟨hv1, hv2⟩
    have hv : AbHom.comp e v = u := hu_uniq (AbHom.comp e v) ⟨hv1, hv2⟩
    rw [← hv, ← abHom_comp_assoc, he1, abHom_id_comp]

private def canonPhi {p : Nat} (F : RatFunctor p)
    (Lp : LocAtPFunctor p) (Li : LocInvPFunctor p) (A : AbGrp) : CommaObj p F :=
  ⟨Lp.obj A, Li.obj A,
   Lp.extend A ((F.obj (Li.obj A)).toZModP p) (AbHom.comp (F.unit (Li.obj A)) (Li.unit A))⟩

private def canonUnitToFiber {p : Nat} (F : RatFunctor p)
    (Lp : LocAtPFunctor p) (Li : LocInvPFunctor p) (A : AbGrp) :
    AbHom A (fiberProdAb F (canonPhi F Lp Li A)) where
  toFun a := ⟨((Lp.unit A).toFun a, (Li.unit A).toFun a),
    congrArg (fun h => h.toFun a)
      (Lp.extend_unit A ((F.obj (Li.obj A)).toZModP p) (AbHom.comp (F.unit (Li.obj A)) (Li.unit A)))⟩
  map_add a b := Subtype.ext (Prod.ext ((Lp.unit A).map_add a b) ((Li.unit A).map_add a b))

/-- Explicit `AbIso` from `A` to `fiberProdAb F (canonPhi F Lp Li A)`. -/
private theorem unit_is_iso_build {p : Nat} (hp : IsPrime p) (F : RatFunctor p)
    (Lp : LocAtPFunctor p) (Li : LocInvPFunctor p) (A : AbGrp) :
    IsAbIso (canonUnitToFiber F Lp Li A) := by
  let X := canonPhi F Lp Li A
  let η := canonUnitToFiber F Lp Li A
  let Lp0 := buildLocAtPFunctor p hp
  let Li0 := buildLocInvPFunctor p hp
  let SAt := multSubAtP p hp
  let SInv := multSubInvP p hp
  let toAt0 : AbHom (Lp.obj A).toAbGrp (Lp0.obj A).toAbGrp := Lp.extend A (Lp0.obj A) (Lp0.unit A)
  let ofAt0 : AbHom (Lp0.obj A).toAbGrp (Lp.obj A).toAbGrp := Lp0.extend A (Lp.obj A) (Lp.unit A)
  have hAt1 : AbHom.comp ofAt0 toAt0 = AbHom.id (Lp.obj A).toAbGrp :=
    Eq.trans (Lp.extend_unique A (Lp.obj A) (Lp.unit A) _
        (by rw [abHom_comp_assoc, Lp.extend_unit, Lp0.extend_unit]))
      (Lp.extend_unique A (Lp.obj A) (Lp.unit A) _ rfl).symm
  let toInv0 : AbHom (Li.obj A).toAbGrp (Li0.obj A).toAbGrp := Li.extend A (Li0.obj A) (Li0.unit A)
  let ofInv0 : AbHom (Li0.obj A).toAbGrp (Li.obj A).toAbGrp := Li0.extend A (Li.obj A) (Li.unit A)
  have hInv1 : AbHom.comp ofInv0 toInv0 = AbHom.id (Li.obj A).toAbGrp :=
    Eq.trans (Li.extend_unique A (Li.obj A) (Li.unit A) _
        (by rw [abHom_comp_assoc, Li.extend_unit, Li0.extend_unit]))
      (Li.extend_unique A (Li.obj A) (Li.unit A) _ rfl).symm
  let Q0 : QMod := {
    toAbGrp := locAbGrp A multSubPos
    divPos := fun d hd => locDiv A multSubPos d hd
    nsmul_divPos := fun d hd => nsmul_locDiv A multSubPos d hd
    divPos_nsmul := fun d hd => locDiv_nsmul A multSubPos d hd
  }
  let qUnit : AbHom A Q0.toAbGrp := locUnit A multSubPos
  let Q0Inv : ZInvP p := {
    toAbGrp := Q0.toAbGrp
    divP := Q0.divPos p (by have := hp.1; omega)
    nsmul_divP := Q0.nsmul_divPos p (by have := hp.1; omega)
    divP_nsmul := Q0.divPos_nsmul p (by have := hp.1; omega)
  }
  let invToQ0 : AbHom (Li.obj A).toAbGrp Q0.toAbGrp := Li.extend A Q0Inv qUnit
  let ratToQ0 : AbHom (F.obj (Li.obj A)).toAbGrp Q0.toAbGrp := F.extend (Li.obj A) Q0 invToQ0
  let at0ToQ0 : AbHom (Lp0.obj A).toAbGrp Q0.toAbGrp := Lp0.extend A (Q0.toZModP p) qUnit
  have hAtQ : AbHom.comp ratToQ0 (AbHom.comp X.glue ofAt0) = at0ToQ0 := by
    apply Lp0.extend_unique A (Q0.toZModP p) qUnit
    apply abHom_ext; intro a
    have h1 := congrArg (fun h => h.toFun a) (Lp0.extend_unit A (Lp.obj A) (Lp.unit A))
    have h2 := congrArg (fun h => h.toFun a)
      (Lp.extend_unit A ((F.obj (Li.obj A)).toZModP p) (AbHom.comp (F.unit (Li.obj A)) (Li.unit A)))
    have h3 := congrArg (fun h => h.toFun ((Li.unit A).toFun a)) (F.extend_unit (Li.obj A) Q0 invToQ0)
    have h4 := congrArg (fun h => h.toFun a) (Li.extend_unit A Q0Inv qUnit)
    exact Eq.trans (congrArg (fun x => ratToQ0.toFun (X.glue.toFun x)) h1)
      (Eq.trans (congrArg ratToQ0.toFun h2) (Eq.trans h3 h4))
  let inv0ToQ0 : AbHom (Li0.obj A).toAbGrp Q0.toAbGrp := Li0.extend A Q0Inv qUnit
  have hInvQ : AbHom.comp ratToQ0 (AbHom.comp (F.unit (Li.obj A)) ofInv0) = inv0ToQ0 := by
    apply Li0.extend_unique A Q0Inv qUnit
    rw [abHom_comp_assoc, abHom_comp_assoc, Li0.extend_unit, ← abHom_comp_assoc ratToQ0,
      F.extend_unit, Li.extend_unit]
  have hAtQ_mk : ∀ (a : A.carrier) (s : { s : Nat // SAt.mem s }),
      at0ToQ0.toFun (Quotient.mk (locSetoid A SAt) (a, s)) =
        Quotient.mk (locSetoid A multSubPos) (a, ⟨s.val, s.2.1⟩) := by
    intro a s
    change Q0.divPos s.val s.2.1 (qUnit.toFun a) = _
    apply Quotient.sound
    refine ⟨1, Nat.le_refl 1, ?_⟩
    simp only [Nat.one_mul, Nat.mul_one]
  have hInvQ_mk : ∀ (a : A.carrier) (s : { s : Nat // SInv.mem s }),
      inv0ToQ0.toFun (Quotient.mk (locSetoid A SInv) (a, s)) =
        Quotient.mk (locSetoid A multSubPos) (a, ⟨s.val, SInv.pos s.val s.2⟩) := by
    intro a s
    apply nsmul_qMod_inj Q0 (SInv.pos s.val s.2)
    let qs : (Li0.obj A).carrier := Quotient.mk (locSetoid A SInv) (a, s)
    have hns : nsmul (Li0.obj A).toAbGrp s.val qs =
        Quotient.mk (locSetoid A SInv) (nsmul A s.val a, s) := nsmul_locAbGrp A SInv s.val (a, s)
    have heq1 : Quotient.mk (locSetoid A SInv) (nsmul A s.val a, s) = (Li0.unit A).toFun a := by
      apply Quotient.sound
      refine ⟨1, SInv.one_mem, ?_⟩
      simp only [Nat.one_mul, nsmul_one]
    rw [← abHom_map_nsmul inv0ToQ0 s.val qs, hns, heq1]
    have hu := congrArg (fun h => h.toFun a) (Li0.extend_unit A Q0Inv qUnit)
    change (AbHom.comp inv0ToQ0 (Li0.unit A)).toFun a = _
    rw [hu, nsmul_locAbGrp]
    apply Quotient.sound
    refine ⟨1, Nat.le_refl 1, ?_⟩
    simp only [Nat.one_mul, nsmul_one]
  have hη_inj : ∀ a₁ a₂ : A.carrier, η.toFun a₁ = η.toFun a₂ → a₁ = a₂ := by
    intro a₁ a₂ heq
    have h1 : (Lp0.unit A).toFun a₁ = (Lp0.unit A).toFun a₂ := by
      have := congrArg (fun x => toAt0.toFun x.1.1) heq
      have hu1 := congrArg (fun h => h.toFun a₁) (Lp.extend_unit A (Lp0.obj A) (Lp0.unit A))
      have hu2 := congrArg (fun h => h.toFun a₂) (Lp.extend_unit A (Lp0.obj A) (Lp0.unit A))
      exact Eq.trans hu1.symm (Eq.trans this hu2)
    have h2 : (Li0.unit A).toFun a₁ = (Li0.unit A).toFun a₂ := by
      have := congrArg (fun x => toInv0.toFun x.1.2) heq
      have hu1 := congrArg (fun h => h.toFun a₁) (Li.extend_unit A (Li0.obj A) (Li0.unit A))
      have hu2 := congrArg (fun h => h.toFun a₂) (Li.extend_unit A (Li0.obj A) (Li0.unit A))
      exact Eq.trans hu1.symm (Eq.trans this hu2)
    obtain ⟨s, hs, hsa⟩ := Quotient.exact h1
    obtain ⟨pk, hpk, hpka⟩ := Quotient.exact h2
    simp only [Nat.mul_one] at hsa hpka
    obtain ⟨k, rfl⟩ := hpk
    have hcop : Nat.gcd s (p ^ k) = 1 := gcd_pow_coprime hs.2 k
    obtain ⟨u, v, huv⟩ := bezout_coprime hcop
    have hz1 : zsmul A (s : Int) (A.add a₁ (A.neg a₂)) = A.zero := by
      change nsmul A s (A.add a₁ (A.neg a₂)) = A.zero
      rw [nsmul_add_elem, nsmul_neg, hsa, ab_add_right_neg]
    have hz2 : zsmul A ((p ^ k : Nat) : Int) (A.add a₁ (A.neg a₂)) = A.zero := by
      change nsmul A (p ^ k) (A.add a₁ (A.neg a₂)) = A.zero
      rw [nsmul_add_elem, nsmul_neg, hpka, ab_add_right_neg]
    have hdiff : zsmul A 1 (A.add a₁ (A.neg a₂)) = A.zero := by
      rw [← huv, zsmul_add_int, Int.mul_comm u (s : Int), Int.mul_comm v ((p ^ k : Nat) : Int),
        zsmul_mul_int, zsmul_mul_int, hz1, hz2, zsmul_zero_elem, zsmul_zero_elem, A.zero_add]
    rw [zsmul_one] at hdiff
    exact ab_sub_eq_zero A hdiff
  have hη_surj : ∀ y : (fiberProdAb F X).carrier, ∃ a : A.carrier, η.toFun a = y := by
    intro y
    let q1 : Quotient (locSetoid A SAt) := toAt0.toFun y.1.1
    let q2 : Quotient (locSetoid A SInv) := toInv0.toFun y.1.2
    have hqeq : at0ToQ0.toFun q1 = inv0ToQ0.toFun q2 := by
      rw [← hAtQ, ← hInvQ]
      change ratToQ0.toFun (X.glue.toFun ((AbHom.comp ofAt0 toAt0).toFun y.1.1)) =
        ratToQ0.toFun ((F.unit (Li.obj A)).toFun ((AbHom.comp ofInv0 toInv0).toFun y.1.2))
      rw [hAt1, hInv1]
      exact congrArg ratToQ0.toFun y.2
    have hq1_ex : ∃ x₁, q1 = Quotient.mk (locSetoid A SAt) x₁ :=
      Quotient.inductionOn q1 fun x₁ => ⟨x₁, rfl⟩
    have hq2_ex : ∃ x₂, q2 = Quotient.mk (locSetoid A SInv) x₂ :=
      Quotient.inductionOn q2 fun x₂ => ⟨x₂, rfl⟩
    obtain ⟨⟨a₁, s⟩, hq1⟩ := hq1_ex
    obtain ⟨⟨a₂, pk⟩, hq2⟩ := hq2_ex
    rw [hq1, hq2] at hqeq
    have hq_eq : Quotient.mk (locSetoid A multSubPos) (a₁, ⟨s.val, s.2.1⟩) =
        Quotient.mk (locSetoid A multSubPos) (a₂, ⟨pk.val, SInv.pos pk.val pk.2⟩) := by
      rw [← hAtQ_mk, ← hInvQ_mk]
      exact hqeq
    obtain ⟨d, hd, hdeq⟩ := Quotient.exact hq_eq
    obtain ⟨r, t, ht1, htg, rfl⟩ := factor_prime_pow hp hd
    obtain ⟨k, hpk⟩ := pk.2
    let s' := t * s.val
    let k' := k + r
    let b₁ := nsmul A t a₁
    let b₂ := nsmul A (p ^ r) a₂
    have hs'_cop : Nat.gcd s' p = 1 := gcd_mul_prime hp htg s.2.2
    have hrel_b : nsmul A (p ^ k') b₁ = nsmul A s' b₂ := by
      dsimp only [s', k', b₁, b₂]
      rw [← nsmul_mul_nat, ← nsmul_mul_nat]
      have hL : t * p ^ (k + r) = p ^ r * t * pk.val := by
        rw [hpk, Nat.pow_add, Nat.mul_comm t (p ^ k * p ^ r), Nat.mul_comm (p ^ k) (p ^ r),
          Nat.mul_assoc, Nat.mul_comm (p ^ k) t, ← Nat.mul_assoc]
      have hR : p ^ r * (t * s.val) = p ^ r * t * s.val := (Nat.mul_assoc _ _ _).symm
      rw [hL, hR]
      exact hdeq
    obtain ⟨u, v, huv⟩ := bezout_coprime (gcd_pow_coprime hs'_cop k')
    let a := A.add (zsmul A u b₁) (zsmul A v b₂)
    have h1 : nsmul A s' a = b₁ := by
      have hsm : nsmul A s' a = zsmul A (s' : Int) a := rfl
      have hL : zsmul A (s' : Int) (zsmul A u b₁) = zsmul A (u * (s' : Int)) b₁ :=
        (zsmul_mul_int A u (s' : Int) b₁).symm
      have hR : zsmul A (s' : Int) (zsmul A v b₂) = zsmul A v (nsmul A s' b₂) := by
        rw [← zsmul_mul_int, Int.mul_comm v (s' : Int), zsmul_mul_int]; rfl
      rw [hsm, zsmul_add_elem, hL, hR, ← hrel_b]
      change A.add (zsmul A (u * (s' : Int)) b₁) (zsmul A v (zsmul A ((p ^ k' : Nat) : Int) b₁)) = b₁
      rw [← zsmul_mul_int, Int.mul_comm ((p ^ k' : Nat) : Int) v, ← zsmul_add_int, huv, zsmul_one]
    have h2 : nsmul A (p ^ k') a = b₂ := by
      have hsm : nsmul A (p ^ k') a = zsmul A ((p ^ k' : Nat) : Int) a := rfl
      have hL : zsmul A ((p ^ k' : Nat) : Int) (zsmul A u b₁) = zsmul A u (nsmul A (p ^ k') b₁) := by
        rw [← zsmul_mul_int, Int.mul_comm u ((p ^ k' : Nat) : Int), zsmul_mul_int]; rfl
      have hR : zsmul A ((p ^ k' : Nat) : Int) (zsmul A v b₂) = zsmul A (v * ((p ^ k' : Nat) : Int)) b₂ :=
        (zsmul_mul_int A v ((p ^ k' : Nat) : Int) b₂).symm
      rw [hsm, zsmul_add_elem, hL, hR, hrel_b]
      change A.add (zsmul A u (zsmul A (s' : Int) b₂)) (zsmul A (v * ((p ^ k' : Nat) : Int)) b₂) = b₂
      rw [← zsmul_mul_int, Int.mul_comm (s' : Int) u, ← zsmul_add_int, huv, zsmul_one]
    refine ⟨a, Subtype.ext (Prod.ext ?_ ?_)⟩
    · have hqAt : (Lp0.unit A).toFun a = q1 := by
        rw [hq1]
        apply Quotient.sound
        refine ⟨t, ⟨ht1, htg⟩, ?_⟩
        rw [Nat.mul_one]
        exact h1
      have := congrArg ofAt0.toFun hqAt
      have hu1 := congrArg (fun h => h.toFun a) (Lp0.extend_unit A (Lp.obj A) (Lp.unit A))
      have hu2 := congrArg (fun h => h.toFun y.1.1) hAt1
      exact Eq.trans hu1.symm (Eq.trans this hu2)
    · have hqInv : (Li0.unit A).toFun a = q2 := by
        rw [hq2]
        apply Quotient.sound
        refine ⟨p ^ r, ⟨r, rfl⟩, ?_⟩
        rw [Nat.mul_one, hpk]
        have hm : p ^ r * p ^ k = p ^ k' := by rw [Nat.mul_comm, ← Nat.pow_add]
        rw [hm]
        exact h2
      have := congrArg ofInv0.toFun hqInv
      have hu1 := congrArg (fun h => h.toFun a) (Li0.extend_unit A (Li.obj A) (Li.unit A))
      have hu2 := congrArg (fun h => h.toFun y.1.2) hInv1
      exact Eq.trans hu1.symm (Eq.trans this hu2)
  let inv : AbHom (fiberProdAb F X) A := {
    toFun := fun y => Classical.choose (hη_surj y)
    map_add := fun y₁ y₂ => by
      apply hη_inj
      rw [η.map_add, Classical.choose_spec (hη_surj ((fiberProdAb F X).add y₁ y₂)),
        Classical.choose_spec (hη_surj y₁), Classical.choose_spec (hη_surj y₂)]
  }
  refine ⟨inv, ?_, ?_⟩
  · apply abHom_ext; intro a; apply hη_inj; exact Classical.choose_spec (hη_surj (η.toFun a))
  · apply abHom_ext; intro y; exact Classical.choose_spec (hη_surj y)

/-- Counit isomorphism `canonPhi F Lp Li (fiberProdAb F X) ≃ X` for any universal `X`. -/
private theorem counit_is_iso {p : Nat} (hp : IsPrime p) (F : RatFunctor p)
    (Lp : LocAtPFunctor p) (Li : LocInvPFunctor p)
    (X : CommaObj p F) (hX : IsUniversalObj p F X) :
    ∃ ε : CommaHom p F (canonPhi F Lp Li (fiberProdAb F X)) X, IsCommaIso ε := by
  let A := fiberProdAb F X
  let ΦA := canonPhi F Lp Li A
  let π₁ := fiberProdFst F X
  let π₂ := fiberProdSnd F X
  let εLoc : AbHom (Lp.obj A).toAbGrp X.locMod.toAbGrp := Lp.extend A X.locMod π₁
  let εInv : AbHom (Li.obj A).toAbGrp X.invMod.toAbGrp := Li.extend A X.invMod π₂
  have hεComm : AbHom.comp X.glue εLoc = AbHom.comp (F.map εInv) ΦA.glue := by
    have h1 : AbHom.comp (AbHom.comp X.glue εLoc) (Lp.unit A) = AbHom.comp X.glue π₁ := by
      rw [abHom_comp_assoc, Lp.extend_unit]
    have h2 : AbHom.comp (AbHom.comp (F.map εInv) ΦA.glue) (Lp.unit A) = AbHom.comp X.glue π₁ := by
      apply abHom_ext; intro a
      have hA := congrArg (fun h => h.toFun a)
        (Lp.extend_unit A ((F.obj (Li.obj A)).toZModP p) (AbHom.comp (F.unit (Li.obj A)) (Li.unit A)))
      have hB := congrArg (fun h => h.toFun ((Li.unit A).toFun a)) (F.map_unit εInv)
      have hC := congrArg (fun h => h.toFun a) (Li.extend_unit A X.invMod π₂)
      exact Eq.trans (congrArg (F.map εInv).toFun hA)
        (Eq.trans hB (Eq.trans (congrArg (F.unit X.invMod).toFun hC) a.2.symm))
    exact Eq.trans (Lp.extend_unique A ((F.obj X.invMod).toZModP p) _ _ h1)
      (Lp.extend_unique A ((F.obj X.invMod).toZModP p) _ _ h2).symm
  let ε : CommaHom p F ΦA X := ⟨εLoc, εInv, hεComm⟩
  let Lp0 := buildLocAtPFunctor p hp
  let Li0 := buildLocInvPFunctor p hp
  let SAt := multSubAtP p hp
  let SInv := multSubInvP p hp
  let ofAt0 : AbHom (Lp0.obj A).toAbGrp (Lp.obj A).toAbGrp := Lp0.extend A (Lp.obj A) (Lp.unit A)
  let toAt0 : AbHom (Lp.obj A).toAbGrp (Lp0.obj A).toAbGrp := Lp.extend A (Lp0.obj A) (Lp0.unit A)
  have hAt1 : AbHom.comp ofAt0 toAt0 = AbHom.id (Lp.obj A).toAbGrp :=
    Eq.trans (Lp.extend_unique A (Lp.obj A) (Lp.unit A) _
        (by rw [abHom_comp_assoc, Lp.extend_unit, Lp0.extend_unit]))
      (Lp.extend_unique A (Lp.obj A) (Lp.unit A) _ rfl).symm
  let ofInv0 : AbHom (Li0.obj A).toAbGrp (Li.obj A).toAbGrp := Li0.extend A (Li.obj A) (Li.unit A)
  let toInv0 : AbHom (Li.obj A).toAbGrp (Li0.obj A).toAbGrp := Li.extend A (Li0.obj A) (Li0.unit A)
  have hInv1 : AbHom.comp ofInv0 toInv0 = AbHom.id (Li.obj A).toAbGrp :=
    Eq.trans (Li.extend_unique A (Li.obj A) (Li.unit A) _
        (by rw [abHom_comp_assoc, Li.extend_unit, Li0.extend_unit]))
      (Li.extend_unique A (Li.obj A) (Li.unit A) _ rfl).symm
  let εLoc0 : AbHom (Lp0.obj A).toAbGrp X.locMod.toAbGrp := AbHom.comp εLoc ofAt0
  have hεLoc0_eq : εLoc0 = Lp0.extend A X.locMod π₁ :=
    Lp0.extend_unique A X.locMod π₁ εLoc0
      (by rw [abHom_comp_assoc, Lp0.extend_unit, Lp.extend_unit])
  let εInv0 : AbHom (Li0.obj A).toAbGrp X.invMod.toAbGrp := AbHom.comp εInv ofInv0
  have hεInv0_eq : εInv0 = Li0.extend A X.invMod π₂ :=
    Li0.extend_unique A X.invMod π₂ εInv0
      (by rw [abHom_comp_assoc, Li0.extend_unit, Li.extend_unit])
  have hLoc0_inj : ∀ q₁ q₂ : (Lp0.obj A).carrier, εLoc0.toFun q₁ = εLoc0.toFun q₂ → q₁ = q₂ := by
    intro q₁ q₂ heq
    apply ab_sub_eq_zero (Lp0.obj A).toAbGrp
    have h0 : εLoc0.toFun ((Lp0.obj A).add q₁ ((Lp0.obj A).neg q₂)) = X.locMod.zero := by
      rw [εLoc0.map_add, abHom_map_neg, heq, ab_add_right_neg]
    let qd : Quotient (locSetoid A SAt) := (Lp0.obj A).add q₁ ((Lp0.obj A).neg q₂)
    change qd = (Lp0.obj A).zero
    change εLoc0.toFun qd = X.locMod.zero at h0
    revert h0
    refine Quotient.inductionOn qd fun ⟨a, s⟩ ha => ?_
    rw [hεLoc0_eq] at ha
    have ha1 : a.1.1 = X.locMod.zero := by
      have := congrArg (nsmul X.locMod.toAbGrp s.val) ha
      change nsmul X.locMod.toAbGrp s.val (X.locMod.divCoprime s.val s.2.1 s.2.2 a.1.1) =
        nsmul X.locMod.toAbGrp s.val X.locMod.zero at this
      rw [X.locMod.nsmul_divCoprime, nsmul_zero_elem] at this
      exact this
    have hm0 : (F.unit X.invMod).toFun a.1.2 = (F.obj X.invMod).zero := by
      rw [← a.2, ha1, abHom_map_zero]
    have hlocm0 : (locUnit X.invMod.toAbGrp multSubPos).toFun a.1.2 =
        (locAbGrp X.invMod.toAbGrp multSubPos).zero := by
      have hr := congrArg (ratToLoc F X.invMod).toFun hm0
      rw [abHom_map_zero] at hr
      have hu := congrArg (fun h => h.toFun a.1.2)
        (F.extend_unit X.invMod ((buildRatFunctor p).obj X.invMod) (locUnit X.invMod.toAbGrp multSubPos))
      exact Eq.trans hu.symm hr
    obtain ⟨d, hd, hdm⟩ := Quotient.exact hlocm0
    rw [Nat.mul_one, nsmul_zero_elem] at hdm
    obtain ⟨r, t, ht1, htg, rfl⟩ := factor_prime_pow hp hd
    rw [nsmul_mul_nat] at hdm
    have htm : nsmul X.invMod.toAbGrp t a.1.2 = X.invMod.zero := by
      apply nsmul_zInvP_pow_inj X.invMod r
      rw [nsmul_mul_comm, hdm, nsmul_zero_elem]
    apply Quotient.sound
    refine ⟨t, ⟨ht1, htg⟩, ?_⟩
    rw [Nat.mul_one, nsmul_zero_elem]
    apply Subtype.ext
    rw [nsmul_fiberProdAb, ha1, nsmul_zero_elem, htm]
    rfl
  have hLoc0_surj : ∀ n : X.locMod.carrier, ∃ q : (Lp0.obj A).carrier, εLoc0.toFun q = n := by
    intro n
    let qloc := (ratToLoc F X.invMod).toFun (X.glue.toFun n)
    have hq : ∃ m : X.invMod.carrier, ∃ d : Nat, ∃ hd : 1 ≤ d,
        qloc = Quotient.mk (locSetoid X.invMod.toAbGrp multSubPos) (m, ⟨d, hd⟩) :=
      Quotient.inductionOn qloc fun ⟨m, ⟨d, hd⟩⟩ => ⟨m, d, hd, rfl⟩
    obtain ⟨m, d, hd, hmd⟩ := hq
    obtain ⟨r, t, ht1, htg, rfl⟩ := factor_prime_pow hp hd
    let m' := divPPow X.invMod r m
    have hglue_tn : X.glue.toFun (nsmul X.locMod.toAbGrp t n) = (F.unit X.invMod).toFun m' := by
      have h1 : (ratToLoc F X.invMod).toFun (X.glue.toFun (nsmul X.locMod.toAbGrp t n)) =
          (ratToLoc F X.invMod).toFun ((F.unit X.invMod).toFun m') := by
        rw [abHom_map_nsmul, abHom_map_nsmul]
        change nsmul (locAbGrp X.invMod.toAbGrp multSubPos) t qloc = _
        rw [hmd, nsmul_locAbGrp]
        have hu := congrArg (fun h => h.toFun m')
          (F.extend_unit X.invMod ((buildRatFunctor p).obj X.invMod) (locUnit X.invMod.toAbGrp multSubPos))
        refine Eq.trans ?_ hu.symm
        apply Quotient.sound
        refine ⟨1, Nat.le_refl 1, ?_⟩
        simp only [Nat.one_mul, Nat.mul_one]
        rw [nsmul_mul_nat, nsmul_divPPow, nsmul_one]
      have h2 := congrArg (locToRat F X.invMod).toFun h1
      have hl1 := congrArg (fun h => h.toFun (X.glue.toFun (nsmul X.locMod.toAbGrp t n)))
        (locToRat_ratToLoc F X.invMod)
      have hl2 := congrArg (fun h => h.toFun ((F.unit X.invMod).toFun m'))
        (locToRat_ratToLoc F X.invMod)
      exact Eq.trans hl1.symm (Eq.trans h2 hl2)
    let a : A.carrier := ⟨(nsmul X.locMod.toAbGrp t n, m'), hglue_tn⟩
    let qa : (Lp0.obj A).carrier := Quotient.mk (locSetoid A SAt) (a, ⟨t, ⟨ht1, htg⟩⟩)
    refine ⟨qa, ?_⟩
    rw [hεLoc0_eq]
    change X.locMod.divCoprime t ht1 htg (nsmul X.locMod.toAbGrp t n) = n
    exact X.locMod.divCoprime_nsmul t ht1 htg n
  let NQ : QMod := {
    toAbGrp := locAbGrp X.locMod.toAbGrp multSubPos
    divPos := fun d hd => locDiv X.locMod.toAbGrp multSubPos d hd
    nsmul_divPos := fun d hd => nsmul_locDiv X.locMod.toAbGrp multSubPos d hd
    divPos_nsmul := fun d hd => locDiv_nsmul X.locMod.toAbGrp multSubPos d hd
  }
  have hNQ_univ : IsLocQ X.locMod.toAbGrp NQ (locUnit X.locMod.toAbGrp multSubPos) :=
    fun V' g => ⟨locExtend X.locMod.toAbGrp V'.toAbGrp multSubPos V'.divPos V'.nsmul_divPos V'.divPos_nsmul g,
      locExtend_unit _ _ _ _ _ _ g,
      fun h hh => locExtend_unique _ _ _ _ _ _ g h hh⟩
  obtain ⟨hComp, hComp_unit, ⟨hCompInv, hCI1, hCI2⟩⟩ :=
    (part3_univ_iff_iso F X NQ (locUnit X.locMod.toAbGrp multSubPos) hNQ_univ).mp hX
  have hInv0_inj : ∀ q₁ q₂ : (Li0.obj A).carrier, εInv0.toFun q₁ = εInv0.toFun q₂ → q₁ = q₂ := by
    intro q₁ q₂ heq
    apply ab_sub_eq_zero (Li0.obj A).toAbGrp
    have h0 : εInv0.toFun ((Li0.obj A).add q₁ ((Li0.obj A).neg q₂)) = X.invMod.zero := by
      rw [εInv0.map_add, abHom_map_neg, heq, ab_add_right_neg]
    let qd : Quotient (locSetoid A SInv) := (Li0.obj A).add q₁ ((Li0.obj A).neg q₂)
    change qd = (Li0.obj A).zero
    change εInv0.toFun qd = X.invMod.zero at h0
    revert h0
    refine Quotient.inductionOn qd fun ⟨a, pk⟩ ha => ?_
    rw [hεInv0_eq] at ha
    have ha2 : a.1.2 = X.invMod.zero := by
      let qa : (Li0.obj A).carrier := Quotient.mk (locSetoid A SInv) (a, pk)
      have h1 : nsmul X.invMod.toAbGrp pk.val ((Li0.extend A X.invMod π₂).toFun qa) =
          nsmul X.invMod.toAbGrp pk.val X.invMod.zero := congrArg (nsmul X.invMod.toAbGrp pk.val) ha
      have hns : nsmul (Li0.obj A).toAbGrp pk.val qa = Quotient.mk (locSetoid A SInv) (nsmul A pk.val a, pk) := nsmul_locAbGrp A SInv pk.val (a, pk)
      rw [← abHom_map_nsmul (Li0.extend A X.invMod π₂) pk.val qa, hns, nsmul_zero_elem] at h1
      have hmk : Quotient.mk (locSetoid A SInv) (nsmul A pk.val a, pk) = (Li0.unit A).toFun a := by
        apply Quotient.sound
        refine ⟨1, SInv.one_mem, ?_⟩
        simp only [Nat.one_mul, nsmul_one]
      rw [hmk] at h1
      have hu := congrArg (fun h => h.toFun a) (Li0.extend_unit A X.invMod π₂)
      exact Eq.trans hu.symm h1
    have hn_q0 : (locUnit X.locMod.toAbGrp multSubPos).toFun a.1.1 = NQ.zero := by
      have hg0 : X.glue.toFun a.1.1 = (F.obj X.invMod).zero := by
        rw [a.2, ha2, abHom_map_zero]
      have h1 : hComp.toFun ((locUnit X.locMod.toAbGrp multSubPos).toFun a.1.1) =
          (F.obj X.invMod).zero := by
        have := congrArg (fun h => h.toFun a.1.1) hComp_unit
        exact Eq.trans this hg0
      have h2 := congrArg hCompInv.toFun h1
      rw [abHom_map_zero] at h2
      have h3 := congrArg (fun h => h.toFun ((locUnit X.locMod.toAbGrp multSubPos).toFun a.1.1)) hCI1
      exact Eq.trans h3.symm h2
    obtain ⟨d, hd, hdn⟩ := Quotient.exact hn_q0
    rw [Nat.mul_one, nsmul_zero_elem] at hdn
    obtain ⟨r, t, ht1, htg, rfl⟩ := factor_prime_pow hp hd
    rw [nsmul_mul_nat] at hdn
    have hpn : nsmul X.locMod.toAbGrp (p ^ r) a.1.1 = X.locMod.zero := by
      apply nsmul_zModP_inj X.locMod ht1 htg
      rw [hdn, nsmul_zero_elem]
    apply Quotient.sound
    refine ⟨p ^ r, ⟨r, rfl⟩, ?_⟩
    rw [Nat.mul_one, nsmul_zero_elem]
    apply Subtype.ext
    rw [nsmul_fiberProdAb, hpn, ha2, nsmul_zero_elem]
    rfl
  have hInv0_surj : ∀ m : X.invMod.carrier, ∃ q : (Li0.obj A).carrier, εInv0.toFun q = m := by
    intro m
    let qn := hCompInv.toFun ((F.unit X.invMod).toFun m)
    have hq : ∃ n : X.locMod.carrier, ∃ d : Nat, ∃ hd : 1 ≤ d,
        qn = Quotient.mk (locSetoid X.locMod.toAbGrp multSubPos) (n, ⟨d, hd⟩) :=
      Quotient.inductionOn qn fun ⟨n, ⟨d, hd⟩⟩ => ⟨n, d, hd, rfl⟩
    obtain ⟨n, d, hd, hnd⟩ := hq
    obtain ⟨r, t, ht1, htg, rfl⟩ := factor_prime_pow hp hd
    let n' := X.locMod.divCoprime t ht1 htg n
    have hglue_n' : X.glue.toFun n' = (F.unit X.invMod).toFun (nsmul X.invMod.toAbGrp (p ^ r) m) := by
      rw [abHom_map_nsmul]
      have hq_eq : (locUnit X.locMod.toAbGrp multSubPos).toFun n' =
          nsmul NQ.toAbGrp (p ^ r) qn := by
        rw [hnd, nsmul_locAbGrp]
        apply Quotient.sound
        refine ⟨1, Nat.le_refl 1, ?_⟩
        simp only [Nat.one_mul, Nat.mul_one, nsmul_one]
        rw [Nat.mul_comm (p ^ r) t, nsmul_mul_nat, X.locMod.nsmul_divCoprime]
      have h1 := congrArg hComp.toFun hq_eq
      rw [abHom_map_nsmul] at h1
      have h2 : hComp.toFun ((locUnit X.locMod.toAbGrp multSubPos).toFun n') = X.glue.toFun n' :=
        congrArg (fun h => h.toFun n') hComp_unit
      have h3 : hComp.toFun qn = (F.unit X.invMod).toFun m :=
        congrArg (fun h => h.toFun ((F.unit X.invMod).toFun m)) hCI2
      rw [← h2, h1, h3]
    let a : A.carrier := ⟨(n', nsmul X.invMod.toAbGrp (p ^ r) m), hglue_n'⟩
    let qa : (Li0.obj A).carrier := Quotient.mk (locSetoid A SInv) (a, ⟨p ^ r, ⟨r, rfl⟩⟩)
    refine ⟨qa, ?_⟩
    rw [hεInv0_eq]
    apply nsmul_zInvP_pow_inj X.invMod r
    have hns : nsmul (Li0.obj A).toAbGrp (p ^ r) qa = Quotient.mk (locSetoid A SInv) (nsmul A (p ^ r) a, ⟨p ^ r, ⟨r, rfl⟩⟩) := nsmul_locAbGrp A SInv (p ^ r) (a, ⟨p ^ r, ⟨r, rfl⟩⟩)
    rw [← abHom_map_nsmul (Li0.extend A X.invMod π₂) (p ^ r) qa, hns]
    have hmk : Quotient.mk (locSetoid A SInv) (nsmul A (p ^ r) a, ⟨p ^ r, ⟨r, rfl⟩⟩) =
        (Li0.unit A).toFun a := by
      apply Quotient.sound
      refine ⟨1, SInv.one_mem, ?_⟩
      simp only [Nat.one_mul, nsmul_one]
    rw [hmk]
    exact congrArg (fun h => h.toFun a) (Li0.extend_unit A X.invMod π₂)
  let invLoc0 : AbHom X.locMod.toAbGrp (Lp0.obj A).toAbGrp := {
    toFun := fun n => Classical.choose (hLoc0_surj n)
    map_add := fun n₁ n₂ => by
      apply hLoc0_inj
      rw [εLoc0.map_add, Classical.choose_spec (hLoc0_surj (X.locMod.add n₁ n₂)),
        Classical.choose_spec (hLoc0_surj n₁), Classical.choose_spec (hLoc0_surj n₂)]
  }
  have hL01 : AbHom.comp invLoc0 εLoc0 = AbHom.id (Lp0.obj A).toAbGrp :=
    abHom_ext fun q => hLoc0_inj _ _ (Classical.choose_spec (hLoc0_surj (εLoc0.toFun q)))
  have hL02 : AbHom.comp εLoc0 invLoc0 = AbHom.id X.locMod.toAbGrp :=
    abHom_ext fun n => Classical.choose_spec (hLoc0_surj n)
  let invInv0 : AbHom X.invMod.toAbGrp (Li0.obj A).toAbGrp := {
    toFun := fun m => Classical.choose (hInv0_surj m)
    map_add := fun m₁ m₂ => by
      apply hInv0_inj
      rw [εInv0.map_add, Classical.choose_spec (hInv0_surj (X.invMod.add m₁ m₂)),
        Classical.choose_spec (hInv0_surj m₁), Classical.choose_spec (hInv0_surj m₂)]
  }
  have hI01 : AbHom.comp invInv0 εInv0 = AbHom.id (Li0.obj A).toAbGrp :=
    abHom_ext fun q => hInv0_inj _ _ (Classical.choose_spec (hInv0_surj (εInv0.toFun q)))
  have hI02 : AbHom.comp εInv0 invInv0 = AbHom.id X.invMod.toAbGrp :=
    abHom_ext fun m => Classical.choose_spec (hInv0_surj m)
  let invLoc : AbHom X.locMod.toAbGrp (Lp.obj A).toAbGrp := AbHom.comp ofAt0 invLoc0
  let invInv : AbHom X.invMod.toAbGrp (Li.obj A).toAbGrp := AbHom.comp ofInv0 invInv0
  have hLoc1 : AbHom.comp invLoc εLoc = AbHom.id (Lp.obj A).toAbGrp := by
    calc AbHom.comp (AbHom.comp ofAt0 invLoc0) εLoc
        = AbHom.comp ofAt0 (AbHom.comp invLoc0 (AbHom.comp εLoc (AbHom.comp ofAt0 toAt0))) := by
          rw [hAt1, abHom_comp_id]; rfl
      _ = AbHom.comp ofAt0 (AbHom.comp (AbHom.comp invLoc0 εLoc0) toAt0) := rfl
      _ = AbHom.comp ofAt0 toAt0 := by rw [hL01, abHom_id_comp]
      _ = AbHom.id (Lp.obj A).toAbGrp := hAt1
  have hLoc2 : AbHom.comp εLoc invLoc = AbHom.id X.locMod.toAbGrp := hL02
  have hInv1' : AbHom.comp invInv εInv = AbHom.id (Li.obj A).toAbGrp := by
    calc AbHom.comp (AbHom.comp ofInv0 invInv0) εInv
        = AbHom.comp ofInv0 (AbHom.comp invInv0 (AbHom.comp εInv (AbHom.comp ofInv0 toInv0))) := by
          rw [hInv1, abHom_comp_id]; rfl
      _ = AbHom.comp ofInv0 (AbHom.comp (AbHom.comp invInv0 εInv0) toInv0) := rfl
      _ = AbHom.comp ofInv0 toInv0 := by rw [hI01, abHom_id_comp]
      _ = AbHom.id (Li.obj A).toAbGrp := hInv1
  have hInv2' : AbHom.comp εInv invInv = AbHom.id X.invMod.toAbGrp := hI02
  let εInvComma : CommaHom p F X ΦA := {
    locMap := invLoc
    invMap := invInv
    comm := by
      have h1 : AbHom.comp (F.map εInv) (AbHom.comp ΦA.glue invLoc) = X.glue := by
        apply abHom_ext; intro n
        have hA := congrArg (fun h => h.toFun (invLoc.toFun n)) hεComm
        have hB := congrArg (fun h => h.toFun n) hLoc2
        exact Eq.trans hA.symm (congrArg X.glue.toFun hB)
      have h2 := congrArg (AbHom.comp (F.map invInv)) h1
      rw [← abHom_comp_assoc, ← F.map_comp, hInv1', F.map_id, abHom_id_comp] at h2
      exact h2
  }
  exact ⟨ε, ⟨εInvComma, commaHom_ext hLoc1 hInv1', commaHom_ext hLoc2 hInv2'⟩⟩

private theorem canonPhi_isUniversal {p : Nat} (hp : IsPrime p) (F : RatFunctor p)
    (Lp : LocAtPFunctor p) (Li : LocInvPFunctor p) (A : AbGrp) :
    IsUniversalObj p F (canonPhi F Lp Li A) := by
  intro V' g
  let gA : AbHom A V'.toAbGrp := AbHom.comp g (Lp.unit A)
  let V'Inv : ZInvP p := {
    toAbGrp := V'.toAbGrp
    divP := V'.divPos p (by have := hp.1; omega)
    nsmul_divP := V'.nsmul_divPos p (by have := hp.1; omega)
    divP_nsmul := V'.divPos_nsmul p (by have := hp.1; omega)
  }
  let hInv : AbHom (Li.obj A).toAbGrp V'.toAbGrp := Li.extend A V'Inv gA
  let h : AbHom (F.obj (Li.obj A)).toAbGrp V'.toAbGrp := F.extend (Li.obj A) V' hInv
  have hgl : AbHom.comp (canonPhi F Lp Li A).glue (Lp.unit A) =
      AbHom.comp (F.unit (Li.obj A)) (Li.unit A) :=
    Lp.extend_unit A ((F.obj (Li.obj A)).toZModP p) (AbHom.comp (F.unit (Li.obj A)) (Li.unit A))
  have hh : AbHom.comp h (canonPhi F Lp Li A).glue = g := by
    have h1 : AbHom.comp (AbHom.comp h (canonPhi F Lp Li A).glue) (Lp.unit A) = gA := by
      apply abHom_ext; intro a
      have hA := congrArg (fun f => f.toFun a) hgl
      have hB := congrArg (fun f => f.toFun ((Li.unit A).toFun a)) (F.extend_unit (Li.obj A) V' hInv)
      have hC := congrArg (fun f => f.toFun a) (Li.extend_unit A V'Inv gA)
      exact Eq.trans (congrArg h.toFun hA) (Eq.trans hB hC)
    exact Eq.trans (Lp.extend_unique A (V'.toZModP p) gA _ h1)
      (Lp.extend_unique A (V'.toZModP p) gA _ rfl).symm
  refine ⟨h, hh, ?_⟩
  intro h' hh'
  have h'u : AbHom.comp h' (F.unit (Li.obj A)) = hInv := by
    apply Li.extend_unique A V'Inv gA
    apply abHom_ext; intro a
    have hA := congrArg (fun f => f.toFun a) hgl
    have hB := congrArg (fun f => f.toFun ((Lp.unit A).toFun a)) hh'
    exact Eq.trans (congrArg h'.toFun hA.symm) hB
  exact F.extend_unique (Li.obj A) V' hInv h' h'u

private theorem part4_flat_descent {p : Nat} (hp : IsPrime p) (F : RatFunctor p)
    (Lp : LocAtPFunctor p) (Li : LocInvPFunctor p) :
    ∃ Φ : AbGrp → CommaObj p F,
      (∀ A, (Φ A).locMod = Lp.obj A ∧ (Φ A).invMod = Li.obj A ∧
        ∃ eLoc : (Φ A).locMod = Lp.obj A, ∃ eInv : (Φ A).invMod = Li.obj A,
          ∀ a : A.carrier,
            (Φ A).glue.toFun (eLoc ▸ (Lp.unit A).toFun a) =
            (F.unit (Φ A).invMod).toFun (eInv ▸ (Li.unit A).toFun a)) ∧
      (∀ A, IsUniversalObj p F (Φ A)) ∧
      (∀ A B, Nonempty (AbHom A B ≃ CommaHom p F (Φ A) (Φ B))) ∧
      (∀ A, ∃ (π₁ : AbHom A (Φ A).locMod.toAbGrp) (π₂ : AbHom A (Φ A).invMod.toAbGrp),
        IsFiberProd p F (Φ A) A π₁ π₂) ∧
      (∀ (X : CommaObj p F), IsUniversalObj p F X →
        ∃ (A : AbGrp) (π₁ : AbHom A X.locMod.toAbGrp) (π₂ : AbHom A X.invMod.toAbGrp),
          IsFiberProd p F X A π₁ π₂ ∧
          ∃ ε : CommaHom p F (Φ A) X, IsCommaIso ε) := by
  let Φ := canonPhi F Lp Li
  have hFib : ∀ A, IsFiberProd p F (Φ A) A (Lp.unit A) (Li.unit A) := fun A =>
    isFiberProd_of_iso (fiberProdAb_isFiberProd F (Φ A))
      (canonUnitToFiber F Lp Li A) (unit_is_iso_build hp F Lp Li A)
  refine ⟨Φ, ?_, canonPhi_isUniversal hp F Lp Li, ?_, ?_, ?_⟩
  · intro A
    exact ⟨rfl, rfl, rfl, rfl, fun a =>
      congrArg (fun h => h.toFun a)
        (Lp.extend_unit A ((F.obj (Li.obj A)).toZModP p) (AbHom.comp (F.unit (Li.obj A)) (Li.unit A)))⟩
  · intro A B
    have hcomm_map : ∀ f : AbHom A B,
        AbHom.comp (Φ B).glue (Lp.map f) = AbHom.comp (F.map (Li.map f)) (Φ A).glue := by
      intro f
      have hglA : AbHom.comp (Φ A).glue (Lp.unit A) = AbHom.comp (F.unit (Li.obj A)) (Li.unit A) :=
        Lp.extend_unit A ((F.obj (Li.obj A)).toZModP p) _
      have hglB : AbHom.comp (Φ B).glue (Lp.unit B) = AbHom.comp (F.unit (Li.obj B)) (Li.unit B) :=
        Lp.extend_unit B ((F.obj (Li.obj B)).toZModP p) _
      have h1 : AbHom.comp (AbHom.comp (Φ B).glue (Lp.map f)) (Lp.unit A) =
          AbHom.comp (F.unit (Li.obj B)) (AbHom.comp (Li.unit B) f) := by
        apply abHom_ext; intro a
        have hA := congrArg (fun k => k.toFun a) (Lp.map_unit f)
        have hB := congrArg (fun k => k.toFun (f.toFun a)) hglB
        exact Eq.trans (congrArg (Φ B).glue.toFun hA) hB
      have h2 : AbHom.comp (AbHom.comp (F.map (Li.map f)) (Φ A).glue) (Lp.unit A) =
          AbHom.comp (F.unit (Li.obj B)) (AbHom.comp (Li.unit B) f) := by
        apply abHom_ext; intro a
        have hA := congrArg (fun k => k.toFun a) hglA
        have hB := congrArg (fun k => k.toFun ((Li.unit A).toFun a)) (F.map_unit (Li.map f))
        have hC := congrArg (fun k => k.toFun a) (Li.map_unit f)
        exact Eq.trans (congrArg (F.map (Li.map f)).toFun hA)
          (Eq.trans hB (congrArg (F.unit (Li.obj B)).toFun hC))
      exact Eq.trans (Lp.extend_unique A ((F.obj (Li.obj B)).toZModP p) _ _ h1)
        (Lp.extend_unique A ((F.obj (Li.obj B)).toZModP p) _ _ h2).symm
    have hback : ∀ h : CommaHom p F (Φ A) (Φ B),
        ∃! f : AbHom A B,
          AbHom.comp (Lp.unit B) f = AbHom.comp h.locMap (Lp.unit A) ∧
          AbHom.comp (Li.unit B) f = AbHom.comp h.invMap (Li.unit A) := by
      intro h
      have hglA : AbHom.comp (Φ A).glue (Lp.unit A) = AbHom.comp (F.unit (Li.obj A)) (Li.unit A) :=
        Lp.extend_unit A ((F.obj (Li.obj A)).toZModP p) _
      apply (hFib B).2 A (AbHom.comp h.locMap (Lp.unit A)) (AbHom.comp h.invMap (Li.unit A))
      apply abHom_ext; intro a
      have hA := congrArg (fun k => k.toFun ((Lp.unit A).toFun a)) h.comm
      have hB := congrArg (fun k => k.toFun a) hglA
      have hC := congrArg (fun k => k.toFun ((Li.unit A).toFun a)) (F.map_unit h.invMap)
      exact Eq.trans hA (Eq.trans (congrArg (F.map h.invMap).toFun hB) hC)
    refine ⟨{
      toFun := fun f => ⟨Lp.map f, Li.map f, hcomm_map f⟩
      invFun := fun h => Classical.choose (hback h)
      left_inv := fun f => by
        have hspec := Classical.choose_spec (hback ⟨Lp.map f, Li.map f, hcomm_map f⟩)
        exact (hspec.2 f ⟨(Lp.map_unit f).symm, (Li.map_unit f).symm⟩).symm
      right_inv := fun h => by
        have hspec := Classical.choose_spec (hback h)
        apply commaHom_ext
        · exact Eq.trans (Lp.extend_unique A (Lp.obj B) _ _
            (Eq.trans (Lp.map_unit _) hspec.1.1)) (Lp.extend_unique A (Lp.obj B) _ _ rfl).symm
        · exact Eq.trans (Li.extend_unique A (Li.obj B) _ _
            (Eq.trans (Li.map_unit _) hspec.1.2)) (Li.extend_unique A (Li.obj B) _ _ rfl).symm
    }⟩
  · intro A
    exact ⟨Lp.unit A, Li.unit A, hFib A⟩
  · intro X hX
    exact ⟨fiberProdAb F X, fiberProdFst F X, fiberProdSnd F X,
      fiberProdAb_isFiberProd F X, counit_is_iso hp F Lp Li X hX⟩

/-! ## Section 8: Part 5 — Strictness `Mod(ℤ) ⊊ 𝒞`, Non-Split SES, and Center `Z(𝒞) ≃ ℤ` -/

private theorem int_rat_unit_one_ne_zero {p : Nat} (hp : IsPrime p) (F : RatFunctor p)
    (Li : LocInvPFunctor p) :
    (F.unit (Li.obj intAbGrp)).toFun ((Li.unit intAbGrp).toFun (1 : Int)) ≠
      (F.obj (Li.obj intAbGrp)).zero := by
  intro h0
  let Q0 : QMod := {
    toAbGrp := locAbGrp intAbGrp multSubPos
    divPos := fun d hd => locDiv intAbGrp multSubPos d hd
    nsmul_divPos := fun d hd => nsmul_locDiv intAbGrp multSubPos d hd
    divPos_nsmul := fun d hd => locDiv_nsmul intAbGrp multSubPos d hd
  }
  let qUnit := locUnit intAbGrp multSubPos
  let Q0Inv : ZInvP p := {
    toAbGrp := Q0.toAbGrp
    divP := Q0.divPos p (by have := hp.1; omega)
    nsmul_divP := Q0.nsmul_divPos p (by have := hp.1; omega)
    divP_nsmul := Q0.divPos_nsmul p (by have := hp.1; omega)
  }
  let invToQ0 := Li.extend intAbGrp Q0Inv qUnit
  let ratToQ0 := F.extend (Li.obj intAbGrp) Q0 invToQ0
  have h1 : qUnit.toFun (1 : Int) = Q0.zero := by
    have hA := congrArg ratToQ0.toFun h0
    rw [abHom_map_zero] at hA
    have hB := congrArg (fun h => h.toFun ((Li.unit intAbGrp).toFun (1 : Int)))
      (F.extend_unit (Li.obj intAbGrp) Q0 invToQ0)
    have hC := congrArg (fun h => h.toFun (1 : Int)) (Li.extend_unit intAbGrp Q0Inv qUnit)
    exact Eq.trans hC.symm (Eq.trans hB.symm hA)
  obtain ⟨t, ht, heq⟩ := Quotient.exact h1
  have ht1 : 1 ≤ t := ht
  simp only [Nat.mul_one, nsmul_zero_elem] at heq
  have hval : (t : Int) = 0 :=
    Eq.trans (Int.mul_one (t : Int)).symm (Eq.trans (zsmul_intAbGrp (t : Int) (1 : Int)).symm heq)
  omega

private theorem part5_strictness {p : Nat} (hp : IsPrime p) (F : RatFunctor p)
    (Lp : LocAtPFunctor p) (Li : LocInvPFunctor p) :
    let N₀ := Lp.obj intAbGrp
    let M₀ := Li.obj intAbGrp
    ¬ IsUniversalObj p F (jShriek p F M₀) ∧
    ¬ IsUniversalObj p F (iPush p F N₀) ∧
    (∀ h : CommaHom p F (jShriek p F M₀) (iPush p F N₀),
      (∀ x, h.locMap.toFun x = N₀.zero) ∧ (∀ m, h.invMap.toFun m = PUnit.unit)) ∧
    (∀ h : CommaHom p F (iPush p F N₀) (jShriek p F M₀),
      (∀ x, h.locMap.toFun x = PUnit.unit) ∧ (∀ m, h.invMap.toFun m = M₀.zero)) ∧
    (∃ (X : CommaObj p F) (i : CommaHom p F (jShriek p F M₀) X)
        (q : CommaHom p F X (iPush p F N₀)),
      IsUniversalObj p F X ∧ IsCommaSES i q ∧
      ¬ ∃ s : CommaHom p F (iPush p F N₀) X,
          CommaHom.comp q s = CommaHom.id p F (iPush p F N₀)) := by
  intro N₀ M₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hU
    obtain ⟨_, _, hu⟩ := hU (F.obj M₀) (AbHom.zero zeroAbGrp (F.obj M₀).toAbGrp)
    have h1 : AbHom.id (F.obj M₀).toAbGrp =
        AbHom.zero (F.obj M₀).toAbGrp (F.obj M₀).toAbGrp := by
      have hid : AbHom.comp (AbHom.id (F.obj M₀).toAbGrp) (jShriek p F M₀).glue =
          AbHom.zero zeroAbGrp (F.obj M₀).toAbGrp := by
        apply abHom_ext; intro _; rfl
      have hzr : AbHom.comp (AbHom.zero (F.obj M₀).toAbGrp (F.obj M₀).toAbGrp) (jShriek p F M₀).glue =
          AbHom.zero zeroAbGrp (F.obj M₀).toAbGrp := by
        apply abHom_ext; intro _; rfl
      exact Eq.trans (hu _ hid) (hu _ hzr).symm
    have h0 := congrArg (fun f => f.toFun ((F.unit M₀).toFun ((Li.unit intAbGrp).toFun (1 : Int)))) h1
    exact int_rat_unit_one_ne_zero hp F Li h0
  · intro hU
    let Q0 : QMod := {
      toAbGrp := locAbGrp intAbGrp multSubPos
      divPos := fun d hd => locDiv intAbGrp multSubPos d hd
      nsmul_divPos := fun d hd => nsmul_locDiv intAbGrp multSubPos d hd
      divPos_nsmul := fun d hd => locDiv_nsmul intAbGrp multSubPos d hd
    }
    let g : AbHom N₀.toAbGrp Q0.toAbGrp :=
      Lp.extend intAbGrp (Q0.toZModP p) (locUnit intAbGrp multSubPos)
    obtain ⟨h, hh, _⟩ := hU Q0 g
    have h1 : (locUnit intAbGrp multSubPos).toFun (1 : Int) = Q0.zero := by
      have hu := congrArg (fun f => f.toFun (1 : Int)) (Lp.extend_unit intAbGrp (Q0.toZModP p) (locUnit intAbGrp multSubPos))
      have h2 := congrArg (fun f => f.toFun ((Lp.unit intAbGrp).toFun (1 : Int))) hh
      exact Eq.trans hu.symm (Eq.trans h2.symm (abHom_map_zero h))
    obtain ⟨t, ht, heq⟩ := Quotient.exact h1
    have ht1 : 1 ≤ t := ht
    simp only [Nat.mul_one, nsmul_zero_elem] at heq
    have hval : (t : Int) = 0 :=
      Eq.trans (Int.mul_one (t : Int)).symm (Eq.trans (zsmul_intAbGrp (t : Int) (1 : Int)).symm heq)
    omega
  · intro h
    exact ⟨fun _ => abHom_map_zero h.locMap, fun _ => rfl⟩
  · intro h
    exact ⟨fun _ => rfl, fun _ => abHom_map_zero h.invMap⟩
  · let X := canonPhi F Lp Li intAbGrp
    have hX_univ : IsUniversalObj p F X := canonPhi_isUniversal hp F Lp Li intAbGrp
    refine ⟨X, canonSES_i F X, canonSES_q F X, hX_univ, canonSES_isSES F X, ?_⟩
    rintro ⟨s, hqs⟩
    have hsloc : s.locMap = AbHom.id N₀.toAbGrp :=
      abHom_ext fun x => congrArg (fun h => h.locMap.toFun x) hqs
    have hsinv : s.invMap = AbHom.zero zeroAbGrp M₀.toAbGrp :=
      abHom_ext fun _ => abHom_map_zero s.invMap
    have hc := congrArg (fun f => f.toFun ((Lp.unit intAbGrp).toFun (1 : Int))) s.comm
    rw [hsloc, hsinv] at hc
    change X.glue.toFun ((Lp.unit intAbGrp).toFun (1 : Int)) =
      (F.map (AbHom.zero zeroAbGrp M₀.toAbGrp)).toFun (F.obj (zeroZInvP p)).zero at hc
    rw [abHom_map_zero] at hc
    have hu := congrArg (fun f => f.toFun (1 : Int))
      (Lp.extend_unit intAbGrp ((F.obj M₀).toZModP p) (AbHom.comp (F.unit M₀) (Li.unit intAbGrp)))
    exact int_rat_unit_one_ne_zero hp F Li (Eq.trans hu.symm hc)

/-! ### Center `Z(𝒞) ≃ ℤ` -/

private def zsmulAbHom (A : AbGrp) (k : Int) : AbHom A A where
  toFun x := zsmul A k x
  map_add x y := zsmul_add_elem A k x y

private def intToAbHom (A : AbGrp) (x : A.carrier) : AbHom intAbGrp A where
  toFun k := zsmul A k x
  map_add k l := zsmul_add_int A k l x

private theorem ratFunctor_map_zsmul {p : Nat} (F : RatFunctor p) (M : ZInvP p) (k : Int) :
    F.map (zsmulAbHom M.toAbGrp k) = zsmulAbHom (F.obj M).toAbGrp k := by
  have h1 := F.map_unit (zsmulAbHom M.toAbGrp k)
  have h2 : AbHom.comp (zsmulAbHom (F.obj M).toAbGrp k) (F.unit M) =
      AbHom.comp (F.unit M) (zsmulAbHom M.toAbGrp k) := by
    apply abHom_ext; intro m
    exact (abHom_map_zsmul (F.unit M) k m).symm
  exact Eq.trans (F.extend_unique M (F.obj M) _ _ h1)
    (F.extend_unique M (F.obj M) _ _ h2).symm

private def intToNatEndId {p : Nat} (F : RatFunctor p) (k : Int) : NatEndId p F where
  app X := {
    locMap := zsmulAbHom X.locMod.toAbGrp k
    invMap := zsmulAbHom X.invMod.toAbGrp k
    comm := by
      rw [ratFunctor_map_zsmul]
      apply abHom_ext; intro x
      exact abHom_map_zsmul X.glue k x
  }
  natural h := commaHom_ext
    (abHom_ext fun x => (abHom_map_zsmul h.locMap k x).symm)
    (abHom_ext fun m => (abHom_map_zsmul h.invMap k m).symm)

private theorem part5_center {p : Nat} (hp : IsPrime p) (F : RatFunctor p) :
    Nonempty (NatEndId p F ≃ Int) ∧
    ∀ (η : NatEndId p F), ∃! k : Int,
      ∀ (X : CommaObj p F),
        (∀ x, (η.app X).locMap.toFun x = zsmul X.locMod.toAbGrp k x) ∧
        (∀ m, (η.app X).invMap.toFun m = zsmul X.invMod.toAbGrp k m) := by
  let Lp0 := buildLocAtPFunctor p hp
  let Li0 := buildLocInvPFunctor p hp
  let N₀ := Lp0.obj intAbGrp
  let M₀ := Li0.obj intAbGrp
  let X₀ := canonPhi F Lp0 Li0 intAbGrp
  have hFib0 : IsFiberProd p F X₀ intAbGrp (Lp0.unit intAbGrp) (Li0.unit intAbGrp) :=
    isFiberProd_of_iso (fiberProdAb_isFiberProd F X₀)
      (canonUnitToFiber F Lp0 Li0 intAbGrp) (unit_is_iso_build hp F Lp0 Li0 intAbGrp)
  have h_uniq_k : ∀ (η : NatEndId p F),
      ∃! k : Int,
        ∀ (X : CommaObj p F),
          (∀ x, (η.app X).locMap.toFun x = zsmul X.locMod.toAbGrp k x) ∧
          (∀ m, (η.app X).invMap.toFun m = zsmul X.invMod.toAbGrp k m) := by
    intro η
    let e := η.app X₀
    have hcomm0 : AbHom.comp X₀.glue (AbHom.comp e.locMap (Lp0.unit intAbGrp)) =
        AbHom.comp (F.unit M₀) (AbHom.comp e.invMap (Li0.unit intAbGrp)) := by
      have hgl : AbHom.comp X₀.glue (Lp0.unit intAbGrp) =
          AbHom.comp (F.unit M₀) (Li0.unit intAbGrp) :=
        Lp0.extend_unit intAbGrp ((F.obj M₀).toZModP p) _
      apply abHom_ext; intro a
      have hA := congrArg (fun k => k.toFun ((Lp0.unit intAbGrp).toFun a)) e.comm
      have hB := congrArg (fun k => k.toFun a) hgl
      have hC := congrArg (fun k => k.toFun ((Li0.unit intAbGrp).toFun a)) (F.map_unit e.invMap)
      exact Eq.trans hA (Eq.trans (congrArg (F.map e.invMap).toFun hB) hC)
    obtain ⟨u, ⟨hu1, hu2⟩, _⟩ := hFib0.2 intAbGrp
      (AbHom.comp e.locMap (Lp0.unit intAbGrp))
      (AbHom.comp e.invMap (Li0.unit intAbGrp)) hcomm0
    let k : Int := u.toFun (1 : Int)
    have he_loc1 : e.locMap.toFun ((Lp0.unit intAbGrp).toFun (1 : Int)) =
        zsmul N₀.toAbGrp k ((Lp0.unit intAbGrp).toFun (1 : Int)) := by
      have h1 := congrArg (fun f => f.toFun (1 : Int)) hu1
      change (Lp0.unit intAbGrp).toFun k = e.locMap.toFun ((Lp0.unit intAbGrp).toFun (1 : Int)) at h1
      rw [← h1]
      have hk1 : k = zsmul intAbGrp k (1 : Int) := by rw [zsmul_intAbGrp, Int.mul_one]
      calc (Lp0.unit intAbGrp).toFun k
          = (Lp0.unit intAbGrp).toFun (zsmul intAbGrp k (1 : Int)) := congrArg (Lp0.unit intAbGrp).toFun hk1
        _ = zsmul N₀.toAbGrp k ((Lp0.unit intAbGrp).toFun (1 : Int)) :=
          abHom_map_zsmul (Lp0.unit intAbGrp) k (1 : Int)
    have he_inv1 : e.invMap.toFun ((Li0.unit intAbGrp).toFun (1 : Int)) =
        zsmul M₀.toAbGrp k ((Li0.unit intAbGrp).toFun (1 : Int)) := by
      have h2 := congrArg (fun f => f.toFun (1 : Int)) hu2
      change (Li0.unit intAbGrp).toFun k = e.invMap.toFun ((Li0.unit intAbGrp).toFun (1 : Int)) at h2
      rw [← h2]
      have hk1 : k = zsmul intAbGrp k (1 : Int) := by rw [zsmul_intAbGrp, Int.mul_one]
      calc (Li0.unit intAbGrp).toFun k
          = (Li0.unit intAbGrp).toFun (zsmul intAbGrp k (1 : Int)) := congrArg (Li0.unit intAbGrp).toFun hk1
        _ = zsmul M₀.toAbGrp k ((Li0.unit intAbGrp).toFun (1 : Int)) :=
          abHom_map_zsmul (Li0.unit intAbGrp) k (1 : Int)
    have hworks : ∀ (X : CommaObj p F),
        (∀ x, (η.app X).locMap.toFun x = zsmul X.locMod.toAbGrp k x) ∧
        (∀ m, (η.app X).invMap.toFun m = zsmul X.invMod.toAbGrp k m) := by
      intro X
      constructor
      · intro x
        let α : AbHom N₀.toAbGrp X.locMod.toAbGrp :=
          Lp0.extend intAbGrp X.locMod (intToAbHom X.locMod.toAbGrp x)
        have hα1 : α.toFun ((Lp0.unit intAbGrp).toFun (1 : Int)) = x := by
          have := congrArg (fun f => f.toFun (1 : Int))
            (Lp0.extend_unit intAbGrp X.locMod (intToAbHom X.locMod.toAbGrp x))
          exact Eq.trans this (zsmul_one X.locMod.toAbGrp x)
        let q0 : CommaHom p F X₀ (iPush p F N₀) := {
          locMap := AbHom.id N₀.toAbGrp
          invMap := AbHom.zero M₀.toAbGrp zeroAbGrp
          comm := by apply abHom_ext; intro _; exact (ratFunctor_zero_trivial F _).symm
        }
        let qX : CommaHom p F X (iPush p F X.locMod) := {
          locMap := AbHom.id X.locMod.toAbGrp
          invMap := AbHom.zero X.invMod.toAbGrp zeroAbGrp
          comm := by apply abHom_ext; intro _; exact (ratFunctor_zero_trivial F _).symm
        }
        let iα : CommaHom p F (iPush p F N₀) (iPush p F X.locMod) := {
          locMap := α
          invMap := AbHom.zero zeroAbGrp zeroAbGrp
          comm := by apply abHom_ext; intro _; exact (ratFunctor_zero_trivial F _).symm
        }
        have hn1 := congrArg (fun h => h.locMap.toFun ((Lp0.unit intAbGrp).toFun (1 : Int))) (η.natural q0)
        have hn2 := congrArg (fun h => h.locMap.toFun ((Lp0.unit intAbGrp).toFun (1 : Int))) (η.natural iα)
        have hn3 := congrArg (fun h => h.locMap.toFun x) (η.natural qX)
        change (η.app (iPush p F N₀)).locMap.toFun ((Lp0.unit intAbGrp).toFun (1 : Int)) =
          e.locMap.toFun ((Lp0.unit intAbGrp).toFun (1 : Int)) at hn1
        change (η.app (iPush p F X.locMod)).locMap.toFun (α.toFun ((Lp0.unit intAbGrp).toFun (1 : Int))) =
          α.toFun ((η.app (iPush p F N₀)).locMap.toFun ((Lp0.unit intAbGrp).toFun (1 : Int))) at hn2
        change (η.app (iPush p F X.locMod)).locMap.toFun x = (η.app X).locMap.toFun x at hn3
        rw [← hn3, ← hα1, hn2, hn1, he_loc1, abHom_map_zsmul, hα1]
      · intro m
        let β : AbHom M₀.toAbGrp X.invMod.toAbGrp :=
          Li0.extend intAbGrp X.invMod (intToAbHom X.invMod.toAbGrp m)
        have hβ1 : β.toFun ((Li0.unit intAbGrp).toFun (1 : Int)) = m := by
          have := congrArg (fun f => f.toFun (1 : Int))
            (Li0.extend_unit intAbGrp X.invMod (intToAbHom X.invMod.toAbGrp m))
          exact Eq.trans this (zsmul_one X.invMod.toAbGrp m)
        let i0 : CommaHom p F (jShriek p F M₀) X₀ := {
          locMap := AbHom.zero zeroAbGrp N₀.toAbGrp
          invMap := AbHom.id M₀.toAbGrp
          comm := by
            apply abHom_ext; intro _
            exact Eq.trans (abHom_map_zero X₀.glue) (abHom_map_zero (F.map (AbHom.id _))).symm
        }
        let jβ : CommaHom p F (jShriek p F M₀) X := {
          locMap := AbHom.zero zeroAbGrp X.locMod.toAbGrp
          invMap := β
          comm := by
            apply abHom_ext; intro _
            exact Eq.trans (abHom_map_zero X.glue) (abHom_map_zero (F.map β)).symm
        }
        have hn1 := congrArg (fun h => h.invMap.toFun ((Li0.unit intAbGrp).toFun (1 : Int))) (η.natural i0)
        have hn2 := congrArg (fun h => h.invMap.toFun ((Li0.unit intAbGrp).toFun (1 : Int))) (η.natural jβ)
        change e.invMap.toFun ((Li0.unit intAbGrp).toFun (1 : Int)) =
          (η.app (jShriek p F M₀)).invMap.toFun ((Li0.unit intAbGrp).toFun (1 : Int)) at hn1
        change (η.app X).invMap.toFun (β.toFun ((Li0.unit intAbGrp).toFun (1 : Int))) =
          β.toFun ((η.app (jShriek p F M₀)).invMap.toFun ((Li0.unit intAbGrp).toFun (1 : Int))) at hn2
        rw [← hβ1, hn2, ← hn1, he_inv1, abHom_map_zsmul, hβ1]
    refine ⟨k, hworks, ?_⟩
    intro k' hk'
    have h1 := (hk' X₀).2 ((Li0.unit intAbGrp).toFun (1 : Int))
    have h2 := (hworks X₀).2 ((Li0.unit intAbGrp).toFun (1 : Int))
    have heq : zsmul M₀.toAbGrp k' ((Li0.unit intAbGrp).toFun (1 : Int)) =
        zsmul M₀.toAbGrp k ((Li0.unit intAbGrp).toFun (1 : Int)) := Eq.trans h1.symm h2
    have hunit_eq : (Li0.unit intAbGrp).toFun k' = (Li0.unit intAbGrp).toFun k := by
      have hk'1 : k' = zsmul intAbGrp k' (1 : Int) := by rw [zsmul_intAbGrp, Int.mul_one]
      have hk1 : k = zsmul intAbGrp k (1 : Int) := by rw [zsmul_intAbGrp, Int.mul_one]
      calc (Li0.unit intAbGrp).toFun k'
          = (Li0.unit intAbGrp).toFun (zsmul intAbGrp k' (1 : Int)) := congrArg _ hk'1
        _ = zsmul M₀.toAbGrp k' ((Li0.unit intAbGrp).toFun (1 : Int)) :=
          abHom_map_zsmul (Li0.unit intAbGrp) k' (1 : Int)
        _ = zsmul M₀.toAbGrp k ((Li0.unit intAbGrp).toFun (1 : Int)) := heq
        _ = (Li0.unit intAbGrp).toFun (zsmul intAbGrp k (1 : Int)) :=
          (abHom_map_zsmul (Li0.unit intAbGrp) k (1 : Int)).symm
        _ = (Li0.unit intAbGrp).toFun k := congrArg _ hk1.symm
    obtain ⟨t, ht, hteq⟩ := Quotient.exact hunit_eq
    simp only [Nat.mul_one] at hteq
    have ht1 := (multSubInvP p hp).pos t ht
    have hval : (t : Int) * k' = (t : Int) * k := by
      have hL : nsmul intAbGrp t k' = (t : Int) * k' := zsmul_intAbGrp (t : Int) k'
      have hR : nsmul intAbGrp t k = (t : Int) * k := zsmul_intAbGrp (t : Int) k
      exact Eq.trans hL.symm (Eq.trans hteq hR)
    have htnz : (t : Int) ≠ 0 := by omega
    exact Int.eq_of_mul_eq_mul_left htnz hval
  refine ⟨⟨{
    toFun := fun η => Classical.choose (h_uniq_k η)
    invFun := intToNatEndId F
    left_inv := fun η => by
      have hspec := (Classical.choose_spec (h_uniq_k η)).1
      cases η with
      | mk app nat =>
        dsimp only [intToNatEndId]
        congr 1
        funext X
        exact commaHom_ext (abHom_ext fun x => ((hspec X).1 x).symm)
          (abHom_ext fun m => ((hspec X).2 m).symm)
    right_inv := fun k => by
      have hspec := Classical.choose_spec (h_uniq_k (intToNatEndId F k))
      exact (hspec.2 k (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩)).symm
  }⟩, h_uniq_k⟩

end OMA.S_mo_479396.Proof

theorem OMA.solution : type_of% @OMA.S_mo_479396.main := by
  refine ⟨OMA.S_mo_479396.Proof.part1_non_conservative, ?_⟩
  intro p hp
  refine ⟨⟨OMA.S_mo_479396.Proof.buildLocAtPFunctor p hp⟩,
    ⟨OMA.S_mo_479396.Proof.buildLocInvPFunctor p hp⟩,
    ⟨OMA.S_mo_479396.Proof.buildRatFunctor p⟩, ?_⟩
  intro F
  refine ⟨fun X Y f => ⟨OMA.S_mo_479396.Proof.comma_has_kernel F X Y f,
      OMA.S_mo_479396.Proof.comma_has_cokernel F X Y f⟩,
    OMA.S_mo_479396.Proof.part2_recollement F,
    OMA.S_mo_479396.Proof.part3_univ_iff_iso F,
    OMA.S_mo_479396.Proof.part4_flat_descent hp F,
    OMA.S_mo_479396.Proof.part5_strictness hp F,
    OMA.S_mo_479396.Proof.part5_center hp F⟩
