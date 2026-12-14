import OMAStatements.S_mo_238116
import Mathlib

namespace OMA.W2658
open OMA.S_mo_238116

def toRing {R : Type} (S : StarRingData R) : Ring R :=
  @Ring.ofMinimalAxioms R ⟨S.add⟩ ⟨S.mul⟩ ⟨S.neg⟩ ⟨S.zero⟩ ⟨S.one⟩ S.add_assoc S.zero_add
    (fun a => (S.add_comm _ _).trans (S.add_neg a)) S.mul_assoc S.one_mul S.mul_one
    S.left_distrib S.right_distrib

def toStar {R : Type} (S : StarRingData R) :
    @StarRing R (by letI := toRing S; infer_instance) :=
  letI := toRing S
  { star := S.star
    star_involutive := S.star_invol
    star_mul := S.star_mul
    star_add := S.star_add }

def ofInst (R : Type) [Ring R] [StarRing R] : StarRingData R where
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  star := fun a => star a
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul
  star_invol := star_star
  star_add := star_add
  star_mul := star_mul

section basic
variable {R : Type} (S : StarRingData R)

theorem zm (a : R) : S.mul S.zero a = S.zero := by
  letI := toRing S; exact zero_mul a
theorem mz (a : R) : S.mul a S.zero = S.zero := by
  letI := toRing S; exact mul_zero a
theorem az (a : R) : S.add a S.zero = a := by
  letI := toRing S; exact add_zero a
theorem nz : S.neg S.zero = S.zero := by
  letI := toRing S; exact neg_zero
theorem na (a : R) : S.add (S.neg a) a = S.zero := by
  letI := toRing S; exact neg_add_cancel a
theorem nmn (a b : R) : S.mul (S.neg a) (S.neg b) = S.mul a b := by
  letI := toRing S; exact neg_mul_neg a b
theorem sz : S.star S.zero = S.zero := by
  letI := toRing S; letI := toStar S; exact star_zero R
theorem so : S.star S.one = S.one := by
  letI := toRing S; letI := toStar S; exact star_one R

end basic

section ringlemmas
variable {R : Type} [Ring R] [StarRing R]

theorem inv_comm (a z zinv : R) (h : a * z = z * a) (h1 : z * zinv = 1) (h2 : zinv * z = 1) :
    a * zinv = zinv * a :=
  calc a * zinv = zinv * z * (a * zinv) := by rw [h2, one_mul]
    _ = zinv * (z * a) * zinv := by noncomm_ring
    _ = zinv * (a * z) * zinv := by rw [h]
    _ = zinv * a * (z * zinv) := by noncomm_ring
    _ = zinv * a := by rw [h1, mul_one]

theorem idem_aux (q z zinv : R) (hqq : q * q = q * z) (hqi : q * zinv = zinv * q)
    (h1 : z * zinv = 1) : q * zinv * (q * zinv) = q * zinv :=
  calc q * zinv * (q * zinv) = q * (zinv * q) * zinv := by noncomm_ring
    _ = q * q * zinv * zinv := by rw [← hqi]; noncomm_ring
    _ = q * (z * zinv) * zinv := by rw [hqq]; noncomm_ring
    _ = q * zinv := by rw [h1, mul_one]

theorem k1core (e zinv z p u v : R) (hz : z = 1 + (e + -star e) * (star e + -e))
    (hp : p = e * star e * zinv) (hu : u = 1 + -e + p) (hv : v = 1 + -p + e)
    (he : e * e = e) (h1 : z * zinv = 1) (h2 : zinv * z = 1) :
    star z = z ∧ e * z = z * e ∧ (star p = p ∧ p * p = p) ∧ e * p = p ∧ p * e = e ∧
      (∃ x y : R, x * y = e ∧ y * x = p) ∧ u * v = 1 ∧ v * u = 1 ∧ v * e * u = p := by
  have hse : star e * star e = star e := by rw [← star_mul, he]
  have hzexp : z = 1 - e - star e + e * star e + star e * e := by
    rw [hz]
    calc 1 + (e + -star e) * (star e + -e)
        = 1 - e * e - star e * star e + e * star e + star e * e := by noncomm_ring
      _ = _ := by rw [he, hse]
  have hzs : star z = z := by
    rw [hzexp]
    simp only [star_add, star_sub, star_mul, star_one, star_star]
    abel
  have hez : e * z = e * star e * e := by
    rw [hzexp]
    calc e * (1 - e - star e + e * star e + star e * e)
        = e - e * e - e * star e + (e * e) * star e + e * star e * e := by noncomm_ring
      _ = _ := by rw [he]; abel
  have hze : z * e = e * star e * e := by
    rw [hzexp]
    calc (1 - e - star e + e * star e + star e * e) * e
        = e - e * e - star e * e + e * star e * e + star e * (e * e) := by noncomm_ring
      _ = _ := by rw [he]; abel
  have hcomm : e * z = z * e := by rw [hez, hze]
  have hsz : star e * z = z * star e := by
    have := congrArg star hcomm
    rw [star_mul, star_mul, hzs] at this
    exact this.symm
  have hqz : (e * star e) * z = z * (e * star e) := by
    calc e * star e * z = e * (star e * z) := mul_assoc _ _ _
      _ = e * (z * star e) := by rw [hsz]
      _ = (e * z) * star e := (mul_assoc _ _ _).symm
      _ = z * e * star e := by rw [hcomm]
      _ = z * (e * star e) := mul_assoc _ _ _
  have hszinv : star zinv = zinv := by
    calc star zinv = star zinv * (z * zinv) := by rw [h1, mul_one]
      _ = star (z * zinv) * zinv := by rw [star_mul, hzs, mul_assoc]
      _ = zinv := by rw [h1, star_one, one_mul]
  have hqi := inv_comm (e * star e) z zinv hqz h1 h2
  have hei := inv_comm e z zinv hcomm h1 h2
  have hqq : (e * star e) * (e * star e) = (e * star e) * z := by
    symm
    calc (e * star e) * z = e * (star e * z) := mul_assoc _ _ _
      _ = e * (z * star e) := by rw [hsz]
      _ = (e * z) * star e := (mul_assoc _ _ _).symm
      _ = e * star e * e * star e := by rw [hez]
      _ = (e * star e) * (e * star e) := by noncomm_ring
  have hps : star p = p := by
    rw [hp, star_mul, star_mul, star_star, hszinv, ← hqi]
  have hpp : p * p = p := by
    rw [hp]; exact idem_aux _ z zinv hqq hqi h1
  have hep : e * p = p := by
    rw [hp, ← mul_assoc, ← mul_assoc, he]
  have hpe : p * e = e := by
    rw [hp]
    calc e * star e * zinv * e = e * star e * (zinv * e) := by noncomm_ring
      _ = e * star e * e * zinv := by rw [← hei]; noncomm_ring
      _ = e * (z * zinv) := by rw [← hez]; noncomm_ring
      _ = e := by rw [h1, mul_one]
  have hve : (1 + -p + e) * e = e := by
    calc (1 + -p + e) * e = e - p * e + e * e := by noncomm_ring
      _ = e := by rw [hpe, he]; abel
  have heu : e * (1 + -e + p) = p := by
    calc e * (1 + -e + p) = e - e * e + e * p := by noncomm_ring
      _ = p := by rw [he, hep]; abel
  refine ⟨hzs, hcomm, ⟨hps, hpp⟩, hep, hpe, ⟨p, e, hpe, hep⟩, ?_, ?_, ?_⟩
  · rw [hu, hv]
    calc (1 + -e + p) * (1 + -p + e)
        = 1 + (e * p - p) + (p * e - e) - (e * e - e) - (p * p - p) := by noncomm_ring
      _ = 1 := by rw [hep, hpe, he, hpp]; simp
  · rw [hu, hv]
    calc (1 + -p + e) * (1 + -e + p)
        = 1 + (e * p - p) + (p * e - e) - (e * e - e) - (p * p - p) := by noncomm_ring
      _ = 1 := by rw [hep, hpe, he, hpp]; simp
  · rw [hu, hv, hve, heu]

theorem k1 (e zinv : R) :
      IsIdemp (ofInst R) e →
      (ofInst R).mul (kaplanskyZ (ofInst R) e) zinv = (ofInst R).one →
      (ofInst R).mul zinv (kaplanskyZ (ofInst R) e) = (ofInst R).one →
      let z := kaplanskyZ (ofInst R) e
      let p := (ofInst R).mul ((ofInst R).mul e ((ofInst R).star e)) zinv
      let u := (ofInst R).add ((ofInst R).add (ofInst R).one ((ofInst R).neg e)) p
      let v := (ofInst R).add ((ofInst R).add (ofInst R).one ((ofInst R).neg p)) e
      (ofInst R).star z = z ∧
      (ofInst R).mul e z = (ofInst R).mul z e ∧
      IsProj (ofInst R) p ∧
      (ofInst R).mul e p = p ∧
      (ofInst R).mul p e = e ∧
      AlgEquiv (ofInst R) e p ∧
      (ofInst R).mul u v = (ofInst R).one ∧
      (ofInst R).mul v u = (ofInst R).one ∧
      (ofInst R).mul ((ofInst R).mul v e) u = p := by
  intro he h1 h2
  exact k1core e zinv _ _ _ _ rfl rfl rfl rfl he h1 h2

theorem k2 :
      (∀ e f, IsIdemp (ofInst R) e → IsIdemp (ofInst R) f →
        (RightModIso (ofInst R) e f ↔ AlgEquiv (ofInst R) e f)) ∧
      (∀ p q, IsProj (ofInst R) p → IsProj (ofInst R) q → MvNEquiv (ofInst R) p q →
        AlgEquiv (ofInst R) p q) ∧
      (∀ p q x y b,
        IsProj (ofInst R) p → IsProj (ofInst R) q →
        (ofInst R).mul x y = p → (ofInst R).mul y x = q →
        (ofInst R).mul p x = x → (ofInst R).mul x q = x →
        (ofInst R).star b = b → (ofInst R).mul p b = b → (ofInst R).mul b p = b →
        (ofInst R).mul b ((ofInst R).mul x ((ofInst R).star x)) =
          (ofInst R).mul ((ofInst R).mul x ((ofInst R).star x)) b →
        (ofInst R).mul ((ofInst R).mul b b) ((ofInst R).mul x ((ofInst R).star x)) = p →
        MvNEquiv (ofInst R) p q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e f he hf
    change e * e = e at he
    change f * f = f at hf
    constructor
    · rintro ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩
      refine ⟨ψ f, φ e, ?_, ?_⟩
      · show ψ f * φ e = e
        have a1 : f * φ e = φ e := h1 e
        have a2 : ψ (f * φ e) = ψ f * φ e := h4 f (φ e)
        rw [← a2, a1]
        exact h5 e he
      · show φ e * ψ f = f
        have a1 : e * ψ f = ψ f := h2 f
        have a2 : φ (e * ψ f) = φ e * ψ f := h3 e (ψ f)
        rw [← a2, a1]
        exact h6 f hf
    · rintro ⟨x, y, hxy, hyx⟩
      change x * y = e at hxy
      change y * x = f at hyx
      refine ⟨fun r => f * y * r, fun r => e * x * r, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r
        show f * (f * y * r) = f * y * r
        calc f * (f * y * r) = (f * f) * y * r := by noncomm_ring
          _ = f * y * r := by rw [hf]
      · intro r
        show e * (e * x * r) = e * x * r
        calc e * (e * x * r) = (e * e) * x * r := by noncomm_ring
          _ = e * x * r := by rw [he]
      · intro r t
        show f * y * (r * t) = f * y * r * t
        noncomm_ring
      · intro r t
        show e * x * (r * t) = e * x * r * t
        noncomm_ring
      · intro r hr
        change e * r = r at hr
        show e * x * (f * y * r) = r
        calc e * x * (f * y * r) = e * x * (y * x) * y * r := by rw [hyx]; noncomm_ring
          _ = e * (x * y) * (x * y) * r := by noncomm_ring
          _ = r := by rw [hxy, he, he, hr]
      · intro r hr
        change f * r = r at hr
        show f * y * (e * x * r) = r
        calc f * y * (e * x * r) = f * y * (x * y) * x * r := by rw [hxy]; noncomm_ring
          _ = f * (y * x) * (y * x) * r := by noncomm_ring
          _ = r := by rw [hyx, hf, hf, hr]
  · rintro p q _ _ ⟨v, h1, h2⟩
    exact ⟨star v, v, h1, h2⟩
  · intro p q x y b hp hq hxy hyx hpx hxq hb hpb hbp hc hbb
    obtain ⟨hps, hpp⟩ := hp
    obtain ⟨hqs, hqq⟩ := hq
    change star p = p at hps
    change star q = q at hqs
    change x * y = p at hxy
    change y * x = q at hyx
    change p * x = x at hpx
    change x * q = x at hxq
    change star b = b at hb
    change b * (x * star x) = x * star x * b at hc
    change b * b * (x * star x) = p at hbb
    refine ⟨star x * b, ?_, ?_⟩
    · show star (star x * b) * (star x * b) = p
      rw [star_mul, star_star, hb]
      calc b * x * (star x * b) = b * (x * star x * b) := by noncomm_ring
        _ = b * (b * (x * star x)) := by rw [hc]
        _ = b * b * (x * star x) := by noncomm_ring
        _ = p := hbb
    · show star x * b * star (star x * b) = q
      rw [star_mul, star_star, hb]
      have hqx : q * star x = star x := by
        have := congrArg star hxq
        rw [star_mul, hqs] at this
        exact this
      have hbb2 : x * star x * (b * b) = p := by
        have := congrArg star hbb
        rw [star_mul, star_mul, star_mul, star_star, hb, hps] at this
        exact this
      calc star x * b * (b * x) = q * star x * b * (b * x) := by rw [hqx]
        _ = y * (x * star x * (b * b)) * x := by rw [← hyx]; noncomm_ring
        _ = y * (p * x) := by rw [hbb2]; noncomm_ring
        _ = q := by rw [hpx, hyx]

theorem k3 :
      (∀ p, IsProj (ofInst R) p → MvNEquiv (ofInst R) p p) ∧
      (∀ p q, MvNEquiv (ofInst R) p q → MvNEquiv (ofInst R) q p) ∧
      (∀ p q r, IsProj (ofInst R) p → IsProj (ofInst R) q → IsProj (ofInst R) r →
        MvNEquiv (ofInst R) p q → MvNEquiv (ofInst R) q r → MvNEquiv (ofInst R) p r) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨hps, hpp⟩
    change star p = p at hps
    change p * p = p at hpp
    refine ⟨p, ?_, ?_⟩
    · show star p * p = p
      rw [hps, hpp]
    · show p * star p = p
      rw [hps, hpp]
  · rintro p q ⟨v, h1, h2⟩
    change star v * v = p at h1
    change v * star v = q at h2
    refine ⟨star v, ?_, ?_⟩
    · show star (star v) * star v = q
      rw [star_star, h2]
    · show star v * star (star v) = p
      rw [star_star, h1]
  · rintro p q r ⟨hps, hpp⟩ ⟨hqs, hqq⟩ ⟨hrs, hrr⟩ ⟨v, h1, h2⟩ ⟨w, h3, h4⟩
    change p * p = p at hpp
    change q * q = q at hqq
    change r * r = r at hrr
    change star v * v = p at h1
    change v * star v = q at h2
    change star w * w = q at h3
    change w * star w = r at h4
    refine ⟨w * v, ?_, ?_⟩
    · show star (w * v) * (w * v) = p
      rw [star_mul]
      calc star v * star w * (w * v) = star v * (star w * w) * v := by noncomm_ring
        _ = (star v * v) * (star v * v) := by rw [h3, ← h2]; noncomm_ring
        _ = p := by rw [h1, hpp]
    · show w * v * star (w * v) = r
      rw [star_mul]
      calc w * v * (star v * star w) = w * (v * star v) * star w := by noncomm_ring
        _ = (w * star w) * (w * star w) := by rw [h2, ← h3]; noncomm_ring
        _ = r := by rw [h4, hrr]

end ringlemmas

theorem k3m {R : Type} (S : StarRingData R) :
      (∀ p q, IsProj S p → IsProj S q → IsProj (mat2StarRing S) (diag2 S p q)) ∧
      (∀ p₁ p₂ q₁ q₂, MvNEquiv S p₁ q₁ → MvNEquiv S p₂ q₂ →
        MvNEquiv (mat2StarRing S) (diag2 S p₁ p₂) (diag2 S q₁ q₂)) ∧
      (IsUnitary (mat2StarRing S) (swapMat2 S) ∧
        ∀ p q, (mat2StarRing S).mul
          ((mat2StarRing S).mul (swapMat2 S) (diag2 S p q))
          ((mat2StarRing S).star (swapMat2 S)) = diag2 S q p ∧
        (IsProj S p → IsProj S q →
          MvNEquiv (mat2StarRing S) (diag2 S p q) (diag2 S q p))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    simp [IsProj, mat2StarRing, diag2, sz, zm, mz, az, S.zero_add, hp1, hp2, hq1, hq2]
  · rintro p₁ p₂ q₁ q₂ ⟨v1, rfl, rfl⟩ ⟨v2, rfl, rfl⟩
    refine ⟨diag2 S v1 v2, ?_, ?_⟩ <;>
      simp [mat2StarRing, diag2, sz, zm, mz, az, S.zero_add]
  · simp [IsUnitary, mat2StarRing, swapMat2, sz, so, zm, mz, az, S.zero_add, S.one_mul,
      S.mul_one]
  · intro p q
    constructor
    · simp [mat2StarRing, swapMat2, diag2, sz, so, zm, mz, az, S.zero_add, S.one_mul,
        S.mul_one]
    · rintro ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
      refine ⟨⟨S.zero, q, p, S.zero⟩, ?_, ?_⟩ <;>
        simp [mat2StarRing, diag2, sz, zm, mz, az, S.zero_add, hp1, hp2, hq1, hq2]

theorem k4 {K : Type} (S : StarRingData K) (half : K)
    (hh1 : S.mul half (S.add S.one S.one) = S.one)
    (hh2 : S.mul (S.add S.one S.one) half = S.one) (hne : S.one ≠ S.zero) :
      let M := mat2StarRing S
      let e : Mat2 K := ⟨S.one, S.one, S.zero, S.zero⟩
      let p : Mat2 K := ⟨S.one, S.zero, S.zero, S.zero⟩
      let zinv : Mat2 K := ⟨half, S.zero, S.zero, half⟩
      IsIdemp M e ∧
      M.star e ≠ e ∧
      M.mul (kaplanskyZ M e) zinv = M.one ∧
      M.mul zinv (kaplanskyZ M e) = M.one ∧
      M.mul (M.mul e (M.star e)) zinv = p ∧
      IsProj M p ∧
      AlgEquiv M e p := by
  intro M e p zinv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [M, e, IsIdemp, mat2StarRing, sz, so, zm, mz, az, S.zero_add, S.one_mul, S.mul_one]
  · intro h
    have h2 : S.star S.one = S.zero := congrArg Mat2.a21 h
    exact hne ((so S).symm.trans h2)
  · simp [M, e, zinv, kaplanskyZ, mat2StarRing, sz, so, zm, mz, az, nz, nmn, na, S.add_neg,
      S.zero_add, S.one_mul, S.mul_one, hh1, hh2]
  · simp [M, e, zinv, kaplanskyZ, mat2StarRing, sz, so, zm, mz, az, nz, nmn, na, S.add_neg,
      S.zero_add, S.one_mul, S.mul_one, hh1, hh2]
  · simp [M, e, p, zinv, mat2StarRing, sz, so, zm, mz, az, S.zero_add, S.one_mul, S.mul_one,
      hh1, hh2]
  · simp [M, p, IsProj, mat2StarRing, sz, so, zm, mz, az, S.zero_add, S.one_mul, S.mul_one]
  · refine ⟨p, e, ?_, ?_⟩ <;>
      simp [M, e, p, mat2StarRing, sz, so, zm, mz, az, S.zero_add, S.one_mul, S.mul_one]

theorem aux : type_of% @OMA.S_mo_238116.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S e zinv
    exact @k1 R (toRing S) (toStar S) e zinv
  · intro R S
    exact @k2 R (toRing S) (toStar S)
  · intro R S
    obtain ⟨a, b, c⟩ := @k3 R (toRing S) (toStar S)
    obtain ⟨d, e, f⟩ := k3m S
    exact ⟨a, b, c, d, e, f⟩
  · intro K R half h hne
    exact k4 (commStarRing R) half h ((R.mul_comm _ _).trans h) hne

end OMA.W2658

theorem OMA.solution : type_of% @OMA.S_mo_238116.main := OMA.W2658.aux
