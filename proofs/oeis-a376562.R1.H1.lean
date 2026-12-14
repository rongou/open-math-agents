import OMAReductions.R_oeis_a376562_R1
import Mathlib

-- Step H1 of reduction oeis-a376562.R1: Fermat's theorem on 26.
-- Credit: @7fff-zip

/-!
# `x^2 + 2 = y^3` only for `x = 5`, `y = 3`

Classical (Fermat; proof by unique factorisation in `Z[sqrt(-2)]`):

1. `x` is odd: if `x` is even, `x^2 + 2 = 2 (mod 4)` while `y` even gives `8 | y^3`.
2. `Z[sqrt(-2)]` is norm-Euclidean (rounded division; the error has norm at most `3/4` of the
   divisor's norm). The construction follows the one in `proofs/oeis-a089001.lean` on main.
3. `(x + sqrt(-2)) (x - sqrt(-2)) = y^3`, and the two factors are coprime: a common divisor has
   norm dividing `N(2 sqrt(-2)) = 8` and the odd number `x^2 + 2`, so it is a unit.
4. So `x + sqrt(-2)` is a unit times a cube; the units are `±1 = (±1)^3`, so
   `x + sqrt(-2) = (a + b sqrt(-2))^3`. The `sqrt(-2)` coordinate gives `b (3 a^2 - 2 b^2) = 1`,
   so `b = 1`, `a = ±1`, and `x = a^3 - 6 a b^2 = -5 a = 5`, `y = 3`.
-/

namespace OMA.P_oeis_a376562_R1_H1

private abbrev R := Zsqrtd (-2)

private theorem norm_coords (z : R) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  unfold Zsqrtd.norm
  ring

/-- Rounded division in `Z[sqrt(-2)]`. -/
private def rquot (x y : R) : R :=
  let s := x * star y
  ⟨s.re.bdiv y.norm.natAbs, s.im.bdiv y.norm.natAbs⟩

private theorem four_bmod_sq_le (a : ℤ) {D : ℕ} (hD : 0 < D) :
    4 * (a.bmod D) ^ 2 ≤ (D : ℤ) ^ 2 := by
  have h1 := Int.le_bmod (x := a) hD
  have h2 := Int.bmod_le (x := a) hD
  have lo : 0 ≤ (D : ℤ) + 2 * a.bmod D := by omega
  have hi : 0 ≤ (D : ℤ) - 2 * a.bmod D := by omega
  nlinarith only [mul_nonneg lo hi]

private theorem norm_rem_lt (x y : R) (hy : y ≠ 0) :
    (x - y * rquot x y).norm.natAbs < y.norm.natAbs := by
  let D := y.norm.natAbs
  let s := x * star y
  let t := x - y * rquot x y
  have castD : (D : ℤ) = y.norm := Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) y)
  have hD : 0 < D :=
    Int.natAbs_pos.mpr (fun h => hy ((Zsqrtd.norm_eq_zero_iff (by decide) y).mp h))
  have scaled : t * star y = s - (y.norm : R) * rquot x y := by
    dsimp [t, s]
    rw [Zsqrtd.norm_eq_mul_conj]
    ring
  have hre : (t * star y).re = s.re.bmod D := by
    rw [scaled, Zsqrtd.re_sub, Zsqrtd.re_smul, Int.bmod_eq_self_sub_mul_bdiv, castD]
    rfl
  have him : (t * star y).im = s.im.bmod D := by
    rw [scaled, Zsqrtd.im_sub, Zsqrtd.im_smul, Int.bmod_eq_self_sub_mul_bdiv, castD]
    rfl
  have hn := norm_coords (t * star y)
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hre, him] at hn
  have reB := four_bmod_sq_le s.re hD
  have imB := four_bmod_sq_le s.im hD
  rw [castD] at reB imB
  have ypos : 0 < y.norm := by omega
  have lt : t.norm < y.norm := by
    by_contra! h
    nlinarith only [hn, reB, imB, mul_nonneg (sub_nonneg.mpr h) ypos.le, sq_pos_of_pos ypos]
  change t.norm.natAbs < y.norm.natAbs
  have key : ((t.norm.natAbs : ℕ) : ℤ) < ((y.norm.natAbs : ℕ) : ℤ) := by
    rw [Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) t),
      Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) y)]
    exact lt
  exact_mod_cast key

private noncomputable instance euclid : EuclideanDomain R :=
  { Zsqrtd.commRing, Zsqrtd.nontrivial with
    quotient := rquot
    remainder := fun x y => x - y * rquot x y
    quotient_zero := by intro a; simp [rquot]; rfl
    quotient_mul_add_remainder_eq := by intro a b; abel
    r := fun a b => a.norm.natAbs < b.norm.natAbs
    r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
    remainder_lt := fun a _ hb => norm_rem_lt a _ hb
    mul_left_not_lt := by
      intro a b hb
      rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      have pos :=
        Int.natAbs_pos.mpr (fun h => hb ((Zsqrtd.norm_eq_zero_iff (by decide) b).mp h))
      exact not_lt_of_ge (Nat.le_mul_of_pos_right _ pos) }

private theorem norm_dvd_of_dvd {a b : R} (h : a ∣ b) : a.norm ∣ b.norm := by
  obtain ⟨w, rfl⟩ := h
  rw [Zsqrtd.norm_mul]
  exact dvd_mul_right _ _

/-- The units of `Z[sqrt(-2)]` are `±1`. -/
private theorem unit_eq (u : R) (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide) u).mpr hu
  rw [norm_coords] at hn
  have him : u.im = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  have hre : u.re = 1 ∨ u.re = -1 := by
    have h1 : u.re ≤ 1 := by nlinarith [sq_nonneg (u.re - 1), sq_nonneg u.im]
    have h2 : -1 ≤ u.re := by nlinarith [sq_nonneg (u.re + 1), sq_nonneg u.im]
    have h3 : u.re ≠ 0 := by intro h0; rw [h0, him] at hn; norm_num at hn
    omega
  rcases hre with h | h
  · left; ext <;> simp [h, him]
  · right; ext <;> simp [h, him]

private theorem odd_of_eq {x y : ℕ} (h : x ^ 2 + 2 = y ^ 3) : x % 2 = 1 := by
  by_contra hx
  obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
  have hy : Even (y ^ 3) := ⟨2 * t ^ 2 + 1, by rw [← h]; ring⟩
  obtain ⟨s, rfl⟩ : ∃ s, y = 2 * s := by
    rcases (Nat.even_pow.mp hy).1 with ⟨s, hs⟩
    exact ⟨s, by omega⟩
  have : 4 * t ^ 2 + 2 = 8 * s ^ 3 := by
    rw [show 4 * t ^ 2 = (2 * t) ^ 2 by ring, show 8 * s ^ 3 = (2 * s) ^ 3 by ring]; exact h
  omega

end OMA.P_oeis_a376562_R1_H1

open OMA.P_oeis_a376562_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a376562_R1.H1 := by
  intro x y h
  classical
  have hxo := odd_of_eq h
  have hZ : (x : ℤ) ^ 2 + 2 = (y : ℤ) ^ 3 := by exact_mod_cast h
  set α : R := ⟨(x : ℤ), 1⟩ with hαdef
  set β : R := ⟨(x : ℤ), -1⟩ with hβdef
  have hαβ : α * β = ((y : ℤ) : R) ^ 3 := by
    have e : α * β = (((x : ℤ) ^ 2 + 2 : ℤ) : R) := by
      ext <;> simp only [hαdef, hβdef, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast,
        Zsqrtd.im_intCast] <;> ring
    rw [e, hZ, Int.cast_pow]
  have hrel : IsRelPrime α β := by
    intro δ hα hβ
    have h8 : δ.norm ∣ 8 := by
      have := norm_dvd_of_dvd (dvd_sub hα hβ)
      have e : (α - β).norm = 8 := by
        rw [norm_coords]; norm_num [hαdef, hβdef]
      rwa [e] at this
    have hodd : δ.norm ∣ (x : ℤ) ^ 2 + 2 := by
      have := norm_dvd_of_dvd hα
      have e : α.norm = (x : ℤ) ^ 2 + 2 := by rw [norm_coords]; simp [hαdef]
      rwa [e] at this
    have hnn : 0 ≤ δ.norm := Zsqrtd.norm_nonneg (by decide) δ
    have h1 : δ.norm = 1 := by
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hnn
      rw [hn] at h8 hodd
      have h8' : n ∣ 8 := by exact_mod_cast h8
      have hodd' : n ∣ x ^ 2 + 2 := by exact_mod_cast hodd
      have hmem : n ∈ Nat.divisors 8 := Nat.mem_divisors.mpr ⟨h8', by norm_num⟩
      have hset : Nat.divisors 8 = {1, 2, 4, 8} := by decide
      rw [hset] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hx2 : (x ^ 2 + 2) % 2 = 1 := by
        rcases Nat.even_or_odd x with he | ho
        · obtain ⟨t, ht⟩ := he; omega
        · obtain ⟨t, ht⟩ := ho; subst ht; ring_nf; omega
      rcases hmem with rfl | rfl | rfl | rfl
      · simp [hn]
      all_goals (exfalso; obtain ⟨w, hw⟩ := hodd'; omega)
    exact (Zsqrtd.norm_eq_one_iff' (by decide) δ).mp h1
  have hcop : IsCoprime α β := hrel.isCoprime
  obtain ⟨γ, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hαβ
  obtain ⟨δ, hδ⟩ : ∃ δ : R, δ ^ 3 = α := by
    rcases unit_eq (u : R) u.isUnit with h1 | h1
    · exact ⟨γ, by rw [← hu, h1, mul_one]⟩
    · exact ⟨-γ, by rw [← hu, h1]; ring⟩
  have hre : δ.re ^ 3 - 6 * δ.re * δ.im ^ 2 = (x : ℤ) := by
    have := congrArg Zsqrtd.re hδ
    simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, hαdef] at this
    linear_combination this
  have him : 3 * δ.re ^ 2 * δ.im - 2 * δ.im ^ 3 = 1 := by
    have := congrArg Zsqrtd.im hδ
    simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, hαdef] at this
    linear_combination this
  have hb : δ.im * (3 * δ.re ^ 2 - 2 * δ.im ^ 2) = 1 := by linear_combination him
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hb with hb1 | hb1
  · rw [hb1] at him hre
    have ha2 : δ.re ^ 2 = 1 := by linarith
    have ha : δ.re = 1 ∨ δ.re = -1 := by
      have h1 : δ.re ≤ 1 := by nlinarith [sq_nonneg (δ.re - 1)]
      have h2 : -1 ≤ δ.re := by nlinarith [sq_nonneg (δ.re + 1)]
      have h3 : δ.re ≠ 0 := by intro h0; rw [h0] at ha2; norm_num at ha2
      omega
    rcases ha with ha | ha
    · rw [ha] at hre; norm_num at hre; omega
    · rw [ha] at hre; norm_num at hre
      have hx5 : x = 5 := by omega
      subst hx5
      refine ⟨rfl, ?_⟩
      have h27 : y ^ 3 = 3 ^ 3 := by rw [← h]; norm_num
      exact Nat.pow_left_injective (by norm_num) h27
  · rw [hb1] at him
    have : 3 * δ.re ^ 2 = 1 := by linarith
    omega
