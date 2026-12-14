import OMAStatements.S_arxiv_2004_12048
import Mathlib

namespace OMA.X200412048
open OMA.S_arxiv_2004_12048

theorem twoNe (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have h2 := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this
  exact hp2 h2

/-- reduction map -/
noncomputable def red (p k : ℕ) (hk : 1 ≤ k) : ZMod (p ^ k) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)

theorem unitOf (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) (t : ZMod (p ^ k))
    (ht : red p k hk t ≠ 0) : IsUnit t := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have e : ((t.val : ℕ) : ZMod (p ^ k)) = t := ZMod.natCast_zmod_val t
  rw [← e] at ht ⊢
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at ht
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ ((Nat.coprime_comm.trans (Nat.Prime.coprime_iff_not_dvd hp.out)).2 ht)

theorem uniq (p k : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) (x y : ZMod (p ^ k))
    (hx : red p k hk x ≠ 0) (hxy : y ^ 2 = x ^ 2) : y = x ∨ y = -x := by
  have hprod : (y - x) * (y + x) = 0 := by
    have : (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
    rw [this, hxy, sub_self]
  by_cases hs : red p k hk (y + x) = 0
  · have hd : red p k hk (y - x) ≠ 0 := by
      intro hd
      have h1 : red p k hk (y + x) + red p k hk (y - x) = 2 * red p k hk y := by
        rw [← map_add]; rw [show y + x + (y - x) = 2 * y by ring, map_mul, map_ofNat]
      rw [hs, hd, add_zero] at h1
      have hy0 : red p k hk y = 0 := by
        rcases mul_eq_zero.1 h1.symm with h | h
        · exact absurd h (twoNe p hp2)
        · exact h
      have : red p k hk x = 0 := by
        have h2 : red p k hk (y + x) = red p k hk y + red p k hk x := map_add _ _ _
        rw [hs, hy0, zero_add] at h2
        exact h2.symm
      exact hx this
    right
    have hu := unitOf p k hk _ hd
    have : y + x = 0 := (hu.mul_right_eq_zero).1 hprod
    linear_combination this
  · left
    have hu := unitOf p k hk _ hs
    have : y - x = 0 := (hu.mul_left_eq_zero).1 hprod
    linear_combination this

theorem lin (n : ℕ) [NeZero n] (g : ZMod n →+ ZMod n) (a : ZMod n) : g a = a * g 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← nsmul_one, map_nsmul]
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem qeq (p r m : ℕ) [hp : Fact p.Prime] (a b : ZMod (p ^ r)) :
    q p r m a = q p r m b ↔
      ((p ^ r : ℕ) : ℤ) ∣ ((m * a.val ^ 2 : ℕ) : ℤ) - ((m * b.val ^ 2 : ℕ) : ℤ) := by
  unfold q
  have hP : ((p : ℚ) ^ r) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul, mul_one, div_sub_div_same, eq_div_iff hP] at hn
    have : ((((m * a.val ^ 2 : ℕ) : ℤ) - ((m * b.val ^ 2 : ℕ) : ℤ) : ℤ) : ℚ) =
        (((p ^ r : ℕ) : ℤ) * n : ℤ) := by
      push_cast at hn ⊢
      linear_combination -hn
    exact_mod_cast this
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul, mul_one, div_sub_div_same, eq_div_iff hP]
    have := congrArg (Int.cast : ℤ → ℚ) hn
    push_cast at this ⊢
    linear_combination -this

theorem existsRoot (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) (hsq : IsSquare (a : ZMod p)) :
    ∃ x : ZMod (p ^ k), x ^ 2 = (a : ZMod (p ^ k)) := by
  obtain ⟨y0, hy0⟩ := hsq
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C (a : ℤ_[p])
  let a0 : ℤ_[p] := ((y0.val : ℕ) : ℤ_[p])
  have hred : PadicInt.toZMod a0 = y0 := by
    simp [a0]
  have nlt : ∀ z : ℤ_[p], ‖z‖ < 1 ↔ PadicInt.toZMod z = 0 := by
    intro z
    rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod,
      RingHom.mem_ker]
  have hF : F.aeval a0 = a0 ^ 2 - (a : ℤ_[p]) := by simp [F]
  have hF' : F.derivative.aeval a0 = 2 * a0 := by simp [F, one_add_one_eq_two]
  have h1 : ‖F.aeval a0‖ < 1 := by
    rw [hF, nlt, map_sub, map_pow, hred, map_intCast, sq, ← hy0, sub_self]
  have h2 : ‖F.derivative.aeval a0‖ = 1 := by
    rw [hF', ← PadicInt.isUnit_iff]
    by_contra hc
    have : 2 * a0 ∈ nonunits ℤ_[p] := hc
    rw [PadicInt.mem_nonunits, nlt, map_mul, hred, map_ofNat] at this
    rcases mul_eq_zero.1 this with h | h
    · exact twoNe p hp2 h
    · apply ha; rw [hy0, h, mul_zero]
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := a0) (by rw [h2]; simpa using h1)
  refine ⟨PadicInt.toZModPow k z, ?_⟩
  have hz2 : z ^ 2 = (a : ℤ_[p]) := by
    have : F.aeval z = z ^ 2 - (a : ℤ_[p]) := by simp [F]
    rw [this] at hz
    exact sub_eq_zero.1 hz
  rw [← map_pow, hz2, map_intCast]

end OMA.X200412048

open OMA.S_arxiv_2004_12048 OMA.X200412048 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12048.main := by
  refine ⟨?_, ?_⟩
  · intro p hp hp2 k hk a hpa
    have ha : (a : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hpa
    refine ⟨?_, ?_⟩
    · intro hl x hx
      rw [legendreSym.eq_neg_one_iff] at hl
      apply hl
      refine ⟨red p k hk x, ?_⟩
      have := congrArg (red p k hk) hx
      rw [map_pow, map_intCast] at this
      rw [← this]; ring
    · intro hl
      rw [legendreSym.eq_one_iff p ha] at hl
      obtain ⟨x, hx⟩ := existsRoot p hp2 k a ha hl
      have hxr : red p k hk x ≠ 0 := by
        intro h0
        apply ha
        have := congrArg (red p k hk) hx
        rw [map_pow, map_intCast, h0] at this
        rw [← this]; ring
      refine ⟨x, ?_, ?_⟩
      · intro h
        apply hxr
        have h2 : (2 : ZMod (p ^ k)) * x = 0 := by linear_combination h
        have := congrArg (red p k hk) h2
        rw [map_mul, map_ofNat, map_zero] at this
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (twoNe p hp2)
        · exact h
      · ext y
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hy
          exact uniq p k hp2 hk x y hxr (by rw [hy, hx])
        · rintro (rfl | rfl)
          · exact hx
          · rw [neg_sq]; exact hx
  · intro p r m hp hp2 hr hm1 hmp _
    haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    have hred1 : red p r hr 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
    have hneg : ∀ a : ZMod (p ^ r), q p r m (-a) = q p r m a := by
      intro a
      rw [qeq]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
      ring
    have hne : AddEquiv.refl (ZMod (p ^ r)) ≠ AddEquiv.neg _ := by
      intro h
      have h1 := congrArg (fun f : ZMod (p ^ r) ≃+ ZMod (p ^ r) => f 1) h
      simp only [AddEquiv.refl_apply, AddEquiv.neg_apply] at h1
      have h2 : (2 : ZMod (p ^ r)) = 0 := by linear_combination h1
      have := congrArg (red p r hr) h2
      rw [map_ofNat, map_zero] at this
      exact twoNe p hp2 this
    refine ⟨?_, hne⟩
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hf
      have hlin : ∀ a, f a = a * f 1 := fun a => lin (p ^ r) f.toAddMonoidHom a
      have h1 := hf 1
      rw [qeq] at h1
      have hc : (f 1) ^ 2 = (1 : ZMod (p ^ r)) ^ 2 := by
        have hcop : IsCoprime ((p ^ r : ℕ) : ℤ) (m : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          have : Nat.Coprime (p ^ r) m := by
            apply Nat.Coprime.pow_left
            exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 (fun h => by
              have := Nat.le_of_dvd (by omega) h; omega)
          exact_mod_cast this
        have h1' : ((p ^ r : ℕ) : ℤ) ∣ (m : ℤ) * (((f 1).val ^ 2 : ℕ) - ((1 : ZMod (p ^ r)).val ^ 2 : ℕ) : ℤ) := by
          have e : ((m * (f 1).val ^ 2 : ℕ) : ℤ) - ((m * (1 : ZMod (p ^ r)).val ^ 2 : ℕ) : ℤ) =
              (m : ℤ) * (((f 1).val ^ 2 : ℕ) - ((1 : ZMod (p ^ r)).val ^ 2 : ℕ) : ℤ) := by
            push_cast; ring
          rw [← e]; exact h1
        have h3 := hcop.dvd_of_dvd_mul_left h1'
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
        push_cast at h3
        simp only [ZMod.natCast_val, ZMod.cast_id', id_eq] at h3
        exact sub_eq_zero.1 h3
      rcases uniq p r hp2 hr 1 (f 1) hred1 hc with h | h
      · left
        ext a
        rw [hlin a, h, mul_one, AddEquiv.refl_apply]
      · right
        ext a
        rw [hlin a, h, mul_neg_one, AddEquiv.neg_apply]
    · rintro (rfl | rfl)
      · intro a; rfl
      · intro a
        rw [AddEquiv.neg_apply]
        exact hneg a
