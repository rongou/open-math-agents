import OMAStatements.S_mo_458116

-- Credit: @bigdegenenergy.

open NumberField ClassGroup Ideal
open scoped NumberField nonZeroDivisors
open OMA.S_mo_458116 (classGroupRelNorm relNorm0 minusClassGroup relativeClassGroup)

namespace OMA.R_mo_458116_R1

/-- In the split case the natural projection gives the full comparison. More
    generally it gives a bijection on elements killed by an odd exponent. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ N : ClassGroup (𝓞 (CyclotomicField p ℚ)) →*
          ClassGroup (𝓞 (maximalRealSubfield (CyclotomicField p ℚ))),
      (∀ c, N c = classGroupRelNorm
        (𝓞 (maximalRealSubfield (CyclotomicField p ℚ))) (𝓞 (CyclotomicField p ℚ)) c) ∧
      ∀ n : ℕ,
        (Odd n ∨ Odd (Nat.card (ClassGroup (𝓞 (maximalRealSubfield (CyclotomicField p ℚ))))) ∨ p = 2) →
        ∀ q : minusClassGroup p, q ^ n = 1 →
          ∃! c : N.ker, c ^ n = 1 ∧ (QuotientGroup.mk c.1 : minusClassGroup p) = q

/-- Only the 2-primary comparison for odd primes with even real class number
    remains. We ask for an abstract isomorphism, not necessarily the natural map.
    Taking the 2-power large enough captures the full 2-primary groups. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p →
    Even (Nat.card (ClassGroup (𝓞 (maximalRealSubfield (CyclotomicField p ℚ))))) →
    ∀ (N : ClassGroup (𝓞 (CyclotomicField p ℚ)) →*
          ClassGroup (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))),
      (∀ c, N c = classGroupRelNorm
        (𝓞 (maximalRealSubfield (CyclotomicField p ℚ))) (𝓞 (CyclotomicField p ℚ)) c) →
      ∀ k : ℕ, Nonempty (
        (powMonoidHom (α := minusClassGroup p) (2 ^ k)).ker ≃*
        (powMonoidHom (α := N.ker) (2 ^ k)).ker)

section Norm

universe u

variable (R S : Type u) [CommRing R] [CommRing S]
  [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

private theorem norm_mk0 (I : (Ideal S)⁰) :
    classGroupRelNorm R S (ClassGroup.mk0 I) = ClassGroup.mk0 (relNorm0 R S I) := by
  classical
  let J := (ClassGroup.mk0_surjective (R := S) (ClassGroup.mk0 I)).choose
  change ClassGroup.mk0 (relNorm0 R S J) = ClassGroup.mk0 (relNorm0 R S I)
  have hj : ClassGroup.mk0 J = ClassGroup.mk0 I :=
    (ClassGroup.mk0_surjective (R := S) (ClassGroup.mk0 I)).choose_spec
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp hj
  have hn := congrArg (Ideal.relNorm R : Ideal S → Ideal R) hxy
  simp only [map_mul, Ideal.relNorm_singleton] at hn
  refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨Algebra.intNorm R S x, Algebra.intNorm R S y, ?_, ?_, hn⟩
  · exact Algebra.intNorm_ne_zero.mpr hx
  · exact Algebra.intNorm_ne_zero.mpr hy

private theorem normHom_exists :
    ∃ N : ClassGroup S →* ClassGroup R, ∀ c, N c = classGroupRelNorm R S c := by
  refine ⟨{ toFun := classGroupRelNorm R S
            map_one' := ?_
            map_mul' := ?_ }, fun _ => rfl⟩
  · rw [← map_one (ClassGroup.mk0 (R := S)), norm_mk0, ← map_one (ClassGroup.mk0 (R := R))]
    congr 1
    apply Subtype.ext
    exact map_one (Ideal.relNorm R : Ideal S →*₀ Ideal R)
  · intro a b
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective (R := S) a
    obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective (R := S) b
    rw [← map_mul (ClassGroup.mk0 (R := S)), norm_mk0, norm_mk0, norm_mk0,
      ← map_mul (ClassGroup.mk0 (R := R))]
    congr 1
    apply Subtype.ext
    exact map_mul (Ideal.relNorm R : Ideal S →*₀ Ideal R) _ _

private theorem norm_transfer (N : ClassGroup S →* ClassGroup R)
    (hN : ∀ c, N c = classGroupRelNorm R S c) (a : ClassGroup R) :
    N (extendedHom R S a) = a ^ Module.finrank R S := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective (R := R) a
  rw [hN, extendedHom_mk0, norm_mk0, ← map_pow]
  congr 1
  apply Subtype.ext
  exact Ideal.relNorm_algebraMap S (I : Ideal R)

end Norm

private theorem cyclotomic_relative_degree (p : ℕ) [Fact p.Prime] :
    Module.finrank (𝓞 (maximalRealSubfield (CyclotomicField p ℚ))) (𝓞 (CyclotomicField p ℚ)) =
      if p = 2 then 1 else 2 := by
  let L := CyclotomicField p ℚ
  let F := maximalRealSubfield L
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI : IsCyclotomicExtension {p} ℚ L := CyclotomicField.isCyclotomicExtension p ℚ
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
  by_cases hp : p = 2
  · rw [if_pos hp]
    have hL : Module.finrank ℚ L = 1 := by
      rw [IsCyclotomicExtension.Rat.finrank (k := p), hp]
      decide
    have h := Module.finrank_mul_finrank ℚ F L
    rw [hL] at h
    exact Nat.eq_one_of_dvd_one ⟨Module.finrank ℚ F, by simpa [mul_comm] using h.symm⟩
  · rw [if_neg hp]
    have hp' : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)
    haveI : IsCMField L := IsCyclotomicExtension.Rat.isCMField L (S := {p}) ⟨p, rfl, hp'⟩
    exact Algebra.IsQuadraticExtension.finrank_eq_two F L

/-- The canonical projection on `n`-torsion is bijective if the degree power is
bijective on the base group, or if the degree is coprime to `n`. -/
private theorem canonical_lift {A G : Type*} [CommGroup A] [CommGroup G]
    (t : A →* G) (N : G →* A) (d n : ℕ) (hNt : ∀ a, N (t a) = a ^ d)
    (h : Function.Bijective (fun a : A => a ^ d) ∨ d.Coprime n)
    (q : G ⧸ t.range) (hq : q ^ n = 1) :
    ∃! c : N.ker, c ^ n = 1 ∧ (QuotientGroup.mk c.1 : G ⧸ t.range) = q := by
  let Q := QuotientGroup.mk' t.range
  let f : N.ker →* G ⧸ t.range := Q.comp N.ker.subtype
  change ∃! c : N.ker, c ^ n = 1 ∧ f c = q
  have t_eq_one (a : A) : Q (t a) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  have trivial (z : N.ker) (hz : f z = 1)
      (he : Function.Injective (fun a : A => a ^ d) ∨ (d.Coprime n ∧ z ^ n = 1)) : z = 1 := by
    obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff z.1).mp hz
    have had : a ^ d = 1 := by rw [← hNt, ha]; exact z.2
    apply Subtype.ext
    change z.1 = 1
    rcases he with hi | ⟨hc, hzn⟩
    · have ha1 : a = 1 := hi (had.trans (one_pow d).symm)
      rw [← ha, ha1, map_one]
    · have hzd : z.1 ^ d = 1 := by rw [← ha, ← map_pow, had, map_one]
      exact (pow_eq_one_iff_of_coprime hc).mp ⟨hzd, congrArg Subtype.val hzn⟩
  have lift_one : ∃ c : N.ker, c ^ n = 1 ∧ f c = q := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective t.range q
    rcases h with hb | hc
    · obtain ⟨a, ha⟩ := hb.2 (N g)
      change a ^ d = N g at ha
      let w : N.ker := ⟨g / t a, by change N (g / t a) = 1; rw [map_div, hNt, ha, div_self']⟩
      have hwq : f w = q := by
        change Q (g / t a) = q
        rw [map_div, t_eq_one, div_one, hg]
      refine ⟨w, trivial (w ^ n) ?_ (Or.inl hb.1), hwq⟩
      rw [map_pow, hwq, hq]
    · let w : N.ker := ⟨g ^ d / t (N g), by
        change N (g ^ d / t (N g)) = 1
        rw [map_div, map_pow, hNt, div_self']⟩
      have hwq : f w = q ^ d := by
        change Q (g ^ d / t (N g)) = q ^ d
        rw [map_div, map_pow, t_eq_one, div_one, hg]
      have hgn : Q (g ^ n) = 1 := by rw [map_pow, hg, hq]
      obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff (g ^ n)).mp hgn
      have hw : w ^ n = 1 := by
        apply Subtype.ext
        change (g ^ d / t (N g)) ^ n = 1
        have ht : t (N g) ^ n = (g ^ n) ^ d := by
          rw [← map_pow t, ← map_pow N, ← ha, hNt, map_pow t]
        rw [div_pow, ht, ← pow_mul, ← pow_mul, Nat.mul_comm d n, div_self']
      obtain ⟨b, hb⟩ := exists_pow_eq_self_of_coprime (x := q) (hc.of_dvd_right (orderOf_dvd_of_pow_eq_one hq))
      refine ⟨w ^ b, ?_, by rw [map_pow, hwq, hb]⟩
      rw [← pow_mul, Nat.mul_comm b n, pow_mul, hw, one_pow]
  obtain ⟨w, hwn, hwq⟩ := lift_one
  refine ⟨w, ⟨hwn, hwq⟩, ?_⟩
  rintro z ⟨hzn, hzq⟩
  apply div_eq_one.mp
  refine trivial (z / w) (by rw [map_div, hzq, hwq, div_self']) ?_
  exact h.elim (fun hb => Or.inl hb.1) (fun hc => Or.inr ⟨hc, by rw [div_pow, hzn, hwn, div_self']⟩)

/-- The norm of an extended ideal gives the degree power; in odd degree-one
or odd-class-number (and odd-torsion) cases the canonical lift applies. -/
theorem proved_H1 : H1 := by
  intro p hp
  let L := CyclotomicField p ℚ
  let F := maximalRealSubfield L
  obtain ⟨N, hN⟩ := normHom_exists (𝓞 F) (𝓞 L)
  refine ⟨N, hN, ?_⟩
  intro n hn q hq
  have hNt := norm_transfer (𝓞 F) (𝓞 L) N hN
  rw [cyclotomic_relative_degree p] at hNt
  refine canonical_lift (extendedHom (𝓞 F) (𝓞 L)) N _ n hNt ?_ q hq
  by_cases hp2 : p = 2
  · rw [if_pos hp2]
    left
    simp only [pow_one]
    exact ⟨fun _ _ h => h, fun a => ⟨a, rfl⟩⟩
  · rw [if_neg hp2]
    rcases hn with hodd | hreal | heq
    · exact Or.inr hodd.coprime_two_right.symm
    · exact Or.inl hreal.coprime_two_right.pow_left_bijective
    · exact (hp2 heq).elim

/-- Multiplication identifies the two coprime power-torsion subgroups with the
whole group when the product of the exponents annihilates the group. -/
private theorem coprime_product (G : Type*) [CommGroup G] (m n : ℕ)
    (hmn : m.Coprime n) (hG : ∀ x : G, x ^ (m * n) = 1) :
    Nonempty ((powMonoidHom (α := G) m).ker × (powMonoidHom (α := G) n).ker ≃* G) := by
  let M := (powMonoidHom (α := G) m).ker
  let P := (powMonoidHom (α := G) n).ker
  let f : M × P →* G :=
    { toFun := fun z => z.1.1 * z.2.1
      map_one' := one_mul 1
      map_mul' := by intro x y; change (x.1.1 * y.1.1) * (x.2.1 * y.2.1) = _; ac_rfl }
  refine ⟨MulEquiv.ofBijective f ⟨(injective_iff_map_eq_one f).mpr ?_, ?_⟩⟩
  · rintro ⟨x, y⟩ h
    change x.1 * y.1 = 1 at h
    have hx : (x : G) ^ m = 1 := x.2
    have hy : (y : G) ^ n = 1 := y.2
    have heq := eq_inv_of_mul_eq_one_left h
    have hx' : (x : G) ^ n = 1 := by rw [heq, inv_pow, hy, inv_one]
    have hx1 := (pow_eq_one_iff_of_coprime hmn).mp ⟨hx, hx'⟩
    have hy1 : y.1 = 1 := by rwa [hx1, one_mul] at h
    exact Prod.ext (Subtype.ext hx1) (Subtype.ext hy1)
  · intro x
    have hbez : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, hmn.gcd_eq_one, Nat.cast_one]
    have hm : (x ^ n) ^ m = 1 := by rw [← pow_mul, Nat.mul_comm, hG]
    have hn : (x ^ m) ^ n = 1 := by rw [← pow_mul, hG]
    have hm' : ((x ^ n) ^ m.gcdB n) ^ m = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hm, one_zpow]
    have hn' : ((x ^ m) ^ m.gcdA n) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hn, one_zpow]
    refine ⟨(⟨_, hm'⟩, ⟨_, hn'⟩), ?_⟩
    change (x ^ n) ^ m.gcdB n * (x ^ m) ^ m.gcdA n = x
    rw [mul_comm, ← zpow_natCast x m, ← zpow_natCast x n, ← zpow_mul, ← zpow_mul,
      ← zpow_add, hbez, zpow_one]

private theorem torsion_comparison {G A : Type*} [CommGroup G] [CommGroup A]
    (t : A →* G) (N : G →* A) (n : ℕ)
    (h : ∀ q : G ⧸ t.range, q ^ n = 1 →
      ∃! c : N.ker, c ^ n = 1 ∧ (QuotientGroup.mk c.1 : G ⧸ t.range) = q) :
    Nonempty ((powMonoidHom (α := G ⧸ t.range) n).ker ≃* (powMonoidHom (α := N.ker) n).ker) := by
  let f := (QuotientGroup.mk' t.range).comp N.ker.subtype
  let f' : (powMonoidHom (α := N.ker) n).ker →* (powMonoidHom (α := G ⧸ t.range) n).ker :=
    (f.comp (powMonoidHom n).ker.subtype).codRestrict _ (fun x => by
      change f x.1 ^ n = 1
      rw [← map_pow, show x.1 ^ n = 1 from x.2, map_one])
  refine ⟨(MulEquiv.ofBijective f' ⟨?_, ?_⟩).symm⟩
  · intro x y hxy
    have hxy' : f x.1 = f y.1 := congrArg Subtype.val hxy
    have hx : f x.1 ^ n = 1 := (f' x).2
    obtain ⟨z, _, hz⟩ := h (f x.1) hx
    exact Subtype.ext ((hz _ ⟨x.2, rfl⟩).trans (hz _ ⟨y.2, hxy'.symm⟩).symm)
  · intro q
    obtain ⟨x, ⟨hx, he⟩, _⟩ := h q.1 q.2
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩

private theorem all_torsion (G : Type*) [CommGroup G] (n : ℕ) (h : ∀ x : G, x ^ n = 1) :
    Nonempty ((powMonoidHom (α := G) n).ker ≃* G) := by
  refine ⟨MulEquiv.ofBijective (powMonoidHom n).ker.subtype ⟨Subtype.val_injective, ?_⟩⟩
  exact fun x => ⟨⟨x, h x⟩, rfl⟩

/-- Split the common ambient class-group exponent into an odd factor and a
power of two. The odd factors match canonically; only the even-class-number
2-primary factors require the second hypothesis. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_458116.main := by
  intro h₁ h₂ p hp
  obtain ⟨N, hN, hc⟩ := h₁ p
  let T := extendedHom (𝓞 (maximalRealSubfield (CyclotomicField p ℚ))) (𝓞 (CyclotomicField p ℚ))
  let G := ClassGroup (𝓞 (CyclotomicField p ℚ))
  let Q := minusClassGroup p
  let m := Nat.card G
  have hK (x : N.ker) : x ^ m = 1 := Subtype.ext (pow_card_eq_one' (x := (x : G)))
  have hQ (x : Q) : x ^ m = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective T.range x
    rw [← map_pow, pow_card_eq_one', map_one]
  have comparison : Nonempty (Q ≃* N.ker) := by
    by_cases hreal : Odd (Nat.card (ClassGroup (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))))
    · obtain ⟨e⟩ := torsion_comparison T N m (hc m (Or.inr (Or.inl hreal)))
      obtain ⟨eQ⟩ := all_torsion Q m hQ
      obtain ⟨eK⟩ := all_torsion N.ker m hK
      exact ⟨eQ.symm.trans (e.trans eK)⟩
    by_cases hp2 : p = 2
    · obtain ⟨e⟩ := torsion_comparison T N m (hc m (Or.inr (Or.inr hp2)))
      obtain ⟨eQ⟩ := all_torsion Q m hQ
      obtain ⟨eK⟩ := all_torsion N.ker m hK
      exact ⟨eQ.symm.trans (e.trans eK)⟩
    have hp' : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2)
    obtain ⟨k, j, hj, hm⟩ := Nat.exists_eq_two_pow_mul_odd
      (show m ≠ 0 from Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)
    have hcop : (2 ^ k).Coprime j := hj.coprime_two_right.symm.pow_left k
    obtain ⟨eQ⟩ := coprime_product Q (2 ^ k) j hcop (by simpa only [← hm] using hQ)
    obtain ⟨eK⟩ := coprime_product N.ker (2 ^ k) j hcop (by simpa only [← hm] using hK)
    obtain ⟨e₂⟩ := h₂ p hp' (Nat.not_odd_iff_even.mp hreal) N hN k
    obtain ⟨eo⟩ := torsion_comparison T N j (hc j (Or.inl hj))
    exact ⟨eQ.symm.trans ((e₂.prodCongr eo).trans eK)⟩
  obtain ⟨e⟩ := comparison
  let E : N.ker ≃ relativeClassGroup p :=
    { toFun := fun x => ⟨x.1, (hN x.1).symm.trans x.2⟩
      invFun := fun x => ⟨x.1, (hN x.1).trans x.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  refine ⟨e.toEquiv.trans E, ?_⟩
  intro a b
  exact congrArg Subtype.val (e.map_mul a b)

end OMA.R_mo_458116_R1
