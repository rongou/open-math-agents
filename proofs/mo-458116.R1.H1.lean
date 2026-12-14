import OMAReductions.R_mo_458116_R1

-- Credit: @bigdegenenergy.

open NumberField
open scoped NumberField nonZeroDivisors
open OMA.S_mo_458116 (classGroupRelNorm relNorm0 minusClassGroup)

namespace OMA.Mo458116StepOne

section IdealNorm

universe u

variable (R S : Type u) [CommRing R] [CommRing S]
  [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

-- Taking norms of an equality up to nonzero principal factors preserves
-- the ideal class. In particular the choice in the definition is harmless.
private lemma on_representatives (I : (Ideal S)⁰) :
    classGroupRelNorm R S (ClassGroup.mk0 I) = ClassGroup.mk0 (relNorm0 R S I) := by
  let h := ClassGroup.mk0_surjective (R := S) (ClassGroup.mk0 I)
  change ClassGroup.mk0 (relNorm0 R S h.choose) = ClassGroup.mk0 (relNorm0 R S I)
  obtain ⟨x, y, hx, hy, e⟩ := ClassGroup.mk0_eq_mk0_iff.mp h.choose_spec
  refine ClassGroup.mk0_eq_mk0_iff.mpr
    ⟨Algebra.intNorm R S x, Algebra.intNorm R S y,
      Algebra.intNorm_ne_zero.mpr hx, Algebra.intNorm_ne_zero.mpr hy, ?_⟩
  simpa only [relNorm0, map_mul, Ideal.relNorm_singleton] using
    congrArg (Ideal.relNorm R : Ideal S → Ideal R) e

private noncomputable def normMap : ClassGroup S →* ClassGroup R where
  toFun := classGroupRelNorm R S
  map_one' := by
    rw [← (ClassGroup.mk0 (R := S)).map_one, on_representatives,
      ← (ClassGroup.mk0 (R := R)).map_one]
    exact congrArg ClassGroup.mk0 (Subtype.ext ((Ideal.relNorm R : Ideal S →*₀ Ideal R).map_one))
  map_mul' := by
    intro a b
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective (R := S) a
    obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective (R := S) b
    rw [← (ClassGroup.mk0 (R := S)).map_mul, on_representatives,
      on_representatives, on_representatives, ← (ClassGroup.mk0 (R := R)).map_mul]
    exact congrArg ClassGroup.mk0 (Subtype.ext ((Ideal.relNorm R : Ideal S →*₀ Ideal R).map_mul _ _))

private lemma norm_of_transfer (a : ClassGroup R) :
    normMap R S (ClassGroup.extendedHom R S a) = a ^ Module.finrank R S := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective (R := R) a
  change classGroupRelNorm R S (ClassGroup.extendedHom R S (ClassGroup.mk0 I)) = _
  rw [ClassGroup.extendedHom_mk0, on_representatives, ← map_pow]
  exact congrArg ClassGroup.mk0 (Subtype.ext (Ideal.relNorm_algebraMap S (I : Ideal R)))

end IdealNorm

private lemma real_degree (p : ℕ) [Fact p.Prime] :
    Module.finrank (𝓞 (maximalRealSubfield (CyclotomicField p ℚ))) (𝓞 (CyclotomicField p ℚ)) =
      if p = 2 then 1 else 2 := by
  let L := CyclotomicField p ℚ
  let F := maximalRealSubfield L
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : IsCyclotomicExtension {p} ℚ L := CyclotomicField.isCyclotomicExtension p ℚ
  change Module.finrank (𝓞 F) (𝓞 L) = _
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
  split_ifs with hp
  · have hL : Module.finrank ℚ L = 1 := by
      rw [IsCyclotomicExtension.Rat.finrank (k := p), hp]
      decide
    have ht := Module.finrank_mul_finrank ℚ F L
    exact Nat.eq_one_of_dvd_one ⟨Module.finrank ℚ F, by rw [← hL, mul_comm, ht]⟩
  · have hp' : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)
    let _ : IsCMField L := IsCyclotomicExtension.Rat.isCMField L (S := {p}) ⟨p, rfl, hp'⟩
    exact Algebra.IsQuadraticExtension.finrank_eq_two F L

-- The projection identifies the n-torsion in the kernel with the n-torsion
-- in the quotient under either of the stated conditions on the degree.
private lemma lift_torsion {A G : Type*} [CommGroup A] [CommGroup G]
    (t : A →* G) (N : G →* A) (d n : ℕ) (ht : ∀ a, N (t a) = a ^ d)
    (hd : Function.Bijective (fun a : A => a ^ d) ∨ d.Coprime n)
    (q : G ⧸ t.range) (hq : q ^ n = 1) :
    ∃! c : N.ker, c ^ n = 1 ∧ (QuotientGroup.mk c.1 : G ⧸ t.range) = q := by
  let π := QuotientGroup.mk' t.range
  have killed (a : A) : π (t a) = 1 := (QuotientGroup.eq_one_iff (t a)).2 ⟨a, rfl⟩
  have kernel_test (g : G) (hg : N g = 1) (hp : π g = 1)
      (hc : Function.Injective (fun a : A => a ^ d) ∨ (d.Coprime n ∧ g ^ n = 1)) : g = 1 := by
    obtain ⟨a, rfl⟩ := (QuotientGroup.eq_one_iff g).1 hp
    rw [ht] at hg
    rcases hc with hi | ⟨hcop, hn⟩
    · have ha : a = 1 := hi (hg.trans (one_pow d).symm)
      rw [ha, map_one]
    · have hdg : t a ^ d = 1 := by rw [← map_pow, hg, map_one]
      exact (pow_eq_one_iff_of_coprime hcop).1 ⟨hdg, hn⟩
  have exists_lift : ∃ g : G, N g = 1 ∧ g ^ n = 1 ∧ π g = q := by
    rcases hd with hb | hcop
    · obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective t.range q
      obtain ⟨a, ha⟩ := hb.2 (N g)
      change a ^ d = N g at ha
      have hN : N (g / t a) = 1 := by rw [map_div, ht, ha, div_self']
      have hπ : π (g / t a) = q := by rw [map_div, killed, div_one, hg]
      refine ⟨g / t a, hN, kernel_test _ ?_ ?_ (Or.inl hb.1), hπ⟩
      · rw [map_pow, hN, one_pow]
      · rw [map_pow, hπ, hq]
    · obtain ⟨b, hb⟩ := exists_pow_eq_self_of_coprime (x := q)
          (hcop.of_dvd_right (orderOf_dvd_of_pow_eq_one hq))
      have hroot : (q ^ b) ^ d = q := by rw [← pow_mul, Nat.mul_comm, pow_mul, hb]
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective t.range (q ^ b)
      have hgn : π (g ^ n) = 1 := by
        rw [map_pow, hg, ← pow_mul, Nat.mul_comm, pow_mul, hq, one_pow]
      obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff (g ^ n)).1 hgn
      refine ⟨g ^ d / t (N g), ?_, ?_, ?_⟩
      · rw [map_div, map_pow, ht, div_self']
      · have he : t (N g) ^ n = (g ^ n) ^ d := by
          rw [← map_pow t, ← map_pow N, ← ha, ht, map_pow t]
        rw [div_pow, he, ← pow_mul, ← pow_mul, Nat.mul_comm d n, div_self']
      · rw [map_div, map_pow, hg, hroot, killed, div_one]
  obtain ⟨g, hNg, hgn, hgq⟩ := exists_lift
  refine ⟨⟨g, hNg⟩, ⟨Subtype.ext hgn, hgq⟩, ?_⟩
  rintro z ⟨hz, hzq⟩
  apply Subtype.ext
  change z.1 = g
  apply div_eq_one.mp
  have hNz : N z.1 = 1 := z.2
  have hzn : z.1 ^ n = 1 := congrArg Subtype.val hz
  change π z.1 = q at hzq
  refine kernel_test _ (by rw [map_div, hNz, hNg, div_self'])
    (by rw [map_div, hzq, hgq, div_self']) ?_
  exact hd.elim (fun hb => Or.inl hb.1)
    (fun hcop => Or.inr ⟨hcop, by rw [div_pow, hzn, hgn, div_self']⟩)

end OMA.Mo458116StepOne

open OMA.Mo458116StepOne

theorem OMA.solution : OMA.R_mo_458116_R1.H1 := by
  intro p hp
  let L := CyclotomicField p ℚ
  let F := maximalRealSubfield L
  refine ⟨normMap (𝓞 F) (𝓞 L), fun _ => rfl, ?_⟩
  intro n hn q hq
  have ht := norm_of_transfer (𝓞 F) (𝓞 L)
  rw [real_degree p] at ht
  refine lift_torsion (ClassGroup.extendedHom (𝓞 F) (𝓞 L)) _ _ n ht ?_ q hq
  by_cases h : p = 2
  · left
    rw [if_pos h]
    simp only [pow_one]
    exact ⟨fun _ _ hxy => hxy, fun a => ⟨a, rfl⟩⟩
  · rw [if_neg h]
    rcases hn with hodd | hcard | heq
    · exact Or.inr hodd.coprime_two_right.symm
    · exact Or.inl hcard.coprime_two_right.pow_left_bijective
    · exact (h heq).elim
