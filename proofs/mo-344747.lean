import OMAStatements.S_mo_344747
import Mathlib

namespace OMA.S_mo_344747.Helpers

open Polynomial

lemma map_zmod_eq_zero_iff (p : ℕ) (h : ℤ[X]) :
    h.map (Int.castRingHom (ZMod p)) = 0 ↔ C (p : ℤ) ∣ h := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp [Polynomial.coeff_map, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma exists_residue (f : ℤ[X]) (hf : f.Monic) (q : ℕ) (hq : 0 < q) (x : Order f) :
    ∃ v : Fin f.natDegree → Fin q, ∃ y : Order f, x = residue f hf q v + (q : Order f) * y := by
  set b : Module.Basis (Fin f.natDegree) ℤ (Order f) := (AdjoinRoot.powerBasis' hf).basis with hb
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  refine ⟨fun i => ⟨(b.repr x i % (q : ℤ)).toNat, ?_⟩, ∑ i, (b.repr x i / (q : ℤ)) • b i, ?_⟩
  · have h0 := Int.emod_nonneg (b.repr x i) hq'.ne'
    have h1 := Int.emod_lt_of_pos (b.repr x i) hq'
    omega
  · conv_lhs => rw [← b.sum_repr x]
    unfold residue
    rw [← hb]
    simp only [zsmul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 := Int.emod_nonneg (b.repr x i) hq'.ne'
    rw [Int.toNat_of_nonneg h0]
    conv_lhs => rw [← Int.emod_add_mul_ediv (b.repr x i) q]
    push_cast
    rw [add_mul, mul_assoc]
    rfl

open Classical in
lemma eq_generated (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : 0 < p) (g : ℤ[X]) (e : ℕ)
    (Q : Ideal (Order f)) (hpQ : (p : Order f) ^ e ∈ Q) (hgQ : (AdjoinRoot.mk f g) ^ e ∈ Q) :
    Q = generated f hf p g e (Finset.univ.filter fun v => residue f hf (p ^ e) v ∈ Q) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨v, y, rfl⟩ := exists_residue f hf (p ^ e) (pow_pos hp e) x
    have hpQ' : ((p ^ e : ℕ) : Order f) ∈ Q := by simpa using hpQ
    have hv : residue f hf (p ^ e) v ∈ Q := by
      have := Q.sub_mem hx (Q.mul_mem_right y hpQ')
      simpa using this
    apply Ideal.add_mem
    · apply Ideal.subset_span
      apply Set.mem_union_right
      exact ⟨v, by simpa using hv, rfl⟩
    · apply Ideal.mul_mem_right
      apply Ideal.subset_span
      apply Set.mem_union_left
      simp
  · unfold generated
    rw [Ideal.span_le]
    rintro x (hx | ⟨v, hv, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hpQ
      · exact hgQ
    · simpa using hv

lemma generated_radical (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (g : ℤ[X])
    (hmax : (primeAt f p g).IsMaximal) (e : ℕ) (he : 0 < e)
    (S : Finset (Fin f.natDegree → Fin (p ^ e)))
    (hS : ∀ v ∈ S, residue f hf (p ^ e) v ∈ primeAt f p g) :
    (generated f hf p g e S).radical = primeAt f p g := by
  have hpP : (p : Order f) ∈ primeAt f p g := Ideal.subset_span (by simp)
  have hgP : AdjoinRoot.mk f g ∈ primeAt f p g := Ideal.subset_span (by simp)
  have hpG : (p : Order f) ^ e ∈ generated f hf p g e S :=
    Ideal.subset_span (Set.mem_union_left _ (by simp))
  have hgG : (AdjoinRoot.mk f g) ^ e ∈ generated f hf p g e S :=
    Ideal.subset_span (Set.mem_union_left _ (by simp))
  apply le_antisymm
  · rw [← hmax.isPrime.radical]
    apply Ideal.radical_mono
    unfold generated
    rw [Ideal.span_le]
    rintro x (hx | ⟨v, hv, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Ideal.pow_mem_of_mem _ hpP e he
      · exact Ideal.pow_mem_of_mem _ hgP e he
    · exact hS v hv
  · unfold primeAt
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.mem_radical_iff.mpr ⟨e, hpG⟩
    · exact Ideal.mem_radical_iff.mpr ⟨e, hgG⟩

lemma generated_isPrimary (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (g : ℤ[X])
    (hmax : (primeAt f p g).IsMaximal) (e : ℕ) (he : 0 < e)
    (S : Finset (Fin f.natDegree → Fin (p ^ e)))
    (hS : ∀ v ∈ S, residue f hf (p ^ e) v ∈ primeAt f p g) :
    (generated f hf p g e S).IsPrimary := by
  apply Ideal.isPrimary_of_isMaximal_radical
  rw [generated_radical f hf p g hmax e he S hS]
  exact hmax

lemma primary_principal_radical {R : Type*} [CommRing R] [IsDomain R] (Q : Ideal R) (a : R)
    (hQ : Q.IsPrimary) (hrad : Q.radical = Ideal.span {a}) :
    ∃ n : ℕ, 0 < n ∧ Q = (Ideal.span {a}) ^ n := by
  classical
  have hQrad : Q ≤ Ideal.span {a} := hrad ▸ Ideal.le_radical
  obtain ⟨hne, hprim⟩ := Ideal.isPrimary_iff.mp hQ
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨1, one_pos, ?_⟩
    rw [pow_one]
    refine le_antisymm hQrad ?_
    rw [Ideal.span_singleton_eq_bot.mpr rfl]
    exact bot_le
  have ha_nu : ¬ IsUnit a := by
    intro hu
    apply hne
    rw [← Ideal.radical_eq_top, hrad, Ideal.span_singleton_eq_top.mpr hu]
  have haQ : a ∈ Q.radical := by
    rw [hrad]
    exact Ideal.mem_span_singleton_self a
  obtain ⟨N, hN⟩ := Ideal.mem_radical_iff.mp haQ
  have hex : ∃ m, ¬ Q ≤ Ideal.span {a ^ m} := by
    refine ⟨N + 1, fun h => ?_⟩
    have := h hN
    rw [Ideal.mem_span_singleton] at this
    obtain ⟨c, hc⟩ := this
    apply ha_nu
    have h1 : a ^ N * (1 - a * c) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, ← hc, sub_self]
    have h2 : a ^ N ≠ 0 := pow_ne_zero _ ha0
    have h3 : 1 - a * c = 0 := (mul_eq_zero.mp h1).resolve_left h2
    exact isUnit_iff_exists_inv.mpr ⟨c, by linear_combination -h3⟩
  have hm_spec : ¬ Q ≤ Ideal.span {a ^ Nat.find hex} := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    apply hm_spec
    rw [h0, pow_zero, Ideal.span_singleton_one]
    exact le_top
  have hm1 : Nat.find hex ≠ 1 := by
    intro h1
    apply hm_spec
    rw [h1, pow_one]
    exact hQrad
  obtain ⟨n, hn_eq⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hn : Q ≤ Ideal.span {a ^ n} := not_not.mp (Nat.find_min hex (by omega))
  have hn1 : ¬ Q ≤ Ideal.span {a ^ (n + 1)} := hn_eq ▸ hm_spec
  obtain ⟨x, hxQ, hx⟩ := SetLike.not_le_iff_exists.mp hn1
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp (hn hxQ)
  have hy : y ∉ Q.radical := by
    rw [hrad, Ideal.mem_span_singleton]
    rintro ⟨z, rfl⟩
    apply hx
    rw [Ideal.mem_span_singleton]
    exact ⟨z, by ring⟩
  have han : a ^ n ∈ Q := by
    rcases hprim (show a ^ n * y ∈ Q by rwa [mul_comm]) with h | h
    · exact h
    · exact absurd h hy
  refine ⟨n, by omega, ?_⟩
  rw [Ideal.span_singleton_pow]
  exact le_antisymm hn (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr han))

lemma pow_eq_zero_of_pow_eq {A : Type*} [CommRing A] {x : A} (hx : IsNilpotent x) {a b : ℕ}
    (hab : a < b) (h : x ^ a = x ^ b) : x ^ a = 0 := by
  have hnil : IsNilpotent (x ^ (b - a)) := by
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, by rw [← pow_mul, mul_comm, pow_mul, hm, zero_pow (by omega)]⟩
  have hu := hnil.isUnit_sub_one
  have h1 : x ^ a * (x ^ (b - a) - 1) = 0 := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hab.le, ← h, sub_self]
  exact (hu.mul_left_eq_zero).mp h1

lemma pow_card_eq_zero {A : Type*} [CommRing A] [Finite A] {x : A} (hx : IsNilpotent x) :
    x ^ Nat.card A = 0 := by
  classical
  haveI := Fintype.ofFinite A
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Nat.card A + 1) => x ^ (k : ℕ)) (by simp [Nat.card_eq_fintype_card])
  have hi := i.isLt
  have hj := j.isLt
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have key : ∃ a, a ≤ Nat.card A ∧ x ^ a = 0 := by
    rcases lt_or_gt_of_ne hij' with h | h
    · exact ⟨i, by omega, pow_eq_zero_of_pow_eq hx h heq⟩
    · exact ⟨j, by omega, pow_eq_zero_of_pow_eq hx h heq.symm⟩
  obtain ⟨a, ha, hxa⟩ := key
  rw [← Nat.add_sub_cancel' ha, pow_add, hxa, zero_mul]

lemma mem_primeAt_iff (p : ℕ) [Fact p.Prime] (f g h : ℤ[X]) :
    AdjoinRoot.mk f h ∈ primeAt f p g ↔
      GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p))) (g.map (Int.castRingHom (ZMod p))) ∣
        h.map (Int.castRingHom (ZMod p)) := by
  unfold primeAt
  have hp0 : ((p : ℤ[X])).map (Int.castRingHom (ZMod p)) = 0 := by simp
  constructor
  · intro hmem
    obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.mp hmem
    obtain ⟨r', rfl⟩ := AdjoinRoot.mk_surjective r
    obtain ⟨s', rfl⟩ := AdjoinRoot.mk_surjective s
    have hmk : AdjoinRoot.mk f h = AdjoinRoot.mk f (r' * (p : ℤ[X]) + s' * g) := by
      rw [← hrs]
      simp
    obtain ⟨t, ht⟩ := AdjoinRoot.mk_eq_mk.mp hmk
    have ht' : h = r' * (p : ℤ[X]) + s' * g + f * t := by
      rw [← ht]
      ring
    rw [ht', Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, hp0, mul_zero, zero_add]
    exact dvd_add (dvd_mul_of_dvd_right (GCDMonoid.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_left (GCDMonoid.gcd_dvd_left _ _) _)
  · intro hd
    have hmem : h.map (Int.castRingHom (ZMod p)) ∈
        Ideal.span {f.map (Int.castRingHom (ZMod p)), g.map (Int.castRingHom (ZMod p))} := by
      rw [← span_gcd]
      exact Ideal.mem_span_singleton.mpr hd
    obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.mp hmem
    obtain ⟨a', rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p)) (ZMod.ringHom_surjective _) A
    obtain ⟨b', rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p)) (ZMod.ringHom_surjective _) B
    have hker : (h - (a' * f + b' * g)).map (Int.castRingHom (ZMod p)) = 0 := by
      rw [Polynomial.map_sub, ← hAB]
      simp [Polynomial.map_add, Polynomial.map_mul]
    obtain ⟨c, hc⟩ := (map_zmod_eq_zero_iff p _).mp hker
    have hh : h = a' * f + b' * g + (p : ℤ[X]) * c := by
      rw [← map_natCast C p, ← hc]
      ring
    rw [hh]
    simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_natCast]
    apply Ideal.add_mem
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

lemma isMaximal_iff_irreducible (p : ℕ) [Fact p.Prime] (f g : ℤ[X]) (hf : f.Monic) :
    (primeAt f p g).IsMaximal ↔
      Irreducible (GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p)))
        (g.map (Int.castRingHom (ZMod p)))) := by
  set d := GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p))) (g.map (Int.castRingHom (ZMod p)))
    with hd
  let ψ : ℤ[X] →+* (ZMod p)[X] ⧸ Ideal.span {d} :=
    (Ideal.Quotient.mk _).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
  have hψf : ∀ a ∈ Ideal.span {f}, ψ a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp only [ψ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      coe_mapRingHom, Polynomial.map_mul]
    exact dvd_mul_of_dvd_right (GCDMonoid.gcd_dvd_left _ _) _
  let Ψ : Order f →+* (ZMod p)[X] ⧸ Ideal.span {d} := Ideal.Quotient.lift (Ideal.span {f}) ψ hψf
  have hΨ : ∀ h, Ψ (AdjoinRoot.mk f h) =
      Ideal.Quotient.mk (Ideal.span {d}) (h.map (Int.castRingHom (ZMod p))) := fun h => rfl
  have hsurj : Function.Surjective Ψ := by
    intro y
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨h, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p)) (ZMod.ringHom_surjective _) y'
    exact ⟨AdjoinRoot.mk f h, hΨ h⟩
  have hker : RingHom.ker Ψ = primeAt f p g := by
    ext x
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [RingHom.mem_ker, hΨ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      mem_primeAt_iff]
  let e : Order f ⧸ primeAt f p g ≃+* (ZMod p)[X] ⧸ Ideal.span {d} :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have hd0 : d ≠ 0 := by
    intro h0
    have : f.map (Int.castRingHom (ZMod p)) = 0 := ((gcd_eq_zero_iff _ _).mp h0).1
    exact (hf.map (Int.castRingHom (ZMod p))).ne_zero this
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  constructor
  · intro hfield
    have hfield' : IsField ((ZMod p)[X] ⧸ Ideal.span {d}) :=
      MulEquiv.isField hfield e.symm.toMulEquiv
    have hmax := (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr hfield'
    exact ((Ideal.span_singleton_prime hd0).mp hmax.isPrime).irreducible
  · intro hirr
    have hmax := PrincipalIdealRing.isMaximal_of_irreducible hirr
    exact MulEquiv.isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmax)
      e.toMulEquiv

lemma exists_primeAt (f : ℤ[X]) (hf : f.Monic) (hirr : Irreducible f) (P : Ideal (Order f))
    [hP : P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ ∃ g : ℤ[X], P = primeAt f p g ∧ P.IsMaximal := by
  haveI : IsDomain (Order f) := AdjoinRoot.isDomain_of_prime hirr.prime
  haveI : Module.Finite ℤ (Order f) := (AdjoinRoot.powerBasis' hf).finite
  haveI : Algebra.IsIntegral ℤ (Order f) := Algebra.IsIntegral.of_finite ℤ _
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hcomap : P.comap (algebraMap ℤ (Order f)) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem hx0 hxP (Algebra.IsIntegral.isIntegral x)
  have hmaxc : (P.comap (algebraMap ℤ (Order f))).IsMaximal :=
    IsPrime.to_maximal_ideal hcomap
  have hmax : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P hmaxc
  obtain ⟨m, hmP, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcomap
  have hnat : ∀ n : ℕ, n ≠ 0 → (n : Order f) ∈ P → ∃ q : ℕ, q.Prime ∧ (q : Order f) ∈ P := by
    intro n
    induction n using Nat.recOnMul with
    | zero => intro h; exact absurd rfl h
    | one =>
      intro _ h
      exact absurd ((Ideal.eq_top_iff_one P).mpr (by simpa using h)) hP.ne_top
    | prime q hq => intro _ h; exact ⟨q, hq, h⟩
    | mul a b iha ihb =>
      intro hab h
      push_cast at h
      rcases hP.mem_or_mem h with h' | h'
      · exact iha (left_ne_zero_of_mul hab) h'
      · exact ihb (right_ne_zero_of_mul hab) h'
  have hmabs : ((m.natAbs : ℕ) : Order f) ∈ P := by
    rw [Ideal.mem_comap] at hmP
    obtain ⟨k, hk⟩ : m ∣ (m.natAbs : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
    have : (((m.natAbs : ℤ)) : Order f) ∈ P := by
      rw [hk, Int.cast_mul]
      exact Ideal.mul_mem_right _ _ (by simpa using hmP)
    simpa using this
  obtain ⟨p, hp, hpP⟩ := hnat m.natAbs (Int.natAbs_ne_zero.mpr hm0) hmabs
  haveI : Fact p.Prime := ⟨hp⟩
  have hsurjφ : Function.Surjective (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) :=
    Polynomial.map_surjective (Int.castRingHom (ZMod p)) (ZMod.ringHom_surjective _)
  set J' : Ideal (ZMod p)[X] :=
    (P.comap (AdjoinRoot.mk f)).map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) with hJ'
  obtain ⟨g, hgJ, hgg⟩ := (Ideal.mem_map_iff_of_surjective _ hsurjφ).mp
    (Submodule.IsPrincipal.generator_mem J')
  refine ⟨p, hp, g, le_antisymm ?_ ?_, hmax⟩
  · intro x hx
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective x
    have hJ : (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) h ∈ J' :=
      Ideal.mem_map_of_mem _ (Ideal.mem_comap.mpr hx)
    rw [← Ideal.span_singleton_generator J', Ideal.mem_span_singleton'] at hJ
    obtain ⟨c', hc'⟩ := hJ
    obtain ⟨c, rfl⟩ := hsurjφ c'
    rw [← hgg] at hc'
    simp only [Polynomial.coe_mapRingHom] at hc'
    have hker : (h - c * g).map (Int.castRingHom (ZMod p)) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, hc', sub_self]
    obtain ⟨k, hk⟩ := (map_zmod_eq_zero_iff p _).mp hker
    have hh : h = c * g + (p : ℤ[X]) * k := by
      rw [← map_natCast C p, ← hk]
      ring
    rw [hh]
    simp only [map_add, map_mul, map_natCast]
    unfold primeAt
    apply Ideal.add_mem
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · unfold primeAt
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hpP
    · exact hgJ

lemma fifth (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : p.Prime) (g : ℤ[X])
    (Q : Ideal (Order f)) (hrad : Q.radical = primeAt f p g) :
    0 < Nat.card (Order f ⧸ Q) ∧
      ∃ S : Finset (Fin f.natDegree → Fin (p ^ Nat.card (Order f ⧸ Q))),
        (∀ v, v ∈ S ↔ residue f hf (p ^ Nat.card (Order f ⧸ Q)) v ∈ Q) ∧
        Q = generated f hf p g (Nat.card (Order f ⧸ Q)) S := by
  classical
  have hpP : (p : Order f) ∈ Q.radical := by
    rw [hrad]
    exact Ideal.subset_span (by simp)
  have hgP : AdjoinRoot.mk f g ∈ Q.radical := by
    rw [hrad]
    exact Ideal.subset_span (by simp)
  obtain ⟨a, ha⟩ := Ideal.mem_radical_iff.mp hpP
  haveI hfin : Finite (Order f ⧸ Q) := by
    apply Finite.of_surjective
      (fun v : Fin f.natDegree → Fin (p ^ a) => Ideal.Quotient.mk Q (residue f hf (p ^ a) v))
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨v, z, rfl⟩ := exists_residue f hf (p ^ a) (pow_pos hp.pos a) x
    refine ⟨v, ?_⟩
    rw [Ideal.Quotient.eq]
    have hsub : residue f hf (p ^ a) v - (residue f hf (p ^ a) v + ((p ^ a : ℕ) : Order f) * z)
        = -(((p ^ a : ℕ) : Order f) * z) := by ring
    rw [hsub]
    exact Q.neg_mem (Q.mul_mem_right _ (by simpa using ha))
  have hmemQ : ∀ x ∈ Q.radical, x ^ Nat.card (Order f ⧸ Q) ∈ Q := by
    intro x hx
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
    have hnil : IsNilpotent (Ideal.Quotient.mk Q x) :=
      ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩
    have := pow_card_eq_zero hnil
    rwa [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at this
  obtain hgen := eq_generated f hf p hp.pos g (Nat.card (Order f ⧸ Q)) Q (hmemQ _ hpP) (hmemQ _ hgP)
  exact ⟨Nat.card_pos, _, fun v => by simp, hgen⟩

end OMA.S_mo_344747.Helpers

open OMA.S_mo_344747 OMA.S_mo_344747.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_344747.main := by
  intro f hf hirr
  haveI : IsDomain (Order f) := AdjoinRoot.isDomain_of_prime hirr.prime
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    constructor
    · intro hQ
      by_cases hQ0 : Q = ⊥
      · exact Or.inl hQ0
      right
      haveI := Ideal.isPrime_radical hQ
      have hrad0 : Q.radical ≠ ⊥ := by
        intro h
        apply hQ0
        rw [eq_bot_iff, ← h]
        exact Ideal.le_radical
      obtain ⟨p, hp, g, hPg, hmax⟩ := exists_primeAt f hf hirr Q.radical hrad0
      obtain ⟨he, S, hS, hQS⟩ := fifth f hf p hp g Q hPg
      refine ⟨p, hp, g, hPg ▸ hmax, _, he, S, fun v hv => ?_, hQS⟩
      rw [← hPg]
      exact Ideal.le_radical ((hS v).mp hv)
    · rintro (rfl | ⟨p, hp, g, hmax, e, he, S, hS, rfl⟩)
      · exact Ideal.isPrime_bot.isPrimary
      · exact generated_isPrimary f hf p g hmax e he S hS
  · intro p hp g hmax Q
    constructor
    · rintro ⟨hQ, hrad⟩
      obtain ⟨he, S, hS, hQS⟩ := fifth f hf p hp g Q hrad
      refine ⟨_, he, S, fun v hv => ?_, hQS⟩
      rw [← hrad]
      exact Ideal.le_radical ((hS v).mp hv)
    · rintro ⟨e, he, S, hS, rfl⟩
      exact ⟨generated_isPrimary f hf p g hmax e he S hS,
        generated_radical f hf p g hmax e he S hS⟩
  · intro Q a hQ hrad
    exact primary_principal_radical Q a hQ hrad
  · intro p _ g
    exact ⟨isMaximal_iff_irreducible p f g hf, fun h => mem_primeAt_iff p f g h⟩
  · intro p hp g _ Q _ hrad
    exact fifth f hf p hp g Q hrad
