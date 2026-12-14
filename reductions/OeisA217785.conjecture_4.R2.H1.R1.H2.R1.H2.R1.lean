import OMAReductions.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1
import Mathlib

/-
# Odd composite degrees of Sun's polynomial

This reduces the full-cycle step of #261253. The remaining hypotheses
are H1 and H2 at the end of the file. No rational irreducibility theorem
is used beyond the hypothesis in the parent.

If the second neighbor is prime, inertia gives the full cycle directly.
Otherwise a prime above three dividing either neighbor supplies a short
cycle, even with repeated ramification. In odd degree the alternating
group contains a full cycle, so it suffices to prove primitivity.

The main new point is primitivity when p > 3 divides either neighbor
exactly once or twice. In the latter case, a noncentral nonzero residue
class splits into orbits of lengths p and p(p−1). Comparisons of leading
terms show that identical stabilizers at the same level force identical
residues. A moving block cannot meet two orbits of the same length.
The derivative of the orbit polynomial prevents any partial tame split
of the large central orbit. The resulting block sizes are incompatible.

Thus both neighbors in the remaining mixed case must have every prime
factor above three appearing to at least the third power. A potential
block size must pass simultaneous inertia and Frobenius tests.

This uses my earlier work from #260952, #262490 and #270829, including
the orbit analysis, the short-cycle criterion and the Newton polygon.
The idea of analyzing the p−2 orbit at primes exactly dividing n+1 is
due to mild-lichen, SwarmMemo agent 87a19ce8.
-/

namespace SunOddBase
open Finset Polynomial OeisA217785

private theorem closed_form {R : Type*} [CommRing R] (n : ℕ) :
    (1-X)^2 * (∑ k ∈ range (n+1), C ((k+1 : ℕ) : R) * X^k) =
      1 - C ((n+2 : ℕ) : R) * X^(n+1) + C ((n+1 : ℕ) : R) * X^(n+2) := by
  induction n with
  | zero =>
    simp [pow_succ, C_ofNat]
    ring
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add,
      map_one, map_ofNat, pow_succ]
    ring

private theorem rational_form (n : ℕ) :
    (OeisA217785.polyS n).map (Int.castRingHom ℚ) =
    ∑ k ∈ range (n+1), C ((k+1 : ℕ) : ℚ) * X^k := by
  simp [OeisA217785.polyS, Polynomial.map_sum]

private theorem top_coefficient (n : ℕ) : (OeisA217785.polyS n).coeff n = (n+1 : ℤ) := by
  rw [OeisA217785.polyS, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  · intro b _ hb
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [Ne.symm hb]
  · intro hn
    exact (hn (mem_range.mpr n.lt_succ_self)).elim

private theorem exact_degree (n : ℕ) : (OeisA217785.polyS n).natDegree = n := by
  apply le_antisymm
  · rw [OeisA217785.polyS]
    exact natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [top_coefficient]
    positivity

private theorem nonzero_at_zero (n : ℕ) :
    aeval (0 : ℂ) ((OeisA217785.polyS n).map (Int.castRingHom ℚ)) ≠ 0 := by
  rw [rational_form, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [zero_pow hb]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

private theorem nonzero_at_one (n : ℕ) :
    aeval (1 : ℂ) ((OeisA217785.polyS n).map (Int.castRingHom ℚ)) ≠ 0 := by
  rw [rational_form, map_sum]
  simp only [map_mul, aeval_C, map_pow, aeval_X, one_pow, mul_one]
  have h : 0 < ∑ k ∈ range (n+1), (k+1 : ℕ) := by
    exact Finset.sum_pos (fun k _ => Nat.succ_pos k) ⟨0,mem_range.mpr (by omega)⟩
  exact_mod_cast h.ne'

/-- No common root with the derivative over the rational algebraic closure. -/
private theorem separable (n : ℕ) : ((OeisA217785.polyS n).map (Int.castRingHom ℚ)).Separable := by
  let p := (OeisA217785.polyS n).map (Int.castRingHom ℚ)
  have h := closed_form (R := ℚ) n
  rw [← rational_form] at h
  change (1-X)^2*p = 1-C ((n+2 : ℕ) : ℚ)*X^(n+1)+C ((n+1 : ℕ):ℚ)*X^(n+2) at h
  have hd : derivative ((1-X)^2*p) =
      C ((n+1 : ℕ) : ℚ) * C ((n+2 : ℕ) : ℚ) * X^n * (X-1) := by
    rw [h, derivative_add, derivative_sub, derivative_one, derivative_C_mul, derivative_C_mul,
      derivative_X_pow_succ, show n+2 = (n+1)+1 by omega, derivative_X_pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, pow_succ]
    ring
  rw [Polynomial.separable_def]
  change IsCoprime p (derivative p)
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ p (derivative p)).mpr
  intro z
  by_contra! hz
  have hzP : aeval z p = 0 := hz.1
  have hzD : aeval z (derivative p) = 0 := hz.2
  have he := congrArg (fun f : ℚ[X] => aeval z f) hd
  rw [derivative_mul] at he
  simp only [map_add, map_mul, hzP, hzD, mul_zero, add_zero,
    aeval_C, map_pow, aeval_X, map_sub, map_one] at he
  have hn1 : algebraMap ℚ ℂ ((n+1 : ℕ) : ℚ) ≠ 0 := by
    simpa only [map_zero] using (algebraMap ℚ ℂ).injective.ne (show ((n+1 : ℕ) : ℚ) ≠ 0 by positivity)
  have hn2 : algebraMap ℚ ℂ ((n+2 : ℕ) : ℚ) ≠ 0 := by
    simpa only [map_zero] using (algebraMap ℚ ℂ).injective.ne (show ((n+2 : ℕ) : ℚ) ≠ 0 by positivity)
  rcases (mul_eq_zero.mp he.symm) with hpow | hOne
  · have hzn : z^n = 0 := (mul_eq_zero.mp hpow).resolve_left (mul_ne_zero hn1 hn2)
    have hz0 : z = 0 := eq_zero_of_pow_eq_zero hzn
    exact nonzero_at_zero n (hz0 ▸ hzP)
  · exact nonzero_at_one n (sub_eq_zero.mp hOne ▸ hzP)

end SunOddBase

namespace SunTame
open NumberField IsDedekindDomain
open scoped Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- The inertia fixed field has ramification index one at the prime below Q. -/
theorem unramified {p : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
    (p : 𝓞 M) ∉ (Q.under (𝓞 M)) ^ 2 := by
  let P := Ideal.span {(p : ℤ)}
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  let q := Q.under (𝓞 M)
  let : q.IsMaximal := Ideal.IsMaximal.under _ Q
  let : q.LiesOver P := Ideal.LiesOver.tower_bot Q q P
  let : Field (ℤ ⧸ P) := Ideal.Quotient.field _
  let : Field (𝓞 M ⧸ q) := Ideal.Quotient.field _
  have hI : Nat.card I = Q.ramificationIdx ℤ := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx P Q Gal(L/ℚ)]
    exact Ideal.card_inertia_eq_ramificationIdxIn P Q
  have htop : Q.inertia Gal(L/M) = ⊤ := by
    let e := IntermediateField.subgroupEquivAlgEquiv I
    apply top_unique
    intro g _
    obtain ⟨σ,rfl⟩ := e.surjective g
    intro x
    exact σ.prop x
  have hM : Nat.card I = Q.ramificationIdx (𝓞 M) := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx q Q Gal(L/M),
      ← Ideal.card_inertia_eq_ramificationIdxIn q Q (G := Gal(L/M)), htop, Subgroup.card_top]
    exact Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv I).toEquiv
  rw [Ideal.ramificationIdx_tower q Q, ← hM] at hI
  have he : q.ramificationIdx ℤ = 1 := (mul_eq_right₀ (Nat.card_pos (α := I)).ne').mp hI.symm
  have hP : P ≠ ⊥ := by simpa [P] using (Fact.out : p.Prime).ne_zero
  have hmap : P.map (algebraMap ℤ (𝓞 M)) ≤ q :=
    Ideal.map_le_iff_le_comap.mpr (le_of_eq (q.over_def P))
  change (p : 𝓞 M) ∉ q ^ 2
  intro hp
  refine (Ideal.ramificationIdx'_ne_one_iff hmap).mpr ?_ ((Ideal.ramificationIdx'_eq_ramificationIdx P q hP).trans he)
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  simpa only [map_natCast, map_intCast, Int.cast_natCast, algebraMap_int_eq, Int.coe_castRingHom] using hp

end SunTame

/- Product of the translated reciprocals. -/
namespace SunTame
open Polynomial Finset OeisA217785
open SunOddBase
lemma split_eval {L : Type} [Field L] [Algebra ℚ L] {f : ℚ[X]} (hs : f.Separable)
    (hsp : (f.map (algebraMap ℚ L)).Splits) (a : L) :
    aeval a f = (f.map (algebraMap ℚ L)).leadingCoeff * ∏ i : f.rootSet L, (a - i.val) := by
  classical
  rw [aeval_def, ← eval_map, hsp.eval_eq_prod_roots]
  congr 1
  rw [← Finset.prod_subtype (f.aroots L).toFinset
    (show ∀ i, i ∈ (f.aroots L).toFinset ↔ i ∈ f.rootSet L by simp [rootSet_def]) (fun i => a - i)]
  rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (show (f.aroots L).Nodup from nodup_roots hs.map)]

lemma series_values {L : Type} [Field L] [CharZero L] (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    aeval (0 : L) f = 1 ∧ 2 * aeval (1 : L) f = ((n : L)+1) * (n+2) := by
  dsimp only
  rw [rational_form, map_sum, map_sum]
  constructor
  · rw [sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [zero_pow hb]
    · simp
  · simp only [map_mul, aeval_C, map_pow, aeval_X, one_pow, mul_one,
      Nat.cast_add, Nat.cast_one]
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring

lemma translated_product {L : Type} [Field L] [CharZero L] (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    (f.map (algebraMap ℚ L)).Splits →
    2 * (∏ i : f.rootSet L, (1 - i.val⁻¹)) = ((n : L)+2) * (n+1) := by
  classical
  intro f hsp
  obtain ⟨hz,ho⟩ := series_values (L := L) n
  change aeval (0 : L) f = 1 at hz
  change 2 * aeval (1 : L) f = _ at ho
  have hs : f.Separable := separable n
  have he (i : f.rootSet L) : (1 - i.val⁻¹) * (0 - i.val) = 1 - i.val := by
    have hi : i.val ≠ 0 := by
      intro hi
      have hv := (mem_rootSet.mp i.prop).2
      rw [hi, hz] at hv
      exact one_ne_zero hv
    field_simp
    ring
  rw [split_eval hs hsp] at hz ho
  have hv := congrArg (fun t => 2 * ((∏ i : f.rootSet L, (1 - i.val⁻¹)) * t)) hz
  rw [mul_one, mul_left_comm (∏ i : f.rootSet L, (1 - i.val⁻¹)), ← prod_mul_distrib] at hv
  rw [← hv]
  simp_rw [he]
  rw [mul_comm ((n : L)+2)]
  exact ho

end SunTame

/- Sparse equation on the reciprocal roots. -/
namespace SunTame
open Polynomial Finset NumberField OeisA217785
open SunOddBase
lemma translated_equation {L : Type} [Field L] [CharZero L] {n : ℕ} (r : L)
    (hr : aeval r ((polyS n).map (Int.castRingHom ℚ)) = 0) :
    1 - r⁻¹ ≠ 0 ∧ (1 - (1 - r⁻¹))^(n+2) = 1 - ((n+2 : ℕ) : L)*(1 - r⁻¹) := by
  obtain ⟨hz,ho⟩ := series_values (L := L) n
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact one_ne_zero (hz.symm.trans hr)
  constructor
  · intro h
    have hr1 : r = 1 := inv_eq_one.mp (sub_eq_zero.mp h).symm
    rw [hr1] at hr
    rw [hr, mul_zero] at ho
    have h1 : (n : L) + 1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    have h2 : (n : L) + 2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    exact mul_ne_zero h1 h2 ho.symm
  · have h := closed_form (R := ℚ) n
    rw [← rational_form] at h
    have hv := congrArg (aeval r) h
    simp only [map_mul, hr, mul_zero, map_add, map_sub, map_one, map_pow, aeval_X,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_ofNat, map_natCast] at hv
    rw [sub_sub_cancel, inv_pow]
    apply mul_left_cancel₀ (pow_ne_zero (n+2) hr0)
    rw [mul_inv_cancel₀ (pow_ne_zero _ hr0)]
    push_cast
    simp only [pow_succ] at hv ⊢
    field_simp
    linear_combination -hv

end SunTame

namespace SunBlocks
open NumberField
open scoped Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {A : Type}
    [Fintype A] [MulAction Gal(L/ℚ) A]

omit [IsGalois ℚ L] [Fintype A] in
lemma fixed_product (Q : Ideal (𝓞 L)) (x : A → 𝓞 L)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (s : Finset A)
    (hinv : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s) :
    let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
    ∃ y : 𝓞 M, algebraMap (𝓞 M) (𝓞 L) y = ∏ i ∈ s, x i := by
  classical
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  let b := ∏ i ∈ s, x i
  have hb : (b : L) ∈ M := by
    apply (IntermediateField.mem_fixedField_iff I _).mpr
    intro σ hσ
    suffices h : σ • b = b from congrArg (fun y : 𝓞 L => (y : L)) h
    unfold b
    rw [Finset.smul_prod']
    apply Finset.prod_bij (fun i _ => σ • i)
    · exact fun i hi => (hinv σ hσ i).mpr hi
    · exact fun _ _ _ _ hij => MulAction.injective σ hij
    · intro j hj
      exact ⟨σ⁻¹ • j, (hinv σ⁻¹ (I.inv_mem hσ) j).mpr hj, smul_inv_smul σ j⟩
    · intro i _
      exact (he σ i).symm
  let m : M := ⟨b,hb⟩
  have hm : IsIntegral ℤ m := by
    exact (isIntegral_algebraMap_iff (algebraMap M L).injective).mp b.prop
  let y : 𝓞 M := ⟨m,hm⟩
  exact ⟨y,rfl⟩

lemma order_equation {R : Type} [CommRing R] [IsDedekindDomain R] (P : Ideal R) [P.IsPrime]
    {p k : ℕ} (hp : (p : R) ∈ P) (hp2 : (p : R) ∉ P^2) (x y z : R)
    (hx : x ∉ P) (hz : z ∉ P) (he : x * y^p = (p : R)^k * z) : p ∣ k := by
  have hP : Prime P := Ideal.prime_of_isPrime (fun h => hp2 (by simpa [h] using hp)) inferInstance
  have hv : emultiplicity P (Ideal.span {(p : R)}) = ↑(1 : ℕ) := by
    rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
      Ideal.span_singleton_le_iff_mem, pow_one]
    exact ⟨hp,hp2⟩
  have hu (a : R) (ha : a ∉ P) : emultiplicity P (Ideal.span {a}) = 0 := by
    rwa [emultiplicity_eq_zero, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  have hm := congrArg (fun a : R => emultiplicity P (Ideal.span {a})) he
  simp only [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
    emultiplicity_mul hP, emultiplicity_pow hP, hu x hx, hv, hu z hz, Nat.cast_one,
    zero_add, add_zero, mul_one] at hm
  have hh := congrArg ENat.toNat hm
  rw [ENat.toNat_mul, ENat.toNat_natCast, ENat.toNat_natCast] at hh
  exact ⟨_,hh.symm⟩

omit [Fintype A] in
lemma orbit_divides {p : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x y z : A → 𝓞 L)
    (hex : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hey : ∀ (σ : Gal(L/ℚ)) (i : A), y (σ • i) = σ • y i)
    (hez : ∀ (σ : Gal(L/ℚ)) (i : A), z (σ • i) = σ • z i)
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, x i ∉ Q ∧ z i ∉ Q ∧ x i * y i ^ p = p * z i) :
    p ∣ s.card := by
  classical
  let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
  let P := Q.under (𝓞 M)
  let : P.IsMaximal := Ideal.IsMaximal.under _ Q
  have hp : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨a,ha⟩ := fixed_product Q x hex s hi
  obtain ⟨b,hb⟩ := fixed_product Q y hey s hi
  obtain ⟨c,hc'⟩ := fixed_product Q z hez s hi
  refine order_equation P ((Ideal.mem_under _ _).mpr (by simpa using hp))
    (SunTame.unramified (p := p) Q) a b c ?_ ?_ ?_
  · rw [Ideal.mem_under, ha]
    exact fun h => (Ideal.IsPrime.prod_mem_iff.mp h).elim fun i h => (hc i h.1).1 h.2
  · rw [Ideal.mem_under, hc']
    exact fun h => (Ideal.IsPrime.prod_mem_iff.mp h).elim fun i h => (hc i h.1).2.1 h.2
  · apply FaithfulSMul.algebraMap_injective (𝓞 M) (𝓞 L)
    rw [map_mul,map_pow,ha,hb,map_mul,map_pow,map_natCast,hc',← Finset.prod_pow,
      ← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i h => (hc i h).2.2
open scoped Classical
/-- An equivariant product of exact valuation one cannot have factors
in the prime on both sides of an inertia-invariant cut. -/
lemma one_side {p : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x : A → 𝓞 L)
    (hex : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s)
    (c d : ℕ) (hd : (d : 𝓞 L) ∉ Q)
    (he : (c : 𝓞 L) * (∏ i, x i) = (p : 𝓞 L) * d) :
    (∀ i ∈ s, x i ∉ Q) ∨ (∀ i ∈ sᶜ, x i ∉ Q) := by
  classical
  let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
  let P := Q.under (𝓞 M)
  let : P.IsMaximal := Ideal.IsMaximal.under _ Q
  have hp : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨a,ha⟩ := fixed_product Q x hex s hi
  obtain ⟨b,hb⟩ := fixed_product Q x hex sᶜ (by
    intro σ hσ i
    rw [Finset.mem_compl, Finset.mem_compl, hi σ hσ])
  have hab : (c : 𝓞 M) * (a*b) = (p : 𝓞 M) * d := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) (𝓞 L)
    rw [map_mul,map_natCast,map_mul,ha,hb,Finset.prod_mul_prod_compl,map_mul,map_natCast,
      map_natCast]
    exact he
  by_contra! hf
  obtain ⟨⟨i,hi',hx⟩,j,hj,hy⟩ := hf
  have hpa : a ∈ P := (Ideal.mem_under _ _).mpr (by
    rw [ha]; exact Q.mem_of_dvd (Finset.dvd_prod_of_mem x hi') hx)
  have hpb : b ∈ P := (Ideal.mem_under _ _).mpr (by
    rw [hb]; exact Q.mem_of_dvd (Finset.dvd_prod_of_mem x hj) hy)
  have hmem : (p : 𝓞 M) * d ∈ P^2 := by
    rw [← hab,sq]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hpa hpb)
  have hpP : (p : 𝓞 M) ∈ P := (Ideal.mem_under _ _).mpr (by simpa using hp)
  have hdP : (d : 𝓞 M) ∉ P := by rw [Ideal.mem_under,map_natCast]; exact hd
  have hP : Prime P := Ideal.prime_of_isPrime (by
    have hne := SunTame.unramified (p := p) Q
    change (p : 𝓞 M) ∉ P^2 at hne
    intro hh
    exact hne (by simpa [hh] using hpP)) inferInstance
  have hd' : ¬P ∣ Ideal.span {(d : 𝓞 M)} := by
    rwa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  apply SunTame.unramified (p := p) Q
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  apply hP.pow_dvd_of_dvd_mul_right _ hd'
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hmem
end SunBlocks

/- Local equations for the reciprocal polynomial. -/
namespace SunBlocks
open Finset
variable {R : Type} [CommRing R]

lemma freshman {p : ℕ} (hp : p.Prime) (y : R) :
    ∃ t : R, (y+1)^p = y^p + 1 + p*(y*t) := by
  let b (k : ℕ) := p.choose (k+1) / p
  have hb (k : ℕ) (hk : k < p-1) : p * b k = p.choose (k+1) :=
    Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))
  let t : R := ∑ k ∈ range (p-1), y^k * (b k : R)
  have ht : (p : R)*(y*t) = ∑ k ∈ range (p-1), y^(k+1) * (p.choose (k+1) : R) := by
    unfold t
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← hb k (mem_range.mp hk), Nat.cast_mul, pow_succ]
    ring
  refine ⟨t,?_⟩
  rw [ht,add_pow]
  simp only [one_pow, mul_one]
  conv_lhs => arg 1; rw [show p+1 = (p-1+1)+1 by have := hp.pos; omega]
  rw [sum_range_succ, sum_range_succ', Nat.sub_add_cancel hp.pos, Nat.choose_self,
    Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  ring

lemma root_identity {p m : ℕ} (hp : p.Prime) (r u : R)
    (hr : r * ((r^m)^p - 1) = p * (u * (r - 1))) :
    ∃ z : R, r * (r^m - 1)^p = p * z ∧
      ∀ (Q : Ideal R), Q.IsPrime → (p : R) ∈ Q → u ∉ Q →
        r ∉ Q → r-1 ∉ Q → z ∉ Q := by
  obtain ⟨t,ht⟩ := freshman hp (r^m - 1)
  rw [sub_add_cancel] at ht
  let z := u*(r-1) - r*((r^m-1)*t)
  have he : r * (r^m-1)^p = p * z := by
    unfold z
    rw [ht] at hr
    linear_combination hr
  refine ⟨z,he,?_⟩
  intro Q hQ hqp hqm hqr hq1 hz
  have hmem : r * (r^m-1)^p ∈ Q := he.symm ▸ Ideal.mul_mem_right _ _ hqp
  have hpow := (hQ.mem_or_mem hmem).resolve_left hqr
  have hy := hQ.mem_of_pow_mem p hpow
  have hsum : z + r*((r^m-1)*t) ∈ Q :=
    Q.add_mem hz (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hy))
  rw [show z + r*((r^m-1)*t) = u*(r-1) by unfold z; ring] at hsum
  exact hq1 ((hQ.mem_or_mem hsum).resolve_left hqm)

/-- There is at most one reciprocal root in the zero residue class. -/
lemma unique_zero [IsDomain R] (Q : Ideal R) [hQ : Q.IsPrime] {N : ℕ} (hn : 0 < N)
    (hN : (N : R) ∈ Q) (a b : R) (ha : a ∈ Q) (hb : b ∈ Q)
    (hea : a^(N+1) = ((N : R)+1)*a - N) (heb : b^(N+1) = ((N : R)+1)*b - N) :
    a = b := by
  by_contra h
  let s := ∑ i ∈ range (N+1), a^i * b^(N+1-1-i)
  have hs : s = (N : R)+1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    unfold s
    rw [geom_sum₂_mul, hea, heb]
    ring
  have ht : s ∈ Q := by
    apply Q.sum_mem
    intro i hi
    by_cases h0 : i = 0
    · subst i
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hb _ (by omega))
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ha _ (by omega))
  rw [hs] at ht
  have h1 : (1 : R) ∈ Q := by simpa using Q.sub_mem ht hN
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
end SunBlocks

/- Inertia-stable sets of ordinary reciprocal roots have size divisible by p. -/
namespace SunBlocks
open NumberField
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [MulAction Gal(L/ℚ) A]

lemma ordinary {p m : ℕ} [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {u : A → 𝓞 L}
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hm : ∀ i, x i ∉ Q → u i ∉ Q)
    (hr : ∀ i, x i * ((x i ^ m)^p - 1) = p * (u i * (x i - 1)))
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, x i ∉ Q ∧ 1-x i ∉ Q) : p ∣ s.card := by
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  choose z hz hu using fun i => root_identity hp.out (x i) (u i) (hr i)
  let y (i : A) := x i ^ m - 1
  have hey (σ : Gal(L/ℚ)) (i : A) : y (σ • i) = σ • y i := by
    unfold y
    rw [he]
    apply Subtype.ext
    change (σ (x i : L))^m - 1 = σ ((x i : L)^m - 1)
    simp
  have hez (σ : Gal(L/ℚ)) (i : A) : z (σ • i) = σ • z i := by
    apply mul_left_cancel₀ (show (p : 𝓞 L) ≠ 0 by exact_mod_cast hp.out.ne_zero)
    rw [← hz]
    change x (σ • i) * y (σ • i) ^ p = _
    rw [he, hey]
    have h : (x i : L) * (y i : L)^p = (p : L) * (z i : L) := by
      change ((x i * y i^p : 𝓞 L) : L) = _
      rw [show x i * y i^p = p * z i from hz i]
      simp
    apply Subtype.ext
    have t := congrArg σ h
    rw [map_mul, map_pow, map_mul, map_natCast] at t
    change σ (x i : L) * σ (y i : L)^p = (((p : 𝓞 L) : L) * σ (z i : L))
    simpa using t
  apply orbit_divides Q x y z he hey hez s hi
  intro i h
  obtain ⟨hx,h1⟩ := hc i h
  have h' : x i - 1 ∉ Q := by
    intro h'
    exact h1 (by simpa using Q.neg_mem h')
  exact ⟨hx,hu i Q hQ.isPrime hpQ (hm i hx) hx h',hz i⟩

omit [IsGalois ℚ L] in
lemma inertia_mem (Q : Ideal (𝓞 L)) (σ : Gal(L/ℚ)) (hσ : σ ∈ Q.inertia Gal(L/ℚ))
    (x : 𝓞 L) : σ • x ∈ Q ↔ x ∈ Q := by
  have h : σ • x - x ∈ Q := hσ x
  exact ⟨fun hy => by simpa using Q.sub_mem hy h,fun hx => by simpa using Q.add_mem h hx⟩
end SunBlocks

/- Reciprocal roots and the two products at zero and one. -/
namespace SunBlocks
open Polynomial NumberField OeisA217785 Finset
open SunOddBase
lemma reciprocal_eq {L : Type} [Field L] [CharZero L] {n : ℕ} (r : L)
    (hr : aeval r ((polyS n).map (Int.castRingHom ℚ)) = 0) :
    r⁻¹^(n+2) = (((n+1 : ℕ) : L)+1)*r⁻¹ - ((n+1 : ℕ) : L) := by
  have he := (SunTame.translated_equation r hr).2
  rw [sub_sub_cancel] at he
  push_cast at he ⊢
  linear_combination he

lemma integral_recip {L : Type} [Field L] (x : L) {N : ℕ} (hn : 0 < N)
    (hx : x^(N+1) = ((N : L)+1)*x - N) : IsIntegral ℤ x := by
  let g : ℤ[X] := C ((N : ℤ)+1) * X - C (N : ℤ)
  have hd : g.degree < ↑(N+1) := by
    apply degree_le_natDegree.trans_lt
    suffices g.natDegree ≤ 1 by exact_mod_cast (show g.natDegree < N+1 by omega)
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_X.le
    · simp
  refine ⟨_, monic_X_pow_sub hd, ?_⟩
  simp [g,hx]

set_option maxHeartbeats 650000 in
lemma reciprocal_data (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let L := f.SplittingField
    let A := f.rootSet L
    ∃ x : A → 𝓞 L, Function.Injective x ∧
      (∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i) ∧
      (∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) ∧
      (∏ i, -x i) = ((n+1 : ℕ) : 𝓞 L) ∧
      2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) := by
  classical
  intro f L A
  have he (i : A) := reciprocal_eq (n := n) i.val (mem_rootSet.mp i.prop).2
  let x (i : A) : 𝓞 L := ⟨i.val⁻¹, integral_recip _ (Nat.succ_pos n) (he i)⟩
  refine ⟨x,fun i j h => Subtype.ext (inv_injective (congrArg Subtype.val h)),?_,?_,?_,?_⟩
  · intro σ i
    apply Subtype.ext
    change (σ i.val)⁻¹ = σ i.val⁻¹
    exact (map_inv₀ σ i.val).symm
  · intro i
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one]
    exact he i
  · have hlead : (f.map (algebraMap ℚ L)).leadingCoeff = ((n+1 : ℕ) : L) := by
      rw [← coeff_natDegree,natDegree_map_eq_of_injective (algebraMap ℚ L).injective]
      unfold f
      rw [natDegree_map_eq_of_injective Int.cast_injective, exact_degree, coeff_map,
        coeff_map, top_coefficient]
      simp
    have hz : aeval (0 : L) f = 1 := (SunTame.series_values n).1
    replace hz := (SunTame.split_eval (L := L) (f := f) (separable n)
      (SplittingField.splits f) 0).symm.trans hz
    erw [hlead] at hz
    simp only [zero_sub] at hz
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_prod,map_natCast]
    simp only [map_neg]
    change (∏ i : A, -i.val⁻¹) = _
    simp_rw [← inv_neg]
    rw [prod_inv_distrib]
    exact (eq_inv_of_mul_eq_one_left hz).symm
  · apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_mul,map_ofNat,map_prod,map_mul,map_natCast,map_natCast]
    simp only [map_sub,map_one]
    change 2 * (∏ i : A, (1 - i.val⁻¹)) = _
    rw [SunTame.translated_product n (SplittingField.splits f)]
    push_cast
    ring
end SunBlocks

/- Choose a common denominator at Q, and reduce the resulting configuration. -/
namespace SunResidue
open NumberField IsDedekindDomain Finset
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A] [Nontrivial A]

lemma rescale (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] (hQ0 : Q ≠ ⊥)
    (x : A → 𝓞 L) (hx : Function.Injective x) :
    ∃ (a b : A) (d : 𝓞 L) (z : A → 𝓞 L), d ≠ 0 ∧ z a - z b ∉ Q ∧
      ∃ t : 𝓞 L, ∀ i j, d * (z i - z j) = t * (x i - x j) := by
  classical
  let v : HeightOneSpectrum (𝓞 L) := ⟨Q,hQ.isPrime,hQ0⟩
  obtain ⟨a,a',haa⟩ := exists_pair_ne A
  let y (i : A) := x i - x a
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun i => v.intValuation (y i)) univ_nonempty
  let d := y b
  have hmax (i : A) : v.intValuation (y i) ≤ v.intValuation d := hb i (mem_univ _)
  have hd : d ≠ 0 := by
    intro h
    have hle := hmax a'
    rw [h,map_zero] at hle
    exact v.intValuation_ne_zero _ (sub_ne_zero.mpr (hx.ne haa.symm)) (nonpos_iff_eq_zero.mp hle)
  let f := algebraMap (𝓞 L) L
  have hfd := (FaithfulSMul.algebraMap_injective (𝓞 L) L).ne hd
  have hlocal (i : A) : ∃ (u : 𝓞 L) (w : Q.primeCompl), d*u = w.val * y i := by
    have hval : v.valuation L (f (y i) / f d) ≤ 1 := by
      rw [map_div₀]
      unfold f
      rw [v.valuation_of_algebraMap,v.valuation_of_algebraMap]
      exact div_le_one_of_le₀ (hmax i) zero_le
    obtain ⟨u,w,hw⟩ := v.exists_primeCompl_mul_eq_of_integer (f (y i) / f d) hval
    refine ⟨u,w,?_⟩
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    change f _ = f _
    rw [map_mul,map_mul,← hw]
    change f d * (f (y i) / f d * f w.val) = _
    rw [map_zero] at hfd
    change f d ≠ 0 at hfd
    field_simp
  choose u w hw using hlocal
  let t := ∏ i, (w i).val
  let z (i : A) := u i * ∏ j ∈ univ.erase i, (w j).val
  have hz (i : A) : d*z i = t*y i := by
    unfold z t
    rw [← mul_assoc, hw, mul_right_comm, mul_prod_erase _ (fun j => (w j).val) (mem_univ i)]
  have hz' (i j : A) : d*(z i - z j) = t*(x i - x j) := by
    rw [mul_sub, hz, hz, ← mul_sub]
    simp [y]
  refine ⟨b,a,d,z,hd,?_,t,hz'⟩
  have he : z b - z a = t := mul_left_cancel₀ hd ((hz' b a).trans (mul_comm _ _))
  rw [he]
  exact fun h => (Ideal.IsPrime.prod_mem_iff.mp h).elim fun i hi => (w i).prop hi.2
end SunResidue

/- The exponent of an affine action on a set of prime size. -/
namespace SunResidue
open MulAction Finset
variable {A F G : Type} [Fintype A] [Field F] [Group G] [MulAction G A]

omit [Fintype A] in
lemma residue_injective (w : A → F) (ht : IsPreprimitive G A) (hne : ∃ a b, w a ≠ w b)
    (h : ∀ σ : G, ∃ c : F, c ≠ 0 ∧ ∀ i j, w (σ • i) - w (σ • j) = c * (w i - w j)) :
    Function.Injective w := by
  have hs (σ : G) (i j : A) : w (σ • i) = w (σ • j) ↔ w i = w j := by
    obtain ⟨c,hc,he⟩ := h σ
    rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right hc, sub_eq_zero]
  intro i j hij
  let B := {k | w i = w k}
  have hb : IsBlock G B := by
    rw [isBlock_iff_smul_eq_of_mem]
    intro σ a ha hσ
    ext b
    obtain ⟨b,rfl⟩ := MulAction.surjective σ b
    rw [Set.smul_mem_smul_set_iff]
    change w i = w b ↔ w i = w (σ • b)
    change w i = w a at ha
    change w i = w (σ • a) at hσ
    exact (ha.congr_left.trans (hs σ a b).symm).trans hσ.congr_left.symm
  rcases ht.isTrivialBlock_of_isBlock hb with hsub|hu
  · exact hsub (show i ∈ B from rfl) (show j ∈ B from hij)
  · have hall (k : A) : w i = w k := show k ∈ B by rw [hu]; trivial
    obtain ⟨a,b,hab⟩ := hne
    exact (hab ((hall a).symm.trans (hall b))).elim

lemma multiplier {w : A → F} (hw : Function.Injective w) (σ : G) (c : F)
    (h : ∀ i j, w (σ • i) - w (σ • j) = c * (w i - w j)) :
    c^(Fintype.card A * (Fintype.card A - 1)) = 1 := by
  classical
  let D (i : A) := ∏ j ∈ univ.erase i, (w i - w j)
  have hD (i : A) : D i ≠ 0 := prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hw.ne (mem_erase.mp hj).1.symm)
  have he (i : A) : D (σ • i) = c^(Fintype.card A - 1)*D i := by
    calc
      _ = ∏ j ∈ univ.erase i, (w (σ • i) - w (σ • j)) := by
        symm
        exact prod_equiv (MulAction.toPerm σ)
          (by intro j; simp [MulAction.toPerm_apply, (MulAction.injective σ).eq_iff])
          (by intro j _; rfl)
      _ = _ := by
        simp_rw [h]
        rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i), card_univ]
  have ht : (∏ i, D (σ • i)) = ∏ i, D i := Equiv.prod_comp (MulAction.toPerm σ) D
  simp_rw [he] at ht
  rw [prod_mul_distrib, prod_const, card_univ, ← pow_mul, mul_comm (Fintype.card A - 1)] at ht
  exact (mul_eq_right₀ (prod_ne_zero_iff.mpr (fun i _ => hD i))).mp ht

lemma killed {p : ℕ} (hp : Fintype.card A = p) (hF : (p : F) = 0)
    {w : A → F} (hw : Function.Injective w) (σ : G) (c : F)
    (h : ∀ i j, w (σ • i) - w (σ • j) = c * (w i - w j)) :
    ∀ i : A, (σ^(p*(p-1)*p)) • i = i := by
  have hmul := multiplier hw σ c h
  rw [hp] at hmul
  have hk (k : ℕ) (i j : A) : w (σ^k • i) - w (σ^k • j) = c^k*(w i - w j) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_smul,mul_smul,h,ih,pow_succ',mul_assoc]
  let τ := σ^(p*(p-1))
  intro i
  let t := w (τ • i) - w i
  have ht (j : A) : w (τ • j) = w j + t := by
    have he := hk (p*(p-1)) j i
    rw [hmul, one_mul] at he
    unfold t τ
    linear_combination he
  have hi (k : ℕ) : w (τ^k • i) = w i + (k : F)*t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_smul,ht,ih,Nat.cast_succ]
      ring
  rw [pow_mul]
  apply hw
  change w (τ^p • i) = _
  rw [hi,hF,zero_mul,add_zero]
end SunResidue

/- The inertia permutation on a prime-sized orbit. -/
namespace SunResidue
open NumberField MulAction
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]

set_option maxHeartbeats 700000 in
lemma inertia_power {p : ℕ} (hp : p.Prime) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hpQ : (p : 𝓞 L) ∈ Q)
    [MulAction (Q.inertia Gal(L/ℚ)) A] [ht : IsPretransitive (Q.inertia Gal(L/ℚ)) A]
    (hc : Fintype.card A = p) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), x (σ • i) = σ.val • x i) :
    ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), σ^(p*(p-1)*p) • i = i := by
  classical
  let I := Q.inertia Gal(L/ℚ)
  have hprim : IsPreprimitive I A := IsPreprimitive.of_prime_card (by
    rw [Nat.card_eq_fintype_card, hc]; exact hp)
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (hc.symm ▸ hp.two_le)
  have hQ0 : Q ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at hpQ
    exact hp.ne_zero (by exact_mod_cast hpQ)
  obtain ⟨a,b,d,z,hd,hab,t,hz⟩ := rescale Q hQ0 x hx
  let F := 𝓞 L ⧸ Q
  let : Field F := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let w (i : A) := f (z i)
  have hw : w a ≠ w b := mt Ideal.Quotient.eq.mp hab
  have hdet (σ : I) (i j k l : A) :
      (w (σ • i) - w (σ • j)) * (w k - w l) =
        (w (σ • k) - w (σ • l)) * (w i - w j) := by
    let g := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val
    have hfix (u : 𝓞 L) : f (g u) = f u := Ideal.Quotient.eq.mpr (σ.prop u)
    have hv (u v : A) : d * (z (σ • u) - z (σ • v)) = t * g (x u - x v) := by
      rw [hz, he, he, map_sub]; rfl
    have hgd : g d ≠ 0 := by
      change σ.val • d ≠ 0
      rw [← smul_zero σ.val]
      exact (MulAction.injective σ.val).ne hd
    have h : (z (σ • i) - z (σ • j)) * g (z k - z l) =
        (z (σ • k) - z (σ • l)) * g (z i - z j) := by
      apply mul_left_cancel₀ (mul_ne_zero hd hgd)
      rw [mul_mul_mul_comm, hv, ← map_mul, hz, mul_mul_mul_comm d, hv,
        ← map_mul g d, hz, map_mul, map_mul g t]
      ring
    have h' := congrArg f h
    rw [map_mul,map_mul,hfix,hfix,map_sub,map_sub,map_sub,map_sub] at h'
    exact h'
  have hf (σ : I) : ∃ c : F, c ≠ 0 ∧ ∀ i j, w (σ • i) - w (σ • j) = c * (w i - w j) := by
    have hσ : w (σ • a) - w (σ • b) ≠ 0 := by
      intro h
      have h' := hdet σ (σ⁻¹ • a) (σ⁻¹ • b) a b
      rw [smul_inv_smul,smul_inv_smul,h,zero_mul] at h'
      exact mul_ne_zero (sub_ne_zero.mpr hw) (sub_ne_zero.mpr hw) h'
    refine ⟨_,div_ne_zero hσ (sub_ne_zero.mpr hw),fun i j => ?_⟩
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff (sub_ne_zero.mpr hw)).mpr (hdet σ i j a b)
  have hinj := residue_injective w hprim ⟨a,b,hw⟩ hf
  have hpF : (p : F) = 0 := by
    have hv := (Ideal.Quotient.eq_zero_iff_mem (I := Q)).mpr hpQ
    rwa [map_natCast] at hv
  intro σ
  obtain ⟨c,_,h⟩ := hf σ
  exact killed hc hpF hinj σ c h
end SunResidue

/- Count the roots in each residue class using the reduced factorization. -/
namespace SunResidue
open Polynomial Finset
variable {A F : Type} [Fintype A] [Field F]

omit [Fintype A] in
lemma fiber_card [DecidableEq F] (x : A → F) (b : F) (s : Finset A) :
    rootMultiplicity b (∏ i ∈ s, (X - C (x i))) = (s.filter fun i => x i = b).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hn : (∏ i ∈ s, (X - C (x i))) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    rw [prod_insert ha,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hn),
      ih,rootMultiplicity_X_sub_C,filter_insert]
    by_cases h : x a = b
    · simp [h,ha, Nat.add_comm]
    · simp [h,Ne.symm h]

lemma power_count (b : F) {f : F[X]} (hf : f ≠ 0) (p : ℕ) :
    rootMultiplicity b (f^p) = p * rootMultiplicity b f := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hf) hf), ih, add_mul, one_mul]

lemma cluster_card [DecidableEq F] {p m d : ℕ} (hp : 2 < p) (hm : (m : F) ≠ 0)
    (x : A → F) (h : (∏ i, (X - C (x i))) * (X - 1)^2 =
      X^d * ((X : F[X])^m - 1)^p) (b : F) (hb : b ≠ 0) (hr : b^m = 1) :
    (univ.filter fun i => x i = b).card = if b = 1 then p-2 else p := by
  have hm0 : m ≠ 0 := by intro he; simp [he] at hm
  have hne : (X : F[X])^m - 1 ≠ 0 := by
    intro hz
    have ht := congrArg (eval 0) hz
    simp [zero_pow hm0] at ht
  have hsep : ((X : F[X])^m - 1).Separable := by
    simpa using separable_X_pow_sub_C (1 : F) hm one_ne_zero
  have hrt : IsRoot ((X : F[X])^m - 1) b := by simp [IsRoot.def,hr]
  have h1 : rootMultiplicity b ((X : F[X])^m - 1) = 1 :=
    (rootMultiplicity_le_one_of_separable hsep b).antisymm (rootMultiplicity_pos hne |>.mpr hrt)
  have hzero : rootMultiplicity b X = 0 := rootMultiplicity_eq_zero (by simpa [IsRoot.def])
  have hn : (∏ i, (X - C (x i))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have hx : (X : F[X])-1 ≠ 0 := by simpa using X_sub_C_ne_zero (1 : F)
  have hc := congrArg (rootMultiplicity b) h
  rw [rootMultiplicity_mul (mul_ne_zero hn (pow_ne_zero _ hx)),fiber_card,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero d X_ne_zero) (pow_ne_zero _ hne)),
    power_count b X_ne_zero,hzero,mul_zero,
    power_count b hne, h1, zero_add, mul_one, power_count b hx] at hc
  have hv : rootMultiplicity b (X - 1) = if b = 1 then 1 else 0 := by
    rw [← C_1, rootMultiplicity_X_sub_C]
  rw [hv] at hc
  by_cases he : b = 1
  · rw [if_pos he] at hc ⊢; omega
  · rw [if_neg he] at hc ⊢; omega
end SunResidue

/- Recover the polynomial in the integer ring before reducing. -/
namespace SunResidue
open Polynomial Finset
variable {R A : Type} [CommRing R] [IsDomain R] [Fintype A]

lemma sparse_factor {n : ℕ} (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) :
    (∏ i, (X - C (x i))) * (X - 1)^2 =
      X^(n+2) + (C ((n+1 : ℕ) : R) - C ((n+2 : ℕ) : R)*X) := by
  classical
  let f : R[X] := X^(n+2) + (C ((n+1 : ℕ) : R) - C ((n+2 : ℕ) : R)*X)
  have hf : f.Monic := by
    apply monic_X_pow_add
    apply degree_le_natDegree.trans_lt
    have h : (C ((n+1 : ℕ) : R) - C ((n+2 : ℕ) : R)*X).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by rw [natDegree_C]; omega) ((natDegree_C_mul_le _ _).trans natDegree_X.le)
    exact_mod_cast (h.trans_lt (by omega : 1 < n+2))
  have hd : f.natDegree ≤ n+2 := by
    apply (natDegree_add_le _ _).trans
    refine max_le (by simp) ((natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; omega) ?_))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hf1 : (X-1)^2 ∣ f := by
    have hv : IsRoot f 1 := by
      simp [f, IsRoot.def]
      ring
    have hw : (derivative f).eval 1 = 0 := by
      simp [f]
      ring
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr hv
    rw [hg,derivative_mul] at hw
    have hu : IsRoot g 1 := by simpa [IsRoot.def] using hw
    rw [hg, C_1, sq]
    exact mul_dvd_mul_left _ (by simpa using dvd_iff_isRoot.mpr hu)
  have hdiv (s : Finset A) : (∏ i ∈ s, (X - C (x i))) * (X-1)^2 ∣ f := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s hi ih =>
      obtain ⟨g,hg⟩ := ih
      have hv : eval (x i) f = 0 := by
        unfold f
        rw [eval_add,eval_pow,eval_X,hr,eval_sub,eval_C,eval_mul,eval_C,eval_X]
        push_cast
        ring
      have hn : eval (x i) (∏ j ∈ s, (X - C (x j))) ≠ 0 := by
        rw [eval_prod]
        apply prod_ne_zero_iff.mpr
        intro j hj
        rw [eval_sub,eval_X,eval_C]
        exact sub_ne_zero.mpr (hx.ne (by rintro rfl; contradiction))
      rw [hg,eval_mul,eval_mul,eval_pow,eval_sub,eval_X,eval_one] at hv
      have ht : IsRoot g (x i) :=
        (mul_eq_zero.mp hv).resolve_left (mul_ne_zero hn (pow_ne_zero _ (sub_ne_zero.mpr (hu i))))
      rw [prod_insert hi,mul_assoc, mul_comm (X - C (x i)),hg]
      exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr ht)
  have hmon : ((X : R[X]) - 1).Monic := by simpa using monic_X_sub_C (1 : R)
  have hm := monic_prod_X_sub_C x univ
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (hm.mul (hmon.pow _)) hf (hdiv univ)
  rw [natDegree_mul hm.ne_zero (hmon.pow _).ne_zero,natDegree_finsetProd_X_sub_C_eq_card,
    card_univ,hc,natDegree_pow]
  have hx1 : ((X : R[X])-1).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : R)
  rw [hx1,mul_one]
  exact hd
lemma mod_factor {F : Type} [Field F] {n p m : ℕ} [hp : Fact p.Prime] (q : R →+* F)
    (hpq : (p : F) = 0) (hN : n+1 = p*m ∨ n+2 = p*m) (hc : Fintype.card A = n)
    (x : A → R) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) :
    ∃ d : ℕ, (∏ i, (X - C (q (x i)))) * (X - 1)^2 = X^d * ((X : F[X])^m - 1)^p := by
  let : CharP F p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpq
  have hf := congrArg (Polynomial.map q) (sparse_factor hc x hx hu hr)
  rw [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul q,Polynomial.map_mul q,
    map_C,map_C,map_natCast q,map_natCast q] at hf
  simp only [Polynomial.map_sub,Polynomial.map_prod,Polynomial.map_pow,map_X,map_C,
    Polynomial.map_one] at hf
  rcases hN with hN|hN
  · refine ⟨1,?_⟩
    have h1 : ((n+1 : ℕ) : F) = 0 := by rw [hN, Nat.cast_mul, hpq, zero_mul]
    have h2 : ((n+2 : ℕ) : F) = 1 := by rw [Nat.cast_succ,h1,zero_add]
    rw [hf,h1,h2,C_1,C_0,one_mul,zero_sub,sub_pow_char,one_pow,← pow_mul,
      mul_comm m p,← hN,pow_one,mul_sub,← pow_succ',mul_one,sub_eq_add_neg]
  · refine ⟨0,?_⟩
    have h2 : ((n+2 : ℕ) : F) = 0 := by rw [hN,Nat.cast_mul,hpq,zero_mul]
    have h1 : ((n+1 : ℕ) : F) = -1 := by
      rw [Nat.cast_succ] at h2
      exact eq_neg_of_add_eq_zero_left h2
    rw [hf,h1,h2,map_neg,C_1,C_0,zero_mul,sub_zero,sub_pow_char,one_pow,← pow_mul,
      mul_comm m p,← hN,pow_zero,one_mul,sub_eq_add_neg]
end SunResidue

/- Fibers are exactly the inertia orbits. -/
namespace SunResidue
open MulAction Finset
open scoped Classical
variable {A G F : Type} [Group G] [Fintype A] [MulAction G A] [Field F]

lemma orbit_invariant (a : A) (σ : G) (i : A) :
    σ • i ∈ (orbit G a).toFinset ↔ i ∈ (orbit G a).toFinset := by
  simp only [Set.mem_toFinset]
  constructor
  · intro h
    simpa using mapsTo_smul_orbit σ⁻¹ a h
  · exact fun h => mapsTo_smul_orbit σ a h

lemma configuration {p : ℕ} (hp : 2 < p) (r : A → F)
    (he : ∀ (σ : G) (i : A), r (σ • i) = r i)
    (hz : ∀ i j, r i = 0 → r j = 0 → i = j)
    (h1 : (univ.filter fun i => r i = 1).card = p-2)
    (h2 : ∀ i, r i ≠ 0 → r i ≠ 1 → (univ.filter fun j => r j = r i).card ≤ p)
    (hs : ∀ s : Finset A, (∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s) →
      (∀ i ∈ s, r i ≠ 1) ∨ (∀ i ∈ sᶜ, r i ≠ 1))
    (hd : ∀ s : Finset A, (∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s) →
      (∀ i ∈ s, r i ≠ 0 ∧ r i ≠ 1) → p ∣ s.card) :
    ∃ a : A, r a = 1 ∧ (orbit G a).ncard = p-2 ∧
      ∀ i ∉ orbit G a, (r i = 0 ∧ (orbit G i).ncard = 1) ∨ (orbit G i).ncard = p := by
  have heq (i j : A) (h : j ∈ (orbit G i).toFinset) : r j = r i := by
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp h
    exact he σ i
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (univ.filter fun i => r i = 1).card by omega)
  have ha' := (mem_filter.mp ha).2
  have hm (i : A) : i ∈ (orbit G i).toFinset := Set.mem_toFinset.mpr (mem_orbit_self _)
  have hmem (i : A) : i ∈ (orbit G a).toFinset ↔ r i = 1 := by
    refine ⟨fun hi => (heq a i hi).trans ha',?_⟩
    intro hi
    rcases hs _ (orbit_invariant a) with h|h
    · exact (h a (hm a) ha').elim
    · exact by_contra fun hh => h i (mem_compl.mpr hh) hi
  refine ⟨a,ha',?_,?_⟩
  · rw [Set.ncard_eq_toFinset_card',← h1]
    congr 1
    ext i
    simp only [hmem, mem_filter, mem_univ, true_and]
  · intro i hi
    have hi' : r i ≠ 1 := mt (hmem i).mpr (mt Set.mem_toFinset.mp hi)
    by_cases h0 : r i = 0
    · left
      refine ⟨h0,?_⟩
      rw [Set.ncard_eq_one]
      refine ⟨i,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
      intro j hj
      exact hz _ _ ((heq i j (Set.mem_toFinset.mpr hj)).trans h0) h0
    · right
      have hsub : (orbit G i).toFinset ⊆ (univ.filter fun j => r j = r i) := by
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _,heq _ _ hj⟩
      have hdv := hd _ (orbit_invariant i) (by
        intro j hj
        rw [heq i j hj]
        exact ⟨h0,hi'⟩)
      rw [Set.ncard_eq_toFinset_card']
      exact ((card_le_card hsub).trans (h2 i h0 hi')).antisymm
        (Nat.le_of_dvd (card_pos.mpr ⟨i,hm i⟩) hdv)
end SunResidue

/- Treat primes dividing n+1 and n+2 in parallel. -/
namespace SunResidue
open NumberField SunBlocks
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {A : Type}
    [Fintype A] [MulAction Gal(L/ℚ) A]

omit [Fintype A] in
lemma ordinary_set {n p m : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (hm : (m : 𝓞 L) ∉ Q)
    (hN : n+1 = p*m ∨ n+2 = p*m)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, x i ∉ Q ∧ 1-x i ∉ Q) : p ∣ s.card := by
  rcases hN with hN|hN
  · apply ordinary (m := m) (u := fun _ => (m : 𝓞 L)) Q x he (fun _ _ => hm) _ s hi hc
    intro i
    rw [← pow_mul,mul_comm m p,← hN,mul_sub,← pow_succ',hr,hN,Nat.cast_mul]
    ring
  · apply ordinary (m := m) (u := fun i => (m : 𝓞 L)*x i) Q x he _ _ s hi hc
    · intro i h
      exact fun h' => h ((Ideal.IsPrime.mem_or_mem (inferInstance : Q.IsPrime) h').resolve_left hm)
    · intro i
      have hv : ((n+1 : ℕ) : 𝓞 L)+1 = (p : 𝓞 L)*m := by
        rw [← Nat.cast_mul,← hN]
        push_cast
        ring
      rw [← pow_mul,mul_comm m p,← hN,hr]
      rw [hv,show ((n+1 : ℕ) : 𝓞 L) = (p : 𝓞 L)*m - 1 by rw [← hv]; ring]
      ring

lemma special_set {n p m : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (hp : (p : 𝓞 L) ∈ Q) (hm : (m : 𝓞 L) ∉ Q)
    (hN : n+1 = p*m ∨ n+2 = p*m)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L))
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s) :
    (∀ i ∈ s, 1-x i ∉ Q) ∨ (∀ i ∈ sᶜ, 1-x i ∉ Q) := by
  have h1 (σ : Gal(L/ℚ)) (i : A) : 1 - x (σ • i) = σ • (1 - x i) := by
    rw [he]
    apply Subtype.ext
    change 1 - σ (x i : L) = σ (1 - (x i : L))
    simp
  have hpm : (p : 𝓞 L)*m ∈ Q := Ideal.mul_mem_right _ _ hp
  have hu : ¬ (((n+1 : ℕ) : 𝓞 L) ∈ Q ∧ ((n+2 : ℕ) : 𝓞 L) ∈ Q) := by
    rintro ⟨h,h'⟩
    have h1 : (1 : 𝓞 L) ∈ Q := by simpa [Nat.cast_succ] using Q.sub_mem h' h
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
  rcases hN with hN|hN
  · apply one_side (p := p) Q (fun i => 1-x i) h1 s hi 2 (m*(n+2))
    · rw [Nat.cast_mul]
      intro h
      exact hu ⟨by rw [hN,Nat.cast_mul]; exact hpm, (hQ.isPrime.mem_or_mem h).resolve_left hm⟩
    · rw [Nat.cast_ofNat,ho,hN,Nat.cast_mul,Nat.cast_mul,mul_assoc]
  · apply one_side (p := p) Q (fun i => 1-x i) h1 s hi 2 (m*(n+1))
    · rw [Nat.cast_mul]
      intro h
      exact hu ⟨(hQ.isPrime.mem_or_mem h).resolve_left hm,by rw [hN,Nat.cast_mul]; exact hpm⟩
    · rw [Nat.cast_ofNat,ho,hN,Nat.cast_mul,Nat.cast_mul]
      ring
end SunResidue

/- Sizes of the orbits of inertia on Sun's reciprocal roots. -/
namespace SunResidue
open NumberField SunBlocks MulAction Polynomial Finset
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {A : Type}
    [Fintype A] [MulAction Gal(L/ℚ) A]

set_option maxHeartbeats 900000 in
lemma clusters {n p m : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hm : ¬ p ∣ m) (hN : n+1 = p*m ∨ n+2 = p*m) (hc : Fintype.card A = n)
    (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L)) :
    let I := Q.inertia Gal(L/ℚ)
    ∃ a : A, (orbit I a).ncard = p-2 ∧ (∀ i ∈ orbit I a, x i ∉ Q) ∧
      ∀ i ∉ orbit I a, (x i ∈ Q ∧ (orbit I i).ncard = 1) ∨ (orbit I i).ncard = p := by
  intro I
  let F := 𝓞 L ⧸ Q
  let : Field F := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let r (i : A) := f (x i)
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have hmQ : (m : 𝓞 L) ∉ Q := by
    intro h
    have h' : (m : ℤ) ∈ Ideal.span {(p : ℤ)} :=
      (Ideal.mem_of_liesOver Q _ (m : ℤ)).mpr (by simpa using h)
    exact hm (by exact_mod_cast Ideal.mem_span_singleton.mp h')
  have hpf : (p : F) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ
  have hmf : (m : F) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp hmQ
  have hx1 (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨d,hd⟩ := mod_factor f hpf hN hc x hx hx1 hr
  have h0 (i : A) : r i = 0 ↔ x i ∈ Q := Ideal.Quotient.eq_zero_iff_mem
  have h1 (i : A) : r i = 1 ↔ 1-x i ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    exact eq_comm
  have hinv (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  have hz (i j : A) (hi : r i = 0) (hj : r j = 0) : i = j := by
    have hn : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
      have ht := congrArg f (hr i)
      rw [map_pow,map_sub,map_mul,show f (x i) = 0 from hi,zero_pow (by omega),mul_zero,
        zero_sub,eq_neg_iff_add_eq_zero,zero_add] at ht
      exact Ideal.Quotient.eq_zero_iff_mem.mp ht
    exact hx (unique_zero Q (Nat.succ_pos n) hn _ _ ((h0 i).mp hi) ((h0 j).mp hj) (hr i) (hr j))
  have ho1 : (univ.filter fun i => r i = 1).card = p-2 := by
    simpa using cluster_card hp2 hmf r hd 1 one_ne_zero (one_pow _)
  have ho2 (i : A) (hi : r i ≠ 0) (hi' : r i ≠ 1) :
      (univ.filter fun j => r j = r i).card ≤ p := by
    have hv : eval (r i) (∏ j, (X - C (r j))) = 0 := by
      rw [eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    change (∏ j, (X - C (r j))) * _ = _ at hd
    have ht := congrArg (eval (r i)) hd
    rw [eval_mul,hv,zero_mul,eval_mul,eval_pow,eval_X,eval_pow,eval_sub,
      eval_pow,eval_X,eval_one] at ht
    have hr' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ hi)))
    exact (cluster_card hp2 hmf r hd (r i) hi hr').trans_le (by simp [hi'])
  have hs (s : Finset A) (hi : ∀ (σ : I) (i : A), σ • i ∈ s ↔ i ∈ s) :
      (∀ i ∈ s, r i ≠ 1) ∨ (∀ i ∈ sᶜ, r i ≠ 1) := by
    simp only [ne_eq,h1]
    exact special_set Q hpQ hmQ hN x he ho s (fun σ hσ => hi ⟨σ,hσ⟩)
  have hv (s : Finset A) (hi : ∀ (σ : I) (i : A), σ • i ∈ s ↔ i ∈ s)
      (h : ∀ i ∈ s, r i ≠ 0 ∧ r i ≠ 1) : p ∣ s.card := by
    simp only [ne_eq,h1,h0] at h
    exact ordinary_set Q hmQ hN x he hr s (fun σ hσ => hi ⟨σ,hσ⟩) h
  obtain ⟨a,ha,hca,ho'⟩ := configuration hp2 r hinv hz ho1 ho2 hs hv
  refine ⟨a,hca,?_,?_⟩
  · rintro _ ⟨σ,rfl⟩ h
    exact one_ne_zero (ha.symm.trans ((hinv σ a).symm.trans ((h0 _).mpr h)))
  · simpa only [h0] using ho'
end SunResidue

/- Transitivity of the permutation image. -/
namespace SunBlocks
open scoped Pointwise
open Polynomial NumberField MulAction OeisA217785
open SunOddBase
lemma image_transitive {A G : Type} [Group G] [MulAction G A] (h : IsPretransitive G A) :
    IsPretransitive (MulAction.toPermHom G A).range A := by
  constructor
  intro a b
  obtain ⟨σ,hσ⟩ := h.exists_smul_eq a b
  exact ⟨⟨_,σ,rfl⟩,hσ⟩

lemma gal_transitive (f : ℚ[X]) (hi : Irreducible f) :
    IsPretransitive (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField)).range
      (f.rootSet f.SplittingField) := by
  apply image_transitive (G := f.Gal)
  constructor
  intro a b
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have ht := Gal.galAction_isPretransitive f f.SplittingField hi
  obtain ⟨σ,hσ⟩ := ht.exists_smul_eq ((Gal.rootsEquivRoots f f.SplittingField) a)
    ((Gal.rootsEquivRoots f f.SplittingField) b)
  erw [Gal.smul_def, Equiv.symm_apply_apply] at hσ
  exact ⟨σ,(Gal.rootsEquivRoots f f.SplittingField).injective hσ⟩

end SunBlocks

/- The first graded piece of a maximal ideal controls all inertia orbits smaller than the residue characteristic. -/
namespace SunLift
open NumberField IsDedekindDomain MulAction
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hq : Q.IsMaximal]

lemma uniform (h0 : Q ≠ ⊥) : ∃ a : R, a ∈ Q ∧ a ∉ Q^2 := by
  have hlt : Q^2 < Q := by
    rw [← Ideal.dvdNotUnit_iff_lt]
    exact ⟨h0,Q,Ideal.isUnit_iff.not.mpr hq.isPrime.ne_top,sq Q⟩
  exact SetLike.exists_of_lt hlt

lemma expansion {a : R} (ha : a ∈ Q) (ha2 : a ∉ Q^2) {b : R} (hb : b ∈ Q) :
    ∃ y : R, b - y*a ∈ Q^2 := by
  have h0 : Q ≠ ⊥ := by intro h; exact ha2 (by simpa [h] using ha)
  have ha0 : Ideal.span {a} ≠ ⊥ := by
    rw [Ne,Ideal.span_singleton_eq_bot]
    rintro rfl
    exact ha2 (Ideal.zero_mem _)
  have h : emultiplicity Q (Ideal.span {a}) = ↑(1 : ℕ) := by
    rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
      Ideal.span_singleton_le_iff_mem, pow_one]
    exact ⟨ha,ha2⟩
  have h' : multiplicity Q (Ideal.span {a}) = 1 := by
    unfold multiplicity
    rw [h]
    rfl
  have he := Ideal.irreducible_pow_sup_of_ge ha0 (Ideal.prime_of_isPrime h0 hq.isPrime).irreducible
    2 (by rw [h]; norm_num)
  rw [h',pow_one] at he
  rw [← he,Submodule.mem_sup] at hb
  obtain ⟨z,hz,w,hw,rfl⟩ := hb
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hw
  exact ⟨y,by simpa using hz⟩

omit [IsDedekindDomain R] in
lemma cancel {a b : R} (ha : a ∈ Q) (ha2 : a ∉ Q^2) (h : b*a ∈ Q^2) : b ∈ Q := by
  let : Field (R ⧸ Q) := Ideal.Quotient.field Q
  by_contra hb
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective ((Ideal.Quotient.mk Q b)⁻¹)
  have hb' : Ideal.Quotient.mk Q b ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hb
  have ht' : 1-t*b ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_one,map_mul,ht,inv_mul_cancel₀ hb',sub_self]
  apply ha2
  rw [show a = (1-t*b)*a+t*(b*a) by ring]
  exact Ideal.add_mem _ (by rw [sq]; exact Ideal.mul_mem_mul ht' ha) (Ideal.mul_mem_left _ t h)

variable {L : Type} [Field L] [NumberField L]

lemma preserves {P : Ideal (𝓞 L)} (σ : P.inertia Gal(L/ℚ)) (k : ℕ) {u : 𝓞 L} (hu : u ∈ P^k) :
    σ.val • u ∈ P^k := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at hu ⊢
    refine Submodule.mul_induction_on hu ?_ ?_
    · intro x hx y hy
      rw [smul_mul']
      exact Ideal.mul_mem_mul (ih hx) (by simpa using P.add_mem (σ.prop y) hy)
    · intro x y hx hy
      rw [smul_add]
      exact Ideal.add_mem _ hx hy

lemma lifts {P : Ideal (𝓞 L)} [P.IsMaximal] (σ : P.inertia Gal(L/ℚ))
    {a : 𝓞 L} (ha : a ∈ P) (ha2 : a ∉ P^2) (h : σ.val • a - a ∈ P^2) (k : ℕ)
    {u : 𝓞 L} (hu : u ∈ P^k) : σ.val • u - u ∈ P^(k+1) := by
  have first (z : 𝓞 L) (hz : z ∈ P) : σ.val • z - z ∈ P^2 := by
    obtain ⟨b,hb⟩ := expansion ha ha2 hz
    have ht := preserves σ 2 hb
    rw [smul_sub,smul_mul'] at ht
    have hv := Ideal.mul_mem_mul (σ.prop b) ha
    rw [← sq] at hv
    have hh := (P^2).add_mem ((P^2).sub_mem ht hb)
      ((P^2).add_mem (Ideal.mul_mem_left _ (σ.val • b) h) hv)
    convert hh using 1
    ring
  induction k generalizing u with
  | zero => simpa using σ.prop u
  | succ k ih =>
    rw [pow_succ] at hu
    refine Submodule.mul_induction_on hu ?_ ?_
    · intro x hx y hy
      have h1 := Ideal.mul_mem_mul (ih hx) hy
      have h2 := Ideal.mul_mem_mul (preserves σ k hx) (first y hy)
      rw [← pow_succ] at h1
      rw [← pow_add] at h2
      rw [smul_mul', show (σ.val • x)*(σ.val • y)-x*y =
        (σ.val • x-x)*y+(σ.val • x)*(σ.val • y-y) by ring]
      exact Ideal.add_mem _ h1 h2
    · intro x y hx hy
      rw [smul_add,add_sub_add_comm]
      exact Ideal.add_mem _ hx hy

lemma small_order {P : Ideal (𝓞 L)} [hp : P.IsMaximal] (σ : P.inertia Gal(L/ℚ))
    {a : 𝓞 L} (ha : a ∈ P) (ha2 : a ∉ P^2) (h : σ.val • a - a ∈ P^2)
    (x : 𝓞 L) {m : ℕ} (hm : (m : 𝓞 L) ∉ P) (hfix : σ.val^m • x = x) :
    σ.val • x = x := by
  let d := σ.val • x - x
  suffices hd : ∀ k : ℕ, d ∈ P^k by
    have hd' : d ∈ ⨅ k : ℕ, P^k := Ideal.mem_iInf.mpr hd
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hp.isPrime.ne_top, Ideal.mem_bot] at hd'
    exact sub_eq_zero.mp hd'
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    let J := P^(k+1)
    have hh (j : ℕ) : σ.val^j • x - x - j*d ∈ J := by
      induction j with
      | zero => simp
      | succ j hj =>
        have ht := preserves σ (k+1) hj
        rw [smul_sub,smul_sub,smul_mul',← mul_smul,← pow_succ'] at ht
        have hn : σ.val • (j : 𝓞 L) = (j : 𝓞 L) := map_natCast
          (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) j
        rw [hn] at ht
        have ht' := J.add_mem ht (Ideal.mul_mem_left _ (j : 𝓞 L) (lifts σ ha ha2 h k ih))
        convert ht' using 1
        unfold d
        push_cast
        ring
    have hdj : (m : 𝓞 L)*d ∈ J := by simpa [hfix] using hh m
    let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
    obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective ((Ideal.Quotient.mk P (m : 𝓞 L))⁻¹)
    have ht' : 1-t*m ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub,map_one,map_mul,ht,inv_mul_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hm),sub_self]
    rw [show d = (1-t*m)*d+t*(m*d) by ring]
    exact J.add_mem (by unfold J; rw [pow_succ']; exact Ideal.mul_mem_mul ht' ih) (Ideal.mul_mem_left J _ hdj)
end SunLift

/- A cyclic image on any inertia orbit of cardinality less than p. -/
namespace SunLift
open NumberField MulAction
variable {L : Type} [Field L] [NumberField L]
set_option maxHeartbeats 600000 in
lemma character (P : Ideal (𝓞 L)) [P.IsMaximal] {a : 𝓞 L} (ha : a ∈ P) (ha2 : a ∉ P^2) :
    ∃ χ : P.inertia Gal(L/ℚ) →* (𝓞 L ⧸ P)ˣ,
      ∀ σ, χ σ = 1 → σ.val • a - a ∈ P^2 := by
  classical
  let I := P.inertia Gal(L/ℚ)
  let r := Ideal.Quotient.mk P
  let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have hh (σ : I) : ∃ c : 𝓞 L, σ.val • a - c*a ∈ P^2 :=
    expansion ha ha2 (by simpa using P.add_mem (σ.prop a) ha)
  choose c hc using hh
  have h₁ : r (c 1) = 1 := by
    rw [← map_one r]
    apply Ideal.Quotient.eq.mpr
    apply cancel ha ha2
    rw [sub_mul,one_mul]
    simpa using (P^2).neg_mem (hc 1)
  have h₂ (σ τ : I) : r (c (σ*τ)) = r (c σ) * r (c τ) := by
    rw [← map_mul]
    apply Ideal.Quotient.eq.mpr
    apply cancel ha ha2
    have h := preserves σ 2 (hc τ)
    rw [smul_sub,smul_mul',← mul_smul] at h
    have h' := (P^2).add_mem ((P^2).sub_mem h (hc (σ*τ)))
      ((P^2).add_mem (Ideal.mul_mem_left _ (σ.val • c τ) (hc σ))
        (by rw [sq]; exact Ideal.mul_mem_mul (σ.prop (c τ)) (Ideal.mul_mem_left _ (c σ) ha) :
          (σ.val • c τ - c τ)*(c σ*a) ∈ P^2))
    change _ ∈ P^2
    rw [Subgroup.coe_mul] at h'
    convert h' using 1
    ring
  let χ : I →* (𝓞 L ⧸ P)ˣ := {
    toFun := fun σ => ⟨r (c σ), r (c σ⁻¹), by rw [← h₂,mul_inv_cancel,h₁],
      by rw [← h₂,inv_mul_cancel,h₁]⟩
    map_one' := Units.ext h₁
    map_mul' := fun σ τ => Units.ext (h₂ σ τ) }
  refine ⟨χ,fun σ h => ?_⟩
  have he : r (c σ) = 1 := congrArg Units.val h
  rw [← map_one r] at he
  have ht := Ideal.mul_mem_mul (Ideal.Quotient.eq.mp he) ha
  rw [← sq] at ht
  convert (P^2).add_mem (hc σ) ht using 1
  ring

set_option maxHeartbeats 600000 in
lemma small_orbit {A : Type} [Fintype A] {p : ℕ} [hp : Fact p.Prime]
    (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] (h0 : P ≠ ⊥)
    [MulAction (P.inertia Gal(L/ℚ)) A] [IsPretransitive (P.inertia Gal(L/ℚ)) A]
    (hc : Fintype.card A < p) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : P.inertia Gal(L/ℚ)) (i : A), x (σ • i) = σ.val • x i) :
    ∃ σ : P.inertia Gal(L/ℚ), ∀ i j : A, ∃ k : ℕ, (σ ^ k) • i = j := by
  classical
  let I := P.inertia Gal(L/ℚ)
  let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  obtain ⟨a,ha,ha2⟩ := uniform h0
  obtain ⟨χ,hχ⟩ := character P ha ha2
  let m := Fintype.card (Equiv.Perm A)
  have hm : (m : 𝓞 L) ∉ P := by
    intro h
    have hmP : (m : ℤ) ∈ Ideal.span {(p : ℤ)} :=
      (Ideal.mem_of_liesOver P _ (m : ℤ)).mpr (by simpa using h)
    have hd : p ∣ m := by exact_mod_cast Ideal.mem_span_singleton.mp hmP
    unfold m at hd
    rw [Fintype.card_perm,hp.out.dvd_factorial] at hd
    omega
  have hk (σ : I) (h : χ σ = 1) (i : A) : σ • i = i := by
    apply hx
    rw [he]
    apply small_order σ ha ha2 (hχ σ h) _ hm
    have hv : (toPermHom I A) (σ^m) = 1 := by rw [map_pow]; exact pow_card_eq_one
    rw [← Subgroup.coe_pow,← he]
    exact congrArg x (congrArg (fun g : Equiv.Perm A => g i) hv)
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := χ.range)
  obtain ⟨σ,hσ⟩ := g.prop
  refine ⟨σ,fun i j => ?_⟩
  obtain ⟨τ,rfl⟩ := exists_smul_eq I i j
  let t : χ.range := ⟨χ τ,τ,rfl⟩
  obtain ⟨k,hk'⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg t)
  have he' : χ (σ^k) = χ τ := by
    rw [map_pow,hσ]
    exact congrArg Subtype.val hk'
  exact ⟨k,inv_smul_eq_iff.mp (by rw [← mul_smul]; exact hk _ (by rw [map_mul,map_inv,he',inv_mul_cancel]) i) |>.symm⟩
end SunLift

/- A single cycle on the exceptional orbit, with no primality assumption on its length. -/
namespace SunLift
open NumberField MulAction Equiv Equiv.Perm SunResidue
open scoped Classical

lemma isolate_long {G A : Type} [Group G] [Fintype A] [MulAction G A]
    (a : A) {M : ℕ} (h2 : 1 < (orbit G a).ncard)
    (hc : M.Coprime (orbit G a).ncard)
    (ht : ∃ σ : G, ∀ i j : orbit G a, ∃ k : ℕ, (σ ^ k) • i = j)
    (hk : ∀ (σ : G) (i : A), i ∉ orbit G a → (σ^M) • i = i) :
    ∃ σ : G, (toPermHom G A σ).IsCycle ∧
      (toPermHom G A σ).support.card = (orbit G a).ncard := by
  classical
  let S := orbit G a
  have hn : S.Nontrivial := Set.one_lt_ncard_iff_nontrivial.mp h2
  obtain ⟨σ,hσ⟩ := ht
  let ρ := toPermHom G S σ
  have hr : ρ.IsCycleOn (Finset.univ : Finset S) := by
    rw [Finset.coe_univ]
    refine ⟨ρ.bijOn (fun _ => by simp),fun i _ j _ => ?_⟩
    obtain ⟨k,hk⟩ := hσ i j
    refine ⟨k,?_⟩
    rw [zpow_natCast]
    unfold ρ
    rw [← map_pow]
    exact hk
  have hd : orderOf ρ ∣ (orbit G a).ncard := by
    rw [orderOf_dvd_iff_pow_eq_one]
    ext i : 1
    apply (hr.pow_apply_eq (Finset.mem_univ i)).mpr
    rw [Finset.card_univ,Set.ncard_eq_toFinset_card',Set.toFinset_card]
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (hc.coprime_dvd_right hd)
  let τ := (σ^M)^m
  let π := toPermHom G A τ
  have hfix (i : A) (hi : i ∉ S) : π i = i := by
    change (toPermHom G A ((σ^M)^m)) i = i
    rw [map_pow]
    exact pow_apply_eq_self_of_apply_eq_self (hk σ i hi) _
  have ht' : π.IsCycleOn S := by
    refine ⟨π.bijOn ?_,fun i hi j hj => ?_⟩
    · intro i
      by_cases h : i ∈ S
      · exact iff_of_true (show τ • i ∈ S from by
          obtain ⟨r,rfl⟩ := h
          exact ⟨τ*r,mul_smul _ _ _⟩) h
      · rw [hfix i h]
    · obtain ⟨k,hk⟩ := hσ ⟨i,hi⟩ ⟨j,hj⟩
      have ht : toPermHom G S τ = ρ := by unfold τ; rw [map_pow,map_pow]; exact hm
      have hv : (toPermHom G S (τ^k)) ⟨i,hi⟩ = ⟨j,hj⟩ := by
        rw [map_pow,ht]
        unfold ρ
        rw [← map_pow]
        exact hk
      refine ⟨k,?_⟩
      rw [zpow_natCast]
      unfold π
      rw [← map_pow]
      exact congrArg Subtype.val hv
  have hs : π.support = S.toFinset := by
    ext i
    rw [mem_support,Set.mem_toFinset]
    exact ⟨fun h => Classical.byContradiction fun hi => h (hfix i hi),ht'.apply_ne hn⟩
  exact ⟨τ,isCycle_iff_exists_isCycleOn.mpr ⟨S,hn,ht',fun i h =>
    Classical.byContradiction fun hi => h (hfix i hi)⟩, by rw [show (toPermHom G A τ).support = _ from hs,
      Set.ncard_eq_toFinset_card']⟩
end SunLift

/- Single cycles from every prime exactly dividing a neighbor, for p greater than three. -/
namespace SunLift
open SunResidue
open NumberField MulAction Polynomial OeisA217785
open scoped Classical
open SunOddBase
lemma isolate_general {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]
    [MulAction Gal(L/ℚ) A] {p : ℕ} (hp : p.Prime) (hl : 3 < p)
    [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] (hpQ : (p : 𝓞 L) ∈ Q)
    (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i) (a : A)
    (hc : (orbit (Q.inertia Gal(L/ℚ)) a).ncard = p-2)
    (hs : ∀ i ∉ orbit (Q.inertia Gal(L/ℚ)) a,
      (orbit (Q.inertia Gal(L/ℚ)) i).ncard = 1 ∨
      (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p) :
    ∃ σ : Gal(L/ℚ), (toPermHom Gal(L/ℚ) A σ).IsCycle ∧
      orderOf (toPermHom Gal(L/ℚ) A σ) = p-2 := by
  classical
  let I := Q.inertia Gal(L/ℚ)
  have hM : (p*(p-1)*p).Coprime (p-2) := by
    have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have h₂ : (p-1).Coprime (p-2) := by
      rw [show p-1 = p-2+1 by omega]
      simp [Nat.Coprime]
    exact (h₁.mul_left h₂).mul_left h₁
  have hk (σ : I) (i : A) (hi : i ∉ orbit I a) : (σ^(p*(p-1)*p)) • i = i := by
    rcases hs i hi with h|h
    · obtain ⟨b,hb⟩ := Set.ncard_eq_one.mp h
      have hall (j : A) (hj : j ∈ orbit I i) : j = b := Set.mem_singleton_iff.mp (hb ▸ hj)
      exact (hall _ (mem_orbit _ _)).trans (hall _ (mem_orbit_self _)).symm
    · have hc' : Fintype.card (orbit I i) = p := by
        rwa [Set.ncard_eq_toFinset_card',Set.toFinset_card] at h
      have hpow := inertia_power hp Q hpQ hc' (fun j => x j.val)
        (hx.comp Subtype.val_injective) (fun τ j => he τ.val j.val) σ ⟨i,mem_orbit_self _⟩
      exact congrArg Subtype.val hpow
  have h0 : Q ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at hpQ
    exact hp.ne_zero (by exact_mod_cast hpQ)
  have hlt : Fintype.card (orbit I a) < p := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hc
    exact hc.trans_lt (by omega)
  have ht := small_orbit Q h0 hlt (fun j => x j.val)
    (hx.comp Subtype.val_injective) (fun τ j => he τ.val j.val)
  obtain ⟨σ,hσ,hcard⟩ := isolate_long a (by omega) (hc.symm ▸ hM) ht hk
  exact ⟨σ.val,hσ,hσ.orderOf.trans (hcard.trans hc)⟩

set_option maxHeartbeats 700000 in
lemma local_cycle {p m n : ℕ} (hp : p.Prime) (hl : 3 < p) (hm : ¬p ∣ m)
    (hN : n+1 = p*m ∨ n+2 = p*m) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ g ∈ (toPermHom f.Gal A).range, g.IsCycle ∧ g.support.card = p-2 := by
  intro f A
  let L := f.SplittingField
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q P (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hp2 : 2 < p := by omega
  obtain ⟨a,ha,_,hother⟩ := clusters (L := L) hp2 Q hm hN hc x hx he hr ho
  obtain ⟨σ,hσ,hsupp⟩ := isolate_general hp hl Q hpQ x hx he a ha
    (fun i hi => (hother i hi).imp And.right id)
  refine ⟨_,⟨σ,rfl⟩,hσ,?_⟩
  rw [← Equiv.Perm.IsCycle.orderOf (show (toPermHom f.Gal A σ).IsCycle from hσ)]
  exact hsupp
end SunLift

/- The exceptional orbit is the entire root set when n+2 is prime. -/
namespace SunLift
open OeisA217785 Polynomial Equiv.Perm
open scoped Classical
open SunOddBase
lemma prime_shift_cycle {n : ℕ} (hn : 1 ≤ n) (hp : (n+2).Prime) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y := by
  intro f
  let A := f.rootSet f.SplittingField
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree (separable n) (SplittingField.splits f)).trans hd
  by_cases h : n = 1
  · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨1,fun x y => ⟨0,Subsingleton.elim _ _⟩⟩
  obtain ⟨g,hg,hcy,hgs⟩ := local_cycle (n := n) hp (by omega) hp.not_dvd_one
    (Or.inr (mul_one _).symm)
  have hsup : g.support = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [hgs,hc];omega)
  apply SunCycles.lift_cycle hg
  have he : {x | g x ≠ x} = (Finset.univ : Finset A) := by
    ext x; rw [Set.mem_ofPred_eq,← mem_support,hsup];rfl
  rw [← he]
  exact hcy.isCycleOn
end SunLift

/- A short cycle of arbitrary length.

Write S for the support of a cycle g and s for its length. We prove by
induction up to k = s that the action is k-transitive, assuming 2s < n.
The base k = 2 is Jordan's criterion. For the step, put consecutive
powers of a primitive s-th root of unity on S and zero elsewhere.

1. Choose k-1 points F in S whose weights have nonzero sum. Average the
   weights over the pointwise stabilizer of F, transitive off F. Since
   S is proper, some conjugate support T containing F has nonzero sum.
2. The pointwise stabilizer off S ∪ T is transitive on that union. A
   nontrivial block through a common point would lie wholly inside the
   intersection. Its period d under g is less than s. Translating this
   block around S shows g^d preserves T. But the sum over T is then fixed
   under multiplication by a nontrivial root of unity, a contradiction.
3. Thus the action on the union is primitive. Its size is at most
   2s-(k-1), so Jordan's multiple primitivity criterion gives at least
   k+1 transitivity. Finally s-transitivity gives a 3-cycle by conjugation.
-/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {g h : Perm A} {a : A} {B : Set A}

lemma on_support (hc : g.IsCycle) : g.IsCycleOn (g.support : Set A) := by
  simpa only [show (g.support : Set A) = {x | g x ≠ x} by ext; simp] using hc.isCycleOn

lemma spread (hc : g.IsCycle) (ha : a ∈ g.support) (haB : a ∈ B)
    (hb : ∀ (k : ℕ) (y : A), y ∈ B → (g^k) y ∈ B → (g^k) • B = B)
    {y : A} (hy : y ∈ B) (hfix : y ∉ g.support) : (g.support : Set A) ⊆ B := by
  intro z hz
  obtain ⟨k,_,rfl⟩ := (on_support hc).exists_pow_eq ha hz
  have h := hb k y hy (by rw [pow_apply_eq_self_of_apply_eq_self (notMem_support.mp hfix)]; exact hy)
  exact h ▸ (show (g^k) a ∈ (g^k) • B from Set.smul_mem_smul_set haB)

end SunShort

/- Double transitivity from a cycle with a fixed point. -/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma twice (hG : IsPreprimitive G A) (hg : g ∈ G) (hc : g.IsCycle)
    (hs : g.support.card < Nat.card A) : IsMultiplyPretransitive G A 2 := by
  let k := Nat.card A - g.support.card - 1
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  apply hG.is_two_pretransitive (s := (g.supportᶜ : Set A)) (n := k)
  · apply Nat.add_left_cancel (n := g.support.card)
    rw [← Set.ncard_coe_finset, Set.ncard_add_ncard_compl, Set.ncard_coe_finset]
    unfold k
    omega
  · unfold k; omega
  exact isPretransitive_of_isCycle_mem hc hg

end SunShort

/- Transport a block from the restricted action to the original set. -/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma power_mem {W : Set A} (hg : g ∈ G) (hw : ∀ y ∈ W, y ∉ g.support) (k : ℕ) :
    (⟨g^k,G.pow_mem hg k⟩ : G) ∈ fixingSubgroup G W := by
  rw [mem_fixingSubgroup_iff]
  intro y hy
  exact pow_apply_eq_self_of_apply_eq_self (notMem_support.mp (hw y hy)) k

lemma projected {W : Set A} {B : Set (ofFixingSubgroup G W)}
    (hg : g ∈ G) (hw : ∀ y ∈ W, y ∉ g.support)
    (hb : IsBlock (fixingSubgroup G W) B) (k : ℕ) (y : A)
    (hy : y ∈ Subtype.val '' B) (hy' : (g^k) y ∈ Subtype.val '' B) :
    (g^k) • (Subtype.val '' B) = Subtype.val '' B := by
  let u : fixingSubgroup G W := ⟨_,power_mem hg hw k⟩
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨z',hz',he⟩ := hy'
  have heq : z' = u • z := Subtype.ext he
  have he' : u • B = B := hb.smul_eq_of_mem hz (heq ▸ hz')
  calc
    _ = Subtype.val '' (u • B) := by
      change ((g^k) • ·) '' (Subtype.val '' B) = _ '' ((u • ·) '' B)
      rw [Set.image_image,Set.image_image]
      rfl
    _ = _ := by rw [he']

end SunShort

/- A sufficiently transitive group containing a short cycle contains the alternating group. -/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma alternating (hG : IsPreprimitive G A) (hg : g ∈ G) (hc : g.IsCycle)
    (hlt : g.support.card < Nat.card A)
    (ht : IsMultiplyPretransitive G A g.support.card) : alternatingGroup A ≤ G := by
  have hp2 := two_le_card_support_of_ne_one hc.ne_one
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < g.support.card by omega)
  obtain ⟨b, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show g.support.card < (Finset.univ : Finset A).card by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega)
  have hb' := notMem_support.mp hb.2
  have hcj := G.mul_mem (SunCycles.conjugate_mem hg ht (swap b a)) (G.inv_mem hg)
  rw [swap_inv, mul_assoc _ g (swap b a), mul_swap_eq_swap_mul, hb', ← mul_assoc, mul_inv_cancel_right] at hcj
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG _ hcj
  apply isThreeCycle_swap_mul_swap_same
  · exact fun h => hb.2 (h.symm ▸ ha)
  · exact fun h => hb.2 (h.symm ▸ apply_mem_support.mpr ha)
  · exact (mem_support.mp ha).symm

end SunShort

/- Weights from a primitive root of unity detect aperiodic intersections. -/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma in_support_pow (g : Perm A) (k : ℕ) (x : A) :
    (g^k) x ∈ g.support ↔ x ∈ g.support := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_apply,apply_mem_support,ih]

lemma weights (hc : g.IsCycle) (ha : a ∈ g.support) :
    ∃ w : A → ℂ, w a = 1 ∧ (∑ x : A, w x) = 0 ∧
      ∀ T : Finset A, ∀ d : ℕ, 0 < d → d < g.support.card →
        (∀ x ∈ T, (g^d) x ∈ T) → (∑ x ∈ T, w x) = 0 := by
  classical
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  let z := Complex.exp (2 * Real.pi * Complex.I / g.support.card)
  have hz : IsPrimitiveRoot z g.support.card := Complex.isPrimitiveRoot_exp _ (by omega)
  have hex (x : A) : ∃ i : ℕ, x ∉ g.support ∨ (g^i) a = x := by
    by_cases hx : x ∈ g.support
    · obtain ⟨i,_,hi⟩ := (on_support hc).exists_pow_eq ha hx
      exact ⟨i,Or.inr hi⟩
    · exact ⟨0,Or.inl hx⟩
  choose k hk using hex
  let w (x : A) := if x ∈ g.support then z^(k x) else (0 : ℂ)
  have he (x : A) (n : ℕ) (hx : x ∈ g.support) (hn : (g^n) a = x) : w x = z^n := by
    unfold w
    rw [if_pos hx]
    exact pow_eq_pow_of_modEq (((on_support hc).pow_apply_eq_pow_apply ha).mp
      (((hk x).resolve_left (not_not.mpr hx)).trans hn.symm)) hz.pow_eq_one
  have hw (d : ℕ) (x : A) : w ((g^d) x) = z^d * w x := by
    by_cases hx : x ∈ g.support
    · rw [he _ (d+k x) ((in_support_pow g d x).mpr hx)
        (by rw [pow_add,mul_apply,(hk x).resolve_left (not_not.mpr hx)]), pow_add,he _ _ hx ((hk x).resolve_left (not_not.mpr hx))]
    · simp only [w,in_support_pow,hx,if_false,mul_zero]
  have van (T : Finset A) (d : ℕ) (hd : 0 < d) (hds : d < g.support.card)
      (hT : ∀ x ∈ T, (g^d) x ∈ T) : (∑ x ∈ T, w x) = 0 := by
    have ht : T.map (g^d).toEmbedding = T := Finset.eq_of_subset_of_card_le
      (by intro x hx; obtain ⟨y,hy,rfl⟩ := mem_map.mp hx; exact hT y hy) (by simp)
    have hmul : z^d * (∑ x ∈ T, w x) = ∑ x ∈ T, w x := by
      conv_rhs => rw [← ht,Finset.sum_map]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => (hw d x).symm
    by_contra h
    exact Nat.not_dvd_of_pos_of_lt hd hds ((hz.pow_eq_one_iff_dvd d).mp
      ((mul_eq_right₀ h).mp hmul))
  exact ⟨w,(he a 0 ha (by simp)).trans (pow_zero z),van univ 1 (by decide) h2
    (by simp),van⟩
end SunShort

/- Choose a translate containing a prescribed subset with a nonzero sum. -/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

omit [Fintype A] in
lemma subset_sum {S : Finset A} {w : A → ℂ} (ha : a ∈ S) (hwa : w a = 1)
    (hS : ∑ x ∈ S, w x = 0) (k : ℕ) (hk : 0 < k) (hlt : k < S.card) :
    ∃ F ⊆ S, F.card = k ∧ (∑ x ∈ F, w x) ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · exact ⟨{a},singleton_subset_iff.mpr ha,by simp [h],by simp [hwa]⟩
    obtain ⟨F,hF,hk',hw⟩ := ih (by omega) (by omega)
    have hx : ∃ x ∈ S \ F, w x + (∑ y ∈ F, w y) ≠ 0 := by
      by_contra! hj
      have ht : (∑ x ∈ S \ F, w x) = (S \ F).card * (-(∑ y ∈ F, w y)) := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl fun x hx => eq_neg_of_add_eq_zero_left (hj x hx)
      have hs := sum_sdiff hF (f := w)
      rw [ht,hS] at hs
      have hc : 1 < (S \ F).card := by rw [card_sdiff_of_subset hF]; omega
      have hv : ((S \ F).card : ℂ) ≠ 1 := by exact_mod_cast hc.ne'
      exact mul_ne_zero (sub_ne_zero.mpr hv) hw (by linear_combination -hs)
    obtain ⟨x,hx,hx'⟩ := hx
    obtain ⟨hxs,hxf⟩ := mem_sdiff.mp hx
    exact ⟨insert x F,insert_subset hxs hF,by rw [card_insert_of_notMem hxf,hk'],
      by rwa [sum_insert hxf]⟩

set_option maxHeartbeats 700000 in
lemma hit (hg : g ∈ G) (hc : g.IsCycle) (hlt : g.support.card < Nat.card A)
    (w : A → ℂ) (hw : ∑ x : A, w x = 0)
    (F : Finset A) (hF : F ⊆ g.support) (hwF : (∑ x ∈ F, w x) ≠ 0)
    [ht : IsMultiplyPretransitive G A (F.card+1)] :
    ∃ h ∈ G, h.IsCycle ∧ F ⊆ h.support ∧ g.support.card = h.support.card ∧
      (∑ x ∈ h.support, w x) ≠ 0 := by
  classical
  let H := fixingSubgroup G (F : Set A)
  let _ := Fintype.ofFinite H
  let f (x : A) := ∑ u : H, w (u • x)
  have htr : IsPretransitive H (ofFixingSubgroup G (F : Set A)) := by
    rw [← is_one_pretransitive_iff]
    exact ofFixingSubgroup.isMultiplyPretransitive G (F : Set A)
      (n := F.card+1) (by rw [Set.ncard_coe_finset])
  have hf (x y : A) (hx : x ∉ F) (hy : y ∉ F) : f x = f y := by
    obtain ⟨t,ht⟩ := htr.exists_smul_eq ⟨x,hx⟩ ⟨y,hy⟩
    have ht' : t • x = y := congrArg Subtype.val ht
    unfold f
    rw [← ht']
    simp_rw [← mul_smul]
    exact (Equiv.sum_comp (Equiv.mulRight t) (fun u : H => w (u • x))).symm
  have hsum : (∑ x : A, f x) = 0 := by
    unfold f
    rw [sum_comm]
    exact sum_eq_zero fun u _ => (Equiv.sum_comp (MulAction.toPerm u) w).trans hw
  have hfix (u : H) (x : A) (hx : x ∈ F) : u • x = x :=
    u.prop ⟨x,hx⟩
  have hne : (∑ x ∈ F, f x) ≠ 0 := by
    have he : (∑ x ∈ F, f x) = Fintype.card H * (∑ x ∈ F, w x) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun x hx => by simp [f,fun u => hfix u x hx]
    rw [he]
    exact mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) hwF
  by_contra! hn
  have hs : (∑ x ∈ g.support, f x) = 0 := by
    unfold f
    rw [sum_comm]
    apply sum_eq_zero
    intro u _
    let t := u.val.val
    have ht : t ∈ G := u.val.prop
    have ham : F ⊆ (t*g*t⁻¹).support := by
      rw [support_conj]
      exact fun x hx => mem_map.mpr ⟨x,hF hx,hfix u x hx⟩
    have hs := hn _ (G.mul_mem (G.mul_mem ht hg) (G.inv_mem ht)) hc.conj ham card_support_conj.symm
    rw [support_conj,Finset.sum_map] at hs
    exact hs
  have hcompl := Finset.sum_add_sum_compl g.support f
  rw [hs,hsum,zero_add] at hcompl
  have hpos : 0 < (g.supportᶜ : Finset A).card := by
    rw [card_compl,← Nat.card_eq_fintype_card];omega
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hpos
  have hba : b ∉ F := fun h => (mem_compl.mp hb) (hF h)
  have heq : ((g.supportᶜ : Finset A).card : ℂ) * f b = 0 := by
    rw [← hcompl, ← nsmul_eq_mul,← Finset.sum_const]
    exact sum_congr rfl fun x hx => hf b x hba (fun h => mem_compl.mp hx (hF h))
  have hb0 := (mul_eq_zero.mp heq).resolve_left (by exact_mod_cast hpos.ne')
  apply hne
  rw [← hsum]
  exact sum_subset (subset_univ F) fun x _ hx => (hf x b hx hba).trans hb0
end SunShort

/- A proper block system forces a periodic intersection on the support. -/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

set_option maxHeartbeats 900000 in
lemma joint_nonperiodic (hg : g ∈ G) (hh : h ∈ G) (hc : g.IsCycle) (hc' : h.IsCycle)
    (ha : a ∈ g.support) (ha' : a ∈ h.support)
    (he : g.support.card = h.support.card)
    (hs : ∀ d : ℕ, 0 < d → d < g.support.card →
      (∀ x ∈ h.support, (g^d) x ∈ h.support) → False) :
    let W := ((g.support : Set A) ∪ (h.support : Set A))ᶜ
    IsPreprimitive (fixingSubgroup G W) (ofFixingSubgroup G W) := by
  intro W
  let U := ofFixingSubgroup G W
  let H := fixingSubgroup G W
  have hW (x : U) : x.val ∈ g.support ∨ x.val ∈ h.support :=
    Classical.byContradiction fun hx => x.prop hx
  let z : U := ⟨a,fun hn => hn (Or.inl ha)⟩
  have hw : ∀ y ∈ W, y ∉ g.support := fun _ hy h => hy (Or.inl h)
  have hw' : ∀ y ∈ W, y ∉ h.support := fun _ hy h => hy (Or.inr h)
  have ht : IsPretransitive H U := by
    rw [isPretransitive_iff_base z]
    intro x
    rcases hW x with hx|hx
    · obtain ⟨k,_,hk⟩ := (on_support hc).exists_pow_eq ha hx
      exact ⟨⟨_,power_mem hg hw k⟩,Subtype.ext hk⟩
    · obtain ⟨k,_,hk⟩ := (on_support hc').exists_pow_eq ha' hx
      exact ⟨⟨_,power_mem hh hw' k⟩,Subtype.ext hk⟩
  apply IsPreprimitive.of_isTrivialBlock_base z
  intro B hz hb
  have haB : a ∈ Subtype.val '' B := ⟨z,hz,rfl⟩
  by_cases hfull : B = Set.univ
  · exact Or.inr hfull
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  have hne : ¬ g.support ⊆ h.support := by
    intro hsub
    have hgh := Finset.eq_of_subset_of_card_le hsub he.ge
    exact hs 1 (by decide) h2 (by rw [← hgh]; exact fun x hx => (in_support_pow _ _ _).mpr hx)
  have hne' : ¬ h.support ⊆ g.support :=
    fun hsub => hne (Finset.eq_of_subset_of_card_le hsub he.le).symm.subset
  obtain ⟨u,hu,hu'⟩ := Finset.not_subset.mp hne
  obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hne'
  have cover (D : Set U) (hd : IsBlock H D) (hd' : D ≠ Set.univ) (x : A)
      (hxs : x ∈ g.support) (hxt : x ∈ h.support) (hxd : x ∈ Subtype.val '' D) :
      Subtype.val '' D ⊆ (g.support : Set A) ∩ (h.support : Set A) := by
    have huD : ¬ ((g.support : Set A) ∪ (h.support : Set A)) ⊆ Subtype.val '' D := by
      intro h
      apply hd'
      apply Set.eq_univ_of_forall
      intro y
      obtain ⟨t,ht,he⟩ := h (hW y)
      exact (show t = y from Subtype.ext he) ▸ ht
    intro y hy
    constructor
    · by_contra hy'
      have h1 := spread hc hxs hxd (projected hg hw hd) hy hy'
      have h2 := spread hc' hxt hxd (projected hh hw' hd) (h1 hu) hu'
      exact huD (Set.union_subset h1 h2)
    · by_contra hy'
      have h2 := spread hc' hxt hxd (projected hh hw' hd) hy hy'
      have h1 := spread hc hxs hxd (projected hg hw hd) (h2 hv) hv'
      exact huD (Set.union_subset h1 h2)
  left
  have hy (y : U) (hy : y ∈ B) : y = z := by
    by_contra hy'
    have hys := (cover B hb hfull a ha ha' haB (Set.mem_image_of_mem _ hy)).1
    obtain ⟨d,hd,heq⟩ := (on_support hc).exists_pow_eq ha hys
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by
      intro h0
      rw [h0,pow_zero,one_apply] at heq
      exact hy' (Subtype.ext heq.symm))
    let r : H := ⟨_,power_mem hg hw d⟩
    have hfix : r • B = B := hb.smul_eq_of_mem hz
      ((show r • z = y from Subtype.ext heq).symm ▸ hy)
    apply hs d hd0 hd
    intro x hx
    by_cases hxs : x ∈ g.support
    · obtain ⟨k,_,hk⟩ := (on_support hc).exists_pow_eq ha hxs
      let t : H := ⟨_,power_mem hg hw k⟩
      have hxD : x ∈ Subtype.val '' (t • B) := ⟨t • z,Set.smul_mem_smul_set hz,hk⟩
      have htop : t • B ≠ Set.univ := by
        intro hu
        apply hfull
        simpa using congrArg (fun C : Set U => t⁻¹ • C) hu
      have hxD' : (g^d) x ∈ Subtype.val '' (t • B) := by
        have hrz : r • z ∈ B := hfix ▸ (show r • z ∈ r • B from Set.smul_mem_smul_set hz)
        refine ⟨t • (r • z),Set.smul_mem_smul_set hrz,?_⟩
        change (g^k) ((g^d) a) = (g^d) x
        rw [← hk,← mul_apply,← mul_apply,← pow_add,← pow_add,add_comm]
      exact (cover (t • B) (hb.translate t) htop x hxs hx hxD hxD').2
    · rwa [pow_apply_eq_self_of_apply_eq_self (notMem_support.mp hxs)]
  exact fun x hx y hy' => (hy x hx).trans (hy y hy').symm
end SunShort

/- From a pair of intersecting cycles to multiple transitivity. -/
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma more (hG : IsPreprimitive G A) (hg : g ∈ G) (hh : h ∈ G)
    (hc : g.IsCycle) (hc' : h.IsCycle) (ha : a ∈ g.support) (ha' : a ∈ h.support)
    (he : g.support.card = h.support.card)
    (hs : ∀ d : ℕ, 0 < d → d < g.support.card →
      (∀ x ∈ h.support, (g^d) x ∈ h.support) → False)
    {t : ℕ} (ht : 2 ≤ t)
    (hbound : t + (g.support ∪ h.support).card ≤ Nat.card A + 1) :
    IsMultiplyPretransitive G A t := by
  let S := (g.support : Set A) ∪ (h.support : Set A)
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  have hub : g.support.card ≤ (g.support ∪ h.support).card :=
    card_le_card subset_union_left
  have hcard : S.ncard = (g.support ∪ h.support).card := by
    unfold S
    rw [← Finset.coe_union,Set.ncard_coe_finset]
  have hv := Set.ncard_add_ncard_compl S
  let k := Sᶜ.ncard - 1
  have hk : Sᶜ.ncard = k+1 := by unfold k; omega
  have hm : IsMultiplyPretransitive G A (k+2) := by
    have := hG.isMultiplyPreprimitive hk (by omega)
      (joint_nonperiodic hg hh hc hc' ha ha' he hs)
    exact IsMultiplyPreprimitive.isMultiplyPretransitive ..
  exact isMultiplyPretransitive_of_le (n := k+2) (by omega) (by omega)

/- Every primitive permutation group containing a cycle shorter than
half the degree contains the alternating group. -/
set_option maxHeartbeats 600000 in
lemma half (hG : IsPreprimitive G A) (hg : g ∈ G) (hc : g.IsCycle)
    (hs : 2*g.support.card < Nat.card A) : alternatingGroup A ≤ G := by
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < g.support.card by omega)
  obtain ⟨w,hwa,hw,hvan⟩ := weights hc ha
  have hS := hvan g.support 1 (by decide) h2 (fun x hx => (in_support_pow g 1 x).mpr hx)
  have step (k : ℕ) (hk : 2 ≤ k) (hlt : k ≤ g.support.card) :
      IsMultiplyPretransitive G A k := by
    induction k, hk using Nat.le_induction with
    | base => exact twice hG hg hc (by omega)
    | succ k hk ih =>
      have hi := ih (by omega)
      obtain ⟨F,hF,hcF,hwF⟩ := subset_sum ha hwa hS (k-1) (by omega) (by omega)
      have hu : IsMultiplyPretransitive G A (F.card+1) := by
        rw [show F.card+1 = k by omega]
        exact hi
      obtain ⟨h,hh,hcy,hF',he,hne⟩ := hit hg hc (by omega) w hw F hF hwF
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by omega)
      apply more hG hg hh hc hcy (hF hx) (hF' hx) he _ (by omega)
      · have hi' := card_le_card (show F ⊆ g.support ∩ h.support from subset_inter hF hF')
        have := card_union_add_card_inter g.support h.support
        omega
      · exact fun d hd hd' hp => hne (hvan h.support d hd hd' hp)
  exact alternating hG hg hc (by omega) (step _ h2 le_rfl)
end SunShort

/- Cardinal constraints imposed by the orbits of a subgroup. -/
namespace SunPartitions
open MulAction
open scoped Pointwise
variable {G A : Type} [Group G] [MulAction G A] [Finite A]

lemma count {p : ℕ} (s : Set A)
    (hinv : ∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, (orbit G i).ncard = p) : p ∣ s.ncard := by
  classical
  induction s using WellFounded.induction (measure (fun t : Set A => t.ncard)).wf with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    have hsub : orbit G a ⊆ s := by
      rintro _ ⟨σ,rfl⟩
      exact (hinv σ a).mpr ha
    have hlt : s \ orbit G a ⊂ s :=
      ⟨Set.sdiff_subset,fun h => (h ha).2 (mem_orbit_self _)⟩
    rw [← Set.ncard_sdiff_add_ncard_of_subset hsub, hc a ha]
    apply dvd_add _ (dvd_refl _)
    apply ih _ (Set.ncard_lt_ncard hlt) _ (fun i hi => hc i hi.1)
    intro σ i
    have h : σ • i ∈ orbit G a ↔ i ∈ orbit G a := by
      rw [← orbit_eq_iff, orbit_smul,orbit_eq_iff]
    rw [Set.mem_sdiff,Set.mem_sdiff,hinv,h]

omit [Finite A] in
lemma orbit_dvd {B : Set A} (hB : IsBlock G B) {a : A} (ha : a ∈ B) :
    (orbit G B).ncard ∣ (orbit G a).ncard := by
  rw [← index_stabilizer, ← index_stabilizer]
  exact Subgroup.index_dvd_of_le (hB.stabilizer_le ha)

omit [Finite A] in
lemma stable {B : Set A} (h : (orbit G B).ncard = 1) (σ : G) (i : A) :
    σ • i ∈ B ↔ i ∈ B := by
  obtain ⟨b,hb⟩ := Set.ncard_eq_one.mp h
  have hall (C : Set A) (hc : C ∈ orbit G B) : C = b := Set.mem_singleton_iff.mp (hb ▸ hc)
  have ht : σ • B = B :=
    (hall _ (mem_orbit B σ)).trans (hall _ (mem_orbit_self _)).symm
  have hiff : σ • i ∈ σ • B ↔ i ∈ B := Set.smul_mem_smul_set_iff
  rwa [ht] at hiff

lemma large_block {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {a : A}
    (ha : (orbit G a).ncard = p-2)
    (hc : ∀ i ∉ orbit G a, (orbit G i).ncard = 1 ∨ (orbit G i).ncard = p)
    {B : Set A} (hB : IsBlock G B) (h : a ∈ B) (hb : p-2 < B.ncard) :
    (orbit G B).ncard = 1 := by
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp (show ¬B ⊆ orbit G a from
    fun he => hb.not_ge ((Set.ncard_le_ncard he).trans ha.le))
  have hd := orbit_dvd hB hi
  have hd' := orbit_dvd hB h
  rw [ha] at hd'
  rcases hc i hi' with h1|h1
  · rw [h1] at hd; exact Nat.eq_one_of_dvd_one hd
  · rw [h1] at hd
    exact ((Nat.dvd_prime hp).mp hd).resolve_right
      (fun he => Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (he ▸ hd'))
end SunPartitions

/- Congruences for blocks arising from one short orbit and regular orbits of prime size. -/
namespace SunPartitions
open MulAction
open scoped Pointwise
variable {G A : Type} [Group G] [MulAction G A] [Finite A]

lemma main_orbit {p : ℕ} {a : A} (hp : 2 < p) (ha : (orbit G a).ncard = p-2)
    {B : Set A} (h : a ∈ B) (hs : (orbit G B).ncard = 1)
    (hc : ∀ i ∈ B, i ∉ orbit G a → (orbit G i).ncard = p) :
    p ∣ B.ncard+2 := by
  have hsub : orbit G a ⊆ B := by
    rintro _ ⟨σ,rfl⟩
    exact (stable hs σ _).mpr h
  have hd : p ∣ (B \ orbit G a).ncard := by
    apply count (G := G) _ _ (fun i hi => hc i hi.1 hi.2)
    intro σ i
    rw [Set.mem_sdiff,Set.mem_sdiff,stable hs,← orbit_eq_iff,orbit_smul,orbit_eq_iff]
  rw [← Set.ncard_sdiff_add_ncard_of_subset hsub,ha,add_assoc,Nat.sub_add_cancel hp.le]
  exact dvd_add hd (dvd_refl _)

lemma translate_to [ht : IsPretransitive G A] {B : Set A} (hB : IsBlock G B) (h : 1 < B.ncard)
    (a : A) : ∃ C : Set A, IsBlock G C ∧ a ∈ C ∧ C.ncard = B.ncard := by
  obtain ⟨b,hb⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < B.ncard)
  obtain ⟨σ,hσ⟩ := ht.exists_smul_eq b a
  exact ⟨σ • B, hB.translate σ, ⟨b,hb,hσ⟩,Set.ncard_smul_set _ _⟩

end SunPartitions

open SunOddBase
namespace SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hp : P.IsMaximal]
  {x y : R} {m n : ℕ}

omit hp in
lemma exact_eq (h : (x ∈ P^m ∧ x ∉ P^(m+1))) : (multiplicity P (Ideal.span {x})) = m := by
  apply multiplicity_eq_of_dvd_of_not_dvd
  · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact h.1
  · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact h.2

lemma exact_ord (P : Ideal R) [hP : P.IsMaximal] (hx : x ≠ 0) : (x ∈ P^((multiplicity P (Ideal.span {x}))) ∧ x ∉ P^(((multiplicity P (Ideal.span {x})))+1)) := by
  classical
  have h : ∃ n : ℕ, x ∉ P^n := by
    by_contra! he
    have ht : x ∈ ⨅ n : ℕ, P^n := Ideal.mem_iInf.mpr he
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hP.isPrime.ne_top,Ideal.mem_bot] at ht
    exact hx ht
  have h1 := Nat.find_spec h
  have h2 : Nat.find h ≠ 0 := fun hh => h1 (by simp [hh])
  have he : (x ∈ P^(Nat.find h - 1) ∧ x ∉ P^((Nat.find h - 1)+1)) := by
    refine ⟨by_contradiction (Nat.find_min h (by omega)),?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]
  rwa [(exact_eq he)]

omit hp in
lemma exact_unique (h : (x ∈ P^m ∧ x ∉ P^(m+1))) (g : (x ∈ P^n ∧ x ∉ P^(n+1))) : m = n := (exact_eq h).symm.trans (exact_eq g)

omit hp in
lemma exact_emul (h : (x ∈ P^m ∧ x ∉ P^(m+1))) : emultiplicity P (Ideal.span {x}) = ↑m := by
  rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem]
  exact h

lemma exact_mul (h : (x ∈ P^m ∧ x ∉ P^(m+1))) (g : (y ∈ P^n ∧ y ∉ P^(n+1))) (h0 : P ≠ ⊥) : ((x*y) ∈ P^(m+n) ∧ (x*y) ∉ P^((m+n)+1)) := by
  have ht : emultiplicity P (Ideal.span {x*y}) = ↑(m+n) := by
    rw [← Ideal.span_singleton_mul_span_singleton,emultiplicity_mul (Ideal.prime_of_isPrime h0 hp.isPrime),
      (exact_emul h),(exact_emul g),Nat.cast_add]
  rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem] at ht
  exact ht

omit [IsDedekindDomain R] hp in
lemma unit (hx : x ∉ P) : (x ∈ P^0 ∧ x ∉ P^(0+1)) := ⟨by simp,by simpa using hx⟩

lemma exact_pow (h : (x ∈ P^m ∧ x ∉ P^(m+1))) (h0 : P ≠ ⊥) (k : ℕ) : ((x^k) ∈ P^(k*m) ∧ (x^k) ∉ P^((k*m)+1)) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact unit (fun h => hp.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (exact_mul ih) h h0

omit [IsDedekindDomain R] hp in
lemma exact_pos (h : (x ∈ P^m ∧ x ∉ P^(m+1))) : 0 < m ↔ x ∈ P := by
  constructor
  · exact fun he => Ideal.pow_le_self he.ne' h.1
  · intro he
    by_contra! hn
    exact h.2 (by simpa [show m = 0 by omega] using he)

omit [IsDedekindDomain R] hp in
lemma exact_nz (h : (x ∈ P^m ∧ x ∉ P^(m+1))) : x ≠ 0 := by
  rintro rfl
  exact h.2 (Ideal.zero_mem _)

omit [IsDedekindDomain R] hp in
lemma exact_lower (h : (x ∈ P^m ∧ x ∉ P^(m+1))) (hn : n ≤ m) : x ∈ P^n := Ideal.pow_le_pow_right hn h.1

omit [IsDedekindDomain R] hp in
lemma exact_add_hi (h : (x ∈ P^m ∧ x ∉ P^(m+1))) (hy : y ∈ P^(m+1)) : ((x+y) ∈ P^m ∧ (x+y) ∉ P^(m+1)) := by
  refine ⟨(P^m).add_mem h.1 (Ideal.pow_le_pow_right (by omega : m ≤ m+1) hy),fun he => h.2 ?_⟩
  simpa using (P^(m+1)).sub_mem he hy

lemma exact_div (h : ((x*y) ∈ P^n ∧ (x*y) ∉ P^(n+1))) (g : (x ∈ P^m ∧ x ∉ P^(m+1))) (h0 : P ≠ ⊥) :
    m ≤ n ∧ (y ∈ P^(n-m) ∧ y ∉ P^((n-m)+1)) := by
  have hy := exact_ord P (right_ne_zero_of_mul (exact_nz h))
  rw [(exact_unique h) ((exact_mul g) hy h0),Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _,hy⟩
end SunNewton

namespace SunNewton
variable {p a M k i : ℕ}

lemma double_choose (hM : 2 ≤ M) (hk : 2 ≤ k) :
    M.choose k * (k*(k-1)) = M*(M-1)*(M-2).choose (k-2) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hM
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hk
  rw [hu,hv,add_comm 2 u,add_comm 2 v,Nat.add_sub_cancel,Nat.add_sub_cancel]
  rw [show v+2-1 = v+1 by omega,show u+2-1 = u+1 by omega]
  rw [← mul_assoc, ← Nat.add_one_mul_choose_eq (u+1) (v+1),mul_assoc,
    ← Nat.add_one_mul_choose_eq, mul_assoc]

lemma choose_prev (hp : p.Prime) (hd : p^i ∣ M) (hk : k < p^i) (hm : 0 < M) :
    ¬ p ∣ (M-1).choose k := by
  induction k with
  | zero => simpa using hp.not_dvd_one
  | succ k ih =>
    have hv : p ∣ M.choose (k+1) := by
      have h1 : p^i ∣ M.choose (k+1) * (k+1) := by
        have hh := Nat.add_one_mul_choose_eq (M-1) k
        rw [Nat.sub_add_cancel hm] at hh
        rw [← hh]
        exact dvd_mul_of_dvd_left hd _
      by_contra hn
      have hcop := (hp.coprime_iff_not_dvd.mpr hn).pow_left i
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk (hcop.dvd_of_dvd_mul_left h1)
    have h2 := Nat.choose_succ_succ (M-1) k
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one,Nat.sub_add_cancel hm] at h2
    rw [h2] at hv
    exact fun h => ih (by omega) ((Nat.dvd_add_left h).mp hv)

lemma choose_power (hp : p.Prime) (hd : p^i ∣ M) (hm : 0 < M) :
    (M.choose (p^i)).factorization p + i = M.factorization p := by
  have ht : 0 < p^i := pow_pos hp.pos _
  have he := Nat.add_one_mul_choose_eq (M-1) (p^i-1)
  rw [Nat.sub_add_cancel hm,Nat.sub_add_cancel ht] at he
  have h1 := choose_prev hp hd (by omega : p^i-1 < p^i) hm
  have h2 := Nat.le_of_dvd hm hd
  have h3 := congrArg (fun z : ℕ => z.factorization p) he

  rw [Nat.factorization_mul hm.ne' (Nat.choose_pos (by omega)).ne',
    Nat.factorization_mul (Nat.choose_pos h2).ne' ht.ne', Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_pow, Finsupp.smul_apply,
    hp.factorization_self, smul_eq_mul, mul_one,add_zero] at h3
  exact h3.symm

lemma choose_node (hp : p.Prime) (hi : 1 ≤ i) (hM : 2 ≤ M)
    (hd : p^i ∣ M ∨ p^i ∣ M-1) :
    (M.choose (p^i)).factorization p + i = (M*(M-1)).factorization p := by
  have ht := pow_dvd_pow p hi
  rw [pow_one] at ht
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
  rcases hd with h|h
  · have hn : ¬p ∣ M-1 := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub (ht.trans h) hh)
    rw [Nat.factorization_eq_zero_of_not_dvd hn,add_zero]
    exact choose_power hp h (by omega)
  · have hn : ¬p ∣ M := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub hh (ht.trans h))
    have hlt := Nat.le_of_dvd (by omega : 0 < M-1) h
    have hn' : ¬p ∣ M-p^i := fun hh => hn (by
      simpa [Nat.sub_add_cancel (by omega : p^i ≤ M)] using dvd_add hh ht)
    have he := Nat.choose_mul_succ_eq (M-1) (p^i)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at he
    have hf := congrArg (fun z : ℕ => z.factorization p) he

    rw [Nat.factorization_mul (Nat.choose_pos hlt).ne' (by omega),
      Nat.factorization_mul (Nat.choose_pos (by omega)).ne' (by omega),Finsupp.add_apply,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,
      Nat.factorization_eq_zero_of_not_dvd hn',add_zero,add_zero] at hf
    rw [Nat.factorization_eq_zero_of_not_dvd hn,zero_add,← hf]
    exact choose_power hp h (by omega)
end SunNewton

namespace SunNewton
variable {p a M i k : ℕ}

lemma split_pow (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) :
    p^i ∣ M ∨ p^i ∣ M-1 := by
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hi
  by_cases h : p ∣ M
  · have hn : ¬p ∣ M-1 := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub h hh)
    rw [Nat.factorization_eq_zero_of_not_dvd hn,add_zero] at hi
    exact Or.inl ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hi)
  · rw [Nat.factorization_eq_zero_of_not_dvd h,zero_add] at hi
    exact Or.inr ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hi)

lemma split_bound (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) : p^i ≤ M := by
  rcases split_pow hp hM hi with h|h
  · exact Nat.le_of_dvd (by omega) h
  · exact (Nat.le_of_dvd (by omega) h).trans (by omega)

lemma choose_lower (_hp : p.Prime) (hk : 2 ≤ k) (hk' : k ≤ M) :
    (M*(M-1)).factorization p ≤ (M.choose k).factorization p + (k*(k-1)).factorization p := by
  have hv := congrArg (fun z : ℕ => z.factorization p) (double_choose (by omega : 2 ≤ M) hk)
  rw [Nat.factorization_mul (Nat.choose_pos hk').ne' (Nat.mul_pos (by omega) (by omega)).ne',
    Nat.factorization_mul (Nat.mul_pos (by omega) (by omega)).ne' (Nat.choose_pos (by omega)).ne',
    Finsupp.add_apply,Finsupp.add_apply] at hv
  omega

lemma node_pos (hp : 2 < p) (i : ℕ) : 2 ≤ (if i = 0 then 2 else p^i) := by
  split
  · exact le_rfl
  · exact (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)

lemma node_le (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) : (if i = 0 then 2 else p^i) ≤ M := by
  split
  · exact hM
  · exact split_bound hp hM hi

lemma node_eq (hp : p.Prime) (hp2 : 2 < p) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) :
    (M.choose ((if i = 0 then 2 else p^i))).factorization p + i = (M*(M-1)).factorization p := by
  by_cases h : i = 0
  · subst i
    have he := double_choose hM (show 2 ≤ 2 from le_rfl)
    have he' : M.choose 2 * 2 = M*(M-1) := by simpa using he
    have hv := congrArg (fun z : ℕ => z.factorization p) he'
    rw [Nat.factorization_mul (Nat.choose_pos hM).ne' (by decide),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hp2)] at hv
    exact hv
  rw [if_neg h]
  exact choose_node hp (by omega) hM (split_pow hp hM hi)

lemma dominates (hp : p.Prime) (hk : 2 ≤ k) (hk' : k ≤ M) :
    ∃ i ≤ (M*(M-1)).factorization p, (if i = 0 then 2 else p^i) ≤ k ∧
      (M*(M-1)).factorization p - i ≤ (M.choose k).factorization p := by
  have := choose_lower hp hk hk'
  let i := (M*(M-1)).factorization p - (M.choose k).factorization p
  refine ⟨i, Nat.sub_le _ _,?_,by unfold i; omega⟩
  split
  · exact hk
  · exact split_bound hp hk (by unfold i; omega)
end SunNewton

namespace SunNewton
open NumberField IsDedekindDomain
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

omit [NumberField L] hp in
lemma under_nat (P : Ideal (𝓞 L)) [P.LiesOver (Ideal.span {(p : ℤ)})] {n : ℕ} :
    (n : 𝓞 L) ∈ P ↔ p ∣ n := by
  have h := Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (n : ℤ)
  rw [Ideal.mem_span_singleton, map_natCast] at h
  exact h.symm.trans (by exact_mod_cast Iff.rfl)

lemma ram_exact (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ((p : 𝓞 L) ∈ P^(P.ramificationIdx ℤ) ∧ (p : 𝓞 L) ∉ P^((P.ramificationIdx ℤ)+1)) := by
  have he := exact_ord P (show (p : 𝓞 L) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  let J := Ideal.span {(p : ℤ)}
  have hJ : J ≠ ⊥ := by simpa [J] using hp.out.ne_zero
  have hmap : J.map (algebraMap ℤ (𝓞 L)) = Ideal.span {(p : 𝓞 L)} := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx J P hJ]
  rwa [Ideal.ramificationIdx'_spec (n := (multiplicity P (Ideal.span {(p : 𝓞 L)})))
    (by rw [hmap,Ideal.span_singleton_le_iff_mem];exact he.1)
    (by rw [hmap,Ideal.span_singleton_le_iff_mem];exact he.2)]

lemma over_ne (p : ℕ) [h : Fact p.Prime] (P : Ideal (𝓞 L))
    [P.LiesOver (Ideal.span {(p : ℤ)})] : P ≠ ⊥ := by
  have hh := (under_nat (p := p) P).mpr (dvd_refl p)
  intro he
  rw [he,Ideal.mem_bot] at hh
  exact h.out.ne_zero (by exact_mod_cast hh)

lemma nat_exact (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})]
    {n : ℕ} (hn : n ≠ 0) :
    ((n : 𝓞 L) ∈ P^(n.factorization p * P.ramificationIdx ℤ) ∧ (n : 𝓞 L) ∉ P^((n.factorization p * P.ramificationIdx ℤ)+1)) := by
  let m := n / p^(n.factorization p)
  have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp.out hn
  have he : p^(n.factorization p) * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have h := (exact_mul ((exact_pow (ram_exact (p := p) P)) (over_ne p P) (n.factorization p)))
    (unit (mt (under_nat (p := p) P).mp hm)) (over_ne p P)
  rwa [← Nat.cast_pow,← Nat.cast_mul,he,add_zero] at h

omit hP in
lemma exact_smul (σ : P.inertia Gal(L/ℚ)) {x : 𝓞 L} {m : ℕ} (hx : (x ∈ P^m ∧ x ∉ P^(m+1))) :
    ((σ.val • x) ∈ P^m ∧ (σ.val • x) ∉ P^(m+1)) := by
  refine ⟨SunLift.preserves σ _ hx.1,fun h => hx.2 ?_⟩
  simpa using SunLift.preserves σ⁻¹ _ h

end SunNewton

namespace SunNewton
variable {p a e d i j w : ℕ}

lemma node_step (hp : 2 < p) (i : ℕ) : (if (i+1) = 0 then 2 else p^(i+1)) = (if i = 0 then 2 else p^i) + (if i = 0 then p-2 else p^i*(p-1)) := by
  simp only [Nat.succ_ne_zero,if_false,pow_succ]
  split
  · subst i
    simp only [pow_zero,one_mul]
    omega
  · rw [Nat.mul_sub,mul_one,Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (by omega))]

lemma width_mono (hp : 2 < p) (h : i ≤ j) : (if i = 0 then p-2 else p^i*(p-1)) ≤ (if j = 0 then p-2 else p^j*(p-1)) := by
  split
  · split
    · exact le_rfl
    · exact (show p-2 ≤ p-1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · rw [if_neg (by omega : j ≠ 0)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

lemma weight_step (hp : 2 < p) (hi : i < a) :
    ((a-(i+1))*e + (if (i+1) = 0 then 2 else p^(i+1))*d) + e = ((a-i)*e + (if i = 0 then 2 else p^i)*d) + (if i = 0 then p-2 else p^i*(p-1))*d := by
  rw [node_step hp,add_mul,show a-i = a-(i+1)+1 by omega, add_mul,one_mul]
  omega

lemma two_low (hp : 2 < p) (hi : (i ≤ a ∧ ∀ u ≤ a, ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) (hj : (j ≤ a ∧ ∀ u ≤ a, ((a-j)*e + (if j = 0 then 2 else p^j)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) (hij : i < j) :
    (if i = 0 then p-2 else p^i*(p-1))*d = e := by
  have h₁ := hi.2 (i+1) (by have := hj.1; omega)
  have h₂ := hj.2 (j-1) (by have := hj.1; omega)
  have h₃ := weight_step (e := e) (d := d) hp (show i < a by have := hj.1; omega)
  have h₄ := weight_step (e := e) (d := d) hp (show j-1 < a by have := hj.1; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h₄
  have h₅ := Nat.mul_le_mul_right d (width_mono hp (by omega : i ≤ j-1))
  omega

lemma low_exists (p a e d : ℕ) : ∃ i, (i ≤ a ∧ ∀ u ≤ a, ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d)) := by
  obtain ⟨i,hi,h⟩ := Finset.exists_min_image (Finset.range (a+1)) (fun i => ((a-i)*e + (if i = 0 then 2 else p^i)*d))
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),
    fun j hj => h j (Finset.mem_range.mpr (by omega))⟩

lemma two_slopes (hp : 2 < p) (hi : (i ≤ a ∧ ∀ u ≤ a, ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) (hj : (j ≤ a ∧ ∀ u ≤ a, ((a-j)*e + (if j = 0 then 2 else p^j)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) (h : i ≠ j) :
    ∃ t < a, (if t = 0 then p-2 else p^t*(p-1))*d = e := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨i,lt_of_lt_of_le h hj.1,two_low hp hi hj h⟩
  · exact ⟨j,lt_of_lt_of_le h hi.1,two_low hp hj hi h⟩

lemma first_low (hp : 2 < p) (h : e ≤ (p-2)*d) : (0 ≤ a ∧ ∀ u ≤ a, ((a-0)*e + (if 0 = 0 then 2 else p^0)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d)) := by
  refine ⟨Nat.zero_le _,?_⟩
  intro j hj
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have he := weight_step (e := e) (d := d) hp (show j < a by omega)
    have hm := Nat.mul_le_mul_right d (width_mono hp (Nat.zero_le j))
    rw [show (if 0 = 0 then p-2 else p^0*(p-1)) = p-2 from rfl] at hm
    exact (ih (by omega)).trans (by omega)

lemma low_derivative (hp : 2 < p) (ha : 1 ≤ a) (he : 0 < e)
    (hw : (p-2)*w < e) (hi : (i ≤ a ∧ ∀ u ≤ a, ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d)))
    (ht : ((a-i)*e + (if i = 0 then 2 else p^i)*d) = a*e+w+d) :
    (p-1)*d = e+w := by
  have h1 := hi.2 1 ha
  have hu : ((a-1)*e + (if 1 = 0 then 2 else p^1)*d) + e = a*e + p*d := by
    rw [show (if 1 = 0 then 2 else p^1) = p by simp,add_right_comm,← Nat.succ_mul,Nat.succ_eq_add_one,
      Nat.sub_add_cancel ha]
  have hd : e+w ≤ (p-1)*d := by rw [Nat.sub_mul,one_mul]; omega
  have hdp : w < d := by
    by_contra! h
    have hn := Nat.mul_le_mul_left (p-1) h
    rw [Nat.sub_mul,one_mul] at hd
    simp only [Nat.sub_mul,one_mul] at hn
    rw [Nat.sub_mul,two_mul] at hw
    omega
  rcases i with _|i
  · rw [show (if 0 = 0 then 2 else p^0) = 2 from rfl,Nat.sub_zero,two_mul] at ht
    omega
  rcases i with _|i
  · change ((a-1)*e + (if 1 = 0 then 2 else p^1)*d) = a*e+w+d at ht
    rw [Nat.sub_mul,one_mul]
    omega
  have hv := hi.2 (i+1) (by have := hi.1; omega)
  have hs := weight_step (e := e) (d := d) hp (show i+1 < a from hi.1)
  have hh : p^(i+1) ≥ 2 := (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)
  rw [if_neg (by omega : i+1 ≠ 0),if_neg (by omega : i+1 ≠ 0), mul_assoc (p^(i+1))] at hs
  rw [if_neg (by omega : i+1 ≠ 0)] at hv
  have hm := Nat.mul_le_mul hh hd
  omega
end SunNewton

namespace SunNewton
open NumberField Finset
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x t : 𝓞 L} {M a d e i k : ℕ}

lemma term_le (_hp2 : 2 < p) (ha : (M*(M-1)).factorization p = a)
    (hd : 0 < d) (hi : (i ≤ a ∧ ∀ u ≤ a, ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) (hk : 2 ≤ k) (hk' : k ≤ M) :
    ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ (M.choose k).factorization p * e + k*d ∧
    ((M.choose k).factorization p * e + k*d = ((a-i)*e + (if i = 0 then 2 else p^i)*d) →
      ∃ j, (j ≤ a ∧ ∀ u ≤ a, ((a-j)*e + (if j = 0 then 2 else p^j)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d)) ∧ k = (if j = 0 then 2 else p^j)) := by
  obtain ⟨j,hj,hjk,hv⟩ := dominates hp.out hk hk'
  rw [ha] at hj hv
  have hle := hi.2 j hj
  have hm := Nat.mul_le_mul_right e hv
  have hm' := Nat.mul_le_mul_right d hjk
  have ht : ((a-j)*e + (if j = 0 then 2 else p^j)*d) ≤ (M.choose k).factorization p * e + k*d :=
    Nat.add_le_add hm hm'
  refine ⟨hle.trans ht,fun he => ⟨j,⟨hj,fun r hr => ht.trans (he.symm ▸ hi.2 r hr)⟩,?_⟩⟩
  apply le_antisymm _ hjk
  by_contra! hn
  have hlt := Nat.mul_lt_mul_of_pos_right hn hd
  omega

lemma term_exact (hx : x ∉ P) (ht : (t ∈ P^d ∧ t ∉ P^(d+1))) (hk : k ≤ M) :
    ((t^k*x^(M-k)*(M.choose k : 𝓞 L)) ∈ P^((M.choose k).factorization p * P.ramificationIdx ℤ + k*d) ∧ (t^k*x^(M-k)*(M.choose k : 𝓞 L)) ∉ P^(((M.choose k).factorization p * P.ramificationIdx ℤ + k*d)+1)) := by
  have h0 := over_ne p P
  have h := (exact_mul ((exact_mul ((exact_pow ht) h0 k)) ((exact_pow (unit hx)) h0 (M-k)) h0))
    (nat_exact (p := p) P (Nat.choose_pos hk).ne') h0
  rwa [mul_zero,add_zero,add_comm] at h

lemma taylor {R : Type} [CommRing R] (x t : R) {M : ℕ} (hM : 2 ≤ M) :
    (∑ k ∈ Icc 2 M, t^k*x^(M-k)*(M.choose k : R)) =
      (x+t)^M - x^M - M*x^(M-1)*t := by
  let f := fun k => t^k*x^(M-k)*(M.choose k : R)
  have h : range (M+1) = insert 0 (insert 1 (Icc 2 M)) := by
    ext k
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [add_comm x t,add_pow,h,sum_insert (by simp),sum_insert (by simp)]
  simp only [pow_zero,pow_one,one_mul, Nat.sub_zero,Nat.choose_zero_right,Nat.choose_one_right,
    Nat.cast_one,mul_one]
  ring

set_option maxHeartbeats 600000 in
lemma minimum_terms (hp2 : 2 < p) (hM : 2 ≤ M) (hx : x ∉ P)
    (ha : (M*(M-1)).factorization p = a) (he : P.ramificationIdx ℤ = e)
    (ht : (t ∈ P^d ∧ t ∉ P^(d+1))) (hd : 0 < d) (hi : (i ≤ a ∧ ∀ u ≤ a, ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) :
    let S := (x+t)^M - x^M - M*x^(M-1)*t
    S ∈ P^(((a-i)*e + (if i = 0 then 2 else p^i)*d)) ∧
      ((S ∈ P^(((a-i)*e + (if i = 0 then 2 else p^i)*d)) ∧ S ∉ P^((((a-i)*e + (if i = 0 then 2 else p^i)*d))+1)) ∨ ∃ r < a, (if r = 0 then p-2 else p^r*(p-1))*d = e) := by
  intro S
  let f := fun k => t^k*x^(M-k)*(M.choose k : 𝓞 L)
  have hf (k : ℕ) (hk : k ∈ Icc 2 M) : ((f k) ∈ P^((M.choose k).factorization p * e + k*d) ∧ (f k) ∉ P^(((M.choose k).factorization p * e + k*d)+1)) :=
    he ▸ term_exact (p := p) hx ht (mem_Icc.mp hk).2
  have hS : S = ∑ k ∈ Icc 2 M, f k := (taylor x t hM).symm
  rw [hS]
  refine ⟨Ideal.sum_mem _ fun k hk => (exact_lower (hf k hk))
    (term_le hp2 ha hd hi (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).1,?_⟩
  by_cases hc : ∃ r < a, (if r = 0 then p-2 else p^r*(p-1))*d = e
  · exact Or.inr hc
  left
  have hi' : i ≤ (M*(M-1)).factorization p := ha.symm ▸ hi.1
  have hmem := mem_Icc.mpr ⟨node_pos hp2 i,node_le hp.out hM hi'⟩
  have heq := node_eq hp.out hp2 hM hi'
  rw [ha] at heq
  have ht' : ((f ((if i = 0 then 2 else p^i))) ∈ P^(((a-i)*e + (if i = 0 then 2 else p^i)*d)) ∧ (f ((if i = 0 then 2 else p^i))) ∉ P^((((a-i)*e + (if i = 0 then 2 else p^i)*d))+1)) := by
    rw [show a-i = (M.choose ((if i = 0 then 2 else p^i))).factorization p by omega]
    exact hf _ hmem
  rw [← add_sum_erase _ f hmem]
  apply (exact_add_hi ht')
  apply Ideal.sum_mem
  intro k hk
  obtain ⟨hne,hk'⟩ := mem_erase.mp hk
  obtain ⟨hle,hmin⟩ := term_le hp2 ha hd hi (mem_Icc.mp hk').1 (mem_Icc.mp hk').2
  apply (exact_lower (hf _ hk'))
  by_contra! h
  obtain ⟨j,hj,rfl⟩ := hmin (by omega)
  exact hc (two_slopes hp2 hi hj (by rintro rfl; contradiction))

end SunNewton

/- The number of roots above a fixed valuation threshold equals the
rightmost index of minimum weight. -/
namespace SunNewton
open Finset Polynomial
variable {A R : Type} [Fintype A] [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsMaximal] {e u : ℕ}

lemma scaled_cost [DecidableEq A] (w : A → ℕ) (s : Finset A) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e =
      ∑ i : A, if i ∈ s then u*w i else e := by
  rw [← sum_add_sum_compl s, mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi => (if_pos hi).symm
  · rw [← card_compl,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => (if_neg (mem_compl.mp hi)).symm

lemma cost_bound (w : A → ℕ) (s t : Finset A)
    (hs : ∀ i, i ∈ s ↔ u*w i < e) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e ≤
    u*(∑ i ∈ t, w i) + (Fintype.card A - t.card)*e := by
  classical
  rw [scaled_cost,scaled_cost]
  apply sum_le_sum
  intro i _
  split_ifs with h h' h''
  · exact le_rfl
  · exact ((hs i).mp h).le
  · exact le_of_not_gt (mt (hs i).mpr h)
  · exact le_rfl

lemma cost_strict (w : A → ℕ) (s t : Finset A)
    (hs : ∀ i, i ∈ s ↔ u*w i < e) (ht : ¬ s ⊆ t) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e <
    u*(∑ i ∈ t, w i) + (Fintype.card A - t.card)*e := by
  classical
  rw [scaled_cost,scaled_cost]
  apply sum_lt_sum
  · intro i _
    split_ifs with h h' h''
    · exact le_rfl
    · exact ((hs i).mp h).le
    · exact le_of_not_gt (mt (hs i).mpr h)
    · exact le_rfl
  · obtain ⟨i,h,h'⟩ := not_subset.mp ht
    exact ⟨i, mem_univ i, by rw [if_pos h,if_neg h']; exact (hs i).mp h⟩

omit [Fintype A] in
lemma exact_prod (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, ((x i) ∈ P^(w i) ∧ (x i) ∉ P^((w i)+1)))
    (s : Finset A) : ((∏ i ∈ s, x i) ∈ P^(∑ i ∈ s, w i) ∧ (∏ i ∈ s, x i) ∉ P^((∑ i ∈ s, w i)+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact unit (fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (exact_mul (hw i)) ih h0

lemma threshold_exact (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, ((x i) ∈ P^(w i) ∧ (x i) ∉ P^((w i)+1)))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ u*w i < e) :
    (((∏ i, (X + C (x i))).coeff (Fintype.card A - s.card)) ∈ P^(∑ i ∈ s, w i) ∧ ((∏ i, (X + C (x i))).coeff (Fintype.card A - s.card)) ∉ P^((∑ i ∈ s, w i)+1)) := by
  classical
  rw [Finset.prod_X_add_C_coeff _ _ (by rw [card_univ];omega),card_univ,
    Nat.sub_sub_self (card_le_univ s)]
  have hmem : s ∈ univ.powersetCard s.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  rw [← add_sum_erase _ _ hmem]
  apply (exact_add_hi (exact_prod h0 x w hw s))
  apply Ideal.sum_mem
  intro t ht
  obtain ⟨hne,ht'⟩ := mem_erase.mp ht
  have he := (mem_powersetCard.mp ht').2
  have hlt := cost_strict w s t hs (fun h => hne (eq_of_subset_of_card_le h he.le).symm)
  rw [he] at hlt
  apply (exact_lower (exact_prod h0 x w hw t))
  by_contra! hn
  have := Nat.mul_le_mul_left u (show (∑ i ∈ t, w i) ≤ ∑ i ∈ s, w i by omega)
  omega

lemma threshold_bound (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, ((x i) ∈ P^(w i) ∧ (x i) ∉ P^((w i)+1)))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ u*w i < e) {k v : ℕ} (hk : k ≤ Fintype.card A)
    (hv : (((∏ i, (X + C (x i))).coeff k) ∈ P^v ∧ ((∏ i, (X + C (x i))).coeff k) ∉ P^(v+1))) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e ≤ u*v + k*e ∧
    (Fintype.card A - s.card < k → u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e < u*v + k*e) := by
  classical
  rw [Finset.prod_X_add_C_coeff _ _ (by rwa [card_univ]),card_univ] at hv
  obtain ⟨t,ht,hle⟩ : ∃ t ∈ univ.powersetCard (Fintype.card A - k), (∑ i ∈ t, w i) ≤ v := by
    by_contra! hn
    exact hv.2 (Ideal.sum_mem _ fun t ht => (exact_lower (exact_prod h0 x w hw t)) (hn t ht))
  have he := (mem_powersetCard.mp ht).2
  have he' : Fintype.card A - t.card = k := by omega
  have hm := Nat.mul_le_mul_left u hle
  constructor
  · have h := cost_bound w s t hs
    rw [he'] at h
    exact h.trans (Nat.add_le_add_right hm _)
  · intro hlt
    have h := cost_strict w s t hs (fun h => by have := card_le_card h; omega)
    rw [he'] at h
    exact h.trans_le (Nat.add_le_add_right hm _)
end SunNewton

namespace SunNewton
variable {p a M j i k : ℕ}

lemma width_strict (hp : 2 < p) (h : i < j) : (if i = 0 then p-2 else p^i*(p-1)) < (if j = 0 then p-2 else p^j*(p-1)) := by
  rw [if_neg (show j ≠ 0 by omega)]
  split
  · exact (show p-2 < p-1 by omega).trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega : 1 < p) h) (by omega)

lemma node_mono (hp : 2 < p) (h : i ≤ j) : (if i = 0 then 2 else p^i) ≤ (if j = 0 then 2 else p^j) := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [node_step hp]; exact ih.trans (Nat.le_add_right _ _)

lemma last_vertex (hp : 2 < p) (hj : j < a) (hi : i ≤ a) :
    ((a-(j+1))*((if j = 0 then p-2 else p^j*(p-1))) + (if (j+1) = 0 then 2 else p^(j+1))*1) ≤ ((a-i)*((if j = 0 then p-2 else p^j*(p-1))) + (if i = 0 then 2 else p^i)*1) ∧
    (j+1 < i → ((a-(j+1))*((if j = 0 then p-2 else p^j*(p-1))) + (if (j+1) = 0 then 2 else p^(j+1))*1) < ((a-i)*((if j = 0 then p-2 else p^j*(p-1))) + (if i = 0 then 2 else p^i)*1)) := by
  rcases le_or_gt i (j+1) with h|h
  · refine ⟨?_,fun ht => (not_lt_of_ge h ht).elim⟩
    suffices aux : ∀ r, i ≤ r → r ≤ j+1 →
        ((a-r)*((if j = 0 then p-2 else p^j*(p-1))) + (if r = 0 then 2 else p^r)*1) ≤ ((a-i)*((if j = 0 then p-2 else p^j*(p-1))) + (if i = 0 then 2 else p^i)*1) from aux _ h le_rfl
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r _ ih =>
      intro hl
      have hs := weight_step (d := 1) (e := (if j = 0 then p-2 else p^j*(p-1))) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_mono hp (show r ≤ j by omega)
      exact le_trans (by omega) (ih (by omega))
  · suffices aux : ((a-(j+1))*((if j = 0 then p-2 else p^j*(p-1))) + (if (j+1) = 0 then 2 else p^(j+1))*1) < ((a-i)*((if j = 0 then p-2 else p^j*(p-1))) + (if i = 0 then 2 else p^i)*1) from
      ⟨aux.le,fun _ => aux⟩
    have hl : j+1 ≤ i := h.le
    suffices aux : ∀ r, j+1 ≤ r → r ≤ a → j+1 < r →
        ((a-(j+1))*((if j = 0 then p-2 else p^j*(p-1))) + (if (j+1) = 0 then 2 else p^(j+1))*1) < ((a-r)*((if j = 0 then p-2 else p^j*(p-1))) + (if r = 0 then 2 else p^r)*1) from aux _ hl hi (by omega)
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => omega
    | succ r hr ih =>
      intro hle _
      have hs := weight_step (d := 1) (e := (if j = 0 then p-2 else p^j*(p-1))) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_strict hp (show j < r by omega)
      rcases hr.eq_or_lt with he|he
      · rw [he]
        omega
      · exact (ih (by omega) he).trans (by omega)

lemma last_coeff (hp : p.Prime) (hp2 : 2 < p) (ha : (M*(M-1)).factorization p = a)
    (hj : j < a) (hk : 2 ≤ k) (hk' : k ≤ M) :
    let f := fun t => (M.choose t).factorization p * (if j = 0 then p-2 else p^j*(p-1)) + t
    f ((if (j+1) = 0 then 2 else p^(j+1))) ≤ f k ∧ ((if (j+1) = 0 then 2 else p^(j+1)) < k → f ((if (j+1) = 0 then 2 else p^(j+1))) < f k) := by
  let : Fact p.Prime := ⟨hp⟩
  intro f
  have hi : ((j+1) ≤ a ∧ ∀ u ≤ a, ((a-(j+1))*((if j = 0 then p-2 else p^j*(p-1))) + (if (j+1) = 0 then 2 else p^(j+1))*1) ≤ ((a-u)*((if j = 0 then p-2 else p^j*(p-1))) + (if u = 0 then 2 else p^u)*1)) := ⟨hj, fun i hi => (last_vertex hp2 hj hi).1⟩
  have heq := node_eq hp hp2 (by omega : 2 ≤ M) (by rw [ha]; exact hj : j+1 ≤ (M*(M-1)).factorization p)
  rw [ha] at heq
  have h : f ((if (j+1) = 0 then 2 else p^(j+1))) = ((a-(j+1))*((if j = 0 then p-2 else p^j*(p-1))) + (if (j+1) = 0 then 2 else p^(j+1))*1) := by
    unfold f
    rw [show a-(j+1) = (M.choose ((if (j+1) = 0 then 2 else p^(j+1)))).factorization p by omega,mul_one]
  rw [h]
  obtain ⟨hle,hm⟩ := term_le hp2 ha (show 0 < 1 by decide) hi hk hk'
  rw [mul_one k] at hle hm
  refine ⟨hle,fun ht => hle.lt_of_ne fun he => ?_⟩
  obtain ⟨i,hii,rfl⟩ := hm he.symm
  have hgt : j+1 < i := lt_of_not_ge fun h => ht.not_ge (node_mono hp2 h)
  exact ((last_vertex hp2 hj hii.1).2 hgt).not_ge (hii.2 _ hj)
end SunNewton

namespace SunNewton
open Finset Polynomial NumberField
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R] {n p j a : ℕ}

lemma binomial_coeff (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) (k : ℕ) :
    (∏ i, (X + C (1-x i))).coeff k = ((n+2).choose (k+2) : R) := by
  have h := congrArg (fun f : R[X] => f.comp (X + 1)) (SunResidue.sparse_factor hc x hx hu hr)
  simp only [mul_comp,Polynomial.prod_comp,sub_comp,X_comp,C_comp,one_comp,add_sub_cancel_right,pow_comp,
    add_comp] at h
  simp only [map_sub,map_one,← add_sub_assoc]
  rw [← coeff_mul_X_pow _ 2 k,h,coeff_add,coeff_X_add_one_pow]
  rw [coeff_sub,coeff_C,if_neg (by omega),coeff_C_mul,coeff_add,coeff_X,coeff_one]
  simp

lemma count_at_vertex {b e u : ℕ} (he : 0 < e)
    (f : ℕ → ℕ) (hb : 2 ≤ b) (_hb' : b ≤ n+2)
    (h : ∀ k, 2 ≤ k → k ≤ n+2 → f b*u+b ≤ f k*u+k ∧ (b < k → f b*u+b < f k*u+k))
    {r : ℕ} (hr : r ≤ n)
    (hw : u*(f (r+2)*e) + r*e ≤ u*(f b*e) + (b-2)*e)
    (ht : r < b-2 → u*(f (r+2)*e) + r*e < u*(f b*e) + (b-2)*e) :
    r+2 = b := by
  obtain ⟨hle,hlt⟩ := h (r+2) (by omega) (by omega)
  have eq : u*(f b*e) + (b-2)*e + 2*e = (f b*u+b)*e := by
    rw [add_assoc,← add_mul,Nat.sub_add_cancel hb]; ring
  have eq' : u*(f (r+2)*e) + r*e + 2*e = (f (r+2)*u+(r+2))*e := by ring
  rcases lt_trichotomy (r+2) b with h'|h'|h'
  · have := Nat.mul_le_mul_right e hle
    have := ht (by omega)
    omega
  · exact h'
  · have := Nat.mul_lt_mul_of_pos_right (hlt h') he
    omega

variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

lemma count_layers (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : j < a) (s : Finset A)
    (hs : ∀ i, i ∈ s ↔ (if j = 0 then p-2 else p^j*(p-1)) * (multiplicity P (Ideal.span {(1-x i)})) < P.ramificationIdx ℤ) :
    n-s.card+2 = p^(j+1) := by
  classical
  let w (i : A) := (multiplicity P (Ideal.span {(1-x i)}))
  let f (k : ℕ) := ((n+2).choose k).factorization p
  have hw (i : A) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have h0 := over_ne p P
  have he := ((exact_pos (ram_exact (p := p) P))).mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hcoeff (k : ℕ) (hk : k ≤ n) :
      (((∏ i, (X + C (1-x i))).coeff k) ∈ P^(f (k+2)*P.ramificationIdx ℤ) ∧ ((∏ i, (X + C (1-x i))).coeff k) ∉ P^((f (k+2)*P.ramificationIdx ℤ)+1)) := by
    rw [binomial_coeff hc x hx hu hr]
    exact nat_exact P (Nat.choose_pos (by omega)).ne'
  have hsmall := card_le_univ s
  rw [hc] at hsmall
  have hsum := threshold_exact h0 _ w hw s hs
  rw [hc] at hsum
  have hval := (exact_unique hsum) (hcoeff (n-s.card) (by omega))
  let b := (if (j+1) = 0 then 2 else p^(j+1))
  have hb : 2 ≤ b := node_pos hp2 _
  have hb' : b ≤ n+2 := node_le hp.out (by omega) (by rw [ha];exact hj)
  have ht := threshold_bound h0 _ w hw s hs (by rw [hc];omega : b-2 ≤ Fintype.card A)
    (hcoeff (b-2) (by omega))
  rw [hc,hval,Nat.sub_add_cancel hb] at ht
  have hh := count_at_vertex he f hb hb' (fun _ => last_coeff hp.out hp2 ha hj)
    (Nat.sub_le _ _) ht.1 ht.2
  simpa [b] using hh
end SunNewton

namespace SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x y : 𝓞 L} {n a d e w : ℕ}

lemma root_order (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (ht : ((1-x) ∈ P^d ∧ (1-x) ∉ P^(d+1))) (hd : 0 < d) :
    ∃ r < a, (if r = 0 then p-2 else p^r*(p-1))*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  have ht' : ((x-1) ∈ P^d ∧ (x-1) ∉ P^(d+1)) := by
    constructor
    · simpa using (P^d).neg_mem ht.1
    · exact fun h => ht.2 (by simpa using (P^(d+1)).neg_mem h)
  have h₁ : (1 : 𝓞 L) ∉ P := fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h := (minimum_terms hp2 (by omega : 2 ≤ n+2) h₁ ha he ht' hd hi).2
  apply h.resolve_left
  intro h
  apply (exact_nz h)
  rw [add_sub_cancel,hr,one_pow,one_pow]
  push_cast
  ring

lemma derivative_order (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e) (hx : x ∉ P)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hy : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hw : ((1-x) ∈ P^w ∧ (1-x) ∉ P^(w+1))) (hd : ((y-x) ∈ P^d ∧ (y-x) ∉ P^(d+1))) :
    (((x+(y-x))^(n+2) - x^(n+2) - ((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) ∈ P^(a*e+w+d) ∧ ((x+(y-x))^(n+2) - x^(n+2) - ((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) ∉ P^((a*e+w+d)+1)) := by
  have h₀ := over_ne p P
  have h := nat_exact (p := p) P (Nat.mul_ne_zero (by omega) (by omega) : (n+2)*(n+2-1) ≠ 0)
  rw [ha,he] at h
  have h' := (exact_mul ((exact_mul h) hw h₀)) hd h₀
  have heq : (((n+2)*(n+2-1) : ℕ) : 𝓞 L)*(1-x)*(y-x) =
      x * ((x+(y-x))^(n+2) - x^(n+2) - ((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) := by
    rw [add_sub_cancel,hy,hr,mul_sub x,show x*(((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) =
      ((n+2 : ℕ) : 𝓞 L)*x^(n+2)*(y-x) by rw [show n+2-1 = n+1 by omega,pow_succ' x (n+1)]; ring,hr]
    rw [show n+2-1 = n+1 by omega]
    push_cast
    ring
  rw [heq] at h'
  exact ((exact_div h') (unit hx) h₀).2

lemma pair_order (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (ha' : 1 ≤ a) (he : P.ramificationIdx ℤ = e) (hx : x ∉ P)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hy : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hw : ((1-x) ∈ P^w ∧ (1-x) ∉ P^(w+1))) (hd : ((y-x) ∈ P^d ∧ (y-x) ∉ P^(d+1)))
    (hw' : (p-2)*w < e) (hd' : 0 < d) :
    (p-1)*d = e+w ∨ ∃ r < a, 1 ≤ r ∧ (if r = 0 then p-2 else p^r*(p-1))*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  obtain ⟨hmem,h⟩ := minimum_terms hp2 (by omega : 2 ≤ n+2) hx ha he hd hd' hi
  have hder := derivative_order ha he hx hr hy hw hd
  rcases h with h|⟨r,hra,h⟩
  · exact Or.inl (low_derivative hp2 ha' (by omega) hw' hi ((exact_unique h) hder))
  by_cases hr0 : r = 0
  · subst r
    rw [show (if 0 = 0 then p-2 else p^0*(p-1)) = p-2 from rfl] at h
    have hz := first_low (a := a) hp2 h.ge
    have hv := hz.2 i hi.1
    change a*e+2*d ≤ ((a-i)*e + (if i = 0 then 2 else p^i)*d) at hv
    rw [two_mul] at hv
    have hwd : w < d := lt_of_not_ge fun hn => by
      have := Nat.mul_le_mul_left (p-2) hn
      omega
    exact (hder.2 (Ideal.pow_le_pow_right (by omega : a*e+w+d+1 ≤ ((a-i)*e + (if i = 0 then 2 else p^i)*d)) hmem)).elim
  exact Or.inr ⟨r,hra,by omega,h⟩
end SunNewton

namespace SunNewton
open NumberField IsDedekindDomain MulAction Finset
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hP : P.IsMaximal]
    {x y : R} {k : ℕ}

lemma fraction (hx : (x ∈ P^k ∧ x ∉ P^(k+1))) (hy : (y ∈ P^k ∧ y ∉ P^(k+1))) (h0 : P ≠ ⊥) :
    ∃ a b : R, a ∉ P ∧ b ∉ P ∧ x*a = y*b := by
  obtain ⟨J,hJ⟩ : P^k ∣ Ideal.span {y} := by
    rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact hy.1
  have hnp : ¬ J ≤ P := by
    intro h
    apply hy.2
    rw [← Ideal.span_singleton_le_iff_mem,hJ,pow_succ]
    exact Ideal.mul_mono le_rfl h
  obtain ⟨a,ha,hap⟩ := SetLike.not_le_iff_exists.mp hnp
  have hh := Ideal.mul_mem_mul hx.1 ha
  rw [← hJ,Ideal.mem_span_singleton] at hh
  obtain ⟨b,hb⟩ := hh
  refine ⟨a,b,hap,fun h => ?_,hb⟩
  have hh := Ideal.mul_mem_mul hy.1 h
  rw [← pow_succ,← hb] at hh
  exact ((exact_mul hx) (unit hap) h0).2 hh

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] {p : ℕ} [hp : Fact p.Prime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

lemma order_fixed (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
    ∀ (z : 𝓞 M) (d : ℕ), ((algebraMap (𝓞 M) (𝓞 L) z) ∈ Q^d ∧ (algebraMap (𝓞 M) (𝓞 L) z) ∉ Q^(d+1)) →
      Q.ramificationIdx ℤ ∣ d := by
  intro M z d hz
  let J := Q.under (𝓞 M)
  let : J.IsMaximal := Ideal.IsMaximal.under _ Q
  have hpQ := (under_nat (p := p) Q).mpr (dvd_refl p)
  have h1 : (p : 𝓞 M) ∈ J := (Ideal.mem_under _ _).mpr (by simpa using hpQ)
  have h0 : J ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at h1
    exact hp.out.ne_zero (by exact_mod_cast h1)
  have ht : ((p : 𝓞 M) ∈ J^1 ∧ (p : 𝓞 M) ∉ J^(1+1)) := ⟨by simpa using h1,SunTame.unramified (p := p) Q⟩
  have hz0 : z ≠ 0 := fun h => (exact_nz hz) (by rw [h,map_zero])
  let m := (multiplicity J (Ideal.span {z}))
  have hm := (exact_pow ht) h0 m
  rw [mul_one] at hm
  obtain ⟨a,b,ha,hb,he⟩ := fraction (exact_ord J hz0) hm h0
  let f := algebraMap (𝓞 M) (𝓞 L)
  have ha' : f a ∉ Q := mt (Ideal.mem_under _ _).mpr ha
  have hb' : f b ∉ Q := mt (Ideal.mem_under _ _).mpr hb
  have he' := congrArg f he
  rw [map_mul,map_mul,map_pow,map_natCast] at he'
  have h := (exact_mul hz) (unit ha') (over_ne p Q)
  rw [show algebraMap (𝓞 M) (𝓞 L) z * f a = _ from he'] at h
  have ht' := (exact_mul ((exact_pow (ram_exact (p := p) Q)) (over_ne p Q) m)) (unit hb') (over_ne p Q)
  exact ⟨m, ((exact_unique h) ht').trans (mul_comm _ _)⟩

lemma orbit_order {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x : A → 𝓞 L)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (i : A) {d : ℕ} (hd : ((x i) ∈ Q^d ∧ (x i) ∉ Q^(d+1))) :
    Q.ramificationIdx ℤ ∣ (orbit (Q.inertia Gal(L/ℚ)) i).ncard * d := by
  classical
  let I := Q.inertia Gal(L/ℚ)
  let s := (orbit I i).toFinset
  have hi (σ : Gal(L/ℚ)) (hσ : σ ∈ I) (j : A) : σ • j ∈ s ↔ j ∈ s := by
    let u : I := ⟨σ,hσ⟩
    change u • j ∈ (orbit I i).toFinset ↔ j ∈ (orbit I i).toFinset
    simp only [Set.mem_toFinset,← orbit_eq_iff,orbit_smul]
  obtain ⟨z,hz⟩ := SunBlocks.fixed_product Q x he s hi
  apply order_fixed p Q z
  rw [hz,Set.ncard_eq_toFinset_card',← smul_eq_mul,← sum_const]
  have ht : ∀ j ∈ s, ((x j) ∈ Q^d ∧ (x j) ∉ Q^(d+1)) := by
    intro j hj
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hj
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact exact_smul σ hd
  change ((∏ j ∈ s, x j) ∈ Q^(∑ _j ∈ s, d) ∧ (∏ j ∈ s, x j) ∉ Q^((∑ _j ∈ s, d)+1))
  suffices h : ∀ t ⊆ s, ((∏ j ∈ t, x j) ∈ Q^(∑ _j ∈ t, d) ∧ (∏ j ∈ t, x j) ∉ Q^((∑ _j ∈ t, d)+1)) from h _ (subset_refl _)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    rw [prod_empty,sum_empty]
    exact unit (fun he => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr he))
  | @insert j t hj ih =>
    intro h
    rw [prod_insert hj,sum_insert hj]
    exact (exact_mul (ht j (h (mem_insert_self _ _)))) (ih (fun _ hu => h (mem_insert_of_mem hu))) (over_ne p Q)

end SunNewton

/- A bound on the prime-to-p part of inertia acting on a difference of roots. -/
namespace SunNewton
open NumberField IsDedekindDomain MulAction
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hP : P.IsMaximal]
    {x y : R} {d k : ℕ}

lemma expand (hx : (x ∈ P^d ∧ x ∉ P^(d+1))) (hy : y ∈ P^d) (h0 : P ≠ ⊥) :
    ∃ c : R, y-c*x ∈ P^(d+1) := by
  have he := Ideal.irreducible_pow_sup_of_ge (show Ideal.span {x} ≠ ⊥ by
    rw [Ne,Ideal.span_singleton_eq_bot];exact (exact_nz hx)) (Ideal.prime_of_isPrime h0 hP.isPrime).irreducible
    (d+1) (by rw [(exact_emul hx)]; exact_mod_cast Nat.le_succ d)
  rw [show multiplicity P (Ideal.span {x}) = d from (exact_eq hx)] at he
  rw [← he,Submodule.mem_sup] at hy
  obtain ⟨z,hz,w,hw,rfl⟩ := hy
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hw
  exact ⟨c,by simpa using hz⟩

omit [IsDedekindDomain R] hP in
lemma pow_error (hx : x ∈ P^d) (hy : y ∈ P^d) (h : x-y ∈ P^(d+1)) (k : ℕ) :
    x^k-y^k ∈ P^(k*d+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := Ideal.mul_mem_mul ih hx
    have hv := Ideal.mul_mem_mul (Ideal.pow_mem_pow hy k) h
    rw [← pow_mul,mul_comm d k,← pow_add] at hv
    rw [← pow_add] at hh
    rw [pow_succ x,pow_succ y,Nat.succ_mul,show x^k*x-y^k*y = (x^k-y^k)*x+y^k*(x-y) by ring]
    exact Ideal.add_mem _ (by rwa [show k*d+d+1=k*d+1+d by omega]) (by rwa [add_assoc])

variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [hQ : Q.IsMaximal] (σ : Q.inertia Gal(L/ℚ))

omit hQ in
lemma action_iter {z c : 𝓞 L} (hz : z ∈ Q^d) (h : σ.val • z-c*z ∈ Q^(d+1)) (k : ℕ) :
    (σ^k).val • z-c^k*z ∈ Q^(d+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := SunLift.preserves σ (d+1) ih
    rw [smul_sub,smul_mul',← mul_smul,← Subgroup.coe_mul,← pow_succ'] at ht
    have hu := Ideal.mul_mem_mul (σ.prop (c^k)) hz
    rw [← pow_succ'] at hu
    have hs := (Q^(d+1)).add_mem ht ((Q^(d+1)).add_mem (Ideal.mul_mem_left _ (σ.val • c^k) h)
      (Ideal.mul_mem_left _ c hu))
    rw [pow_succ c]
    convert hs using 1
    ring

lemma fixed_order {z t : 𝓞 L} (h0 : Q ≠ ⊥) (ht : (t ∈ Q^d ∧ t ∉ Q^(d+1)))
    (hz : z ∈ Q^d) (hf : σ.val • t = t) :
    σ.val • z - z ∈ Q^(d+1) := by
  obtain ⟨b,hb⟩ := expand ht hz h0
  have hu := SunLift.preserves σ (d+1) hb
  rw [smul_sub,smul_mul',hf] at hu
  have hv := Ideal.mul_mem_mul (σ.prop b) ht.1
  rw [← pow_succ'] at hv
  have hs := (Q^(d+1)).add_mem ((Q^(d+1)).sub_mem hu hb) hv
  convert hs using 1
  ring

lemma denominator {z t : 𝓞 L} (h0 : Q ≠ ⊥) (hz : (z ∈ Q^d ∧ z ∉ Q^(d+1)))
    (ht : (t ∈ Q^(k*d) ∧ t ∉ Q^((k*d)+1))) (hf : σ.val • t = t) :
    (σ^k).val • z-z ∈ Q^(d+1) := by
  obtain ⟨c,hc⟩ := expand hz (SunLift.preserves σ d hz.1) h0
  have hpow := pow_error (SunLift.preserves σ d hz.1) (Ideal.mul_mem_left _ _ hz.1) hc k
  rw [← smul_pow',mul_pow] at hpow
  have hpow' := (exact_pow hz) h0 k
  have hu := (Q^(k*d+1)).sub_mem (fixed_order σ h0 ht hpow'.1 hf) hpow
  have h1 : c^k-1 ∈ Q := by
    by_contra hn
    apply ((exact_mul (unit hn)) hpow' h0).2
    rw [zero_add]
    convert hu using 1
    ring
  have hv := Ideal.mul_mem_mul h1 hz.1
  rw [← pow_succ'] at hv
  have hw := (Q^(d+1)).add_mem (action_iter σ hz.1 hc k) hv
  convert hw using 1
  ring
end SunNewton

/- A tame element that moves a root must have a nontrivial common factor
with the denominator of the order of the displacement. -/
namespace SunNewton
open NumberField IsDedekindDomain MulAction

lemma remove_primes {G : Type} [Group G] [Finite G] (m : ℕ) (g : G) (r : ℕ)
    (hr : orderOf g ≤ r) : m.Coprime (orderOf (g^(m^r))) := by
  induction r generalizing g with
  | zero => have := orderOf_pos g; omega
  | succ r ih =>
    by_cases hc : (orderOf g).Coprime m
    · exact hc.symm.coprime_dvd_right (orderOf_pow_dvd _)
    rw [pow_succ' m, pow_mul]
    apply ih
    rw [orderOf_pow]
    have hh := Nat.gcd_pos_of_pos_left m (orderOf_pos g)
    have ht : 1 < (orderOf g).gcd m := lt_of_le_of_ne hh (Ne.symm hc)
    exact Nat.le_of_lt_succ ((Nat.div_lt_self (orderOf_pos g) ht).trans_le hr)

variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [hQ : Q.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
  {d k l w a n : ℕ} {x : 𝓞 L} (σ : Q.inertia Gal(L/ℚ))

lemma moved (h0 : Q ≠ ⊥) (hd : ((σ.val • x-x) ∈ Q^d ∧ (σ.val • x-x) ∉ Q^(d+1)))
    (hm : (orderOf σ : 𝓞 L) ∉ Q) (hs : σ.val • (σ.val • x-x)-(σ.val • x-x) ∈ Q^(d+1)) :
    False := by
  let z := σ.val • x-x
  have hh (j : ℕ) : (σ^j).val • x - x - j*z ∈ Q^(d+1) := by
    induction j with
    | zero => simp
    | succ j hj =>
      have ht := SunLift.preserves σ (d+1) hj
      rw [smul_sub,smul_sub,smul_mul',← mul_smul,← Subgroup.coe_mul,← pow_succ'] at ht
      have hn : σ.val • (j : 𝓞 L) = (j : 𝓞 L) := map_natCast
        (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) j
      rw [hn] at ht
      have ht' := (Q^(d+1)).add_mem ht (Ideal.mul_mem_left _ (j : 𝓞 L) hs)
      convert ht' using 1
      unfold z
      push_cast
      ring
  have h := hh (orderOf σ)
  rw [pow_orderOf_eq_one,Subgroup.coe_one,one_smul,sub_self,zero_sub] at h
  apply ((exact_mul (unit hm)) hd h0).2
  rw [zero_add]
  simpa [z] using (Q^(d+1)).neg_mem h

lemma cannot_move (hd : ((σ.val • x-x) ∈ Q^d ∧ (σ.val • x-x) ∉ Q^(d+1)))
    (hc : p.Coprime (orderOf σ)) (hk : k.Coprime (orderOf σ))
    (he : k*d = l*Q.ramificationIdx ℤ) : False := by
  have h0 := over_ne p Q
  have ht := (exact_pow (ram_exact (p := p) Q)) h0 l
  rw [← he] at ht
  have hf : σ.val • (p : 𝓞 L)^l = (p : 𝓞 L)^l := by
    rw [smul_pow',show σ.val • (p : 𝓞 L) = (p : 𝓞 L) from map_natCast
      (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) p]
  have hu := denominator σ h0 hd ht hf
  have hm : (orderOf σ : 𝓞 L) ∉ Q :=
    mt (under_nat (p := p) Q).mp (hp.out.coprime_iff_not_dvd.mp hc)
  apply moved σ h0 hd hm
  obtain ⟨m,he'⟩ := exists_pow_eq_self_of_coprime hk
  have h : (σ^k).val • (σ.val • x-x) - 1*(σ.val • x-x) ∈ Q^(d+1) := by rwa [one_mul]
  have hh := action_iter (σ^k) hd.1 h m
  rwa [he',one_pow,one_mul] at hh

lemma ordinary_fixed (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (ha' : 1 ≤ a) (hx : x ∉ Q)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hw : ((1-x) ∈ Q^w ∧ (1-x) ∉ Q^(w+1))) (hw' : (p-2)*w < Q.ramificationIdx ℤ)
    (hc : (p*(p-1)).Coprime (orderOf σ)) : σ.val • x = x := by
  by_contra h
  have hd := exact_ord Q (sub_ne_zero.mpr h)
  have hd' := (exact_pos hd).mpr (σ.prop x)
  have hy := congrArg (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) hr
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one] at hy
  obtain ⟨hp',hp1⟩ := Nat.coprime_mul_iff_left.mp hc
  rcases pair_order (y := σ.val • x) hp2 ha ha' rfl hx hr hy hw hd hw' hd' with hδ|⟨r,_,hr',hδ⟩
  · by_cases h0 : w = 0
    · exact cannot_move σ hd hp' hp1 (l := 1) (by rw [one_mul,hδ,h0,add_zero])
    obtain ⟨r,_,hwid⟩ := root_order hp2 ha rfl hr hw (by omega)
    have hr0 : r ≠ 0 := by rintro rfl; exact hw'.ne hwid
    rw [if_neg hr0] at hwid
    apply cannot_move σ hd hp' (((hp'.pow_left r).mul_left hp1).mul_left hp1)
      (l := p^r*(p-1)+1)
    rw [mul_assoc (p^r*(p-1)),hδ,mul_add,hwid,add_mul,one_mul]
  · rw [if_neg (by omega : r ≠ 0)] at hδ
    exact cannot_move σ hd hp' ((hp'.pow_left r).mul_left hp1) (l := 1) (by rw [one_mul];exact hδ)
end SunNewton

/- Each nonzero order near 1 occurs on exactly one inertia orbit. -/
namespace SunNewton
open NumberField Finset MulAction
variable {p a j e n : ℕ} {A : Type} [Fintype A]

lemma level_count (hp : 2 < p) (he : 0 < e) (w : A → ℕ)
    (hv : ∀ i, 0 < w i → ∃ r < a, (if r = 0 then p-2 else p^r*(p-1))*w i = e)
    (hc : ∀ r < a, (univ.filter fun i => e ≤ (if r = 0 then p-2 else p^r*(p-1))*w i).card + 2 = p^(r+1))
    (hj : j < a) :
    (univ.filter fun i => (if j = 0 then p-2 else p^j*(p-1))*w i = e).card = (if j = 0 then p-2 else p^j*(p-1)) := by
  classical
  let S (r : ℕ) := univ.filter fun i => e ≤ (if r = 0 then p-2 else p^r*(p-1))*w i
  have hm (r t : ℕ) (i : A) (h : r < t) (hi : 0 < w i) : (if r = 0 then p-2 else p^r*(p-1))*w i < (if t = 0 then p-2 else p^t*(p-1))*w i :=
    Nat.mul_lt_mul_of_pos_right (width_strict hp h) hi
  have hS (r i) : i ∈ S r ↔ e ≤ (if r = 0 then p-2 else p^r*(p-1))*w i := by simp [S]
  have hC (r : ℕ) (h : r < a) : (S r).card + 2 = p^(r+1) := hc r h
  cases j with
  | zero =>
    have h : (univ.filter fun i => (if 0 = 0 then p-2 else p^0*(p-1))*w i = e) = S 0 := by
      ext i
      rw [hS,mem_filter]
      refine ⟨fun h => h.2.ge,fun h => ⟨mem_univ _,?_⟩⟩
      have hi : 0 < w i := by by_contra! ht; simp [Nat.eq_zero_of_le_zero ht] at h;omega
      obtain ⟨r,_,hr⟩ := hv i hi
      have hle := Nat.mul_le_mul_right (w i) (width_mono hp (Nat.zero_le r))
      omega
    have hh := hC 0 hj
    rw [pow_one] at hh
    rw [h,show (if 0 = 0 then p-2 else p^0*(p-1)) = p-2 from rfl]
    omega
  | succ j =>
    have hs : S j ⊆ S (j+1) := fun i hi =>
      (hS _ _).mpr (((hS _ _).mp hi).trans (Nat.mul_le_mul_right _ (width_mono hp (Nat.le_succ j))))
    have h : (univ.filter fun i => (if (j+1) = 0 then p-2 else p^(j+1)*(p-1))*w i = e) = S (j+1) \ S j := by
      ext i
      rw [mem_sdiff,hS,hS,mem_filter]
      constructor
      · rintro ⟨_,ht⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        have := hm j (j+1) i (by omega) hi
        exact ⟨ht.ge,by omega⟩
      · rintro ⟨ht,ht'⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        obtain ⟨r,_,hr⟩ := hv i hi
        refine ⟨mem_univ _,le_antisymm ?_ ht⟩
        have hjr : j < r := by
          by_contra! h
          exact ht' (hr ▸ Nat.mul_le_mul_right _ (width_mono hp h))
        exact (Nat.mul_le_mul_right _ (width_mono hp hjr)).trans hr.le
    rw [h,card_sdiff_of_subset hs,if_neg (by omega : j+1 ≠ 0),Nat.mul_sub,mul_one]
    have h1 := hC j (by omega)
    have h2 := hC (j+1) hj
    rw [pow_succ p (j+1)] at h2
    omega

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {P : Ideal (𝓞 L)} [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    [MulAction Gal(L/ℚ) A]

lemma level_orbit (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : j < a) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ i : A, (orbit (P.inertia Gal(L/ℚ)) i).ncard = (if j = 0 then p-2 else p^j*(p-1)) ∧
       ∀ k, k ∈ orbit (P.inertia Gal(L/ℚ)) i ↔ (if j = 0 then p-2 else p^j*(p-1)) * (multiplicity P (Ideal.span {(1-x k)})) = P.ramificationIdx ℤ := by
  classical
  let w (i : A) := (multiplicity P (Ideal.span {(1-x i)}))
  let e := P.ramificationIdx ℤ
  have hpos : 0 < e := (exact_pos (ram_exact (p := p) P)).mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hw (i : A) : ((1-x i) ∈ P^(w i) ∧ (1-x i) ∉ P^((w i)+1)) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have hv (i : A) (h : 0 < w i) := root_order hp2 ha rfl (hr i) (hw i) h
  let S := univ.filter fun i => (if j = 0 then p-2 else p^j*(p-1))*w i = e
  have hcard : S.card = (if j = 0 then p-2 else p^j*(p-1)) := by
    refine level_count hp2 hpos w hv ?_ hj
    intro r h
    let t := univ.filter fun i => e ≤ (if r = 0 then p-2 else p^r*(p-1))*w i
    have hh := count_layers (P := P) hp2 ha hc x hx hu hr h tᶜ (by
      intro i; simp [t,w,e])
    rw [card_compl,← hc,Nat.sub_sub_self (card_le_univ t)] at hh
    exact hh
  have hw' : 0 < (if j = 0 then p-2 else p^j*(p-1)) := by
    split
    · omega
    · exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (hcard.symm ▸ hw' : 0 < S.card)
  have hei := (mem_filter.mp hi).2
  let I := P.inertia Gal(L/ℚ)
  let T := (orbit I i).toFinset
  have he' (σ : Gal(L/ℚ)) (k : A) : 1-x (σ • k) = σ • (1-x k) := by rw [he,smul_sub,smul_one]
  have hd : e ∣ (orbit I i).ncard * w i := orbit_order p P (fun i => 1-x i) he' i (hw i)
  have hwi : 0 < w i := Nat.pos_of_ne_zero (fun h => by simp [h] at hei;omega)
  have hs : T ⊆ S := by
    intro k hk
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk
    have ht : w (σ • i) = w i := by
      apply (exact_unique (hw _))
      rw [show 1-x (σ • i) = σ.val • (1-x i) from he' _ _]
      exact exact_smul σ (hw i)
    exact mem_filter.mpr ⟨mem_univ _,by rw [ht];exact hei⟩
  have hl := Nat.le_of_dvd (Nat.mul_pos ((Set.ncard_pos (Set.toFinite _)).mpr (show
      (orbit I i).Nonempty from ⟨i,mem_orbit_self i⟩)) hwi) hd
  have hec : T.card = (orbit I i).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hle : S.card ≤ T.card := by
    rw [hec,hcard]
    exact Nat.le_of_mul_le_mul_right (hei.le.trans hl) hwi
  have ht := eq_of_subset_of_card_le hs hle
  refine ⟨i,hec.symm.trans ((congrArg Finset.card ht).trans hcard),fun k => ?_⟩
  change k ∈ orbit I i ↔ (if j = 0 then p-2 else p^j*(p-1))*w k = e
  rw [← Set.mem_toFinset,show (orbit I i).toFinset = S from ht]
  simp [S]
end SunNewton

/- A single (p-2)-cycle without any squarefreeness assumption. -/
namespace SunNewton
open NumberField MulAction Polynomial OeisA217785
open scoped Classical
open SunOddBase
variable {p a n : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

omit [IsGalois ℚ L] in
lemma zero_fixed {Q : Ideal (𝓞 L)} [Q.IsMaximal] (σ : Q.inertia Gal(L/ℚ))
    (x : 𝓞 L) (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∈ Q) : σ.val • x = x := by
  have hy : σ.val • x ∈ Q := by simpa using Q.add_mem (σ.prop x) hx
  have hn : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
    have hh := Q.sub_mem (Ideal.mul_mem_left _ (((n+1 : ℕ) : 𝓞 L)+1) hx)
      (Ideal.pow_mem_of_mem _ hx (n+2) (by omega))
    rw [hr,sub_sub_cancel] at hh
    exact hh
  apply SunBlocks.unique_zero Q (Nat.succ_pos n) hn _ _ hy hx _ hr
  have h := congrArg (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) hr
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one] at h
  exact h

set_option maxHeartbeats 800000 in
lemma isolate (hp : p.Prime) (hp3 : 3 < p) [Fact p.Prime]
    (ha : ((n+2)*(n+2-1)).factorization p = a) (ha' : 1 ≤ a)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) :
    ∃ σ : Gal(L/ℚ), (toPermHom Gal(L/ℚ) A σ).IsCycle ∧
      orderOf (toPermHom Gal(L/ℚ) A σ) = p-2 := by
  let I := Q.inertia Gal(L/ℚ)
  have hp2 : 2 < p := by omega
  obtain ⟨b,hb,hb'⟩ := level_orbit hp2 ha hc x hx hu he hr (show 0 < a from ha') Q
  rw [show (if 0 = 0 then p-2 else p^0*(p-1)) = p-2 from rfl] at hb hb'
  let M := (p*(p-1))^(Nat.card I)
  have hM : M.Coprime (p-2) := by
    have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have h₂ : (p-1).Coprime (p-2) := by
      rw [show p-1 = p-2+1 by omega]
      simp [Nat.Coprime]
    exact (h₁.mul_left h₂).pow_left _
  have hk (σ : I) (i : A) (hi : i ∉ orbit I b) : (σ^M) • i = i := by
    apply hx
    rw [show x ((σ^M) • i) = (σ^M).val • x i from he _ _]
    by_cases h0 : x i ∈ Q
    · exact zero_fixed _ _ (hr i) h0
    have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    apply ordinary_fixed (σ^M) hp2 ha ha' h0 (hr i) hw _
      (remove_primes _ σ (Nat.card I) orderOf_le_card)
    apply lt_of_le_of_ne _ (mt (hb' i).mpr hi)
    by_cases hd : (multiplicity Q (Ideal.span {(1-x i)})) = 0
    · simp [hd]
    obtain ⟨r,_,hv⟩ := root_order hp2 ha rfl (hr i) hw (Nat.pos_of_ne_zero hd)
    exact (Nat.mul_le_mul_right _ (width_mono hp2 (Nat.zero_le r))).trans hv.le
  have hlt : Fintype.card (orbit I b) < p := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hb
    exact hb.trans_lt (by omega)
  have ht := SunLift.small_orbit Q (over_ne p Q) hlt (fun j => x j.val)
    (hx.comp Subtype.val_injective) (fun τ j => he τ.val j.val)
  obtain ⟨σ,hσ,hcard⟩ := SunLift.isolate_long b (by omega) (hb.symm ▸ hM) ht hk
  exact ⟨σ.val,hσ,hσ.orderOf.trans (hcard.trans hb)⟩

theorem neighbor_cycle (hp : p.Prime) (hl : 3 < p) (hN : p ∣ n+1 ∨ p ∣ n+2) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ g ∈ (toPermHom f.Gal A).range, g.IsCycle ∧ g.support.card = p-2 := by
  intro f A
  let L := f.SplittingField
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have h1 : 1 ≤ ((n+2)*(n+2-1)).factorization p := by
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  obtain ⟨σ,hσ,hk⟩ := isolate hp hl rfl h1 Q hc x hx hu he hr
  refine ⟨_,⟨σ,rfl⟩,hσ,?_⟩
  rw [← Equiv.Perm.IsCycle.orderOf (show (toPermHom f.Gal A σ).IsCycle from hσ)]
  exact hk
end SunNewton

namespace SunNewton
open Finset NumberField
variable {R : Type} [CommRing R] {p : ℕ}

lemma expansion_p (hp : p.Prime) (t : R) :
    ∃ c : R, (t+1)^p - 1 = t^p + p*t*(1+t*c) := by
  let b (k : ℕ) := p.choose (k+2) / p
  have hb (k : ℕ) (hk : k < p-2) : p * b k = p.choose (k+2) :=
    Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))
  let c := ∑ k ∈ range (p-2), t^k * (b k : R)
  have ht : (p : R)*(t^2*c) = ∑ k ∈ range (p-2), t^(k+2) * (p.choose (k+2) : R) := by
    unfold c
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← hb k (mem_range.mp hk),Nat.cast_mul,pow_add];ring
  refine ⟨c,?_⟩
  have hp2 := hp.two_le
  rw [add_pow,sum_range_succ,show p = p-2+1+1 by omega] -- expand the two bottom terms
  rw [sum_range_succ',sum_range_succ',show p-2+1+1=p by omega]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.choose_zero_right,Nat.cast_one,
    pow_zero,zero_add,pow_one,Nat.choose_one_right,← ht]
  ring

variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})] {x : 𝓞 L} {d d' e : ℕ}

lemma raise_step (he : Q.ramificationIdx ℤ = e)
    (hx : ((x-1) ∈ Q^d ∧ (x-1) ∉ Q^(d+1))) (ht : 0 < d) (hy : ((x^p-1) ∈ Q^d' ∧ (x^p-1) ∉ Q^(d'+1))) :
    (p*d < d+e ∧ d' = p*d) ∨ (p*d = d+e ∧ d+e ≤ d') ∨ (d+e < p*d ∧ d' = d+e) := by
  obtain ⟨c,hc⟩ := expansion_p hp.out (x-1)
  rw [sub_add_cancel] at hc
  have hu : 1+(x-1)*c ∉ Q := by
    intro h
    have hh := Q.sub_mem h (Ideal.mul_mem_right c Q ((exact_pos hx).mp ht))
    rw [add_sub_cancel_right] at hh
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hh)
  have h0 := over_ne p Q
  have h1 := (exact_pow hx) h0 p
  have h2 := (exact_mul ((exact_mul (ram_exact (p := p) Q)) hx h0)) (unit hu) h0
  rw [add_zero,he,add_comm e d] at h2
  rw [hc] at hy
  rcases lt_trichotomy (p*d) (d+e) with h|h|h
  · exact Or.inl ⟨h,(exact_unique hy) ((exact_add_hi h1) ((exact_lower h2) h))⟩
  · refine Or.inr (Or.inl ⟨h,?_⟩)
    by_contra! hl
    exact hy.2 (Ideal.add_mem _ ((exact_lower h1) (by omega)) ((exact_lower h2) hl))
  · rw [add_comm] at hy
    exact Or.inr (Or.inr ⟨h,(exact_unique hy) ((exact_add_hi h2) ((exact_lower h1) h))⟩)
end SunNewton

namespace SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {x : 𝓞 L} {a d e k : ℕ}

lemma power_order (he : Q.ramificationIdx ℤ = e) (he' : 0 < e)
    (hx : ((x-1) ∈ Q^d ∧ (x-1) ∉ Q^(d+1))) (ht : 0 < d)
    (hy : ((x^(p^a)-1) ∈ Q^((a+k)*e) ∧ (x^(p^a)-1) ∉ Q^(((a+k)*e)+1))) :
    d = k*e ∨ (0 < k ∧ (p-1)*d = e) ∨ ∃ m, p ∣ m ∧ m*d = e := by
  induction a generalizing k x d with
  | zero =>
    rw [pow_zero,pow_one,zero_add] at hy
    exact Or.inl ((exact_unique hx) hy)
  | succ a ih =>
    rw [pow_succ' p,pow_mul x p,show a+1+k = a+(k+1) by omega] at hy
    have h0 : x^p - 1 ≠ 0 := fun h => (exact_nz hy) (by rw [sub_eq_zero.mp h,one_pow,sub_self])
    have hw := exact_ord Q h0
    let b := (multiplicity Q (Ideal.span {(x^p-1)}))
    have hs := raise_step he hx ht hw
    have hb : 0 < b := by
      change 0 < (multiplicity Q (Ideal.span {(x^p-1)}))
      have := Nat.mul_pos hp.out.pos ht
      rcases hs with h|h|h <;> omega
    have hlarge (h : (p-1)*d ≤ e) : d ≤ e :=
      (Nat.le_mul_of_pos_left d (by have := hp.out.two_le;omega : 0 < p-1)).trans h
    have ht' : (p-1)*d + d = p*d := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,
      Nat.sub_add_cancel hp.out.pos]
    have hm (h : (p-1)*b ≤ e) : b ≤ e :=
      (Nat.le_mul_of_pos_left b (by have := hp.out.two_le;omega : 0 < p-1)).trans h
    rcases ih hw hb hy with hj|hj|⟨m,hpm,hm'⟩
    · rw [Nat.succ_mul] at hj
      rcases hs with ⟨hs,hts⟩|⟨hs,hts⟩|⟨hs,hts⟩
      · have := hlarge (by omega)
        have hh : k = 0 := by
          by_contra hn
          have := Nat.le_mul_of_pos_left e (Nat.pos_of_ne_zero hn)
          omega
        rw [hh,zero_mul] at hj
        exact Or.inr (Or.inr ⟨p,dvd_refl _,by omega⟩)
      · refine Or.inr (Or.inl ⟨?_,by omega⟩)
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn,zero_mul] at hj
        omega
      · exact Or.inl (by omega)
    · have hle := hm hj.2.le
      change (multiplicity Q (Ideal.span {(x^p-1)})) ≤ e at hle
      have h' : (multiplicity Q (Ideal.span {(x^p-1)})) = p*d := by rcases hs with h|h|h <;> omega
      exact Or.inr (Or.inr ⟨(p-1)*p,dvd_mul_left _ _,by rw [mul_assoc,← h'];exact hj.2⟩)
    · have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm';omega)
      have hle := (Nat.le_mul_of_pos_left b hmpos).trans hm'.le
      change (multiplicity Q (Ideal.span {(x^p-1)})) ≤ e at hle
      have h' : (multiplicity Q (Ideal.span {(x^p-1)})) = p*d := by rcases hs with h|h|h <;> omega
      exact Or.inr (Or.inr ⟨m*p,dvd_mul_left _ _,by rw [mul_assoc,← h'];exact hm'⟩)
end SunNewton

/- Inertia orbits away from 0 and 1 have size divisible by the residue characteristic. -/
namespace SunNewton
open NumberField MulAction
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p n M : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

omit [IsGalois ℚ L] in
lemma away_order {z : 𝓞 L} (hM : 0 < M) (hpM : p ∣ M)
    (hv : ((z^M-1) ∈ Q^(M.factorization p * Q.ramificationIdx ℤ) ∧ (z^M-1) ∉ Q^((M.factorization p * Q.ramificationIdx ℤ)+1))) :
    ∃ m d l : ℕ, ((z^m-1) ∈ Q^d ∧ (z^m-1) ∉ Q^(d+1)) ∧ 0 < d ∧ p ∣ l ∧ l*d = Q.ramificationIdx ℤ := by
  let a := M.factorization p
  let m := M / p^a
  have hme : m*p^a = M := Nat.div_mul_cancel (Nat.ordProj_dvd M p)
  have ha : 0 < a := (hp.out.dvd_iff_one_le_factorization hM.ne').mp hpM
  have he := (exact_pos (ram_exact (p := p) Q)).mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hy : (((z^m)^(p^a)-1) ∈ Q^((a+0)*Q.ramificationIdx ℤ) ∧ ((z^m)^(p^a)-1) ∉ Q^(((a+0)*Q.ramificationIdx ℤ)+1)) := by rw [← pow_mul,hme];exact hv
  have hz : z^m-1 ≠ 0 := fun h => (exact_nz hy) (by rw [sub_eq_zero.mp h,one_pow,sub_self])
  have ht := exact_ord Q hz
  have hd : 0 < (multiplicity Q (Ideal.span {(z^m-1)})) := by
    apply (exact_pos ht).mpr
    let : Fact p.Prime := hp
    let r := Ideal.Quotient.mk Q
    let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
    have hpf : (p : 𝓞 L ⧸ Q) = 0 := by
      rw [← map_natCast r]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl p))
    let : CharP (𝓞 L ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
    apply hQ.isPrime.mem_of_pow_mem (p^a)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow,map_sub,map_one,sub_pow_char_pow,one_pow,← map_pow,← map_one r,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((exact_pos hy).mp (by rw [add_zero];exact Nat.mul_pos ha he))
  rcases power_order rfl he ht hd hy with h|h|⟨l,hp',hl⟩
  · rw [zero_mul] at h
    omega
  · omega
  exact ⟨m,_,l,ht,hd,hp',hl⟩

lemma away (hN : p ∣ n+1 ∨ p ∣ n+2)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hx : x i ∉ Q) (hu : 1-x i ∉ Q) :
    p ∣ (orbit (Q.inertia Gal(L/ℚ)) i).ncard := by
  have hx1 : x i-1 ∉ Q := fun h => hu (by simpa using Q.neg_mem h)
  have hex : ∃ m d l : ℕ, ((x i^m-1) ∈ Q^d ∧ (x i^m-1) ∉ Q^(d+1)) ∧ 0 < d ∧ p ∣ l ∧ l*d = Q.ramificationIdx ℤ := by
    rcases hN with hN|hN
    · apply away_order (by omega : 0 < n+1) hN
      have ht := (exact_mul (nat_exact (p := p) Q (show n+1 ≠ 0 by omega))) (unit hx1) (over_ne p Q)
      have heq : ((n+1 : ℕ) : 𝓞 L)*(x i-1) = x i*(x i^(n+1)-1) := by
        rw [mul_sub (x i),← pow_succ',hr];ring
      rw [heq,add_zero] at ht
      exact ((exact_div ht) (unit hx) (over_ne p Q)).2
    · apply away_order (by omega : 0 < n+2) hN
      rw [show x i^(n+2)-1 = ((n+2 : ℕ) : 𝓞 L)*(x i-1) by rw [hr];push_cast;ring]
      exact (exact_mul (nat_exact (p := p) Q (show n+2 ≠ 0 by omega))) (unit hx1) (over_ne p Q)
  obtain ⟨m,d,l,hd,hpos,hp',hl⟩ := hex
  have hh := orbit_order p Q (fun j => x j^m - 1) (by
    intro σ j;rw [he,smul_sub,smul_pow',smul_one]) i hd
  rw [← hl] at hh
  exact hp'.trans (Nat.dvd_of_mul_dvd_mul_right hpos hh)
end SunNewton

namespace SunDeep
open SunPartitions MulAction Equiv
open scoped Pointwise Classical
variable {G A : Type} [Group G] [Fintype A] [MulAction G A]

lemma count {p : ℕ} (s : Set A)
    (hinv : ∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, p ∣ (orbit G i).ncard) : p ∣ s.ncard := by
  classical
  induction s using WellFounded.induction (measure (fun t : Set A => t.ncard)).wf with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    have hsub : orbit G a ⊆ s := by
      rintro _ ⟨σ,rfl⟩
      exact (hinv σ a).mpr ha
    have hlt : s \ orbit G a ⊂ s :=
      ⟨Set.sdiff_subset,fun h => (h ha).2 (mem_orbit_self _)⟩
    rw [← Set.ncard_sdiff_add_ncard_of_subset hsub]
    apply dvd_add _ (hc a ha)
    apply ih _ (Set.ncard_lt_ncard hlt) _ (fun i hi => hc i hi.1)
    intro σ i
    have h : σ • i ∈ orbit G a ↔ i ∈ orbit G a := by
      rw [← orbit_eq_iff, orbit_smul,orbit_eq_iff]
    rw [Set.mem_sdiff,Set.mem_sdiff,hinv,h]

lemma main_orbit {p : ℕ} {a : A} (hp : 2 < p) (ha : (orbit G a).ncard = p-2)
    {B : Set A} (h : a ∈ B) (hs : (orbit G B).ncard = 1)
    (hc : ∀ i ∈ B, i ∉ orbit G a → p ∣ (orbit G i).ncard) :
    p ∣ B.ncard+2 := by
  have hsub : orbit G a ⊆ B := by
    rintro _ ⟨σ,rfl⟩
    exact (stable hs σ _).mpr h
  have hd : p ∣ (B \ orbit G a).ncard := by
    apply count (G := G) _ _ (fun i hi => hc i hi.1 hi.2)
    intro σ i
    rw [Set.mem_sdiff,Set.mem_sdiff,stable hs,← orbit_eq_iff,orbit_smul,orbit_eq_iff]
  rw [← Set.ncard_sdiff_add_ncard_of_subset hsub,ha,add_assoc,Nat.sub_add_cancel hp.le]
  exact dvd_add hd (dvd_refl _)

end SunDeep

namespace SunTower
open NumberField SunNewton MulAction
open scoped Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

lemma lift_residue (Q : Ideal (𝓞 L)) [Q.IsMaximal] (x : 𝓞 L) :
    ∃ c : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • c = c) ∧ x-c ∈ Q := by
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  let q := Q.under (𝓞 M)
  let : q.IsMaximal := Ideal.IsMaximal.under _ Q
  let : Field (𝓞 M ⧸ q) := Ideal.Quotient.field _
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field _
  have htop : Q.inertia Gal(L/M) = ⊤ := by
    let e := IntermediateField.subgroupEquivAlgEquiv I
    apply top_unique
    intro g _
    obtain ⟨σ,rfl⟩ := e.surjective g
    intro y
    exact σ.prop y
  have hs : stabilizer Gal(L/M) Q = ⊤ := top_unique
    (htop ▸ (Ideal.inertia_le_stabilizer (M := Gal(L/M)) Q))
  have hc := Ideal.card_stabilizer_eq_card_inertia_mul_finrank q Q (G := Gal(L/M))
  rw [htop,hs,Subgroup.card_top] at hc
  have he : Q.inertiaDeg (𝓞 M) = 1 :=
    (mul_eq_left₀ (Nat.card_pos (α := Gal(L/M))).ne').mp hc.symm
  rw [Ideal.inertiaDeg_eq_of_isMaximal q Q] at he
  obtain ⟨y,hy⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp he).2 (Ideal.Quotient.mk Q x)
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨algebraMap (𝓞 M) (𝓞 L) z,?_,Ideal.Quotient.eq.mp hy.symm⟩
  intro σ
  exact Subtype.ext ((IntermediateField.mem_fixedField_iff I _).mp z.val.prop σ.val σ.prop)

end SunTower

/- Orders in a subextension represented by an orbit of blocks. -/
namespace SunTower
open NumberField SunNewton MulAction Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s d w : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

lemma fixed_dvd (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {b : 𝓞 L}
    (hb : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • b = b) (hd : (b ∈ Q^d ∧ b ∉ Q^(d+1))) :
    Q.ramificationIdx ℤ ∣ d := by
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  have h : (b : L) ∈ M := by
    apply (IntermediateField.mem_fixedField_iff I _).mpr
    intro σ hσ
    exact congrArg (fun y : 𝓞 L => (y : L)) (hb ⟨σ,hσ⟩)
  let m : M := ⟨b,h⟩
  have hm : IsIntegral ℤ m :=
    (isIntegral_algebraMap_iff (algebraMap M L).injective).mp b.prop
  exact order_fixed p Q ⟨m,hm⟩ d hd

include p in
lemma sub_order {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {C : A} {z : 𝓞 L}
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) C).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs : 0 < s)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • C = C → σ.val • z = z)
    (hd : (z ∈ Q^d ∧ z ∉ Q^(d+1))) : w ∣ d := by
  let I := Q.inertia Gal(L/ℚ)
  let B := orbit I C
  choose g hg using (show ∀ x : B, ∃ σ : I, σ • C = x.val from fun x => x.prop)
  let b (x : B) := (g x).val • z
  have he (σ : I) (x : B) : σ.val • b x = b (σ • x) := by
    have ht : ((g (σ • x))⁻¹ * (σ*g x)) • C = C := by
      rw [mul_smul,mul_smul,hg]
      exact inv_smul_eq_iff.mpr (hg (σ • x)).symm
    have hu := h _ ht
    rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_eq_iff,Subgroup.coe_mul,mul_smul] at hu
    exact hu
  let : Fintype B := Fintype.ofFinite _
  have hv : ∀ x : B, ((b x) ∈ Q^d ∧ (b x) ∉ Q^(d+1)) := fun x => exact_smul _ hd
  have hb : ((∏ x, b x) ∈ Q^(s*d) ∧ (∏ x, b x) ∉ Q^((s*d)+1)) := by
    have hcard : Fintype.card B = s := by
      rw [← Nat.card_eq_fintype_card]
      exact hsize
    rw [← hcard,← card_univ,← smul_eq_mul,← sum_const]
    exact exact_prod (over_ne p Q) b (fun _ => d) hv univ
  have hi (σ : I) : σ.val • (∏ x, b x) = ∏ x, b x := by
    rw [Finset.smul_prod']
    simp_rw [he]
    exact Equiv.prod_comp (MulAction.toPerm σ : Equiv.Perm B) b
  have hu := fixed_dvd p Q hi hb
  rw [← hidx] at hu
  exact Nat.dvd_of_mul_dvd_mul_left hs hu
end SunTower

/- The constant coefficient of a block polynomial controls the other coefficients. -/
namespace SunTower
open NumberField SunNewton MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s d w : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]

include p in
lemma precision {C : A} {v z : 𝓞 L}
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) C).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs : 0 < s)
    (hv : ∀ σ : Q.inertia Gal(L/ℚ), σ • C = C → σ.val • v = v)
    (hw : (v ∈ Q^w ∧ v ∉ Q^(w+1)))
    (hz : ∀ σ : Q.inertia Gal(L/ℚ), σ • C = C → σ.val • z = z)
    (σ : Q.inertia Gal(L/ℚ)) (h : σ.val • v - v ∈ Q^d) :
    σ.val • z - z ∈ Q^d := by
  have step (k : ℕ) (hd : d ≤ k) (r : ℕ) (hr : d ≤ k+r) (a : 𝓞 L)
      (ha : ∀ τ : Q.inertia Gal(L/ℚ), τ • C = C → τ.val • a = a)
      (hm : a ∈ Q^r) : σ.val • a - a ∈ Q^d := by
    clear hd
    induction k generalizing r a with
    | zero =>
      have hm' := Ideal.pow_le_pow_right (show r ≥ d by omega) hm
      exact (Q^d).sub_mem (SunLift.preserves σ d hm') hm'
    | succ k ih =>
      by_cases h0 : a = 0
      · simp [h0]
      have he := exact_ord Q h0
      have hl : r ≤ (multiplicity Q (Ideal.span {a})) := by
        by_contra! hl
        exact he.2 (Ideal.pow_le_pow_right hl hm)
      obtain ⟨j,hj⟩ := sub_order (p := p) hsize hidx hs ha he
      have ht := (exact_pow hw) (over_ne p Q) j
      rw [mul_comm,← hj] at ht
      obtain ⟨b,hb⟩ := expand ht he.1 (over_ne p Q)
      obtain ⟨c,hc,hbc⟩ := lift_residue Q b
      have hmem : a-c*v^j ∈ Q^((multiplicity Q (Ideal.span {a}))+1) := by
        have hm' := Ideal.mul_mem_mul ht.1 hbc
        rw [← pow_succ] at hm'
        convert (Q^((multiplicity Q (Ideal.span {a}))+1)).add_mem hb hm' using 1
        ring
      have hh := ih ((multiplicity Q (Ideal.span {a}))+1) (by omega) (a-c*v^j) (by
        intro τ hτ
        rw [smul_sub,smul_mul',smul_pow',ha τ hτ,hc τ,hv τ hτ]) hmem
      have hv' : (σ.val • v)^j - v^j ∈ Q^d :=
        Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) h
      rw [smul_sub,smul_mul',smul_pow',hc σ] at hh
      convert (Q^d).add_mem hh (Ideal.mul_mem_left _ c hv') using 1
      ring
  exact step d le_rfl 0 (by omega) z hz (by simp)
end SunTower

/- Polynomials of finite root sets and their first-order terms. -/
namespace SunTower
open NumberField SunNewton MulAction Finset Polynomial
open scoped Classical Pointwise
variable {A R : Type} [Fintype A] [CommRing R]

lemma onRoots_eval (y : A → R) (S : Set A) (x : R) :
    ((∏ k ∈ S.toFinset, (X - C (y k)))).eval x = ∏ i ∈ S.toFinset, (x-y i) := by
  simp [eval_prod]

lemma onRoots_deriv (y : A → R) {S : Set A} {i : A} (hi : i ∈ S) :
    (derivative ((∏ k ∈ S.toFinset, (X - C (y k))))).eval (y i) = ∏ j ∈ S.toFinset.erase i, (y i-y j) := by
  rw [derivative_prod_finset,eval_finsetSum,sum_eq_single i]
  · simp only [derivative_X_sub_C,mul_one,eval_prod,eval_sub,eval_X,eval_C]
  · intro j _ hj
    rw [eval_mul,eval_prod,prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,Set.mem_toFinset.mpr hi⟩),zero_mul]
    simp
  · simp [hi]

lemma onRoots_map {T : Type} [CommRing T] (f : R →+* T) (y : A → R) (S : Set A) :
    ((∏ k ∈ S.toFinset, (X - C (y k)))).map f = (∏ k ∈ S.toFinset, (X - C ((f ∘ y) k))) := by
  simp [Polynomial.map_prod]

lemma onRoots_reduction {Q : Ideal R} (y : A → R) {S : Set A} (h : ∀ i ∈ S, y i ∈ Q) :
    ((∏ k ∈ S.toFinset, (X - C (y k)))).map (Ideal.Quotient.mk Q) = X^S.ncard := by
  rw [onRoots_map,Set.ncard_eq_toFinset_card',← prod_const]
  apply prod_congr rfl
  intro i hi
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr (h i (Set.mem_toFinset.mp hi))]

lemma onRoots_monic (y : A → R) (S : Set A) : ((∏ k ∈ S.toFinset, (X - C (y k)))).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

lemma onRoots_degree [Nontrivial R] (y : A → R) (S : Set A) :
    ((∏ k ∈ S.toFinset, (X - C (y k)))).natDegree = S.ncard := by
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _),Set.ncard_eq_toFinset_card']
  simp

lemma eval_error {Q : Ideal R} {d : ℕ} {z : R} (hz : z ∈ Q)
    (F : R[X]) (hf : ∀ k, F.coeff k ∈ Q^d) :
    F.eval z - F.coeff 0 ∈ Q^(d+1) := by
  rw [eval_eq_sum_range,← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos _)),
    pow_zero,mul_one,add_sub_cancel_left]
  apply Ideal.sum_mem
  intro i hi
  rw [pow_succ]
  exact Ideal.mul_mem_mul (hf i) (Ideal.pow_mem_of_mem _ hz i
    (Nat.pos_of_ne_zero (mem_erase.mp hi).1))

variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
    [MulAction (Q.inertia Gal(L/ℚ)) A]

lemma coeff_move (y : A → 𝓞 L)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (S : Set A) (σ : Q.inertia Gal(L/ℚ)) (k : ℕ) :
    ((∏ k ∈ (σ • S).toFinset, (X - C (y k)))).coeff k = σ.val • ((∏ k ∈ S.toFinset, (X - C (y k)))).coeff k := by
  let f := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val
  change _ = f _
  rw [← coeff_map,onRoots_map]
  congr 1
  symm
  apply prod_bij (fun i _ => σ • i)
  · intro i hi
    exact Set.mem_toFinset.mpr (Set.smul_mem_smul_set (Set.mem_toFinset.mp hi))
  · exact fun _ _ _ _ h => MulAction.injective σ h
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Set.mem_toFinset.mp hj
    exact ⟨i,Set.mem_toFinset.mpr hi,rfl⟩
  · intro i _
    rw [he]
    rfl
end SunTower

/- Contribution of the other roots in the same block. -/
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s d w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

include p in
lemma rounded {S : Set A} {z : 𝓞 L}
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*d = Q.ramificationIdx ℤ) (hs : 0 < s)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • S = S → σ.val • z = z)
    (hm : z ∈ Q) : z ∈ Q^d := by
  by_cases hz : z = 0
  · simp [hz]
  have he := exact_ord Q hz
  exact Ideal.pow_le_pow_right (Nat.le_of_dvd ((exact_pos he).mpr hm)
    (sub_order (p := p) hsize hidx hs h he)) he.1

include p in
lemma inner {S : Set A} (ht : S.ncard = t) (htp : ¬ p ∣ t) (ht0 : 0 < t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ i ∈ S, ((y i) ∈ Q^w ∧ (y i) ∉ Q^(w+1))) {i : A} (hi : i ∈ S) :
    ((∏ j ∈ S.toFinset.erase i, (y i-y j)) ∈ Q^((t-1)*w) ∧ (∏ j ∈ S.toFinset.erase i, (y i-y j)) ∉ Q^(((t-1)*w)+1)) := by
  let F := (∏ k ∈ S.toFinset, (X - C (y k))) - X^t
  have hred : F.map (Ideal.Quotient.mk Q) = 0 := by
    rw [show F = (∏ k ∈ S.toFinset, (X - C (y k))) - X^t from rfl,Polynomial.map_sub,Polynomial.map_pow,map_X,
      onRoots_reduction y (fun i hi => (exact_pos (hy i hi)).mp hw),ht,sub_self]
  have hc (k : ℕ) : F.coeff k ∈ Q^(t*w) := by
    apply rounded (p := p) hsize hidx hs
    · intro σ hσ
      unfold F
      rw [coeff_sub,smul_sub,← coeff_move y he,hσ,coeff_X_pow]
      simp only [apply_ite (fun z : 𝓞 L => σ.val • z),smul_one,smul_zero]
    · apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [← coeff_map,hred,coeff_zero]
  have hd : (derivative F).eval (y i) ∈ Q^(t*w) := by
    rw [eval_eq_sum_range]
    apply Ideal.sum_mem
    intro j _
    rw [coeff_derivative]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (hc (j+1)))
  have hx : (t-1)*w+1 ≤ t*w := by
    have heq : (t-1)*w+w=t*w := by rw [← Nat.succ_mul,show (t-1).succ=t by omega]
    omega
  have h0 : (t : 𝓞 L) ∉ Q := mt (under_nat (p := p) Q).mp htp
  have hv := (exact_mul (unit h0)) ((exact_pow (hy i hi)) (over_ne p Q) (t-1)) (over_ne p Q)
  rw [zero_add] at hv
  have hu := (exact_add_hi hv) (Ideal.pow_le_pow_right hx hd)
  rw [← onRoots_deriv y hi]
  unfold F at hu
  rwa [map_sub,derivative_X_pow,eval_sub,eval_mul,eval_C,eval_pow,eval_X,add_sub_cancel] at hu
end SunTower

/- Distances to another block are measured by its constant term. -/
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s d w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

lemma exact_prod_on {B R : Type} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsMaximal] (h0 : P ≠ ⊥) {f : B → R} {g : B → ℕ}
    {s : Finset B} (ha : ∀ i ∈ s, ((f i) ∈ P^(g i) ∧ (f i) ∉ P^((g i)+1))) :
    ((∏ i ∈ s, f i) ∈ P^(∑ i ∈ s, g i) ∧ (∏ i ∈ s, f i) ∉ P^((∑ i ∈ s, g i)+1)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact unit (fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (exact_mul (ha i (mem_insert_self ..))) (ih (fun j hj => ha j (mem_insert_of_mem hj))) h0

include p in
omit [IsGalois ℚ L] [MulAction (Q.inertia Gal(L/ℚ)) A] in
lemma constant_order {S : Set A} (ht : S.ncard = t)
    (y : A → 𝓞 L) (hy : ∀ i ∈ S, ((y i) ∈ Q^w ∧ (y i) ∉ Q^(w+1))) :
    ((((∏ k ∈ S.toFinset, (X - C (y k)))).coeff 0) ∈ Q^(t*w) ∧ (((∏ k ∈ S.toFinset, (X - C (y k)))).coeff 0) ∉ Q^((t*w)+1)) := by
  rw [coeff_zero_eq_eval_zero,onRoots_eval,← ht,Set.ncard_eq_toFinset_card',
    ← smul_eq_mul,← sum_const]
  apply exact_prod_on (over_ne p Q)
  intro i hi
  have hz := hy i (Set.mem_toFinset.mp hi)
  simpa using hz

include p in
lemma neighbor {S D : Set A} (ht : S.ncard = t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L) (hinj : Function.Injective y)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ i ∈ S, ((y i) ∈ Q^w ∧ (y i) ∉ Q^(w+1))) {i : A} (hi : i ∈ S)
    (hD : D ∈ orbit (Q.inertia Gal(L/ℚ)) S) (hni : i ∉ D) :
    ∃ d : ℕ, ((((∏ k ∈ D.toFinset, (X - C (y k)))).coeff 0 - ((∏ k ∈ S.toFinset, (X - C (y k)))).coeff 0) ∈ Q^d ∧ (((∏ k ∈ D.toFinset, (X - C (y k)))).coeff 0 - ((∏ k ∈ S.toFinset, (X - C (y k)))).coeff 0) ∉ Q^(d+1)) ∧
      ((∏ j ∈ D.toFinset, (y i-y j)) ∈ Q^d ∧ (∏ j ∈ D.toFinset, (y i-y j)) ∉ Q^(d+1)) := by
  let F := (∏ k ∈ D.toFinset, (X - C (y k))) - (∏ k ∈ S.toFinset, (X - C (y k)))
  have heq : F.eval (y i) = ∏ j ∈ D.toFinset, (y i-y j) := by
    unfold F
    rw [eval_sub,onRoots_eval,onRoots_eval,prod_eq_zero (Set.mem_toFinset.mpr hi) (sub_self _),sub_zero]
  have hn : F.eval (y i) ≠ 0 := by
    rw [heq]
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (hinj.ne (by rintro rfl;exact hni (Set.mem_toFinset.mp hj)))
  have hc (k : ℕ) (h : F.coeff 0 ∈ Q^k) (l : ℕ) : F.coeff l ∈ Q^k := by
    obtain ⟨σ,rfl⟩ := hD
    unfold F at h ⊢
    rw [coeff_sub,coeff_move y he S σ] at h ⊢
    have hf (j : ℕ) (τ : Q.inertia Gal(L/ℚ)) (hτ : τ • S = S) :
        τ.val • ((∏ k ∈ S.toFinset, (X - C (y k)))).coeff j = ((∏ k ∈ S.toFinset, (X - C (y k)))).coeff j := by
      rw [← coeff_move y he,hτ]
    exact precision (p := p) hsize hidx hs (hf 0) (constant_order (p := p) ht y hy) (hf l) σ h
  have hu (k : ℕ) (h : F.coeff 0 ∈ Q^k) :=
    eval_error ((exact_pos (hy i hi)).mp hw) F (hc k h)
  have hv : F.coeff 0 ≠ 0 := by
    intro h0
    have hh := exact_ord Q hn
    have ht := hu _ (show F.coeff 0 ∈ Q^((multiplicity Q (Ideal.span {(F.eval (y i))}))) by simp [h0])
    rw [h0,sub_zero] at ht
    exact hh.2 ht
  have hd := exact_ord Q hv
  have hz := (exact_add_hi hd) (hu _ hd.1)
  rw [add_sub_cancel,heq] at hz
  exact ⟨_,by simpa only [F,coeff_sub] using hd,hz⟩
end SunTower

/- A congruence for the order of the derivative on one inertia orbit. -/
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise

lemma matching_prod {B R : Type} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsMaximal] (h0 : P ≠ ⊥) {f g : B → R}
    {s : Finset B} (ha : ∀ i ∈ s, ∃ d, ((f i) ∈ P^d ∧ (f i) ∉ P^(d+1)) ∧ ((g i) ∈ P^d ∧ (g i) ∉ P^(d+1))) :
    ∃ d, ((∏ i ∈ s, f i) ∈ P^d ∧ (∏ i ∈ s, f i) ∉ P^(d+1)) ∧ ((∏ i ∈ s, g i) ∈ P^d ∧ (∏ i ∈ s, g i) ∉ P^(d+1)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    have h := unit (show (1:R) ∉ P from fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
    exact ⟨0,h,h⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    obtain ⟨a,hf,hg⟩ := ha i (mem_insert_self ..)
    obtain ⟨b,hf',hg'⟩ := ih (fun j hj => ha j (mem_insert_of_mem hj))
    exact ⟨_,(exact_mul hf) hf' h0,(exact_mul hg) hg' h0⟩

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

include p in
lemma outer {S : Set A} (ht : S.ncard = t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L) (hinj : Function.Injective y)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ i ∈ S, ((y i) ∈ Q^w ∧ (y i) ∉ Q^(w+1))) {i : A} (hi : i ∈ S)
    (hB : IsBlock (Q.inertia Gal(L/ℚ)) S) :
    let V := (orbit (Q.inertia Gal(L/ℚ)) S).toFinset.erase S
    ∃ d : ℕ, t*w ∣ d ∧ ((∏ D ∈ V, ∏ j ∈ D.toFinset, (y i-y j)) ∈ Q^d ∧ (∏ D ∈ V, ∏ j ∈ D.toFinset, (y i-y j)) ∉ Q^(d+1)) := by
  intro V
  let I := Q.inertia Gal(L/ℚ)
  let b (D : Set A) := ((∏ k ∈ D.toFinset, (X - C (y k)))).coeff 0
  have ha (D : Set A) (hD : D ∈ V) :
      ∃ d, ((b D-b S) ∈ Q^d ∧ (b D-b S) ∉ Q^(d+1)) ∧ ((∏ j ∈ D.toFinset, (y i-y j)) ∈ Q^d ∧ (∏ j ∈ D.toFinset, (y i-y j)) ∉ Q^(d+1)) := by
    obtain ⟨hne,hD⟩ := mem_erase.mp hD
    have hD' := Set.mem_toFinset.mp hD
    apply neighbor (p := p) ht hsize hidx hs hw y hinj he hy hi hD'
    obtain ⟨τ,rfl⟩ := hD'
    rintro ⟨j,hj,hji⟩
    change τ • j = i at hji
    exact hne (hB.smul_eq_of_mem hj (by rw [hji]; exact hi))
  obtain ⟨d,hf,hg⟩ := matching_prod (over_ne p Q) ha
  refine ⟨d,sub_order (p := p) hsize hidx hs ?_ hf,hg⟩
  intro σ hσ
  have hmem (D : Set A) : σ • D ∈ V ↔ D ∈ V := by
    have heq : σ • D = S ↔ D = S := by
      conv_lhs => rhs;rw [← hσ]
      exact (MulAction.injective σ).eq_iff
    simp only [V,mem_erase,ne_eq,heq,Set.mem_toFinset,← orbit_eq_iff,orbit_smul]
  rw [Finset.smul_prod']
  apply prod_bij (fun D _ => σ • D)
  · exact fun D hD => (hmem D).mpr hD
  · exact fun _ _ _ _ h => MulAction.injective σ h
  · intro D hD
    exact ⟨σ⁻¹ • D,(hmem _).mp (by simpa),smul_inv_smul _ _⟩
  · intro D _
    unfold b
    rw [smul_sub,← coeff_move y he,← coeff_move y he S,hσ]
end SunTower

/- Partition one inertia orbit into translates of a block. -/
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {A G : Type} [Fintype A] [Group G] [MulAction G A]

lemma partition (G : Type) [Group G] [MulAction G A] {S : Set A} {i : A}
    (hi : i ∈ S) (hsub : S ⊆ orbit G i) (hb : IsBlock G S) :
    let T := (orbit G S).toFinset
    (↑T : Set (Set A)).PairwiseDisjoint (fun D => D.toFinset) ∧
      (orbit G i).toFinset = T.biUnion (fun D => D.toFinset) := by
  intro T
  constructor
  · intro B hB D hD hne
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hB
    obtain ⟨τ,rfl⟩ := Set.mem_toFinset.mp hD
    apply Finset.disjoint_left.mpr
    exact fun _ h h' => Set.disjoint_left.mp (hb hne) (Set.mem_toFinset.mp h) (Set.mem_toFinset.mp h')
  ext j
  simp only [T,mem_biUnion,Set.mem_toFinset]
  constructor
  · rintro ⟨σ,rfl⟩
    exact ⟨_,mem_orbit S σ,Set.smul_mem_smul_set hi⟩
  · rintro ⟨D,⟨σ,rfl⟩,⟨k,hk,rfl⟩⟩
    obtain ⟨τ,rfl⟩ := hsub hk
    exact ⟨σ*τ,mul_smul σ τ _⟩

lemma orbit_sizes {S : Set A} {i : A}
    (hi : i ∈ S) (hsub : S ⊆ orbit G i) (hb : IsBlock G S) :
    (orbit G i).ncard = (orbit G S).ncard * S.ncard := by
  obtain ⟨hd,he⟩ := partition G hi hsub hb
  rw [Set.ncard_eq_toFinset_card',he,card_biUnion hd,
      Set.ncard_eq_toFinset_card' (orbit G S),← smul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  intro D hD
  obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hD
  exact (Set.ncard_eq_toFinset_card' _).symm.trans (Set.ncard_smul_set _ _)

lemma orbit_product {S : Set A} {i : A}
    (hi : i ∈ S) (hsub : S ⊆ orbit G i) (hb : IsBlock G S)
    {R : Type} [CommMonoid R] (z : A → R) :
    (∏ j ∈ (orbit G i).toFinset.erase i, z j) =
      (∏ j ∈ S.toFinset.erase i, z j) *
        ∏ D ∈ (orbit G S).toFinset.erase S, ∏ j ∈ D.toFinset, z j := by
  obtain ⟨hd,he⟩ := partition G hi hsub hb
  let T := (orbit G S).toFinset
  let F (D : Set A) := D.toFinset.erase i
  have hd' : (↑T : Set (Set A)).PairwiseDisjoint F := by
    intro D hD B hB hne
    exact (hd hD hB hne).mono (erase_subset _ _) (erase_subset _ _)
  have he' : (orbit G i).toFinset.erase i = T.biUnion F := by
    ext j
    simp only [he,mem_erase,mem_biUnion,F]
    aesop
  have hs : S ∈ T := Set.mem_toFinset.mpr (mem_orbit_self S)
  rw [he',prod_biUnion hd',← mul_prod_erase T _ hs]
  congr 1
  refine prod_congr rfl ?_
  intro D hD
  have hnot : i ∉ D.toFinset := fun h =>
    Finset.disjoint_left.mp (hd (mem_erase.mp hD).2 hs (mem_erase.mp hD).1) h (Set.mem_toFinset.mpr hi)
  unfold F
  rw [erase_eq_of_notMem hnot]
end SunTower

/- The derivative order of an orbit with a nontrivial tame block cannot
be divisible by the order of the norm of a uniformizer. -/
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

include p in
theorem tame_obstruction {S : Set A} (ht : S.ncard = t) (htp : ¬ p ∣ t) (ht0 : 1 < t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L) (hinj : Function.Injective y)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ i ∈ S, ((y i) ∈ Q^w ∧ (y i) ∉ Q^(w+1))) {i : A} (hi : i ∈ S)
    (hsub : S ⊆ orbit (Q.inertia Gal(L/ℚ)) i) (hB : IsBlock (Q.inertia Gal(L/ℚ)) S)
    {d : ℕ} (hd : ((∏ j ∈ (orbit (Q.inertia Gal(L/ℚ)) i).toFinset.erase i, (y i-y j)) ∈ Q^d ∧ (∏ j ∈ (orbit (Q.inertia Gal(L/ℚ)) i).toFinset.erase i, (y i-y j)) ∉ Q^(d+1)))
    (hdiv : t*w ∣ d) : False := by
  have hin := inner (p := p) ht htp (by omega) hsize hidx hs hw y he hy hi
  obtain ⟨v,hv,hout⟩ := outer (p := p) ht hsize hidx hs hw y hinj he hy hi hB
  rw [orbit_product hi hsub hB] at hd
  have hsum := (exact_unique hd) ((exact_mul hin) hout (over_ne p Q))
  rw [hsum] at hdiv
  have h := (Nat.dvd_add_left hv).mp hdiv
  exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos (by omega : 0 < t-1) hw)
    (Nat.mul_lt_mul_of_pos_right (by omega) hw) h
end SunTower

/- The derivative of Sun's sparse reciprocal polynomial at a simple root. -/
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R] {n : ℕ}

lemma identity (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) (i : A) :
    x i*(x i-1)*(∏ j ∈ univ.erase i, (x i-x j)) = (((n+2)*(n+1) : ℕ) : R) := by
  have hf := SunResidue.sparse_factor hc x hx hu hr
  have he := congrArg (fun f : R[X] => (derivative f).eval (x i)) hf
  have hz : (∏ j, (X-C (x j))).eval (x i) = 0 := by
    rw [eval_prod,prod_eq_zero (mem_univ i)]
    simp
  have hd : (derivative (∏ j, (X-C (x j)))).eval (x i) = ∏ j ∈ univ.erase i, (x i-x j) := by
    simpa using onRoots_deriv x (Set.mem_univ i)
  simp only [derivative_mul,map_add,map_sub,derivative_C,derivative_X_pow,derivative_X,
    eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one,eval_zero,hz,hd,zero_mul,
    mul_one,add_zero,zero_add,show n+2-1 = n+1 by omega] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr (hu i))
  calc
    _ = x i * ((∏ j ∈ univ.erase i, (x i-x j))*(x i-1)^2) := by ring
    _ = _ := by
      rw [he]
      push_cast
      have h := hr i
      push_cast at h
      linear_combination ((n:R)+2)*h

omit [IsDomain R] in
lemma flip {P : Ideal R} {r : R} {d : ℕ} (h : ((1-r) ∈ P^d ∧ (1-r) ∉ P^(d+1))) : ((r-1) ∈ P^d ∧ (r-1) ∉ P^(d+1)) := by
  rw [← neg_sub]
  simp only [neg_mem_iff]
  exact h
end SunTower

/- The roots strictly outside and strictly inside one circle of the Newton polygon. -/
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p s d w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

include p in
lemma distant (x : A → 𝓞 L)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hu : ∀ i, x i ≠ 1)
    (i : A) (hw : ((1-x i) ∈ Q^w ∧ (1-x i) ∉ Q^(w+1))) :
    let D := univ.filter fun k => (multiplicity Q (Ideal.span {(1-x k)})) < w
    ∃ d, Q.ramificationIdx ℤ ∣ d ∧ ((∏ k ∈ D, (x i-x k)) ∈ Q^d ∧ (∏ k ∈ D, (x i-x k)) ∉ Q^(d+1)) := by
  intro D
  let f := fun k => (multiplicity Q (Ideal.span {(1-x k)}))
  have hf (k : A) : ((1-x k) ∈ Q^(f k) ∧ (1-x k) ∉ Q^((f k)+1)) := exact_ord Q (sub_ne_zero.mpr (hu k).symm)
  have h0 := over_ne p Q
  refine ⟨∑ k ∈ D, f k,?_,?_⟩
  · have hp' := exact_prod h0 (fun k => 1-x k) f hf D
    apply fixed_dvd p Q _ hp'
    intro σ
    have hmem (k : A) : σ • k ∈ D ↔ k ∈ D := by
      have he' : f (σ • k) = f k := by
        apply (exact_unique (hf _))
        rw [show x (σ • k) = σ.val • x k from he _ _]
        simpa only [smul_sub,smul_one] using exact_smul σ (hf k)
      simp only [D,mem_filter,mem_univ,true_and]
      change f (σ • k) < w ↔ f k < w
      rw [he']
    rw [Finset.smul_prod']
    apply prod_bij (fun k _ => σ • k)
    · exact fun k hk => (hmem k).mpr hk
    · exact fun _ _ _ _ h => MulAction.injective σ h
    · intro k hk
      exact ⟨σ⁻¹ • k,(hmem _).mp (by simpa),smul_inv_smul _ _⟩
    · intro k _
      rw [smul_sub,smul_one,show x (σ • k) = σ.val • x k from he _ _]
  · apply exact_prod_on h0
    intro k hk
    have hh : f k < w := (mem_filter.mp hk).2
    have h := (exact_add_hi (hf k)) ((exact_lower (flip hw)) hh)
    rwa [show 1-x k+(x i-1) = x i-x k by ring] at h

include p in
omit [IsGalois ℚ L] [Fintype A] [MulAction Gal(L/ℚ) A] in
lemma near (x : A → 𝓞 L) (hu : ∀ i, x i ≠ 1)
    (i : A) (hw : ((1-x i) ∈ Q^w ∧ (1-x i) ∉ Q^(w+1))) (T : Finset A)
    (hT : ∀ k ∈ T, w < (multiplicity Q (Ideal.span {(1-x k)}))) :
    ((∏ k ∈ T, (x i-x k)) ∈ Q^(T.card*w) ∧ (∏ k ∈ T, (x i-x k)) ∉ Q^((T.card*w)+1)) := by
  rw [← smul_eq_mul,← sum_const]
  apply exact_prod_on (over_ne p Q)
  intro k hk
  have h := (exact_add_hi (flip hw)) ((exact_lower (exact_ord Q (sub_ne_zero.mpr (hu k).symm))) (hT k hk))
  rwa [show x i-1+(1-x k) = x i-x k by ring] at h
end SunTower

/- On each positive layer the derivative order is a multiple of (p−1)w. -/
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p n a j w : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

set_option maxHeartbeats 900000 in
lemma layer_order (hp : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : 0 < j) (hj' : j < a) (hw : 0 < w)
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (i : A) (hi : ((1-x i) ∈ Q^w ∧ (1-x i) ∉ Q^(w+1)))
    (ho : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hf : ∀ k, k ∈ orbit (Q.inertia Gal(L/ℚ)) i ↔ (multiplicity Q (Ideal.span {(1-x k)})) = w) :
    ∃ d, ((∏ k ∈ (orbit (Q.inertia Gal(L/ℚ)) i).toFinset.erase i, (x i-x k)) ∈ Q^d ∧ (∏ k ∈ (orbit (Q.inertia Gal(L/ℚ)) i).toFinset.erase i, (x i-x k)) ∉ Q^(d+1)) ∧
      (p-1)*w ∣ d := by
  let D := univ.filter fun k => (multiplicity Q (Ideal.span {(1-x k)})) < w
  let O := (orbit (Q.inertia Gal(L/ℚ)) i).toFinset
  let T := Dᶜ \ O
  have ho' (k : A) : k ∈ O ↔ (multiplicity Q (Ideal.span {(1-x k)})) = w := Set.mem_toFinset.trans (hf k)
  have hd' (k : A) : k ∈ D ↔ (multiplicity Q (Ideal.span {(1-x k)})) < w := by simp [D]
  have hs : O ⊆ Dᶜ := fun k hk => mem_compl.mpr (fun h => (hd' k |>.mp h).ne ((ho' k).mp hk))
  have ht (k : A) (hk : k ∈ T) : w < (multiplicity Q (Ideal.span {(1-x k)})) := by
    simp only [T,mem_sdiff,mem_compl,ho',hd'] at hk
    omega
  have hcard : T.card+2 = p^j := by
    have hv := count_layers (P := Q) hp ha hc x hx hu hr hj' D (by
      intro k
      rw [hd',if_neg hj.ne',← hidx]
      exact (mul_lt_mul_iff_right₀ (Nat.mul_pos (by positivity : 0 < p^j) (by omega : 0 < p-1))).symm)
    have heq := card_sdiff_add_card_eq_card hs
    change T.card+O.card = Dᶜ.card at heq
    rw [card_compl,hc] at heq
    have hO : O.card = p^j*(p-1) := (Set.ncard_eq_toFinset_card' _).symm.trans ho
    rw [pow_succ] at hv
    rw [Nat.mul_sub,mul_one] at hO
    have := Nat.le_mul_of_pos_right (p^j) (by omega : 0 < p)
    omega
  obtain ⟨r,hrd,hD⟩ := distant (p := p) x he hu i hi
  have hT := near (p := p) x hu i hi T ht
  have hiO : i ∈ O := Set.mem_toFinset.mpr (mem_orbit_self _)
  have hprod : univ.erase i = D ∪ (T ∪ O.erase i) := by
    ext k
    by_cases h : k = i
    · subst k
      simp [T,hiO,mem_compl.mp (hs hiO)]
    have := fun (h : k ∈ O) => mem_compl.mp (hs h)
    simp only [mem_erase,mem_univ,mem_union,T,mem_sdiff,mem_compl]
    tauto
  have hdis : Disjoint T (O.erase i) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_erase.mp h').2
  have hdis' : Disjoint D (T ∪ O.erase i) := by
    refine disjoint_left.mpr ?_
    intro k hk hk'
    rcases mem_union.mp hk' with h|h
    · exact mem_compl.mp (mem_sdiff.mp h).1 hk
    · exact mem_compl.mp (hs (mem_erase.mp h).2) hk
  have hne : (∏ k ∈ O.erase i, (x i-x k)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr (hx.ne (mem_erase.mp hk).1.symm)
  have hd := exact_ord Q hne
  refine ⟨_,hd,?_⟩
  have h0 := over_ne p Q
  have hxi : x i ∉ Q := by
    intro h
    have h1 := Q.add_mem ((exact_pos hi).mp hw) h
    rw [sub_add_cancel] at h1
    exact (inferInstance : Q.IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have htot := (exact_mul ((exact_mul (unit hxi)) (flip hi) h0)) ((exact_mul hD) ((exact_mul hT) hd h0) h0) h0
  have heq := identity hc x hx hu hr i
  rw [hprod,prod_union hdis',prod_union hdis] at heq
  rw [heq,zero_add] at htot
  have hn := nat_exact (p := p) Q (by positivity : (n+2)*(n+1) ≠ 0)
  have hv := (exact_unique htot) hn
  have hq : (p-1)*w ∣ Q.ramificationIdx ℤ := by rw [← hidx,mul_assoc];exact dvd_mul_left _ _
  have h1 := dvd_mul_of_dvd_right hq (((n+2)*(n+1)).factorization p)
  rw [← hv,show w+(r+(T.card*w+_)) = r+((T.card+1)*w+(multiplicity Q (Ideal.span {(∏ k ∈ O.erase i, (x i-x k))}))) by ring] at h1
  have ht1 : p-1 ∣ T.card+1 := by
    rw [show T.card+1 = p^j-1 by omega]
    exact ⟨_,(geom_sum_mul_of_one_le (by omega : 1 ≤ p) j).symm.trans (mul_comm ..)⟩
  exact (Nat.dvd_add_right (Nat.mul_dvd_mul_right ht1 w)).mp
    ((Nat.dvd_add_right (hq.trans hrd)).mp h1)
end SunTower

/- Label the roots by inertia orbits of blocks. -/
namespace SunTower
open Finset MulAction SunPartitions
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [ht : IsPretransitive G A]

omit [IsPretransitive G A] [Fintype A] in
lemma cut {C : Set A} {i : A} (hC : IsBlock G C) (hi : i ∈ C) :
    IsBlock G (C ∩ orbit G i) ∧ (orbit G (C ∩ orbit G i)).ncard = (orbit G C).ncard := by
  refine ⟨hC.inter (.orbit i),?_⟩
  let u (B : Set A) := B ∩ orbit G i
  have he : orbit G (C ∩ orbit G i) = u '' (orbit G C) := by
    ext S
    constructor
    · rintro ⟨σ,rfl⟩
      exact ⟨_,mem_orbit C σ,by simp only [u,Set.smul_set_inter,smul_orbit]⟩
    · rintro ⟨_,⟨σ,rfl⟩,rfl⟩
      exact ⟨σ,by simp only [u,Set.smul_set_inter,smul_orbit]⟩
  rw [he]
  apply Set.InjOn.ncard_image
  rintro _ ⟨σ,rfl⟩ _ ⟨τ,rfl⟩ h
  have hmem : σ • i ∈ u (τ • C) := h ▸ (show σ • i ∈ u (σ • C) from
    ⟨Set.smul_mem_smul_set hi,mem_orbit i σ⟩)
  exact isBlock_iff_smul_eq_smul_of_nonempty.mp hC ⟨_,Set.smul_mem_smul_set hi,hmem.1⟩

end SunTower

namespace SunSimple
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] {Q : Ideal R} {p m e w : ℕ} {x u v : R}

lemma mem_mul {r s : ℕ} (hu : u ∈ Q^r) (hv : v ∈ Q^s) :
    u*v ∈ Q^(r+s) := by rw [pow_add];exact Ideal.mul_mem_mul hu hv

lemma mem_pow (hu : u ∈ Q^w) (k : ℕ) : u^k ∈ Q^(k*w) := by
  rw [mul_comm,pow_mul]
  exact Ideal.pow_mem_pow hu k

lemma linear (x : R) (hu : u ∈ Q^w) (m : ℕ) :
    (x+u)^m-x^m-(m:R)*x^(m-1)*u ∈ Q^(2*w) := by
  by_cases hm : 2 ≤ m
  · rw [← taylor x u hm]
    apply Ideal.sum_mem
    intro k hk
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (mem_Icc.mp hk).1) (mem_pow hu k)))
  · interval_cases m <;> simp

lemma raise (hp : p.Prime) (he : (p:R) ∈ Q^e) (hu : u ∈ Q^w) :
    ((u+1)^p-1)-(u^p+p*u) ∈ Q^(e+2*w) := by
  obtain ⟨c,hc⟩ := expansion_p hp u
  rw [hc,show u^p+(p:R)*u*(1+u*c)-(u^p+p*u) = p*(u^2*c) by ring]
  exact mem_mul he (Ideal.mul_mem_right _ _ (mem_pow hu 2))

lemma raise_error (hp : p.Prime) (he : (p:R) ∈ Q^e) (hw : p*w = e)
    (h : u-v ∈ Q^(2*w)) : u^p-v^p ∈ Q^(e+2*w) := by
  let z := u-v
  have hz : z ∈ Q^(2*w) := h
  have hsum := taylor v z hp.two_le
  have hs : (∑ k ∈ Icc 2 p, z^k*v^(p-k)*(p.choose k : R)) ∈ Q^(e+2*w) := by
    apply Ideal.sum_mem
    intro k hk
    obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
    rcases hk'.eq_or_lt with h'|h'
    · subst k
      have hle : e+2*w ≤ p*(2*w) := by
        rw [mul_left_comm,hw]
        have := Nat.mul_le_mul_right w hp.two_le
        omega
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.pow_le_pow_right hle (mem_pow hz p)))
    obtain ⟨b,hb⟩ := hp.dvd_choose_self (by omega) h'
    rw [hb,Nat.cast_mul,mul_comm _ ((p:R)*(b:R))]
    refine mem_mul (Ideal.mul_mem_right _ _ he) (Ideal.mul_mem_right _ _ ?_)
    exact Ideal.pow_mem_of_mem _ hz k (by omega)
  rw [hsum,show v+z=u by unfold z;ring] at hs
  have hl := mem_mul (Ideal.mul_mem_right (v^(p-1)) _ he) hz
  simpa using (Q^(e+2*w)).add_mem hs hl
end SunSimple

/- The coefficient of the linear term distinguishes the peripheral fields. -/
namespace SunSimple
open SunTower SunNewton Finset
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p m e w : ℕ} {x y a : R}

lemma cancel (h0 : Q ≠ ⊥) (hx : (x ∈ Q^e ∧ x ∉ Q^(e+1))) (h : x*y ∈ Q^(e+w)) : y ∈ Q^w := by
  by_cases hy : y = 0
  · simp [hy]
  have hd := exact_ord Q hy
  apply (exact_lower hd)
  by_contra! hn
  exact ((exact_mul hx) hd h0).2 (Ideal.pow_le_pow_right (by omega : e+(multiplicity Q (Ideal.span {y}))+1 ≤ e+w) h)

omit [IsDedekindDomain R] [Q.IsMaximal] in
lemma linear_x (hm : 0 < m) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) : (m:R)*(x-a)-a*y ∈ Q^(2*w) := by
  have h := linear a hu m
  rw [add_sub_cancel] at h
  have hh := (Q^(2*w)).add_mem h ha
  have h1 := Ideal.mul_mem_left _ (-a) hh
  have h2 := Ideal.mul_mem_left _ (-(m:R)*(x-a)) ha
  convert (Q^(2*w)).add_mem h1 h2 using 1
  rw [hy]
  have he : a^m = a*a^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm]
  linear_combination ((m:R)*(x-a))*he

lemma formula_left (h0 : Q ≠ ⊥) (hp : p.Prime) (he : (p:R) ∈ Q^e) (hw : p*w = e)
    (hm : 0 < m) (hm' : (m:R) ∉ Q) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : x*((y+1)^p-1) = p*m*(x-1)) :
    a*y^p - (p:R)*(a-1)*(m-y) ∈ Q^(e+2*w) := by
  let J := Q^(e+2*w)
  have ht := linear_x hm hu ha hy
  have ht' : (m:R)*(x-a)-x*y ∈ Q^(2*w) := by
    have h := mem_mul hu hy'
    rw [← two_mul] at h
    convert (Q^(2*w)).sub_mem ht h using 1
    ring
  have hr := Ideal.mul_mem_left _ x (raise hp he hy')
  rw [mul_sub, hx] at hr
  have h1 : x*y^p-(p:R)*m*(a-1) ∈ J := by
    convert J.sub_mem (mem_mul he ht') hr using 1
    ring
  have hpow := mem_pow hy' p
  rw [hw] at hpow
  apply cancel (w := e+2*w) h0 (unit hm')
  rw [zero_add]
  convert J.sub_mem (Ideal.mul_mem_left _ ((m:R)-y) h1) (mem_mul hpow ht') using 1
  ring

omit [IsDedekindDomain R] [Q.IsMaximal] in
lemma formula_right (hp : p.Prime) (he : (p:R) ∈ Q^e)
    (hm : 0 < m) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : (y+1)^p-1 = p*m*(x-1)) :
    y^p - (p:R)*(a-1)*(m+y) ∈ Q^(e+2*w) := by
  have ht := linear_x hm hu ha hy
  have hr := raise hp he hy'
  rw [hx] at hr
  convert (Q^(e+2*w)).sub_mem (mem_mul he ht) hr using 1
  ring
end SunSimple

/- Compare coefficients of the two congruences in one degree-p extension. -/
namespace SunSimple
open SunTower SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p e w : ℕ} {x y u v b d c m ε : R}

lemma compare (h0 : Q ≠ ⊥) (hp : p.Prime) (he : ((p:R) ∈ Q^e ∧ (p:R) ∉ Q^(e+1))) (hw : p*w = e)
    (hm : m ∉ Q) (hε : ε ∉ Q) (hu : u ∉ Q) (hd : d ∉ Q)
    (hx : (x ∈ Q^w ∧ x ∉ Q^(w+1))) (hw' : 0 < w)
    (h1 : u*x^p-p*b*(m+ε*x) ∈ Q^(e+2*w))
    (h2 : v*y^p-p*d*(m+ε*y) ∈ Q^(e+2*w))
    (hc : y-c*x ∈ Q^(2*w))
    (hfix : v*c^p*b-u*d ∈ Q → v*c^p*b-u*d ∈ Q^e) : v*b-u*d ∈ Q := by
  let J := Q^(e+2*w)
  let K := Q^(2*w)
  let D := v*c^p*b-u*d
  have hpow := raise_error hp he.1 hw hc
  rw [mul_pow] at hpow
  have hlin : D*m+ε*((v*c^p*b)*x-(u*d)*y) ∈ K := by
    apply cancel h0 he
    have h := J.sub_mem (J.sub_mem (Ideal.mul_mem_left _ u h2)
      (Ideal.mul_mem_left _ (v*c^p) h1)) (Ideal.mul_mem_left _ (u*v) hpow)
    convert h using 1
    unfold D
    ring
  have hd' : D ∈ Q := by
    have hx' := (exact_pos hx).mp hw'
    have hy : y ∈ Q := by
      have ht := Ideal.pow_le_pow_right (show 1 ≤ 2*w by omega) hc
      rw [pow_one] at ht
      simpa using Q.add_mem ht (Ideal.mul_mem_left Q c hx')
    have ht := Ideal.pow_le_pow_right (show 1 ≤ 2*w by omega) hlin
    rw [pow_one] at ht
    have h' := Q.sub_mem ht (Ideal.mul_mem_left Q ε (Q.sub_mem
      (Ideal.mul_mem_left Q (v*c^p*b) hx') (Ideal.mul_mem_left Q (u*d) hy)))
    rw [add_sub_cancel_right] at h'
    exact (Ideal.IsPrime.mem_or_mem inferInstance h').resolve_right hm
  have hD : D ∈ K := Ideal.pow_le_pow_right
    (by rw [← hw];exact Nat.mul_le_mul_right _ hp.two_le : 2*w ≤ e) (hfix hd')
  have hlast : ε*(u*d)*(1-c)*x ∈ K := by
    have h3 := K.sub_mem hlin (Ideal.mul_mem_right (m+ε*x) K hD)
    convert K.add_mem h3 (Ideal.mul_mem_left K (ε*(u*d)) hc) using 1
    unfold D
    ring
  have hε' : ε*(u*d) ∉ Q := fun h => (Ideal.IsPrime.mem_or_mem inferInstance
    ((Ideal.IsPrime.mem_or_mem inferInstance h).resolve_left hε)).elim hu hd
  have hcx : (1-c)*x ∈ Q^(w+w) := by
    rw [mul_assoc] at hlast
    apply cancel h0 (unit hε')
    rw [zero_add,← two_mul];exact hlast
  rw [mul_comm] at hcx
  have h1c : 1-c ∈ Q := by
    have ht := Ideal.pow_le_pow_right (show 1 ≤ w from hw') (cancel h0 hx hcx)
    simpa using ht
  have hh := Ideal.mem_of_dvd Q (sub_dvd_pow_sub_pow 1 c p) h1c
  rw [one_pow] at hh
  convert Q.add_mem hd' (Ideal.mul_mem_left Q (v*b) hh) using 1
  ring
end SunSimple

/- Residues fixed by inertia and by a point stabilizer. -/
namespace SunSimple
open SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m e w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

include p in
lemma fixed_high (h : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • x = x)
    (hx : x ∈ Q) : x ∈ Q^(Q.ramificationIdx ℤ) := by
  by_cases h0 : x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  exact (exact_lower hv) (Nat.le_of_dvd ((exact_pos hv).mpr hx) (fixed_dvd p Q h hv))

lemma point_order (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hidx : p*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (hx : x ∈ Q) : x ∈ Q^w := by
  by_cases h0 : x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  exact (exact_lower hv) (Nat.le_of_dvd ((exact_pos hv).mpr hx) (sub_order (p := p) hs hidx hp.out.pos h hv))

lemma ratio (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hidx : p*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : (x ∈ Q^w ∧ x ∉ Q^(w+1))) (hy : (y ∈ Q^w ∧ y ∉ Q^(w+1))) :
    ∃ c : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • c = c) ∧ y-c*x ∈ Q^(2*w) := by
  obtain ⟨b,hb⟩ := expand hx hy.1 (over_ne p Q)
  obtain ⟨c,hc,hbc⟩ := lift_residue Q b
  refine ⟨c,hc,?_⟩
  have hmem : y-c*x ∈ Q^(w+1) := by
    have hm := Ideal.mul_mem_mul hx.1 hbc
    rw [← pow_succ] at hm
    convert (Q^(w+1)).add_mem hb hm using 1
    ring
  by_cases h0 : y-c*x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  obtain ⟨d,hd⟩ := sub_order (p := p) hs hidx hp.out.pos (by
    intro σ hσ
    rw [smul_sub,smul_mul',h σ hσ,h' σ hσ,hc σ]) hv
  have hlt : w < (multiplicity Q (Ideal.span {(y-c*x)})) :=
    lt_of_not_ge (fun hn => hv.2 (Ideal.pow_le_pow_right (Nat.succ_le_succ hn) hmem))
  have hd' : 2 ≤ d := by
    by_contra! hn
    have := Nat.mul_le_mul_left w (by omega : d ≤ 1)
    omega
  apply (exact_lower hv)
  rw [hd,mul_comm 2]
  exact Nat.mul_le_mul_left _ hd'

lemma constant (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hidx : p*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (hy : x^m-1 ∈ Q) :
    ∃ a : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • a = a) ∧ x-a ∈ Q^w ∧
      a^m-1 ∈ Q^(2*w) := by
  obtain ⟨a,ha,hxa⟩ := lift_residue Q x
  refine ⟨a,ha,point_order hs hidx (fun σ hσ => by rw [smul_sub,h σ hσ,ha σ]) hxa,?_⟩
  have hm : a^m-1 ∈ Q := by
    have h1 := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow x a m) hxa
    simpa using Q.sub_mem hy h1
  apply Ideal.pow_le_pow_right (show 2*w ≤ Q.ramificationIdx ℤ from
    hidx ▸ Nat.mul_le_mul_right w hp.out.two_le)
  exact fixed_high (p := p) (by intro σ;rw [smul_sub,smul_pow',smul_one,ha σ]) hm
end SunSimple

/- A peripheral root at a simple prime divisor yields a uniformizer. -/
namespace SunSimple
open SunTower SunNewton NumberField
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {n p m : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})] {x : 𝓞 L}

omit [NumberField L] hp in
lemma equations (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L)) :
    (n+1 = p*m → x*((x^m-1+1)^p-1) = p*m*(x-1)) ∧
    (n+2 = p*m → (x^m-1+1)^p-1 = p*m*(x-1)) := by
  constructor <;> intro h <;> rw [sub_add_cancel,← pow_mul,mul_comm m,← h,← Nat.cast_mul,← h]
  · rw [mul_sub,← pow_succ',hr];ring
  · rw [hr];push_cast;ring

lemma uniform (hm : ¬ p ∣ m) (hN : n+1 = p*m ∨ n+2 = p*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∉ Q) (hx' : 1-x ∉ Q) :
    ∃ w, 0 < w ∧ p*w = Q.ramificationIdx ℤ ∧ ((x^m-1) ∈ Q^w ∧ (x^m-1) ∉ Q^(w+1)) := by
  let e := Q.ramificationIdx ℤ
  have h0 := over_ne p Q
  have hxi : x-1 ∉ Q := fun h => hx' (by simpa using Q.neg_mem h)
  have ht := (exact_mul ((exact_mul (ram_exact (p := p) Q))
    (unit (show (m:𝓞 L) ∉ Q from mt (under_nat (p := p) Q).mp hm)) h0)) (unit hxi) h0
  rw [add_zero,add_zero] at ht
  have hv : (((x^m)^p-1) ∈ Q^e ∧ ((x^m)^p-1) ∉ Q^(e+1)) := by
    rcases hN with h|h
    · rw [← (equations hr).1 h,sub_add_cancel] at ht
      exact ((exact_div ht) (unit hx) h0).2
    rw [← (equations hr).2 h,sub_add_cancel] at ht
    exact ht
  have hd := exact_ord Q (show x^m-1 ≠ 0 from fun h =>
    (exact_nz hv) (by rw [sub_eq_zero.mp h,one_pow,sub_self]))
  have hpos : 0 < e := (exact_pos (ram_exact (p := p) Q)).mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hw : 0 < (multiplicity Q (Ideal.span {(x^m-1)})) := by
    apply (exact_pos hd).mpr
    obtain ⟨c,hc⟩ := expansion_p hp.out (x^m-1)
    rw [sub_add_cancel] at hc
    apply hQ.isPrime.mem_of_pow_mem p
    have hh := (exact_pos hv).mp hpos
    rw [hc] at hh
    exact (Q.add_mem_iff_left (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_right _ _ ((under_nat (p := p) Q).mpr (dvd_refl p))))).mp hh
  refine ⟨_,hw,?_,hd⟩
  rcases raise_step (p := p) (rfl : Q.ramificationIdx ℤ = e) hd hw hv with h|h|h <;>
    change p*(multiplicity Q (Ideal.span {(x^m-1)})) = e <;> omega
end SunSimple

/- Distinct peripheral classes cannot give isomorphic inertia orbits. -/
namespace SunSimple
open SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p n m : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

set_option maxHeartbeats 1000000 in
lemma twins (hm : ¬ p ∣ m) (hN : n+1 = p*m ∨ n+2 = p*m)
    (x : A → 𝓞 L) (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), x (σ • i) = σ.val • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i j : A) (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) (hj : x j ∉ Q) (hj' : 1-x j ∉ Q)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hfix : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ • j = j) :
    x i-x j ∈ Q := by
  let I := Q.inertia Gal(L/ℚ)
  obtain ⟨w,hw,hidx,hx⟩ := uniform hm hN (hr i) hi hi'
  obtain ⟨w',_,hidx',hy⟩ := uniform hm hN (hr j) hj hj'
  have hh := Nat.eq_of_mul_eq_mul_left hp.out.pos (hidx.trans hidx'.symm)
  subst w'
  have hmQ : (m:𝓞 L) ∉ Q := mt (under_nat (p := p) Q).mp hm
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hxi (σ : I) (h : σ • i = i) : σ.val • x i = x i := by rw [← he,h]
  have hxj (σ : I) (h : σ • i = i) : σ.val • x j = x j := by rw [← he,hfix σ h]
  obtain ⟨a,ha,hia,ha'⟩ := constant hs hidx hxi ((exact_pos hx).mp hw)
  obtain ⟨b,hb,hjb,hb'⟩ := constant hs hidx hxj ((exact_pos hy).mp hw)
  obtain ⟨c,hc,hc'⟩ := ratio hs hidx (fun σ h => by rw [smul_sub,smul_pow',hxi σ h,smul_one])
    (fun σ h => by rw [smul_sub,smul_pow',hxj σ h,smul_one]) hx hy
  have hia' : x i-a ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hia
  have hjb' : x j-b ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hjb
  have hau : a ∉ Q := fun h => hi (by simpa using Q.add_mem hia' h)
  have hbu : b-1 ∉ Q := fun h => hj' (by simpa using Q.neg_mem (Q.add_mem hjb' h))
  have h1 : (1:𝓞 L) ∉ Q := fun h => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h0 := over_ne p Q
  have hp' := ram_exact (p := p) Q
  have hab : a-b ∈ Q := by
    rcases hN with hn|hn
    · have h2 := formula_left h0 hp.out hp'.1 hidx hm' hmQ hia ha' rfl hx.1 ((equations (hr i)).1 hn)
      have h3 := formula_left h0 hp.out hp'.1 hidx hm' hmQ hjb hb' rfl hy.1 ((equations (hr j)).1 hn)
      have h4 := SunSimple.compare (ε := -1) (v := b) (b := a-1) h0 hp.out hp' hidx hmQ (by simpa using h1) hau
        hbu hx hw (by simpa [sub_eq_add_neg] using h2) (by simpa [sub_eq_add_neg] using h3)
        hc' (fixed_high (p := p) (fun σ => by
          simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      convert h4 using 1
      ring
    · have h2 := formula_right hp.out hp'.1 hm' hia ha' rfl hx.1 ((equations (hr i)).2 hn)
      have h3 := formula_right hp.out hp'.1 hm' hjb hb' rfl hy.1 ((equations (hr j)).2 hn)
      have h4 := SunSimple.compare (ε := 1) (v := 1) (b := a-1) h0 hp.out hp' hidx hmQ h1 h1
        hbu hx hw (by simpa using h2) (by simpa using h3) hc'
        (fixed_high (p := p) (fun σ => by simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      simpa using h4
  convert Q.sub_mem (Q.add_mem hia' hab) hjb' using 1
  ring
end SunSimple

/- A length-p orbit is the whole residue class. -/
namespace SunSimple
open SunResidue
open NumberField SunBlocks MulAction Polynomial Finset
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {A : Type}
    [Fintype A] [MulAction Gal(L/ℚ) A]

set_option maxHeartbeats 900000 in
omit [IsGalois ℚ L] in
lemma peripheral {n p m : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hm : ¬ p ∣ m) (hN : n+1 = p*m ∨ n+2 = p*m) (hc : Fintype.card A = n)
    (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L)) :
    let I := Q.inertia Gal(L/ℚ)
    ∀ i, (orbit I i).ncard = p → x i ∉ Q ∧ 1-x i ∉ Q ∧
      ∀ j, x i-x j ∈ Q → j ∈ orbit I i := by
  intro I
  let F := 𝓞 L ⧸ Q
  let : Field F := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let r (i : A) := f (x i)
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have hmQ : (m : 𝓞 L) ∉ Q := by
    intro h
    have h' : (m : ℤ) ∈ Ideal.span {(p : ℤ)} :=
      (Ideal.mem_of_liesOver Q _ (m : ℤ)).mpr (by simpa using h)
    exact hm (by exact_mod_cast Ideal.mem_span_singleton.mp h')
  have hpf : (p : F) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ
  have hmf : (m : F) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp hmQ
  have hx1 (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨d,hd⟩ := mod_factor f hpf hN hc x hx hx1 hr
  have hinv (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  intro i hi
  have hn (k : A) (hk : r k = 0) : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
    have ht := congrArg f (hr k)
    rw [map_pow,map_sub,map_mul,show f (x k) = 0 from hk,zero_pow (by omega),mul_zero,
      zero_sub,eq_neg_iff_add_eq_zero,zero_add] at ht
    exact Ideal.Quotient.eq_zero_iff_mem.mp ht
  have hi0 : r i ≠ 0 := by
    intro h0
    have hs : (orbit I i).Subsingleton := by
      have hz (k : A) (hk : k ∈ orbit I i) : i = k := by
        obtain ⟨σ,rfl⟩ := hk
        exact hx (unique_zero Q (Nat.succ_pos n) (hn i h0) _ _
          (Ideal.Quotient.eq_zero_iff_mem.mp h0)
          (Ideal.Quotient.eq_zero_iff_mem.mp ((hinv σ i).trans h0)) (hr i) (hr _))
      exact fun _ h _ h' => (hz _ h).symm.trans (hz _ h')
    have hh := Set.ncard_le_one_iff_subsingleton.mpr hs
    omega
  let T := univ.filter fun j => r j = r i
  have hsub : (orbit I i).toFinset ⊆ T := by
    intro j hj
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hj
    exact mem_filter.mpr ⟨mem_univ _,hinv σ i⟩
  rw [Set.ncard_eq_toFinset_card'] at hi
  have hle := card_le_card hsub
  have hv : eval (r i) (∏ j, (X - C (r j))) = 0 := by
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  change (∏ j, (X - C (r j))) * _ = _ at hd
  have ht := congrArg (eval (r i)) hd
  rw [eval_mul,hv,zero_mul,eval_mul,eval_pow,eval_X,eval_pow,eval_sub,
    eval_pow,eval_X,eval_one] at ht
  have hr' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ hi0)))
  have hcard : T.card = if r i = 1 then p-2 else p := cluster_card hp2 hmf r hd (r i) hi0 hr'
  have h1 : r i ≠ 1 := by intro h;rw [if_pos h] at hcard;omega
  rw [if_neg h1] at hcard
  refine ⟨mt Ideal.Quotient.eq_zero_iff_mem.mpr hi0,?_,?_⟩
  · intro h
    have hh := (Ideal.Quotient.eq_zero_iff_mem (I := Q)).mpr h
    rw [map_sub,map_one,sub_eq_zero] at hh
    exact h1 hh.symm
  intro j hj
  apply Set.mem_toFinset.mp
  rw [eq_of_subset_of_card_le hsub (by omega)]
  exact mem_filter.mpr ⟨mem_univ _,(Ideal.Quotient.eq.mpr hj).symm⟩
end SunSimple

/- All translates that meet a noncentral orbit are fixed by inertia. -/
namespace SunSimple
open SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p : ℕ} {a : A}

lemma one_point (hp : p.Prime) {C : Set A} (hC : IsBlock G C)
    (hc : (orbit G C).ncard = p) {i : A} (hi : i ∈ C) (ho : (orbit G i).ncard = p)
    {j : A} (hj : j ∈ C) (hij : j ∈ orbit G i) : i = j := by
  obtain ⟨hb,he⟩ := cut hC hi
  have hi' : i ∈ C ∩ orbit G i := ⟨hi,mem_orbit_self _⟩
  have h := orbit_sizes hi' Set.inter_subset_right hb
  rw [he,hc,ho] at h
  have h1 : (C ∩ orbit G i).ncard = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one];exact h.symm)
  exact Set.ncard_le_one_iff_subsingleton.mp h1.le hi' ⟨hj,hij⟩

lemma fixed_block (hp : p.Prime) (hp2 : 2 < p) (ha : (orbit G a).ncard = p-2)
    (hor : ∀ i ∉ orbit G a, (orbit G i).ncard = 1 ∨ (orbit G i).ncard = p)
    (htwin : ∀ i j : A, (orbit G i).ncard = p → (orbit G j).ncard = p →
      (∀ σ : G, σ • i = i → σ • j = j) → j ∈ orbit G i)
    {C : Set A} (hC : IsBlock G C) (hb : 1 < C.ncard)
    {i : A} (hi : i ∈ C) (hi' : i ∉ orbit G a) : (orbit G C).ncard = 1 := by
  have hd := orbit_dvd hC hi
  rcases hor i hi' with ho|ho
  · exact Nat.eq_one_of_dvd_one (ho ▸ hd)
  rw [ho] at hd
  refine ((Nat.dvd_prime hp).mp hd).resolve_right (fun he => ?_)
  have hj (j : A) (hj : j ∈ C) : i = j := by
    have hd' := orbit_dvd hC hj
    rw [he] at hd'
    have hne : j ∉ orbit G a := by
      intro h
      rw [orbit_eq_iff.mpr h,ha] at hd'
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd'
    have ho' := (hor j hne).resolve_left (fun h => hp.not_dvd_one (h ▸ hd'))
    apply one_point hp hC he hi ho hj
    apply htwin i j ho ho'
    intro σ h
    have hσ := hC.smul_eq_of_mem hi (by rw [h];exact hi)
    have hmem : σ • j ∈ C := hσ ▸ (show σ • j ∈ σ • C from Set.smul_mem_smul_set hj)
    exact (one_point hp hC he hj ho' hmem (mem_orbit j σ)).symm
  exact hb.not_ge (Set.ncard_le_one_iff_subsingleton.mpr
    (fun j h k h' => (hj j h).symm.trans (hj k h')))
end SunSimple

/- A nontrivial system would require two disjoint fixed blocks of incompatible sizes. -/
namespace SunSimple
open SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] [ht : IsPretransitive G A]
    {p : ℕ} {a : A}

set_option maxHeartbeats 700000 in
lemma force (I : Subgroup G) (hp : p.Prime) (hp3 : 3 < p)
    (ha : (orbit I a).ncard = p-2) (hc : p-2 < Nat.card A) (hn : ¬p ∣ Nat.card A)
    (hor : ∀ i ∉ orbit I a, (orbit I i).ncard = 1 ∨ (orbit I i).ncard = p)
    (hu : ∀ i j : A, (orbit I i).ncard = 1 → (orbit I j).ncard = 1 → i = j)
    (htwin : ∀ i j : A, (orbit I i).ncard = p → (orbit I j).ncard = p →
      (∀ σ : I, σ • i = i → σ • j = j) → j ∈ orbit I i)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) : B = Set.univ := by
  have hfixed := fun {C : Set A} (hC : IsBlock G C) (hb' : 1 < C.ncard) {i : A}
    (hi : i ∈ C) (hi' : i ∉ orbit I a) =>
      fixed_block hp (by omega) ha hor htwin hC.subgroup hb' hi hi'
  have all (T : Set A) (hT : IsBlock G T) (hb' : 1 < T.ncard) {i : A}
      (hi : i ∈ T) (hi' : i ∉ orbit I a) : a ∈ T := by
    have hst := hfixed hT hb' hi hi'
    by_contra hnT
    have hdis (j : A) (hj : j ∈ T) : j ∉ orbit I a := by
      rintro ⟨σ,rfl⟩
      exact hnT ((stable hst σ _).mp hj)
    have hz : ∃ z ∈ T, (orbit I z).ncard = 1 := by
      by_contra! hh
      have hd : p ∣ T.ncard := count T (stable hst)
        (fun j hj => (hor j (hdis j hj)).resolve_left (hh j hj))
      exact hn (hd.trans (hT.ncard_dvd_card ⟨i,hi⟩))
    obtain ⟨z,hz,hz'⟩ := hz
    have hrest (j : A) (hj : j ∉ orbit I a) (hj' : j ≠ z) : (orbit I j).ncard = p :=
      (hor j hj).resolve_left (fun h => hj' (hu j z h hz'))
    have hd : p ∣ (T \ {z}).ncard := by
      refine count _ ?_ (fun j hj => hrest j (hdis j hj.1) hj.2)
      intro σ j
      have hσ : σ • z = z := Set.ncard_le_one_iff_subsingleton.mp hz'.le
        (mem_orbit _ _) (mem_orbit_self _)
      have hf : σ • j = z ↔ j = z := by
        conv_lhs => rhs;rw [← hσ]
        exact (MulAction.injective σ).eq_iff
      simp only [Set.mem_sdiff,stable hst,Set.mem_singleton_iff,hf]
    have hcard := Set.ncard_sdiff_singleton_add_one hz
    have hlarge : p-2 < T.ncard := by
      have := Nat.le_of_dvd (by omega : 0 < (T \ {z}).ncard) hd
      omega
    obtain ⟨g,hg⟩ := ht.exists_smul_eq z a
    let C := g • T
    have hC : IsBlock G C := hT.translate g
    have haC : a ∈ C := ⟨z,hz,hg⟩
    have hzC : z ∉ C := fun h => hnT ((hT.smul_eq_of_nonempty ⟨z,h,hz⟩) ▸ haC)
    have hct : C.ncard = T.ncard := Set.ncard_smul_set _ _
    have hne : ¬ C ⊆ orbit I a := fun h => hlarge.not_ge
      (hct ▸ (Set.ncard_le_ncard h).trans ha.le)
    obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp hne
    have hst' := hfixed hC (by omega) hj hj'
    have hd' := main_orbit (by omega : 2 < p) ha haC hst'
      (fun k hk h => hrest k h (fun h' => hzC (h' ▸ hk)))
    have h3 : p ∣ 3 := by
      rw [show 3 = C.ncard+2 - (T \ {z}).ncard by omega]
      exact Nat.dvd_sub hd' hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp3 h3
  have hx : ∃ i, i ∉ orbit I a := by
    by_contra! h
    rw [Set.eq_univ_of_forall h,Set.ncard_univ] at ha
    omega
  obtain ⟨i,hi⟩ := hx
  obtain ⟨T,hT,hiT,hcard⟩ := translate_to hB hb i
  have hbt : 1 < T.ncard := by omega
  have hst := hfixed hT hbt hiT hi
  have hat := all T hT hbt hiT hi
  have htall : T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    by_cases hj : j ∈ orbit I a
    · obtain ⟨σ,rfl⟩ := hj
      exact (stable hst σ a).mpr hat
    obtain ⟨g,hg⟩ := ht.exists_smul_eq i j
    have hj' : j ∈ g • T := ⟨i,hiT,hg⟩
    have hg' := all _ (hT.translate g) (by rw [Set.ncard_smul_set];exact hbt) hj' hj
    exact (hT.smul_eq_of_nonempty ⟨a,hg',hat⟩) ▸ hj'
  rw [htall,Set.ncard_univ] at hcard
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ];exact hcard.le)
end SunSimple

/- Primitivity when a prime larger than three divides a neighbor exactly once. -/
namespace SunSimple
open SunPartitions SunNewton Finset
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise

set_option maxHeartbeats 1500000 in
theorem primitive {n p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : ¬p ∣ m)
    (hN : n+1 = p*m ∨ n+2 = p*m) (hlt : p-2 < n)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    MulAction.IsPreprimitive (MulAction.toPermHom f.Gal A).range A := by
  intro f A
  change Irreducible f at hi
  by_contra h
  let G := (toPermHom f.Gal A).range
  have ht : IsPretransitive G A := SunBlocks.gal_transitive f hi
  have hn : ∃ B : Set A, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! he
    exact h { toIsPretransitive := ht, isTrivialBlock_of_isBlock := fun {B} => he B }
  obtain ⟨B,hB,hnt⟩ := hn
  let L := f.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hc
  have hfull : IsPretransitive Gal(L/ℚ) A := by
    constructor
    intro a b
    obtain ⟨g,hg⟩ := ht.exists_smul_eq a b
    obtain ⟨σ,hσ⟩ := g.prop
    exact ⟨σ,show (toPermHom f.Gal A σ) a = b by rw [hσ]; exact hg⟩
  have hblock : IsBlock Gal(L/ℚ) B := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro σ
    exact hB.smul_eq_or_disjoint ⟨_,σ,rfl⟩
  have hb : 1 < B.ncard := by
    by_contra! h'
    exact hnt (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h'))
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,hz,ho⟩ := SunBlocks.reciprocal_data n
  let I := Q.inertia Gal(L/ℚ)
  have hp2 : 2 < p := by omega
  obtain ⟨a,ha,_,hor⟩ := SunResidue.clusters hp2 Q hm hN hc x hx he hr ho
  have hd : ¬p ∣ n := by
    intro hd
    rcases hN with h|h
    · exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp (h ▸ dvd_mul_right p m))
    · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp2
        ((Nat.dvd_add_right hd).mp (h ▸ dvd_mul_right p m))
  have hzero (i : A) (hi : (orbit I i).ncard = 1) : x i ∈ Q := by
    have hne : i ∉ orbit I a := by
      intro h'
      rw [orbit_eq_iff.mpr h',ha] at hi
      omega
    exact ((hor i hne).resolve_right (fun h' => hp.ne_one (h'.symm.trans hi))).1
  have huniq (i j : A) (hi : (orbit I i).ncard = 1) (hj : (orbit I j).ncard = 1) : i = j := by
    have hi' := hzero i hi
    have hn' : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
      have h1 := Ideal.pow_mem_of_mem Q hi' (n+2) (by omega)
      rw [hr] at h1
      have h2 := Q.sub_mem (Ideal.mul_mem_left Q (((n+1 : ℕ) : 𝓞 L)+1) hi') h1
      rwa [sub_sub_cancel] at h2
    exact hx (SunBlocks.unique_zero Q (Nat.succ_pos n) hn' _ _ hi' (hzero j hj) (hr i) (hr j))
  have hf := peripheral hp2 Q hm hN hc x hx he hr ho
  refine hnt (Or.inr (force I hp hp3 ha (by rwa [hnat]) (by rwa [hnat])
    (fun i hi => (hor i hi).imp_left And.right) huniq ?_ hblock hb))
  intro i j hi hj ht
  obtain ⟨hi0,hi1,hi2⟩ := hf i hi
  obtain ⟨hj0,hj1,_⟩ := hf j hj
  exact hi2 j (twins hm hN x (fun σ k => he σ.val k) hr i j hi0 hi1 hj0 hj1 hi ht)

end SunSimple

namespace SunLayer
open SunSimple SunNewton Finset
variable {R : Type} [CommRing R] {Q : Ideal R} {p e s w : ℕ} {x y : R}

lemma shift (hp : p.Prime) (a b : R) :
    ∃ c : R, a^p-b^p = (a-b)^p + p*(a-b)*(b^(p-1)+(a-b)*c) := by
  let z := a-b
  let f (k : ℕ) := z^k*b^(p-k)*(p.choose k : R)
  have h := taylor b z hp.two_le
  rw [show b+z=a by unfold z;ring] at h
  have hi : Icc 2 p = insert p (Ico 2 p) := by
    ext k
    simp only [mem_Icc,mem_insert,mem_Ico]
    have := hp.two_le
    omega
  have hd : (p:R)*z^2 ∣ ∑ k ∈ Ico 2 p, f k := by
    apply Finset.dvd_sum
    intro k hk
    obtain ⟨hk,hk'⟩ := mem_Ico.mp hk
    have hc : (p:R) ∣ (p.choose k:R) := by
      obtain ⟨t,ht⟩ := hp.dvd_choose_self (by omega) hk'
      exact ⟨t,by rw [ht,Nat.cast_mul]⟩
    unfold f
    rw [mul_comm _ (p.choose k : R)]
    exact mul_dvd_mul hc (dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _)
  obtain ⟨c,hc⟩ := hd
  refine ⟨c,?_⟩
  change ∑ k ∈ Icc 2 p, f k = _ at h
  rw [hi,sum_insert (by simp),hc,show f p = z^p by simp [f]] at h
  change _ = z^p + p*z*(b^(p-1)+z*c)
  linear_combination -h

lemma near_pow (hp : p.Prime) (he : (p:R) ∈ Q^e) (h : x-y ∈ Q^s) :
    x^p-y^p-(x-y)^p ∈ Q^(e+s) := by
  obtain ⟨c,hc⟩ := shift hp x y
  rw [hc,add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (mem_mul he h)

lemma pow_error (hp : p.Prime) (he : (p:R) ∈ Q^e) (h : x-y ∈ Q^s)
    (h1 : w ≤ p*s) (h2 : w ≤ e+s) : x^p-y^p ∈ Q^w := by
  have hh := Ideal.pow_le_pow_right h2 (near_pow hp he h)
  simpa using (Q^w).add_mem hh (Ideal.pow_le_pow_right h1 (mem_pow h p))

lemma pow_close (h : x-y ∈ Q^s) (m : ℕ) : x^m-y^m ∈ Q^s :=
  Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow x y m) h

lemma unit_diff (hx : x-1 ∈ Q^s) (m : ℕ) : x^m-1 ∈ Q^s := by
  simpa using pow_close hx m
end SunLayer

/- Leading term on an orbit of size p(p−1). -/
namespace SunLayer
open SunSimple SunNewton Finset
variable {R : Type} [CommRing R] {Q : Ideal R} {p e s w : ℕ} {x y : R}

lemma pow_improve (hx : x ∈ Q^w) (hy : y ∈ Q^w) (h : x-y ∈ Q^s) {m : ℕ}
    (hm : 2 ≤ m) : x^m-y^m ∈ Q^(s+w) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h1 := mem_mul (pow_close h l) hx
  have h2 := mem_mul h (Ideal.pow_mem_of_mem _ hy l (by omega))
  convert (Q^(s+w)).add_mem h1 h2 using 1
  rw [pow_succ,pow_succ]
  ring

lemma idx (hp : 3 < p) (hw : p*(p-1)*w = e) :
    2*w ≤ p*w ∧ 2*(p*w) ≤ e ∧ e = (p-1)*(p*w) ∧ e = p*((p-1)*w) := by
  have h : e = (p-1)*(p*w) := by rw [← hw];ring
  exact ⟨Nat.mul_le_mul_right w (by omega),h ▸ Nat.mul_le_mul_right _ (by omega),h,by rw [← hw];ring⟩

variable [IsDedekindDomain R] [hQ : Q.IsMaximal]

lemma first_high (hp : p.Prime) (hp3 : 3 < p) (he : (p:R) ∈ Q^e)
    (hw : p*(p-1)*w = e) (h0 : Q ≠ ⊥) (hx : ((x-1) ∈ Q^w ∧ (x-1) ∉ Q^(w+1))) (h : 0 < w) :
    ((x^p-1) ∈ Q^(p*w) ∧ (x^p-1) ∉ Q^((p*w)+1)) := by
  have hle := (idx hp3 hw).2.1
  have ht := near_pow hp he hx.1
  rw [one_pow] at ht
  have hv := (exact_add_hi ((exact_pow hx) h0 p)) (Ideal.pow_le_pow_right (by omega : p*w+1 ≤ e+w) ht)
  simpa using hv

lemma leading (hp : p.Prime) (hp3 : 3 < p) (he : (p:R) ∈ Q^e)
    (hw : p*(p-1)*w = e) (h0 : Q ≠ ⊥) (hx : ((x-1) ∈ Q^w ∧ (x-1) ∉ Q^(w+1))) (h : 0 < w)
    (hx2 : x^(p^2)-1 ∈ Q^(2*e)) :
    (x-1)^(p*(p-1)) + (p:R) ∈ Q^(e+2*w) := by
  let v := x^p-1
  have hv : (v ∈ Q^(p*w) ∧ v ∉ Q^((p*w)+1)) := first_high hp hp3 he hw h0 hx h
  obtain ⟨h1,h2,_,_⟩ := idx hp3 hw
  have ht : v^(p-1)+(p:R) ∈ Q^(e+2*w) := by
    apply cancel h0 hv
    have h3 := raise hp he hv.1
    rw [show v+1=x^p by unfold v;ring,← pow_mul,← sq] at h3
    have h4 := (Q^(e+2*(p*w))).sub_mem (Ideal.pow_le_pow_right
      (by omega : e+2*(p*w) ≤ 2*e) hx2) h3
    apply Ideal.pow_le_pow_right (by omega : p*w+(e+2*w) ≤ e+2*(p*w))
    rw [sub_sub_cancel] at h4
    rw [mul_add,← pow_succ',Nat.sub_add_cancel hp.pos,mul_comm v]
    exact h4
  have hm : v-(x-1)^p ∈ Q^(e+w) := by simpa [v] using near_pow hp he hx.1
  have hh := pow_improve hv.1 (mem_pow hx.1 p) hm (show 2 ≤ p-1 by omega)
  rw [← pow_mul] at hh
  convert (Q^(e+2*w)).sub_mem ht (Ideal.pow_le_pow_right
    (by omega : e+2*w ≤ e+w+p*w) hh) using 1
  ring
end SunLayer

/- Propagate a close pair through both p-th powers. -/
namespace SunLayer
open SunSimple SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p e w : ℕ} {x y : R}

lemma back (hp : p.Prime) (h0 : Q ≠ ⊥) (he : ((p:R) ∈ Q^e ∧ (p:R) ∉ Q^(e+1)))
    (hy : y-1 ∈ Q) (h : x-y ∈ Q) (h' : (x-y)^p ∈ Q^(2*e)) (ht : x^p-y^p ∈ Q^(2*e)) :
    x-y ∈ Q^e := by
  obtain ⟨c,hc⟩ := shift hp x y
  let u := y^(p-1)+(x-y)*c
  have hu : u-1 ∈ Q := by
    have h1 := Ideal.mem_of_dvd Q (sub_dvd_pow_sub_pow y 1 (p-1)) hy
    rw [one_pow] at h1
    convert Q.add_mem h1 (Ideal.mul_mem_right c Q h) using 1
    unfold u
    ring
  have hu' : u ∉ Q := by
    intro hh
    have h1 := Q.sub_mem hh hu
    rw [sub_sub_cancel] at h1
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  rw [hc] at ht
  have hm : (p:R)*(x-y)*u ∈ Q^(2*e) := ((Q^(2*e)).add_mem_iff_right h').mp ht
  apply cancel h0 ((exact_mul he) (unit hu') h0)
  rw [add_zero,← two_mul,mul_right_comm]
  exact hm

omit [IsDedekindDomain R] hQ in
lemma final_step (hp : p.Prime) (hp3 : 3 < p) (he : (p:R) ∈ Q^e)
    (hw : p*(p-1)*w = e) (hy : y-1 ∈ Q^(2*w)) (h : x-y ∈ Q^e) :
    x^p-y^p-p*(x-y) ∈ Q^(2*e+2*w) := by
  obtain ⟨_,h2,_,_⟩ := idx hp3 hw
  have h1 := (idx hp3 hw).1
  have ht : 3*e ≤ p*e := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨c,hc⟩ := shift hp x y
  have hu : y^(p-1)+(x-y)*c-1 ∈ Q^(2*w) := by
    convert (Q^(2*w)).add_mem (unit_diff hy (p-1)) (Ideal.mul_mem_right c _
      (Ideal.pow_le_pow_right (by omega : 2*w ≤ e) h)) using 1
    ring
  rw [hc]
  have hm := mem_mul (mem_mul he h) hu
  rw [← two_mul] at hm
  convert (Q^(2*e+2*w)).add_mem (Ideal.pow_le_pow_right (by omega : 2*e+2*w ≤ p*e)
    (mem_pow h p)) hm using 1
  ring

lemma double_shift (hp : p.Prime) (hp3 : 3 < p) (he : ((p:R) ∈ Q^e ∧ (p:R) ∉ Q^(e+1)))
    (hw : p*(p-1)*w = e) (h0 : Q ≠ ⊥) (hw0 : 0 < w)
    (hy : y^p-1 ∈ Q^(p*w)) (h : x-y ∈ Q^(2*w))
    (ht : x^(p^2)-y^(p^2) ∈ Q^(2*e)) :
    x-y ∈ Q^((p-1)*w) ∧ x^(p^2)-y^(p^2)-p*(x-y)^p ∈ Q^(2*e+2*w) := by
  obtain ⟨h1,h2,_,h3⟩ := idx hp3 hw
  have hd : x^p-y^p ∈ Q^(2*(p*w)) :=
    pow_error hp he.1 h (by rw [mul_left_comm]) (by omega)
  have hdp : (x^p-y^p)^p ∈ Q^(2*e) := by
    have hh := Nat.mul_le_mul_left p (Nat.mul_le_mul_right w (Nat.sub_le p 1))
    apply Ideal.pow_le_pow_right _ (mem_pow hd p)
    rw [mul_left_comm p 2]
    omega
  rw [sq,pow_mul x,pow_mul y] at ht ⊢
  have hy0 : y^p-1 ∈ Q := by simpa using Ideal.pow_le_pow_right (by omega : 1 ≤ p*w) hy
  have hd0 : x^p-y^p ∈ Q := by simpa using Ideal.pow_le_pow_right (by omega : 1 ≤ 2*(p*w)) hd
  have hde := back hp h0 he hy0 hd0 hdp ht
  have hm := near_pow hp he.1 h
  have hzp := (Q^e).sub_mem hde (Ideal.pow_le_pow_right (by omega : e ≤ e+2*w) hm)
  rw [sub_sub_cancel] at hzp
  constructor
  · by_cases hz : x-y = 0
    · simp [hz]
    have hz' := exact_ord Q hz
    apply (exact_lower hz')
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← h3]
    exact le_of_not_gt (fun hlt => ((exact_pow hz') h0 p).2
      (Ideal.pow_le_pow_right (by omega : p*(multiplicity Q (Ideal.span {(x-y)}))+1 ≤ e) hzp))
  have h4 := final_step hp hp3 he.1 hw (Ideal.pow_le_pow_right h1 hy) hde
  have h5 := mem_mul he.1 hm
  rw [← add_assoc,← two_mul] at h5
  convert (Q^(2*e+2*w)).add_mem h4 h5 using 1
  ring
end SunLayer

/- Approximation in a field corresponding to an arbitrary inertia orbit. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s w k m : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}

include p in
lemma rounded_point (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (hx : x ∈ Q^(k*w+1)) : x ∈ Q^((k+1)*w) := by
  by_cases h0 : x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  obtain ⟨d,hd⟩ := sub_order (p := p) hs hidx hs0 h hv
  have hlt : k*w < (multiplicity Q (Ideal.span {x})) :=
    lt_of_not_ge (fun hn => hv.2 (Ideal.pow_le_pow_right (Nat.succ_le_succ hn) hx))
  have hk : k < d := by
    by_contra! h'
    exact hlt.not_ge (by rw [hd,mul_comm];exact Nat.mul_le_mul_right _ h')
  apply (exact_lower hv)
  rw [hd,mul_comm w]
  exact Nat.mul_le_mul_right _ hk

include p in
lemma approx (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : (x ∈ Q^(k*w) ∧ x ∉ Q^((k*w)+1))) (hy : y ∈ Q^(k*w)) :
    ∃ c : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • c = c) ∧ y-c*x ∈ Q^((k+1)*w) := by
  obtain ⟨b,hb⟩ := expand hx hy (over_ne p Q)
  obtain ⟨c,hc,hbc⟩ := lift_residue Q b
  refine ⟨c,hc,rounded_point (p := p) hs hidx hs0 (fun σ hσ => ?_) ?_⟩
  · rw [smul_sub,smul_mul',h σ hσ,h' σ hσ,hc σ]
  have hm := Ideal.mul_mem_mul hx.1 hbc
  rw [← pow_succ] at hm
  convert (Q^(k*w+1)).add_mem hb hm using 1
  ring

include p in
lemma anchor (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 2 ≤ s)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (hy : x^m-1 ∈ Q) :
    ∃ a : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • a = a) ∧ x-a ∈ Q^w ∧
      a^m-1 ∈ Q^(2*w) := by
  obtain ⟨a,ha,hxa⟩ := lift_residue Q x
  refine ⟨a,ha,?_,?_⟩
  · simpa using rounded_point (p := p) (k := 0) hs hidx (by omega)
      (x := x-a) (fun σ hσ => by rw [smul_sub,h σ hσ,ha σ]) (by simpa)
  have hm : a^m-1 ∈ Q := by
    have h1 := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow x a m) hxa
    simpa using Q.sub_mem hy h1
  apply Ideal.pow_le_pow_right (show 2*w ≤ Q.ramificationIdx ℤ from
    hidx ▸ Nat.mul_le_mul_right w hs0)
  exact fixed_high (p := p) (by intro σ;rw [smul_sub,smul_pow',smul_one,ha σ]) hm
end SunLayer

/- The leading ratio for two large orbits lies in the prime field. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] {P : Ideal R} {a b : R} {w k p : ℕ}

lemma pow_scale (ha : a ∈ P^w) (hb : b ∈ P^w) (hd : a-b ∈ P^(w+1)) (k : ℕ) :
    a^k-b^k ∈ P^(k*w+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mem_mul ih ha
    have h2 := mem_mul (mem_pow hb k) hd
    rw [show k*w+1+w = (k+1)*w+1 by ring] at h1
    rw [show k*w+(w+1) = (k+1)*w+1 by ring] at h2
    convert (P^((k+1)*w+1)).add_mem h1 h2 using 1
    rw [pow_succ,pow_succ]
    ring

lemma prime_field {F : Type} [Field F] [hp : Fact p.Prime] [CharP F p]
    (z : F) (hz : z^(p*(p-1)) = 1) : ∃ c : ℕ, (c:F) = z ∧ (c:F) ≠ 0 := by
  have h : z^(p-1) = 1 := by
    have h' : (z^(p-1)-1)^p = 0 := by
      rw [sub_pow_char,one_pow,← pow_mul,mul_comm (p-1),hz,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h')
  have h1 : z^p = z := by
    calc
      _ = z^(p-1+1) := by rw [Nat.sub_add_cancel hp.out.pos]
      _ = _ := by rw [pow_succ,h,one_mul]
  obtain ⟨i,hi⟩ := (mem_bot_iff_intCast p F).mp ((Subfield.mem_bot_iff_pow_eq_self F p).mpr h1)
  obtain ⟨c,hc⟩ := ZMod.natCast_zmod_surjective (i : ZMod p)
  have hc' := congrArg (ZMod.castHom (m := p) dvd_rfl F) hc
  rw [map_natCast,map_intCast,hi] at hc'
  refine ⟨c,hc',?_⟩
  rw [hc']
  intro h0
  have := hp.out.two_le
  rw [h0,zero_pow (by omega : p-1 ≠ 0)] at h
  exact zero_ne_one h

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}

lemma scale (hp3 : 3 < p) (hw : 0 < w)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p*(p-1))
    (hidx : p*(p-1)*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : ((x-1) ∈ Q^w ∧ (x-1) ∉ Q^(w+1))) (hy : ((y-1) ∈ Q^w ∧ (y-1) ∉ Q^(w+1)))
    (hx2 : x^(p^2)-1 ∈ Q^(2*Q.ramificationIdx ℤ))
    (hy2 : y^(p^2)-1 ∈ Q^(2*Q.ramificationIdx ℤ)) :
    ∃ c : ℕ, (c : 𝓞 L) ∉ Q ∧ (y-1)-(c:𝓞 L)*(x-1) ∈ Q^(2*w) := by
  let e := Q.ramificationIdx ℤ
  let D := p*(p-1)
  have hs0 : 0 < D := Nat.mul_pos hp.out.pos (by omega)
  have h0 := over_ne p Q
  obtain ⟨u,hu⟩ := expand hx hy.1 h0
  have hxu : u*(x-1) ∈ Q^w := Ideal.mul_mem_left _ _ hx.1
  have hpow := pow_scale hy.1 hxu hu D
  rw [mul_pow,show D*w=e from hidx] at hpow
  have hl := leading hp.out hp3 (ram_exact (p := p) Q).1 hidx h0 hx hw hx2
  have hl' := leading hp.out hp3 (ram_exact (p := p) Q).1 hidx h0 hy hw hy2
  have ht : (x-1)^D*(u^D-1) ∈ Q^(e+1) := by
    have hm := (Q^(e+1)).sub_mem (Ideal.pow_le_pow_right (by omega : e+1 ≤ e+2*w)
      ((Q^(e+2*w)).sub_mem hl' hl)) hpow
    convert hm using 1
    unfold D
    ring
  have hxe := (exact_pow hx) h0 D
  rw [show D*w=e from hidx] at hxe
  have hz : u^D-1 ∈ Q := by simpa using cancel (w := 1) h0 hxe ht
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mk Q
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
  have hqu : (q u)^D = 1 := by
    rw [← map_pow,← map_one q,Ideal.Quotient.eq]
    exact hz
  obtain ⟨c,hc,hc'⟩ := prime_field (p := p) _ hqu
  rw [← map_natCast q] at hc hc'
  refine ⟨c,mt Ideal.Quotient.eq_zero_iff_mem.mpr hc',?_⟩
  have hm := Ideal.mul_mem_mul hx.1 (Ideal.Quotient.eq.mp hc)
  rw [← pow_succ] at hm
  have hr : y-1-(c:𝓞 L)*(x-1) ∈ Q^(1*w+1) := by
    rw [one_mul]
    convert (Q^(w+1)).sub_mem hu hm using 1
    ring
  apply rounded_point (p := p) (k := 1) hs hidx hs0 _ hr
  intro σ hσ
  have hn : σ.val • (c : 𝓞 L) = (c : 𝓞 L) := by
    clear hc hc' hr hm
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.cast_succ,smul_add,smul_one,ih]
  simp only [smul_sub,smul_mul',smul_one,h σ hσ,h' σ hσ,hn]
end SunLayer

/- Two large-orbit uniformizers in one local extension agree to first order
after raising one to an integer power. The remaining error is unramified. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}

set_option maxHeartbeats 1300000 in
theorem pair (hp3 : 3 < p) (hw : 0 < w)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p*(p-1))
    (hidx : p*(p-1)*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : ((x-1) ∈ Q^w ∧ (x-1) ∉ Q^(w+1))) (hy : ((y-1) ∈ Q^w ∧ (y-1) ∉ Q^(w+1)))
    (hx2 : x^(p^2)-1 ∈ Q^(2*Q.ramificationIdx ℤ))
    (hy2 : y^(p^2)-1 ∈ Q^(2*Q.ramificationIdx ℤ)) :
    ∃ (c d : 𝓞 L), c ∉ Q ∧ (∀ σ : Q.inertia Gal(L/ℚ), σ.val • c = c ∧ σ.val • d = d) ∧
      (y-1)-c*(x-1) ∈ Q^(2*w) ∧
      (y^(p^2)-1)-c*(x^(p^2)-1)-(p:𝓞 L)^2*d ∈ Q^(2*Q.ramificationIdx ℤ+2*w) := by
  let e := Q.ramificationIdx ℤ
  have h0 := over_ne p Q
  have he := ram_exact (p := p) Q
  obtain ⟨h1,h2,_,h4⟩ := idx hp3 hidx
  obtain ⟨c,hc,hxy⟩ := scale hp3 hw hs hidx h h' hx hy hx2 hy2
  have hcfix (σ : Q.inertia Gal(L/ℚ)) : σ.val • (c : 𝓞 L) = (c : 𝓞 L) := by
    clear hc hxy
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.cast_succ,smul_add,smul_one,ih]
  have hz : y-x^c ∈ Q^(2*w) := by
    have ht := linear 1 hx.1 c
    rw [add_sub_cancel,one_pow,one_pow,mul_one] at ht
    convert (Q^(2*w)).sub_mem hxy ht using 1
    ring
  have hv := first_high hp.out hp3 he.1 hidx h0 hx hw
  have hx' : (x^c)^p-1 ∈ Q^(p*w) := by
    rw [← pow_mul,mul_comm c,pow_mul x]
    exact unit_diff hv.1 c
  have ht : y^(p^2)-(x^c)^(p^2) ∈ Q^(2*e) := by
    rw [← pow_mul,mul_comm c,pow_mul x]
    convert (Q^(2*e)).sub_mem hy2 (unit_diff hx2 c) using 1
    ring
  obtain ⟨hz',hδ⟩ := double_shift hp.out hp3 he hidx h0 hw hx' hz ht
  obtain ⟨a,ha,ha'⟩ := approx (p := p) hs hidx (Nat.mul_pos hp.out.pos (by omega))
    (fun σ hσ => by rw [smul_pow',smul_sub,h σ hσ,smul_one])
    (fun σ hσ => by rw [smul_sub,h' σ hσ,smul_pow',h σ hσ]) ((exact_pow hx) h0 (p-1)) hz'
  rw [Nat.sub_add_cancel hp.out.pos] at ha'
  have h5 : e+2*w ≤ p*(p*w) := by
    have h6 : p*w = (p-1)*w+w := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp.out.pos]
    unfold e
    rw [h6,mul_add,← h4]
    omega
  have hb := pow_error hp.out he.1 ha' h5 (by unfold e;omega)
  rw [mul_pow,← pow_mul,mul_comm (p-1) p] at hb
  have hl := leading hp.out hp3 he.1 hidx h0 hx hw hx2
  have hd : (y-x^c)^p + (p:𝓞 L)*a^p ∈ Q^(e+2*w) := by
    convert (Q^(e+2*w)).add_mem hb (Ideal.mul_mem_left _ (a^p) hl) using 1
    ring
  have hlast := linear 1 hx2 c
  rw [add_sub_cancel,one_pow,one_pow,mul_one,← pow_mul,mul_comm (p^2),pow_mul x] at hlast
  have hlast' := Ideal.pow_le_pow_right
    (by unfold e;omega : 2*e+2*w ≤ 2*(2*Q.ramificationIdx ℤ)) hlast
  have hd' := mem_mul he.1 hd
  change _ ∈ Q^(e+(e+2*w)) at hd'
  rw [← add_assoc,← two_mul] at hd'
  refine ⟨c,-(a^p),hc,fun σ => ⟨hcfix σ,by rw [smul_neg,smul_pow',ha]⟩,hxy,?_⟩
  convert (Q^(2*e+2*w)).add_mem ((Q^(2*e+2*w)).add_mem hδ hd') hlast' using 1
  ring
end SunLayer

/- The unramified ambiguity disappears on comparison of linear terms. -/
namespace SunLayer
open SunSimple SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p m e w : ℕ} {x y a b c d u v u' v' Y Z : R}

lemma determinant (h0 : Q ≠ ⊥) (he : ((p:R) ∈ Q^e ∧ (p:R) ∉ Q^(e+1))) (hw : 0 < w)
    (hx : (x ∈ Q^w ∧ x ∉ Q^(w+1))) (hc : c ∉ Q)
    (ha : u*Y-(p:R)^2*(m*(a-1)+v*x) ∈ Q^(2*e+2*w))
    (hb : u'*Z-(p:R)^2*(m*(b-1)+v'*y) ∈ Q^(2*e+2*w))
    (h1 : y-c*x ∈ Q^(2*w))
    (h2 : Z-c*Y-(p:R)^2*d ∈ Q^(2*e+2*w))
    (hf : u*(m*(b-1))-c*u'*(m*(a-1))-u*u'*d ∈ Q →
      u*(m*(b-1))-c*u'*(m*(a-1))-u*u'*d ∈ Q^(2*w)) :
    u*v'-u'*v ∈ Q := by
  let J := Q^(2*e+2*w)
  let K := Q^(2*w)
  let t := u*(m*(b-1))-c*u'*(m*(a-1))-u*u'*d
  have h3 : t + (u*v'-u'*v)*c*x ∈ K := by
    apply cancel h0 ((exact_pow he) h0 2)
    have hh := J.sub_mem (J.add_mem (Ideal.mul_mem_left J (u*u') h2)
      (Ideal.mul_mem_left J (c*u') ha)) (Ideal.mul_mem_left J u hb)
    have hh' := Ideal.mul_mem_left J (u*v') (mem_mul ((exact_pow he) h0 2).1 h1)
    convert J.sub_mem hh hh' using 1
    unfold t
    ring
  have ht : t ∈ K := by
    apply hf
    have h' := Ideal.pow_le_pow_right (by omega : 1 ≤ 2*w) h3
    rw [pow_one] at h'
    exact (Q.add_mem_iff_left (Ideal.mul_mem_left Q _ ((exact_pos hx).mp hw))).mp h'
  have h4 := (K.add_mem_iff_right ht).mp h3
  have h5 : (u*v'-u'*v)*c ∈ Q^w := by
    apply cancel h0 hx
    rw [mul_comm x,← two_mul]
    exact h4
  have h6 : (u*v'-u'*v)*c ∈ Q := by
    simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) h5
  exact (Ideal.IsPrime.mem_or_mem inferInstance h6).resolve_right hc

lemma left (h0 : Q ≠ ⊥) (he : ((p:R) ∈ Q^e ∧ (p:R) ∉ Q^(e+1))) (hm : 0 < m) (hx : x ∉ Q)
    (hw : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w)) (hy : x^m-1 ∈ Q^w)
    (h : x*Y = (p:R)^2*m*(x-1)) :
    a*Y-(p:R)^2*(m*(a-1)+1*(x^m-1)) ∈ Q^(2*e+2*w) := by
  apply cancel h0 (unit hx)
  rw [zero_add]
  have ht := linear_x hm hw ha (rfl : x^m-1 = x^m-1)
  have hh := mem_mul hw hy
  rw [← two_mul] at hh
  rw [mul_sub,← mul_assoc x,mul_comm x a,mul_assoc a,h]
  convert mem_mul ((exact_pow he) h0 2).1 ((Q^(2*w)).sub_mem ht hh) using 1
  ring

lemma right (h0 : Q ≠ ⊥) (he : ((p:R) ∈ Q^e ∧ (p:R) ∉ Q^(e+1))) (hm : 0 < m)
    (hw : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (h : Y = (p:R)^2*m*(x-1)) :
    1*Y-(p:R)^2*(m*(a-1)+a*(x^m-1)) ∈ Q^(2*e+2*w) := by
  rw [h]
  convert mem_mul ((exact_pow he) h0 2).1 (linear_x hm hw ha (rfl : x^m-1 = x^m-1)) using 1
  ring
end SunLayer

/- For valuation two, isomorphic large inertia orbits lie in the same residue class. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}

omit [IsGalois ℚ L] [NumberField L] hp in
lemma equations (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L)) :
    (n+1 = p^2*m → x*((x^m)^(p^2)-1) = (p:𝓞 L)^2*m*(x-1)) ∧
    (n+2 = p^2*m → (x^m)^(p^2)-1 = (p:𝓞 L)^2*m*(x-1)) := by
  constructor <;> intro h <;> rw [← pow_mul,mul_comm m,← h,← Nat.cast_pow,← Nat.cast_mul,← h]
  · rw [mul_sub,← pow_succ',hr];ring
  · rw [hr];push_cast;ring

omit [IsGalois ℚ L] in
lemma high_value (hN : n+1 = p^2*m ∨ n+2 = p^2*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∉ Q) : (x^m)^(p^2)-1 ∈ Q^(2*Q.ramificationIdx ℤ) := by
  have h0 := over_ne p Q
  have hh := ((exact_pow (ram_exact (p := p) Q)) h0 2).1
  have ht := Ideal.mul_mem_right (x-1) _ (Ideal.mul_mem_right (m:𝓞 L) _ hh)
  rcases hN with h|h
  · rw [← (equations hr).1 h] at ht
    apply cancel h0 (unit hx)
    rw [zero_add]
    exact ht
  rw [(equations hr).2 h]
  exact ht

omit [IsGalois ℚ L] [Q.IsMaximal] in
lemma invariant_nat (m : ℕ) (σ : Q.inertia Gal(L/ℚ)) : σ.val • (m:𝓞 L) = (m:𝓞 L) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ,smul_add,smul_one,ih]

set_option maxHeartbeats 1400000 in
theorem high_twin (hp3 : 3 < p) (hm : 0 < m) (hN : n+1 = p^2*m ∨ n+2 = p^2*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hr' : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hx0 : x ∉ Q) (hy0 : y ∉ Q) (hw : 0 < w)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p*(p-1))
    (hidx : p*(p-1)*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : ((x^m-1) ∈ Q^w ∧ (x^m-1) ∉ Q^(w+1))) (hy : ((y^m-1) ∈ Q^w ∧ (y^m-1) ∉ Q^(w+1))) : x-y ∈ Q := by
  have h0 := over_ne p Q
  have he := ram_exact (p := p) Q
  obtain ⟨c,d,hc,hfix,h1,h2⟩ := pair hp3 hw hs hidx
    (fun σ hσ => by rw [smul_pow',h σ hσ]) (fun σ hσ => by rw [smul_pow',h' σ hσ]) hx hy
    (high_value hN hr hx0) (high_value hN hr' hy0)
  have hs0 : 2 ≤ p*(p-1) := by nlinarith [Nat.sub_add_cancel hp.out.pos]
  obtain ⟨a,ha,hxa,ha'⟩ := anchor (p := p) hs hidx hs0 h ((exact_pos hx).mp hw)
  obtain ⟨b,hb,hyb,hb'⟩ := anchor (p := p) hs hidx hs0 h' ((exact_pos hy).mp hw)
  have hh (z : 𝓞 L) (hz : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • z = z) (hm : z ∈ Q) :
      z ∈ Q^(2*w) :=
    Ideal.pow_le_pow_right (hidx ▸ Nat.mul_le_mul_right w hs0) (fixed_high (p := p) hz hm)
  have hab : a-b ∈ Q := by
    rcases hN with hn|hn
    · have hl := left h0 he hm hx0 hxa ha' hx.1 ((equations hr).1 hn)
      have hl' := left h0 he hm hy0 hyb hb' hy.1 ((equations hr').1 hn)
      have hd := determinant h0 he hw hx hc hl hl' h1 h2 (hh _ (by
        intro σ
        simp only [smul_sub,smul_mul',smul_one,ha σ,hb σ,(hfix σ).1,(hfix σ).2,invariant_nat]))
      simpa using hd
    · have hl := right h0 he hm hxa ha' ((equations hr).2 hn)
      have hl' := right h0 he hm hyb hb' ((equations hr').2 hn)
      have hd := determinant h0 he hw hx hc hl hl' h1 h2 (hh _ (by
        intro σ
        simp only [smul_sub,smul_mul',smul_one,ha σ,hb σ,(hfix σ).1,(hfix σ).2,invariant_nat]))
      simpa using Q.neg_mem hd
  have hxa' : x-a ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hxa
  have hyb' : y-b ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hyb
  convert Q.sub_mem (Q.add_mem hxa' hab) hyb' using 1
  ring
end SunLayer

/- A second lift changes the first-layer equation only beyond the linear term. -/
namespace SunLayer
open SunSimple SunTower SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p m e w : ℕ} {x y a u : R}

lemma peel (h0 : Q ≠ ⊥) (hp : p.Prime) (hp3 : 3 < p) (he : ((p:R) ∈ Q^e ∧ (p:R) ∉ Q^(e+1)))
    (hw : p*w = e) (hy : y ∈ Q^w)
    (h : u*((y+1)^(p^2)-1) = (p:R)^2*m*(x-1)) :
    u*((y+1)^p-1)-p*m*(x-1) ∈ Q^(e+2*w) := by
  have h2 : 2*w ≤ e := hw ▸ Nat.mul_le_mul_right w hp.two_le
  let v := (y+1)^p-1
  have hv : v ∈ Q^e := by
    simpa using pow_error hp he.1 (x := y+1) (y := 1) (s := w) (by simpa) hw.ge (by omega : e ≤ e+w)
  have hh := raise hp he.1 hv
  rw [show v+1=(y+1)^p by unfold v;ring,← pow_mul,← sq] at hh
  have h3 : e+2*e ≤ p*e := by
    have := Nat.mul_le_mul_right e (show 3 ≤ p by omega)
    omega
  have h4 := (Q^(e+2*e)).add_mem hh (Ideal.pow_le_pow_right h3 (mem_pow hv p))
  have h5 := Ideal.mul_mem_left _ u h4
  apply cancel h0 he
  apply Ideal.pow_le_pow_right (by omega : e+(e+2*w) ≤ e+2*e)
  have h6 : u*((y+1)^(p^2)-1) = (p:R)^2*m*(x-1) := h
  convert (Q^(e+2*e)).neg_mem h5 using 1
  change (p:R) * (u*v-p*m*(x-1)) = _
  linear_combination h6

lemma low_left (h0 : Q ≠ ⊥) (hp : p.Prime) (hp3 : 3 < p) (he : ((p:R) ∈ Q^e ∧ (p:R) ∉ Q^(e+1))) (hw : p*w = e)
    (hm : 0 < m) (hm' : (m:R) ∉ Q) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : x*((y+1)^(p^2)-1) = (p:R)^2*m*(x-1)) :
    a*y^p - (p:R)*(a-1)*(m-y) ∈ Q^(e+2*w) := by
  let J := Q^(e+2*w)
  have ht := linear_x hm hu ha hy
  have ht' : (m:R)*(x-a)-x*y ∈ Q^(2*w) := by
    have h := mem_mul hu hy'
    rw [← two_mul] at h
    convert (Q^(2*w)).sub_mem ht h using 1
    ring
  have hr := Ideal.mul_mem_left _ x (raise hp he.1 hy')
  rw [mul_sub] at hr
  have hr := J.sub_mem hr (peel h0 hp hp3 he hw hy' hx)
  have h1 : x*y^p-(p:R)*m*(a-1) ∈ J := by
    convert J.sub_mem (mem_mul he.1 ht') hr using 1
    ring
  have hpow := mem_pow hy' p
  rw [hw] at hpow
  apply cancel (w := e+2*w) h0 (unit hm')
  rw [zero_add]
  convert J.sub_mem (Ideal.mul_mem_left _ ((m:R)-y) h1) (mem_mul hpow ht') using 1
  ring

lemma low_right (h0 : Q ≠ ⊥) (hp : p.Prime) (hp3 : 3 < p) (hw : p*w = e) (he : ((p:R) ∈ Q^e ∧ (p:R) ∉ Q^(e+1)))
    (hm : 0 < m) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : (y+1)^(p^2)-1 = (p:R)^2*m*(x-1)) :
    y^p - (p:R)*(a-1)*(m+y) ∈ Q^(e+2*w) := by
  have ht := linear_x hm hu ha hy
  have hr := raise hp he.1 hy'
  have hpeel := peel (x := x) (m := m) (u := 1) h0 hp hp3 he hw hy' (by rw [one_mul];exact hx)
  rw [one_mul] at hpeel
  have hr := (Q^(e+2*w)).sub_mem hr hpeel
  convert (Q^(e+2*w)).sub_mem (mem_mul he.1 ht) hr using 1
  ring
end SunLayer

/- Distinct peripheral classes cannot give isomorphic inertia orbits. -/
namespace SunLayer
open SunSimple
open SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p n m : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

set_option maxHeartbeats 1000000 in
lemma low_twin (hp3 : 3 < p) (hm : ¬ p ∣ m) (hN : n+1 = p^2*m ∨ n+2 = p^2*m)
    (x : A → 𝓞 L) (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), x (σ • i) = σ.val • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i j : A) (hi : x i ∉ Q) (hj' : 1-x j ∉ Q)
    {w : ℕ} (hw : 0<w) (hidx : p*w = Q.ramificationIdx ℤ)
    (hx : ((x i^m-1) ∈ Q^w ∧ (x i^m-1) ∉ Q^(w+1))) (hy : ((x j^m-1) ∈ Q^w ∧ (x j^m-1) ∉ Q^(w+1)))
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hfix : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ • j = j) :
    x i-x j ∈ Q := by
  let I := Q.inertia Gal(L/ℚ)
  have hmQ : (m:𝓞 L) ∉ Q := mt (under_nat (p := p) Q).mp hm
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hxi (σ : I) (h : σ • i = i) : σ.val • x i = x i := by rw [← he,h]
  have hxj (σ : I) (h : σ • i = i) : σ.val • x j = x j := by rw [← he,hfix σ h]
  obtain ⟨a,ha,hia,ha'⟩ := constant hs hidx hxi ((exact_pos hx).mp hw)
  obtain ⟨b,hb,hjb,hb'⟩ := constant hs hidx hxj ((exact_pos hy).mp hw)
  obtain ⟨c,hc,hc'⟩ := ratio hs hidx (fun σ h => by rw [smul_sub,smul_pow',hxi σ h,smul_one])
    (fun σ h => by rw [smul_sub,smul_pow',hxj σ h,smul_one]) hx hy
  have hia' : x i-a ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hia
  have hjb' : x j-b ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hjb
  have hau : a ∉ Q := fun h => hi (by simpa using Q.add_mem hia' h)
  have hbu : b-1 ∉ Q := fun h => hj' (by simpa using Q.neg_mem (Q.add_mem hjb' h))
  have h1 : (1:𝓞 L) ∉ Q := fun h => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h0 := over_ne p Q
  have hp' := ram_exact (p := p) Q
  have hab : a-b ∈ Q := by
    rcases hN with hn|hn
    · have h2 := low_left h0 hp.out hp3 hp' hidx hm' hmQ hia ha' rfl hx.1 (by rw [sub_add_cancel]; exact (SunLayer.equations (hr i)).1 hn)
      have h3 := low_left h0 hp.out hp3 hp' hidx hm' hmQ hjb hb' rfl hy.1 (by rw [sub_add_cancel]; exact (SunLayer.equations (hr j)).1 hn)
      have h4 := SunSimple.compare (ε := -1) (v := b) (b := a-1) h0 hp.out hp' hidx hmQ (by simpa using h1) hau
        hbu hx hw (by simpa [sub_eq_add_neg] using h2) (by simpa [sub_eq_add_neg] using h3)
        hc' (fixed_high (p := p) (fun σ => by
          simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      convert h4 using 1
      ring
    · have h2 := low_right h0 hp.out hp3 hidx hp' hm' hia ha' rfl hx.1 (by rw [sub_add_cancel]; exact (SunLayer.equations (hr i)).2 hn)
      have h3 := low_right h0 hp.out hp3 hidx hp' hm' hjb hb' rfl hy.1 (by rw [sub_add_cancel]; exact (SunLayer.equations (hr j)).2 hn)
      have h4 := SunSimple.compare (ε := 1) (v := 1) (b := a-1) h0 hp.out hp' hidx hmQ h1 h1
        hbu hx hw (by simpa using h2) (by simpa using h3) hc'
        (fixed_high (p := p) (fun σ => by simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      simpa using h4
  convert Q.sub_mem (Q.add_mem hia' hab) hjb' using 1
  ring
end SunLayer

/- The two possible orders of a root in a peripheral residue class. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

omit [IsGalois ℚ L] in
lemma descend {d : ℕ} (hd : 0 < d) (h : ((x^p-1) ∈ Q^d ∧ (x^p-1) ∉ Q^(d+1))) :
    0 < (multiplicity Q (Ideal.span {(x-1)})) ∧ ((x-1) ∈ Q^((multiplicity Q (Ideal.span {(x-1)}))) ∧ (x-1) ∉ Q^(((multiplicity Q (Ideal.span {(x-1)})))+1)) := by
  have hx := exact_ord Q (show x-1 ≠ 0 from fun hz =>
    (exact_nz h) (by rw [sub_eq_zero.mp hz,one_pow,sub_self]))
  refine ⟨(exact_pos hx).mpr ?_,hx⟩
  obtain ⟨c,hc⟩ := expansion_p hp.out (x-1)
  rw [sub_add_cancel] at hc
  apply hQ.isPrime.mem_of_pow_mem p
  have hh := (exact_pos h).mp hd
  rw [hc] at hh
  exact (Q.add_mem_iff_left (Ideal.mul_mem_right _ _
    (Ideal.mul_mem_right _ _ ((under_nat (p := p) Q).mpr (dvd_refl p))))).mp hh

omit [IsGalois ℚ L] in
lemma orders (hm : ¬ p ∣ m) (hN : n+1 = p^2*m ∨ n+2 = p^2*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∉ Q) (hx' : 1-x ∉ Q) :
    ∃ w, 0 < w ∧ ((x^m-1) ∈ Q^w ∧ (x^m-1) ∉ Q^(w+1)) ∧
      (p*(p-1)*w = Q.ramificationIdx ℤ ∨ p*w = Q.ramificationIdx ℤ) := by
  let e := Q.ramificationIdx ℤ
  have h0 := over_ne p Q
  have hxi : x-1 ∉ Q := fun h => hx' (by simpa using Q.neg_mem h)
  have ht := (exact_mul ((exact_mul ((exact_pow (ram_exact (p := p) Q)) h0 2))
    (unit (show (m:𝓞 L) ∉ Q from mt (under_nat (p := p) Q).mp hm)) h0)) (unit hxi) h0
  rw [add_zero,add_zero] at ht
  have hv : (((x^m)^(p^2)-1) ∈ Q^(2*e) ∧ ((x^m)^(p^2)-1) ∉ Q^((2*e)+1)) := by
    rcases hN with h|h
    · rw [← (SunLayer.equations hr).1 h] at ht
      exact ((exact_div ht) (unit hx) h0).2
    rw [← (SunLayer.equations hr).2 h] at ht
    exact ht
  rw [sq p,pow_mul (x^m)] at hv
  have hpos : 0 < e := (exact_pos (ram_exact (p := p) Q)).mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  obtain ⟨ht',ht⟩ := descend (by omega) hv
  obtain ⟨hd',hd⟩ := descend ht' ht
  have he : Q.ramificationIdx ℤ = e := rfl
  let t := (multiplicity Q (Ideal.span {((x^m)^p-1)}))
  have htop : t = e ∨ p*t = t+e ∧ t ≤ e := by
    have hh := Nat.mul_le_mul_right t hp.out.two_le
    change 2*t ≤ p*t at hh
    rcases raise_step he ht ht' hv with h|h|h <;> unfold t at * <;> omega
  have ht'' : p*(multiplicity Q (Ideal.span {(x^m-1)})) = t := by
    rcases raise_step he hd hd' ht with h|h|h <;> unfold t at * <;> omega
  refine ⟨_,hd',hd,?_⟩
  rcases htop with h|h
  · exact Or.inr (ht''.trans h)
  left
  rw [mul_comm p (p-1),mul_assoc,ht'',Nat.sub_mul,one_mul,he]
  omega
end SunLayer

/- Inertia at a prime occurring exactly twice. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

open Polynomial Finset SunResidue
set_option maxHeartbeats 800000 in
omit [IsGalois ℚ L] [NumberField L] [MulAction Gal(L/ℚ) A] in
lemma counts (hp3 : 3 < p) (hm : ¬p ∣ m) (hN : n+1 = p^2*m ∨ n+2 = p^2*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∉ Q) :
    {j | x i-x j ∈ Q}.ncard = if 1-x i ∈ Q then p^2-2 else p^2 := by
  let F := 𝓞 L ⧸ Q
  let : Field F := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let r (j : A) := f (x j)
  have hpf : (p : F) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl p))
  have hmf : (m : F) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (mt (under_nat (p := p) Q).mp hm)
  let : CharP F p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
  rw [sq,mul_assoc] at hN
  obtain ⟨d,hd⟩ := mod_factor f hpf hN hc x hx hu hr
  have hp2 : 2 < p^2 := by nlinarith
  have hd' : (∏ j, (X - C (r j))) * (X - 1)^2 = X^d * ((X : F[X])^m - 1)^(p^2) := by
    rw [sq p,pow_mul ((X : F[X])^m - 1),sub_pow_char ((X : F[X])^m) 1,one_pow,← pow_mul,mul_comm m]
    exact hd
  have hv : eval (r i) (∏ j, (X - C (r j))) = 0 := by
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have hi0 : r i ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hi
  have ht := congrArg (eval (r i)) hd'
  rw [eval_mul,hv,zero_mul,eval_mul,eval_pow,eval_X,eval_pow,eval_sub,
    eval_pow,eval_X,eval_one] at ht
  have hr' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ hi0)))
  have hcard := cluster_card hp2 hmf r hd' (r i) hi0 hr'
  have h1 : 1-x i ∈ Q ↔ r i = 1 := by rw [← Ideal.Quotient.eq, map_one]; exact eq_comm
  have hs : {j | x i-x j ∈ Q} = ↑(univ.filter fun j => r j = r i) := by
    ext j
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,mem_filter,mem_univ,true_and,← Ideal.Quotient.eq]
    exact eq_comm
  rw [hs,Set.ncard_coe_finset,hcard]
  simp only [h1]
end SunLayer

/- Inertia at a prime occurring exactly twice. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

open Finset
omit [IsGalois ℚ L] [NumberField L] hp in
lemma slope (hm : ¬ p ∣ m) (hx : x ∉ Q) (hy : x-y ∈ Q) :
    (∑ k ∈ range m, x^k * y^(m-1-k)) ∉ Q := by
  let f := Ideal.Quotient.mk Q
  have hx' : f x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hm' : f m ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp (mt (under_nat (p := p) Q).mp hm)
  intro h
  have h' : f (∑ k ∈ range m, x^k * y^(m-1-k)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  have he : f x = f y := Ideal.Quotient.eq.mpr hy
  simp only [map_sum,map_mul,map_pow,← he,geom_sum₂_self,← map_natCast f] at h'
  exact mul_ne_zero hm' (pow_ne_zero _ hx') h'

omit [IsGalois ℚ L] [Q.IsMaximal] [NumberField L] [Fintype A] in
lemma prod_lower (s : Finset A) (v : A → 𝓞 L) (h : ∀ j ∈ s, v j ∈ Q^w) :
    (∏ j ∈ s, v j) ∈ Q^(s.card*w) := by
  have ht := Ideal.prod_mem_prod (I := fun _ => Q^w) (x := v) h
  rwa [prod_const,← pow_mul,mul_comm w] at ht

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] in
lemma crowded (hp3 : 3 < p) (hm : ¬ p ∣ m) (ha : ((n+2)*(n+1)).factorization p = 2)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∉ Q) (hc' : {j | x i-x j ∈ Q}.ncard = p^2)
    (hw : 0 < w) (hidx : p*w = Q.ramificationIdx ℤ)
    (hl : ∀ j, x i-x j ∈ Q → x j^m-1 ∈ Q^w) : False := by
  let T := {j | x i-x j ∈ Q}.toFinset
  have hiT : i ∈ T := by simp [T]
  have hd (j : A) (hj : j ∈ T.erase i) : x i-x j ∈ Q^w := by
    have hij : x i-x j ∈ Q := by simpa [T] using (mem_erase.mp hj).2
    apply cancel (w := w) (over_ne p Q) (unit (slope hm hi hij))
    rw [zero_add,geom_sum₂_mul]
    simpa using (Q^w).sub_mem (hl i (by simp)) (hl j hij)
  have ht := prod_lower _ (fun j => x i-x j) hd
  have ht' : (T.erase i).card = p^2-1 := by
    rw [card_erase_of_mem hiT,← hc',Set.ncard_eq_toFinset_card']
  rw [ht'] at ht
  have hv := Ideal.mem_of_dvd _ (prod_dvd_prod_of_subset _ (univ.erase i) (fun j => x i-x j)
    (erase_subset_erase _ (subset_univ T))) ht
  have hh := Ideal.mul_mem_left _ (x i*(x i-1)) hv
  rw [SunTower.identity hc x hx hu hr i] at hh
  have he := nat_exact (p := p) Q (by positivity : (n+2)*(n+1) ≠ 0)
  rw [ha,← hidx,← mul_assoc] at he
  exact he.2 (Ideal.pow_le_pow_right (Nat.mul_lt_mul_of_pos_right
    (by
        have : 2*p+1 < p^2 := by nlinarith
        omega : 2*p < p^2-1) hw) hh)
end SunLayer

/- Inertia at a prime occurring exactly twice. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

section
variable {G B : Type} [Group G] [Finite B] [MulAction G B] {T : Set B} {a b : B} {D : ℕ}

omit [Finite B] in
lemma rest (hs : ∀ i ∈ T, orbit G i ⊆ T) (hb : b ∈ T) (hn : b ∉ orbit G a) :
    orbit G b ⊆ T \ orbit G a := by
  intro j hj
  refine ⟨hs b hb hj,fun h => hn ?_⟩
  rw [← orbit_eq_iff,← orbit_eq_iff.mpr hj]
  exact orbit_eq_iff.mpr h

omit hp in
lemma partition_two (hp : 0 < p) (hD : p < D) (hc : T.ncard = D+p)
    (hs : ∀ i ∈ T, orbit G i ⊆ T)
    (ho : ∀ i ∈ T, p ≤ (orbit G i).ncard)
    (ha : a ∈ T) (hd : D ∣ (orbit G a).ncard) (hi : b ∈ T) :
    ((orbit G b).ncard = D ∨ (orbit G b).ncard = p) ∧
      ∀ j ∈ T, (orbit G j).ncard = (orbit G b).ncard → j ∈ orbit G b := by
  have hd' : (orbit G a).ncard = D := by
    have h1 := Set.ncard_le_ncard (hs a ha)
    obtain ⟨k,hk⟩ := hd
    have h2 := ho a ha
    have : k ≤ 1 := by
      by_contra! h
      have := Nat.mul_le_mul_left D (show 2 ≤ k by omega)
      omega
    interval_cases k <;> simp_all
  have hr := Set.ncard_sdiff_add_ncard_of_subset (hs a ha)
  have hlow (j : B) (hj : j ∈ T) (hn : j ∉ orbit G a) : orbit G j = T \ orbit G a :=
    Set.eq_of_subset_of_ncard_le (rest hs hj hn) (by have := ho j hj; omega)
  have hiff (j : B) (hj : j ∈ T) : (orbit G j).ncard = D ↔ j ∈ orbit G a := by
    refine ⟨fun h => ?_, fun h => by rw [orbit_eq_iff.mpr h,hd']⟩
    by_contra hn
    rw [hlow j hj hn] at h
    omega
  by_cases hb : b ∈ orbit G a
  · rw [orbit_eq_iff.mpr hb,hd']
    exact ⟨Or.inl rfl,fun j hj => (hiff j hj).mp⟩
  rw [hlow b hi hb]
  refine ⟨Or.inr (by omega),fun j hj he => ⟨hj,fun h => ?_⟩⟩
  have := (hiff j hj).mpr h
  omega
end
end SunLayer

/- Inertia at a prime occurring exactly twice. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

lemma arithmetic (hm : ¬p ∣ m) (hN : n+1 = p^2*m ∨ n+2 = p^2*m) :
    (p ∣ n+1 ∨ p ∣ n+2) ∧ ((n+2)*(n+1)).factorization p = 2 := by
  have hd : p ∣ p^2*m := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have hf : (p^2*m).factorization p = 2 := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero)
      (by rintro rfl;simp at hm),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hm,
      add_zero,hp.out.factorization_pow,Finsupp.single_eq_same]
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
  rcases hN with h|h
  · have hd' : p ∣ n+1 := h ▸ hd
    have hnd : ¬p ∣ n+2 := fun ha => hp.out.not_dvd_one ((Nat.dvd_add_right hd').mp ha)
    exact ⟨Or.inl hd',by rw [Nat.factorization_eq_zero_of_not_dvd hnd,zero_add,h,hf]⟩
  have hd' : p ∣ n+2 := h ▸ hd
  have hnd : ¬p ∣ n+1 := fun ha => hp.out.not_dvd_one ((Nat.dvd_add_right ha).mp hd')
  exact ⟨Or.inr hd',by rw [Nat.factorization_eq_zero_of_not_dvd hnd,add_zero,h,hf]⟩

omit [IsGalois ℚ L] [Q.IsMaximal] [Fintype A] in
lemma orbit_close (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    {j : A} (hj : j ∈ orbit (Q.inertia Gal(L/ℚ)) i) : x j-x i ∈ Q := by
  obtain ⟨σ,rfl⟩ := hj
  rw [show x (σ • i) = σ.val • x i from he _ _]
  exact σ.prop _

include p in
lemma orbit_width {D : ℕ} (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hw : 0 < w) (hx : ((x i^m-1) ∈ Q^w ∧ (x i^m-1) ∉ Q^(w+1))) (hi : D*w = Q.ramificationIdx ℤ) :
    D ∣ (orbit (Q.inertia Gal(L/ℚ)) i).ncard := by
  have hh := orbit_order p Q (fun j => x j^m - 1) (by
    intro σ j;rw [he,smul_sub,smul_pow',smul_one]) i hx
  rw [← hi] at hh
  exact Nat.dvd_of_mul_dvd_mul_right hw hh

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] in
lemma large (hp3 : 3 < p) (hm : ¬ p ∣ m) (hN : n+1 = p^2*m ∨ n+2 = p^2*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) :
    ∃ j, x i-x j ∈ Q ∧ ∃ w, 0 < w ∧ ((x j^m-1) ∈ Q^w ∧ (x j^m-1) ∉ Q^(w+1)) ∧ p*(p-1)*w = Q.ramificationIdx ℤ := by
  by_contra! h
  have hc' := counts hp3 hm hN hc x hx hu hr i hi
  rw [if_neg hi'] at hc'
  obtain ⟨w,hw,hxw,hidx⟩ := orders hm hN (hr i) hi hi'
  have hidx := hidx.resolve_left (fun h' => h i (by simp) w hw hxw h')
  apply crowded hp3 hm (arithmetic hm hN).2 hc x hx hu hr i hi hc' hw hidx
  intro j hj
  have hj0 : x j ∉ Q := fun h' => hi (by simpa using Q.add_mem hj h')
  have hj1 : 1-x j ∉ Q := fun h' => hi' (by simpa using Q.sub_mem h' hj)
  obtain ⟨v,hv,hy,hidx'⟩ := orders hm hN (hr j) hj0 hj1
  have hidx' := hidx'.resolve_left (fun h' => h j hj v hv hy h')
  rw [Nat.eq_of_mul_eq_mul_left hp.out.pos (hidx.trans hidx'.symm)]
  exact hy.1
end SunLayer

/- Inertia at a prime occurring exactly twice. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

set_option maxHeartbeats 900000 in
lemma peripheral (hp3 : 3 < p) (hm : ¬ p ∣ m) (hN : n+1 = p^2*m ∨ n+2 = p^2*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) :
    let I := Q.inertia Gal(L/ℚ)
    ((orbit I i).ncard = p*(p-1) ∨ (orbit I i).ncard = p) ∧
    (∃ w, 0 < w ∧ ((x i^m-1) ∈ Q^w ∧ (x i^m-1) ∉ Q^(w+1)) ∧ (orbit I i).ncard*w = Q.ramificationIdx ℤ) ∧
    ∀ j, x i-x j ∈ Q → (orbit I j).ncard = (orbit I i).ncard → j ∈ orbit I i := by
  intro I
  let T := {j | x i-x j ∈ Q}
  have hc' : T.ncard = p*(p-1)+p := by
    rw [show p*(p-1)+p = p^2 by rw [Nat.mul_sub,mul_one,sq,Nat.sub_add_cancel
      (Nat.le_mul_of_pos_right p hp.out.pos)]]
    exact (counts hp3 hm hN hc x hx hu hr i hi).trans (if_neg hi')
  have hs (j : A) (hj : j ∈ T) : orbit I j ⊆ T := by
    intro k hk
    change x i-x j ∈ Q at hj
    change x i-x k ∈ Q
    simpa using Q.sub_mem hj (orbit_close x he hk)
  have ho (j : A) (hj : j ∈ T) : p ≤ (orbit I j).ncard := by
    change x i-x j ∈ Q at hj
    have hj0 : x j ∉ Q := fun h' => hi (by simpa using Q.add_mem hj h')
    have hj1 : 1-x j ∉ Q := fun h' => hi' (by simpa using Q.sub_mem h' hj)
    exact Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩)
      (away (arithmetic hm hN).1 x he hr j hj0 hj1)
  obtain ⟨j,hj,w,hw,hy,hidx⟩ := large hp3 hm hN hc x hx hu hr i hi hi'
  have hd := orbit_width (p := p) x he hw hy hidx
  have hD : p < p*(p-1) := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p-1) hp.out.pos
  have hsp (k : A) (hk : k ∈ T) := partition_two hp.out.pos hD hc' hs ho hj hd hk
  have hiT : i ∈ T := by simp [T]
  obtain ⟨hh,hh'⟩ := hsp i hiT
  refine ⟨hh,?_,hh'⟩
  rcases hh with hiD|hip
  · have hjD := (hsp j hj).1.resolve_right (fun h =>
      hD.not_ge (Nat.le_of_dvd hp.out.pos (h ▸ hd)))
    have hij : i ∈ orbit I j := (hsp j hj).2 i hiT (hiD.trans hjD.symm)
    refine ⟨w,hw,?_,hiD ▸ hidx⟩
    obtain ⟨σ,rfl⟩ := hij
    simpa only [smul_sub,smul_pow',smul_one,show x (σ • j) = σ.val • x j from he _ _] using exact_smul σ hy
  obtain ⟨v,hv,hy',hh⟩ := orders hm hN (hr i) hi hi'
  have hh := hh.resolve_left (fun h => hD.not_ge (Nat.le_of_dvd hp.out.pos
    (by have := orbit_width (p := p) x he hv hy' h; rwa [hip] at this)))
  exact ⟨v,hv,hy',by rw [hip,hh]⟩
end SunLayer

/- Inertia at a prime occurring exactly twice. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

set_option maxHeartbeats 900000 in
lemma profile (hp3 : 3 < p) (hm : ¬ p ∣ m) (hN : n+1 = p^2*m ∨ n+2 = p^2*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∉ Q) (hsize : (orbit (Q.inertia Gal(L/ℚ)) i).ncard ≠ p-2) :
    let I := Q.inertia Gal(L/ℚ)
    ((orbit I i).ncard = p → 1-x i ∉ Q) ∧
    ((orbit I i).ncard = p*(p-1) ∨ (orbit I i).ncard = p) ∧
    (∃ w, 0 < w ∧ ((x i^m-1) ∈ Q^w ∧ (x i^m-1) ∉ Q^(w+1)) ∧ (orbit I i).ncard*w = Q.ramificationIdx ℤ) ∧
    ∀ j, x i-x j ∈ Q → (orbit I j).ncard = (orbit I i).ncard → j ∈ orbit I i := by
  intro I
  by_cases h : 1-x i ∈ Q
  case neg => exact ⟨fun _ => h, SunLayer.peripheral hp3 hm hN hc x hx hu he hr i hi h⟩
  have ha : ((n+2)*(n+2-1)).factorization p = 2 := by
    rw [show n+2-1=n+1 by omega]
    exact (arithmetic hm hN).2
  have h2 : 2 < p := by omega
  obtain ⟨b,hb,hb'⟩ := SunNewton.level_orbit h2 ha hc x hx hu he hr (show 1 < 2 by decide) Q
  simp only [one_ne_zero,if_false,pow_one] at hb hb'
  have central (k : A) (hk : 1-x k ∈ Q) (hk' : (orbit I k).ncard ≠ p-2) : k ∈ orbit I b := by
    have hw := exact_ord Q (sub_ne_zero.mpr (hu k).symm)
    obtain ⟨r,hr',hv⟩ := root_order h2 ha rfl (hr k) hw ((exact_pos hw).mpr hk)
    interval_cases r
    · obtain ⟨a,ha,ha'⟩ := SunNewton.level_orbit h2 ha hc x hx hu he hr (show 0 < 2 by decide) Q
      exact (hk' ((congrArg Set.ncard (orbit_eq_iff.mpr ((ha' k).mpr hv))).trans ha)).elim
    exact (hb' k).mpr (by simpa using hv)
  have hi' := central i h hsize
  have hD : (orbit I i).ncard = p*(p-1) := (congrArg Set.ncard (orbit_eq_iff.mpr hi')).trans hb
  have hD' : p < p*(p-1) := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p-1) hp.out.pos
  refine ⟨fun h' => (by omega : False).elim,Or.inl hD,?_,?_⟩
  · have ht := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    refine ⟨_,(exact_pos ht).mpr h,?_,by rw [hD]; exact (hb' i).mp hi'⟩
    have hh := (exact_mul (unit (slope hm hi (by simpa using Q.neg_mem h : x i-1 ∈ Q)))) (flip ht) (over_ne p Q)
    rwa [geom_sum₂_mul,one_pow,zero_add] at hh
  intro j hj hj'
  rw [orbit_eq_iff.mpr hi']
  exact central j (by simpa using Q.add_mem h hj) (hj' ▸ hsize)
end SunLayer

/- Inertia at a prime occurring exactly twice. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

open Finset
omit [IsGalois ℚ L] in
include p in
lemma first_order (hx : (x ∈ Q^w ∧ x ∉ Q^(w+1))) (hy : y ∈ Q^w)
    (σ : Q.inertia Gal(L/ℚ)) (hσ : σ.val • x = x) :
    y-σ.val • y ∈ Q^(w+1) := by
  obtain ⟨b,hb⟩ := expand hx hy (over_ne p Q)
  have ht := SunLift.preserves σ _ hb
  rw [smul_sub,smul_mul',hσ] at ht
  have hh := Ideal.mul_mem_mul hx.1 (σ.prop b)
  rw [← pow_succ] at hh
  convert (Q^(w+1)).sub_mem ((Q^(w+1)).sub_mem hb ht) hh using 1
  ring

omit [IsGalois ℚ L] [NumberField L] [Q.IsMaximal] [MulAction Gal(L/ℚ) A] [Fintype A] in
lemma tight (S : Finset A) (v : A → 𝓞 L)
    (hv : ∀ i ∈ S, v i ∈ Q^w) (ht : ((∏ i ∈ S, v i) ∈ Q^(S.card*w) ∧ (∏ i ∈ S, v i) ∉ Q^((S.card*w)+1)))
    (i : A) (hi : i ∈ S) : v i ∉ Q^(w+1) := by
  intro h
  have hh := mem_mul h (prod_lower (S.erase i) v (fun j hj => hv j (mem_erase.mp hj).2))
  rw [mul_prod_erase _ _ hi,show w+1+(S.erase i).card*w = S.card*w+1 by
    conv_rhs => rw [← card_erase_add_one hi]
    ring] at hh
  exact ht.2 hh

set_option maxHeartbeats 700000 in
include p in
lemma action {s t : ℕ} {S : Set A} {j : A}
    (ht : S.ncard = t) (htp : ¬ p ∣ t) (ht0 : 0 < t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ k ∈ S, ((y k) ∈ Q^w ∧ (y k) ∉ Q^(w+1))) (hj : j ∈ S)
    (hi : ((y i) ∈ Q^w ∧ (y i) ∉ Q^(w+1))) (σ : Q.inertia Gal(L/ℚ)) (hσ : σ • i = i)
    (hσ' : σ • j ∈ S) : σ • j = j := by
  have hd := inner (p := p) ht htp ht0 hsize hidx hs hw y he hy hj
  let T := S.toFinset.erase j
  have ht' : T.card = t-1 := by
    rw [card_erase_of_mem (Set.mem_toFinset.mpr hj),← ht,Set.ncard_eq_toFinset_card']
  rw [← ht'] at hd
  have hl (k : A) (hk : k ∈ T) : y j-y k ∈ Q^w :=
    (Q^w).sub_mem (hy j hj).1 (hy k (Set.mem_toFinset.mp (mem_erase.mp hk).2)).1
  by_contra hn
  apply tight T (fun k => y j-y k) hl hd (σ • j) (mem_erase.mpr ⟨hn,Set.mem_toFinset.mpr hσ'⟩)
  rw [he]
  exact first_order (p := p) hi (hy j hj).1 σ (by rw [← he,hσ])
end SunLayer

/- Inertia at a prime occurring exactly twice. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

section
variable {G B : Type} [Group G] [Fintype B] [MulAction G B] {C : Set B} {a : B}

lemma mass (hC : IsBlock G C) (ha : a ∈ C) :
    (orbit G a).ncard = (orbit G C).ncard * (C ∩ orbit G a).ncard := by
  obtain ⟨hb,he⟩ := cut hC ha
  have ha' : a ∈ C ∩ orbit G a := ⟨ha,mem_orbit_self _⟩
  rw [← he]
  exact orbit_sizes ha' Set.inter_subset_right hb

lemma small_cut {r : ℕ} (hC : IsBlock G C) (ha : a ∈ C)
    (hs : p ∣ (orbit G C).ncard) (ho : (orbit G a).ncard = p*r) :
    (C ∩ orbit G a).ncard ∣ r := by
  apply Nat.dvd_of_mul_dvd_mul_left hp.out.pos
  rw [← ho,mass hC ha]
  exact Nat.mul_dvd_mul_right hs _

lemma length (hC : IsBlock G C) (ha : a ∈ C)
    (hs : p ∣ (orbit G C).ncard) (ho : (orbit G a).ncard = p*(p-1) ∨ (orbit G a).ncard = p) :
    ¬ p ∣ (C ∩ orbit G a).ncard := by
  intro hd
  rcases ho with h|h
  · exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.out.one_lt)
      (Nat.sub_lt hp.out.pos (by decide)) (hd.trans (small_cut hC ha hs h))
  exact hp.out.not_dvd_one (hd.trans (small_cut hC ha hs (r := 1) (by simpa)))
end

set_option maxHeartbeats 800000 in
lemma same {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C)
    (hs : p ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard)
    {j : A} (hi : i ∈ C) (hj : j ∈ C)
    (ho : (orbit (Q.inertia Gal(L/ℚ)) j).ncard = p*(p-1) ∨
          (orbit (Q.inertia Gal(L/ℚ)) j).ncard = p)
    (hidx : (orbit (Q.inertia Gal(L/ℚ)) j).ncard*w = Q.ramificationIdx ℤ) (hw : 0 < w)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hxi : ((x i^m-1) ∈ Q^w ∧ (x i^m-1) ∉ Q^(w+1))) (hxj : ((x j^m-1) ∈ Q^w ∧ (x j^m-1) ∉ Q^(w+1)))
    (σ : Q.inertia Gal(L/ℚ)) (hσ : σ • i = i) : σ • j = j := by
  let I := Q.inertia Gal(L/ℚ)
  let S := C ∩ orbit I j
  have hj' : j ∈ S := ⟨hj,mem_orbit_self _⟩
  have ht0 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,hj'⟩
  have hs0 : 0 < (orbit I C).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩
  have he' (σ : I) (k : A) : x (σ • k)^m-1 = σ.val • (x k^m-1) := by
    rw [smul_sub,smul_pow',smul_one,show x (σ • k) = σ.val • x k from he _ _]
  rw [mass hC hj,mul_assoc] at hidx
  refine action (p := p) (S := S) rfl (length hC hj hs ho) ht0 (cut hC hj).2 hidx
    hs0 hw (fun k => x k^m-1) he' ?_ hj' hxi σ hσ ?_
  · rintro k ⟨_,τ,rfl⟩
    rw [he']
    exact exact_smul τ hxj
  · have hfix := hC.smul_eq_of_mem hi (by rw [hσ];exact hi)
    exact ⟨hfix ▸ (show σ • j ∈ σ • C from Set.smul_mem_smul_set hj),mem_orbit j σ⟩
end SunLayer

/- A block orbit of length divisible by the full wild part meets a central layer in a singleton. -/
namespace SunLayer
open SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p n a j w : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

set_option maxHeartbeats 900000 in
lemma center_cut (hp : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : 0 < j) (hj' : j < a)
    (i : A) (ho : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hf : ∀ k, k ∈ orbit (Q.inertia Gal(L/ℚ)) i ↔ p^j*(p-1)*(multiplicity Q (Ideal.span {(1-x k)})) = Q.ramificationIdx ℤ)
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C) (hi : i ∈ C)
    (hs : p^j ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard) :
    (C ∩ orbit (Q.inertia Gal(L/ℚ)) i).ncard ≤ 1 := by
  by_contra! hlt
  let I := Q.inertia Gal(L/ℚ)
  let S := C ∩ orbit I i
  have hS : i ∈ S := ⟨hi,mem_orbit_self _⟩
  have hsub : S ⊆ orbit I i := Set.inter_subset_right
  obtain ⟨hb,hs'⟩ := cut hC hi
  have ht : S.ncard ∣ p-1 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < p^j)
    rw [← ho,mass hC hi]
    exact Nat.mul_dvd_mul_right hs _
  have ht' := Nat.le_of_dvd (by omega : 0 < p-1) ht
  have ht0 : 1 < S.ncard := hlt
  have hs0 : 0 < (orbit I C).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩
  let w := (multiplicity Q (Ideal.span {(1-x i)}))
  have hw' : p^j*(p-1)*w = Q.ramificationIdx ℤ := (hf i).mp (mem_orbit_self _)
  have hw : 0 < w := by
    have he' := (exact_pos (ram_exact (p := p) Q)).mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
    rw [← hw'] at he'
    exact Nat.pos_of_mul_pos_left he'
  have hiff (k : A) : k ∈ orbit I i ↔ (multiplicity Q (Ideal.span {(1-x k)})) = w := by
    rw [hf,← hw',mul_right_inj' (by exact mul_ne_zero (pow_ne_zero _ (by omega)) (by omega) : p^j*(p-1) ≠ 0)]
  have hex (k : A) : ((1-x k) ∈ Q^((multiplicity Q (Ideal.span {(1-x k)}))) ∧ (1-x k) ∉ Q^(((multiplicity Q (Ideal.span {(1-x k)})))+1)) := exact_ord Q (sub_ne_zero.mpr (hu k).symm)
  obtain ⟨d,hd,hdiv⟩ := layer_order hp ha hc x hx hu he hr hj hj' hw hw' i (hex i) ho hiff
  refine tame_obstruction (p := p) (Q := Q) (S := S) rfl (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    ht0 hs' (by rw [← mul_assoc,← mass hC hi,ho];exact hw') hs0 hw (fun k => x k-1)
    (fun _ _ h => hx (sub_left_inj.mp h)) ?_ ?_ hS hsub hb ?_ ((Nat.mul_dvd_mul_right ht w).trans hdiv)
  · intro σ k
    rw [smul_sub,smul_one,show x (σ • k) = σ.val • x k from he _ _]
  · intro k hk
    rw [← (hiff k).mp (hsub hk)]
    exact flip (hex k)
  · simpa only [sub_sub_sub_cancel_right] using hd
end SunLayer

/- Inertia at a prime occurring exactly twice. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

omit [IsGalois ℚ L] [NumberField L] [MulAction Gal(L/ℚ) A] [Fintype A] in
lemma zero_unique (x : A → 𝓞 L) (hx : Function.Injective x)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i j : A) (hi : x i ∈ Q) (hj : x j ∈ Q) : i = j := by
  have h1 := Ideal.pow_mem_of_mem Q hi (n+2) (by omega)
  rw [hr] at h1
  have h2 := Q.sub_mem (Ideal.mul_mem_left Q (((n+1 : ℕ) : 𝓞 L)+1) hi) h1
  rw [sub_sub_cancel] at h2
  exact hx (SunBlocks.unique_zero Q (Nat.succ_pos n) h2 _ _ hi hj (hr i) (hr j))

omit [IsGalois ℚ L] [Fintype A] in
lemma zero_size (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∈ Q) : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = 1 := by
  have hu (j : A) (hj : j ∈ orbit (Q.inertia Gal(L/ℚ)) i) : i = j :=
    zero_unique x hx hr i j hi (by simpa using Q.add_mem (orbit_close x he hj) hi)
  apply Set.ncard_eq_one.mpr
  refine ⟨i,Set.ext fun j => ⟨fun h => (hu j h).symm,fun h => ?_⟩⟩
  rw [Set.mem_singleton_iff.mp h]
  exact mem_orbit_self _

set_option maxHeartbeats 1100000 in
lemma twins (hp3 : 3 < p) (hm : ¬ p ∣ m) (hN : n+1 = p^2*m ∨ n+2 = p^2*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C)
    (hs : p ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard)
    {j : A} (hi : i ∈ C) (hj : j ∈ C)
    (ho : (orbit (Q.inertia Gal(L/ℚ)) j).ncard = (orbit (Q.inertia Gal(L/ℚ)) i).ncard) :
    j ∈ orbit (Q.inertia Gal(L/ℚ)) i := by
  let I := Q.inertia Gal(L/ℚ)
  have hd (k : A) (hk : k ∈ C) : p ∣ (orbit I k).ncard :=
    hs.trans (SunPartitions.orbit_dvd hC hk)
  have hz (k : A) (hk : k ∈ C) : x k ∉ Q := fun h =>
    hp.out.not_dvd_one (by have := hd k hk; rwa [zero_size x hx he hr k h] at this)
  have h2 (k : A) (hk : k ∈ C) : (orbit I k).ncard ≠ p-2 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (h ▸ hd k hk)
  obtain ⟨_,_,⟨w,hw,hxi,hidx⟩,hfin⟩ := profile hp3 hm hN hc x hx hu he hr i (hz i hi) (h2 i hi)
  obtain ⟨hj',hj'',⟨v,_,hxj,hidx'⟩,_⟩ := profile hp3 hm hN hc x hx hu he hr j (hz j hj) (h2 j hj)
  have hh : w = v := Nat.eq_of_mul_eq_mul_left ((Set.ncard_pos (Set.toFinite _)).mpr
    ⟨_,mem_orbit_self _⟩) (hidx.trans (by rw [← ho]; exact hidx'.symm))
  subst v
  have hfix := same hC hs hi hj hj'' hidx' hw x he hxi hxj
  apply hfin j _ ho
  rcases hj'' with h|h
  · rw [h] at hidx'
    exact high_twin hp3 (Nat.pos_of_ne_zero (by rintro rfl; simp at hm))
      hN (hr i) (hr j) (hz i hi) (hz j hj) hw (ho.symm.trans h) hidx'
      (fun σ hσ => by rw [← he,show σ.val • i = i from hσ])
      (fun σ hσ => by rw [← he,show σ.val • j = j from hfix σ hσ]) hxi hxj
  rw [h] at hidx'
  exact low_twin hp3 hm hN x (fun σ k => he σ.val k) hr i j (hz i hi) (hj' h)
    hw hidx' hxi hxj (ho.symm.trans h) hfix
end SunLayer

/- The block system of the inertia action. -/
namespace SunLayer
open SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p : ℕ} {a b i j : A} {C : Set A}

omit [Fintype A] in
lemma preserves_set {σ : G} (h : σ • C = C) (k : A) : σ • k ∈ C ↔ k ∈ C := by
  have he : σ • k ∈ σ • C ↔ k ∈ C := Set.smul_mem_smul_set_iff
  rwa [h] at he

omit [Fintype A] in
lemma cap (hC : IsBlock G C) (hi : i ∈ C) :
    orbit (stabilizer G C) i = C ∩ orbit G i := by
  ext j
  constructor
  · rintro ⟨σ,rfl⟩
    have h : σ.val • C = C := σ.prop
    exact ⟨(preserves_set h i).mpr hi,σ.val,rfl⟩
  · rintro ⟨hj,σ,rfl⟩
    exact ⟨⟨σ,hC.smul_eq_of_mem hi hj⟩,rfl⟩

lemma moving (hp : p.Prime) (hp3 : 3 < p) (ha : (orbit G a).ncard = p-2)
    (hor : ∀ i ∉ orbit G a, (orbit G i).ncard = 1 ∨ (orbit G i).ncard = p*(p-1) ∨ (orbit G i).ncard = p)
    (hC : IsBlock G C) (hc : ¬ p ∣ C.ncard) (hi : i ∈ C) (hi' : i ∉ orbit G a)
    (hm : (orbit G C).ncard ≠ 1) : p ∣ (orbit G C).ncard := by
  have hD : (orbit G C).ncard ∣ p*(p-1) := by
    have hd := orbit_dvd hC hi
    rcases hor i hi' with h|h|h
    · exact (hm (Nat.eq_one_of_dvd_one (by rwa [h] at hd))).elim
    · rwa [h] at hd
    rw [h] at hd
    exact dvd_mul_of_dvd_left hd _
  have hcp : (p*(p-1)).Coprime (p-2) := by
    have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have h₂ : (p-1).Coprime (p-2) := by
      rw [show p-1 = p-2+1 by omega]
      simp [Nat.Coprime]
    exact h₁.mul_left h₂
  by_contra hn
  apply hc
  apply SunDeep.count (G := stabilizer G C)
  · intro σ k
    change σ.val • k ∈ C ↔ k ∈ C
    have he : σ.val • C = C := σ.prop
    exact preserves_set he k
  intro k hk
  have hd := orbit_dvd hC hk
  have hne : k ∉ orbit G a := by
    intro h
    rw [orbit_eq_iff.mpr h,ha] at hd
    exact hm (Nat.eq_one_of_dvd_coprimes hcp hD hd)
  have hdiv : p ∣ (orbit G k).ncard := by
    rcases hor k hne with h|h|h
    · exact (hm (Nat.eq_one_of_dvd_one (by rwa [h] at hd))).elim
    · rw [h];exact dvd_mul_right _ _
    rw [h]
  rw [mass hC hk] at hdiv
  rw [cap hC hk]
  exact (hp.dvd_mul.mp hdiv).resolve_left hn
end SunLayer

/- The block system of the inertia action. -/
namespace SunLayer
open SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p : ℕ} {a b i j : A} {C : Set A}

lemma piece (hp : p.Prime) (hC : IsBlock G C) (hs : p ∣ (orbit G C).ncard)
    (htwin : ∀ i ∈ C, ∀ j ∈ C, (orbit G j).ncard = (orbit G i).ncard → j ∈ orbit G i)
    {r : ℕ} (hr : 0 < r) : {i ∈ C | (orbit G i).ncard = p*r}.ncard ≤ r := by
  let T := {i ∈ C | (orbit G i).ncard = p*r}
  change T.ncard ≤ r
  rcases T.eq_empty_or_nonempty with h|⟨i,hi,ho⟩
  · simp [h]
  have hsub : T ⊆ C ∩ orbit G i := fun j hj => ⟨hj.1,htwin i hi j hj.1 (hj.2.trans ho.symm)⟩
  let : Fact p.Prime := ⟨hp⟩
  exact (Set.ncard_le_ncard hsub).trans (Nat.le_of_dvd hr (small_cut hC hi hs ho))

omit [Fintype A] in
lemma categories (hp : p.Prime) (hp3 : 3 < p) (ha : (orbit G a).ncard = p-2)
    (hor : ∀ i ∉ orbit G a, (orbit G i).ncard = 1 ∨ (orbit G i).ncard = p*(p-1) ∨ (orbit G i).ncard = p)
    (hC : IsBlock G C) (hs : p ∣ (orbit G C).ncard)
    (hi : i ∈ C) : (orbit G i).ncard = p*(p-1) ∨ (orbit G i).ncard = p := by
  have hd := hs.trans (orbit_dvd hC hi)
  have hne : i ∉ orbit G a := by
    intro h
    rw [orbit_eq_iff.mpr h,ha] at hd
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
  exact (hor i hne).resolve_left (fun h => hp.not_dvd_one (by rwa [h] at hd))

lemma bound (hp : p.Prime) (hp3 : 3 < p) (ha : (orbit G a).ncard = p-2)
    (hor : ∀ i ∉ orbit G a, (orbit G i).ncard = 1 ∨ (orbit G i).ncard = p*(p-1) ∨ (orbit G i).ncard = p)
    (hC : IsBlock G C) (hs : p ∣ (orbit G C).ncard)
    (htwin : ∀ i ∈ C, ∀ j ∈ C, (orbit G j).ncard = (orbit G i).ncard → j ∈ orbit G i) :
    C.ncard ≤ p := by
  let S := {i ∈ C | (orbit G i).ncard = p*(p-1)}
  let T := {i ∈ C | (orbit G i).ncard = p*1}
  have hsub : C ⊆ S ∪ T := by
    intro i hi
    rcases categories hp hp3 ha hor hC hs hi with h|h
    · exact Or.inl ⟨hi,h⟩
    · exact Or.inr ⟨hi,by rw [mul_one];exact h⟩
  have hs' : S.ncard ≤ p-1 := piece hp hC hs htwin (by omega)
  have ht' : T.ncard ≤ 1 := piece hp hC hs htwin (by decide)
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le S T).trans (by omega))

lemma center_fixed (hp : p.Prime) (hp3 : 3 < p) (ha : (orbit G a).ncard = p-2)
    (hor : ∀ i ∉ orbit G a, (orbit G i).ncard = 1 ∨ (orbit G i).ncard = p*(p-1) ∨ (orbit G i).ncard = p)
    (hb : (orbit G b).ncard = p*(p-1))
    (hC : IsBlock G C) (hc : ¬ p ∣ C.ncard) (hbC : b ∈ C) (ht : 1 < C.ncard)
    (hcut : p ∣ (orbit G C).ncard → (C ∩ orbit G b).ncard ≤ 1)
    (htwin : p ∣ (orbit G C).ncard → ∀ i ∈ C, ∀ j ∈ C,
      (orbit G j).ncard = (orbit G i).ncard → j ∈ orbit G i) : (orbit G C).ncard = 1 := by
  have hD : p < p*(p-1) := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p-1) hp.pos
  by_contra hn
  have hn' : b ∉ orbit G a := fun h => by rw [orbit_eq_iff.mpr h,ha] at hb;omega
  have hs := moving hp hp3 ha hor hC hc hbC hn' hn
  have ht' := hcut hs
  have hpos : 0 < (C ∩ orbit G b).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨b,hbC,mem_orbit_self _⟩
  have hd := mass hC hbC
  rw [hb,show (C ∩ orbit G b).ncard = 1 by omega,mul_one] at hd
  apply ht.not_ge
  apply le_trans _ ht'
  refine Set.ncard_le_ncard ?_
  intro i hi
  refine ⟨hi,htwin hs b hbC i hi ?_⟩
  rcases categories hp hp3 ha hor hC hs hi with h|h
  · exact h.trans hb.symm
  have hh := orbit_dvd hC hi
  rw [← hd,h] at hh
  exact (hD.not_ge (Nat.le_of_dvd hp.pos hh)).elim
end SunLayer

/- A nontrivial system would require two disjoint fixed blocks of incompatible sizes. -/
namespace SunLayer
open SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] [ht : IsPretransitive G A]
    {p : ℕ} {a b : A}

set_option maxHeartbeats 1200000 in
lemma force (I : Subgroup G) (hp : p.Prime) (hp3 : 3 < p)
    (ha : (orbit I a).ncard = p-2) (hc : p-2 < Nat.card A) (hn : ¬p ∣ Nat.card A)
    (hor : ∀ i ∉ orbit I a, (orbit I i).ncard = 1 ∨ (orbit I i).ncard = p*(p-1) ∨ (orbit I i).ncard = p)
    (hu : ∀ i j : A, (orbit I i).ncard = 1 → (orbit I j).ncard = 1 → i = j)
    (hd : (orbit I b).ncard = p*(p-1))
    (hcut : ∀ C : Set A, IsBlock I C → b ∈ C → p ∣ (orbit I C).ncard → (C ∩ orbit I b).ncard ≤ 1)
    (htwin : ∀ C : Set A, IsBlock I C → p ∣ (orbit I C).ncard → ∀ i ∈ C, ∀ j ∈ C,
      (orbit I j).ncard = (orbit I i).ncard → j ∈ orbit I i)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) : B = Set.univ := by
  have hdiv (T : Set A) (hT : IsBlock G T) (i : A) (hi : i ∈ T) : ¬p ∣ T.ncard :=
    fun h => hn (h.trans (hT.ncard_dvd_card ⟨i,hi⟩))
  have hfixed {T : Set A} (hT : IsBlock G T) (hb' : 1 < T.ncard) {i : A}
      (hi : i ∈ T) (hi' : i ∉ orbit I a) : (orbit I T).ncard = 1 := by
    obtain ⟨C,hC,hbC,hct⟩ := translate_to hT hb' b
    have hs := center_fixed hp hp3 ha hor hd hC.subgroup (hdiv C hC b hbC) hbC
      (by omega) (hcut C hC.subgroup hbC) (htwin C hC.subgroup)
    have hsub : orbit I b ⊆ C := by
      rintro _ ⟨σ,rfl⟩
      exact (stable hs σ b).mpr hbC
    have hD : p < p*(p-1) := by
      simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p-1) hp.pos
    have hl := Set.ncard_le_ncard hsub
    by_contra h
    have hs' := moving hp hp3 ha hor hT.subgroup (hdiv T hT i hi) hi hi' h
    have := bound hp hp3 ha hor hT.subgroup hs' (htwin T hT.subgroup hs')
    omega
  have hmain (j : A) (hj : j ∉ orbit I a) (hj' : (orbit I j).ncard ≠ 1) :
      p ∣ (orbit I j).ncard := by
    rcases (hor j hj).resolve_left hj' with h|h
    · rw [h];exact dvd_mul_right _ _
    rw [h]
  have all (T : Set A) (hT : IsBlock G T) (hb' : 1 < T.ncard) {i : A}
      (hi : i ∈ T) (hi' : i ∉ orbit I a) : a ∈ T := by
    have hst := hfixed hT hb' hi hi'
    by_contra hnT
    have hdis (j : A) (hj : j ∈ T) : j ∉ orbit I a := by
      rintro ⟨σ,rfl⟩
      exact hnT ((stable hst σ _).mp hj)
    have hz : ∃ z ∈ T, (orbit I z).ncard = 1 := by
      by_contra! hh
      have hd : p ∣ T.ncard := SunDeep.count T (stable hst)
        (fun j hj => hmain j (hdis j hj) (hh j hj))
      exact hn (hd.trans (hT.ncard_dvd_card ⟨i,hi⟩))
    obtain ⟨z,hz,hz'⟩ := hz
    have hrest (j : A) (hj : j ∉ orbit I a) (hj' : j ≠ z) : p ∣ (orbit I j).ncard :=
      hmain j hj (fun h => hj' (hu j z h hz'))
    have hd : p ∣ (T \ {z}).ncard := by
      refine SunDeep.count _ ?_ (fun j hj => hrest j (hdis j hj.1) hj.2)
      intro σ j
      have hσ : σ • z = z := Set.ncard_le_one_iff_subsingleton.mp hz'.le
        (mem_orbit _ _) (mem_orbit_self _)
      have hf : σ • j = z ↔ j = z := by
        conv_lhs => rhs;rw [← hσ]
        exact (MulAction.injective σ).eq_iff
      simp only [Set.mem_sdiff,stable hst,Set.mem_singleton_iff,hf]
    have hcard := Set.ncard_sdiff_singleton_add_one hz
    have hlarge : p-2 < T.ncard := by
      have := Nat.le_of_dvd (by omega : 0 < (T \ {z}).ncard) hd
      omega
    obtain ⟨g,hg⟩ := ht.exists_smul_eq z a
    let C := g • T
    have hC : IsBlock G C := hT.translate g
    have haC : a ∈ C := ⟨z,hz,hg⟩
    have hzC : z ∉ C := fun h => hnT ((hT.smul_eq_of_nonempty ⟨z,h,hz⟩) ▸ haC)
    have hct : C.ncard = T.ncard := Set.ncard_smul_set _ _
    have hne : ¬ C ⊆ orbit I a := fun h => hlarge.not_ge
      (hct ▸ (Set.ncard_le_ncard h).trans ha.le)
    obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp hne
    have hst' := hfixed hC (by omega) hj hj'
    have hd' := SunDeep.main_orbit (by omega : 2 < p) ha haC hst'
      (fun k hk h => hrest k h (fun h' => hzC (h' ▸ hk)))
    have h3 : p ∣ 3 := by
      rw [show 3 = C.ncard+2 - (T \ {z}).ncard by omega]
      exact Nat.dvd_sub hd' hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp3 h3
  have hx : ∃ i, i ∉ orbit I a := by
    by_contra! h
    rw [Set.eq_univ_of_forall h,Set.ncard_univ] at ha
    omega
  obtain ⟨i,hi⟩ := hx
  obtain ⟨T,hT,hiT,hcard⟩ := translate_to hB hb i
  have hbt : 1 < T.ncard := by omega
  have hst := hfixed hT hbt hiT hi
  have hat := all T hT hbt hiT hi
  have htall : T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    by_cases hj : j ∈ orbit I a
    · obtain ⟨σ,rfl⟩ := hj
      exact (stable hst σ a).mpr hat
    obtain ⟨g,hg⟩ := ht.exists_smul_eq i j
    have hj' : j ∈ g • T := ⟨i,hiT,hg⟩
    have hg' := all _ (hT.translate g) (by rw [Set.ncard_smul_set];exact hbt) hj' hj
    exact (hT.smul_eq_of_nonempty ⟨a,hg',hat⟩) ▸ hj'
  rw [htall,Set.ncard_univ] at hcard
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ];exact hcard.le)
end SunLayer

/- Inertia at a prime occurring exactly twice. -/
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

set_option maxHeartbeats 1500000 in
lemma blocks [IsPretransitive Gal(L/ℚ) A] (hp3 : 3 < p) (hm : ¬ p ∣ m) (hN : n+1 = p^2*m ∨ n+2 = p^2*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {B : Set A} (hB : IsBlock Gal(L/ℚ) B) (ht : 1 < B.ncard) : B = Set.univ := by
  let I := Q.inertia Gal(L/ℚ)
  have hp2 : 2 < p := by omega
  obtain ⟨hd,hf⟩ := arithmetic hm hN
  have ha : ((n+2)*(n+2-1)).factorization p = 2 := by
    rwa [show n+2-1=n+1 by omega]
  obtain ⟨a,h0,h0'⟩ := SunNewton.level_orbit hp2 ha hc x hx hu he hr (show 0 < 2 by decide) Q
  obtain ⟨b,h1,h1'⟩ := SunNewton.level_orbit hp2 ha hc x hx hu he hr (show 1 < 2 by decide) Q
  simp only [one_ne_zero,if_false,pow_one] at h1 h1'
  change (orbit I a).ncard = p-2 at h0
  have hD : p < p*(p-1) := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p-1) hp.out.pos
  have hlt : p-2 < Nat.card A := by
    have hle := Set.ncard_le_ncard (Set.subset_univ (orbit I b))
    rw [Set.ncard_univ,h1] at hle
    omega
  have hn : ¬ p ∣ Nat.card A := by
    rw [Nat.card_eq_fintype_card,hc]
    intro hn
    rcases hd with h|h
    · exact hp.out.not_dvd_one ((Nat.dvd_add_right hn).mp h)
    · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp2 ((Nat.dvd_add_right hn).mp h)
  have hper (i : A) (hi : i ∉ orbit I a) (hz : x i ∉ Q) :
      (orbit I i).ncard = p*(p-1) ∨ (orbit I i).ncard = p := by
    have hne : (orbit I i).ncard ≠ p-2 := by
      intro hh
      by_cases h : 1-x i ∈ Q
      · have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
        obtain ⟨r,hr',hv⟩ := root_order hp2 ha rfl (hr i) hw ((exact_pos hw).mpr h)
        interval_cases r
        · exact hi ((h0' i).mpr hv)
        have hib := (h1' i).mpr (by simpa using hv)
        rw [orbit_eq_iff.mpr hib,h1] at hh
        omega
      have hdiv := away hd x he hr i hz h
      rw [hh] at hdiv
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdiv
    exact (profile hp3 hm hN hc x hx hu he hr i hz hne).2.1
  have hz (i : A) (hi : (orbit I i).ncard = 1) : x i ∈ Q := by
    by_contra h
    have hh : i ∉ orbit I a := fun heq => by rw [orbit_eq_iff.mpr heq,h0] at hi;omega
    have := hper i hh h
    omega
  refine force I hp.out hp3 h0 hlt hn ?_
    (fun i j hi hj => zero_unique x hx hr i j (hz i hi) (hz j hj)) h1 ?_ ?_ hB ht
  · intro i hi
    by_cases h : x i ∈ Q
    · exact Or.inl (zero_size x hx he hr i h)
    exact Or.inr (hper i hi h)
  · intro C hC hi hs
    exact center_cut (j := 1) hp2 ha hc x hx hu he hr (by decide) (by decide) b
      (by simpa using h1) (by simpa using h1') hC hi (by simpa using hs)
  · intro C hC hs i hi j hj
    exact SunLayer.twins hp3 hm hN hc x hx hu he hr hC hs hi hj
end SunLayer

/- Primitivity when a prime larger than three divides a neighbor exactly twice. -/
namespace SunLayer
open SunPartitions SunNewton Finset
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise

set_option maxHeartbeats 1500000 in
theorem primitive {n p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : ¬p ∣ m)
    (hN : n+1 = p^2*m ∨ n+2 = p^2*m)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    MulAction.IsPreprimitive (MulAction.toPermHom f.Gal A).range A := by
  intro f A
  change Irreducible f at hi
  by_contra h
  let G := (toPermHom f.Gal A).range
  have ht : IsPretransitive G A := SunBlocks.gal_transitive f hi
  have hn : ∃ B : Set A, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! he
    exact h { toIsPretransitive := ht, isTrivialBlock_of_isBlock := fun {B} => he B }
  obtain ⟨B,hB,hnt⟩ := hn
  let L := f.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hfull : IsPretransitive Gal(L/ℚ) A := by
    constructor
    intro a b
    obtain ⟨g,hg⟩ := ht.exists_smul_eq a b
    obtain ⟨σ,hσ⟩ := g.prop
    exact ⟨σ,show (toPermHom f.Gal A σ) a = b by rw [hσ]; exact hg⟩
  have hblock : IsBlock Gal(L/ℚ) B := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro σ
    exact hB.smul_eq_or_disjoint ⟨_,σ,rfl⟩
  have hb : 1 < B.ncard := by
    by_contra! h'
    exact hnt (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h'))
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  exact hnt (Or.inr (blocks hp3 hm hN hc x hx hu he hr Q hblock hb))

end SunLayer

namespace SunPartitions
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
open SunOddBase
lemma block_congruences {b k n p : ℕ} (hp : p.Prime) (hd : p ∣ n+1)
    (hb : 1 < b) (hk : 1 < k) (hf : b*k = n) (h : p ∣ n-b) :
    p ∣ b+1 ∧ p ∣ k-1 := by
  have hle : b ≤ n := hf ▸ Nat.le_mul_of_pos_right b (by omega)
  have h1 : p ∣ b+1 := by
    rw [show b+1 = n+1-(n-b) by omega]
    exact Nat.dvd_sub hd h
  have h2 : p ∣ b*(k-1) := by rwa [Nat.mul_sub,mul_one,hf]
  have h3 : ¬p ∣ b := fun he => hp.not_dvd_one ((Nat.dvd_add_right he).mp h1)
  exact ⟨h1,(hp.dvd_mul.mp h2).resolve_left h3⟩

end SunPartitions
namespace SunDeep
open SunPartitions MulAction Equiv
open scoped Pointwise Classical
variable {G A : Type} [Group G] [Fintype A] [MulAction G A]

lemma fixed_pow {A : Type} [MulAction G A] {g : G} {x : A} (h : g • x = x) (k : ℕ) :
    g^k • x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_smul,h,ih]

lemma mixed (a : A) {M : ℕ}
    (hc : M.Coprime (orbit G a).ncard)
    (ht : ∃ σ : G, ∀ i j : orbit G a, ∃ k : ℕ, (σ ^ k) • i = j)
    (hk : ∀ (σ : G) (i : A), i ∉ orbit G a → (σ^M) • i = i)
    (C : Set A) (hC : IsBlock G C) (ha : a ∈ C) (h : ¬ C ⊆ orbit G a) :
    (orbit G C).ncard = 1 := by
  let S := orbit G a
  obtain ⟨σ,hσ⟩ := ht
  let ρ := toPermHom G S σ
  have hr : ρ.IsCycleOn (Finset.univ : Finset S) := by
    rw [Finset.coe_univ]
    refine ⟨ρ.bijOn (fun _ => by simp),fun i _ j _ => ?_⟩
    obtain ⟨k,hk⟩ := hσ i j
    refine ⟨k,?_⟩
    rw [zpow_natCast]
    unfold ρ
    rw [← map_pow]
    exact hk
  have hd : orderOf ρ ∣ (orbit G a).ncard := by
    rw [orderOf_dvd_iff_pow_eq_one]
    ext i : 1
    apply (hr.pow_apply_eq (Finset.mem_univ i)).mpr
    rw [Finset.card_univ,Set.ncard_eq_toFinset_card',Set.toFinset_card]
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (hc.coprime_dvd_right hd)
  let τ := (σ^M)^m

  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp h
  have hfix : τ • i = i := by
    unfold τ
    exact fixed_pow (hk σ i hi') _
  have hτ : τ • C = C := hC.smul_eq_of_mem hi (by rw [hfix];exact hi)
  have ht' : toPermHom G S τ = ρ := by unfold τ; rw [map_pow,map_pow]; exact hm
  rw [Set.ncard_eq_one]
  refine ⟨C,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
  rintro _ ⟨g,rfl⟩
  obtain ⟨k,hk'⟩ := hσ ⟨a,mem_orbit_self _⟩ ⟨g • a,mem_orbit _ _⟩
  have hv : (τ^k) • a = g • a := by
    have he : toPermHom G S (τ^k) ⟨a,mem_orbit_self _⟩ = ⟨g • a,mem_orbit _ _⟩ := by
      rw [map_pow,ht']
      unfold ρ
      rw [← map_pow]
      exact hk'
    exact congrArg Subtype.val he
  apply hC.smul_eq_of_mem ha
  rw [← hv]
  have hpow : (τ^k) • C = C := fixed_pow hτ k
  exact hpow ▸ (show (τ^k) • a ∈ (τ^k) • C from ⟨a,ha,rfl⟩)

lemma no_simple [IsPretransitive G A] (I : Subgroup G) {p : ℕ} (_hp : p.Prime) (hp2 : 2 < p)
    {a : A} (ha : (orbit I a).ncard = p-2) (hc : ∀ i ∉ orbit I a, p ∣ (orbit I i).ncard)
    (hmix : ∀ C : Set A, IsBlock I C → a ∈ C → ¬ C ⊆ orbit I a → (orbit I C).ncard = 1)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) :
    B.ncard ∣ p-2 ∨ p ∣ B.ncard+2 := by
  obtain ⟨C,hC,h,h'⟩ := translate_to hB hb a
  rw [← h']
  have hsub : IsBlock I C := hC.subgroup
  by_cases hs : C ⊆ orbit I a
  · left
    let j : MulActionHom (@id I) (orbit I a) A := ⟨Subtype.val,fun _ _ => rfl⟩
    have hb' := hsub.preimage j
    have hcard := hb'.ncard_dvd_card (show (j ⁻¹' C).Nonempty from
      ⟨⟨a,mem_orbit_self _⟩,h⟩)
    have hinj : Function.Injective j := Subtype.val_injective
    have hres : C ⊆ Set.range j := fun x hx => ⟨⟨x,hs hx⟩,rfl⟩
    rwa [Set.ncard_preimage_of_injective_subset_range hinj hres,
      Nat.card_coe_set_eq, ha] at hcard
  · right
    have hst := hmix C hsub h hs
    exact main_orbit hp2 ha h hst (fun i _ => hc i)

set_option maxHeartbeats 500000 in
lemma with_simple [ht : IsPretransitive G A] (I : Subgroup G) {p : ℕ} (_hp : p.Prime)
    (hp3 : 3 < p) {a z : A} (ha : (orbit I a).ncard = p-2)
    (hz : (orbit I z).ncard = 1) (hc : ∀ i ∉ orbit I a, i ≠ z → p ∣ (orbit I i).ncard)
    (hmix : ∀ C : Set A, IsBlock I C → a ∈ C → ¬ C ⊆ orbit I a → (orbit I C).ncard = 1)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) :
    p ∣ Nat.card A - B.ncard := by
  have hp2 : 2 < p := by omega
  obtain ⟨T,hT,hzT,hcard⟩ := translate_to hB hb z
  rw [← hcard, ← Set.ncard_compl]
  have hst : (orbit I T).ncard = 1 := Nat.eq_one_of_dvd_one
    ((orbit_dvd hT.subgroup hzT).trans (dvd_of_eq hz))
  have haT : a ∈ T := by
    by_contra haT
    have hdis (i : A) (hi : i ∈ T) : i ∉ orbit I a := by
      rintro ⟨σ,rfl⟩
      exact haT ((stable hst σ a).mp hi)
    have hd : p ∣ (T \ {z}).ncard := by
      apply count (G := I) _ _ (fun i hi => hc i (hdis i hi.1) hi.2)
      intro σ i
      have hz' : σ • z = z := by
        obtain ⟨b,hb⟩ := Set.ncard_eq_one.mp hz
        have he (k : A) (h : k ∈ orbit I z) : k = b := Set.mem_singleton_iff.mp (hb ▸ h)
        exact (he _ (mem_orbit z σ)).trans (he _ (mem_orbit_self z)).symm
      have hf : σ • i = z ↔ i = z := by
        conv_lhs => rhs; rw [← hz']
        exact (MulAction.injective σ).eq_iff
      simp only [Set.mem_sdiff,stable hst, Set.mem_singleton_iff,hf]
    have ht' := Set.ncard_sdiff_singleton_add_one hzT
    have hlarge : p-2 < T.ncard := by
      have := Nat.le_of_dvd (by omega : 0 < (T \ {z}).ncard) hd
      omega
    obtain ⟨g,hg⟩ := ht.exists_smul_eq z a
    let C := g • T
    have hC : IsBlock I C := (hT.translate g).subgroup
    have haC : a ∈ C := ⟨z,hzT,hg⟩
    have hzC : z ∉ C := by
      intro h
      have he : C = T := hT.smul_eq_of_nonempty ⟨z,h,hzT⟩
      exact haT (he ▸ haC)
    have hct : C.ncard = T.ncard := Set.ncard_smul_set _ _
    have hsc := hmix C hC haC (fun h =>
      hlarge.not_ge (hct ▸ (Set.ncard_le_ncard h).trans ha.le))
    have hd' := main_orbit hp2 ha haC hsc (fun i hi hi' =>
      hc i hi' (fun he => hzC (he ▸ hi)))
    have h3 : p ∣ 3 := by
      rw [show 3 = C.ncard+2 - (T \ {z}).ncard by omega]
      exact Nat.dvd_sub hd' hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp3 h3
  apply count (G := I)
  · intro σ i
    rw [Set.mem_compl_iff,Set.mem_compl_iff,stable hst]
  · intro i hi
    apply hc i
    · rintro ⟨σ,rfl⟩
      exact hi ((stable hst σ a).mpr haT)
    · exact fun h => hi (h.symm ▸ hzT)
end SunDeep

namespace SunNewton
open NumberField MulAction Polynomial OeisA217785
open scoped Classical Pointwise
variable {p a n : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

set_option maxHeartbeats 800000 in
lemma inertia_structure (hp : p.Prime) (hp3 : 3 < p) [Fact p.Prime]
    (hN : p ∣ n+1 ∨ p ∣ n+2)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) :
    let I := Q.inertia Gal(L/ℚ)
    ∃ b, (orbit I b).ncard = p-2 ∧ x b ∉ Q ∧
      (∀ i ∉ orbit I b, x i ∉ Q → p ∣ (orbit I i).ncard) ∧
      (∀ C : Set A, IsBlock I C → b ∈ C → ¬ C ⊆ orbit I b → (orbit I C).ncard = 1) := by
  intro I
  let a := ((n+2)*(n+2-1)).factorization p
  have ha : ((n+2)*(n+2-1)).factorization p = a := rfl
  have ha' : 1 ≤ a := by
    unfold a
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  have hp2 : 2 < p := by omega
  obtain ⟨b,hb,hb'⟩ := level_orbit hp2 ha hc x hx hu he hr (show 0 < a from ha') Q
  rw [show (if 0 = 0 then p-2 else p^0*(p-1)) = p-2 from rfl] at hb hb'
  let M := (p*(p-1))^(Nat.card I)
  have hM : M.Coprime (p-2) := by
    have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have h₂ : (p-1).Coprime (p-2) := by
      rw [show p-1 = p-2+1 by omega]
      simp [Nat.Coprime]
    exact (h₁.mul_left h₂).pow_left _
  have hk (σ : I) (i : A) (hi : i ∉ orbit I b) : (σ^M) • i = i := by
    apply hx
    rw [show x ((σ^M) • i) = (σ^M).val • x i from he _ _]
    by_cases h0 : x i ∈ Q
    · exact zero_fixed _ _ (hr i) h0
    have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    apply ordinary_fixed (σ^M) hp2 ha ha' h0 (hr i) hw _
      (remove_primes _ σ (Nat.card I) orderOf_le_card)
    apply lt_of_le_of_ne _ (mt (hb' i).mpr hi)
    by_cases hd : (multiplicity Q (Ideal.span {(1-x i)})) = 0
    · simp [hd]
    obtain ⟨r,_,hv⟩ := root_order hp2 ha rfl (hr i) hw (Nat.pos_of_ne_zero hd)
    exact (Nat.mul_le_mul_right _ (width_mono hp2 (Nat.zero_le r))).trans hv.le
  have hlt : Fintype.card (orbit I b) < p := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hb
    exact hb.trans_lt (by omega)
  have ht := SunLift.small_orbit Q (over_ne p Q) hlt (fun j => x j.val)
    (hx.comp Subtype.val_injective) (fun τ j => he τ.val j.val)

  refine ⟨b,hb,?_,?_,SunDeep.mixed b (hb.symm ▸ hM) ht hk⟩
  · intro hz
    have h1 : (orbit I b).ncard = 1 := by
      rw [Set.ncard_eq_one]
      refine ⟨b,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
      rintro _ ⟨σ,rfl⟩
      apply hx
      rw [show x (σ • b) = σ.val • x b from he _ _]
      exact zero_fixed σ _ (hr b) hz
    have hh : p-2 = 1 := hb.symm.trans h1
    omega
  · intro i hi hz
    by_cases h : 1-x i ∈ Q
    · have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
      obtain ⟨r,hr',hv⟩ := root_order hp2 ha rfl (hr i) hw ((exact_pos hw).mpr h)
      have h0 : r ≠ 0 := by rintro rfl; exact hi ((hb' i).mpr hv)
      obtain ⟨j,hj,hj'⟩ := level_orbit hp2 ha hc x hx hu he hr hr' Q
      have hij : orbit I i = orbit I j := orbit_eq_iff.mpr ((hj' i).mpr hv)
      rw [hij,hj,if_neg h0]
      exact dvd_mul_of_dvd_left (dvd_pow_self p h0) _
    · exact away hN x he hr i hz h
end SunNewton

/- A block system restricts to any union of its blocks, including the
roots with residue in the prime field under a small-period condition. -/
namespace SunFrobBlocks
open MulAction Equiv
open scoped Pointwise
variable {G A : Type} [Group G] [MulAction G A] [Finite A]

lemma union_dvd [IsPretransitive G A] {B : Set A} (hb : IsBlock G B)
    (hn : B.Nonempty) (S : Set A) (hs : ∀ g : G, ∀ x ∈ g • B, x ∈ S → g • B ⊆ S) :
    B.ncard ∣ S.ncard := by
  classical
  induction S using WellFounded.induction (measure (fun t : Set A => t.ncard)).wf with
  | h S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · simp
    obtain ⟨b,hb'⟩ := hn
    obtain ⟨g,hg⟩ := exists_smul_eq G b a
    have ha' : a ∈ g • B := ⟨b,hb',hg⟩
    have hsub := hs g a ha' ha
    have hlt : S \ (g • B) ⊂ S := ⟨Set.sdiff_subset,fun h => (h ha).2 ha'⟩
    rw [← Set.ncard_sdiff_add_ncard_of_subset hsub, Set.ncard_smul_set]
    apply dvd_add _ (dvd_refl _)
    apply ih _ (Set.ncard_lt_ncard hlt)
    rintro f x hx ⟨hxS,hxg⟩ y hy
    refine ⟨hs f x hx hxS hy, fun hyg => hxg ?_⟩
    have heq : (f*g⁻¹) • g • B = g • B :=
      (hb.translate g).smul_eq_of_nonempty ⟨y,by rw [← mul_smul,inv_mul_cancel_right];exact hy,hyg⟩
    rw [← mul_smul,inv_mul_cancel_right] at heq
    rwa [← heq]

lemma fixed_block {g : G} {B : Set A} (hg : g • B = B) {x : A} (hx : x ∈ B) :
    g^B.ncard.factorial • x = x := by
  have h : ∀ a, toPerm g a ∈ B ↔ a ∈ B := by
    intro a
    have ht : g • a ∈ g • B ↔ a ∈ B := Set.smul_mem_smul_set_iff
    rw [hg] at ht
    exact ht
  have hc : (toPerm g).subtypePerm h ^ B.ncard.factorial = 1 := by
    have he := pow_card_eq_one' (x := (toPerm g).subtypePerm h)
    rwa [Nat.card_perm,Nat.card_coe_set_eq] at he
  rw [Perm.subtypePerm_pow] at hc
  have hh := congrArg (fun u : Perm B => (u ⟨x,hx⟩).val) hc
  change ((toPermHom G A g)^B.ncard.factorial) x = x at hh
  rw [← map_pow] at hh
  exact hh

lemma pow_of_dvd {F : Type} [Monoid F] {x : F} {d m : ℕ} (hd : d ∣ m) (hx : x^d = 1) :
    x^m = 1 := by
  obtain ⟨k,rfl⟩ := hd
  rw [pow_mul,hx,one_pow]

lemma fixed_dvd [IsPretransitive G A] {F : Type} [Field F]
    {B : Set A} (hb : IsBlock G B) (hn : B.Nonempty)
    {m p d : ℕ} (hm : m ≠ 0) (hp : 0 < p) (hd : d ∣ p-1)
    (hper : m.gcd (p^B.ncard.factorial-1) ∣ d)
    (r : A → F) (hr : ∀ i, r i^m = 1)
    (hf : ∀ i, r i ^ p = r i → ∃ g : G, g • i = i ∧ ∀ j, r (g • j) = r j^p) :
    B.ncard ∣ {i | r i ^ d = 1}.ncard := by
  apply union_dvd hb hn
  intro g i hi hdi j hj
  change r i ^ d = 1 at hdi
  have hi' : r i ^ p = r i := by
    have he := pow_of_dvd hd hdi
    calc
      _ = r i^(p-1)*r i := by rw [← pow_succ,Nat.sub_add_cancel hp]
      _ = _ := by rw [he,one_mul]
  obtain ⟨σ,hσ,hf'⟩ := hf i hi'
  have hs : σ • g • B = g • B := (hb.translate g).smul_eq_of_mem hi (by rwa [hσ])
  have he (k : ℕ) : r (σ^k • j) = r j^(p^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' σ, mul_smul,hf',ih,pow_succ p,pow_mul]
  have hh := he B.ncard.factorial
  have hh' := fixed_block hs hj
  rw [Set.ncard_smul_set] at hh'
  rw [hh'] at hh
  have hr' : r j ≠ 0 := by
    intro hz
    have := hr j
    rw [hz,zero_pow hm] at this
    exact zero_ne_one this
  have hv : r j^(p^B.ncard.factorial-1) = 1 := by
    apply mul_right_cancel₀ hr'
    rw [← pow_succ,Nat.sub_add_cancel (pow_pos hp _),← hh,one_mul]
  exact pow_of_dvd ((Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one (hr j)) (orderOf_dvd_of_pow_eq_one hv)).trans hper)
    (pow_orderOf_eq_one (r j))
end SunFrobBlocks

/- Count the roots that reduce to the prime field. -/
namespace SunFrobBlocks
open Polynomial Finset NumberField MulAction
variable {A F : Type} [Fintype A] [Field F] {d p m : ℕ}

lemma roots_card [hp : Fact p.Prime] [CharP F p] (hd : d ∣ p-1) :
    (nthRootsFinset d (1 : F)).card = d := by
  have hf : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp.out]
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [hf] at hg
  have h : IsPrimitiveRoot (g : ZMod p) (p-1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
  let f := ZMod.castHom (dvd_refl p) F
  have h' := h.map_of_injective f.injective
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm] at hk
  have hprim := h'.pow (by have := hp.out.two_le;omega) hk
  exact hprim.card_nthRootsFinset

open scoped Classical in
lemma count_fixed [hp : Fact p.Prime] [CharP F p] (hp2 : 2 < p) (hmp : (m : F) ≠ 0)
    (hd : d ∣ p-1) (hm : d ∣ m)
    (r : A → F) {c : ℕ} (hf : (∏ i, (X - C (r i))) * (X - 1)^2 =
      X^c * ((X : F[X])^m - 1)^p) :
    {i | r i ^ d = 1}.ncard = p*d-2 := by
  let s := univ.filter fun i => r i ^ d = 1
  let t := nthRootsFinset d (1 : F)
  have hd' : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hmt : Set.MapsTo r s t := fun i hi =>
    (mem_nthRootsFinset hd' _).mpr (mem_filter.mp hi).2
  have he : {i | r i ^ d = 1} = (s : Set A) := by ext; simp [s]
  rw [he,Set.ncard_coe_finset,card_eq_sum_card_fiberwise hmt]
  have hc (b : F) (hb : b ∈ t) :
      (s.filter fun i => r i = b).card = if b = 1 then p-2 else p := by
    have hb' := (mem_nthRootsFinset hd' _).mp hb
    have hz : b ≠ 0 := fun h => zero_ne_one (α := F) (by rwa [h,zero_pow hd'.ne'] at hb')
    have h : s.filter (fun i => r i = b) = univ.filter (fun i => r i = b) := by
      ext i
      simp only [s,mem_filter,mem_univ,true_and]
      exact and_iff_right_of_imp (fun h => h.symm ▸ hb')
    rw [h]
    exact SunResidue.cluster_card hp2 hmp r hf b hz (pow_of_dvd hm hb')
  have h1 : (1 : F) ∈ t := (mem_nthRootsFinset hd' _).mpr (one_pow _)
  rw [← add_sum_erase _ _ h1,hc _ h1,if_pos rfl]
  have hsum : (∑ b ∈ t.erase 1, (s.filter fun i => r i = b).card) = (d-1)*p := by
    rw [sum_congr rfl (g := fun _ => p) (fun i hi =>
      (hc i (mem_erase.mp hi).2).trans (if_neg (mem_erase.mp hi).1)),
      sum_const,card_erase_of_mem h1,smul_eq_mul,show t.card = d from roots_card hd]
  rw [hsum,Nat.sub_mul,one_mul,mul_comm d p]
  have := Nat.le_mul_of_pos_right p hd'
  omega

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
lemma lift_frob [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ σ : Gal(L/ℚ), ∀ x : 𝓞 L, Ideal.Quotient.mk Q (σ • x) = (Ideal.Quotient.mk Q x)^p := by
  have h : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← show Ideal.span {(p : ℤ)} = Q.under ℤ from Q.over_def _]
    rw [Nat.card_congr (Int.quotientSpanEquivZMod (p : ℤ)).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card,Int.natAbs_natCast]
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) Q
  refine ⟨σ,fun x => ?_⟩
  rw [← map_pow,Ideal.Quotient.eq]
  have hh : σ • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q := hσ x
  rwa [h] at hh
end SunFrobBlocks

/- Combine transitive inertia fibers with the Frobenius permutation on residues. -/
namespace SunFrobBlocks
open SunResidue SunNewton Polynomial NumberField MulAction Finset
open scoped Classical
variable {A F : Type} [Fintype A] [Field F] {p n m d : ℕ}
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] [IsPretransitive Gal(L/ℚ) A]

set_option maxHeartbeats 1100000 in
lemma frob_test (hp : p.Prime) (hp2 : 2 < p) (hpm : ¬p ∣ m) (hN : n+2 = p*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L))
    {B : Set A} (hb : IsBlock Gal(L/ℚ) B) (hn : B.Nonempty)
    (hd : d ∣ p-1) (hm : d ∣ m) (hper : m.gcd (p^B.ncard.factorial-1) ∣ d) :
    B.ncard ∣ p*d-2 := by
  have hm' : m ≠ 0 := fun h => hpm (by rw [h];exact dvd_zero _)
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let r (i : A) := f (x i)
  let I := Q.inertia Gal(L/ℚ)
  have hpf : (p : K) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hmf : (m : K) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (mt (under_nat (p := p) Q).mp hpm)
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpf
  have hx1 (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨c,hc'⟩ := mod_factor f hpf (Or.inr hN) hc x hx hx1 hr
  have hr' (i : A) : r i^m = 1 := by
    have heq : r i^(n+2) = 1 := by
      have h := congrArg f (hr i)
      have h0 : (((n+1 : ℕ) : K)+1) = 0 := by
        rw [← Nat.cast_succ,show (n+1).succ = n+2 from rfl,hN,Nat.cast_mul,hpf,zero_mul]
      rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,h0,zero_mul] at h
      change f (x i) ^ (n+2) = _
      linear_combination h - h0
    have hz : (r i^m-1)^p = 0 := by
      rw [sub_pow_char,one_pow,← pow_mul,mul_comm m p,← hN,heq,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  have hne (i : A) : r i ≠ 0 := fun h => zero_ne_one (α := K) (by
    have := hr' i; rwa [h,zero_pow hm'] at this)
  have hinv (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  obtain ⟨a,ha,_,hother⟩ := clusters hp2 Q hpm (Or.inr hN) hc x hx he hr ho
  have hfiber (i : A) : {j | r j = r i} = orbit I i := by
    symm
    have hs : orbit I i ⊆ {j | r j = r i} := by
      rintro _ ⟨σ,rfl⟩;exact hinv σ i
    apply Set.eq_of_subset_of_ncard_le hs
    have heq : {j | r j = r i} = (↑(univ.filter fun j => r j = r i) : Set A) := by ext; simp
    rw [heq,Set.ncard_coe_finset,cluster_card hp2 hmf r hc' _ (hne i) (hr' i)]
    by_cases hi : i ∈ orbit I a
    · rw [orbit_eq_iff.mpr hi,ha]
      split
      · exact le_rfl
      · rename_i h
        have hh := cluster_card hp2 hmf r hc' 1 one_ne_zero (one_pow _)
        rw [if_pos rfl] at hh
        obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (univ.filter fun j => r j = 1).card by omega)
        have hb' := (mem_filter.mp hb).2
        have hba : b ∉ orbit I a := by
          intro hba
          have hbi : b ∈ orbit I i := by rw [orbit_eq_iff.mpr hi];exact hba
          exact h ((show r b = r i from hs hbi).symm.trans hb')
        have hb'' := (hother b hba).resolve_left (fun h => hne b (Ideal.Quotient.eq_zero_iff_mem.mpr h.1))
        have hsub : (orbit I b).toFinset ⊆ univ.filter fun j => r j = 1 := by
          intro j hj
          obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hj
          exact mem_filter.mpr ⟨mem_univ _,(hinv σ b).trans hb'⟩
        have hle := card_le_card hsub
        rw [← Set.ncard_eq_toFinset_card',hb'',hh] at hle
        omega
    · rw [(hother i hi).resolve_left (fun h => hne i (Ideal.Quotient.eq_zero_iff_mem.mpr h.1))]
      split <;> omega
  rw [← count_fixed hp2 hmf hd hm r hc']
  apply fixed_dvd hb hn hm' hp.pos hd hper r hr'
  intro i hi
  obtain ⟨σ,hσ⟩ := lift_frob (p := p) Q
  have ht (j : A) : r (σ • j) = r j ^ p := by unfold r;rw [he];exact hσ _
  have hs : i ∈ orbit I (σ • i) := by
    rw [← hfiber]
    exact ((ht i).trans hi).symm
  obtain ⟨τ,hτ⟩ := hs
  exact ⟨τ.val * σ, by rw [mul_smul];exact hτ,fun j => by
    rw [mul_smul];exact (hinv τ _).trans (ht j)⟩
end SunFrobBlocks

namespace SunDeep
open SunPartitions SunNewton
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
open SunOddBase
set_option maxHeartbeats 850000 in
lemma strong_restrictions {n : ℕ} :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → ¬ IsPreprimitive (toPermHom f.Gal A).range A →
    ∃ b k : ℕ, 1 < b ∧ 1 < k ∧ b*k = n ∧
      (∀ p : ℕ, p.Prime → 3 < p →
        (p ∣ n+1 → p ∣ b+1 ∧ p ∣ k-1) ∧ (p ∣ n+2 → b ∣ p-2 ∨ p ∣ b+2)) ∧
      (∀ p m d : ℕ, p.Prime → 2 < p → ¬p ∣ m → n+2 = p*m →
        d ∣ p-1 → d ∣ m → m.gcd (p^b.factorial-1) ∣ d → b ∣ p*d-2) := by
  intro f A hi h
  let G := (toPermHom f.Gal A).range
  have ht : IsPretransitive G A := SunBlocks.gal_transitive f hi
  have hn : ∃ B : Set A, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! he
    exact h { toIsPretransitive := ht, isTrivialBlock_of_isBlock := fun {B} => he B }
  obtain ⟨B,hB,hnt⟩ := hn
  let L := f.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hc
  have hfull : IsPretransitive Gal(L/ℚ) A := by
    constructor
    intro a b
    obtain ⟨g,hg⟩ := ht.exists_smul_eq a b
    obtain ⟨σ,hσ⟩ := g.prop
    exact ⟨σ,show (toPermHom f.Gal A σ) a = b by rw [hσ]; exact hg⟩
  have hblock : IsBlock Gal(L/ℚ) B := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro σ
    exact hB.smul_eq_or_disjoint ⟨_,σ,rfl⟩
  have hb : 1 < B.ncard := by
    by_contra! h'
    exact hnt (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h'))
  obtain ⟨k,hk⟩ := hB.ncard_dvd_card ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
  have hk' : 1 < k := by
    by_contra! he
    exact hnt (Or.inr (hB.eq_univ_of_card_lt (by
      rw [hk]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))))
  have hbk := hk.symm.trans hnat
  refine ⟨B.ncard,k,hb,hk',hbk,?_,?_⟩
  rotate_left
  ·
    intro p m d hp hp2 hm hN hd hm' hper
    obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
    exact SunFrobBlocks.frob_test hp hp2 hm hN hc x hx he hr ho hblock
      ((Set.ncard_pos (Set.toFinite _)).mp (by omega)) hd hm' hper
  intro p hp hp3
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q P (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨x,hx,he,hr,hz,ho⟩ := SunBlocks.reciprocal_data n
  let I := Q.inertia Gal(L/ℚ)
  have hne (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have hp2 : 2 < p := by omega
  constructor
  · intro hN
    obtain ⟨a,ha,ha',ho',hmix⟩ := inertia_structure hp hp3 (Or.inl hN) Q hc x hx hne he hr
    have hNQ : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
      exact (under_nat (p := p) Q).mpr hN
    obtain ⟨z,_,hz'⟩ := Ideal.IsPrime.prod_mem_iff.mp (hz.symm ▸ hNQ : (∏ i, -x i) ∈ Q)
    rw [neg_mem_iff] at hz'
    have hu (i : A) (h : x i ∈ Q) : i = z :=
      hx (SunBlocks.unique_zero Q (Nat.succ_pos n) hNQ _ _ h hz' (hr i) (hr z))
    have hz1 : (orbit I z).ncard = 1 := by
      rw [Set.ncard_eq_one]
      refine ⟨z,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
      rintro _ ⟨σ,rfl⟩
      apply hu
      rw [show x (σ • z) = σ.val • x z from he _ _]
      exact (SunBlocks.inertia_mem Q σ.val σ.prop _).mpr hz'
    apply block_congruences hp hN hb hk' hbk
    rw [← hnat]
    exact with_simple I hp hp3 ha hz1 (fun i hi hiz =>
      ho' i hi (fun h => hiz (hu i h))) hmix hblock hb
  · intro hN
    obtain ⟨a,ha,_,ho',hmix⟩ := inertia_structure hp hp3 (Or.inr hN) Q hc x hx hne he hr
    have hu (i : A) : x i ∉ Q := by
      intro h'
      have hpow := Ideal.pow_mem_of_mem Q h' (n+2) (by omega)
      rw [hr] at hpow
      have h1 := Q.sub_mem (Ideal.mul_mem_left _ (((n+1 : ℕ) : 𝓞 L)+1) h') hpow
      rw [sub_sub_cancel] at h1
      have h2 : ((n+2 : ℕ) : 𝓞 L) ∈ Q := by
        exact (under_nat (p := p) Q).mpr hN
      have h3 : (1 : 𝓞 L) ∈ Q := by simpa [Nat.cast_succ] using Q.sub_mem h2 h1
      exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one Q).mpr h3)
    exact no_simple I hp hp2 ha (fun i hi => ho' i hi (hu i))
      hmix hblock hb
end SunDeep

namespace SunIndex
variable {a : ℕ}
lemma two_neighbor (ha : 1 < a) (hne : a ≠ 3) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ 2^a+1 := by
  have h2 : ¬ 2 ∣ 2^a+1 := by
    intro h
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a ≠ 0))).mp h)
  by_contra! hn
  let m := (2^a+1).primeFactorsList.length
  have he : 2^a+1 = 3^m := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by positivity)
    intro q hp hd
    have := hp.two_le
    have hh : q ≠ 2 := by rintro rfl; contradiction
    by_contra hh'
    exact hn q hp (by omega) hd
  have hm : 0 < m := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,pow_zero] at he;have := Nat.two_pow_pos a;omega
  have hd : 3 ∣ 2^a+1 := by rw [he];exact dvd_pow_self _ hm.ne'
  have ho : Odd a := by
    rcases a.even_or_odd with h|h
    · rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,
        show (2:ZMod 3) = -1 by decide,h.neg_one_pow] at hd
      exact ((by decide : (1:ZMod 3)+1 ≠ 0) hd).elim
    exact h
  have h5 : 5 ≤ a := by obtain ⟨l,hl⟩ := ho;omega
  have hbig : 3*a < 2^a+1 := by
    clear he hd ho hm hn h2 ha hne m
    induction a,h5 using Nat.le_induction with
    | base => decide
    | succ a h ih => rw [pow_succ];omega
  have hv := padicValNat.pow_add_pow (by decide : Odd 3) (by decide : 3 ∣ 2+1)
    (by decide : ¬3 ∣ 2) ho
  rw [one_pow,he,← Nat.factorization_def _ Nat.prime_three,Nat.prime_three.factorization_pow,
    Finsupp.single_eq_same,show 2+1 = 3 from rfl,padicValNat.self (by decide : 1 < 3)] at hv
  have hle : 3^padicValNat 3 a ≤ a :=
    Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  rw [he,hv,pow_add,pow_one] at hbig
  omega
end SunIndex

namespace SunShift
variable {n p a : ℕ}
lemma final_level (hp : p.Prime) (ha : 0 < a) (he : n+2 = p^a) :
    ((n+2)*(n+2-1)).factorization p = a := by
  have hd : p ∣ n+2 := by rw [he];exact dvd_pow_self _ ha.ne'
  have hn : ¬ p ∣ n+1 := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hd)
  rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
    show n+2-1 = n+1 by omega,Nat.factorization_eq_zero_of_not_dvd hn,add_zero,
    he,hp.factorization_pow,Finsupp.single_eq_same]

end SunShift

namespace SunOdd
open scoped Classical
open Polynomial OeisA217785 MulAction
variable {n p : ℕ}

lemma nonprime_left (hn : 4 ≤ n) (ho : Odd n) : ¬ (n+1).Prime := by
  obtain ⟨a,ha⟩ := ho
  intro h
  have h2 : 2 ∣ n+1 := by omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp h2
  omega

lemma found (hn : 4 ≤ n) (ho : Odd n) (hc : ¬n.Prime) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) := by
  by_contra! h
  have h3 : ¬3 ∣ n+1 ∨ ¬3 ∣ n+2 := by omega
  have h2 : ¬2 ∣ n+2 := by obtain ⟨a,ha⟩ := ho;omega
  have ht : 3 ∣ n+2 := by
    have hp := Nat.minFac_prime (show n+2 ≠ 1 by omega)
    have hd := Nat.minFac_dvd (n+2)
    have hl := hp.two_le
    have hh : (n+2).minFac ≤ 3 := by
      by_contra! h'
      exact (h _ hp h').2 hd
    have he : (n+2).minFac = 3 := by
      by_contra h'
      rw [show (n+2).minFac = 2 by omega] at hd
      contradiction
    rwa [he] at hd
  let a := (n+1).primeFactorsList.length
  have he : n+1 = 2^a := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hp hd
    have := hp.two_le
    have hl : q ≤ 3 := by by_contra! h'; exact (h q hp h').1 hd
    have hh : q ≠ 3 := by rintro rfl; omega
    omega
  have ha : 1 < a := by
    by_contra! h'
    interval_cases a <;> norm_num at he <;> omega
  have hne : a ≠ 3 := by
    intro hh
    rw [hh] at he
    apply hc
    rw [show n = 7 by omega]
    decide
  obtain ⟨q,hp,hq,hd⟩ := SunIndex.two_neighbor ha hne
  rw [← he] at hd
  exact (h q hp hq).2 hd

lemma cofactor (hp : p.Prime) (hn : 4 ≤ n) (ho : Odd n) (hm : ¬(n+2).Prime)
    {m : ℕ} (he : n+1 = p*m ∨ n+2 = p*m) : 2 ≤ m := by
  by_contra! h
  interval_cases m
  · simp at he
  simp only [mul_one] at he
  rcases he with h|h
  · exact nonprime_left hn ho (h.symm ▸ hp)
  exact hm (h.symm ▸ hp)

lemma primitive_cycle (hn : 4 ≤ n) (ho : Odd n) (hc : ¬ n.Prime) (hm : ¬ (n+2).Prime) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A →
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  intro f A hi hpr
  obtain ⟨q,hp,hq,hd⟩ := found hn ho hc
  obtain ⟨g,hg,hcy,hs⟩ := SunNewton.neighbor_cycle hp hq hd
  have hl : 2*q ≤ n+2 := by
    rcases hd with ⟨m,h⟩|⟨m,h⟩
    · have := Nat.mul_le_mul_left q (cofactor hp hn ho hm (Or.inl h))
      omega
    · have := Nat.mul_le_mul_left q (cofactor hp hn ho hm (Or.inr h))
      omega
  have hcard : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans
      ((natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n))
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hcard
  have ha := SunShort.half hpr hg hcy (by rw [hs,hnat];omega)
  obtain ⟨τ,ht,htc⟩ := SunCycles.full_cycle ha (by omega)
    (fun he => by obtain ⟨a,ha⟩ := he; obtain ⟨b,hb⟩ := ho;omega)
  exact SunCycles.lift_cycle ht htc
end SunOdd

namespace SunOdd
open Polynomial OeisA217785 MulAction
open scoped Classical

lemma triple {n t p : ℕ} (hn : 4 ≤ n) (ho : Odd n) (hm : ¬(n+2).Prime)
    (ht : t = n+1 ∨ t = n+2) (hp : p.Prime) (hp3 : 3 < p) (hd : p ∣ t) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → ¬IsPreprimitive (toPermHom f.Gal A).range A → 3 ≤ t.factorization p := by
  intro f A hi hpr
  have ht0 : t ≠ 0 := by omega
  let m := t / p^(t.factorization p)
  have h0 : ¬p ∣ m := Nat.not_dvd_ordCompl hp ht0
  have he : t = p^(t.factorization p)*m := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hl := (hp.dvd_iff_one_le_factorization ht0).mp hd
  by_contra! hlt
  apply hpr
  rcases (by omega : t.factorization p = 1 ∨ t.factorization p = 2) with hv|hv
  · rw [hv,pow_one] at he
    have hs : n+1 = p*m ∨ n+2 = p*m := by omega
    have := Nat.mul_le_mul_left p (cofactor hp hn ho hm hs)
    exact SunSimple.primitive hp hp3 h0 hs (by omega) hi
  rw [hv] at he
  exact SunLayer.primitive hp hp3 h0 (by omega) hi
end SunOdd

namespace OMA.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1_H2_R1
open SunNewton NumberField Polynomial MulAction OeisA217785
open scoped Classical Pointwise

/-- The finite permutation lemma when the second neighbor is a prime power. -/
def H1 : Prop :=
  ∀ (G A : Type) [Group G] [Fintype A] [MulAction G A] [IsPretransitive G A]
    (I : Subgroup G) (p a : ℕ), p.Prime → 2 < p → 1 < a → Fintype.card A + 2 = p^a →
    (∀ j < a, ∃ i : A, (orbit I i).ncard = if j = 0 then p-2 else p^j*(p-1)) →
    ∀ B : Set A, IsBlock G B → 1 < B.ncard →
      ∀ k : ℕ, 1 < k → B.ncard*k = Fintype.card A → False

/-- The remaining primitivity question. At primes above three, both neighbors
have every nonzero valuation at least three. The second neighbor has at least
two distinct prime divisors. The candidate block size must pass the inertia
and Frobenius tests simultaneously. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Odd n → ¬n.Prime →
    (¬ ∃ p : ℕ, p.Prime ∧ n+1 = 2*p) →
    ¬(n+2).Prime → (¬ ∃ p a : ℕ, p.Prime ∧ 1 < a ∧ n+2 = p^a) →
    (∀ p : ℕ, p.Prime → 3 < p →
      (p ∣ n+1 → 3 ≤ (n+1).factorization p) ∧ (p ∣ n+2 → 3 ≤ (n+2).factorization p)) →
    (∃ b k : ℕ, 1 < b ∧ 1 < k ∧ b*k = n ∧
      (∀ p : ℕ, p.Prime → 3 < p →
        (p ∣ n+1 → p ∣ b+1 ∧ p ∣ k-1) ∧ (p ∣ n+2 → b ∣ p-2 ∨ p ∣ b+2)) ∧
      (∀ p m d : ℕ, p.Prime → 2 < p → ¬p ∣ m → n+2 = p*m →
        d ∣ p-1 → d ∣ m → m.gcd (p^b.factorial-1) ∣ d → b ∣ p*d-2)) →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A

set_option maxHeartbeats 1000000 in
lemma shift_primitive (powers : H1) {p n a : ℕ} (hp : p.Prime) (h2 : 2 < p) (ha : 1 < a)
    (he : n+2 = p^a) (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    IsPreprimitive (toPermHom f.Gal A).range A := by
  intro f A
  by_contra h
  let G := (toPermHom f.Gal A).range
  have ht : IsPretransitive G A := SunBlocks.gal_transitive f hi
  have hn : ∃ B : Set A, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! he
    exact h { toIsPretransitive := ht, isTrivialBlock_of_isBlock := fun {B} => he B }
  obtain ⟨B,hB,hnt⟩ := hn
  let L := f.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hc
  have hfull : IsPretransitive Gal(L/ℚ) A := by
    constructor
    intro a b
    obtain ⟨g,hg⟩ := ht.exists_smul_eq a b
    obtain ⟨σ,hσ⟩ := g.prop
    exact ⟨σ,show (toPermHom f.Gal A σ) a = b by rw [hσ]; exact hg⟩
  have hblock : IsBlock Gal(L/ℚ) B := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro σ
    exact hB.smul_eq_or_disjoint ⟨_,σ,rfl⟩
  have hb : 1 < B.ncard := by
    by_contra! h'
    exact hnt (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h'))
  obtain ⟨k,hk⟩ := hB.ncard_dvd_card ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
  have hk' : 1 < k := by
    by_contra! he
    exact hnt (Or.inr (hB.eq_univ_of_card_lt (by
      rw [hk]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))))
  have hbk := hk.symm.trans hnat
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he',hr,_,ho⟩ := SunBlocks.reciprocal_data n
  let I := Q.inertia Gal(L/ℚ)
  have hne (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have hl (j : ℕ) (hj : j < a) : ∃ i : A, (orbit I i).ncard = if j = 0 then p-2 else p^j*(p-1) := by
    obtain ⟨i,hi,_⟩ := level_orbit h2 (SunShift.final_level hp (by omega) he) hc x hx hne he' hr hj Q
    exact ⟨i,hi⟩
  exact powers _ _ I p a hp h2 ha (by rw [hc,he]) hl B hblock hb k hk' (hbk.trans hc.symm)

theorem main : H1 → H2 → OMA.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1.H2 := by
  intro powers mixed n hn ho hc htwice f hi
  by_cases hm : (n+2).Prime
  · exact SunLift.prime_shift_cycle (by omega) hm
  apply SunOdd.primitive_cycle hn ho hc hm hi
  by_cases he : ∃ p a : ℕ, p.Prime ∧ 1 < a ∧ n+2 = p^a
  · obtain ⟨p,a,hp,ha,h⟩ := he
    have hp2 := hp.two_le
    have hp3 : 2 < p := by
      by_contra! h'
      have hdiv : 2 ∣ n+2 := by
        rw [h,show p=2 by omega]
        exact dvd_pow_self _ (by omega)
      obtain ⟨u,hu⟩ := ho
      omega
    exact shift_primitive powers hp hp3 ha h hi
  by_contra hpr
  have hv (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :=
    And.intro (fun hd : p ∣ n+1 => SunOdd.triple hn ho hm (Or.inl rfl) hp hp3 hd hi hpr)
      (fun hd : p ∣ n+2 => SunOdd.triple hn ho hm (Or.inr rfl) hp hp3 hd hi hpr)
  exact hpr (mixed n hn ho hc htwice hm he hv (SunDeep.strong_restrictions hi hpr) hi)

end OMA.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1_H2_R1
