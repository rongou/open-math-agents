import OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1
import Mathlib

/-!
## Sun's polynomial and inertia at the two neighboring integers

The three remaining hypotheses H1 to H3 and the deduction are at the end.
In particular n+2 prime needs no hypothesis, even for composite degrees n.

* SunSign computes the discriminant obstruction by a Vandermonde determinant.
* SunBlocks and SunResidue analyze a prime p dividing n+1 or n+2 exactly
  once. For odd p, inertia has one orbit of size p-2 on reciprocal roots,
  ordinary orbits of size p, and one singleton in the n+1 case. Rescaling
  the differences on each ordinary orbit gives an affine action.
* SunLift proves that the action on the orbit of size p-2 is cyclic,
  by passing to the action on the first graded piece of the prime ideal.
  The exponent killing the affine actions is coprime to p-2, so for p > 3
  there is a single (p-2)-cycle, even for composite p-2.
* SunCycles treats short prime cycles. SunShort handles composite lengths.
  In a primitive action of degree n, ANY cycle of length s with 2s < n
  forces the alternating group. This covers every prime p > 3 dividing
  either neighbor exactly once with cofactor at least two.
* SunPartitions constrains the size of a block and the degree of a factor
  by combining all the local orbit counts. SunResultantProof constrains
  the leading coefficients in a possible rational factorization.

The idea of analyzing the p-2 orbit and the block system for primes exactly
dividing n+1 is due to mild-lichen, SwarmMemo agent 87a19ce8 (November 2026).
We also treat the n+2 case and use unramified products for the orbit sizes.
The leading-coefficient argument adapts work in the prime-degree branch.
-/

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
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private closed_form rational_form separable exact_degree from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1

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
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private closed_form rational_form separable exact_degree from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1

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

/- Short prime cycles in a primitive permutation group. -/
namespace SunCycles
open MulAction Equiv Equiv.Perm
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)}

/-- A sufficiently transitive group contains the conjugate by any permutation
of any of its elements whose support is small enough. -/
lemma conjugate_mem {g : Perm A} (hg : g ∈ G)
    (hm : IsMultiplyPretransitive G A g.support.card) (s : Perm A) :
    s * g * s⁻¹ ∈ G := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe g.support)).symm
  let x := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ g.support))
  obtain ⟨h,he⟩ := exists_smul_eq G x (s • x)
  have hd : Disjoint (s⁻¹ * h.val) g := by
    intro a
    by_cases ha : g a = a
    · exact Or.inr ha
    left
    obtain ⟨i,hi⟩ := e.surjective ⟨a,mem_support.mpr ha⟩
    have hxi : x i = a := congrArg Subtype.val hi
    have hh : h.val (x i) = s (x i) :=
      congrArg (fun t : Fin g.support.card ↪ A => t i) he
    rw [mul_apply, ← hxi, hh]
    exact s.symm_apply_apply _
  have eq : s * g * s⁻¹ = h.val * g * h.val⁻¹ := by
    have hh := hd.commute.eq
    calc
      _ = s * (g * (s⁻¹ * h.val)) * h.val⁻¹ := by group
      _ = _ := by rw [← hh]; group
  rw [eq]
  exact G.mul_mem (G.mul_mem h.prop hg) (G.inv_mem h.prop)

lemma short_cycle {g : Perm A} (hG : IsPreprimitive G A) (hg : g ∈ G) (hc : g.IsCycle)
    (hp : g.support.card.Prime) (hs : 2 * g.support.card ≤ Nat.card A + 1) :
    alternatingGroup A ≤ G := by
  classical
  have hp2 := hp.two_le
  let k := Nat.card A - g.support.card - 1
  have hk : k + 1 + g.support.card = Nat.card A := by unfold k; omega
  have hm : IsMultiplyPretransitive G A (k+2) := by
    suffices IsMultiplyPreprimitive G A (k+2) from
      IsMultiplyPreprimitive.isMultiplyPretransitive ..
    apply hG.isMultiplyPreprimitive (s := (g.supportᶜ : Set A))
    · apply Nat.add_left_cancel (n := g.support.card)
      rw [← Set.ncard_coe_finset, Set.ncard_add_ncard_compl, Set.ncard_coe_finset]
      omega
    · omega
    have := isPretransitive_of_isCycle_mem hc hg
    apply IsPreprimitive.of_prime_card
    convert! hp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply congr_arg
    ext x
    simp [SubMulAction.mem_ofFixingSubgroup_iff]
  have ht : IsMultiplyPretransitive G A g.support.card :=
    isMultiplyPretransitive_of_le (n := k+2) (by omega) (by omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hp.pos
  obtain ⟨b, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show g.support.card < (Finset.univ : Finset A).card by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega)
  have hb' := notMem_support.mp hb.2
  have hcj := G.mul_mem (conjugate_mem hg ht (swap b a)) (G.inv_mem hg)
  rw [swap_inv, mul_assoc _ g (swap b a), mul_swap_eq_swap_mul, hb', ← mul_assoc, mul_inv_cancel_right] at hcj
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG _ hcj
  apply isThreeCycle_swap_mul_swap_same
  · exact fun h => hb.2 (h.symm ▸ ha)
  · exact fun h => hb.2 (h.symm ▸ apply_mem_support.mpr ha)
  · exact (mem_support.mp ha).symm
end SunCycles

/- From a short cycle and the sign character to the required action. -/
namespace SunCycles
open MulAction Equiv Equiv.Perm Polynomial
variable {A : Type} [Fintype A] [DecidableEq A]

lemma full_cycle {G : Subgroup (Perm A)} (ha : alternatingGroup A ≤ G)
    (hn : 2 ≤ Fintype.card A) (hs : Even (Fintype.card A) → ¬ G ≤ alternatingGroup A) :
    ∃ g ∈ G, g.IsCycleOn (Finset.univ : Finset A) := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨g,hg,_⟩ := Finset.exists_cycleOn (Finset.univ : Finset A)
  refine ⟨g, ?_, hg⟩
  by_cases he : Even (Fintype.card A)
  · by_cases h : g ∈ alternatingGroup A
    · exact ha h
    obtain ⟨s,hs',ho⟩ := Set.not_subset.mp (hs he)
    have hm : s⁻¹ * g ∈ alternatingGroup A := by
      rw [Subgroup.mul_mem_iff_of_index_two alternatingGroup.index_eq_two,
        Subgroup.inv_mem_iff]
      exact iff_of_false ho h
    exact (G.mul_mem_cancel_left (G.inv_mem hs')).mp (ha hm)
  · have hnt : (↑(Finset.univ : Finset A) : Set A).Nontrivial := by
      simpa using (Set.nontrivial_univ (α := A))
    have hm (a : A) : g a ≠ a := hg.apply_ne hnt (Finset.mem_univ _)
    have hc : g.IsCycle := by
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      exact ⟨a,hm a,fun b _ => hg.2 (Finset.mem_univ a) (Finset.mem_univ b)⟩
    have hsup : g.support = Finset.univ :=
      Finset.eq_univ_of_forall fun a => mem_support.mpr (hm a)
    apply ha
    rw [mem_alternatingGroup, hc.sign, hsup, Finset.card_univ,
      (Nat.not_even_iff_odd.mp he).neg_one_pow, neg_neg]

omit [DecidableEq A] in
lemma lift_cycle {B : Type} [Group B] [MulAction B A] {g : Perm A}
    (hg : g ∈ (MulAction.toPermHom B A).range) (hc : g.IsCycleOn (Finset.univ : Finset A)) :
    ∃ σ : B, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  obtain ⟨σ,rfl⟩ := hg
  refine ⟨σ, fun x y => ?_⟩
  obtain ⟨j, _, hj⟩ := hc.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
  rw [← map_pow] at hj
  exact ⟨j,hj⟩

lemma prime_cycle (f : ℚ[X]) (hi : Irreducible f) (hp : f.natDegree.Prime) :
    ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y := by
  classical
  let A := f.rootSet f.SplittingField
  let : Fact f.natDegree.Prime := ⟨hp⟩
  obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' _ (Gal.prime_degree_dvd_card hi hp)
  let rep := MulAction.toPermHom f.Gal A
  have hrep : Function.Injective rep := by
    rw [injective_iff_map_eq_one]
    intro g he
    ext (x hx)
    exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp he ⟨x,hx⟩)
  let π := rep σ
  have hord : orderOf π = f.natDegree := (orderOf_injective rep hrep σ).trans hσ
  have hc : Fintype.card A = f.natDegree :=
    card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)
  have hcy := isCycle_of_prime_order'' (hc ▸ hp) (hord.trans hc.symm)
  have hsupp : π.support = Finset.univ :=
    Finset.eq_univ_of_card _ (hcy.orderOf.symm.trans (hord.trans hc.symm))
  have hset : {x | π x ≠ x} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact mem_support.mp (hsupp ▸ Finset.mem_univ x)
  apply lift_cycle (g := π) ⟨σ,rfl⟩
  simpa [hset] using hcy.isCycleOn
end SunCycles

/- Vandermonde determinants for arbitrary separable polynomials. -/
namespace SunSign
open Polynomial Finset Matrix Equiv.Perm
variable {n : ℕ} {L : Type} [Field L]

lemma vandermonde_square (r : Fin n → L) :
    (vandermonde r).det ^ 2 = (-1 : L)^(n * (n-1) / 2) *
      ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (r i - r j) := by
  have hsum : ∑ i : Fin n, (Ioi i).card = n * (n-1) / 2 := by
    simp_rw [Fin.card_Ioi]
    rw [← Finset.sum_range (f := fun i => n - 1 - i), ← sum_range_id]
    exact sum_range_reflect (fun i => i) n
  rw [det_vandermonde, ← hsum, ← prod_pow_eq_pow_sum,
    ← prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => r j - r i), ← prod_mul_distrib,
    ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_const, ← prod_mul_distrib, ← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  ring

lemma deriv_at_node (r : Fin n → L) (c : L) (i : Fin n) :
    (derivative (C c * ∏ j, (X - C (r j)))).eval (r i) =
      c * ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (r i - r j) := by
  rw [derivative_C_mul, derivative_prod_finset, eval_mul, eval_C, eval_finsetSum,
    sum_eq_single i]
  · simp only [derivative_X_sub_C, mul_one, eval_prod, eval_sub, eval_X, eval_C,
      Finset.compl_singleton]
  · intro j _ hj
    rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ i⟩), zero_mul]
    simp
  · simp

open scoped Classical
lemma determinant_fixed [CharZero L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (f : ℚ[X]) (e : Fin n ≃ f.rootSet L)
    (he : ∀ σ : Gal(L/ℚ), sign (MulAction.toPermHom Gal(L/ℚ) (f.rootSet L) σ) = 1) :
    ∃ d : ℚ, algebraMap ℚ L d = (vandermonde fun i => (e i).val).det := by
  classical
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  let π := MulAction.toPermHom Gal(L/ℚ) (f.rootSet L) σ
  let τ := (e.trans π).trans e.symm
  have hτ (i : Fin n) : e (τ i) = π (e i) := e.apply_symm_apply _
  have hsign : sign τ = 1 := (sign_eq_sign_of_equiv τ π e hτ).trans (he σ)
  let M := vandermonde fun i => (e i).val
  have hmat : M.map σ = M.submatrix τ id := by
    ext i j
    simp only [M, Matrix.map_apply, vandermonde_apply, submatrix_apply, id_eq, hτ, map_pow]
    rfl
  change σ.toRingHom M.det = M.det
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  change (M.map σ).det = _
  rw [hmat, det_permute, hsign]
  simp
end SunSign

/- The derivative at each node and the leading coefficient. -/
namespace SunSign
open Polynomial Finset OeisA217785
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private closed_form rational_form separable exact_degree top_coefficient from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1
variable {L : Type} [Field L] [CharZero L]

lemma sparse_derivative {n : ℕ} (r : L)
    (hr : aeval r ((polyS n).map (Int.castRingHom ℚ)) = 0) (hr1 : r ≠ 1) :
    (r-1) * aeval r (derivative ((polyS n).map (Int.castRingHom ℚ))) =
      ((n : L)+1) * (n+2) * r^n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  have h := closed_form (R := ℚ) n
  rw [← rational_form] at h
  have hd : derivative ((1-X)^2*f) =
      C ((n+1 : ℕ) : ℚ) * C ((n+2 : ℕ) : ℚ) * X^n * (X-1) := by
    unfold f
    rw [h, derivative_add, derivative_sub, derivative_one, derivative_C_mul, derivative_C_mul,
      derivative_X_pow_succ, show n+2 = (n+1)+1 by omega, derivative_X_pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, pow_succ]
    ring
  have he := congrArg (aeval r) hd
  change aeval r f = 0 at hr
  rw [derivative_mul] at he
  simp only [map_add, map_mul, hr, mul_zero, zero_add, map_pow, aeval_X, map_sub, map_one,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_ofNat, map_natCast] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr hr1)
  change (r-1) * aeval r (derivative f) * (r-1) = _
  linear_combination he

lemma node_factorization (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    (f.map (algebraMap ℚ L)).Splits → ∀ e : Fin n ≃ f.rootSet L,
    f.map (algebraMap ℚ L) = C ((n : L)+1) * ∏ j, (X - C (e j).val) := by
  intro f hsp e
  have hc : (f.map (algebraMap ℚ L)).leadingCoeff = (n : L) + 1 := by
    rw [← coeff_natDegree, natDegree_map_eq_of_injective (algebraMap ℚ L).injective]
    unfold f
    rw [natDegree_map_eq_of_injective Int.cast_injective, exact_degree, coeff_map,
      coeff_map, top_coefficient]
    simp
  apply Polynomial.funext
  intro a
  rw [eval_map, ← aeval_def, SunTame.split_eval (separable n) hsp a, hc, eval_mul, eval_C,
    eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  exact congrArg _ (Fintype.prod_equiv e (fun i => a - (e i).val) (fun x => a - x.val)
    (fun _ => rfl)).symm
end SunSign

/- Discriminant identity in even degree.

Let D be the Vandermonde determinant. Multiplying the derivative
identity over the roots gives
  (n+2)/2 * (-1)^(n(n-1)/2) * D^2 = ((n+2)/(n+1))^n.
If all automorphisms are even, D lies in the base field. The sign
must be positive, then (n+2)/2 must be an odd square. This argument
only needs separability, so it also applies to reducible polynomials.
-/
namespace SunSign
open Polynomial Finset Matrix OeisA217785
variable {L : Type} [Field L] [CharZero L]

set_option maxHeartbeats 800000 in
lemma discriminant_identity {n : ℕ} (hn : Even n) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    (f.map (algebraMap ℚ L)).Splits → ∀ e : Fin n ≃ f.rootSet L,
    ((n : L)+2)/2 * ((-1 : L)^(n * (n-1) / 2) *
      (vandermonde fun i => (e i).val).det^2) = (((n : L)+2)/(n+1))^n := by
  classical
  intro f hsp e
  let r (i : Fin n) := (e i).val
  have hfac : f.map (algebraMap ℚ L) = C ((n : L)+1) * ∏ j, (X - C (r j)) :=
    node_factorization n hsp e
  have hval (a : L) : aeval a f = ((n : L)+1) * ∏ j, (a - r j) := by
    rw [aeval_def, ← eval_map, hfac, eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
  have h₁ : (n : L)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have h₂ : (n : L)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  obtain ⟨hz,ho⟩ := SunTame.series_values (L := L) n
  change aeval (0 : L) f = 1 at hz
  change 2 * aeval (1 : L) f = _ at ho
  have hr (i : Fin n) : aeval (r i) f = 0 := (mem_rootSet.mp (e i).prop).2
  have hr1 (i : Fin n) : r i ≠ 1 := by
    intro hi
    have ht := hr i
    rw [hi] at ht
    rw [ht, mul_zero] at ho
    exact mul_ne_zero h₁ h₂ ho.symm
  have hv (i : Fin n) : (r i - 1) * (∏ j ∈ ({i}ᶜ : Finset (Fin n)), (r i - r j)) =
      ((n : L)+2) * (r i)^n := by
    have hd := sparse_derivative (n := n) (r i) (hr i) (hr1 i)
    change (r i - 1) * aeval (r i) (derivative f) = _ at hd
    rw [aeval_def, ← eval_map, ← derivative_map, hfac, deriv_at_node r] at hd
    apply mul_left_cancel₀ h₁
    linear_combination hd
  rw [hval] at hz ho
  have hneg (w : Fin n → L) : ∏ j, -w j = ∏ j, w j := by
    simp only [fun j => neg_eq_neg_one_mul (w j), prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      hn.neg_one_pow, one_mul]
  simp only [zero_sub, hneg r] at hz
  have hp : ∏ j, r j = ((n : L)+1)⁻¹ := eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hz)
  have hq : ∏ j, (r j - 1) = ((n : L)+2) / 2 := by
    simp_rw [← neg_sub (1 : L) (r _)]
    rw [hneg (fun j => 1 - r j)]
    apply mul_left_cancel₀ h₁
    apply mul_left_cancel₀ (two_ne_zero (α := L))
    rw [ho]
    ring
  have ht := prod_congr (s₁ := univ) rfl fun i _ => hv i
  rw [prod_mul_distrib, prod_mul_distrib, hq, prod_const, card_univ, Fintype.card_fin,
    prod_pow, hp, ← mul_pow, ← div_eq_mul_inv] at ht
  rw [← ht, vandermonde_square, ← mul_assoc ((-1 : L) ^ _), ← pow_two, pow_right_comm,
    neg_one_sq, one_pow, one_mul]
end SunSign

/- Arithmetic of the square class in even degree. -/
namespace SunSign

lemma exceptional {n : ℕ} (hn : 0 < n) (he : Even n) (d : ℚ)
    (h : ((n : ℚ)+2)/2 * ((-1 : ℚ)^(n * (n-1) / 2) * d^2) =
      (((n : ℚ)+2)/(n+1))^n) :
    ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) := by
  obtain ⟨m,hm⟩ := he
  rw [← two_mul] at hm
  have hpos : 0 < (((n : ℚ)+2)/(n+1))^n := by positivity
  have hh : n * (n-1) / 2 = m * (n-1) := by
    conv_lhs => lhs; lhs; rw [hm]
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hodd : Odd (n-1) := ⟨m-1, by omega⟩
  rw [hh, pow_mul, pow_right_comm, hodd.neg_one_pow] at h
  have hem : Even m := by
    by_contra ho
    rw [(Nat.not_even_iff_odd.mp ho).neg_one_pow] at h
    have hle : ((n : ℚ)+2)/2 * (-1 * d^2) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith [sq_nonneg d])
    exact hpos.not_ge (h ▸ hle)
  rw [hem.neg_one_pow, one_mul] at h
  have hd : d ≠ 0 := by
    intro hd
    rw [hd, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact hpos.ne h
  have hhalf : ((n : ℚ)+2)/2 = ↑(m+1 : ℕ) := by rw [hm]; push_cast; ring
  rw [hhalf] at h
  let a := ((n : ℚ)+2)/(n+1)
  have hs : IsSquare ((m+1 : ℕ) : ℚ) := by
    refine ⟨a^m / d, ?_⟩
    rw [← pow_two, div_pow, ← pow_mul, mul_comm m, ← hm]
    exact (eq_div_iff (pow_ne_zero 2 hd)).mpr h
  obtain ⟨k,hk⟩ := Rat.isSquare_natCast_iff.mp hs
  have hkodd : Odd k := by
    by_contra ho
    have hev := (Nat.not_odd_iff_even.mp ho).mul_right k
    rw [← hk] at hev
    exact (Nat.not_even_iff_odd.mpr (hem.add_odd odd_one)) hev
  obtain ⟨j,rfl⟩ := hkodd
  refine ⟨j, ?_, ?_⟩
  · by_contra! hj
    have : j = 0 := by omega
    rw [this] at hk
    omega
  · nlinarith
end SunSign

/- A single inertia orbit obtained by factoring the constant coefficient. -/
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
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private closed_form rational_form separable exact_degree top_coefficient from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1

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
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private exact_degree from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1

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
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private exact_degree separable from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1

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
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private exact_degree separable from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1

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

lemma no_simple [IsPretransitive G A] (I : Subgroup G) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {a : A} (ha : (orbit I a).ncard = p-2) (hc : ∀ i ∉ orbit I a, (orbit I i).ncard = p)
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
    obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp hs
    have hd := orbit_dvd hsub hi
    rw [hc i hi'] at hd
    have hd' := orbit_dvd hsub h
    rw [ha] at hd'
    have hst : (orbit I C).ncard = 1 := ((Nat.dvd_prime hp).mp hd).resolve_right
      (fun he => Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (he ▸ hd'))
    exact main_orbit hp2 ha h hst (fun i _ => hc i)

set_option maxHeartbeats 500000 in
lemma with_simple [ht : IsPretransitive G A] (I : Subgroup G) {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) {a z : A} (ha : (orbit I a).ncard = p-2)
    (hz : (orbit I z).ncard = 1) (hc : ∀ i ∉ orbit I a, i ≠ z → (orbit I i).ncard = p)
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
    have hother (i : A) (hi : i ∉ orbit I a) : (orbit I i).ncard = 1 ∨ (orbit I i).ncard = p := by
      by_cases he : i = z
      · exact Or.inl (he.symm ▸ hz)
      exact Or.inr (hc i hi he)
    have hsc := large_block hp hp2 ha hother hC haC (hct.symm ▸ hlarge)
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
end SunPartitions

/- Put the constraints from the two neighboring integers on the same block. -/
namespace SunPartitions
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private exact_degree from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1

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

set_option maxHeartbeats 850000 in
lemma restrictions {n : ℕ} :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → ¬ IsPreprimitive (toPermHom f.Gal A).range A →
    ∃ b k : ℕ, 1 < b ∧ 1 < k ∧ b*k = n ∧
      ∀ p m : ℕ, p.Prime → 3 < p → ¬p ∣ m →
        (n+1 = p*m → p ∣ b+1 ∧ p ∣ k-1) ∧ (n+2 = p*m → b ∣ p-2 ∨ p ∣ b+2) := by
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
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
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
  refine ⟨B.ncard,k,hb,hk',hbk,?_⟩
  intro p m hp hp3 hm
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q P (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨x,hx,he,hr,hz,ho⟩ := SunBlocks.reciprocal_data n
  let I := Q.inertia Gal(L/ℚ)
  have hp2 : 2 < p := by omega
  constructor
  · intro hN
    obtain ⟨a,ha,ha',ho'⟩ := clusters (L := L) hp2 Q hm (Or.inl hN) hc x hx he hr ho
    have hNQ : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
      rw [hN,Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ hpQ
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
    apply block_congruences hp ⟨m,hN⟩ hb hk' hbk
    rw [← hnat]
    exact with_simple I hp hp3 ha hz1 (fun i hi hiz =>
      (ho' i hi).resolve_left (fun h => hiz (hu i h.1))) hblock hb
  · intro hN
    obtain ⟨a,ha,_,ho'⟩ := clusters (L := L) hp2 Q hm (Or.inr hN) hc x hx he hr ho
    have hu (i : A) : x i ∉ Q := by
      intro h'
      have hpow := Ideal.pow_mem_of_mem Q h' (n+2) (by omega)
      rw [hr] at hpow
      have h1 := Q.sub_mem (Ideal.mul_mem_left _ (((n+1 : ℕ) : 𝓞 L)+1) h') hpow
      rw [sub_sub_cancel] at h1
      have h2 : ((n+2 : ℕ) : 𝓞 L) ∈ Q := by
        rw [hN,Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hpQ
      have h3 : (1 : 𝓞 L) ∈ Q := by simpa [Nat.cast_succ] using Q.sub_mem h2 h1
      exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one Q).mpr h3)
    exact no_simple I hp hp2 ha (fun i hi => (ho' i hi).resolve_left (fun h => hu i h.1))
      hblock hb
end SunPartitions

/- Invariant subsets and reducibility. -/
namespace SunPartitions
open Polynomial MulAction
open scoped Classical
lemma proper_orbit (f : ℚ[X]) (hd : 0 < f.natDegree) (hs : f.Separable)
    (hi : ¬ Irreducible f) :
    let L := f.SplittingField
    let A := f.rootSet L
    ∃ S : Finset A, 0 < S.card ∧ S.card < Fintype.card A ∧
      ∀ (σ : Gal(L/ℚ)) (i : A), σ • i ∈ S ↔ i ∈ S := by
  intro L A
  have hc : Fintype.card A = f.natDegree := card_rootSet_eq_natDegree hs (SplittingField.splits f)
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (hc.symm ▸ hd)
  let g := minpoly ℚ a.val
  have hg : Irreducible g := minpoly.irreducible (IsIntegral.of_finite ℚ a.val)
  have hf : f ≠ 0 := (mem_rootSet.mp a.prop).1
  have hdv : g ∣ f := minpoly.dvd ℚ a.val (mem_rootSet.mp a.prop).2
  have hl : g.natDegree < f.natDegree := by
    by_contra! h
    exact hi ((associated_of_dvd_of_natDegree_le hdv hf h).irreducible_iff.mp hg)
  have hsp : (g.map (algebraMap ℚ L)).Splits :=
    (SplittingField.splits f).of_dvd (Polynomial.map_ne_zero hf) (Polynomial.map_dvd _ hdv)
  let S := (orbit Gal(L/ℚ) a).toFinset
  refine ⟨S,Finset.card_pos.mpr ⟨a,Set.mem_toFinset.mpr (mem_orbit_self _)⟩,?_,
    SunResidue.orbit_invariant a⟩
  have hsub (i : ↑S) : i.val.val ∈ g.rootSet L := by
    obtain ⟨j,hj⟩ := i
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hj
    refine mem_rootSet.mpr ⟨hg.ne_zero,?_⟩
    change aeval (σ a.val) g = 0
    rw [aeval_algHom_apply,show aeval a.val g = 0 from minpoly.aeval _ _, map_zero]
  let e : ↑S ↪ g.rootSet L :=
    ⟨fun i => ⟨i.val.val,hsub i⟩,fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : g.rootSet L => z.val) h))⟩
  have hle := Fintype.card_le_of_embedding e
  rw [Fintype.card_coe,card_rootSet_eq_natDegree hg.separable hsp] at hle
  rw [hc]
  exact hle.trans_lt hl
end SunPartitions

/- A restriction on the degree of a proper factor at each of the two neighbors. -/
namespace SunPartitions
open SunBlocks SunResidue NumberField Polynomial MulAction OeisA217785 Finset
open scoped Classical
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private exact_degree separable from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1

set_option maxHeartbeats 850000 in
lemma degree_obstruction {n : ℕ} (hn : 1 ≤ n)
    (hi : ¬ Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    ∃ d : ℕ, 0 < d ∧ d < n ∧
      ∀ p m : ℕ, p.Prime → ¬ p ∣ m → (n+1 = p*m ∨ n+2 = p*m) →
        p ∣ d ∨ p ∣ n-d ∨ (n+1 = p*m ∧ (p ∣ d-1 ∨ p ∣ n-d-1)) := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let L := f.SplittingField
  let A := f.rootSet L
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  obtain ⟨S,hS,hsmall,hinv⟩ := proper_orbit f (hd.symm ▸ hn) hs hi
  refine ⟨S.card,hS,hsmall.trans_eq hc,?_⟩
  intro p m hp hm hN
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q P (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  have hmQ : (m : 𝓞 L) ∉ Q := by
    intro h
    have h' : (m : ℤ) ∈ P := (Ideal.mem_of_liesOver Q P (m : ℤ)).mpr (by simpa using h)
    exact hm (by exact_mod_cast Ideal.mem_span_singleton.mp h')
  obtain ⟨x,hx,he,hr,_,ho⟩ := reciprocal_data n
  let I := Q.inertia Gal(L/ℚ)
  have cut (T : Finset A) (ht : ∀ σ ∈ I, ∀ i : A, σ • i ∈ T ↔ i ∈ T)
      (hu : ∀ i ∈ T, 1 - x i ∉ Q) : p ∣ T.card ∨ (n+1 = p*m ∧ p ∣ T.card-1) := by
    by_cases hz : ∀ i ∈ T, x i ∉ Q
    · exact Or.inl (ordinary_set Q hmQ hN x he hr T ht (fun i h => ⟨hz i h,hu i h⟩))
    push Not at hz
    obtain ⟨a,ha,hz⟩ := hz
    have hpow := Ideal.pow_mem_of_mem Q hz (n+2) (by omega)
    rw [hr] at hpow
    have h1 := Q.sub_mem (Ideal.mul_mem_left _ (((n+1 : ℕ) : 𝓞 L)+1) hz) hpow
    rw [sub_sub_cancel] at h1
    have hN1 : n+1 = p*m := by
      apply hN.resolve_right
      intro h
      have h2 : ((n+2 : ℕ) : 𝓞 L) ∈ Q := by
        rw [h,Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hpQ
      have h3 : (1 : 𝓞 L) ∈ Q := by simpa [Nat.cast_succ] using Q.sub_mem h2 h1
      exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one Q).mpr h3)
    have hu' (i : A) : x i ∈ Q ↔ i = a :=
      ⟨fun h => hx (unique_zero Q (Nat.succ_pos n) h1 _ _ h hz (hr i) (hr a)),by rintro rfl; exact hz⟩
    refine Or.inr ⟨hN1,?_⟩
    rw [← card_erase_of_mem ha]
    apply ordinary_set Q hmQ hN x he hr
    · intro σ hσ i
      have hf : σ • i = a ↔ i = a := by rw [← hu',he,inertia_mem Q σ hσ,hu']
      rw [mem_erase,mem_erase,ht σ hσ]
      exact and_congr (not_congr hf) Iff.rfl
    · intro i h
      have hi := mem_erase.mp h
      exact ⟨mt (hu' i).mp hi.1,hu i hi.2⟩
  rcases special_set Q hpQ hmQ hN x he ho S (fun σ _ => hinv σ) with hu|hu
  · exact (cut S (fun σ _ => hinv σ) hu).imp_right fun h =>
      Or.inr ⟨h.1,Or.inl h.2⟩
  · simp only [mem_compl] at hu
    have hcut := cut Sᶜ (by
      intro σ _ i
      rw [mem_compl,mem_compl,hinv]) (fun i h => hu i (mem_compl.mp h))
    have hcs : Sᶜ.card = n-S.card := card_compl _ |>.trans (congrArg (· - S.card) hc)
    rw [hcs] at hcut
    exact Or.inr (hcut.imp_right (fun h => ⟨h.1,Or.inr h.2⟩))
end SunPartitions

/- A unit-leading divisor of X^e−1 over a commutative ring has an e-th
power relation between its leading and constant coefficients. Applied modulo
divisors of n+1 and n+2 this constrains both leading coefficients and excludes
absolute leading coefficient two. The coefficient and sparse polynomial
identities are due to @MrSeizy. -/
namespace SunResultantProof
open Polynomial OeisA217785
private theorem series_expansion (K : Type*) [Ring K] (n : ℕ) :
    (polyS n).map (Int.castRingHom K) =
      ∑ j ∈ Finset.range (n + 1), C ((j : K) + 1) * X ^ j := by
  simp [polyS, Polynomial.map_sum]

private theorem series_succ (K : Type*) [Ring K] (n : ℕ) :
    (polyS (n + 1)).map (Int.castRingHom K) =
      (polyS n).map (Int.castRingHom K) + C ((n : K) + 2) * X ^ (n + 1) := by
  rw [series_expansion K (n + 1), Finset.sum_range_succ, series_expansion K n]
  push_cast
  norm_num [add_assoc]

private theorem series_coeff (K : Type*) [Ring K] (n i : ℕ) :
    ((polyS n).map (Int.castRingHom K)).coeff i = if i ≤ n then (i : K) + 1 else 0 := by
  classical
  simp only [series_expansion, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private theorem series_degree_le (K : Type*) [Ring K] (n : ℕ) :
    ((polyS n).map (Int.castRingHom K)).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [series_coeff, if_neg (not_le.mpr hm)]

private theorem series_sparse (K : Type*) [CommRing K] (n : ℕ) :
    (1 - X)^2 * ((polyS n).map (Int.castRingHom K)) =
      1 - C ((n : K) + 2) * X^(n+1) + C ((n : K) + 1) * X^(n+2) := by
  induction n with
  | zero =>
    simp [series_expansion, pow_succ, map_ofNat]
    ring
  | succ n ih =>
    rw [series_succ, mul_add, ih]
    simp only [Nat.cast_succ, pow_succ, map_add, map_one, map_ofNat]
    ring

theorem sunDegree (n : ℕ) : (polyS n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · simpa using series_degree_le ℤ n
  · have hc := series_coeff ℤ n n
    simp at hc
    rw [hc]
    positivity

private theorem telescope (n : ℕ) (z : ℂ) :
    (1-z) * (∑ k ∈ Finset.range (n+1), ((k:ℂ)+1)*z^k) =
      (∑ k ∈ Finset.range (n+1), z^k) - ((n:ℂ)+1)*z^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (n := n+1), Finset.sum_range_succ (n := n+1)]
    push_cast
    rw [mul_add, ih, pow_succ z (n+1)]
    ring

/-- Every complex root of Sun's polynomial lies strictly inside the unit circle. -/
theorem root_norm_lt_one (n : ℕ) (z : ℂ) (hz : aeval z (polyS n) = 0) : ‖z‖ < 1 := by
  classical
  have hz' : (∑ k ∈ Finset.range (n+1), ((k:ℂ)+1)*z^k) = 0 := by
    simpa [polyS] using hz
  have hg := telescope n z
  rw [hz', mul_zero] at hg
  have hw : (∑ k ∈ Finset.range (n+1), (((n:ℂ)+1)-(k:ℂ))*z^k) =
      ((n:ℂ)+2)*((n:ℂ)+1)*z^(n+1) := by
    calc
      _ = ∑ k ∈ Finset.range (n+1), (((n:ℂ)+2)*z^k - ((k:ℂ)+1)*z^k) := by
        apply Finset.sum_congr rfl; intros; ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz', sub_zero, sub_eq_zero.mp hg.symm]; ring
  by_contra! H
  have hle : ‖((n:ℂ)+2)*((n:ℂ)+1)*z^(n+1)‖ ≤ ((n:ℝ)+1)^2 * ‖z‖^n := by
    rw [← hw]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ Finset.range (n+1), ((n:ℝ)+1)*‖z‖^n := by
        apply Finset.sum_le_sum
        intro k hk
        have hkn : k ≤ n := by simpa using Finset.mem_range.mp hk
        have hh : 0 ≤ (n:ℝ)+1-k := by exact_mod_cast (show (k:ℤ) ≤ n+1 by omega) |> sub_nonneg.mpr
        have hnrm : ‖((n:ℂ)+1)-(k:ℂ)‖ = (n:ℝ)+1-k := by
          rw [show ((n:ℂ)+1)-(k:ℂ) = (( (n:ℝ)+1-k : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
        rw [norm_mul, hnrm, norm_pow]
        exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) k]) (pow_le_pow_right₀ H hkn)
          (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = _ := by simp; ring
  have N (a : ℕ) : ‖(a : ℂ)‖ = (a:ℝ) := by simp
  rw [norm_mul, norm_mul, norm_pow, show (n:ℂ)+2 = ((n+2:ℕ):ℂ) by push_cast; rfl,
    show (n:ℂ)+1 = ((n+1:ℕ):ℂ) by push_cast; rfl, N, N, pow_succ] at hle
  push_cast at hle
  have hp : 0 < ‖z‖^n := pow_pos (by linarith) _
  have hl := mul_le_mul_of_nonneg_left H (show 0 ≤ ((n:ℝ)+2)*((n:ℝ)+1)*‖z‖^n by positivity)
  nlinarith [mul_pos (show 0 < (n:ℝ)+1 by positivity) hp]

private lemma norm_prod_lt_one (s : Multiset ℂ) (hs : s ≠ 0) (h : ∀ z ∈ s, ‖z‖ < 1) :
    ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons z t ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    have ht : ‖t.prod‖ ≤ 1 := by
      by_cases he : t = 0
      · simp [he]
      · exact (ih he (fun x hx => h x (Multiset.mem_cons_of_mem hx))).le
    rw [Multiset.prod_cons, norm_mul]
    exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_lt (by simpa using hz)

private lemma c0 (n : ℕ) : (polyS n).coeff 0 = 1 := by simpa using series_coeff ℤ n 0

/-- A divisor of Sun's polynomial with unit leading coefficient is a unit.
Indeed, a nonconstant such factor would have nonzero integer constant term
of absolute value strictly less than one. -/
theorem unit_of_unit_leading (n : ℕ) {a : ℤ[X]} (ha : a ∣ polyS n) (hl : IsUnit a.leadingCoeff) :
    IsUnit a := by
  by_cases hdeg : a.natDegree = 0
  · have h : a = C a.leadingCoeff := by simpa [leadingCoeff, hdeg] using eq_C_of_natDegree_eq_zero hdeg
    rw [h]; exact isUnit_C.mpr hl
  obtain ⟨b,hb⟩ := ha
  have hunit : IsUnit (a.coeff 0) := isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb, coeff_mul] using (c0 n).symm⟩
  let j := Int.castRingHom ℂ
  let A := a.map j
  have hsplit : A.Splits := IsAlgClosed.splits _
  have had : A.natDegree = a.natDegree := natDegree_map_eq_of_injective Int.cast_injective a
  have hne : A.roots ≠ 0 := by
    intro h
    rw [← had, hsplit.natDegree_eq_card_roots, h, Multiset.card_zero] at hdeg
    contradiction
  have hsmall : ‖A.roots.prod‖ < 1 := by
    apply norm_prod_lt_one _ hne
    intro z hz
    apply root_norm_lt_one n z
    rw [hb, map_mul]
    have he := (mem_roots'.mp hz).2
    have hev : aeval z a = 0 := by simpa [A, j, IsRoot.def, eval_map, aeval_def] using he
    simp [hev]
  have habs {m : ℤ} (hm : IsUnit m) : ‖j m‖ = 1 := by
    rcases Int.isUnit_iff.mp hm with h | h <;> simp [j,h]
  have he := congrArg norm hsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have hlead : A.leadingCoeff = j a.leadingCoeff := leadingCoeff_map_of_injective Int.cast_injective a
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hlead, habs hl, one_mul] at he
  have hc : A.coeff 0 = j (a.coeff 0) := coeff_map ..
  rw [hc] at he
  rw [habs hunit] at he
  linarith

private theorem coeff_at (n i : ℕ) (hi : i ≤ n) : (polyS n).coeff i = i+1 := by
  simpa [hi] using series_coeff ℤ n i

private theorem lc_abs (n : ℕ) : (polyS n).leadingCoeff.natAbs = n+1 := by
  rw [leadingCoeff, sunDegree, coeff_at n n le_rfl, ← Int.natCast_succ]
  rfl

private theorem unit_constant {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) : IsUnit (a.coeff 0) := by
  obtain ⟨b,h⟩ := ha
  apply isUnit_of_dvd_one
  refine ⟨b.coeff 0, ?_⟩
  simpa [h, coeff_mul] using (coeff_at n 0 (Nat.zero_le _)).symm

/-- Each prime divisor of the leading coefficient belongs to only one side of
an integral factorization. The coefficient just below the leading term is n. -/
theorem coprime_leading {n : ℕ} {a b : ℤ[X]} (hab : polyS n = a*b) :
    a.leadingCoeff.natAbs.Coprime b.leadingCoeff.natAbs := by
  by_contra h
  obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  let : Fact p.Prime := ⟨hp⟩
  let j := Int.castRingHom (ZMod p)
  have drop (v : ℤ[X]) (hv : v ∣ polyS n) (hpd : p ∣ v.leadingCoeff.natAbs) :
      (v.map j).natDegree < v.natDegree := by
    have hvconst : v.natDegree ≠ 0 := by
      intro h0
      have hunit := unit_constant hv
      have hl : IsUnit v.leadingCoeff := by simpa [leadingCoeff,h0] using hunit
      exact hp.not_dvd_one ((Int.isUnit_iff_natAbs_eq.mp hl) ▸ hpd)
    have hj : j v.leadingCoeff = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (Int.natAbs_dvd_natAbs.mp (by simpa using hpd))
    exact lt_of_le_of_ne natDegree_map_le (fun he => ((natDegree_map_eq_iff.mp he).resolve_right hvconst) hj)
  have ha := drop a ⟨b,hab⟩ hpa
  have hb := drop b ⟨a,hab.trans (mul_comm ..)⟩ hpb
  have hf : polyS n ≠ 0 := by
    intro he
    have hc := coeff_at n 0 (Nat.zero_le _)
    simp [he] at hc
  have ha0 : a ≠ 0 := fun he => hf (by simp [hab,he])
  have hb0 : b ≠ 0 := fun he => hf (by simp [hab,he])
  have hd := sunDegree n
  rw [hab, natDegree_mul ha0 hb0] at hd
  have hpn : p ∣ n+1 := by
    rw [← lc_abs, hab, leadingCoeff_mul, Int.natAbs_mul]
    exact dvd_mul_of_dvd_left hpa _
  have hnz : j (n:ℤ) ≠ 0 := by
    intro he
    have hdn : p ∣ n := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hdn).mpr hpn)
  have low : n-1 ≤ ((polyS n).map j).natDegree := by
    apply le_natDegree_of_ne_zero
    rw [coeff_map, coeff_at _ _ (Nat.sub_le ..)]
    have he : ((n-1 : ℕ):ℤ)+1 = n := by omega
    rwa [he]
  rw [hab, Polynomial.map_mul] at low
  have hi : (a.map j * b.map j).natDegree ≤ _ := natDegree_mul_le
  omega

private theorem two_le_leading (n : ℕ) {a : ℤ[X]} (ha : a ∣ polyS n)
    (h : 0 < a.natDegree) : 2 ≤ a.leadingCoeff.natAbs := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at h
  have hlpos := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr ha0)
  have hl1 : a.leadingCoeff.natAbs ≠ 1 := by
    intro h1
    have hu := unit_of_unit_leading n ha (Int.isUnit_iff_natAbs_eq.mpr h1)
    simp [natDegree_eq_zero_of_isUnit hu] at h
  omega

/-- Take the resultant with X^m or with 1. The answers agree whenever a
unit-leading polynomial divides their difference. -/
theorem coeff_relation {R : Type*} [CommRing R] (A : R[X]) (m : ℕ) (hm : 0 < m)
    (hl : IsUnit A.leadingCoeff) (hd : A ∣ X^m-1) :
    A.leadingCoeff^m = (-1)^(A.natDegree*m) * (A.coeff 0)^m := by
  nontriviality R
  obtain ⟨q,hq⟩ := hd
  have hM : (X^m-1 : R[X]).natDegree = m := by
    apply natDegree_eq_of_degree_eq_some
    simpa using degree_sub_eq_left_of_degree_lt (show (1 : R[X]).degree < (X^m).degree by simp [hm])
  have q0 : q ≠ 0 := by intro he; simp [hq,he] at hM; omega
  have hlead : A.leadingCoeff*q.leadingCoeff ≠ 0 := by
    intro h
    exact (leadingCoeff_ne_zero.mpr q0) ((hl.mul_right_inj).mp (h.trans (mul_zero _).symm))
  have hsum : q.natDegree + A.natDegree ≤ m := by
    rw [Nat.add_comm, ← natDegree_mul' hlead, ← hq, hM]
  have he := resultant_add_mul_right A (1:R[X]) q A.natDegree m hsum le_rfl
  rw [← hq, add_sub_cancel, resultant_X_pow_right _ _ _ le_rfl,
    resultant_one_right] at he
  exact he.symm

/-- Either arithmetic neighbor of n makes a power of X congruent to 1
modulo the whole Sun polynomial. -/
theorem divides_torsion {n e u : ℕ} (hn : e = n+1 ∨ e = n+2) (hu : u ∣ e) :
    (polyS n).map (Int.castRingHom (ZMod u)) ∣ X^e-1 := by
  have hz := (ZMod.natCast_eq_zero_iff e u).mpr hu
  have hs := series_sparse (ZMod u) n
  rcases hn with rfl | rfl
  · have h1 : (n:ZMod u)+1 = 0 := by simpa using hz
    have h2 : (n:ZMod u)+2 = 1 := by linear_combination h1
    rw [h1,h2,C_0,C_1,one_mul,zero_mul,add_zero] at hs
    refine ⟨-((1-X)^2), ?_⟩
    rw [mul_neg,mul_comm,hs]; ring
  · have h2 : (n:ZMod u)+2 = 0 := by simpa using hz
    have h1 : (n:ZMod u)+1 = -1 := by linear_combination h2
    rw [h1,h2,C_0,zero_mul,sub_zero,map_neg,C_1,neg_one_mul] at hs
    refine ⟨-((1-X)^2), ?_⟩
    rw [mul_neg,mul_comm,hs]; ring

private theorem sign_power {R : Type*} [CommRing R] (k : ℕ) :
    (-1:R)^k = 1 ∨ (-1:R)^k = -1 := by
  rcases Nat.even_or_odd k with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

/-- The residue of the e-th power of a factor's absolute leading coefficient
is the e-th power of an integer unit, for composite moduli as well as primes. -/
theorem leading_sign {n e u : ℕ} (hn : e = n+1 ∨ e = n+2) (hu : u ∣ e)
    {a : ℤ[X]} (ha : a ∣ polyS n) (hcop : a.leadingCoeff.natAbs.Coprime u) :
    (a.leadingCoeff.natAbs : ZMod u)^e = 1 ∨ (a.leadingCoeff.natAbs : ZMod u)^e = (-1)^e := by
  let j := Int.castRingHom (ZMod u)
  let A := a.map j
  nontriviality ZMod u
  have he : 0 < e := by rcases hn with rfl | rfl <;> omega
  have hv : IsUnit (a.leadingCoeff.natAbs : ZMod u) := (ZMod.isUnit_iff_coprime ..).mpr hcop
  have hab : j a.leadingCoeff = (a.leadingCoeff.natAbs : ZMod u) ∨
      j a.leadingCoeff = -(a.leadingCoeff.natAbs : ZMod u) := by
    rcases Int.natAbs_eq a.leadingCoeff with h | h
    · exact Or.inl (by simpa [j] using congrArg j h)
    · exact Or.inr (by simpa [j] using congrArg j h)
  have hl : IsUnit (j a.leadingCoeff) := hab.elim (fun h => h ▸ hv) (fun h => h ▸ hv.neg)
  have hlead : A.leadingCoeff = j a.leadingCoeff := leadingCoeff_map_of_leadingCoeff_ne_zero _ hl.ne_zero
  have hrel := coeff_relation A e he (hlead ▸ hl) ((map_dvd j ha).trans (divides_torsion hn hu))
  have hconst : A.coeff 0 = 1 ∨ A.coeff 0 = -1 := by
    change (a.map j).coeff 0 = 1 ∨ (a.map j).coeff 0 = -1
    rw [coeff_map]
    rcases Int.isUnit_iff.mp (unit_constant ha) with h | h <;> simp [h]
  rw [hlead, pow_mul, ← mul_pow] at hrel
  have hsign : (-1:ZMod u)^A.natDegree * A.coeff 0 = 1 ∨
      (-1:ZMod u)^A.natDegree * A.coeff 0 = -1 := by
    rcases sign_power (R := ZMod u) A.natDegree with h | h <;> rcases hconst with hc | hc <;> simp [h,hc]
  rcases hab with h | h
  · rw [h] at hrel
    rcases hsign with h' | h' <;> simp_all
  · rw [h] at hrel
    have heq := congrArg (fun z : ZMod u => (-1)^e * z) hrel
    rw [← mul_pow, neg_one_mul, neg_neg, ← mul_pow, neg_one_mul] at heq
    rcases hsign with h' | h' <;> simp_all

theorem leading_even {n e u : ℕ} (hn : e = n+1 ∨ e = n+2) (hu : u ∣ e) (he : Even e)
    {a : ℤ[X]} (ha : a ∣ polyS n) (hcop : a.leadingCoeff.natAbs.Coprime u) :
    (a.leadingCoeff.natAbs : ZMod u)^e = 1 := by
  simpa only [he.neg_one_pow, or_self] using leading_sign hn hu ha hcop

private theorem cancel_minFac_power {M : ℕ} (hM : 1 < M) {x : ZMod M.minFac}
    (hx : x^M = 1) : x = 1 := by
  let q := M.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  let : Fact q.Prime := ⟨hq⟩
  change (x : ZMod q) = 1
  have hne : x ≠ 0 := by intro he; rw [he, zero_pow (by omega : M ≠ 0)] at hx; exact zero_ne_one hx
  have hco : M.Coprime (q-1) := Nat.coprime_of_lt_minFac (by have := hq.two_le; omega)
    (by change q-1<q; have := hq.two_le; omega)
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx)
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne))
  change orderOf x ∣ M.gcd (q-1) at ho
  rw [hco.gcd_eq_one] at ho
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho)

/-- Every factor's leading coefficient is ±1 modulo the smallest prime
dividing n+2. -/
theorem next_minFac {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) :
    (a.leadingCoeff.natAbs : ZMod (n+2).minFac) = 1 ∨
      (a.leadingCoeff.natAbs : ZMod (n+2).minFac) = -1 := by
  obtain ⟨b,h⟩ := ha
  have hprod : a.leadingCoeff.natAbs*b.leadingCoeff.natAbs = n+1 := by rw [← lc_abs n,h,leadingCoeff_mul,Int.natAbs_mul]
  have hdiv : a.leadingCoeff.natAbs ∣ n+1 := ⟨_,hprod.symm⟩
  have hc : (n+1).Coprime (n+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hq := Nat.minFac_dvd (n+2)
  have hpow := leading_sign (Or.inr rfl) hq (show a ∣ polyS n from ⟨b,h⟩)
    ((hc.coprime_dvd_left hdiv).coprime_dvd_right hq)
  rcases hpow with hh | hh
  · left; exact cancel_minFac_power (by omega) hh
  · right
    have hz : (-(a.leadingCoeff.natAbs : ZMod (n+2).minFac))^(n+2) = 1 := by
      rw [neg_eq_neg_one_mul, mul_pow,hh, ← mul_pow]; simp
    have := cancel_minFac_power (by omega) hz
    exact neg_eq_iff_eq_neg.mp this

private theorem three_of_two_sq {q : ℕ} (hq : q.Prime) (h : (2 : ZMod q)^2 = 1) : q = 3 := by
  have hz : (3:ZMod q) = 0 := by linear_combination h
  have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hz)
  exact ((Nat.prime_three.dvd_iff_eq hq.ne_one).mp hd).symm

/-- No factor of positive degree can have absolute leading coefficient two
when its complementary factor also has positive degree. -/
theorem no_two {n : ℕ} {a b : ℤ[X]} (hab : polyS n = a*b) (hb : 0 < b.natDegree) :
    a.leadingCoeff.natAbs ≠ 2 := by
  intro he
  let B := b.leadingCoeff.natAbs
  have hB : 2 ≤ B := two_le_leading n ⟨a,hab.trans (mul_comm ..)⟩ hb
  have hn : n+1 = 2*B := by rw [← lc_abs n,hab,leadingCoeff_mul,Int.natAbs_mul,he]
  have hco : a.leadingCoeff.natAbs.Coprime B := coprime_leading hab
  have hp : B.minFac.Prime := Nat.minFac_prime (by omega)
  have hd := Nat.minFac_dvd B
  have hdN : B.minFac ∣ n+1 := hn ▸ dvd_mul_of_dvd_right hd 2
  have heven : Even (n+1) := hn ▸ even_two_mul _
  have hh := leading_even (Or.inl rfl) hdN heven
    (show a ∣ polyS n from ⟨b,hab⟩) (hco.coprime_dvd_right hd)
  rw [he,hn,pow_mul] at hh
  have h3 := three_of_two_sq hp (cancel_minFac_power (by omega) (by simpa using hh))
  have hs := next_minFac (show a ∣ polyS n from ⟨b,hab⟩)
  rw [he] at hs
  have hp' : (n+2).minFac.Prime := Nat.minFac_prime (by omega)
  have h3' := three_of_two_sq hp' (by rcases hs with h | h <;> norm_cast at h <;> simp [h])
  rw [h3] at hd
  have h3N : 3 ∣ n+1 := hn ▸ dvd_mul_of_dvd_right hd 2
  have h3N' := Nat.minFac_dvd (n+2)
  rw [h3'] at h3N'
  exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_iff_right h3N).mpr h3N')

theorem constraints : ∀ (n : ℕ) (a b : ℤ[X]), polyS n = a*b → 0 < a.natDegree → 0 < b.natDegree →
  let A := a.leadingCoeff.natAbs
  let B := b.leadingCoeff.natAbs
  3 ≤ A ∧ 3 ≤ B ∧ A*B = n+1 ∧ A.Coprime B ∧
    ∀ L e u : ℕ, (L = A ∨ L = B) → (e = n+1 ∨ e = n+2) → u ∣ e → L.Coprime u →
      (L : ZMod u)^e = 1 ∨ (L : ZMod u)^e = (-1)^e := by
  intro n a b h ha hb
  have h' := h.trans (mul_comm ..)
  have had : a ∣ polyS n := ⟨b,h⟩
  have hbd : b ∣ polyS n := ⟨a,h'⟩
  have ha2 := two_le_leading n had ha
  have hb2 := two_le_leading n hbd hb
  have hna := no_two h hb
  have hnb := no_two h' ha
  refine ⟨by omega, by omega, ?_, coprime_leading h, ?_⟩
  · rw [← lc_abs n, h, leadingCoeff_mul, Int.natAbs_mul]
  · intro L e u hL he hu hc
    rcases hL with rfl | rfl
    · exact leading_sign he hu had hc
    · exact leading_sign he hu hbd hc

lemma leading_obstruction {n : ℕ} (hn : 1 ≤ n)
    (hi : ¬ Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    ∃ A B : ℕ, 3 ≤ A ∧ 3 ≤ B ∧ A*B = n+1 ∧ A.Coprime B ∧
      ∀ L e u : ℕ, (L=A ∨ L=B) → (e = n+1 ∨ e = n+2) → u ∣ e → L.Coprime u →
        (L : ZMod u)^e = 1 ∨ (L : ZMod u)^e = (-1)^e := by
  by_contra hex
  apply hi
  let f := polyS n
  have hd : f.natDegree = n := sunDegree n
  have hc : f.coeff 0 = 1 := by simpa [f] using series_coeff ℤ n 0
  have hunit (a : ℤ[X]) (ha : a ∣ f) (h : a.natDegree = 0) : IsUnit a := by
    obtain ⟨b,hb⟩ := ha
    rw [eq_C_of_natDegree_eq_zero h]
    apply isUnit_C.mpr
    exact isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb,coeff_mul] using hc.symm⟩
  have hprim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hr
    exact isUnit_C.mp (hunit _ hr (natDegree_C _))
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  refine ⟨fun hu => (show 0 < n from hn).ne' (hd ▸ natDegree_eq_zero_of_isUnit hu), ?_⟩
  intro a b hab
  by_contra! hu
  have ha := Nat.pos_of_ne_zero (fun h => hu.1 (hunit a ⟨b,hab⟩ h))
  have hb := Nat.pos_of_ne_zero (fun h => hu.2 (hunit b ⟨a,hab.trans (mul_comm ..)⟩ h))
  exact hex ⟨_, _, constraints n a b hab ha hb⟩

end SunResultantProof

/- A cyclic automorphism for the nonexceptional indices. -/
namespace OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1

open Polynomial OeisA217785
open scoped Classical

/-- Irreducibility where both the leading-coefficient and factor-degree tests allow a factor. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) → ¬ (n+2).Prime →
    (∃ A B : ℕ, 3 ≤ A ∧ 3 ≤ B ∧ A*B = n+1 ∧ A.Coprime B ∧
      ∀ L e u : ℕ, (L=A ∨ L=B) → (e = n+1 ∨ e = n+2) → u ∣ e → L.Coprime u →
        (L : ZMod u)^e = 1 ∨ (L : ZMod u)^e = (-1)^e) →
    (∃ d : ℕ, 0 < d ∧ d < n ∧
      ∀ p m : ℕ, p.Prime → ¬ p ∣ m → (n+1 = p*m ∨ n+2 = p*m) →
        p ∣ d ∨ p ∣ n-d ∨ (n+1 = p*m ∧ (p ∣ d-1 ∨ p ∣ n-d-1))) →
    Irreducible ((polyS n).map (Int.castRingHom ℚ))

/-- In the remaining composite degrees, the transitive action preserves
no nontrivial partition of the roots. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) → ¬ (n+2).Prime → ¬ n.Prime →
    (∃ b k : ℕ, 1 < b ∧ 1 < k ∧ b*k = n ∧
      ∀ p m : ℕ, p.Prime → 3 < p → ¬p ∣ m →
        (n+1 = p*m → p ∣ b+1 ∧ p ∣ k-1) ∧ (n+2 = p*m → b ∣ p-2 ∨ p ∣ b+2)) →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → MulAction.IsPreprimitive (MulAction.toPermHom f.Gal A).range A

/-- A short cycle or a full cycle in the primitive action, only if neither
neighbor yields a short cycle directly. The cycle length can be composite. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) → ¬ (n+2).Prime → ¬ n.Prime →
    ¬ (∃ p m : ℕ, p.Prime ∧ 3 < p ∧ ¬p ∣ m ∧
      (n+1 = p*m ∨ n+2 = p*m) ∧ 2 ≤ m) →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    let G := (MulAction.toPermHom f.Gal A).range
    Irreducible f → MulAction.IsPreprimitive G A →
      ∃ g ∈ G, g.IsCycle ∧ ((g.support.card.Prime ∧ 2*g.support.card ≤ n+1) ∨
        2*g.support.card < n ∨ g.support.card = n)

section
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private separable exact_degree from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1

set_option maxHeartbeats 800000 in
lemma sign_obstruction {n : ℕ} (hn : 1 ≤ n) (he : Even n)
    (hx : ¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ¬ (MulAction.toPermHom f.Gal A).range ≤ alternatingGroup A := by
  intro f A h
  have hs : f.Separable := separable n
  let L := f.SplittingField
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let e := (Fintype.equivFinOfCardEq hc).symm
  obtain ⟨d,hdet⟩ := SunSign.determinant_fixed (L := L) f e
    (fun σ => Equiv.Perm.mem_alternatingGroup.mp (h ⟨σ,rfl⟩))
  have hid := SunSign.discriminant_identity he (SplittingField.splits f) e
  rw [← hdet] at hid
  apply hx
  apply SunSign.exceptional hn he d
  apply (algebraMap ℚ L).injective
  simpa only [map_mul, map_pow, map_neg, map_one, map_div₀, map_add, map_natCast, map_ofNat]
    using hid

/-- Use the local cycle, or a short cycle supplied independently. -/
lemma finish {n : ℕ} (hn : 1 ≤ n) (hx : ¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    let G := (MulAction.toPermHom f.Gal A).range
    Irreducible f → MulAction.IsPreprimitive G A →
    (¬ (∃ p m : ℕ, p.Prime ∧ 3 < p ∧ ¬p ∣ m ∧
      (n+1 = p*m ∨ n+2 = p*m) ∧ 2 ≤ m) →
      ∃ g ∈ G, g.IsCycle ∧ ((g.support.card.Prime ∧ 2*g.support.card ≤ n+1) ∨
        2*g.support.card < n)) →
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  intro f A G hirr hprim hshort
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : ∃ g ∈ G, g.IsCycle ∧ ((g.support.card.Prime ∧ 2*g.support.card ≤ n+1) ∨
        2*g.support.card < n) := by
    by_cases ht : (∃ p m : ℕ, p.Prime ∧ 3 < p ∧ ¬p ∣ m ∧
      (n+1 = p*m ∨ n+2 = p*m) ∧ 2 ≤ m)
    · obtain ⟨p,m,hp,hl,hm,hN,hsmall⟩ := ht
      obtain ⟨g,hg,hcy,hc⟩ := SunLift.local_cycle hp hl hm hN
      refine ⟨g,hg,hcy,Or.inr ?_⟩
      rw [hc]
      have := Nat.mul_le_mul_left p hsmall
      rcases hN with h|h <;> omega
    exact hshort ht
  obtain ⟨g,hg,hcy,hs⟩ := hc
  have hcard : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hirr.separable (SplittingField.splits f)).trans hd
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hcard
  have ha : alternatingGroup A ≤ G := by
    rcases hs with ⟨hp,hs⟩|hs
    · exact SunCycles.short_cycle hprim hg hcy hp (by rw [hnat]; exact hs)
    · exact SunShort.half hprim hg hcy (by rw [hnat]; exact hs)
  have hn2 : 2 ≤ Fintype.card A :=
    (Equiv.Perm.two_le_card_support_of_ne_one hcy.ne_one).trans (Finset.card_le_univ _)
  obtain ⟨τ,ht,htc⟩ := SunCycles.full_cycle ha hn2 (fun he =>
    sign_obstruction hn (hcard ▸ he) hx)
  exact SunCycles.lift_cycle ht htc

theorem main : H1 → H2 → H3 → OMA.R_OeisA217785_conjecture_4_R1_H1_R1.H1 := by
  intro hi hb hc n hn hx
  right
  by_cases h : (n+2).Prime
  · exact SunLift.prime_shift_cycle hn h
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  let G := (MulAction.toPermHom f.Gal A).range
  have hirr : Irreducible f := by
    by_contra hni
    exact hni (hi n hn hx h (SunResultantProof.leading_obstruction hn hni)
      (SunPartitions.degree_obstruction hn hni))
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  by_cases hp : n.Prime
  · exact SunCycles.prime_cycle f hirr (hd.symm ▸ hp)
  have hprim : MulAction.IsPreprimitive G A := by
    by_contra hnp
    exact hnp (hb n hn hx h hp (SunPartitions.restrictions hirr hnp) hirr)
  by_contra hno
  apply hno
  apply finish hn hx hirr hprim
  intro hnt
  obtain ⟨g,hg,hcy,hs⟩ := hc n hn hx h hp hnt hirr hprim
  rcases hs with hs|hs|hs
  · exact ⟨g,hg,hcy,Or.inl hs⟩
  · exact ⟨g,hg,hcy,Or.inr hs⟩
  have hcard : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hirr.separable (SplittingField.splits f)).trans hd
  have hsupp : g.support = Finset.univ := Finset.eq_univ_of_card _ (hs.trans hcard.symm)
  have hset : {x | g x ≠ x} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x)
  apply (hno (SunCycles.lift_cycle hg ?_)).elim
  simpa [hset] using hcy.isCycleOn
end
end OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1
