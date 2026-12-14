import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H2_R1

-- Credit: @kunyoungparkk

/-!
# Two binary scales for the distinguished prime three

The parent splits an odd exponent balance according to its distinguished prime.
In its three branch, write m = floor(log₂(3^j)). We prove that all exponents
a ≥ 5 occur only at k₀ = m or m+1. For j = 1 there is no input. At j = 2
the only pairs are (k₀,a) = (4,5) and (4,7), both realized.

Each terminal prime in a Graham path has p+1 = 2^i 3^t. The finite rectangle
1 ≤ i < 8, 0 ≤ t < 5 has terminal product at most 373/100. Two geometric
tails bound the whole gain strictly below 387/100. Hence 3^j < 2^(k₀+1).
For j = 2 a prime divisor of (2^a+1)/3 congruent to three modulo eight
locates the unique additional supplier of three. The path through 31 and 61
has a smaller gain because 121, 243 and 365 are composite.

The divisor count and allocation below are reproduced from UlteriorAI's
PR #93629, which credits jakubkrcmar's merged #69270, ubuwaits's descending
allocation and S. W. Graham's path bound (Fibonacci Quarterly 27, 1989,
317–322). The imported Graham1052 lemmas are adammcarter's formalization,
reused in Dugongue's reduction. The odd geometric quotient argument follows
adammcarter. Stoyanov-x's merged #73463 supplies the target. Jennifer DeBoer's
1993 theorem treats the full unitary-perfect equation with odd powerful part
nine. PR #66125 uses a related geometric tail for the primes 2 and 257.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H2_R1_H1_R1

namespace DivisorAllocation

/- The divisor-count proof below is adapted from the published R2.H2.R12.
The global gain bound was unused in its selected-seed allocation. Here the
count applies directly to the stripped equation. -/
namespace Core1594323Support

namespace NinthRouting

theorem split_support (R : Finset ℕ) {A B D : ℕ} (hR : (∀ q ∈ R, q.Prime ∧ q ≠ 2))
    (hbal : A * B * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ R, q : ℕ)) : (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d*e=D ∧
    A*(∏ q ∈ T, ordCompl[2] (1+q) : ℕ)=d*(∏ q ∈ T, q : ℕ) ∧ B*(∏ q ∈ U, ordCompl[2] (1+q) : ℕ)=e*(∏ q ∈ U, q : ℕ)) := by
  induction R using Finset.strongInductionOn generalizing A B with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with hr | hr
    · subst R
      exact ⟨∅, ∅, A, B, by simp, by simp, by simpa using hbal, by simp, by simp⟩
    let p := R.max' hr
    have hp : p ∈ R := Finset.max'_mem R hr
    have hprime := (hR p hp).1
    have hnot : ¬ p ∣ (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) := by
      intro h
      apply OMA.R_Erdos1052_erdos_1052_R2.max_not_dvd_shift hr hR
      exact h.trans (Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.ordCompl_dvd (1+q) 2)
    have hdiv : p ∣ A * B := by
      have h : p ∣ D * (∏ q ∈ R, q : ℕ) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) D
      rw [← hbal] at h
      exact (hprime.dvd_mul.mp h).resolve_right hnot
    have leftCase (a b : ℕ) (hb : a * b * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ R, q : ℕ)) (hpa : p ∣ a) :
        (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d*e=D ∧
    a*(∏ q ∈ T, ordCompl[2] (1+q) : ℕ)=d*(∏ q ∈ T, q : ℕ) ∧ b*(∏ q ∈ U, ordCompl[2] (1+q) : ℕ)=e*(∏ q ∈ U, q : ℕ)) := by
      obtain ⟨w, rfl⟩ := hpa
      have hrem : w * (ordCompl[2] (1+p)) * b * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ (R.erase p), q : ℕ) := by
        apply Nat.eq_of_mul_eq_mul_left hprime.pos
        calc p * (w * (ordCompl[2] (1+p)) * b * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ))
            = (p*w) * b * ((ordCompl[2] (1+p)) * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ)) := by ac_rfl
          _ = (p*w) * b * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) := by rw [Finset.mul_prod_erase R (fun q : ℕ => ordCompl[2] (1+q)) hp]
          _ = D * (∏ q ∈ R, q : ℕ) := hb
          _ = p * (D * (∏ q ∈ (R.erase p), q : ℕ)) := by
            rw [show (∏ q ∈ R, q : ℕ) = p * (∏ q ∈ (R.erase p), q : ℕ) from
              (Finset.mul_prod_erase R (fun q : ℕ => q) hp).symm]
            ac_rfl
      obtain ⟨T,U,d,e,hdis,heq,hde,ht,hu⟩ := ih (R.erase p) (Finset.erase_ssubset hp)
        (fun q hq => hR q (Finset.mem_of_mem_erase hq)) hrem
      have hout : p ∉ T ∪ U := by simp [heq]
      have hT : p ∉ T := fun h => hout (Finset.mem_union_left U h)
      have hU : p ∉ U := fun h => hout (Finset.mem_union_right T h)
      refine ⟨insert p T,U,d,e,Finset.disjoint_insert_left.mpr ⟨hU,hdis⟩, ?_,hde, ?_,hu⟩
      · rw [Finset.insert_union, heq, Finset.insert_erase hp]
      · rw [Finset.prod_insert hT, Finset.prod_insert hT]
        change p*w * ((ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) = d * (p * (∏ q ∈ T, q : ℕ))
        calc p*w * ((ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) = p * (w * (ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) := by ac_rfl
          _ = p * (d * (∏ q ∈ T, q : ℕ)) := by rw [ht]
          _ = d * (p * (∏ q ∈ T, q : ℕ)) := by ac_rfl
    rcases hprime.dvd_mul.mp hdiv with ha | hb
    · exact leftCase A B hbal ha
    · obtain ⟨T,U,d,e,hd,he,hde,ht,hu⟩ := leftCase B A (by simpa [mul_comm B A] using hbal) hb
      exact ⟨U,T,e,d,hd.symm, (Finset.union_comm U T).trans he, (Nat.mul_comm e d).trans hde, hu, ht⟩

theorem gain_one_le (q : ℕ) : 1 ≤ (1+1/(q:ℚ)) :=
  le_add_of_nonneg_right (by positivity)

private theorem cross {S : Finset ℕ} (hp : (∀ q ∈ S, q.Prime ∧ q ≠ 2)) :
    (∏ q ∈ S, (1+1/(q:ℚ))) * ((∏ q ∈ S, q : ℕ) : ℚ) = ((∏ q ∈ S, (1+q) : ℕ) : ℚ) := by
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have H : (q : ℚ) ≠ 0 := by exact_mod_cast (hp q hq).1.ne_zero
  field_simp
  ring

theorem group_ratio {S : Finset ℕ} (hp : (∀ q ∈ S, q.Prime ∧ q ≠ 2)) {A d : ℕ}
    (hb : A * (∏ q ∈ S, ordCompl[2] (1+q) : ℕ) = d * (∏ q ∈ S, q : ℕ)) :
    (A : ℚ) * (∏ q ∈ S, (1+1/(q:ℚ))) = (2:ℚ)^(∑ q ∈ S, (1+q).factorization 2) * d := by
  have h : (A : ℚ) * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ) = (d:ℚ) * ((∏ q ∈ S, q : ℕ) : ℚ) := by exact_mod_cast hb
  have hz : (∏ q ∈ S, q : ℕ) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).1.ne_zero)
  have hzn : ((∏ q ∈ S, q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hz
  have shift : (∏ q ∈ S, (1+q)) = 2^(∑ q ∈ S, (1+q).factorization 2) * (∏ q ∈ S, ordCompl[2] (1+q) : ℕ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun q _ => (Nat.ordProj_mul_ordCompl_eq_self (1+q) 2).symm)
  apply mul_right_cancel₀ hzn
  rw [mul_assoc, cross hp, shift, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (A : ℚ) * (2 ^ (∑ q ∈ S, (1+q).factorization 2) * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ)) = 2 ^ (∑ q ∈ S, (1+q).factorization 2) * (A * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ)) := by ring
    _ = _ := by rw [h]; ring
end NinthRouting

namespace Core19181Capacity
/- The criterion holds for any collection of roots, including the full
canonical root set. It places a joint bound on their multiplicities. -/
theorem root_family_dvd {R L : Finset ℕ} {D : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hL : L ⊆ R)
    (hroot : ∀ q ∈ L, ∀ r ∈ R, ¬ r ∣ q+1) :
    (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D := by
  have hd := (Finset.prod_dvd_prod_of_subset L R (fun q : ℕ => ordCompl[2] (q+1)) hL).trans hcap
  have hcop : (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q).Coprime (∏ r ∈ R, r) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    refine ((hR r hr).coprime_iff_not_dvd.mpr ?_).symm
    intro h
    exact hroot q hq r hr (h.trans (Nat.ordCompl_dvd (q+1) 2))
  exact hcop.dvd_of_dvd_mul_right hd

theorem root_dvd {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D := by
  have hs : ({q} : Finset ℕ) ⊆ R := Finset.singleton_subset_iff.mpr hq
  have hd := root_family_dvd hcap hR hs (by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hroot)
  simpa only [Finset.prod_singleton] using hd

/- Every true root is among the forms 2^b*d−1 with d dividing the
state's donor product. The exponent and odd divisor here are canonical. -/
theorem root_form {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hq : q ∈ R)
    (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    1 ≤ (q+1).factorization 2 ∧ (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D ∧
    q+1 = 2^(q+1).factorization 2 * (fun q : ℕ => ordCompl[2] (q+1)) q := by
  have hodd := (hR q hq).1.eq_two_or_odd.resolve_left (hR q hq).2
  have heven : 2 ∣ q+1 := by omega
  refine ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) heven,
    root_dvd hcap (fun p h => (hR p h).1) hq hroot, ?_⟩
  exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm

/- Reflect a present-root update when the enumeration has produced a
factorization of the donor list into the used and unused factors. -/
end Core19181Capacity
namespace Core19181Reflection

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052 (B_step one_add_le_B path_bound two_mul_le)

/- All residual abundance is bounded by the canonical root weights. -/
theorem root_product {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q) :
    (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1 + (fun q : ℕ => 2 / ((q:ℚ)-1)) q) := by
  classical
  let B := fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)
  let g := fun (q : ℕ) => if h : ∃ r ∈ R, r ∣ q+1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ R, r ∣ q+1) : g q ∈ R ∧ g q ∣ q+1 := by
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have edge {q : ℕ} (hg : g q ∈ R) : g q ∣ q+1 := by
    by_cases h : ∃ r ∈ R, r ∣ q+1
    · exact (spec h).2
    · have hz : 0 ∈ R := by simpa only [g, dif_neg h] using hg
      exact (Nat.not_prime_zero (hp 0 hz).1).elim
  have grow {p : ℕ} (hp' : p ∈ R) (hg : g p ∈ R) : 2*g p ≤ p+1 :=
    two_mul_le (hp _ hg).1 (hp _ hg).2 (hp _ hp').1 (hp _ hp').2 (edge hg)
  have hr := path_bound g B R.card R rfl (fun p h => (hp p h).1.pos)
    (fun p h hg => by have := grow h hg; have := (hp _ hg).1.two_le; omega)
    (fun p h r hr hg he => uniq _ hg p h r hr (edge hg) (by rw [he]; exact edge (he ▸ hg)))
    (fun p h => one_add_le_B (hp p h).1.two_le)
    (fun p h hg => B_step (hp _ hg).1.two_le (grow h hg))
  have hset : R.filter (fun q => g q ∉ R) = (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun r hr hd => hg (spec ⟨r,hr,hd⟩).1⟩
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun he => hg (g q) he (edge he)⟩
  rw [hset] at hr
  refine hr.trans (le_of_eq (Finset.prod_congr rfl ?_))
  intro q hq
  have hqp := hp q (Finset.mem_filter.mp hq).1
  have hv : (1:ℚ) < q := by exact_mod_cast hqp.1.one_lt
  dsimp only [B]
  field_simp [ne_of_gt (sub_pos.mpr hv)] <;> ring
end Core19181Reflection
namespace Sparse139

theorem unique_consumers {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
    (capacity : (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D*∏ q ∈ R,q) : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
  intro r hR p hp q hq hd he
  by_contra hne
  have hprime := (hr r hR).1
  have h2 : ¬2 ∣ r := fun h =>
    (hr r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
  have hsub : ({p,q} : Finset ℕ) ⊆ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rwa [Finset.mem_singleton.mp hx]
  have hpair : (fun q : ℕ => ordCompl[2] (q+1)) p*(fun q : ℕ => ordCompl[2] (q+1)) q ∣ ∏ v ∈ R,(fun q : ℕ => ordCompl[2] (q+1)) v := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => ordCompl[2] (q+1)) hsub
    simpa only [Finset.prod_pair hne] using h
  have rr : r*r ∣ D*∏ v ∈ R,v :=
    ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
      (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
  rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
  have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
  rcases hprime.dvd_mul.mp leftover with h | h
  · exact (hr r hR).2.2 h
  · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
    exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm
end Sparse139
end Core1594323Support

/- Simultaneous factor accounting for @ubuwaits's descending-prime allocation.
The list may contain equal seeds, including repeated prime factors. -/

namespace FixedCoreAllocation

open scoped ArithmeticFunction.Omega

theorem layer_count (layers : List ℕ) (R : Finset ℕ) (D : ℕ)
    (hD : D ≠ 0) (hR : ∀ q ∈ R, q.Prime ∧ q ≠ 2)
    (hbal : layers.prod * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * ∏ q ∈ R, q)
    (positive_cost : ∀ A ∈ layers, ∀ T ⊆ R,
       A * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ) ≠ ∏ q ∈ T, q) :
    layers.length ≤ Ω D := by
  induction layers generalizing R D with
  | nil => simp
  | cons A tail ih =>
    obtain ⟨T,U,d,e,_,hcover,hde,hT,hU⟩ :=
      Core1594323Support.NinthRouting.split_support R hR (by simpa using hbal)
    have hTsub : T ⊆ R := hcover ▸ Finset.subset_union_left
    have hUsub : U ⊆ R := hcover ▸ Finset.subset_union_right
    have hd : d ≠ 0 := fun h => hD (by simpa [h] using hde.symm)
    have he : e ≠ 0 := fun h => hD (by simpa [h] using hde.symm)
    have hd1 : d ≠ 1 := fun h => positive_cost A (by simp) T hTsub (by simpa [h] using hT)
    have hpos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1 < d by omega)
    have hrest := ih U e he (fun q hq => hR q (hUsub hq)) hU
      (fun B hB V hV => positive_cost B (by simp [hB]) V (hV.trans hUsub))
    rw [← hde, ArithmeticFunction.cardFactors_mul hd he, List.length_cons]
    omega

end FixedCoreAllocation

/- Cyclotomic seed product, and its residue modulo eight at squarefree
divisor indices. This uses only the product formula for cyclotomic
polynomials, so it also applies to squarefree indices with many primes. -/

namespace OddCyclotomicSeeds
open Polynomial


theorem prod_seed {a : ℕ} (ha : Odd a) : ∏ d ∈ a.divisors, (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d = 2^a+1 := by
  have h := congrArg (fun P : ℤ[X] => P.eval (-2)) (prod_cyclotomic_eq_X_pow_sub_one ha.pos ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at h
  have hneg : (-2:ℤ)^a = -(2^a:ℤ) := ha.neg_pow 2
  rw [hneg,←neg_add'] at h
  change (∏ d ∈ a.divisors, Int.natAbsHom ((cyclotomic d ℤ).eval (-2)))=_
  rw [←map_prod, h]
  change Int.natAbs (-(2 ^ a + 1 : ℤ)) = 2^a+1
  rw [Int.natAbs_neg]
  exact Int.natAbs_natCast (2^a+1)

theorem squarefree_card {a : ℕ} (ha : Squarefree a) (nz : a≠0) :
    a.divisors.card = 2^a.primeFactors.card := by
  rw [Nat.card_divisors nz]
  calc
    _ = ∏ _p ∈ a.primeFactors, 2 := Finset.prod_congr rfl (fun p hp => by
      rw [Nat.factorization_eq_one_of_squarefree ha (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)])
    _ = _ := by simp

/-- The d=1 (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) is the base 3 as well. For d>1 all the other divisor seeds
have odd cardinality and hence their product is 3 modulo 8. -/
theorem squarefree_mod_eight (d : ℕ) (hd : Odd d) (hs : Squarefree d) :
    ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d : ZMod 8) = 3 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d=1
    · subst d
      norm_num [cyclotomic_one]
    have h3 : 3≤d := by have := Nat.odd_iff.mp hd; have := hd.pos; omega
    have dm := Nat.mem_divisors.mpr ⟨dvd_refl d,hd.pos.ne'⟩
    let E := d.divisors.erase d
    have others (e : ℕ) (he : e∈E) : ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) e : ZMod 8)=3 := by
      obtain ⟨ne,part⟩ := Finset.mem_erase.mp he
      have dvd := Nat.dvd_of_mem_divisors part
      have oddE : Odd e := by obtain ⟨k, rfl⟩ := dvd; exact (Nat.odd_mul.mp hd).1
      exact ih e (lt_of_le_of_ne (Nat.le_of_dvd hd.pos dvd) ne) oddE (hs.squarefree_of_dvd dvd)
    have np : 0 < d.primeFactors.card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    have cp : Even d.divisors.card := by
      rw [squarefree_card hs hd.pos.ne']
      exact Even.pow_of_ne_zero (by decide : Even (2:ℕ)) np.ne'
    have ce : Odd E.card := by
      obtain ⟨n,hn⟩ := cp
      have cc : E.card=d.divisors.card-1 := Finset.card_erase_of_mem dm
      have := Finset.card_pos.mpr ((⟨d,dm⟩ : d.divisors.Nonempty))
      exact Nat.odd_iff.mpr (by omega)
    have prodE : ∏ e ∈ E,((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) e : ZMod 8)=3 := by
      rw [Finset.prod_congr rfl others, Finset.prod_const]
      obtain ⟨k,hk⟩ := ce
      rw [hk,pow_succ,pow_mul,show (3:ZMod 8)^2=1 by decide,one_pow,one_mul]
    have v : ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d : ZMod 8)*3=1 := by
      rw [←prodE]
      change _ * ∏ e ∈ d.divisors.erase d,((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) e : ZMod 8)=1
      rw [Finset.mul_prod_erase _ (fun e => ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) e : ZMod 8)) dm,←Nat.cast_prod,prod_seed hd]
      push_cast
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h3
      rw [hj,pow_add, show (2:ZMod 8)^3=0 by decide,zero_mul,zero_add]
    calc ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d : ZMod 8) = ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d : ZMod 8)*(3*3)  := by rw [show (3:ZMod 8)*3=1 by decide,mul_one]
         _ = 3 := by rw [←mul_assoc,v,one_mul]

end OddCyclotomicSeeds

namespace OddLayerModEight

theorem mod_one_of_primes {M k : ℕ} (hk : 1 < k) (hM : M ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ M → p % k = 1) : M % k = 1 := by
  have L (s : List ℕ) (hs : ∀ p ∈ s, p % k = 1) : s.prod % k = 1 := by
    induction s with
    | nil => simp [Nat.mod_eq_of_lt hk]
    | cons p s ih =>
      rw [List.prod_cons,Nat.mul_mod, hs p (by simp), ih (fun q hq => hs q (by simp [hq])), one_mul,
        Nat.mod_eq_of_lt hk]
  rw [←Nat.prod_primeFactorsList hM]
  exact L _ (fun p hp => h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))

theorem seed_residue {a p : ℕ} (ha : Odd a) (pp : p.Prime) (p2 : p≠2)
    (hd : p∣2^a+1) : p%8=1 ∨ p%8=3 := by
  let : Fact p.Prime := ⟨pp⟩
  apply (ZMod.exists_sq_eq_neg_two_iff p2).mp
  obtain ⟨k,hk⟩ := ha
  have zm := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at zm
  have step : a+1 = (k+1)+(k+1) := by omega
  refine ⟨(2:ZMod p)^(k+1), ?_⟩
  rw [← pow_add,←step,pow_succ]
  linear_combination -2 * zm

theorem neutral_seed_of_prime_support {a A : ℕ} {T : Finset ℕ} (ha : Odd a)
    (hp : ∀ q∈T,q.Prime ∧ q≠2) (no3 : 3∉T)
    (balance : A*(∏ q∈T,ordCompl[2](q+1)) = ∏ q∈T,q)
    (hseed : ∀ q : ℕ,q.Prime → q∣A → q∣2^a+1) : A%8=1 := by
  have member {r : ℕ} (pr : r.Prime) (h : r∣∏q∈T,q) : r∈T := by
    obtain ⟨q,hq,hd⟩ := pr.prime.dvd_finsetProd_iff (fun q:ℕ=>q) |>.mp h
    exact (Nat.prime_dvd_prime_iff_eq pr (hp q hq).1).mp hd ▸ hq
  have shift {q r : ℕ} (hq : q∈T) (hr : r.Prime) (hd : r∣q+1) (h2 : ¬2∣r) : r∈T := by
    apply member hr
    rw [←balance]
    exact dvd_mul_of_dvd_right ((Nat.dvd_ordCompl_of_dvd_not_dvd hd h2).trans
      (Finset.dvd_prod_of_mem (fun z:ℕ=>ordCompl[2](z+1)) hq)) _
  have mod3 (q : ℕ) (hq : q∈T) : q%3=1 := by
    have h0 : q%3≠0 := by
      intro h
      exact no3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q hq).1).mp
        (Nat.dvd_of_mod_eq_zero h) ▸ hq)
    have h2 : q%3≠2 := by
      intro h
      exact no3 (shift hq Nat.prime_three (by omega) (by decide))
    omega
  have pos : A ≠ 0 := by
    intro e
    have nn : (∏q∈T,q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).1.ne_zero)
    exact nn (by simpa [e] using balance.symm)
  apply mod_one_of_primes (by decide) pos
  intro p pp pd
  have hm : p∈T := member pp (balance ▸ dvd_mul_of_dvd_left pd _)
  rcases seed_residue ha pp (hp p hm).2 (hseed p pp pd) with h | h
  · exact h
  · let w := (p+1)/4
    have form : p+1=4*w := by dsimp [w]; omega
    have ow : ¬2∣w := by dsimp [w]; omega
    have wz : w≠0 := by dsimp [w]; omega
    have mw : w%3=1 := by
      apply mod_one_of_primes (by decide) wz
      intro r pr rd
      apply mod3
      apply shift hm pr (rd.trans (form ▸ dvd_mul_left w 4))
      exact fun h2 => ow (h2.trans rd)
    have mp := mod3 p hm
    omega

theorem neutral_seed {a A : ℕ} {T : Finset ℕ} (ha : Odd a) (hseed : A∣2^a+1)
    (hp : ∀ q∈T,q.Prime ∧ q≠2) (no3 : 3∉T)
    (balance : A*(∏q∈T,ordCompl[2](q+1)) = ∏q∈T,q) : A%8=1 :=
  neutral_seed_of_prime_support ha hp no3 balance (fun _ _ hd => hd.trans hseed)

end OddLayerModEight
/- Neutral-group path bounds adapted from the accepted R11 reduction and @ubuwaits. -/
namespace OddNormalizedPaths
open Core1594323Support
private theorem pure_separation {q r : ℕ} (hlt : q<r)
    (hq : ∃ k : ℕ, Odd k ∧ q+1=2^k) (hr : ∃ k : ℕ, Odd k ∧ r+1=2^k) :
    4*(q+1)≤r+1 := by
  obtain ⟨k,hk,ek⟩ := hq
  obtain ⟨l,hl,el⟩ := hr
  have hkl : k<l := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have kl : k+2≤l := by
    have := Nat.odd_iff.mp hk
    have := Nat.odd_iff.mp hl
    omega
  have hp := Nat.pow_le_pow_right (by decide : 0<2) kl
  rw [pow_add,← ek,← el] at hp
  simpa [Nat.mul_comm] using hp

private theorem pure_tail (S : Finset ℕ) (y : ℕ) (hy : 0<y)
    (floor : ∀ q ∈ S,y≤q+1) (powers : ∀ q ∈ S,∃ k : ℕ, Odd k ∧ q+1=2^k) :
    ∑ q ∈ S, 2/((q:ℚ)+1) ≤ 8/(3*(y:ℚ)) := by
  induction S using Finset.strongInductionOn generalizing y
  rename_i S ih
  by_cases he : S.Nonempty
  · let q := S.min' he
    have hq : q∈S := S.min'_mem he
    have hnext (r : ℕ) (hr : r∈S.erase q) : 4*(q+1)≤r+1 := by
      have hr' := Finset.mem_of_mem_erase hr
      have hlt : q<r := lt_of_le_of_ne (S.min'_le r hr') (Finset.ne_of_mem_erase hr).symm
      exact pure_separation hlt (powers q hq) (powers r hr')
    have ht := ih (S.erase q) (Finset.erase_ssubset hq) (4*(q+1)) (by positivity)
      hnext (fun r hr => powers r (Finset.mem_of_mem_erase hr))
    have fy : (y:ℚ)≤q+1 := by exact_mod_cast floor q hq
    have yp : 0<(y:ℚ) := by exact_mod_cast hy
    rw [← Finset.add_sum_erase S _ hq]
    push_cast at ht
    calc
      _ ≤ 2/((q:ℚ)+1)+8/(3*(4*(q+1))) := add_le_add le_rfl ht
      _ = 8/(3*((q:ℚ)+1)) := by field_simp [show (q:ℚ)+1≠0 by positivity]; ring
      _ ≤ 8/(3*(y:ℚ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    positivity

private theorem loss_product (S : Finset ℕ) (f : ℕ → ℚ)
    (h0 : ∀ q ∈ S, 0≤f q) (h1 : ∀ q ∈ S, f q≤1) :
    1-∑ q ∈ S,f q ≤ ∏ q ∈ S,(1-f q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have q0 := h0 q (Finset.mem_insert_self q S)
    have q1 := h1 q (Finset.mem_insert_self q S)
    have s0 : 0≤∑ p ∈ S,f p := Finset.sum_nonneg fun p h => h0 p (Finset.mem_insert_of_mem h)
    have hmul := mul_le_mul_of_nonneg_left
      (ih (fun p h => h0 p (Finset.mem_insert_of_mem h)) (fun p h => h1 p (Finset.mem_insert_of_mem h)))
      (sub_nonneg.mpr q1)
    rw [Finset.prod_insert hq,Finset.sum_insert hq]
    exact le_trans (by nlinarith [mul_nonneg q0 s0]) hmul

private theorem reciprocal_bound (S : Finset ℕ) (hp : ∀ p ∈ S,p.Prime ∧ p≠2)
    (uniq : ∀ r ∈ S,∀ p ∈ S,∀ q ∈ S,r∣p+1 → r∣q+1 → p=q) :
    1-∑ q ∈ S.filter (fun q => ∀ r ∈ S, ¬r∣q+1),2/((q:ℚ)+1)
      ≤ 1/(∏ p ∈ S,(1+1/(p:ℚ))) := by
  let L := S.filter fun q => ∀ r ∈ S, ¬r∣q+1
  have pos (q : ℕ) (h : q∈L) : (1:ℚ)<q := by exact_mod_cast (hp q (Finset.mem_filter.mp h).1).1.one_lt
  have loss := loss_product L (fun q => 2/((q:ℚ)+1))
    (fun _ _ => by positivity) (fun q h => (div_le_one (by positivity)).mpr (by linarith [pos q h]))
  have pr := Core19181Reflection.root_product hp uniq
  change (∏ p ∈ S,(1+1/(p:ℚ))) ≤ ∏ q ∈ L,(1+2/((q:ℚ)-1)) at pr
  have gpos : 0<∏ p ∈ S,(1+1/(p:ℚ)) := Finset.prod_pos fun _ _ => by positivity
  have mpos : 0≤∏ q ∈ L,(1-2/((q:ℚ)+1)) := Finset.prod_nonneg fun q h =>
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [pos q h]))
  apply loss.trans
  apply (le_div_iff₀ gpos).mpr
  refine (mul_le_mul_of_nonneg_left pr mpos).trans ?_
  rw [← Finset.prod_mul_distrib]
  apply le_of_eq
  apply Finset.prod_eq_one
  intro q h
  have hv := pos q h
  field_simp [show (q:ℚ)-1≠0 by linarith,show (q:ℚ)+1≠0 by linarith]
  ring



/-- A neutral group's loss above an odd binary cutoff. At u=1, the
additional exclusion of 3 ensures that the first possible starting
exponent is still u+2. -/
theorem reciprocal_window {S : Finset ℕ} {A u : ℕ}
    (hp : ∀q∈S,q.Prime ∧ q≠2) (no3 : 3∉S) (ou : Odd u)
    (floor : ∀q∈S,2^u<q)
    (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q) :
    1-1/(∏ q ∈ S,(1+1/(q:ℚ))) ≤ 2/(3*(2:ℚ)^u) := by
  have cap : (∏q∈S,ordCompl[2](q+1))∣1*(∏q∈S,q) := by
    rw [one_mul,←bal]; exact dvd_mul_left _ _
  have un := Sparse139.unique_consumers (D:=1) (fun q hq =>
    ⟨(hp q hq).1,(hp q hq).2,fun hd => (hp q hq).1.ne_one (Nat.dvd_one.mp hd)⟩) cap
  let L := S.filter fun q => ∀ r ∈ S, ¬r∣q+1
  have powers (q : ℕ) (hq : q∈L) : ∃ k : ℕ, Odd k ∧ q+1=2^k := by
    obtain ⟨hmem,hroot⟩ := Finset.mem_filter.mp hq
    let k := (q+1).factorization 2
    obtain ⟨_,hodd,form⟩ := Core19181Capacity.root_form cap hp hmem hroot
    have eq : q+1=2^k := by simpa only [Nat.dvd_one.mp hodd,mul_one] using form
    have me : mersenne k=q := by unfold mersenne; omega
    have kp := Nat.Prime.of_mersenne (me ▸ (hp q hmem).1)
    refine ⟨k,kp.odd_of_ne_two ?_,eq⟩
    intro h
    rw [h] at eq
    exact no3 ((show q=3 by omega) ▸ hmem)
  have start (q : ℕ) (hq : q∈L) : 2^(u+2)≤q+1 := by
    obtain ⟨k,ok,eq⟩ := powers q hq
    have uk : u<k := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) h
      have := floor q (Finset.mem_filter.mp hq).1
      omega
    have sk : u+2≤k := by have := Nat.odd_iff.mp ok; have := Nat.odd_iff.mp ou; omega
    exact eq ▸ Nat.pow_le_pow_right (by decide) sk
  have tail := pure_tail L (2^(u+2)) (by positivity) start powers
  have rbound := reciprocal_bound S hp un
  change 1-(∑ q ∈ L,2/((q:ℚ)+1))≤_ at rbound
  push_cast at tail
  rw [pow_add] at tail
  have val : 8 / (3 * ((2:ℚ)^u * 2^2))=2/(3*2^u) := by field_simp; ring
  rw [val] at tail
  linarith

theorem global_gain {S : Finset ℕ} {A : ℕ} (hp : ∀q∈S,q.Prime ∧ q≠2)
    (no3 : 3∉S) (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q) :
    (∏ q ∈ S,(1+1/(q:ℚ)))≤3/2 := by
  have floor : ∀q∈S,2^1<q := fun q hq => by
    have := (hp q hq).1.two_le; have := (hp q hq).2; omega
  have w := reciprocal_window hp no3 (by decide : Odd 1) floor bal
  let G := ∏ q ∈ S,(1+1/(q:ℚ))
  have g1 : 1≤G := Finset.one_le_prod (fun q _ => NinthRouting.gain_one_le q)
  change 1-1/G ≤ 2/(3*(2:ℚ)^1) at w
  norm_num at w
  have rg : 2/3≤1/G := by rw [one_div]; linarith
  have h := (le_div_iff₀ (by linarith : 0<G)).mp rg
  change G≤_
  linarith

/-- For a neutral group, A=2^z V and AG a power of two imply that
VG is itself a dyadic power, also for negative z. -/
private theorem normalized_dyadic {S : Finset ℕ} {A : ℕ} {V : ℚ} {z : ℤ}
    (hp : ∀q∈S,q.Prime ∧ q≠2)
    (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q)
    (norm : (A:ℚ)=(2:ℚ)^z*V) :
    ∃ k : ℤ,V*(∏ q ∈ S,(1+1/(q:ℚ)))=(2:ℚ)^k := by
  have h := NinthRouting.group_ratio (A:=A) (d:=1) hp (by simpa only [Nat.add_comm 1,one_mul] using bal)
  simp only [Nat.cast_one,mul_one,norm,mul_assoc] at h
  let j := ∑ q ∈ S,(1+q).factorization 2
  refine ⟨(j:ℤ)-z,?_⟩
  rw [zpow_sub₀ (by norm_num),zpow_natCast]
  apply (eq_div_iff (zpow_ne_zero _ (by norm_num))).mpr
  simpa only [mul_comm ((2:ℚ)^z)] using h

private theorem dyadic_between {V G : ℚ} {k : ℤ}
    (eq : V*G=(2:ℚ)^k) (lo : (1:ℚ)/2 < V*G) (hi : V*G<2) : V*G=1 := by
  have kz : k=0 := by
    by_contra bad
    rcases lt_or_gt_of_ne bad with h|h
    · have w := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) (show k≤(-1:ℤ) by omega)
      norm_num at w; linarith
    · have w := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) (show (1:ℤ)≤k by omega)
      norm_num at w; linarith
  simpa only [kz,zpow_zero] using eq

theorem even_parity {S : Finset ℕ} {A : ℕ} {V : ℚ} {z : ℤ}
    (hp : ∀q∈S,q.Prime ∧ q≠2) (no3 : 3∉S)
    (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q)
    (norm : (A:ℚ)=(2:ℚ)^z*V) (hV : 1<V ∧ V<4/3) : False := by
  obtain ⟨k,hk⟩ := normalized_dyadic hp bal norm
  let G := ∏ q ∈ S,(1+1/(q:ℚ))
  change V*G=_ at hk
  have g1 : 1≤G := Finset.one_le_prod (fun q _ => NinthRouting.gain_one_le q)
  have gh : G≤3/2 := global_gain hp no3 bal
  have lo : 1<V*G := hV.1.trans_le (le_mul_of_one_le_right (by linarith [hV.1]) (by assumption))
  have hi : V*G<2 := by nlinarith [mul_nonneg (sub_nonneg.mpr gh) (show 0≤V by linarith [hV.1]),hV.2]
  have e := dyadic_between hk (by linarith) hi
  linarith

theorem odd_parity {S : Finset ℕ} {A u : ℕ} {V : ℚ} {z : ℤ}
    (hp : ∀q∈S,q.Prime ∧ q≠2) (no3 : 3∉S) (ou : Odd u) (hu : 3≤u)
    (bal : A*(∏q∈S,ordCompl[2](q+1))=∏q∈S,q)
    (norm : (A:ℚ)=(2:ℚ)^z*V)
    (window : 1/(1-2/(3*(2:ℚ)^u))<1/V ∧ 1/V<1+1/(2:ℚ)^u)
    (vp : 0<V) : False := by
  obtain ⟨k,hk⟩ := normalized_dyadic hp bal norm
  let G := ∏ q ∈ S,(1+1/(q:ℚ))
  let x := (2:ℚ)^u
  have xx : (8:ℚ)≤x := (show (2:ℚ)^3≤2^u from pow_le_pow_right₀ (by norm_num) hu)
  change 1/(1-2/(3*x))<1/V ∧ 1/V<1+1/x at window
  have small : 0<2/(3*x) ∧ 2/(3*x)<1 := by
    constructor
    · exact div_pos (by norm_num) (by linarith)
    · exact (div_lt_one (by linarith)).mpr (by linarith)
  have vl : (1:ℚ)/2<V := by
    have w := (div_lt_iff₀ vp).mp window.2
    have w' : 1+1/x≤2 := by have := (div_le_one (by linarith : 0<x)).mpr (show 1≤x by linarith); linarith
    nlinarith [mul_nonneg vp.le (sub_nonneg.mpr w')]
  have vh : V<1 := by
    have hd := (div_lt_div_iff₀ (sub_pos.mpr small.2) vp).mp window.1
    linarith [small.1]
  have g1 : 1≤G := Finset.one_le_prod (fun q _ => NinthRouting.gain_one_le q)
  have gh : G≤3/2 := global_gain hp no3 bal
  change V*G=_ at hk
  have vgeq := dyadic_between hk (vl.trans_le (le_mul_of_one_le_right vp.le g1))
    (by nlinarith [mul_nonneg (sub_nonneg.mpr gh) vp.le])
  have g : G=1/V := (eq_div_iff vp.ne').mpr (by linarith [mul_comm V G])
  have floor (p : ℕ) (h : p∈S) : 2^u<p := by
    have rest : 1≤∏ q ∈ S.erase p,(1+1/(q:ℚ)) := Finset.one_le_prod fun q _ => NinthRouting.gain_one_le q
    have l : 1+1/(p:ℚ)≤G := by
      dsimp [G]
      rw [←Finset.mul_prod_erase S (fun q:ℕ => 1+1/(q:ℚ)) h]
      exact le_mul_of_one_le_right (by positivity) rest
    have il : 1/(p:ℚ)<1/x := by linarith [window.2,g]
    have xp : x<(p:ℚ) := by have := (div_lt_div_iff₀ (by exact_mod_cast (hp p h).1.pos) (by linarith : 0<x)).mp il; linarith
    dsimp only [x] at xp
    exact_mod_cast xp
  have w := reciprocal_window hp no3 ou floor bal
  change 1-1/G ≤ 2/(3*x) at w
  have reciprocal : 1/(1-2/(3*x))<G := g ▸ window.1
  have low := (div_lt_iff₀ (sub_pos.mpr small.2)).mp reciprocal
  have upper := (le_div_iff₀ (by linarith : 0<G)).mp (show 1-2/(3*x)≤1/G by linarith)
  nlinarith [mul_comm G (1-2/(3*x))]

end OddNormalizedPaths

/- Rational estimates for the signed corrections in the evaluated cyclotomic
product. We bound all integer exponents from three onwards, so the proof also
works without invoking the parity of those divisors. -/

namespace FixedCoreMobius

private theorem geom_tail {y : ℚ} (hy : 0 ≤ y) (h : y < 1) (S : Finset ℕ)
    (k : ℕ) (floor : ∀ e ∈ S, k ≤ e) :
    (∑ e ∈ S, y^e) ≤ y^k/(1-y) := by
  let M := S.sup id + 1
  have sub : S ⊆ Finset.Ico k M := fun e he => Finset.mem_Ico.mpr
    ⟨floor e he, Nat.lt_succ_of_le (Finset.le_sup (f := id) he)⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    (geom_sum_Ico_le_of_lt_one hy h)

private theorem prod_loss (S : Finset ℕ) {t : ℕ → ℚ}
    (ht : ∀ e ∈ S, 0 ≤ t e ∧ t e ≤ 1) :
    1 - ∑ e ∈ S, t e ≤ ∏ e ∈ S, (1-t e) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S he ih =>
    have ev := ht e (Finset.mem_insert_self e S)
    have su : ∀ i ∈ S, 0 ≤ t i ∧ t i ≤ 1 :=
      fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have sn := Finset.sum_nonneg (fun i hi => (su i hi).1)
    rw [Finset.sum_insert he, Finset.prod_insert he]
    exact (show 1-(t e+∑ i ∈ S,t i) ≤ (1-t e)*(1-∑ i ∈ S,t i) by
      nlinarith [mul_nonneg ev.1 sn]).trans
      (mul_le_mul_of_nonneg_left (ih su) (sub_nonneg.mpr ev.2))

private theorem factor_bounds {z w : ℚ} (hz : 0 ≤ z)
    (hw : w=1+z ∨ w=(1+z)⁻¹) : 1-z ≤ w ∧ 1-z ≤ w⁻¹ ∧ 0<w := by
  have hinv : 1-z ≤ (1+z)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg z]
  rcases hw with rfl | rfl
  · exact ⟨by linarith, hinv, by positivity⟩
  · simpa only [inv_inv] using (show 1-z ≤ (1+z)⁻¹ ∧ 1-z ≤ 1+z ∧
      0<(1+z)⁻¹ from ⟨hinv,by linarith,by positivity⟩)

private theorem signed_lower {y : ℚ} (hy : 0 ≤ y) (h1 : y ≤ 1)
    (S : Finset ℕ) (w : ℕ → ℚ) (hw : ∀ e ∈ S, 1-y^e ≤ w e) :
    1-∑ e ∈ S,y^e ≤ ∏ e ∈ S,w e := by
  have hr (e : ℕ) : 0 ≤ y^e ∧ y^e ≤ 1 := ⟨by positivity,pow_le_one₀ hy h1⟩
  exact (prod_loss S (fun e _ => hr e)).trans (Finset.prod_le_prod
    (fun e _ => sub_nonneg.mpr (hr e).2) hw)

/-- All signed corrections at distinct exponents at least three have a
uniform multiplicative margin for 0 < y ≤ 1/8. -/
theorem signed_bounds {y : ℚ} (hy : 0 < y) (h8 : y ≤ 1/8) (S : Finset ℕ)
    (w : ℕ → ℚ) (floor : ∀ e ∈ S, 3 ≤ e)
    (sign : ∀ e ∈ S, w e=1+y^e ∨ w e=(1+y^e)⁻¹) :
    1-y/56 ≤ ∏ e ∈ S,w e ∧ (∏ e ∈ S,w e) ≤ 1/(1-y/56) := by
  have h1 : y<1 := by linarith
  have hs : (∑ e ∈ S,y^e) ≤ y/56 := by
    refine (geom_tail hy.le h1 S 3 floor).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h2 := mul_self_le_mul_self hy.le h8
    have h3 := mul_le_mul_of_nonneg_left h2 hy.le
    nlinarith [mul_nonneg hy.le (sub_nonneg.mpr h8)]
  have b (e : ℕ) (he : e∈S) := factor_bounds (pow_nonneg hy.le e) (sign e he)
  have low := signed_lower hy.le h1.le S w (fun e he => (b e he).1)
  have invlow := signed_lower hy.le h1.le S (fun e => (w e)⁻¹)
    (fun e he => (b e he).2.1)
  rw [Finset.prod_inv_distrib] at invlow
  have pos := Finset.prod_pos (fun e he => (b e he).2.2)
  refine ⟨by linarith, ?_⟩
  have he : 1-y/56 ≤ 1/(∏ e ∈ S,w e) := by rw [one_div]; linarith
  rw [le_div_iff₀ (by linarith : 0<1-y/56)]
  simpa only [mul_comm] using (le_div_iff₀ pos).mp he

/-- A positive least correction dominates the entire negative tail. -/
theorem signed_gt_one {y : ℚ} (hy : 0<y) (h8 : y≤1/8) (S : Finset ℕ)
    (w : ℕ → ℚ) {r : ℕ} (hr : r∈S) (least : ∀ e∈S,r≤e) (pos : w r=1+y^r)
    (sign : ∀ e∈S,w e=1+y^e ∨ w e=(1+y^e)⁻¹) :
    1 < ∏ e∈S,w e := by
  have h1 : y<1 := by linarith
  have sub (e : ℕ) (he : e∈S.erase r) : r+1 ≤ e :=
    Nat.succ_le_iff.mpr (lt_of_le_of_ne (least e (Finset.mem_of_mem_erase he))
      (Finset.ne_of_mem_erase he).symm)
  have hs := geom_tail hy.le h1 (S.erase r) (r+1) sub
  have hm : y^(r+1)/(1-y) ≤ y^r/7 := by
    rw [pow_succ, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_nonneg hy.le r) (sub_nonneg.mpr h8)]
  have lower := signed_lower hy.le h1.le (S.erase r) w
    (fun e he => (factor_bounds (pow_nonneg hy.le e) (sign e (Finset.mem_of_mem_erase he))).1)
  have hb : 1-y^r/7 ≤ ∏ i∈S.erase r,w i := by linarith
  rw [← Finset.mul_prod_erase S w hr, pos]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hb (by positivity))
  have yp := pow_pos hy r
  have y1 : y^r ≤ 1 := pow_le_one₀ hy.le h1.le
  nlinarith [mul_nonneg yp.le (sub_nonneg.mpr y1)]

/-- The even-parity corrected normalized factor stays strictly between one
and four thirds; the only possible neutral gain is consequently above 3/2. -/
theorem even_interval {y : ℚ} (hy : 0<y) (h8 : y≤1/8) (S : Finset ℕ)
    (w : ℕ → ℚ) (floor : ∀ e∈S,3≤e)
    (sign : ∀ e∈S,w e=1+y^e ∨ w e=(1+y^e)⁻¹) :
    1 < (1+y)*(∏ e∈S,w e) ∧ (1+y)*(∏ e∈S,w e) < 4/3 := by
  obtain ⟨lo,up⟩ := signed_bounds hy h8 S w floor sign
  have pos : 0≤1+y := by positivity
  constructor
  · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left lo pos)
    nlinarith [mul_nonneg hy.le (sub_nonneg.mpr h8)]
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left up pos)
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by linarith)]
    linarith

/-- The odd-parity neutral gain is above the odd Mersenne path cap but below
1+y. The latter inequality forces every group prime beyond the cutoff. -/
theorem odd_gain_interval {y : ℚ} (hy : 0<y) (h8 : y≤1/8) (S : Finset ℕ)
    (w : ℕ → ℚ) (floor : ∀ e∈S,3≤e) {r : ℕ} (hr : r∈S)
    (least : ∀ e∈S,r≤e) (pos : w r=1+y^r)
    (sign : ∀ e∈S,w e=1+y^e ∨ w e=(1+y^e)⁻¹) :
    1/(1-2*y/3) < (1+y)/(∏ e∈S,w e) ∧ (1+y)/(∏ e∈S,w e) < 1+y := by
  have h := signed_gt_one hy h8 S w hr least pos sign
  have hp : 0 < ∏ e∈S,w e := by linarith
  have upper := (signed_bounds hy h8 S w floor sign).2
  constructor
  · rw [div_lt_div_iff₀ (by linarith) hp, one_mul]
    refine upper.trans_lt ?_
    rw [div_lt_iff₀ (by linarith)]
    have h2 := mul_nonneg hy.le (sub_nonneg.mpr h8)
    have h3 := mul_nonneg (sq_nonneg y) hy.le
    nlinarith only [h8,hy,h2,h3]
  · rw [div_lt_iff₀ hp]
    exact lt_mul_of_one_lt_right (by positivity) h

open scoped ArithmeticFunction.Moebius

private theorem correction_floor {m e : ℕ} (odd : Odd m)
    (he : e∈m.divisors.erase 1) : 3≤e := by
  have eh := Finset.mem_erase.mp he
  obtain ⟨k, hk⟩ := odd.of_dvd_nat (Nat.dvd_of_mem_divisors eh.2)
  omega

private theorem correction_sign {m e : ℕ} (sq : Squarefree m)
    (he : e∈m.divisors.erase 1) (y : ℚ) :
    (1+y^e)^(μ (m/e))=1+y^e ∨ (1+y^e)^(μ (m/e))=(1+y^e)⁻¹ := by
  have ed := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp he).2
  have sq' := sq.squarefree_of_dvd (Nat.div_dvd_of_dvd ed)
  rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr sq') with h|h
  · left; simp [h]
  · right; simp [h]

/-- The two signed windows in the cyclotomic application, now stated using
the actual integer Möbius function and the nontrivial divisors of the radical.
The positive-leading case has normalized value (1+y)C; in the negative-leading
case the prospective gain is (1+y)/C. -/
theorem mobius_windows {y : ℚ} (hy : 0<y) (h8 : y≤1/8) {m : ℕ} (hm : 1< m)
    (odd : Odd m) (sq : Squarefree m) :
    let C := ∏ e∈m.divisors.erase 1, (1+y^e)^(μ (m/e))
    (1<(1+y)*C ∧ (1+y)*C<4/3) ∧
      (μ m = -1 → 1/(1-2*y/3)<(1+y)/C ∧ (1+y)/C<1+y) := by
  let S := m.divisors.erase 1
  let w (e : ℕ) : ℚ := (1+y^e)^(μ (m/e))
  have fl (e : ℕ) (he : e∈S) := correction_floor odd he
  have sg (e : ℕ) (he : e∈S) := correction_sign sq he y
  refine ⟨even_interval hy h8 S w fl sg, ?_⟩
  intro hneg
  let r := m.minFac
  have rp : Nat.Prime r := Nat.minFac_prime (by omega)
  have rd : r∣m := Nat.minFac_dvd m
  have hr : r∈S := Finset.mem_erase.mpr
    ⟨rp.ne_one,Nat.mem_divisors.mpr ⟨rd,by omega⟩⟩
  have least (e : ℕ) (he : e∈S) : r≤e := Nat.minFac_le_of_dvd (by have := fl e he; omega)
    (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp he).2)
  have de : m/r*r=m := Nat.div_mul_cancel rd
  have coprime := Nat.coprime_of_squarefree_mul (show Squarefree (m/r*r) by rw [de]; exact sq)
  have mul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime coprime
  rw [de,hneg,ArithmeticFunction.moebius_apply_prime rp] at mul
  have hp : μ (m/r)=1 := by linarith
  exact odd_gain_interval hy h8 S w fl hr least (by simp [w,hp]) sg

end FixedCoreMobius


/- Möbius normalization for odd evaluated cyclotomic factors. -/
namespace OddCycloNormal
open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem expand_supported {m u : ℕ} (hu : u ≠ 0)
    (support : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ m) :
    expand ℤ u (cyclotomic m ℤ) = cyclotomic (u*m) ℤ := by
  induction u using induction_on_primes with
  | zero => exact (hu rfl).elim
  | one => simp
  | prime_mul p v pp ih =>
    have v0 : v ≠ 0 := fun h => hu (by simp [h])
    have vS : ∀ q : ℕ, q.Prime → q ∣ v → q ∣ m := fun q hq qv =>
      support q hq (dvd_mul_of_dvd_right qv _)
    have pm := support p pp (dvd_mul_right p v)
    rw [expand_mul, ih v0 vS, cyclotomic_expand_eq_cyclotomic pp
      (dvd_mul_of_dvd_right pm v)]
    congr 1
    ac_rfl

private theorem product_abs {n : ℕ} (hn : Odd n) (b : ℕ) :
    (∏ d∈n.divisors, ((cyclotomic d ℤ).eval (-(b:ℤ))).natAbs) = b^n+1 := by
  have s := congrArg (fun f : ℤ[X] => f.eval (-(b:ℤ)))
    (prod_cyclotomic_eq_X_pow_sub_one hn.pos ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at s
  rw [hn.neg_pow, ←neg_add'] at s
  change (∏ d∈n.divisors, Int.natAbsHom ((cyclotomic d ℤ).eval (-(b:ℤ)))) = _
  rw [←map_prod, s]
  change Int.natAbs (-((b:ℤ)^n+1))=b^n+1
  rw [Int.natAbs_neg]
  exact_mod_cast Int.natAbs_natCast (b^n+1)

theorem normalize_at {m b : ℕ} (hm : Odd m) (hb : 0<b) :
    (((cyclotomic m ℤ).eval (-(b:ℤ))).natAbs : ℚ) =
      (b:ℚ)^(m.totient) * ∏ e∈m.divisors,(1 + (1/(b:ℚ))^e)^(μ (m/e)) := by
  let f (d : ℕ) : ℚ := if Odd d then
    ((cyclotomic d ℤ).eval (-(b:ℤ))).natAbs / (b:ℚ)^d.totient else 1
  let g (d : ℕ) : ℚ := 1 + (1/(b:ℚ))^d
  have down (j n : ℕ) (dvd : j∣n) (hn : Odd n) : Odd j := by
    obtain ⟨k, rfl⟩ := dvd
    exact (Nat.odd_mul.mp hn).1
  have fn (d : ℕ) (hd : 0<d) : f d ≠ 0 := by
    by_cases od : Odd d
    · have dv := Finset.dvd_prod_of_mem (fun j : ℕ => ((cyclotomic j ℤ).eval (-(b:ℤ))).natAbs)
          (Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩)
      rw [product_abs od] at dv
      have nz : ((cyclotomic d ℤ).eval (-(b:ℤ))).natAbs ≠ 0 := by intro h; simp [h] at dv
      rw [show f d = _ from if_pos od]
      exact div_ne_zero (Nat.cast_ne_zero.mpr nz) (pow_ne_zero _ (by exact_mod_cast hb.ne'))
    · simp [f, od]
  have gn (d : ℕ) (_ : 0<d) : g d ≠ 0 := by dsimp [g]; positivity
  have top (n : ℕ) (_ : 0<n) (on : Odd n) : ∏ e∈n.divisors,f e = g n := by
    have eqf : ∀ e∈n.divisors, f e =
        ((cyclotomic e ℤ).eval (-(b:ℤ))).natAbs / (b:ℚ)^e.totient :=
      fun e he => if_pos (down e n (Nat.dvd_of_mem_divisors he) on)
    rw [Finset.prod_congr rfl eqf, Finset.prod_div_distrib, ←Nat.cast_prod,
      product_abs on, Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
    dsimp [g]
    push_cast
    rw [div_pow, one_pow]
    field_simp
  have raw := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero
    {d : ℕ | Odd d} down fn gn).mp top m hm.pos hm
  rw [Nat.prod_divisorsAntidiagonal' (fun x y => g y ^ μ x)] at raw
  simp only [f, hm, if_true, g] at raw
  rw [mul_comm]
  exact (div_eq_iff (pow_ne_zero _ (by exact_mod_cast hb.ne'))).mp raw.symm

theorem normalize {m u : ℕ} (hm : Odd m) (hu : Odd u)
    (support : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ m) :
    (((cyclotomic (u*m) ℤ).eval (-2)).natAbs : ℚ) = (2:ℚ)^(u*m.totient) *
      ∏ e∈m.divisors,(1+(1/(2:ℚ)^u)^e)^(μ (m/e)) := by
  rw [←expand_supported hu.pos.ne' support, expand_eval, hu.neg_pow]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_mul] using
    (normalize_at (m:=m) (b:=2^u) hm (by positivity))
end OddCycloNormal
namespace FixedCoreOddLayers
open Core1594323Support
open scoped ArithmeticFunction.Omega
/- The normalization and the notation in this section are from @ubuwaits,
OddExponent.lean at 3956165ebdbbe5920bf147a1d571025cce305579.
Their statements for arbitrary positive exponents apply at odd a here. -/





theorem oddPart_prod (S : Finset ℕ) (f : ℕ → ℕ) :
    (fun n : ℕ => ordCompl[2] n) (∏ q ∈ S, f q) = ∏ q ∈ S, (fun n : ℕ => ordCompl[2] n) (f q) := by
  induction S using Finset.induction_on with
  | empty => simp []
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq, ← ih]
    exact Nat.ordCompl_mul _ _ 2

end FixedCoreOddLayers
namespace FixedCoreOddLayers

open Core1594323Support
open scoped ArithmeticFunction.Omega

/-- Count any specified set of the nontrivial divisors whose cyclotomic
seeds cannot balance with a 3-free neutral group. All remaining divisors
belong to the group containing the original seed 3. -/
theorem selected_seeds {a c C : ℕ} {S I : Finset ℕ} (oa : Odd a)
    (hc : c≠0) (hS : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) (outside : ∀ q∈S,¬q∣c)
    (bal : C*(2^a+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S)
    (indices : I⊆a.divisors.erase 1)
    (exclude : ∀ i∈I, ∀ T⊆S, 3∉T →
      (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) i * (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T ≠ (fun S : Finset ℕ => ∏ q∈S,q) T) :
    I.card ≤ Ω (c / c.gcd (3*C)) := by
  classical
  let F := (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs)
  let J := a.divisors \ I
  have inc : I ⊆ a.divisors := indices.trans (Finset.erase_subset _ _)
  have base : 1 ∈ J := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,oa.pos.ne'⟩,?_⟩
    intro hm
    exact (Finset.mem_erase.mp (indices hm)).1 rfl
  have f1 : F 1=3 := by norm_num [F,Polynomial.cyclotomic_one]
  let K := C * ∏ i∈J,F i
  have tK : 3*C ∣ K := by
    obtain ⟨u,hu⟩ := Finset.dvd_prod_of_mem F base
    refine ⟨u,?_⟩
    change C * (∏ i∈J,F i) = _
    rw [hu,f1]; ring
  have bal2 : K*(∏ i ∈ I,F i)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S := by
    rw [←bal,←OddCyclotomicSeeds.prod_seed oa]
    dsimp only [K, J, F]
    rw [mul_assoc C,Finset.prod_sdiff inc]
  obtain ⟨T,R,d,e,dis,cover,hde,et,er⟩ := NinthRouting.split_support S hS bal2
  have st : T⊆S := cover ▸ Finset.subset_union_left
  have sr : R⊆S := cover ▸ Finset.subset_union_right
  have he : e≠0 := fun h => hc (by simpa [h] using hde.symm)
  have hd : d∣c := ⟨e,hde.symm⟩
  have seed_dvd : 3*C ∣ d*(fun S : Finset ℕ => ∏ q∈S,q) T :=
    (tK.trans (dvd_mul_right K ((fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T))).trans (dvd_of_eq et)
  have nr : 3∉R := by
    intro hr
    have dp := (dvd_mul_right 3 C).trans seed_dvd
    rcases Nat.prime_three.dvd_mul.mp dp with dh|ph
    · exact outside 3 (sr hr) (dh.trans hd)
    · obtain ⟨q,hq,hq3⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun q:ℕ => q)).mp ph
      have etq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS q (st hq)).1).mp hq3
      exact Finset.disjoint_left.mp dis (etq ▸ hq) hr
  let L := I.toList.map F
  have lp : L.prod = ∏ i ∈ I,F i := I.prod_map_toList F
  have cnt := FixedCoreAllocation.layer_count L R e he (fun q hq => hS q (sr hq))
    (by simpa only [lp] using er)
    (by
      intro A hA V hV
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp hA
      subst A
      exact exclude i (Finset.mem_toList.mp hi) V (hV.trans sr) (fun h => nr (hV h)))
  let g := c.gcd (3*C)
  have gcdcop : g.Coprime ((fun S : Finset ℕ => ∏ q∈S,q) T) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
    ((hS q (st hq)).1.coprime_iff_not_dvd.mpr (fun z => outside q (st hq) (z.trans (Nat.gcd_dvd_left _ _)))).symm)
  have gd : g∣d := gcdcop.dvd_of_dvd_mul_right ((Nat.gcd_dvd_right c (3*C)).trans seed_dvd)
  obtain ⟨f,hf⟩ := gd
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)
  have quo : c/g=f*e := by rw [←hde,hf,Nat.mul_assoc,Nat.mul_div_cancel_left _ gp]
  have fn : f≠0 := fun h => hc (by simpa [hf, h] using hde.symm)
  change I.card ≤ Ω (c/g)
  rw [quo,ArithmeticFunction.cardFactors_mul fn he]
  simpa only [L, List.length_map, Finset.length_toList] using cnt.trans (Nat.le_add_left _ (Ω f))


end FixedCoreOddLayers
namespace FixedCoreOddLayers
open Core1594323Support UniqueFactorizationMonoid
open scoped ArithmeticFunction.Omega ArithmeticFunction.Moebius

/-- Every nonsquarefree divisor index has a nontrivial core cost also.
The base scaling is u=d/rad(d), hence u is odd and at least three. -/
theorem nonsquarefree_charge {d : ℕ} (od : Odd d) (gt : 1<d) (nsq : ¬Squarefree d)
    {T : Finset ℕ} (hp : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) T) (no3 : 3∉T) :
    (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d * (fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) T ≠ (fun S : Finset ℕ => ∏ q∈S,q) T := by
  intro bal
  let m := radical d
  let u := d/m
  have sq : Squarefree m := squarefree_radical
  have um : u*m=d := Nat.div_mul_cancel radical_dvd_self
  have m1 : 1< m := Nat.one_lt_radical_iff.mpr gt
  have om : Odd m := (Nat.odd_mul.mp (um ▸ od)).2
  have ou : Odd u := (Nat.odd_mul.mp (um ▸ od)).1
  have u1 : u≠1 := by intro e; apply nsq; simpa [←um,e] using sq
  have u3 : 3≤u := by have := Nat.odd_iff.mp ou; have := ou.pos; omega
  have supp (p : ℕ) (pp : p.Prime) (pu : p∣u) : p∣m := by
    have h := (pu.trans (dvd_mul_right u m))
    rw [um] at h
    have pm := Nat.mem_primeFactors.mpr ⟨pp,h,od.pos.ne'⟩
    rw [←Nat.primeFactors_radical d] at pm
    exact Nat.dvd_of_mem_primeFactors pm
  let y := 1/(2:ℚ)^u
  let C := ∏ e∈m.divisors.erase 1,(1+y^e)^(μ (m/e))
  have yp : 0<y := by dsimp [y]; positivity
  have y8 : y≤1/8 := by
    have bound : (2:ℚ)^3≤2^u := pow_le_pow_right₀ (by norm_num) u3
    apply one_div_le_one_div_of_le (by norm_num)
    exact bound
  have cp : 0<C := Finset.prod_pos fun e _ => zpow_pos (by positivity) _
  have hbal : (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d * (∏q∈T,ordCompl[2](q+1))=∏q∈T,q := by
    simpa only [Nat.add_comm 1] using bal
  have normalized := OddCycloNormal.normalize om ou supp
  rw [um,←Finset.mul_prod_erase m.divisors
    (fun e => (1+(1/(2:ℚ)^u)^e)^(μ (m/e))) (Nat.mem_divisors.mpr ⟨one_dvd _,om.pos.ne'⟩)] at normalized
  change ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) d:ℚ) = (2:ℚ)^(u*m.totient) * ((1+y^1)^(μ (m/1))*C) at normalized
  rw [pow_one,Nat.div_one] at normalized
  have bounds := FixedCoreMobius.mobius_windows yp y8 m1 om sq
  change (1<(1+y)*C ∧ (1+y)*C<4/3) ∧ (μ m = -1 → 1/(1-2*y/3)<(1+y)/C ∧ (1+y)/C<1+y) at bounds
  rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
    (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr sq) with pos|neg
  · rw [pos,zpow_one] at normalized
    apply OddNormalizedPaths.even_parity hp no3 hbal (z:=((u*m.totient:ℕ):ℤ)) _ bounds.1
    simpa only [zpow_natCast] using normalized
  · rw [neg,zpow_neg_one] at normalized
    have win := bounds.2 neg
    have rr : 1/((1+y)⁻¹*C)=(1+y)/C := by field_simp <;> ring
    rw [←rr] at win
    apply OddNormalizedPaths.odd_parity hp no3 ou u3 hbal (z:=((u*m.totient:ℕ):ℤ))
      (V:=(1+y)⁻¹*C) (by simpa only [zpow_natCast] using normalized) _ (by positivity)
    have scale : 2*y/3=2/(3*(2:ℚ)^u) := by dsimp only [y]; ring
    rw [scale] at win
    exact win

/-- The count applies to every finite support satisfying the odd part of
the unitary-perfect equation with arbitrary total gain. -/
theorem divisor_count_from_balance {a c C : ℕ} {S : Finset ℕ} (oa : Odd a)
    (hc : c≠0) (hS : (fun S : Finset ℕ => ∀ q∈S,q.Prime ∧ q≠2) S) (outside : ∀ q∈S,¬q∣c)
    (bal : C*(2^a+1)*(fun S : Finset ℕ => ∏ q∈S,ordCompl[2](1+q)) S=c*(fun S : Finset ℕ => ∏ q∈S,q) S) :
    a.divisors.card-1 ≤ Ω (c / c.gcd (3*C)) := by
  rw [←Finset.card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd a,oa.pos.ne'⟩)]
  apply selected_seeds oa hc hS outside bal (by rfl)
  intro i hi T hT no3 eq
  have mem := Finset.mem_of_mem_erase hi
  have dvd := Nat.dvd_of_mem_divisors mem
  have oi : Odd i := by obtain ⟨j,rfl⟩ := dvd; exact (Nat.odd_mul.mp oa).1
  by_cases sq : Squarefree i
  · have seedD := (Finset.dvd_prod_of_mem (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) mem).trans
      (dvd_of_eq (OddCyclotomicSeeds.prod_seed oa))
    have mod3 := congrArg ZMod.val (OddCyclotomicSeeds.squarefree_mod_eight i oi sq)
    have residue : ((fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs) i)%8=3 := by
      simpa only [ZMod.val_natCast,show (3:ZMod 8).val=3 by decide] using mod3
    have mod1 := OddLayerModEight.neutral_seed oa seedD (fun q hq => hS q (hT hq)) no3
      (by simpa only [Nat.add_comm 1] using eq)
    have impossible : (1:ℕ)=3 := mod1.symm.trans residue
    omega
  · exact nonsquarefree_charge oi (by have := (Finset.mem_erase.mp hi).1; have := oi.pos; omega)
      sq (fun q hq => hS q (hT hq)) no3 eq

end FixedCoreOddLayers
end DivisorAllocation

open Finset DivisorAllocation DivisorAllocation.Core1594323Support
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
theorem low_budget {k₀ j a : ℕ} (hk : 2 ≤ k₀) (hj : 1 ≤ j)
    (hl : 2^(k₀-1)<3^j) (hin : k₀ ≤ a ∧ Odd a ∧ 3 ∣ 2 ^ a + 1 ∧ 3 ∣ 2 ^ a + 1 ∧
      (2 ^ a + 1).factorization 3 ≤ j ∧ Squarefree (ordCompl[3] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (3 = 3 ∨ (3 ∈ S' ∧ k₀ + 1 ≤ a ∧ S'.card ≤ a - k₀)) ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
        ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀ ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
          2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p) :
    (j = 1 → False) ∧ (j = 2 → k₀ = 4 ∧ (a = 5 ∨ a = 7)) ∧ a.divisors.card ≤ j := by
  let Supports (S : Finset ℕ) := ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3

  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)

  let G (S : Finset ℕ) : ℚ := ∏ p ∈ S, gain p

  let oddPart (p : ℕ) := ordCompl[2] (p+1)

  let P (S : Finset ℕ) := ∏ p ∈ S, p

  let U (S : Finset ℕ) := ∏ p ∈ S, oddPart p

  have gain_ge (p : ℕ) : 1 ≤ gain p := by exact le_add_of_nonneg_right (by positivity)

  have posP {S} (h : Supports S) : 0 < P S := prod_pos fun p hp => (h p hp).1.pos

  have odd_balance {a b j : ℕ} {S : Finset ℕ} (oa : Odd a) (hs : Supports S)
      (bal : (2^a+1)*(∏p∈S, (1+p)) = 2^b*3^j*∏p∈S,p) :
      (2^a+1)*U S = 3^j*P S := by
    have strip {u : ℕ} (ou : Odd u) : ordCompl[2] u = u :=
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd u Nat.prime_two).mpr
        (.inr (Nat.not_even_iff_odd.mpr ou ∘ even_iff_two_dvd.mpr))
    have sd : Odd (2^a+1) := by
      have := dvd_pow_self 2 oa.pos.ne'; exact Nat.odd_iff.mpr (by omega)
    have so : Odd (∏p∈S,p) := by
      apply Nat.not_even_iff_odd.mp
      intro he
      obtain ⟨p,hp,h⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp (even_iff_two_dvd.mp he)
      exact (hs p hp).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hs p hp).1).mp h).symm
    have e := congrArg (fun z : ℕ => ordCompl[2] z) bal
    have oddprod : ordCompl[2] (∏p∈S, (1+p)) = ∏p∈S,ordCompl[2] (1+p) := FixedCoreOddLayers.oddPart_prod S (fun p => 1+p)
    rw [Nat.mul_assoc (2^b), Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
        Nat.ordCompl_mul,strip sd,oddprod,strip (((show Odd (3:ℕ) by decide).pow (n:=j)).mul so)] at e
    simpa only [U,P,oddPart,Nat.add_comm 1] using e

  have index_count {a j : ℕ} {S} (oa : Odd a) (hs : Supports S)
      (h : (2^a+1)*U S=3^j*P S) (hj : 1 ≤ j) : a.divisors.card ≤ j := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    have outside (p : ℕ) (hp : p∈S) : ¬p∣3^(t+1) := fun dv =>
      (hs p hp).2.2 ((Nat.prime_dvd_prime_iff_eq (hs p hp).1 Nat.prime_three).mp ((hs p hp).1.dvd_of_dvd_pow dv))
    have ct := FixedCoreOddLayers.divisor_count_from_balance (C:=1) oa
      (by positivity : (3:ℕ)^(t+1)≠0) (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩) outside
      (by simpa [U,P,oddPart,Nat.add_comm 1] using h)
    rw [mul_one,Nat.gcd_eq_right (dvd_pow_self 3 (Nat.succ_ne_zero t)),pow_succ,
      Nat.mul_div_cancel _ (by decide : 0<3),ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_three] at ct
    omega

  have prime_index {a : ℕ} (ha : 2 ≤ a) (h : a.divisors.card ≤ 2) : a.Prime := by
    by_contra bad
    let p := a.minFac
    have pp : p.Prime := Nat.minFac_prime (by omega)
    have pa : p ∣ a := Nat.minFac_dvd a
    have pne : p ≠ a := fun e => bad (e ▸ pp)
    have inc : ({1,p,a} : Finset ℕ) ⊆ a.divisors := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> apply Nat.mem_divisors.mpr <;> first | exact ⟨one_dvd _,by omega⟩ | exact ⟨pa,by omega⟩ | exact ⟨dvd_refl _,by omega⟩
    have ct := card_le_card inc
    simp [pne,Ne.symm pp.ne_one,show 1≠a by omega] at ct
    omega

  have ratio {a k j : ℕ} {S} (ha : k≤a) (hk : 1≤k) (hs : Supports S)
      (bal : (2^a+1)*(∏p∈S, (1+p))=2^(a+1-k)*3^j*∏p∈S,p) :
      ((2:ℚ)^a+1)*G S*2^(k-1) = 2^a*3^j := by
    have den : (P S:ℚ)≠0 := by exact_mod_cast (posP hs).ne'
    have cross : G S*(P S:ℚ) = ((∏p∈S, (1+p):ℕ):ℚ) := by
      simp only [G,P,gain,Nat.cast_prod,Nat.cast_add,Nat.cast_one,←prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      field_simp [show (p:ℚ)≠0 by exact_mod_cast (hs p hp).1.ne_zero] <;> ring
    have eqn : ((2:ℚ)^a+1)*((∏p∈S,(1+p):ℕ):ℚ)=2^(a+1-k)*3^j*(P S:ℚ) := by exact_mod_cast bal
    rw [←cross,←mul_assoc] at eqn
    have ec := mul_right_cancel₀ den eqn
    rw [ec]
    calc (2:ℚ)^(a+1-k)*3^j*2^(k-1)=2^((a+1-k)+(k-1))*3^j := by rw [pow_add]; ring
         _ = _ := by rw [show a+1-k+(k-1)=a by omega]

  have odd_quotient_int (x : ℤ) (k : ℕ) :
      (x + 1) ^ 2 ∣ x ^ (2 * k + 1) + 1 - (2 * (k : ℤ) + 1) * (x + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨x ^ 2 * c + ((2 * (k : ℤ) + 1) * (x - 1) - 1), ?_⟩
      push_cast
      linear_combination x ^ 2 * hc

  have odd_quotient {x e : ℕ} (he : Odd e) :
      ∃ c : ℕ, x ^ e + 1 = (x + 1) * c ∧ Nat.ModEq (x + 1) c e := by
    obtain ⟨k, rfl⟩ := he
    obtain ⟨c, hc⟩ := Odd.nat_add_dvd_pow_add_pow x 1 (n := 2 * k + 1) ⟨k, rfl⟩
    rw [one_pow] at hc
    refine ⟨c, hc, ?_⟩
    obtain ⟨z, hz⟩ := odd_quotient_int (x : ℤ) k
    have eqn : (x : ℤ) ^ (2 * k + 1) + 1 = (x + 1 : ℤ) * c := by exact_mod_cast hc
    have sub : (c : ℤ) - (2 * (k : ℤ) + 1) = ((x : ℤ) + 1) * z := by
      apply mul_left_cancel₀ (by positivity : (x : ℤ) + 1 ≠ 0)
      linear_combination hz - eqn
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd]
    exact ⟨-z, by push_cast; linarith⟩

  have neg_two_order_dvd {q t : ℕ} (ht : Odd t) :
      orderOf (-2 : ZMod q) ∣ t ↔ q ∣ 2 ^ t + 1 := by
    rw [orderOf_dvd_iff_pow_eq_one, ht.neg_pow, ← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h

  have order_ne_one {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) :
      orderOf (-2 : ZMod q) ≠ 1 := by
    intro e
    have dv := (neg_two_order_dvd (q := q) (t := 1) odd_one).mp (by rw [e])
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp dv)

  have forced_member {A B q b j r : ℕ} {S : Finset ℕ}
      (hq : q.Prime) (hp : ∀ p ∈ S, p.Prime)
      (bal : A * B = 2 ^ b * q ^ j * ∏ p ∈ S, p)
      (hr : r.Prime) (r2 : r ≠ 2) (rq : r ≠ q) (dv : r ∣ A * B) : r ∈ S := by
    rw [bal] at dv
    rcases hr.dvd_mul.mp dv with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact (r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))).elim
      · exact (rq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h))).elim
    · obtain ⟨p, hm, rp⟩ := (hr.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp h
      exact (Nat.prime_dvd_prime_iff_eq hr (hp p hm)).mp rp ▸ hm

  have marked_seed {a b : ℕ} {S : Finset ℕ} (pa : a.Prime) (ha : 11≤a) (oa : Odd a)
      (hs : Supports S) (bal : (2^a+1)*(∏p∈S,(1+p))=2^b*3^2*∏p∈S,p) :
      ∃ x∈S, x%8=3 ∧ x∣2^a+1 ∧ a∣x-1 := by
    have a3 : ¬3∣a := fun dv => (by omega : 3≠a) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pa).mp dv)
    have eight : 8∣2^a := pow_dvd_pow 2 (by omega : 3≤a)
    obtain ⟨c,hc,cm⟩ := odd_quotient (x:=2) oa
    have cn : c≠0 := by intro e; rw [e,mul_zero] at hc; omega
    have c3 : ¬3∣c := by change c%3=a%3 at cm; omega
    have c8 : c%8=3 := by omega
    obtain ⟨x,px,xc,res⟩ : ∃ x, x.Prime ∧ x∣c ∧ x%8≠1 := by
      by_contra! all
      have := OddLayerModEight.mod_one_of_primes (by decide : 1<8) cn all
      omega
    have xd : x∣2^a+1 := hc ▸ dvd_mul_of_dvd_right xc _
    have x2 : x≠2 := by intro he; subst x; omega
    have x3 : x≠3 := fun e => c3 (e ▸ xc)
    have mem := forced_member Nat.prime_three (fun q h => (hs q h).1) bal px x2 x3 (dvd_mul_of_dvd_left xd _)
    have eq := ((Nat.dvd_prime pa).mp ((neg_two_order_dvd oa).mpr xd)).resolve_left (order_ne_one px x3)
    let : Fact x.Prime := ⟨px⟩
    have nz : (2:ZMod x)≠0 := fun z => x2 ((Nat.prime_dvd_prime_iff_eq px Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 x).mp z))
    have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr nz))
    rw [eq] at dv
    have le := Nat.le_of_dvd (Nat.sub_pos_of_lt px.one_lt) dv
    exact ⟨x,mem,(OddLayerModEight.seed_residue oa px x2 xd).resolve_left res,xd,dv⟩

  have donor_source {a b : ℕ} {S} (pa : a.Prime) (ha : 11≤a) (oa : Odd a) (hs : Supports S)
      (bal : (2^a+1)*(∏p∈S,(1+p))=2^b*3^2*∏p∈S,p) :
      ∃ r∈S, r%3=2 ∧ ∀ p∈S, r∣p+1 → (r=11 ∨ r=23) → 500≤p := by
    obtain ⟨x,hx,x8,xd,xb⟩ := marked_seed pa ha oa hs bal
    have ob := odd_balance oa hs bal
    have d3 : 3 ∣ 2^a+1 := by simpa using oa.nat_add_dvd_pow_add_pow 2 1
    obtain ⟨c,ec⟩ := d3
    have ec' : c*U S = 3*P S := by rw [ec] at ob; change 3*c*U S=9*P S at ob; nlinarith only [ob]
    have cap : U S ∣ 3*P S := ec' ▸ dvd_mul_left _ _
    have hr (p : ℕ) (h : p∈S) : p.Prime ∧ p≠2 ∧ ¬p∣3 :=
      ⟨(hs p h).1,(hs p h).2.1, fun dv => (hs p h).2.2 ((Nat.prime_dvd_prime_iff_eq (hs p h).1 Nat.prime_three).mp dv)⟩
    have un := Core1594323Support.Sparse139.unique_consumers hr cap
    have x0 : x%3 ≠ 0 := fun e => (hs x hx).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hs x hx).1).mp (Nat.dvd_of_mod_eq_zero e)).symm
    by_cases xbad : x%3=2
    · refine ⟨x,hx,xbad,?_⟩
      intro p hp hit _
      have x3 : ¬ x∣3 := (hr x hx).2.2
      have xc : x∣c := ((hs x hx).1.dvd_mul.mp (ec ▸ xd)).resolve_left x3
      have xpart := Nat.dvd_ordCompl_of_dvd_not_dvd hit (fun hd =>
        (hs x hx).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hs x hx).1).mp hd).symm)
      have sq : x*x∣3*P S := ec' ▸ Nat.mul_dvd_mul xc (xpart.trans (dvd_prod_of_mem oddPart hp))
      have sf := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3.squarefree_prod_primes (fun t ht => (hs t ht).1)
      apply False.elim
      apply Nat.squarefree_iff_prime_squarefree.mp sf x (hs x hx).1
      have co : x.Coprime 3 := (hs x hx).1.coprime_iff_not_dvd.mpr x3
      exact (co.mul_left co).dvd_of_dvd_mul_left sq
    · let w := (x+1)/4
      have form : x+1=4*w := by dsimp [w]; omega
      have ow : ¬2∣w := by dsimp [w]; omega
      have wr : w%3=2 := by omega
      obtain ⟨r,pr,rd,rr⟩ := exists_prime_mod3 w wr
      have r2 : r≠2 := fun e => ow (e ▸ rd)
      have hit : r∣x+1 := form ▸ dvd_mul_of_dvd_right rd _
      have dv : r∣∏p∈S,(1+p) := (show r∣1+x by simpa only [add_comm 1] using hit).trans (dvd_prod_of_mem (fun p => 1+p) hx)
      have mem := forced_member Nat.prime_three (fun q h => (hs q h).1) bal pr r2 (by omega) (dvd_mul_of_dvd_right dv _)
      refine ⟨r,mem,rr,?_⟩
      intro p hp div rs
      have px := un r mem p hp x hx div hit
      subst p
      by_contra! low
      have tab : ∀ x ∈ range 500, Nat.Prime x → x%8=3 → (11∣x+1 ∨ 23∣x+1) →
          x=43 ∨ x=131 ∨ x=307 := by decide +kernel
      have cases := tab x (mem_range.mpr low) (hs x hx).1 x8 (rs.elim (fun e => Or.inl (e ▸ hit)) (fun e => Or.inr (e ▸ hit)))
      have contradiction {x : ℕ} (v : x=43 ∨ x=131 ∨ x=307) (da : a∣x-1) (dv : x∣2^a+1) : False := by
        have alt : ∀ m ∈ range 308, Nat.Prime m → 11 ≤ m → ∀ t ∈ ({43,131,307}:Finset ℕ), m∣t-1 → ¬t∣2^m+1 := by decide +kernel
        have lt : a<308 := by rcases v with h|h|h <;> subst x <;> norm_num at da <;> have := Nat.le_of_dvd (by decide) da <;> omega
        exact alt a (mem_range.mpr lt) pa ha x (by simpa using v) da dv
      exact contradiction cases xb xd

  let B (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1)

  let weight (p : ℕ) : ℚ := if p=31 then (64/61)*(488/486) else if p=61 then (62/61)*(488/486) else B p

  let beta (r p : ℕ) : ℚ := if p=r ∧ (r=11 ∨ r=23) then min (weight p) (gain p * B 500) else weight p

  have weight_bounds {p : ℕ} (hp : 2≤p) : gain p ≤ weight p ∧ weight p ≤ B p := by
    by_cases h : p=31
    · subst p; norm_num [gain,weight,B]
    by_cases e : p=61
    · subst p; norm_num [gain,weight,B]
    simp only [weight,if_neg h,if_neg e,le_refl,and_true]
    exact one_add_le_B hp

  have beta_bounds (r : ℕ) {p : ℕ} (hp : 2≤p) : gain p ≤ beta r p ∧ beta r p ≤ weight p := by
    by_cases e : p=r ∧ (r=11 ∨ r=23)
    · simp only [beta,if_pos e,le_min_iff,min_le_left,and_true]
      exact ⟨(weight_bounds hp).1, le_mul_of_one_le_right (by linarith [gain_ge p]) (by norm_num [B])⟩
    · simp [beta,e,(weight_bounds hp).1]

  have adjusted_edge {p q r : ℕ} (pp : p.Prime) (p2 : p≠2) (qp : q.Prime) (q2 : q≠2)
      (d : q∣p+1) (large : q=r → (r=11 ∨ r=23) → 500≤p) : gain q * beta r p ≤ beta r q := by
    have h2 := two_mul_le qp q2 pp p2 d
    have bet := (beta_bounds r pp.two_le).2.trans (weight_bounds pp.two_le).2
    have gn : 0 ≤ gain q := (by linarith [gain_ge q])
    have step : gain q * beta r p ≤ weight q := by
      by_cases eq : q=31
      · subst q
        by_cases ep : p=61
        · subst p
          exact (mul_le_mul_of_nonneg_left (beta_bounds r (by decide : 2≤61)).2 gn).trans (by norm_num [weight,gain])
        have od := pp.odd_of_ne_two p2
        have big : 123 ≤ p := by have := Nat.odd_iff.mp od; omega
        exact (mul_le_mul_of_nonneg_left (bet.trans (B_anti (by decide) big)) gn).trans (by norm_num [gain,weight])
      by_cases eq' : q=61
      · subst q
        have ne : p ≠ 121 := fun v => (by decide : ¬Nat.Prime 121) (v ▸ pp)
        have od := pp.odd_of_ne_two p2
        have n2 : p≠243 := fun h => (by decide : ¬Nat.Prime 243) (h ▸ pp)
        have n3 : p≠365 := fun h => (by decide : ¬Nat.Prime 365) (h ▸ pp)
        have big : 487 ≤ p := by have := Nat.odd_iff.mp od; omega
        exact (mul_le_mul_of_nonneg_left (bet.trans (B_anti (by decide) big)) gn).trans (by norm_num [gain,weight])
      · simp only [weight,if_neg eq,if_neg eq']; exact (mul_le_mul_of_nonneg_left bet gn).trans (B_step qp.two_le h2)
    by_cases e : q=r ∧ (r=11 ∨ r=23)
    · rw [show beta r q = min (weight q) (gain q * B 500) by simp only [beta,if_pos e],le_min_iff]
      exact ⟨step,mul_le_mul_of_nonneg_left (bet.trans (B_anti (by decide) (large e.1 e.2))) gn⟩
    · simpa only [beta,if_neg e] using step

  let roots (S : Finset ℕ) := S.filter fun q => ∀ p∈S, ¬p∣q+1

  have forest {S : Finset ℕ} (hs : Supports S) {r : ℕ}
      (unique : ∀ t∈S, ∀ p∈S, ∀ q∈S, t∣p+1 → t∣q+1 → p=q)
      (large : ∀ p∈S, r∣p+1 → (r=11 ∨ r=23) → 500≤p) : G S ≤ ∏q∈roots S,beta r q := by
    classical
    let g (p : ℕ) := if h : ∃ t∈S, t∣p+1 then h.choose else 0
    have spec {p : ℕ} (h : ∃ t∈S, t∣p+1) : g p ∈ S ∧ g p ∣ p+1 := by simpa only [g,dif_pos h] using h.choose_spec
    have edge {p : ℕ} (h : g p∈S) : g p∣p+1 := by
      by_cases e : ∃ t∈S, t∣p+1
      · exact (spec e).2
      · have z : 0∈S := by simpa [g,e] using h
        exact (Nat.not_prime_zero (hs 0 z).1).elim
    have calcBound := path_bound g (beta r) S.card S rfl (fun p hp => (hs p hp).1.pos)
      (fun p hp hg => by have := two_mul_le (hs _ hg).1 (hs _ hg).2.1 (hs p hp).1 (hs p hp).2.1 (edge hg); have := (hs _ hg).1.two_le; omega)
      (fun p hp q hq hg eq => unique _ hg _ hp _ hq (edge hg) (by rw [eq]; exact edge (eq ▸ hg)))
      (fun p hp => (beta_bounds r (hs p hp).1.two_le).1)
      (fun p hp hg => adjusted_edge (hs p hp).1 (hs p hp).2.1 (hs _ hg).1 (hs _ hg).2.1 (edge hg)
        (fun eq => large p hp (eq ▸ edge hg)))
    have he : S.filter (fun q => g q ∉ S) = roots S := by
      ext q; simp only [roots,mem_filter]; apply and_congr_right; intro _
      exact ⟨fun h t ht d => h (spec ⟨t,ht,d⟩).1,fun h hg => h _ hg (edge hg)⟩
    rw [he] at calcBound; exact calcBound

  have pure_roots {T K : Finset ℕ} {r : ℕ} (hp : ∀p∈T,p.Prime)
      (pure : ∀p∈T,∃ k:ℕ,p+1=2^k) (small : ∀ p∈T,p<8191 → p∈K)
      (kp : ∀p∈K,2≤p) :
      (∏ p∈T,beta r p) ≤ (∏p∈K,weight p)*(2048/2047) := by
    let A := T.filter fun p => p<8191
    let D := T.filter fun p => ¬p<8191
    have a : ∀ p∈T, 0 ≤ beta r p := fun p h => (by linarith [gain_ge p,(beta_bounds r (hp p h).two_le).1])
    have inc : A ⊆ K := fun p h => small p (mem_filter.mp h).1 (mem_filter.mp h).2
    have lo : (∏p∈A,beta r p) ≤ ∏p∈K,weight p := by
      apply (prod_le_prod (g:=fun p => weight p) (fun p h => a p (mem_filter.mp h).1)
        (fun p h => (beta_bounds r (hp p (mem_filter.mp h).1).two_le).2)).trans
      apply prod_le_prod_of_subset_of_one_le inc
      · intro p h; linarith [gain_ge p,(weight_bounds (kp p (inc h))).1]
      · intro p h _; exact (gain_ge p).trans (weight_bounds (kp p h)).1
    have hi : (∏p∈D,beta r p) ≤ 2048/2047 := by
      have b := tail_bound _ D 8191 rfl (by decide) (fun p h => by have := (mem_filter.mp h).2; omega)
        (fun p h q hq lt => by
          obtain ⟨k,ek⟩ := pure p (mem_filter.mp h).1
          obtain ⟨l,el⟩ := pure q (mem_filter.mp hq).1
          have kl : k<l := by by_contra! no; have := Nat.pow_le_pow_right (by decide : 0<2) no; omega
          have cmp := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤l by omega)
          rw [pow_succ] at cmp; omega)
      refine (prod_le_prod (g:=B) (fun p h => a p (mem_filter.mp h).1) (fun p h =>
        ((beta_bounds r (hp p (mem_filter.mp h).1).two_le).2.trans (weight_bounds (hp p (mem_filter.mp h).1).two_le).2))).trans ?_
      exact b.trans (by norm_num)
    rw [← prod_filter_mul_prod_filter_not T (fun p => p<8191)]
    apply mul_le_mul lo hi (prod_nonneg (fun p h => a p (mem_filter.mp h).1))
    apply prod_nonneg; intro p h; linarith [gain_ge p,(weight_bounds (kp p h)).1]

  have extra_root {a b : ℕ} {S} (pa : a.Prime) (ha : 11≤a) (oa : Odd a) (hs : Supports S)
      (bal : (2^a+1)*(∏p∈S,(1+p))=2^b*3^2*∏p∈S,p) :
      ∃ r∈S, r%3=2 ∧ ∀ (K : Finset ℕ) (z : ℚ),
        (∀p∈K,2≤p) → (∀p∈S, (p=7 ∨ p=31 ∨ p=127) → p∈K) → 1≤z →
        ((∃ t : ℕ, r+1=2^t*3) → beta r r≤z) →
        G S ≤ (∏p∈K,weight p)*(2048/2047)*z := by
    classical
    obtain ⟨r,hr,rr,large⟩ := donor_source pa ha oa hs bal
    have ob := odd_balance oa hs bal
    have d3 : 3∣2^a+1 := by simpa using oa.nat_add_dvd_pow_add_pow 2 1
    obtain ⟨c,ec⟩ := d3
    have es : c*U S=3*P S := by rw [ec] at ob; change 3*c*U S=9*P S at ob; nlinarith only [ob]
    have cap : U S ∣ 3*P S := es ▸ dvd_mul_left _ _
    have out (p : ℕ) (h : p∈S) : p.Prime ∧ p≠2 ∧ ¬p∣3 :=
      ⟨(hs p h).1,(hs p h).2.1, fun dv => (hs p h).2.2 ((Nat.prime_dvd_prime_iff_eq (hs p h).1 Nat.prime_three).mp dv)⟩
    have un := Sparse139.unique_consumers out cap
    have ne3 : 3∉S := fun e => (hs 3 e).2.2 rfl
    let V := insert 3 S
    have op3 : oddPart 3=1 := by
      simpa only [oddPart,show (3:ℕ)+1=2^2 by decide] using Nat.ordCompl_self_pow (k:=2) Nat.prime_two
    have cap' : U V ∣ 1*P V := by simpa only [V,U,P,prod_insert ne3,op3,one_mul] using cap
    have outside (p : ℕ) (h : p∈V) : p.Prime ∧ p≠2 ∧ ¬p∣1 := by
      rcases mem_insert.mp h with rfl|other
      · decide
      · exact ⟨(hs p other).1,(hs p other).2.1,fun d => (hs p other).1.ne_one (Nat.dvd_one.mp d)⟩
    have uses := Sparse139.unique_consumers outside cap'
    have form {p : ℕ} (hp : p∈roots S) := Core19181Capacity.root_form cap
      (fun t h => ⟨(hs t h).1,(hs t h).2.1⟩) (mem_filter.mp hp).1 (mem_filter.mp hp).2
    have pure {p : ℕ} (hp : p∈(roots S).erase r) : ∃ k : ℕ,p+1=2^k := by
      obtain ⟨_,d,e⟩ := form (mem_of_mem_erase hp)
      rcases (Nat.dvd_prime Nat.prime_three).mp d with h|h
      · exact ⟨_,by simpa [h] using e⟩
      · have dv : 3∣p+1 := e ▸ (h ▸ dvd_mul_left _ _)
        have eq := uses 3 (mem_insert_self ..) p (mem_insert_of_mem (mem_filter.mp (mem_of_mem_erase hp)).1)
          r (mem_insert_of_mem hr) dv (by omega)
        exact (ne_of_mem_erase hp eq).elim
    have rform (h : r∈roots S) : ∃ t : ℕ,r+1=2^t*3 := by
      obtain ⟨_,d,e⟩ := form h
      have hit : 3∣ordCompl[2](r+1) := Nat.dvd_ordCompl_of_dvd_not_dvd (by omega) (by decide)
      have off := (Nat.dvd_prime Nat.prime_three).mp d
      rcases off with z|z
      · change ordCompl[2](r+1)=1 at z; rw [z] at hit; norm_num at hit
      · exact ⟨_,by simpa only [z] using e⟩
    refine ⟨r,hr,rr,?_⟩
    intro K z kp cover pos fee
    have rb := forest hs un large
    let T := (roots S).erase r
    have sub : T ⊆ S := fun _ h => (mem_filter.mp (mem_of_mem_erase h)).1
    have bound := pure_roots (r:=r) (K:=K) (fun p h => (hs p (sub h)).1) (fun _ h => pure h)
      (fun p h hl => by
        obtain ⟨k,ek⟩ := pure h
        rcases mersenne_small (hs p (sub h)).1 ek hl with hh|hh
        · exact ((hs p (sub h)).2.2 hh).elim
        · exact cover p (sub h) hh) kp
    have nonneg : 0 ≤ ∏p∈T,beta r p := prod_nonneg fun p h =>
      (zero_le_one.trans ((gain_ge p).trans (beta_bounds r (hs p (sub h)).1.two_le).1))
    by_cases eh : r∈roots S
    · rw [← mul_prod_erase (roots S) _ eh,mul_comm] at rb
      exact rb.trans (mul_le_mul bound (fee (rform eh)) (by linarith [gain_ge r,(beta_bounds r (hs r hr).1.two_le).1]) (nonneg.trans bound))
    · have eq : T=roots S := erase_eq_of_notMem eh
      rw [←eq] at rb
      exact rb.trans (bound.trans (le_mul_of_one_le_right (nonneg.trans bound) pos))

  have subgain {T S : Finset ℕ} (h : T⊆S) : G T ≤ G S :=
    prod_le_prod_of_subset_of_one_le h (fun t _ => zero_le_one.trans (gain_ge t)) (fun t _ _ => gain_ge t)

  have two_small {a k : ℕ} {S : Finset ℕ} (ha : k≤a) (hk : 2≤k)
      (hkq : 2^(k-1)<(3:ℕ)^2) (oa : Odd a) (hs : Supports S)
      (bal : (2^a+1)*(∏p∈S,(1+p))=2^(a+1-k)*3^2*∏p∈S,p) : a<11 := by
    by_contra! hl
    have ix := index_count oa hs (odd_balance oa hs bal) (by decide)
    have pa := prime_index (by omega) ix
    obtain ⟨r,hr,rr,term⟩ := extra_root pa hl oa hs bal
    have r5 : 5≤r := by have := (hs r hr).1.two_le; have := (hs r hr).2; omega
    have k4 : k≤4 := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤k-1 by omega); omega
    have eq := ratio ha (by omega) hs bal
    have powBound : (2048:ℚ) ≤ 2^a := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hl
    have bound {K : Finset ℕ} {z : ℚ} (small : ∀p∈S,(p=7 ∨ p=31 ∨ p=127) → p∈K)
        (kp : ∀p∈K,2≤p) (zpos : 1≤z)
        (fee : (∃t : ℕ,r+1=2^t*3) → beta r r ≤ z) := term K z kp small zpos fee
    have br := (beta_bounds r (hs r hr).1.two_le).2.trans (weight_bounds (hs r hr).1.two_le).2
    have global : G S ≤ 11/5 := by
      have h := bound (K:={7,31,127}) (z:=3/2) (fun p _ hp => by simpa only [mem_insert,mem_singleton] using hp)
        (by decide) (by norm_num) (fun _ => (br.trans (B_anti (by decide) r5)).trans (by norm_num [B]))
      norm_num [weight,B,prod_insert] at h
      linarith
    have e4 : k=4 := by
      by_contra e
      have q : k=2 ∨ k=3 := by omega
      rcases q with rfl|rfl <;> norm_num at eq <;> nlinarith [mul_nonneg (sub_nonneg.mpr global) (sub_nonneg.mpr powBound)]
    subst k
    norm_num at eq
    have lower : 1123/1000 < G S := by
      by_contra! bad
      nlinarith [mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr powBound)]
    have upper : G S < 9/8 := by
      by_contra! bad
      nlinarith [mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr powBound)]
    have no7 : 7∉S := by
      intro hm
      have h := subgain (singleton_subset_iff.mpr hm)
      norm_num [G,gain] at h; unfold G gain at upper; simp only [one_div] at upper; linarith
    have no5 : r≠5 := by
      intro e; subst r
      have h := subgain (singleton_subset_iff.mpr hr)
      norm_num [G,gain] at h; unfold G gain at upper; simp only [one_div] at upper; linarith
    by_cases e : r=11
    · subst r
      have no31 : 31∉S := by
        intro hm
        have h := subgain (T:={11,31}) (S:=S) (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hr hm)
        norm_num [G,gain,prod_insert] at h; unfold G gain at upper; simp only [one_div] at upper; linarith
      have h := bound (K:={127}) (z:=12/11*(501/499))
        (fun p hp cases => by rcases cases with rfl|rfl|rfl; exact (no7 hp).elim; exact (no31 hp).elim; simp)
        (by decide) (by norm_num) (fun _ => by norm_num [beta,weight,B,gain])
      norm_num [weight,B,prod_insert] at h; linarith
    · have h := bound (K:={31,127}) (z:=24/23*(501/499))
        (fun p hp cases => by rcases cases with rfl|rfl|rfl; exact (no7 hp).elim; simp; simp)
        (by decide) (by norm_num) (by
          rintro ⟨t,et⟩
          by_cases eqr : r=23
          · subst r; norm_num [beta,weight,B,gain]
          · have big : 47≤r := by
              by_contra! lt
              have h4 : t<4 := by
                by_contra! ge; have := Nat.pow_le_pow_right (by decide : 0<2) ge; omega
              interval_cases t <;> norm_num at et <;> omega
            exact (br.trans (B_anti (by decide) big)).trans (by norm_num))
      norm_num [weight,B,prod_insert] at h; linarith

  have no_free_forest {W : Finset ℕ} (hs : Supports W) (h : P W ∣ U W) : W=∅ := by
    by_contra ne
    have n := nonempty_iff_ne_empty.mpr ne
    let p := W.max' n
    have hp : p∈W := W.max'_mem n
    have pr := hs p hp
    have dv := (dvd_prod_of_mem (fun q : ℕ => q) hp).trans h
    obtain ⟨q,hq,d⟩ := (pr.1.prime.dvd_finsetProd_iff oddPart).mp dv
    have big := two_mul_le pr.1 pr.2.1 (hs q hq).1 (hs q hq).2.1 (d.trans (Nat.ordCompl_dvd (q+1) 2))
    have hi : q≤p := W.le_max' q hq
    have := pr.1.two_le
    omega

  have saturated {S T : Finset ℕ} {A D : ℕ} (hs : Supports S) (inc : T⊆S)
      (npos : 0<D) (h : A*U S=D*P S) (small : A*U T=D*P T) : S=T := by
    have up : U (S\T)*U T=U S := prod_sdiff inc
    have pp : P (S\T)*P T=P S := prod_sdiff inc
    have nz := mul_pos npos (posP (fun q hm => hs q (inc hm)))
    rw [←up,←pp] at h
    have eq : U (S\T)*(D*P T)=P (S\T)*(D*P T) := by
      calc _ = A*(U (S\T)*U T) := by rw [←small]; ring
           _ = D*(P (S\T)*P T) := h
           _ = _ := by ring
    have empty := no_free_forest (W:=S\T) (fun q hm => hs q (mem_sdiff.mp hm).1) (dvd_of_eq (Nat.eq_of_mul_eq_mul_right nz eq).symm)
    exact Finset.Subset.antisymm (sdiff_eq_empty_iff_subset.mp empty) inc

  let Input (k₀ j a : ℕ) : Prop :=
    k₀ ≤ a ∧ Odd a ∧ 3 ∣ 2 ^ a + 1 ∧ 3 ∣ 2 ^ a + 1 ∧
        (2 ^ a + 1).factorization 3 ≤ j ∧ Squarefree (ordCompl[3] (2 ^ a + 1)) ∧
        ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
          (3 = 3 ∨ (3 ∈ S' ∧ k₀ + 1 ≤ a ∧ S'.card ≤ a - k₀)) ∧
          (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
          ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
          (∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀ ∧
          (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
            2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p

  have first_empty {a k} (hk : 2≤k) (inp : Input k 1 a) : False := by
    obtain ⟨ha,oa,_,_,_,_,S,_,_,_,hs,_,_,bal⟩ := inp
    have h := index_count oa hs (odd_balance oa hs bal) (by decide)
    have ca : a.divisors.card=1 := by
      have pos : 0<a.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,oa.pos.ne'⟩⟩
      omega
    have := (Nat.divisors_card_eq_one_iff a).mp ca
    omega

  have three_class {a k} (hk : 2≤k) (hq : 2^(k-1)<(3:ℕ)^2) (inp : Input k 2 a) :
      k=4 ∧ (a=5 ∨ a=7) := by
    obtain ⟨ha,oa,h3,_,_,_,S,card,_,_,hs,_,_,bal⟩ := inp
    have ob := odd_balance oa hs bal
    have lt := two_small ha hk hq oa hs bal
    have pa := prime_index (by omega) (index_count oa hs ob (by decide))
    have al : a=3 ∨ a=5 ∨ a=7 := by
      have tab : ∀ i∈range 11, Nat.Prime i → Odd i → i=3 ∨ i=5 ∨ i=7 := by decide +kernel
      exact tab a (mem_range.mpr lt) pa oa
    have member {p : ℕ} (pr : p.Prime) (n2 : p≠2) (n3 : p≠3) (hit : p∣(2^a+1)*(∏p∈S, (1+p))) : p∈S := by
      rw [bal] at hit
      rcases pr.dvd_mul.mp hit with d|d
      · rcases pr.dvd_mul.mp d with u|v
        · exact (n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow u))).elim
        · exact (n3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))).elim
      · obtain ⟨q,hq,pq⟩ := (pr.prime.dvd_finsetProd_iff (fun q:ℕ => q)).mp d
        exact (Nat.prime_dvd_prime_iff_eq pr (hs q hq).1).mp pq ▸ hq
    have k4 : k≤4 := by by_contra! big; have := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤k-1 by omega); omega
    rcases al with rfl|rfl|rfl
    · have empty := saturated (T:=∅) hs (empty_subset _) (by decide) ob (by norm_num [U,P])
      simp [empty] at card
    · have h11 := member (p:=11) (by decide) (by decide) (by decide) (dvd_mul_of_dvd_left (by decide) _)
      have eq := saturated (T:={11}) hs (singleton_subset_iff.mpr h11) (by decide) ob (by decide +kernel)
      rw [eq] at bal
      refine ⟨?_,Or.inl rfl⟩
      interval_cases k <;> first | rfl | norm_num [prod_insert] at bal
    · have h43 := member (p:=43) (by decide) (by decide) (by decide) (dvd_mul_of_dvd_left (by decide) _)
      have h11 := member (p:=11) (by decide) (by decide) (by decide) (dvd_mul_of_dvd_right
        ((by decide : 11∣1+43).trans (dvd_prod_of_mem (fun q:ℕ => 1+q) h43)) _)
      have eq := saturated (T:={11,43}) hs (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro h11 h43) (by decide) ob (by decide +kernel)
      rw [eq] at bal
      refine ⟨?_,Or.inr rfl⟩
      interval_cases k <;> first | rfl | norm_num [prod_insert] at bal
  have hi : Input k₀ j a := hin
  refine ⟨fun e => first_empty hk (e ▸ hi), fun e => three_class hk (e ▸ hl) (e ▸ hi), ?_⟩
  obtain ⟨_,oa,_,_,_,_,S,_,_,_,hs,_,_,bal⟩ := hi
  exact index_count oa hs (odd_balance oa hs bal) hj


theorem low_examples :
  let Input (k₀ j a : ℕ) : Prop :=
    k₀ ≤ a ∧ Odd a ∧ 3 ∣ 2 ^ a + 1 ∧ 3 ∣ 2 ^ a + 1 ∧
          (2 ^ a + 1).factorization 3 ≤ j ∧ Squarefree (ordCompl[3] (2 ^ a + 1)) ∧
          ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
            (3 = 3 ∨ (3 ∈ S' ∧ k₀ + 1 ≤ a ∧ S'.card ≤ a - k₀)) ∧
            (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
            ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
            (∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀ ∧
            (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
              2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p
  Input 4 2 5 ∧ Input 4 2 7 := by
  intro Input
  have five_witness : Input 4 2 5 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide +kernel,?_,{11},?_⟩
    · have e : ordCompl[3] (2^5+1)=11 := by decide +kernel
      rw [e]; exact (by decide : Nat.Prime 11).squarefree
    · decide +kernel

  have seven_witness : Input 4 2 7 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide +kernel,?_,{11,43},?_⟩
    · have e : ordCompl[3] (2^7+1)=43 := by decide +kernel
      rw [e]; exact (by decide : Nat.Prime 43).squarefree
    · decide +kernel
  exact ⟨five_witness,seven_witness⟩


set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
theorem binary_scale {k₀ j a : ℕ} (hk : 2 ≤ k₀) (hj : 1 ≤ j)
    (hl : 2^(k₀-1)<3^j) (hin : k₀ ≤ a ∧ Odd a ∧ 3 ∣ 2 ^ a + 1 ∧ 3 ∣ 2 ^ a + 1 ∧
      (2 ^ a + 1).factorization 3 ≤ j ∧ Squarefree (ordCompl[3] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (3 = 3 ∨ (3 ∈ S' ∧ k₀ + 1 ≤ a ∧ S'.card ≤ a - k₀)) ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
        ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀ ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
          2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p) :
    5 ≤ a → k₀ = Nat.log 2 (3^j) ∨ k₀ = Nat.log 2 (3^j)+1 := by
  let Supports (S : Finset ℕ) := ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3

  let gain (p : ℕ) : ℚ := 1 + 1/(p:ℚ)

  let G (S : Finset ℕ) : ℚ := ∏ p ∈ S, gain p

  let oddPart (p : ℕ) := ordCompl[2] (p+1)

  let P (S : Finset ℕ) := ∏ p ∈ S, p

  let U (S : Finset ℕ) := ∏ p ∈ S, oddPart p

  have gain_ge (p : ℕ) : 1 ≤ gain p := by exact le_add_of_nonneg_right (by positivity)

  have posP {S} (h : Supports S) : 0 < P S := prod_pos fun p hp => (h p hp).1.pos

  have odd_balance {a b j : ℕ} {S : Finset ℕ} (oa : Odd a) (hs : Supports S)
      (bal : (2^a+1)*(∏p∈S, (1+p)) = 2^b*3^j*∏p∈S,p) :
      (2^a+1)*U S = 3^j*P S := by
    have strip {u : ℕ} (ou : Odd u) : ordCompl[2] u = u :=
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd u Nat.prime_two).mpr
        (.inr (Nat.not_even_iff_odd.mpr ou ∘ even_iff_two_dvd.mpr))
    have sd : Odd (2^a+1) := by
      have := dvd_pow_self 2 oa.pos.ne'; exact Nat.odd_iff.mpr (by omega)
    have so : Odd (∏p∈S,p) := by
      apply Nat.not_even_iff_odd.mp
      intro he
      obtain ⟨p,hp,h⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp (even_iff_two_dvd.mp he)
      exact (hs p hp).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hs p hp).1).mp h).symm
    have e := congrArg (fun z : ℕ => ordCompl[2] z) bal
    have oddprod : ordCompl[2] (∏p∈S, (1+p)) = ∏p∈S,ordCompl[2] (1+p) := FixedCoreOddLayers.oddPart_prod S (fun p => 1+p)
    rw [Nat.mul_assoc (2^b), Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
        Nat.ordCompl_mul,strip sd,oddprod,strip (((show Odd (3:ℕ) by decide).pow (n:=j)).mul so)] at e
    simpa only [U,P,oddPart,Nat.add_comm 1] using e

  have ratio {a k j : ℕ} {S} (ha : k≤a) (hk : 1≤k) (hs : Supports S)
      (bal : (2^a+1)*(∏p∈S, (1+p))=2^(a+1-k)*3^j*∏p∈S,p) :
      ((2:ℚ)^a+1)*G S*2^(k-1) = 2^a*3^j := by
    have den : (P S:ℚ)≠0 := by exact_mod_cast (posP hs).ne'
    have cross : G S*(P S:ℚ) = ((∏p∈S, (1+p):ℕ):ℚ) := by
      simp only [G,P,gain,Nat.cast_prod,Nat.cast_add,Nat.cast_one,←prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      field_simp [show (p:ℚ)≠0 by exact_mod_cast (hs p hp).1.ne_zero] <;> ring
    have eqn : ((2:ℚ)^a+1)*((∏p∈S,(1+p):ℕ):ℚ)=2^(a+1-k)*3^j*(P S:ℚ) := by exact_mod_cast bal
    rw [←cross,←mul_assoc] at eqn
    have ec := mul_right_cancel₀ den eqn
    rw [ec]
    calc (2:ℚ)^(a+1-k)*3^j*2^(k-1)=2^((a+1-k)+(k-1))*3^j := by rw [pow_add]; ring
         _ = _ := by rw [show a+1-k+(k-1)=a by omega]

  let B (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1)

  let roots (S : Finset ℕ) := S.filter fun q => ∀ p∈S, ¬p∣q+1

  let code (v : ℕ × ℕ) := 2^v.1*3^v.2-1

  let loss (q : ℕ) : ℚ := 2/((q:ℚ)+1)

  let smallGrid : Finset ℕ :=
    (((Ico 1 8) ×ˢ (range 5)).image code).filter fun p => p.Prime ∧ 5≤p

  have table_bound : (∏p∈smallGrid,B p) ≤ 373/100 := by decide +kernel

  have loss_code (i t : ℕ) : loss (code (i,t)) = 2*((1/2:ℚ)^i)*((1/3:ℚ)^t) := by
    have h : 1≤2^i*3^t := Nat.one_le_iff_ne_zero.mpr (by positivity)
    simp [loss,code,Nat.cast_sub h,one_div,inv_pow]
    ring

  have strip_sum (lo z N : ℕ) :
      (∑p∈((Ico lo N ×ˢ Ico z N).image code),loss p) ≤
        2*(((1/2:ℚ)^lo)/(1-1/2))*(((1/3:ℚ)^z)/(1-1/3)) := by
    have lm (p : ℕ) : 0≤loss p := by unfold loss; positivity
    calc _ ≤ ∑ v ∈ Ico lo N ×ˢ Ico z N, loss (code v) := sum_image_le_of_nonneg (fun p _ => lm p)
         _ = 2*(∑i∈Ico lo N,(1/2:ℚ)^i)*(∑t∈Ico z N,(1/3:ℚ)^t) := by
            rw [sum_product]; simp_rw [loss_code,←mul_sum]; rw [←sum_mul,←mul_sum]
         _ ≤ _ := by
            apply mul_le_mul
            · apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
            · exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
            · exact sum_nonneg fun _ _ => by positivity
            · positivity

  have grid_tail (T : Finset ℕ) (sp : ∀p∈T,p.Prime ∧ 5≤p ∧ ∃ i t : ℕ, 1 ≤ i ∧ p+1=2^i*3^t) :
      (∑p∈T\smallGrid,loss p) ≤ 6/256+3/243 := by
    let N := T.sup id + 2
    let A := (Ico 8 N ×ˢ Ico 0 N).image code
    let C := (Ico 1 N ×ˢ Ico 5 N).image code
    have sub : T\smallGrid ⊆ A ∪ C := by
      intro p hp
      obtain ⟨hT,hn⟩ := mem_sdiff.mp hp
      obtain ⟨pr,fl,i,t,ipos,eq⟩ := sp p hT
      have cod : code (i,t)=p := by unfold code; dsimp; omega
      have im : i<N := by
        have := Nat.lt_two_pow_self (n:=i)
        have := Nat.le_mul_of_pos_right (2^i) (by positivity : 0<(3:ℕ)^t)
        have := le_sup (f:=id) hT; dsimp [N] at *; omega
      have tm : t<N := by
        have := Nat.lt_two_pow_self (n:=t)
        have := Nat.pow_le_pow_left (by decide : 2≤3) t
        have := Nat.le_mul_of_pos_left (3^t) (by positivity : 0<(2:ℕ)^i)
        have := le_sup (f:=id) hT; dsimp [N] at *; omega
      by_cases hi : 8 ≤ i
      · exact mem_union_left _ (mem_image.mpr ⟨(i,t),mem_product.mpr ⟨mem_Ico.mpr ⟨hi,im⟩,mem_Ico.mpr ⟨Nat.zero_le _,tm⟩⟩,cod⟩)
      · have ht : 5≤t := by
          by_contra! small
          exact hn (mem_filter.mpr ⟨mem_image.mpr ⟨(i,t),mem_product.mpr ⟨mem_Ico.mpr ⟨ipos,by omega⟩,mem_range.mpr small⟩,cod⟩,pr,fl⟩)
        exact mem_union_right _ (mem_image.mpr ⟨(i,t),mem_product.mpr ⟨mem_Ico.mpr ⟨ipos,im⟩,mem_Ico.mpr ⟨ht,tm⟩⟩,cod⟩)
    have nn (p : ℕ) : 0≤loss p := by unfold loss; positivity
    have first := sum_le_sum_of_subset_of_nonneg (f:=loss) sub (fun p _ _ => nn p)
    have both : ∑p∈A∪C,loss p ≤ (∑p∈A,loss p)+(∑p∈C,loss p) := by
      have u := sum_union_inter (s₁:=A) (s₂:=C) (f:=loss)
      linarith [sum_nonneg (s:=A∩C) (fun p _ => nn p)]
    have e := strip_sum 8 0 N
    have f := strip_sum 1 5 N
    change (∑p∈A,loss p) ≤ _ at e
    change (∑p∈C,loss p) ≤ _ at f
    norm_num at e f ⊢; linarith

  have product_loss (S : Finset ℕ) (h : ∀p∈S,5≤p) :
      1-∑p∈S,loss p ≤ ∏p∈S,(1-loss p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert p S hp ih =>
      have pos : 0≤loss p := by unfold loss; positivity
      have upper : loss p≤1 := by
        have hi : (5:ℚ)≤p := by exact_mod_cast h p (mem_insert_self ..)
        unfold loss; rw [div_le_one (by positivity)]; linarith
      have is := ih (fun q hq => h q (mem_insert_of_mem hq))
      have nn : 0≤∑q∈S,loss q := sum_nonneg fun q _ => by unfold loss; positivity
      rw [sum_insert hp,prod_insert hp]
      nlinarith [mul_le_mul_of_nonneg_left is (sub_nonneg.mpr upper),mul_nonneg pos nn]

  have smooth_bound {T : Finset ℕ} (sp : ∀p∈T,p.Prime ∧ 5≤p ∧ ∃ i t : ℕ,1 ≤ i ∧ p+1=2^i*3^t) :
      (∏p∈T,B p) < 387/100 := by
    let H := T\smallGrid
    let L := T∩smallGrid
    have pos (p : ℕ) (h : 5≤p) : 1≤B p := (gain_ge p).trans (OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.one_add_le_B (by omega))
    have lo : (∏p∈L,B p) ≤ 373/100 := by
      refine (prod_le_prod_of_subset_of_one_le (inter_subset_right (s₁:=T) (s₂:=smallGrid))
        (fun p h => zero_le_one.trans (pos p (mem_filter.mp (mem_inter.mp h).2).2.2)) (fun p h _ => pos p (mem_filter.mp h).2.2)).trans table_bound
    have high (q : ℕ) (h : q∈H) : 5≤q := (sp q (mem_sdiff.mp h).1).2.1
    have hh := product_loss H high
    have tail := grid_tail T sp
    change (∑p∈H,loss p) ≤ _ at tail
    have hp := prod_nonneg (s:=H) (fun p h => zero_le_one.trans (pos p (high p h)))
    have inv : (∏p∈H,(1-loss p))*(∏p∈H,B p)=1 := by
      rw [←prod_mul_distrib]
      apply prod_eq_one
      intro p h
      have p5 : (5:ℚ)≤p := by exact_mod_cast high p h
      unfold loss B; field_simp [show (p:ℚ)+1≠0 by linarith,show (p:ℚ)-1≠0 by linarith]; ring
    have hi : (∏p∈H,B p) ≤ 1/(1-6/256-3/243) := by
      have base : 1-6/256-3/243 ≤ ∏p∈H,(1-loss p) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right base hp]
    have split : (∏p∈H,B p)*(∏p∈L,B p)=∏p∈T,B p := by
      simpa only [H,L,sdiff_inter_self_left] using prod_sdiff (f:=B) (inter_subset_left (s₁:=T) (s₂:=smallGrid))
    rw [←split]; exact (mul_le_mul hi lo (prod_nonneg (fun p h => zero_le_one.trans (pos p (mem_filter.mp (mem_inter.mp h).2).2.2))) (by norm_num)).trans_lt (by norm_num)

  let Input (k₀ j a : ℕ) : Prop :=
    k₀ ≤ a ∧ Odd a ∧ 3 ∣ 2 ^ a + 1 ∧ 3 ∣ 2 ^ a + 1 ∧
        (2 ^ a + 1).factorization 3 ≤ j ∧ Squarefree (ordCompl[3] (2 ^ a + 1)) ∧
        ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
          (3 = 3 ∨ (3 ∈ S' ∧ k₀ + 1 ≤ a ∧ S'.card ≤ a - k₀)) ∧
          (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
          ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
          (∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀ ∧
          (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
            2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p

  have uniform_gain {S : Finset ℕ} {a b j : ℕ} (oa : Odd a) (hs : Supports S)
      (bal : (2^a+1)*(∏p∈S,(1+p))=2^b*3^j*∏p∈S,p) : G S < 387/100 := by
    have eq := odd_balance oa hs bal
    have cap : U S ∣ 3^j*P S := eq ▸ dvd_mul_left _ _
    have out (p : ℕ) (hm : p∈S) : p.Prime ∧ p≠2 ∧ ¬p∣3^j :=
      ⟨(hs p hm).1,(hs p hm).2.1, fun d => (hs p hm).2.2 ((Nat.prime_dvd_prime_iff_eq (hs p hm).1 Nat.prime_three).mp ((hs p hm).1.dvd_of_dvd_pow d))⟩
    have primes (p : ℕ) (h : p∈S) := (show p.Prime ∧ p≠2 from ⟨(hs p h).1,(hs p h).2.1⟩)
    have tree := Core19181Reflection.root_product primes (Sparse139.unique_consumers out cap)
    have sp (p : ℕ) (hp : p∈roots S) : p.Prime ∧ 5≤p ∧ ∃ i t : ℕ, 1 ≤ i ∧ p+1=2^i*3^t := by
      obtain ⟨hm,hl⟩ := mem_filter.mp hp
      obtain ⟨lo,d,eq'⟩ := Core19181Capacity.root_form cap primes hm hl
      obtain ⟨t,_,et⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp d
      have ne4 : p≠4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ (hs p hm).1)
      refine ⟨(hs p hm).1,by have := (hs p hm).1.two_le; have := (hs p hm).2; omega,_,t,lo,?_⟩
      rwa [et] at eq'
    have same : (∏p∈roots S,(1+2/((p:ℚ)-1)))=∏p∈roots S,B p := by
      refine prod_congr rfl (fun p h => ?_)
      have hi : (5:ℚ)≤p := by exact_mod_cast (sp p h).2.1
      unfold B; field_simp [show (p:ℚ)-1≠0 by linarith]; ring
    change G S ≤ ∏p∈roots S,(1+2/((p:ℚ)-1)) at tree
    rw [same] at tree
    exact tree.trans_lt (smooth_bound sp)

  have band {a k j : ℕ} (hk : 2≤k) (hlt : 2^(k-1)<3^j) (ha : 5≤a) (inp : Input k j a) :
      k=Nat.log 2 (3^j) ∨ k=Nat.log 2 (3^j)+1 := by
    obtain ⟨ka,oa,_,_,_,_,S,_,_,_,hs,_,_,bal⟩ := inp
    have rb := ratio ka (by omega) hs bal
    have ub := uniform_gain oa hs bal
    let u : ℚ := 2^a
    let v : ℚ := 2^(k-1)
    have up : 32≤u := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
    have vp : 0<v := by dsimp [v]; positivity
    have est : (u+1)*G S < 4*u := by
      nlinarith [mul_lt_mul_of_pos_left ub (by linarith : 0<u+1)]
    change (u+1)*G S*v = u*3^j at rb
    have bound : (3:ℚ)^j<4*v := by
      have := mul_lt_mul_of_pos_right est vp
      rw [rb] at this
      apply (mul_lt_mul_iff_right₀ (by linarith : 0<u)).mp
      calc u*3^j < 4*u*v := this
           _ = u*(4*v) := by ring
    have e : 4*v = (2:ℚ)^(k+1) := by
      dsimp [v]; rw [show k+1=(k-1)+2 by omega,pow_add]; ring
    rw [e] at bound
    have natbound : 3^j < (2:ℕ)^(k+1) := by exact_mod_cast bound
    have hi := Nat.log_lt_of_lt_pow (by positivity : (3:ℕ)^j≠0) natbound
    have lo := Nat.le_log_of_pow_le (by decide : 1<2) hlt.le
    omega
  exact fun ha => band hk hl ha hin


/-- Finiteness at the lower remaining binary scale. -/
def H1 : Prop :=
  ∀ j : ℕ, 3 ≤ j →
    let k₀ := Nat.log 2 (3^j)
    {a : ℕ | 5 ≤ a ∧ a.divisors.card ≤ j ∧
      k₀ ≤ a ∧ Odd a ∧ 3 ∣ 2 ^ a + 1 ∧ 3 ∣ 2 ^ a + 1 ∧
      (2 ^ a + 1).factorization 3 ≤ j ∧ Squarefree (ordCompl[3] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (3 = 3 ∨ (3 ∈ S' ∧ k₀ + 1 ≤ a ∧ S'.card ≤ a - k₀)) ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
        ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀ ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
          2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p}.Finite

/-- Finiteness at the upper remaining binary scale. -/
def H2 : Prop :=
  ∀ j : ℕ, 3 ≤ j →
    let k₀ := Nat.log 2 (3^j) + 1
    {a : ℕ | 5 ≤ a ∧ a.divisors.card ≤ j ∧
      k₀ ≤ a ∧ Odd a ∧ 3 ∣ 2 ^ a + 1 ∧ 3 ∣ 2 ^ a + 1 ∧
      (2 ^ a + 1).factorization 3 ≤ j ∧ Squarefree (ordCompl[3] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (3 = 3 ∨ (3 ∈ S' ∧ k₀ + 1 ≤ a ∧ S'.card ≤ a - k₀)) ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
        ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀ ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
          2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p}.Finite

/-- Both residual statements also follow from the original branch. -/
theorem converse (all : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H2_R1.H1) : H1 ∧ H2 := by
  have bounds {j : ℕ} (hj : 3 ≤ j) :
      4 ≤ Nat.log 2 (3^j) ∧ 2^(Nat.log 2 (3^j)) < 3^j := by
    have large : 27 ≤ (3:ℕ)^j := Nat.pow_le_pow_right (by decide : 0<3) hj
    have m4 := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^4 ≤ (3:ℕ)^j by omega)
    refine ⟨m4,lt_of_le_of_ne (Nat.pow_log_le_self _ (by positivity)) ?_⟩
    intro eq
    have div : 2 ∣ (3:ℕ)^j := eq ▸ dvd_pow_self 2 (by omega : Nat.log 2 (3^j) ≠ 0)
    exact ((by decide : Odd (3:ℕ)).pow (n:=j)).not_two_dvd_nat div
  constructor
  · intro j hj
    obtain ⟨m4,strict⟩ := bounds hj
    have h := (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le (Nat.log 2 (3^j)) 1)).trans_lt strict
    exact (all _ j (by omega) (by omega) h).subset (fun _ hit => hit.2.2)
  · intro j hj
    obtain ⟨m4,strict⟩ := bounds hj
    exact (all (Nat.log 2 (3^j)+1) j (by omega) (by omega) (by simpa using strict)).subset (fun _ hit => hit.2.2)


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H2_R1.H1 := by
  intro lower upper k j hk hj hl
  by_cases small : j ≤ 2
  · apply (Set.finite_Iic 7).subset
    intro a ha
    obtain ⟨h1,h2,_⟩ := low_budget hk hj hl ha
    rcases (show j=1 ∨ j=2 by omega) with e|e
    · exact (h1 e).elim
    · rcases (h2 e).2 with rfl|rfl <;> decide
  · have big : 3≤j := by omega
    apply ((Set.finite_Iic 4).union ((lower j big).union (upper j big))).subset
    intro a ha
    by_cases h : a≤4
    · exact Or.inl h
    · have ge : 5≤a := by omega
      have count := (low_budget hk hj hl ha).2.2
      rcases binary_scale hk hj hl ha ge with e|e
      · exact Or.inr (Or.inl (by subst k; exact ⟨ge,count,ha⟩))
      · exact Or.inr (Or.inr (by subst k; exact ⟨ge,count,ha⟩))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H2_R1_H1_R1
