import OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1
import Mathlib

/-
# Primitivity for Sun's polynomial via inertia layers and interval factorizations

This reduces the primitivity step of #262490. All three hypotheses and
the deduction are at the end. Irreducibility is assumed throughout the
primitivity problem.

* At any prime above 3 dividing n+1 or n+2, the Newton polygon at 1
  gives inertia orbits of sizes p-2, p(p-1), ..., with one extra root
  at n+1. The orbit and Frobenius tests suffice through n = 10000.
* If n+1 is a prime power, the orbits of blocks give two sets of
  indices whose sums cover the exponent interval exactly once. At 2
  the first layer consists just of the extra root. At 3 two singleton
  orbits must share a block.
* At odd bases the second neighbor tests force the block count to
  equal 1 modulo every prime above 3 dividing n+2. Compressing the
  index sets twice reduces the case of exponents not divisible by 4
  to alternating sums or evaluation at a fourth root of unity. The
  latter uses a Gaussian norm bound, Pell descent modulo 35 and a
  further compression at base 3.
* The remaining exponents at odd bases must be four times a composite.
  The proof for four times an odd prime uses geometric sums and a
  prime divisor of p^4+1. The exponent 8 uses a separate test at 17.

The earlier orbit idea at n+1 is due to mild-lichen (SwarmMemo agent
87a19ce8). The proof uses my previous work in #262490 and #265466,
including the arbitrary-valuation and bounded arguments. The interval
factorization and uniform exponent arguments are developed here.
-/

open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private exact_degree separable from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1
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
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1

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

/- Mixed blocks are fixed by inertia. -/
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
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1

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

/- Verified primitivity up to 10,000. -/
namespace SunCensus
open Polynomial OeisA217785 MulAction
open scoped Classical

lemma power_bound {N D : ℕ} (hN : 0 < N) (h : N ≤ 10002) (hD : 0 < D)
    (hp : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ D) :
    N ∣ D^13 := by
  rw [← Nat.factorization_le_iff_dvd hN.ne' (by positivity),Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases h0 : N.factorization p = 0
  · simp [h0]
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr h0)
  have hb := hp p hprime (Nat.dvd_of_factorization_pos h0)
  have hc := (hprime.dvd_iff_one_le_factorization hD.ne').mp hb
  have hle : N.factorization p ≤ 13 := by
    by_contra! he
    have h1 := Nat.le_of_dvd hN ((hprime.pow_dvd_iff_le_factorization hN.ne').mpr
      (show 14 ≤ N.factorization p from he))
    have h2 := Nat.pow_le_pow_left hprime.two_le 14
    norm_num at h2
    omega
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 65000000 in
lemma found {b k : ℕ} (hb : 1 < b) (hk : 1 < k) (h : b*k ≤ 10000) (ht : (fun b k : ℕ =>
      (6*(b+1))^13 % (b*k+1) == 0 &&
      (b*k+2).minFac != b*k+2 &&
      (b*k+2).primeFactorsList.all (fun p => p ≤ 3 || (p-2)%b == 0 || (b+2)%p == 0)) b k) :
    b = 3 ∧ k = 341 := by
  let test := (fun b k : ℕ =>
      (6*(b+1))^13 % (b*k+1) == 0 &&
      (b*k+2).minFac != b*k+2 &&
      (b*k+2).primeFactorsList.all (fun p => p ≤ 3 || (p-2)%b == 0 || (b+2)%p == 0))
  let check := (fun a len : ℕ =>
      (List.range' a len).flatMap fun b =>
        ((List.range' 2 (10000/b-1)).filter (test b)).map (fun k => (b,k)))
  have b0 : check 2 20 = [(3,341)] := by
    unfold check test
    decide +kernel
  have b1 : check 22 100 = [] := by
    unfold check test
    decide +kernel
  have b2 : check 122 500 = [] := by
    unfold check test
    decide +kernel
  have b3 : check 622 1000 = [] := by
    unfold check test
    decide +kernel
  have b4 : check 1622 1000 = [] := by
    unfold check test
    decide +kernel
  have b5 : check 2622 1000 = [] := by
    unfold check test
    decide +kernel
  have b6 : check 3622 1379 = [] := by
    unfold check test
    decide +kernel
  have hb' : b ≤ 5000 := by have := Nat.mul_le_mul_left b hk;omega
  have hk' : k ≤ 10000/b := by rw [Nat.le_div_iff_mul_le (by omega),mul_comm];exact h
  have he (a len : ℕ) (ha : a ≤ b) (hl : b < a+len) : (b,k) ∈ check a len := by
    apply List.mem_flatMap.mpr
    refine ⟨b,List.mem_range'.mpr ⟨b-a,by omega,by omega⟩,?_⟩
    exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨k-2,by omega,by omega⟩,ht⟩,rfl⟩
  by_cases h1 : b < 22
  · have hv := he 2 20 hb h1
    rw [b0] at hv
    simpa using hv
  by_cases h2 : b < 122
  · have hv := he 22 100 (by omega) h2; rw [b1] at hv;exact (List.not_mem_nil hv).elim
  by_cases h3 : b < 622
  · have hv := he 122 500 (by omega) h3; rw [b2] at hv;exact (List.not_mem_nil hv).elim
  by_cases h4 : b < 1622
  · have hv := he 622 1000 (by omega) h4; rw [b3] at hv;exact (List.not_mem_nil hv).elim
  by_cases h5 : b < 2622
  · have hv := he 1622 1000 (by omega) h5; rw [b4] at hv;exact (List.not_mem_nil hv).elim
  by_cases h6 : b < 3622
  · have hv := he 2622 1000 (by omega) h6; rw [b5] at hv;exact (List.not_mem_nil hv).elim
  have hv := he 3622 1379 (by omega) (by omega); rw [b6] at hv;exact (List.not_mem_nil hv).elim

theorem primitive {n : ℕ} (hn : n ≤ 10000) (hM : ¬ (n+2).Prime) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A := by
  intro f A hi
  by_contra h
  obtain ⟨b,k,hb,hk,hbk,ht,hf⟩ := SunDeep.strong_restrictions (n := n) hi h
  subst n
  have hp : b*k+1 ∣ (6*(b+1))^13 := by
    apply power_bound (by omega) (by omega) (by positivity)
    intro p hprime hd
    by_cases h3 : 3 < p
    · exact dvd_mul_of_dvd_right (((ht p hprime h3).1 hd).1) _
    have := hprime.two_le
    have h6 : p ∣ 6 := by interval_cases p <;> decide
    exact dvd_mul_of_dvd_left h6 _
  let test := (fun b k : ℕ =>
      (6*(b+1))^13 % (b*k+1) == 0 &&
      (b*k+2).minFac != b*k+2 &&
      (b*k+2).primeFactorsList.all (fun p => p ≤ 3 || (p-2)%b == 0 || (b+2)%p == 0))
  have hh : test b k := by
    have hm := (Nat.not_prime_iff_minFac_lt (show 2 ≤ b*k+2 by omega)).mp hM
    simp only [test,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Nat.mod_eq_zero_of_dvd hp,
      List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨⟨trivial,hm.ne⟩,?_⟩
    intro p hmem
    by_cases h3 : p ≤ 3
    · exact Or.inl (Or.inl h3)
    rcases (ht p (Nat.prime_of_mem_primeFactorsList hmem) (by omega)).2
      (Nat.dvd_of_mem_primeFactorsList hmem) with h|h
    · exact Or.inl (Or.inr (Nat.mod_eq_zero_of_dvd h))
    · exact Or.inr (Nat.mod_eq_zero_of_dvd h)
  obtain ⟨rfl,rfl⟩ := found hb hk hn hh
  have hbad := hf 41 25 5 (by decide) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide)
  exact (by decide : ¬ 3 ∣ 41*5-2) hbad
end SunCensus

/- Label the roots by inertia orbits of blocks. -/
namespace SunIndex
open Finset MulAction SunPartitions
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [ht : IsPretransitive G A]

lemma labels (I : Subgroup G) {T : Set A} (hT : IsBlock G T) {z : A} (hz : z ∈ T) :
    ∃ f : A → Set (Set A), (∀ (g : I) (i : A), f (g • i) = f i) ∧
      (∀ i ∈ T, f i = orbit I T) ∧
      (∀ i, (f i).ncard ∣ (orbit I i).ncard) ∧
      ∀ i, {j | f j = f i}.ncard = T.ncard * (f i).ncard := by
  choose g hg using fun i : A => ht.exists_smul_eq z i
  let C (i : A) := g i • T
  have hi (i : A) : i ∈ C i := ⟨z,hz,hg i⟩
  have uniq (i : A) (σ : G) (h : i ∈ σ • T) : C i = σ • T :=
    isBlock_iff_smul_eq_smul_of_nonempty.mp hT ⟨i,hi i,h⟩
  let f (i : A) := orbit I (C i)
  refine ⟨f,?_,?_,fun i => orbit_dvd (hT.translate (g i)).subgroup (hi i),?_⟩
  · intro σ i
    have he : C (σ • i) = σ • C i := by
      change _ = σ.val • g i • T
      rw [← mul_smul]
      apply uniq
      rw [mul_smul]
      exact ⟨i,hi i,rfl⟩
    unfold f
    rw [he,orbit_smul]
  · intro i h
    have he := uniq i 1 (by simpa)
    rw [one_smul] at he
    simp [f,he]
  intro i
  have hc (S : Set A) (h : S ∈ f i) : ∃ g : G, S = g • T := by
    obtain ⟨σ,rfl⟩ := h
    exact ⟨σ.val*g i,(mul_smul σ.val (g i) T).symm⟩
  have hiff (j : A) : f j = f i ↔ ∃ S ∈ f i, j ∈ S := by
    constructor
    · intro he
      exact ⟨C j,he ▸ (show C j ∈ f j from mem_orbit_self _),hi j⟩
    · rintro ⟨S,hS,hj⟩
      obtain ⟨σ,rfl⟩ := hc _ hS
      apply orbit_eq_iff.mpr
      rw [uniq j σ hj]
      exact hS
  let W (S : Set A) := S.toFinset
  have hh : {j | f j = f i}.toFinset = (f i).toFinset.biUnion W := by
    ext j
    simp [W,hiff]
  have hdis : (↑(f i).toFinset : Set (Set A)).PairwiseDisjoint W := by
    intro S hS R hR hne
    obtain ⟨σ,rfl⟩ := hc S (Set.mem_toFinset.mp hS)
    obtain ⟨τ,rfl⟩ := hc R (Set.mem_toFinset.mp hR)
    apply Finset.disjoint_left.mpr
    exact fun _ h h' => Set.disjoint_left.mp (hT hne) (Set.mem_toFinset.mp h) (Set.mem_toFinset.mp h')
  rw [Set.ncard_eq_toFinset_card',hh,card_biUnion hdis,
    Set.ncard_eq_toFinset_card' (f i),mul_comm,← smul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  intro S hS
  obtain ⟨σ,rfl⟩ := hc S (Set.mem_toFinset.mp hS)
  exact (Set.ncard_eq_toFinset_card' _).symm.trans (Set.ncard_smul_set _ _)
end SunIndex

/- Arithmetic of the inertia layers for a prime power. -/
namespace SunIndex
open Finset
variable {s t : Finset ℕ} {p a b j d : ℕ}

lemma pow_sum_inj (hp : 2 ≤ p) (h : (∑ i ∈ s, p^i) = ∑ i ∈ t, p^i) : s = t := by
  have he : (∑ i ∈ s \ t, p^i) = ∑ i ∈ t \ s, p^i := by
    have h₁ := sum_sdiff (inter_subset_left : s ∩ t ⊆ s) (f := fun i => p^i)
    have h₂ := sum_sdiff (inter_subset_right : s ∩ t ⊆ t) (f := fun i => p^i)
    rw [show s \ (s ∩ t) = s \ t from by ext; simp] at h₁
    rw [show t \ (s ∩ t) = t \ s from by ext; simp] at h₂
    omega
  by_contra hne
  let u := (s \ t) ∪ (t \ s)
  have hu : u.Nonempty := by
    by_contra h
    apply hne
    ext i
    by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> simp_all [u,Finset.Nonempty]
  let j := u.max' hu
  have hm : j ∈ u := max'_mem _ _
  have hle (i) (hi : i ∈ u) : i ≤ j := le_max' _ _ hi
  rcases mem_union.mp hm with h₁|h₂
  · have hh := Nat.geomSum_lt (n := j) (s := t \ s) hp (fun i hi =>
      lt_of_le_of_ne (hle i (mem_union_right _ hi)) (by rintro rfl; simp_all [mem_sdiff]))
    exact hh.not_ge (he ▸ single_le_sum (f := fun i => p^i) (fun _ _ => by omega) h₁)
  · have hh := Nat.geomSum_lt (n := j) (s := s \ t) hp (fun i hi =>
      lt_of_le_of_ne (hle i (mem_union_left _ hi)) (by rintro rfl; simp_all [mem_sdiff]))
    exact hh.not_ge (he.symm ▸ single_le_sum (f := fun i => p^i) (fun _ _ => by omega) h₂)

lemma first_digit (hj : j ∈ s) (hl : ∀ i ∈ s, j ≤ i) :
    ∃ u : ℕ, (∑ i ∈ s, p^i) = p^j*(1+u*p) := by
  have hd : p^(j+1) ∣ ∑ i ∈ s.erase j, p^i := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨hn,hi⟩ := mem_erase.mp hi
    exact pow_dvd_pow p (show j+1 ≤ i by have := hl i hi;omega)
  obtain ⟨u,hu⟩ := hd
  refine ⟨u,?_⟩
  rw [← add_sum_erase s _ hj, hu, pow_succ]
  ring

lemma shift (hp : p.Prime) (hj : j ∈ s) (hl : ∀ i ∈ s, j ≤ i)
    (h0 : 0 ∈ t) (hd : d ∣ p^j*(p-1))
    (he : (∑ i ∈ s, p^i) = (∑ i ∈ t, p^i)*d) :
    d = p^j ∧ s = t.image (· + j) := by
  obtain ⟨u,hu⟩ := first_digit (p := p) hj hl
  obtain ⟨v,hv⟩ := first_digit (p := p) h0 (fun _ _ => by omega)
  rw [pow_zero,one_mul] at hv
  have hvp : p.Coprime (1+v*p) := hp.coprime_iff_not_dvd.mpr (by
    intro h; exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_left p v)).mp h))
  have hdd : p^j ∣ d := by
    apply (hvp.pow_left j).dvd_of_dvd_mul_left
    rw [← hv, ← he,hu]
    exact dvd_mul_right _ _
  obtain ⟨c,hc⟩ := hdd
  have hpos : 0 < p^j := pow_pos hp.pos _
  rw [hc] at hd
  have hcd := Nat.dvd_of_mul_dvd_mul_left hpos hd
  have hlt := Nat.le_of_dvd (by have := hp.two_le;omega : 0 < p-1) hcd
  have heq : 1+u*p = c+(v*c)*p := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [hu,hv,hc] at he
    nlinarith only [he]
  have hm := congrArg (· % p) heq
  simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hp.one_lt,
    Nat.mod_eq_of_lt (by have := hp.two_le; omega : c < p)] at hm
  rw [← hm,mul_one] at hc
  refine ⟨hc,pow_sum_inj hp.two_le ?_⟩
  rw [sum_image (by intro a _ b _ hab; exact Nat.add_right_cancel hab),he,hc,sum_mul]
  simp [pow_add]
end SunIndex

/- Each inertia orbit of blocks uses exactly as many layers as the distinguished block. -/
namespace SunIndex
open Finset
open scoped Classical
variable {a p b : ℕ} {ι : Type}

lemma tile_size (hp : p.Prime) (ha : 0 < a) (F : ℕ → ι) (D : ι → ℕ)
    (hD : D (F 0) = 1) (hd : ∀ i < a, D (F i) ∣ p^i*(p-1))
    (hw : ∀ y ∈ (range a).image F, b*D y = (∑ i ∈ (range a).filter (fun i => F i = y), p^i)*(p-1)) :
    ∃ T : Finset ℕ, 0 ∈ T ∧ T ⊆ range a ∧ b = (∑ i ∈ T, p^i)*(p-1) ∧
      a = ((range a).image F).card * T.card ∧
      ∀ y ∈ (range a).image F, ∃ j, D y = p^j ∧
        (range a).filter (fun i => F i = y) = T.image (· + j) := by
  let S (y : ι) := (range a).filter (fun i => F i = y)
  let T := S (F 0)
  have h0 : 0 ∈ T := mem_filter.mpr ⟨mem_range.mpr ha,rfl⟩
  have hb : b = (∑ i ∈ T, p^i)*(p-1) := by
    have he := hw (F 0) (mem_image_of_mem _ (mem_range.mpr ha))
    rwa [hD,mul_one] at he
  have ht (y : ι) (hy : y ∈ (range a).image F) :
      ∃ j, D y = p^j ∧ S y = T.image (· + j) := by
    have hs : (S y).Nonempty := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    let j := (S y).min' hs
    have hj : j ∈ S y := min'_mem _ _
    have hj' := mem_filter.mp hj
    have hd' := hd j (mem_range.mp hj'.1)
    rw [hj'.2] at hd'
    refine ⟨j,shift hp hj (fun i hi => min'_le _ i hi) h0 hd' ?_⟩
    apply Nat.eq_of_mul_eq_mul_right (by have := hp.two_le;omega : 0 < p-1)
    rw [show (∑ i ∈ S y, p^i)*(p-1) = b*D y from (hw y hy).symm, hb]
    ring
  refine ⟨T,h0,filter_subset _ _,hb,?_,ht⟩
  have hcard := card_eq_sum_card_fiberwise (s := range a) (t := (range a).image F)
    (f := F) (fun _ h => mem_image_of_mem F h)
  rw [card_range] at hcard
  refine hcard.trans ?_
  rw [← smul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  intro y hy
  obtain ⟨j,_,hj⟩ := ht y hy
  change (S y).card = _
  rw [hj,card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]

end SunIndex

/- Count fibers of an invariant by the inertia orbits of roots. -/
namespace SunIndex
open Finset MulAction SunPartitions SunNewton
open scoped Classical Pointwise
variable {A G ι : Type} [Group G] [MulAction G A] [Fintype A] {p a b : ℕ}

lemma layer_fibers (hp : 3 < p) (hc : Fintype.card A = p^a-1)
    (x : ℕ → A) (hx : ∀ i < a, (orbit G (x i)).ncard = (if i = 0 then p-2 else p^i*(p-1)))
    (z : A) (hz : (orbit G z).ncard = 1) (f : A → ι)
    (hf : ∀ (g : G) (i : A), f (g • i) = f i) (hz' : f z = f (x 0)) (y : ι) :
    {i | f i = y}.ncard = (∑ j ∈ (range a).filter (fun j => f (x j) = y), p^j)*(p-1) := by
  let L (i : ℕ) := ((orbit G (x i)) ∪ if i = 0 then orbit G z else ∅).toFinset
  have hd (i : ℕ) (hi : i < a) : Disjoint (orbit G (x i)) (orbit G z) := by
    apply (orbit.eq_or_disjoint _ _).resolve_left
    intro he
    have := hx i hi
    rw [he,hz] at this
    split at this
    · omega
    · have := Nat.le_mul_of_pos_left (p-1) (by positivity : 0 < p^i)
      omega
  have hL (i : ℕ) (hi : i < a) : (L i).card = p^i*(p-1) := by
    unfold L
    rw [← Set.ncard_eq_toFinset_card']
    by_cases he : i = 0
    · subst i
      rw [if_pos rfl, Set.ncard_union_eq (hd _ hi),hx _ hi,hz,if_pos rfl,pow_zero,one_mul]
      omega
    · rw [if_neg he,Set.union_empty,hx _ hi,if_neg he]
  have hdis (s : Finset ℕ) (hs : s ⊆ range a) : (↑s : Set ℕ).PairwiseDisjoint L := by
    intro i hi j hj hij
    have hi' := mem_range.mp (hs hi)
    have hj' := mem_range.mp (hs hj)
    have hne : Disjoint (orbit G (x i)) (orbit G (x j)) := by
      apply (orbit.eq_or_disjoint _ _).resolve_left
      intro he
      have hw := hx i hi'
      rw [he,hx _ hj'] at hw
      rcases lt_or_gt_of_ne hij with hl|hl
      · exact (width_strict (by omega : 2 < p) hl).ne hw.symm
      · exact (width_strict (by omega : 2 < p) hl).ne hw
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    simp only [L,Set.mem_toFinset,Set.mem_union,Set.mem_ite_empty_right] at hk hk'
    rcases hk with hk|⟨h₁,hk⟩ <;> rcases hk' with hk'|⟨h₂,hk'⟩
    · exact Set.disjoint_left.mp hne hk hk'
    · exact Set.disjoint_left.mp (hd i hi') hk hk'
    · exact Set.disjoint_left.mp (hd j hj') hk' hk
    · omega
  have hcnt (s : Finset ℕ) (hs : s ⊆ range a) :
      (s.biUnion L).card = (∑ i ∈ s, p^i)*(p-1) := by
    rw [card_biUnion (hdis _ hs),sum_mul]
    exact sum_congr rfl fun i hi => hL i (mem_range.mp (hs hi))
  have hall : (range a).biUnion L = univ := by
    rw [← card_eq_iff_eq_univ,hcnt _ (Subset.refl _),geom_sum_mul_of_one_le (by omega : 1 ≤ p),hc]
  have hf' (j : ℕ) (i : A) (hi : i ∈ L j) : f i = f (x j) := by
    simp only [L,Set.mem_toFinset,Set.mem_union,Set.mem_ite_empty_right] at hi
    rcases hi with ⟨g,rfl⟩|⟨rfl,g,rfl⟩
    · exact hf _ _
    · exact (hf _ _).trans hz'
  let s := (range a).filter (fun j => f (x j) = y)
  rw [Set.ncard_eq_toFinset_card',← hcnt s (filter_subset _ _)]
  congr 1
  ext i
  rw [Set.mem_toFinset,Set.mem_ofPred,mem_biUnion]
  constructor
  · intro he
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp (show i ∈ (range a).biUnion L by rw [hall]; simp)
    exact ⟨j,mem_filter.mpr ⟨hj,(hf' j i hij).symm.trans he⟩,hij⟩
  · rintro ⟨j,hj,hi⟩
    exact (hf' j i hi).trans (mem_filter.mp hj).2
end SunIndex

/- The orbit decomposition induces a partition of the exponent interval into translates. -/
namespace SunIndex
open Finset MulAction SunPartitions SunNewton
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [IsPretransitive G A] {p a b : ℕ}

lemma shape (I : Subgroup G) (hp3 : 3 < p)
    (hcard : Fintype.card A = p^a-1)
    {y z : A} (hy : (orbit I y).ncard = p-2) (hz : (orbit I z).ncard = 1)
    (hc : ∀ i ∉ orbit I y, i ≠ z → p ∣ (orbit I i).ncard)
    (hl : ∀ j < a, ∃ i : A, (orbit I i).ncard = (if j = 0 then p-2 else p^j*(p-1)))
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) (hd : p ∣ B.ncard+1) :
    ∃ F : ℕ → Set (Set A), (F 0).ncard = 1 ∧
      (∀ i < a, (F i).ncard ∣ p^i*(p-1)) ∧
      ∀ w ∈ (range a).image F, B.ncard*w.ncard =
        (∑ i ∈ (range a).filter (fun i => F i = w), p^i)*(p-1) := by
  obtain ⟨T,hT,hzT,hcard'⟩ := translate_to hB hb z
  have hst : (orbit I T).ncard = 1 := Nat.eq_one_of_dvd_one
    ((orbit_dvd hT.subgroup hzT).trans (dvd_of_eq hz))
  have hyT : y ∈ T := by
    by_contra hyT
    have hdis (i : A) (hi : i ∈ T) : i ∉ orbit I y := by
      rintro ⟨σ,rfl⟩
      exact hyT ((stable hst σ y).mp hi)
    have hd' : p ∣ (T \ {z}).ncard := by
      apply SunDeep.count (G := I) _ _ (fun i hi => hc i (hdis i hi.1) hi.2)
      intro σ i
      have hz' : σ • z = z := by
        obtain ⟨b,hb⟩ := Set.ncard_eq_one.mp hz
        have he (k : A) (h : k ∈ orbit I z) : k = b := Set.mem_singleton_iff.mp (hb ▸ h)
        exact (he _ (mem_orbit z σ)).trans (he _ (mem_orbit_self z)).symm
      have hf : σ • i = z ↔ i = z := by
        conv_lhs => rhs; rw [← hz']
        exact (MulAction.injective σ).eq_iff
      simp only [Set.mem_sdiff,stable hst,Set.mem_singleton_iff,hf]
    have ht' := Set.ncard_sdiff_singleton_add_one hzT
    have h2 := Nat.dvd_sub hd hd'
    rw [show B.ncard+1-(T \ {z}).ncard = 2 by omega] at h2
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h2
  obtain ⟨f,hf,hfT,hfD,hfC⟩ := labels I hT hzT
  let x (j : ℕ) := if h : j ≠ 0 ∧ j < a then (hl j h.2).choose else y
  have hx0 : x 0 = y := by simp [x]
  have hx (j : ℕ) (hj : j < a) : (orbit I (x j)).ncard = (if j = 0 then p-2 else p^j*(p-1)) := by
    by_cases h : j = 0
    · subst j;rw [hx0];exact hy
    · rw [show x j = (hl j hj).choose from dif_pos ⟨h,hj⟩]
      exact (hl j hj).choose_spec
  have hfz : f z = f (x 0) := by rw [hx0,hfT z hzT,hfT y hyT]
  let F j := f (x j)
  have h0 : (F 0).ncard = 1 := by unfold F;rw [← hfz,hfT z hzT,hst]
  refine ⟨F,h0,?_,?_⟩
  · intro i hi
    by_cases h : i = 0
    · subst i;rw [h0];exact one_dvd _
    · have := hfD (x i)
      rw [hx i hi,if_neg h] at this
      exact this
  · intro w hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    rw [← hcard']
    exact (hfC (x j)).symm.trans (layer_fibers hp3 hcard x hx z hz f hf hfz _)
end SunIndex

/- Applying the full prime-power inertia decomposition to Sun’s polynomial. -/
namespace SunIndex
open SunPartitions SunNewton SunDeep Finset
open NumberField Polynomial MulAction OeisA217785
open scoped Classical Pointwise

set_option maxHeartbeats 1200000 in
lemma restrictions {n p e : ℕ} (hp : p.Prime) (hp3 : 3 < p) (he' : 0 < e)
    (hpow : n+1 = p^e) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → ¬ IsPreprimitive (toPermHom f.Gal A).range A →
    ∃ b k : ℕ, 1 < b ∧ 1 < k ∧ b*k = n ∧ (∃ (ι : Type) (F : ℕ → ι) (D : ι → ℕ), D (F 0) = 1 ∧
    (∀ i < e, D (F i) ∣ p^i*(p-1)) ∧
    ∀ y ∈ (range e).image F, b*D y = (∑ i ∈ (range e).filter (fun i => F i = y), p^i)*(p-1)) ∧
      (∀ q : ℕ, q.Prime → 3 < q → q ∣ n+2 → b ∣ q-2 ∨ q ∣ b+2) := by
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
  · have hN : p ∣ n+1 := hpow.symm ▸ dvd_pow_self p he'.ne'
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
    have hcon : p ∣ B.ncard+1 := by
      refine (block_congruences hp hN hb hk' hbk ?_).1
      rw [← hnat]
      exact SunDeep.with_simple I hp hp3 ha hz1 (fun i hi hiz =>
        ho' i hi (fun h => hiz (hu i h))) hmix hblock hb
    have hfac : ((n+2)*(n+2-1)).factorization p = e := by
      have hnd : ¬p ∣ n+2 := fun hd => hp.not_dvd_one ((Nat.dvd_add_right hN).mp hd)
      rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd,zero_add, show n+2-1 = n+1 by omega,
        hpow,hp.factorization_pow,Finsupp.single_eq_same]
    have hl (j : ℕ) (hj : j < e) : ∃ i : A, (orbit I i).ncard = (if j = 0 then p-2 else p^j*(p-1)) := by
      obtain ⟨i,hi,_⟩ := level_orbit hp2 hfac hc x hx hne he hr hj Q
      exact ⟨i,hi⟩
    obtain ⟨F,h0,hd',hw⟩ := shape I hp3 (by omega) ha hz1
      (fun i hi hiz => ho' i hi (fun h => hiz (hu i h))) hl hblock hb hcon
    exact ⟨_,F,Set.ncard,h0,hd',hw⟩
  · intro p hp hp3 hN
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
    exact SunDeep.no_simple I hp hp2 ha (fun i hi => ho' i hi (hu i))
      hmix hblock hb
end SunIndex

/- A prime of the next neighbor that does not divide the first sum. -/
namespace SunIndex
variable {x a c : ℕ}

lemma odd_cofactor (hx : Odd x) (ha : Odd a) (he : x^a+1 = (x+1)*c) : ¬2 ∣ c := by
  obtain ⟨t,ht⟩ := hx
  obtain ⟨m,rfl⟩ := ha
  have hs : 1 ≡ x^2 [MOD (x+1)*2] := by
    apply (Nat.modEq_iff_dvd' (by nlinarith)).mpr
    exact ⟨t,by have : x^2 = (x+1)*2*t+1 := by rw [ht];ring
                omega⟩
  have h : x+1 ≡ x^(2*m+1)+1 [MOD (x+1)*2] := by
    simpa only [one_pow,one_mul,pow_mul,pow_succ] using
      (((hs.pow m).mul_right x).add_right 1)
  intro hd
  have hd' : (x+1)*2 ∣ x^(2*m+1)+1 := he.symm ▸ Nat.mul_dvd_mul_left (x+1) hd
  have h' : (x+1)*2 ∣ x+1 := Nat.dvd_of_mod_eq_zero (Eq.trans h (Nat.mod_eq_zero_of_dvd hd'))
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h'

lemma cofactor_bound (hx : 3 < x) (ha : 2 ≤ a) : (x+1)*a < x^a+1 := by
  induction a,ha using Nat.le_induction with
  | base => nlinarith
  | succ a ha ih =>
    have hpow := Nat.pow_le_pow_right (by omega : 0 < x) ha
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (x^a) hx]

lemma large_prime_sum (hx : 3 < x) (ho : Odd x) (ha : 1 < a) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ x^a+1 ∧ ¬ q ∣ x+1 := by
  rcases a.even_or_odd with ha'|ha'
  · obtain ⟨m,hm⟩ := ha'
    have he : x^a+1 = (x^m)^2+1 := by rw [hm,pow_add,sq]
    have h4 : ¬4 ∣ x^a+1 := by
      rw [he,← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
      exact (by decide : ∀ z : ZMod 4, z^2+1 ≠ 0) _
    have h3 : ¬3 ∣ x^a+1 := by
      rw [he,← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
      exact (by decide : ∀ z : ZMod 3, z^2+1 ≠ 0) _
    have h2 : 2 ∣ x^a+1 := even_iff_two_dvd.mp (ho.pow.add_one)
    obtain ⟨b,hb⟩ := h2
    have hb' : 1 < b := by have := cofactor_bound hx ha; nlinarith
    let q := b.minFac
    have hp : q.Prime := Nat.minFac_prime (by omega)
    have hd : q ∣ b := Nat.minFac_dvd _
    have hd' : q ∣ x^a+1 := by rw [hb];exact dvd_mul_of_dvd_right hd _
    have hq : 3 < q := by
      have := hp.two_le
      have hn2 : q ≠ 2 := by intro h; rw [h] at hd;omega
      have hn3 : q ≠ 3 := by intro h; rw [h] at hd';contradiction
      omega
    refine ⟨q,hp,hq,hd',?_⟩
    intro hh
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,eq_neg_iff_add_eq_zero.symm] at hh
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,hh,
      (show Even a from ⟨m,hm⟩).neg_one_pow,one_add_one_eq_two,← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff] at hd'
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hd'
  · have hdiv : x+1 ∣ x^a+1 := by simpa using ha'.nat_add_dvd_pow_add_pow x 1
    obtain ⟨c,he⟩ := hdiv
    have hc : a < c := by
      have h := cofactor_bound hx ha
      rw [he] at h
      exact Nat.lt_of_mul_lt_mul_left h
    have h2 := odd_cofactor ho ha' he
    by_contra! hn
    suffices c ∣ a from hc.not_ge (Nat.le_of_dvd (by omega) this)
    rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
    intro q
    by_cases hz : c.factorization q = 0
    · rw [hz];omega
    have hp : q.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hz)
    have hq := Nat.dvd_of_factorization_pos hz
    have hd : q ∣ x^a+1 := by rw [he];exact dvd_mul_of_dvd_right hq _
    have hq2 : q ≠ 2 := by rintro rfl; contradiction
    have h1 : q ∣ x+1 := by
      by_cases h3 : 3 < q
      · exact hn q hp h3 hd
      have := hp.two_le
      have heq : q = 3 := by omega
      subst q
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hd
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one]
      rcases (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z+1 = 0) x with h|h|h
      · rw [h,zero_pow (by omega),zero_add] at hd
        exact (one_ne_zero hd).elim
      · rw [h,one_pow] at hd
        exact (by decide : (1:ZMod 3)+1 ≠ 0) hd |>.elim
      · exact h
    have hnd : ¬q ∣ x := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp h1)
    let : Fact q.Prime := ⟨hp⟩
    have hv := padicValNat.pow_add_pow (hp.odd_of_ne_two hq2) h1 hnd ha'
    rw [one_pow,he,padicValNat.mul (by omega) (by omega)] at hv
    rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp]
    omega
end SunIndex

/- No proper blocks for prime powers with a prime exponent and base at least five. -/
namespace SunIndex
open OeisA217785 Polynomial
variable {p a n b k : ℕ}

lemma next_test (h : ∀ q : ℕ, q.Prime → 3 < q → q ∣ n+2 → b ∣ q-2 ∨ q ∣ b+2)
    (hb : 2 ∣ b) (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (hd : q ∣ n+2) : q ∣ b+2 := by
  apply (h q hq h3 hd).resolve_left
  intro h'
  have := hb.trans h'
  exact (hq.odd_of_ne_two (by omega)).not_two_dvd_nat (by omega)

lemma first_impossible (hx : 3 < p) (ho : Odd p) (ha : 1 < a) (he : n+1 = p^a)
    (h : ∀ q : ℕ, q.Prime → 3 < q → q ∣ n+2 → p-1 ∣ q-2 ∨ q ∣ p-1+2) : False := by
  obtain ⟨q,hq,h3,hd,hn⟩ := large_prime_sum hx ho ha
  have hb : 2 ∣ p-1 := by obtain ⟨t,ht⟩ := ho;omega
  rw [← he] at hd
  have hh := next_test h hb q hq h3 hd
  rw [show p-1+2 = p+1 by omega] at hh
  contradiction

end SunIndex

/- The other neighbor when the base is 2 or 3. -/
namespace SunIndex
variable {p a n : ℕ}

lemma three_neighbor (ha : 1 < a) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ 3^a+1 := by
  have h8 : ¬ 8 ∣ 3^a+1 := by
    have h : 3^a % 8 = 1 ∨ 3^a % 8 = 3 := by
      clear ha
      induction a with
      | zero => decide
      | succ a ih =>
        rw [pow_succ,Nat.mul_mod]
        rcases ih with h|h <;> rw [h] <;> decide
    omega
  have h3 : ¬ 3 ∣ 3^a+1 := by
    intro h
    exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 3 (by omega : a ≠ 0))).mp h)
  by_contra! hn
  have he : 3^a+1 = 2^(3^a+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by positivity)
    intro q hp hd
    have := hp.two_le
    have hh : q ≠ 3 := by rintro rfl; contradiction
    by_contra hh'
    exact hn q hp (by omega) hd
  have hl := Nat.pow_le_pow_right (by decide : 0 < 3) ha
  have hlt : 3 ≤ (3^a+1).primeFactorsList.length := by
    by_contra! hh
    interval_cases h : (3^a+1).primeFactorsList.length <;> norm_num at he <;> omega
  apply h8
  conv_rhs => rw [he]
  exact pow_dvd_pow 2 hlt

end SunIndex

/- Exclude the smallest block size. -/
namespace SunIndex
open Polynomial OeisA217785
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1
open scoped Classical
variable {p a n : ℕ}

lemma base_block (hp : p.Prime) (ha : 1 < a) (he : n+1 = p^a)
    (hb : 1 < p-1)
    (h : ∀ q : ℕ, q.Prime → 3 < q → q ∣ n+2 → p-1 ∣ q-2 ∨ q ∣ p-1+2) : False := by
  by_cases h3 : 3 < p
  · exact first_impossible h3 (hp.odd_of_ne_two (by omega)) ha he h
  have h3' : p = 3 := by omega
  subst p
  obtain ⟨q,hq,hl,hd⟩ := three_neighbor ha
  rw [← he] at hd
  have := next_test h (by decide) q hq hl hd
  have hle := Nat.le_of_dvd (by decide : 0 < 3-1+2) this
  interval_cases q; exact (by decide : ¬ Nat.Prime 4) hq

end SunIndex

/- Prime factors of the other neighbor force a restriction on a repunit quotient. -/
namespace SunIndex
open Finset
variable {n k b q p a u g : ℕ}

lemma divisor_prime (hp : p.Prime) (hp3 : 2 < p) (hg : g ∣ a) (hg0 : 0 < g) (hl : g < a) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ p^a+1 ∧ ¬ q ∣ p^g+1 := by
  obtain ⟨m,hm⟩ := hg
  have hm' : 1 < m := by
    by_contra! hn
    have := Nat.mul_le_mul_left g hn
    omega
  rw [hm,pow_mul]
  have hle := Nat.le_self_pow hg0.ne' p
  by_cases h3 : 3 < p^g
  · exact large_prime_sum h3 (hp.odd_of_ne_two (by omega)).pow hm'
  · rw [show p^g = 3 by omega]
    obtain ⟨q,hq,hq3,hd⟩ := three_neighbor hm'
    refine ⟨q,hq,hq3,hd,?_⟩
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3+1) h
    interval_cases q
    exact (by decide : ¬ Nat.Prime 4) hq

lemma quotient_prime (h : ∀ q : ℕ, q.Prime → 3 < q → q ∣ n+2 → b ∣ q-2 ∨ q ∣ b+2)
    (hb : 2 ∣ b) (he : b*k = n) (hq : q.Prime) (h3 : 3 < q) (hd : q ∣ n+2) : q ∣ k-1 := by
  have hd' := next_test h hb _ hq h3 hd
  have hh := Nat.dvd_sub (dvd_mul_of_dvd_left hd' k) hd
  rw [add_mul,he,show n+2*k-(n+2) = 2*(k-1) by omega] at hh
  exact (hq.dvd_mul.mp hh).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

lemma sq_minus (t : ℕ) : t^2 - 1 = (t-1)*(t+1) := by
  rw [Nat.sub_mul,one_mul,mul_add,mul_one,sq]
  omega

lemma exponent_gcd (hp : 0 < p) (hq : q.Prime) (h3 : 3 < q)
    (h1 : q ∣ p^a+1) (h2 : q ∣ p^u-1) : q ∣ p^(a.gcd u)+1 := by
  have hh : q ∣ p^(a*2)-1 := by
    rw [pow_mul,sq_minus]
    exact dvd_mul_of_dvd_right h1 _
  have hi : q ∣ p^(u*2)-1 := by
    rw [pow_mul,sq_minus]
    exact dvd_mul_of_dvd_left h2 _
  have hg := Nat.dvd_gcd hh hi
  rw [Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_mul_right,pow_mul,sq_minus] at hg
  apply (hq.dvd_mul.mp hg).resolve_left
  intro hd
  have ha := Nat.gcd_dvd_left a u
  have h' : q ∣ p^a-1 := by
    obtain ⟨t,ht⟩ := ha
    conv_rhs => rw [ht,pow_mul]
    exact hd.trans (by
      rw [← geom_sum_mul_of_one_le (Nat.one_le_pow _ _ hp)]
      exact dvd_mul_left _ _)
  have := Nat.dvd_sub h1 h'
  rw [show p^a+1-(p^a-1) = 2 by have := pow_pos hp a;omega] at this
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) this

lemma repunit (hp : p.Prime) (hu : 1 < u) (hk : k = ∑ i ∈ range u, p^i)
    (hq : q.Prime) (hM : q ∣ p^a+1) (hd : q ∣ k-1) (ha : 0 < a) : q ∣ p^(u-1)-1 := by
  have hnd : ¬q ∣ p := fun h' => hq.not_dvd_one ((Nat.dvd_add_right (dvd_pow h' ha.ne')).mp hM)
  have he : (k-1)*(p-1) = p*(p^(u-1)-1) := by
    rw [Nat.sub_mul,one_mul,hk,geom_sum_mul_of_one_le hp.one_lt.le,Nat.mul_sub,mul_one,
      ← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ u)]
    have := hp.two_le
    omega
  apply Or.resolve_left _ hnd
  apply hq.dvd_mul.mp
  rw [← he]
  exact dvd_mul_of_dvd_left hd _
end SunIndex

/- Newton polygon at 2. Node zero coincides with the next vertex, and has strictly higher weight. -/
namespace SunBinary
open SunNewton
variable {p a M i k : ℕ}

lemma node_pos (hp : 2 ≤ p) (i : ℕ) : 2 ≤ (if i = 0 then 2 else p^i) := by
  split
  · exact le_rfl
  · exact (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)

lemma node_eq (hp : p.Prime) (hM : 2 ≤ M) (hi0 : 0 < i)
    (hi : i ≤ (M*(M-1)).factorization p) :
    (M.choose ((if i = 0 then 2 else p^i))).factorization p + i = (M*(M-1)).factorization p := by
  rw [if_neg hi0.ne']
  exact choose_node hp hi0 hM (split_pow hp hM hi)
end SunBinary

namespace SunBinary
open SunNewton
variable {p a e d i j w : ℕ}

lemma node_step (hp : 2 ≤ p) (i : ℕ) : (if (i+1) = 0 then 2 else p^(i+1)) = (if i = 0 then 2 else p^i) + (if i = 0 then p-2 else p^i*(p-1)) := by
  simp only [Nat.succ_ne_zero,if_false,pow_succ]
  split
  · subst i
    simp only [pow_zero,one_mul]
    omega
  · rw [Nat.mul_sub,mul_one,Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (by omega))]

lemma width_mono (hp : 2 ≤ p) (h : i ≤ j) : (if i = 0 then p-2 else p^i*(p-1)) ≤ (if j = 0 then p-2 else p^j*(p-1)) := by
  split
  · split
    · exact le_rfl
    · exact (show p-2 ≤ p-1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · rw [if_neg (by omega : j ≠ 0)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

lemma weight_step (hp : 2 ≤ p) (hi : i < a) :
    ((a-(i+1))*e + (if (i+1) = 0 then 2 else p^(i+1))*d) + e = ((a-i)*e + (if i = 0 then 2 else p^i)*d) + (if i = 0 then p-2 else p^i*(p-1))*d := by
  rw [node_step hp,add_mul,show a-i = a-(i+1)+1 by omega, add_mul,one_mul]
  omega

lemma two_low (hp : 2 ≤ p) (hi : (i ≤ a ∧ ∀ u ≤ a, ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) (hj : (j ≤ a ∧ ∀ u ≤ a, ((a-j)*e + (if j = 0 then 2 else p^j)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) (hij : i < j) :
    (if i = 0 then p-2 else p^i*(p-1))*d = e := by
  have h₁ := hi.2 (i+1) (by have := hj.1; omega)
  have h₂ := hj.2 (j-1) (by have := hj.1; omega)
  have h₃ := weight_step (e := e) (d := d) hp (show i < a by have := hj.1; omega)
  have h₄ := weight_step (e := e) (d := d) hp (show j-1 < a by have := hj.1; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h₄
  have h₅ := Nat.mul_le_mul_right d (width_mono hp (by omega : i ≤ j-1))
  omega

lemma two_slopes (hp : 2 ≤ p) (hi : (i ≤ a ∧ ∀ u ≤ a, ((a-i)*e + (if i = 0 then 2 else p^i)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) (hj : (j ≤ a ∧ ∀ u ≤ a, ((a-j)*e + (if j = 0 then 2 else p^j)*d) ≤ ((a-u)*e + (if u = 0 then 2 else p^u)*d))) (h : i ≠ j) :
    ∃ t < a, (if t = 0 then p-2 else p^t*(p-1))*d = e := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨i,lt_of_lt_of_le h hj.1,two_low hp hi hj h⟩
  · exact ⟨j,lt_of_lt_of_le h hi.1,two_low hp hj hi h⟩

end SunBinary

namespace SunBinary
open SunNewton
open NumberField Finset
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x t : 𝓞 L} {M a d e i k : ℕ}

lemma term_le (_hp2 : 2 ≤ p) (ha : (M*(M-1)).factorization p = a)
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

set_option maxHeartbeats 600000 in
lemma minimum_terms (hp2 : 2 ≤ p) (ha0 : 0 < a) (he0 : 0 < e) (hM : 2 ≤ M) (hx : x ∉ P)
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
  have hi0 : 0 < i ∨ 2 < p := by
    by_contra! h
    have hi0 := Nat.eq_zero_of_le_zero h.1
    have hp' : p = 2 := by omega
    have hh := hi.2 1 ha0
    rw [hi0,hp'] at hh
    simp only [ ↓reduceIte, one_ne_zero, pow_one, Nat.sub_zero] at hh
    rw [Nat.sub_mul,one_mul] at hh
    have := Nat.le_mul_of_pos_left e ha0
    omega
  have heq := hi0.elim (fun h => node_eq hp.out hM h hi') (fun h => SunNewton.node_eq hp.out h hM hi')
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

end SunBinary

namespace SunBinary
open SunNewton
variable {p a M j i k : ℕ}

lemma width_strict (hp : 2 ≤ p) (h : i < j) : (if i = 0 then p-2 else p^i*(p-1)) < (if j = 0 then p-2 else p^j*(p-1)) := by
  rw [if_neg (show j ≠ 0 by omega)]
  split
  · exact (show p-2 < p-1 by omega).trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega : 1 < p) h) (by omega)

lemma node_mono (hp : 2 ≤ p) (h : i ≤ j) : (if i = 0 then 2 else p^i) ≤ (if j = 0 then 2 else p^j) := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [node_step hp]; exact ih.trans (Nat.le_add_right _ _)

lemma last_vertex (hp : 2 ≤ p) (hj : j < a) (hi : i ≤ a) :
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

lemma last_coeff (hp : p.Prime) (hp2 : 2 ≤ p) (ha : (M*(M-1)).factorization p = a)
    (hj : j < a) (hk : 2 ≤ k) (hk' : k ≤ M) :
    let f := fun t => (M.choose t).factorization p * (if j = 0 then p-2 else p^j*(p-1)) + t
    f ((if (j+1) = 0 then 2 else p^(j+1))) ≤ f k ∧ ((if (j+1) = 0 then 2 else p^(j+1)) < k → f ((if (j+1) = 0 then 2 else p^(j+1))) < f k) := by
  let : Fact p.Prime := ⟨hp⟩
  intro f
  have hi : ((j+1) ≤ a ∧ ∀ u ≤ a, ((a-(j+1))*((if j = 0 then p-2 else p^j*(p-1))) + (if (j+1) = 0 then 2 else p^(j+1))*1) ≤ ((a-u)*((if j = 0 then p-2 else p^j*(p-1))) + (if u = 0 then 2 else p^u)*1)) := ⟨hj, fun i hi => (last_vertex hp2 hj hi).1⟩
  have heq := node_eq hp (by omega : 2 ≤ M) (by omega) (by rw [ha]; exact hj : j+1 ≤ (M*(M-1)).factorization p)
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

end SunBinary

namespace SunBinary
open SunNewton
open NumberField Finset Polynomial
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R] {n p j a : ℕ}

variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

lemma count_layers (hp2 : 2 ≤ p) (ha : ((n+2)*(n+2-1)).factorization p = a)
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

end SunBinary

namespace SunBinary
open SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x y : 𝓞 L} {n a d e w : ℕ}

lemma root_order (ha0 : 0 < a) (he0 : 0 < e) (hp2 : 2 ≤ p) (ha : ((n+2)*(n+2-1)).factorization p = a)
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
  have h := (minimum_terms hp2 ha0 he0 (by omega : 2 ≤ n+2) h₁ ha he ht' hd hi).2
  apply h.resolve_left
  intro h
  apply (exact_nz h)
  rw [add_sub_cancel,hr,one_pow,one_pow]
  push_cast
  ring

end SunBinary

namespace SunBinary
open SunNewton
open NumberField Finset MulAction
variable {p a j e n : ℕ} {A : Type} [Fintype A]

lemma level_count (hp : 2 ≤ p) (he : 0 < e) (w : A → ℕ)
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

lemma level_orbit (hp2 : 2 ≤ p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj0 : 0 < j) (hj : j < a) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ i : A, (orbit (P.inertia Gal(L/ℚ)) i).ncard = (if j = 0 then p-2 else p^j*(p-1)) ∧
       ∀ k, k ∈ orbit (P.inertia Gal(L/ℚ)) i ↔ (if j = 0 then p-2 else p^j*(p-1)) * (multiplicity P (Ideal.span {(1-x k)})) = P.ramificationIdx ℤ := by
  classical
  let w (i : A) := (multiplicity P (Ideal.span {(1-x i)}))
  let e := P.ramificationIdx ℤ
  have hpos : 0 < e := (exact_pos (ram_exact (p := p) P)).mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hw (i : A) : ((1-x i) ∈ P^(w i) ∧ (1-x i) ∉ P^((w i)+1)) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have hv (i : A) (h : 0 < w i) := root_order (by omega : 0 < a) hpos hp2 ha rfl (hr i) (hw i) h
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

end SunBinary

/- Separating the higher inertia layers at the two smallest primes. -/
namespace SunIndex
open Finset MulAction SunPartitions SunNewton
open scoped Classical Pointwise
variable {A G ι : Type} [Group G] [MulAction G A] [Fintype A] {p a b : ℕ}

lemma upper_layers (hp : 2 ≤ p) (ha : 0 < a) (hc : Fintype.card A = p^a-1)
    (x : ℕ → A) (hx : ∀ i < a, 0 < i → (orbit G (x i)).ncard = p^i*(p-1))
    (f : A → ι) (hf : ∀ (g : G) (i : A), f (g • i) = f i) :
    ∃ H : Finset A, H.card = p-1 ∧ (∀ i, i ∈ H ↔ (orbit G i).ncard < p) ∧
      (∀ y, {i | f i = y}.ncard = (H.filter (fun i => f i = y)).card +
        (∑ j ∈ ((range a).erase 0).filter (fun j => f (x j) = y), p^j)*(p-1)) := by
  let L (i : ℕ) := (orbit G (x i)).toFinset
  let s := (range a).erase 0
  have hL (i : ℕ) (hi : i ∈ s) : (L i).card = p^i*(p-1) := by
    unfold L
    rw [← Set.ncard_eq_toFinset_card']
    exact hx i (mem_range.mp (mem_erase.mp hi).2) (Nat.pos_of_ne_zero (mem_erase.mp hi).1)
  have hdis (t : Finset ℕ) (ht : t ⊆ s) : (↑t : Set ℕ).PairwiseDisjoint L := by
    intro i hi j hj hij
    have hne : Disjoint (orbit G (x i)) (orbit G (x j)) := by
      apply (orbit.eq_or_disjoint _ _).resolve_left
      intro he
      have hw : (L i).card = (L j).card := by unfold L;rw [he]
      rw [hL _ (ht hi),hL _ (ht hj)] at hw
      exact hij (Nat.pow_right_injective (by omega : 1 < p)
        (Nat.eq_of_mul_eq_mul_right (by omega : 0 < p-1) hw))
    apply Finset.disjoint_left.mpr
    exact fun _ h h' => Set.disjoint_left.mp hne (Set.mem_toFinset.mp h) (Set.mem_toFinset.mp h')
  have hcnt (t : Finset ℕ) (ht : t ⊆ s) :
      (t.biUnion L).card = (∑ i ∈ t, p^i)*(p-1) := by
    rw [card_biUnion (hdis _ ht),sum_mul]
    exact sum_congr rfl fun i hi => hL i (ht hi)
  let H := (s.biUnion L)ᶜ
  have hH : H.card = p-1 := by
    have he := geom_sum_mul_of_one_le (by omega : 1 ≤ p) a
    rw [← add_sum_erase _ _ (mem_range.mpr ha),add_mul,pow_zero,one_mul] at he
    unfold H s
    rw [card_compl,hcnt _ (Subset.refl _),hc]
    unfold s at *
    omega
  have hlarge (i : A) (hi : i ∉ H) : p ≤ (orbit G i).ncard := by
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp (notMem_compl.mp hi)
    rw [orbit_eq_iff.mpr (Set.mem_toFinset.mp hij),Set.ncard_eq_toFinset_card',hL _ hj]
    exact (Nat.le_self_pow (mem_erase.mp hj).1 _).trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨H,hH,?_,?_⟩
  · intro i
    refine ⟨fun hi => ?_,fun h => Classical.byContradiction fun hn => h.not_ge (hlarge i hn)⟩
    have hsub : (orbit G i).toFinset ⊆ H := by
      intro j hj
      rw [show H = (s.biUnion L)ᶜ from rfl,mem_compl]
      intro hm
      obtain ⟨k,hk,hjk⟩ := mem_biUnion.mp hm
      have he : orbit G i = orbit G (x k) :=
        (orbit_eq_iff.mpr (Set.mem_toFinset.mp hj)).symm.trans (orbit_eq_iff.mpr (Set.mem_toFinset.mp hjk))
      exact (mem_compl.mp hi) (mem_biUnion.mpr ⟨k,hk,Set.mem_toFinset.mpr
        (orbit_eq_iff.mp he)⟩)
    rw [Set.ncard_eq_toFinset_card']
    have := card_le_card hsub
    omega
  intro y
  let t := s.filter (fun j => f (x j) = y)
  have he : {i | f i = y}.toFinset = (H.filter (fun i => f i = y)) ∪ t.biUnion L := by
    ext i
    simp only [Set.mem_toFinset,Set.mem_ofPred,mem_union,mem_filter,mem_biUnion]
    constructor
    · intro he
      by_cases hi : i ∈ H
      · exact Or.inl ⟨hi,he⟩
      obtain ⟨j,hj,hij⟩ := mem_biUnion.mp (notMem_compl.mp hi)
      refine Or.inr ⟨j,mem_filter.mpr ⟨hj,?_⟩,hij⟩
      obtain ⟨g,rfl⟩ := Set.mem_toFinset.mp hij
      exact (hf _ _).symm.trans he
    · rintro (⟨_,h⟩|⟨j,hj,hij⟩)
      · exact h
      obtain ⟨g,rfl⟩ := Set.mem_toFinset.mp hij
      exact (hf _ _).trans (mem_filter.mp hj).2
  have hne : Disjoint (H.filter (fun i => f i = y)) (t.biUnion L) := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi'
    exact mem_compl.mp (mem_filter.mp hi).1 (mem_biUnion.mpr ⟨j,(mem_filter.mp hj).1,hij⟩)
  rw [Set.ncard_eq_toFinset_card',he,card_union_of_disjoint hne,hcnt _ (filter_subset _ _)]
end SunIndex

/- The one or two remaining roots must share the same block. -/
namespace SunIndex
open Finset MulAction SunPartitions SunNewton
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] {p a b : ℕ}

lemma small_shared (hp : 2 ≤ p) (hp3 : p ≤ 3) (hb : 1 < b)
    (f : A → Set (Set A)) (hfD : ∀ i, (f i).ncard ∣ (orbit G i).ncard)
    (hfC : ∀ i, {j | f j = f i}.ncard = b * (f i).ncard)
    (H : Finset A) (hc : H.card = p-1) (hh : ∀ i, i ∈ H ↔ (orbit G i).ncard < p)
    {z : A} (hz : (orbit G z).ncard = 1)
    (s : Finset ℕ) (F : ℕ → Set (Set A))
    (hl : ∀ y, {i | f i = y}.ncard = (H.filter (fun i => f i = y)).card +
        (∑ j ∈ s.filter (fun j => F j = y), p^j)*(p-1)) :
    ∀ i ∈ H, f i = f z := by
  have hzH := (hh z).mpr (by omega)
  intro i hi
  by_contra hne
  have hn : i ≠ z := fun h => hne (by rw [h])
  have he : H = {i,z} := (eq_of_subset_of_card_le (s := {i,z}) (t := H)
    (by intro k hk; rcases mem_insert.mp hk with rfl|h; exact hi;rw [mem_singleton.mp h];exact hzH) (by simp [hn];omega)).symm
  have h1 : (orbit G i).ncard = 1 := by
    apply Set.ncard_eq_one.mpr
    refine ⟨i,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
    intro j hj
    have hJ := (hh j).mpr (by rw [orbit_eq_iff.mpr hj];exact (hh i).mp hi)
    rw [he,mem_insert,Finset.mem_singleton] at hJ
    refine hJ.resolve_right ?_
    intro hjz
    subst j
    have h' := orbit_eq_iff.mpr hj
    rw [h'] at hz
    exact hn (Set.ncard_le_one_iff_subsingleton.mp hz.le (mem_orbit_self _) hj)
  have hi' := hl (f i)
  have hz' := hl (f z)
  have hci := Nat.eq_one_of_dvd_one ((hfD i).trans (dvd_of_eq h1))
  have hcz := Nat.eq_one_of_dvd_one ((hfD z).trans (dvd_of_eq hz))
  rw [hfC,hci,mul_one,he] at hi'
  rw [hfC,hcz,mul_one,he] at hz'
  have h₁ : ({i,z} : Finset A).filter (fun j => f j = f i) = {i} := by
    ext j
    simp only [mem_filter,mem_insert,mem_singleton]
    grind
  have h₂ : ({i,z} : Finset A).filter (fun j => f j = f z) = {z} := by
    ext j
    simp only [mem_filter,mem_insert,mem_singleton]
    grind
  rw [h₁,card_singleton] at hi'
  rw [h₂,card_singleton] at hz'
  have hsum : (∑ j ∈ s.filter (fun j => F j = f i), p^j) =
      ∑ j ∈ s.filter (fun j => F j = f z), p^j := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < p-1)
    omega
  have hset := pow_sum_inj hp hsum
  have hempty : s.filter (fun j => F j = f i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    have hj' := mem_filter.mp hj
    rw [hset] at hj
    exact hne (hj'.2.symm.trans (mem_filter.mp hj).2)
  rw [hempty,sum_empty,zero_mul,add_zero] at hi'
  omega
end SunIndex

/- The prime-power layer data hold at the smallest primes as well. -/
namespace SunIndex
open Finset MulAction SunPartitions
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [IsPretransitive G A] {p a : ℕ}

lemma small_shape (I : Subgroup G) (hp : 2 ≤ p) (hp3 : p ≤ 3) (ha : 0 < a)
    (hcard : Fintype.card A = p^a-1) {z : A} (hz : (orbit I z).ncard = 1)
    (hl : ∀ j < a, 0 < j → ∃ i : A, (orbit I i).ncard = p^j*(p-1))
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) : (∃ (ι : Type) (F : ℕ → ι) (D : ι → ℕ), D (F 0) = 1 ∧
    (∀ i < a, D (F i) ∣ p^i*(p-1)) ∧
    ∀ y ∈ (range a).image F, B.ncard*D y = (∑ i ∈ (range a).filter (fun i => F i = y), p^i)*(p-1)) := by
  obtain ⟨T,hT,hzT,ht⟩ := translate_to hB hb z
  obtain ⟨f,hf,_,hfD,hfC⟩ := labels I hT hzT
  rw [ht] at hfC
  let x (j : ℕ) := if h : j < a ∧ 0 < j then (hl j h.1 h.2).choose else z
  have hx (i : ℕ) (hi : i < a) (hi' : 0 < i) : (orbit I (x i)).ncard = p^i*(p-1) := by
    unfold x
    rw [dif_pos ⟨hi,hi'⟩]
    exact (hl i hi hi').choose_spec
  have hx0 : x 0 = z := by simp [x]
  let F j := f (x j)
  obtain ⟨H,hc,hh,hly⟩ := upper_layers hp ha hcard x hx f hf
  have hH := small_shared hp hp3 hb f hfD hfC H hc hh hz ((range a).erase 0) F hly
  have h0 : (F 0).ncard = 1 := by
    unfold F; rw [hx0]
    exact Nat.eq_one_of_dvd_one ((hfD z).trans (dvd_of_eq hz))
  refine ⟨_,F,Set.ncard,h0,?_,?_⟩
  · intro i hi
    by_cases hi' : i = 0
    · rw [hi',h0];exact one_dvd _
    · exact (hx i hi (by omega)) ▸ hfD (x i)
  intro y hy
  have he : B.ncard*y.ncard = {i | f i = y}.ncard := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact (hfC _).symm
  have h0' : F 0 = f z := by unfold F;rw [hx0]
  rw [he,hly]
  conv_rhs => rw [← insert_erase (mem_range.mpr ha),filter_insert]
  by_cases hy' : F 0 = y
  · have h' : H.filter (fun i => f i = y) = H := filter_true_of_mem
      (fun i hi => (hH i hi).trans (h0'.symm.trans hy'))
    erw [h',hc,if_pos hy',sum_insert (by simp),pow_zero,add_mul,one_mul]
  · have h' : H.filter (fun i => f i = y) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      exact hy' (h0'.trans ((hH i hi).symm.trans he))
    erw [h',card_empty,zero_add,if_neg hy']
end SunIndex

/- Full layer data for every prime. -/
namespace SunIndex
open SunPartitions SunNewton SunDeep Finset
open NumberField Polynomial MulAction OeisA217785
open scoped Classical Pointwise

set_option maxHeartbeats 1200000 in
lemma all_restrictions {n p e : ℕ} (hp : p.Prime) (he' : 0 < e)
    (hpow : n+1 = p^e) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → ¬ IsPreprimitive (toPermHom f.Gal A).range A →
    ∃ b k : ℕ, 1 < b ∧ 1 < k ∧ b*k = n ∧ (∃ (ι : Type) (F : ℕ → ι) (D : ι → ℕ), D (F 0) = 1 ∧
    (∀ i < e, D (F i) ∣ p^i*(p-1)) ∧
    ∀ y ∈ (range e).image F, b*D y = (∑ i ∈ (range e).filter (fun i => F i = y), p^i)*(p-1)) ∧
      (∀ q : ℕ, q.Prime → 3 < q → q ∣ n+2 → b ∣ q-2 ∨ q ∣ b+2) := by
  by_cases hp3 : 3 < p
  · exact restrictions hp hp3 he' hpow
  push Not at hp3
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
  · have hN : p ∣ n+1 := hpow.symm ▸ dvd_pow_self p he'.ne'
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
    have hfac : ((n+2)*(n+2-1)).factorization p = e := by
      have hnd : ¬p ∣ n+2 := fun hd => hp.not_dvd_one ((Nat.dvd_add_right hN).mp hd)
      rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd,zero_add, show n+2-1 = n+1 by omega,
        hpow,hp.factorization_pow,Finsupp.single_eq_same]
    have hl (j : ℕ) (hj : j < e) (h0 : 0 < j) : ∃ i : A, (orbit I i).ncard = p^j*(p-1) := by
      obtain ⟨i,hi,_⟩ := SunBinary.level_orbit hp.two_le hfac hc x hx hne he hr h0 hj Q
      rw [if_neg h0.ne'] at hi
      exact ⟨i,hi⟩
    exact small_shape I hp.two_le hp3 he' (hc.trans (by omega)) hz1 hl hblock hb
  · intro p hp hp3 hN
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
    exact SunDeep.no_simple I hp hp2 ha (fun i hi => ho' i hi (hu i))
      hmix hblock hb
end SunIndex

/- Factor the exponent interval by unique sums. -/
namespace SunIndex
open Finset
open scoped Classical
variable {p a b k : ℕ} {T U : Finset ℕ}

lemma TileProof.symm (h : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) : (0 ∈ U ∧ 0 ∈ T ∧
      (∀ i ∈ U, ∀ j ∈ T, i+j < a) ∧
      (∀ z < a, ∃ i ∈ U, ∃ j ∈ T, i+j = z) ∧
      ∀ i ∈ U, ∀ j ∈ T, ∀ r ∈ U, ∀ t ∈ T, i+j = r+t → i = r) := by
  refine ⟨h.2.1,h.1,fun i hi j hj => by rw [add_comm];exact h.2.2.1 _ hj _ hi,?_,?_⟩
  · intro n hn
    obtain ⟨i,hi,j,hj,he⟩ := h.2.2.2.1 n hn
    exact ⟨j,hj,i,hi,by omega⟩
  · intro i hi j hj r hr t ht he
    have := h.2.2.2.2 j hj i hi t ht r hr (by omega)
    omega

lemma TileProof.sums (h : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (p : ℕ) :
    (∑ i ∈ T, p^i)*(∑ j ∈ U, p^j) = ∑ j ∈ range a, p^j := by
  let f (x : ℕ × ℕ) := x.1 + x.2
  have he : (T ×ˢ U).image f = range a := by
    ext i
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨⟨r,t⟩,h',rfl⟩
      exact h.2.2.1 _ (mem_product.mp h').1 _ (mem_product.mp h').2
    · intro hi
      obtain ⟨r,hr,t,ht,he⟩ := h.2.2.2.1 _ hi
      exact ⟨(r,t),mem_product.mpr ⟨hr,ht⟩,he⟩
  have hinj : Set.InjOn f ↑(T ×ˢ U) := by
    rintro ⟨i,j⟩ h' ⟨r,t⟩ h'' he
    change i+j = r+t at he
    have := h.2.2.2.2 _ (mem_product.mp h').1 _ (mem_product.mp h').2
      _ (mem_product.mp h'').1 _ (mem_product.mp h'').2 he
    ext <;> simp <;> omega
  rw [← he,sum_image hinj,sum_product,sum_mul]
  simp [f,pow_add,mul_sum]

lemma TileProof.card (h : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) : T.card * U.card = a := by
  simpa using (TileProof.sums h) 1

lemma layer_tiles (hl : (∃ (ι : Type) (F : ℕ → ι) (D : ι → ℕ), D (F 0) = 1 ∧
    (∀ i < a, D (F i) ∣ p^i*(p-1)) ∧
    ∀ y ∈ (range a).image F, b*D y = (∑ i ∈ (range a).filter (fun i => F i = y), p^i)*(p-1))) (hp : p.Prime) (ha : 0 < a)
    (hb : 1 < b) (he : b*k+1 = p^a) :
    ∃ T U : Finset ℕ, (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r) ∧ b = (∑ i ∈ T, p^i)*(p-1) ∧ k = ∑ i ∈ U, p^i := by
  obtain ⟨ι,F,D,h0,hd,hw⟩ := hl
  obtain ⟨T,hT,_,ht,_,hh⟩ := tile_size hp ha F D h0 hd hw
  let Y := (range a).image F
  let d (y : ι) := Nat.log p (D y)
  have hF (y : ι) (hy : y ∈ Y) :
      (range a).filter (fun i => F i = y) = T.image (· + d y) := by
    obtain ⟨j,hj,hj'⟩ := hh _ hy
    unfold d
    rw [hj,Nat.log_pow hp.one_lt,hj']
  let U := Y.image d
  have he' (i : ℕ) (hi : i ∈ T) (y : ι) (hy : y ∈ Y) : i+d y < a ∧ F (i+d y) = y := by
    have h : i+d y ∈ (range a).filter (fun i => F i = y) := by
      rw [hF _ hy];exact mem_image_of_mem _ hi
    exact ⟨mem_range.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have ht' : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r) := by
    refine ⟨hT,mem_image.mpr ⟨F 0,mem_image_of_mem _ (mem_range.mpr ha),by simp [d,h0]⟩,?_,?_,?_⟩
    · intro i hi j hj
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      exact (he' _ hi y hy).1
    · intro i hi
      have hm := mem_range.mpr hi
      have hy : F i ∈ Y := mem_image_of_mem _ hm
      have hh' : i ∈ (range a).filter (fun k => F k = F i) := mem_filter.mpr ⟨hm,rfl⟩
      rw [hF _ hy] at hh'
      obtain ⟨r,hr,hr'⟩ := mem_image.mp hh'
      exact ⟨r,hr,d (F i),mem_image_of_mem _ hy,hr'⟩
    · intro i hi j hj r hr t ht he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      have hh := (he' _ hi y hy).2
      rw [he,(he' _ hr z hz).2] at hh
      subst z;omega
  refine ⟨T,U,ht',ht,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < b)
  conv_rhs => rw [ht,mul_right_comm,(TileProof.sums ht'),geom_sum_mul_of_one_le hp.one_lt.le]
  omega
end SunIndex

/- The first missing index partitions one summand into intervals of equal length. -/
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a d : ℕ}

lemma TileProof.disjoint (h : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) {i : ℕ} (hi : i ∈ T) (hi' : i ∈ U) : i = 0 :=
  h.2.2.2.2 i hi 0 h.2.1 0 h.1 i hi' (by omega)

set_option maxHeartbeats 500000 in
lemma TileProof.chunk (h : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (hd : 1 < d) (hdU : d ∈ U) (hT : range d ⊆ T)
    (n : ℕ) (hn : n < a) :
    (n ∈ U → d ∣ n) ∧ ∀ m r, d ∣ m → r < d → n = m+r → (n ∈ T ↔ m ∈ T) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have aux (m r : ℕ) (hm : d ∣ m) (hr : r < d) (he : n = m+r) :
        (n ∈ U → d ∣ n) ∧ (n ∈ T ↔ m ∈ T) := by
      by_cases h0 : r = 0
      · rw [h0,add_zero] at he
        subst n;exact ⟨fun _ => hm,Iff.rfl⟩
      by_cases hmt : m ∈ T
      · have hnu : n ∉ U := by
          intro hnu
          have he' := h.2.2.2.2 m hmt d hdU (d-r) (hT (mem_range.mpr (by omega))) n hnu (by omega)
          rw [he'] at hm
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hm
        refine ⟨fun h => (hnu h).elim,iff_of_true ?_ hmt⟩
        obtain ⟨i,hi,j,hj,hij⟩ := h.2.2.2.1 n hn
        by_cases hj0 : j = 0
        · rwa [show n = i by omega]
        have hi0 : i ≠ 0 := by
          intro hh
          exact hnu (by rwa [show n = j by omega])
        have hdj := (ih j (by omega) (by omega)).1 hj
        have hle : j ≤ m := by
          by_contra! hh
          have := Nat.le_of_dvd (by omega : 0 < j-m) (Nat.dvd_sub hdj hm)
          omega
        have hmi := ((ih i (by omega) (by omega)).2 (m-j) r (Nat.dvd_sub hm hdj) hr (by omega)).mp hi
        have he' := h.2.2.2.2 (m-j) hmi j hj m hmt 0 h.2.1 (by omega)
        omega
      · obtain ⟨i,hi,j,hj,hij⟩ := h.2.2.2.1 m (by omega)
        have hj0 : j ≠ 0 := by intro hh;exact hmt (by rwa [show m = i by omega])
        have hdj := (ih j (by omega) (by omega)).1 hj
        have hdi : d ∣ i := by rw [show i = m-j by omega];exact Nat.dvd_sub hm hdj
        have hir := ((ih (i+r) (by omega) (by omega)).2 i r hdi hr rfl).mpr hi
        refine ⟨fun hnu => ?_,iff_of_false (fun hnt => ?_) hmt⟩
        · have := h.2.2.2.2 (i+r) hir j hj 0 h.1 n hnu (by omega)
          omega
        · have := h.2.2.2.2 (i+r) hir j hj n hnt 0 h.2.1 (by omega)
          omega
    exact ⟨(aux (d*(n/d)) (n%d) (dvd_mul_right _ _) (Nat.mod_lt _ (by omega))
      (Nat.div_add_mod n d).symm).1,fun m r hm hr he => (aux m r hm hr he).2⟩
end SunIndex

/- A prime-size summand containing 1 is an initial interval. -/
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a d r s m n : ℕ}

lemma TileProof.chunk_dvd (h : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (hd : 1 < d) (hdU : d ∈ U) (hT : range d ⊆ T) :
    d ∣ T.card := by
  let S := T.filter fun i => d ∣ i
  let W (m : ℕ) := (range d).image (m + ·)
  have he : T = S.biUnion W := by
    ext i
    rw [mem_biUnion]
    constructor
    · intro hi
      have hlt : i < a := by simpa using h.2.2.1 _ hi _ h.2.1
      have hm : i = d*(i/d)+i%d := (Nat.div_add_mod i d).symm
      have hr := Nat.mod_lt i (by omega : 0 < d)
      have hx := (((TileProof.chunk h) hd hdU hT i hlt).2 _ _ (dvd_mul_right d _) hr hm).mp hi
      exact ⟨_,mem_filter.mpr ⟨hx,dvd_mul_right _ _⟩,mem_image.mpr ⟨_,mem_range.mpr hr,hm.symm⟩⟩
    · rintro ⟨m,hm,hi⟩
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
      have hr' := mem_range.mp hr
      obtain ⟨ht,hm⟩ := mem_filter.mp hm
      have := h.2.2.1 _ ht _ hdU
      exact (((TileProof.chunk h) hd hdU hT (m+r) (by omega)).2 m r hm hr' rfl).mpr ht
  have hdis : (↑S : Set ℕ).PairwiseDisjoint W := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro k hki hkj
    obtain ⟨r,hr,he⟩ := mem_image.mp hki
    obtain ⟨t,ht,he'⟩ := mem_image.mp hkj
    have hdi := (mem_filter.mp hi).2
    have hdj := (mem_filter.mp hj).2
    have := mem_range.mp hr
    have := mem_range.mp ht
    rcases lt_or_gt_of_ne hij with h'|h'
    · have := Nat.le_of_dvd (by omega : 0 < j-i) (Nat.dvd_sub hdj hdi)
      omega
    · have := Nat.le_of_dvd (by omega : 0 < i-j) (Nat.dvd_sub hdi hdj)
      omega
  rw [he,card_biUnion hdis]
  apply dvd_sum
  intro m _
  unfold W
  rw [card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he),card_range]

lemma TileProof.initial_segment (h : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (h1 : 1 ∈ T) (hp : T.card.Prime) (hu : 1 < U.card) :
    T = range T.card := by
  have hlt : T.card < a := by rw [← (TileProof.card h)];exact by have := hp.pos;nlinarith
  have hx : ∃ i : ℕ, i ∉ T := ⟨a,fun hi => by have := h.2.2.1 _ hi _ h.2.1;omega⟩
  let d := Nat.find hx
  have hd : d ∉ T := Nat.find_spec hx
  have hl : range d ⊆ T := fun i hi => Classical.byContradiction fun hn => (Nat.find_min hx (mem_range.mp hi)) hn
  have h2 : 1 < d := by
    have h0 := h.1
    by_contra! ht
    interval_cases d <;> contradiction
  have hle := card_le_card hl
  rw [card_range] at hle
  have hU : d ∈ U := by
    obtain ⟨i,hi,j,hj,hij⟩ := h.2.2.2.1 d (by omega)
    have hj' : d ≤ j := by
      by_contra! h'
      have := (TileProof.disjoint h) (hl (mem_range.mpr h')) hj
      exact hd (by rwa [show d = i by omega])
    rwa [show d = j by omega]
  have he := (hp.eq_one_or_self_of_dvd d ((TileProof.chunk_dvd h) h2 hU hl)).resolve_left (by omega)
  exact (eq_of_subset_of_card_le (he ▸ hl) (by simp)).symm

end SunIndex

/- Successors that are odd prime powers with a semiprime exponent. -/
namespace SunIndex
open Finset Polynomial OeisA217785
variable {p n b k a r s : ℕ} {T U : Finset ℕ}

lemma singleton_sum (h : 0 ∈ T) (hc : T.card ≤ 1) (p : ℕ) : (∑ i ∈ T, p^i) = 1 := by
  have ht := eq_of_subset_of_card_le (singleton_subset_iff.mpr h) (by simpa)
  rw [← ht,sum_singleton,pow_zero]

lemma no_prefix (hp : p.Prime) (hp3 : 2 < p) (ha : 1 < a) (he : n+1 = p^a)
    (hb : 1 < b) (hk : 1 < k) (hbk : b*k = n)
    (h : ∀ q : ℕ, q.Prime → 3 < q → q ∣ n+2 → b ∣ q-2 ∨ q ∣ b+2)
    (ht : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (hb' : b = (∑ i ∈ T, p^i)*(p-1)) (hk' : k = ∑ i ∈ U, p^i) :
    1 < T.card ∧ 1 < U.card ∧ T ≠ range T.card ∧ U ≠ range U.card := by
  have ht1 : 1 < T.card := by
    by_contra! hh
    rw [singleton_sum ht.1 hh p,one_mul] at hb'
    subst b
    exact base_block hp ha he hb h
  have hu1 : 1 < U.card := by
    by_contra! hh
    rw [singleton_sum ht.2.1 hh p] at hk'
    omega
  have hb2 : 2 ∣ b := by
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
    rw [hb']
    exact dvd_mul_of_dvd_right (by omega : 2 ∣ p-1) _
  have hlt : T.card < a := by rw [← (TileProof.card ht)];nlinarith
  have hlu : U.card < a := by rw [← (TileProof.card ht)];nlinarith
  refine ⟨ht1,hu1,?_,?_⟩
  · intro he'
    conv_rhs at hb' => lhs; rw [he']
    rw [geom_sum_mul_of_one_le hp.one_lt.le] at hb'
    obtain ⟨q,hq,h3,hd,hnd⟩ := divisor_prime hp hp3 (show T.card ∣ a by
      rw [← (TileProof.card ht)];exact dvd_mul_right _ _) (by omega) hlt
    rw [← he] at hd
    have hh := next_test h hb2 q hq h3 hd
    rw [show b+2 = p^T.card+1 by omega] at hh
    contradiction
  · intro he'
    conv_rhs at hk' => rw [he']
    let g := a.gcd (U.card-1)
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgl : g ≤ U.card-1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    obtain ⟨q,hq,h3,hd,hnd⟩ := divisor_prime hp hp3 (Nat.gcd_dvd_left _ _) hg (by omega)
    have hdk := quotient_prime h hb2 hbk hq h3 (by rw [show n+2 = p^a+1 by omega];exact hd)
    exact hnd (exponent_gcd hp.pos hq h3 hd (repunit hp hu1 hk' hq hd hdk (by omega)))

end SunIndex

/- Divide all indices of one summand by its smallest positive element. -/
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a d : ℕ}

lemma TileProof.gap (h : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) : ∃ d, 0 < d ∧ d ∣ a ∧ (d = 1 → 1 ∉ T ∨ a = 1) ∧
    (1 < U.card → d ∈ U) ∧ ∀ j ∈ U, d ∣ j := by
  have ha : 0 < a := by simpa using h.2.2.1 _ h.1 _ h.2.1
  by_cases h1 : 1 ∈ T
  · have hx : ∃ i : ℕ, i ∉ T := ⟨a,fun hi => by have := h.2.2.1 _ hi _ h.2.1;omega⟩
    let d := Nat.find hx
    have hd : d ∉ T := Nat.find_spec hx
    have hl : range d ⊆ T := fun i hi =>
      Classical.byContradiction fun hn => (Nat.find_min hx (mem_range.mp hi)) hn
    have h2 : 1 < d := by
      have h0 := h.1
      by_contra! ht
      interval_cases d <;> contradiction
    have hle := card_le_card hl
    rw [card_range] at hle
    by_cases hu : 1 < U.card
    · have hlt : T.card < a := by rw [← (TileProof.card h)];nlinarith
      have hU : d ∈ U := by
        obtain ⟨i,hi,j,hj,hij⟩ := h.2.2.2.1 d (by omega)
        have hj' : d ≤ j := by
          by_contra! h'
          have := (TileProof.disjoint h) (hl (mem_range.mpr h')) hj
          exact hd (by rwa [show d = i by omega])
        rwa [show d = j by omega]
      refine ⟨d,by omega,((TileProof.chunk_dvd h) h2 hU hl).trans (by rw [← (TileProof.card h)];exact dvd_mul_right _ _),
        by omega,fun _ => hU,fun j hj => ?_⟩
      exact ((TileProof.chunk h) h2 hU hl j (by simpa using h.2.2.1 _ h.1 _ hj)).1 hj
    · refine ⟨a,ha,dvd_refl _,fun h => Or.inr h,fun h => (hu h).elim,fun j hj => ?_⟩
      have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr h.2.1) (by simp;omega)
      rw [← he,mem_singleton] at hj
      rw [hj];exact dvd_zero _
  · refine ⟨1,by decide,one_dvd _,fun _ => Or.inl h1,fun hu => ?_,fun _ _ => one_dvd _⟩
    have hlt : 1 < a := by
      have := card_pos.mpr (show T.Nonempty from ⟨0,h.1⟩)
      rw [← (TileProof.card h)];nlinarith
    obtain ⟨i,hi,j,hj,he⟩ := h.2.2.2.1 1 hlt
    have : i ≠ 1 := by intro hh;exact h1 (hh ▸ hi)
    rwa [show 1 = j by omega]

lemma TileProof.compress (h : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) :
    ∃ d m : ℕ, ∃ V W : Finset ℕ, 0 < d ∧ 0 < m ∧ a = d*m ∧
      (0 ∈ V ∧ 0 ∈ W ∧
      (∀ i ∈ V, ∀ j ∈ W, i+j < m) ∧
      (∀ z < m, ∃ i ∈ V, ∃ j ∈ W, i+j = z) ∧
      ∀ i ∈ V, ∀ j ∈ W, ∀ r ∈ V, ∀ t ∈ W, i+j = r+t → i = r) ∧ U = W.image (d * ·) ∧
      (1 ∈ T → 1 < d) ∧ (1 < U.card → 1 ∈ W) := by
  obtain ⟨d,hd,⟨m,hm⟩,hd1,hdU,hdiv⟩ := (TileProof.gap h)
  have ha : 0 < a := by simpa using h.2.2.1 _ h.1 _ h.2.1
  have hm0 : 0 < m := by by_contra! hh;rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hm;omega
  let V := (range m).filter (fun i => d*i ∈ T)
  let W := (range m).filter (fun i => d*i ∈ U)
  have hv (i : ℕ) : i ∈ V ↔ d*i ∈ T := by
    refine ⟨fun hi => (mem_filter.mp hi).2,fun hi => mem_filter.mpr ⟨mem_range.mpr ?_,hi⟩⟩
    have := h.2.2.1 _ hi _ h.2.1
    exact Nat.lt_of_mul_lt_mul_left (by omega : d*i < d*m)
  have hw (i : ℕ) : i ∈ W ↔ d*i ∈ U := by
    refine ⟨fun hi => (mem_filter.mp hi).2,fun hi => mem_filter.mpr ⟨mem_range.mpr ?_,hi⟩⟩
    have := h.2.2.1 _ h.1 _ hi
    exact Nat.lt_of_mul_lt_mul_left (by omega : d*i < d*m)
  refine ⟨d,m,V,W,hd,hm0,hm,?_,?_,?_,fun hu => (hw _).mpr (by rw [mul_one];exact hdU hu)⟩
  · refine ⟨(hv _).mpr (by simpa using h.1),(hw _).mpr (by simpa using h.2.1),?_,?_,?_⟩
    · intro i hi j hj
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      rw [mul_add,← hm]
      exact h.2.2.1 _ ((hv _).mp hi) _ ((hw _).mp hj)
    · intro n hn
      obtain ⟨i,hi,j,hj,he⟩ := h.2.2.2.1 (d*n) (by rw [hm];exact Nat.mul_lt_mul_of_pos_left hn hd)
      have hdj := hdiv j hj
      have hdi : d ∣ i := (Nat.dvd_add_left hdj).mp (he ▸ dvd_mul_right _ _)
      obtain ⟨u,rfl⟩ := hdi
      obtain ⟨v,rfl⟩ := hdj
      rw [← mul_add] at he
      exact ⟨u,(hv _).mpr hi,v,(hw _).mpr hj,Nat.eq_of_mul_eq_mul_left hd he⟩
    · intro i hi j hj r hr t ht he
      exact Nat.eq_of_mul_eq_mul_left hd (h.2.2.2.2 _ ((hv _).mp hi) _ ((hw _).mp hj)
        _ ((hv _).mp hr) _ ((hw _).mp ht) (by rw [← mul_add,← mul_add,he]))
  · ext j
    rw [mem_image]
    constructor
    · intro hj
      obtain ⟨k,hk⟩ := hdiv j hj
      exact ⟨k,(hw _).mpr (by rwa [← hk]),hk.symm⟩
    · rintro ⟨i,hi,rfl⟩;exact (hw i).mp hi
  · intro h1
    have := h.2.2.1 _ h1 _ h.2.1
    by_contra! ht
    exact ((hd1 (by omega)).resolve_right (by omega)) h1
end SunIndex

/- Alternating sums of either summand in an odd interval. -/
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a : ℕ}

lemma TileProof.ring_sums {R : Type} [CommSemiring R] (h : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (p : R) :
    (∑ i ∈ T, p^i)*(∑ j ∈ U, p^j) = ∑ j ∈ range a, p^j := by
  let f (x : ℕ × ℕ) := x.1 + x.2
  have he : (T ×ˢ U).image f = range a := by
    ext i
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨⟨r,t⟩,h',rfl⟩
      exact h.2.2.1 _ (mem_product.mp h').1 _ (mem_product.mp h').2
    · intro hi
      obtain ⟨r,hr,t,ht,he⟩ := h.2.2.2.1 _ hi
      exact ⟨(r,t),mem_product.mpr ⟨hr,ht⟩,he⟩
  have hinj : Set.InjOn f ↑(T ×ˢ U) := by
    rintro ⟨i,j⟩ h' ⟨r,t⟩ h'' he
    change i+j = r+t at he
    have := h.2.2.2.2 _ (mem_product.mp h').1 _ (mem_product.mp h').2
      _ (mem_product.mp h'').1 _ (mem_product.mp h'').2 he
    ext <;> simp <;> omega
  rw [← he,sum_image hinj,sum_product,sum_mul]
  simp [f,pow_add,mul_sum]

lemma TileProof.alternate (h : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (ha : Odd a) :
    (∑ i ∈ T, (-1:ℤ)^i) = 1 ∧ (∑ i ∈ U, (-1:ℤ)^i) = 1 := by
  induction a using Nat.strong_induction_on generalizing T U with
  | h a ih =>
    have hone : (∑ i ∈ range a, (-1:ℤ)^i) = 1 := by
      have := geom_sum_mul (-1:ℤ) a
      rw [ha.neg_one_pow] at this
      linarith
    have prod := (TileProof.ring_sums h) (-1:ℤ)
    rw [hone] at prod
    have aux {X Y : Finset ℕ} (ht : (0 ∈ X ∧ 0 ∈ Y ∧
      (∀ i ∈ X, ∀ j ∈ Y, i+j < a) ∧
      (∀ z < a, ∃ i ∈ X, ∃ j ∈ Y, i+j = z) ∧
      ∀ i ∈ X, ∀ j ∈ Y, ∀ r ∈ X, ∀ t ∈ Y, i+j = r+t → i = r)) (h1 : 1 ∈ X) :
        (∑ i ∈ Y, (-1:ℤ)^i) = 1 := by
      obtain ⟨d,m,V,W,hd,hm,he,hvw,hy,hd',_⟩ := (TileProof.compress ht)
      have hlt : m < a := by have := hd' h1;nlinarith
      have ho : Odd d ∧ Odd m := Nat.odd_mul.mp (he ▸ ha)
      rw [hy,sum_image (by intro i _ j _ he;exact Nat.eq_of_mul_eq_mul_left hd he)]
      simp_rw [pow_mul,ho.1.neg_one_pow]
      exact (ih m hlt hvw ho.2).2
    by_cases hl : 1 < a
    · obtain ⟨i,hi,j,hj,he⟩ := h.2.2.2.1 _ hl
      by_cases hi' : i = 1
      · have hu := aux h (hi' ▸ hi)
        rw [hu,mul_one] at prod
        exact ⟨prod,hu⟩
      · have ht := aux (TileProof.symm h) (by rwa [show 1 = j by omega])
        rw [ht,one_mul] at prod
        exact ⟨ht,prod⟩
    · have he : T = {0} := by
        ext i
        rw [mem_singleton]
        exact ⟨fun hi => by have := h.2.2.1 _ hi _ h.2.1;omega,by rintro rfl; exact h.1⟩
      rw [he,sum_singleton,pow_zero,one_mul] at prod
      exact ⟨by simp [he],prod⟩
end SunIndex

/- Exclude all proper block systems for an odd base and an odd exponent. -/
namespace SunIndex
open Finset Polynomial OeisA217785
variable {p n b k a d m e l q : ℕ} {T U V W R S : Finset ℕ}

lemma prefix_test (hvw : (0 ∈ V ∧ 0 ∈ W ∧
      (∀ i ∈ V, ∀ j ∈ W, i+j < m) ∧
      (∀ z < m, ∃ i ∈ V, ∃ j ∈ W, i+j = z) ∧
      ∀ i ∈ V, ∀ j ∈ W, ∀ r ∈ V, ∀ t ∈ W, i+j = r+t → i = r)) (hrs : (0 ∈ R ∧ 0 ∈ S ∧
      (∀ i ∈ R, ∀ j ∈ S, i+j < l) ∧
      (∀ z < l, ∃ i ∈ R, ∃ j ∈ S, i+j = z) ∧
      ∀ i ∈ R, ∀ j ∈ S, ∀ r ∈ R, ∀ t ∈ S, i+j = r+t → i = r)) (ho : Odd l)
    (hp : 0 < d) (he : 0 < e) (hv : V = S.image (e * ·)) (hu : U = W.image (d * ·))
    (hk : k = ∑ i ∈ U, p^i) (hk1 : 1 < k)
    (h1 : q ∣ p^(d*e)+1) (h2 : q ∣ p^(d*m)+1) (h3 : q ∣ k-1) :
    q ∣ p^d+1 := by
  let x := (p:ZMod q)^d
  have hx : x^e = -1 := by
    unfold x
    rw [← pow_mul,eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr h1
  have hx' : x^m = -1 := by
    unfold x
    rw [← pow_mul,eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr h2
  have hs : (∑ i ∈ V, x^i) = 1 := by
    rw [hv,sum_image (by intro i _ j _ h;exact Nat.eq_of_mul_eq_mul_left he h)]
    simp_rw [pow_mul,hx]
    have ht := congrArg (Int.cast : ℤ → ZMod q) ((TileProof.alternate hrs) ho).2
    simpa using ht
  have hw : (∑ i ∈ W, x^i) = 1 := by
    have ht := (ZMod.natCast_eq_zero_iff _ _).mpr h3
    rw [Nat.cast_sub hk1.le,Nat.cast_one,sub_eq_zero,hk,hu,
      sum_image (by intro i _ j _ h;exact Nat.eq_of_mul_eq_mul_left hp h)] at ht
    simpa [x,pow_mul] using ht
  have hh := (TileProof.ring_sums hvw) x
  rw [hs,hw,one_mul] at hh
  have ht := geom_sum_mul x m
  rw [← hh,one_mul,hx'] at ht
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  change x+1 = 0
  linear_combination ht

end SunIndex

/- Compress a noninitial tiling of length four times a prime. -/
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a d m s t l : ℕ}

lemma pair_four (hs : 1 < s) (ht : 1 < t) (h : s*t ≤ 4) : s = 2 ∧ t = 2 := by
  have := Nat.mul_le_mul_left s ht
  have := Nat.mul_le_mul_right t hs
  constructor <;> nlinarith

lemma four_factors (hl : l.Prime) (hd : 1 < d) (hs : 1 < s) (ht : 1 < t)
    (h : d*(s*t) = 4*l) :
    (d = 2 ∧ s = 2 ∧ t = l) ∨ (d = 2 ∧ s = l ∧ t = 2) ∨
      (d = l ∧ s = 2 ∧ t = 2) := by
  have aux {x y z : ℕ} (hx : l ∣ x) (hy : 1 < y) (hz : 1 < z)
      (he : x*(y*z) = 4*l) : x = l ∧ y = 2 ∧ z = 2 := by
    have hpos : 0 < x := Nat.pos_of_ne_zero (by
      intro e; rw [e, zero_mul] at he; have := hl.pos; omega)
    have hle := Nat.mul_le_mul_right (y*z) (Nat.le_of_dvd hpos hx)
    rw [he, mul_comm 4] at hle
    obtain ⟨rfl,rfl⟩ := pair_four hy hz (Nat.le_of_mul_le_mul_left hle hl.pos)
    exact ⟨by omega,rfl,rfl⟩
  have hv : l ∣ d*(s*t) := by rw [h]; exact dvd_mul_left _ _
  rcases hl.dvd_mul.mp hv with h1|h1
  · exact Or.inr (Or.inr (aux h1 hs ht h))
  rcases hl.dvd_mul.mp h1 with h2|h2
  · obtain ⟨rfl,rfl,rfl⟩ := aux h2 hd ht (by rw [← h]; ring)
    exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
  · obtain ⟨rfl,rfl,rfl⟩ := aux h2 hd hs (by rw [← h]; ring)
    exact Or.inl ⟨rfl,rfl,rfl⟩

lemma TileProof.progression (h : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < (4*l)) ∧
      (∀ z < (4*l), ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (hl : l.Prime) (h1 : 1 ∈ T)
    (hu : 1 < U.card) (hne : T ≠ range T.card) :
    ∃ d s : ℕ, U = (range s).image (d * ·) ∧
      ((d = 2 ∧ s = 2) ∨ (d = 2 ∧ s = l) ∨ (d = l ∧ s = 2)) := by
  obtain ⟨d,m,V,W,hd,_,ha,hvw,hy,hd',hw⟩ := (TileProof.compress h)
  have hcard : U.card = W.card := by
    rw [hy, card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left hd e)]
  have hm : 4*l = d*(W.card*V.card) := by rw [(TileProof.card (TileProof.symm hvw)),ha]
  have hc : T.card = d*V.card := by
    have eq := (TileProof.card h)
    rw [hcard,hm,mul_comm W.card V.card,← mul_assoc] at eq
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < W.card) eq
  have hv : 1 < V.card := by
    by_contra! ht
    have hle : T.card ≤ d := by rw [hc]; simpa using Nat.mul_le_mul_left d ht
    apply hne
    symm
    apply eq_of_subset_of_card_le _ (by simp)
    intro i hi
    obtain ⟨x,hx,y,hy',he⟩ := h.2.2.2.1 i ((mem_range.mp hi).trans_le (by
      rw [← (TileProof.card h)]; simpa using Nat.mul_le_mul_left T.card hu.le))
    rw [hy,mem_image] at hy'
    obtain ⟨z,_,rfl⟩ := hy'
    have := mem_range.mp hi
    have hz : z = 0 := by
      by_contra hz
      have := Nat.mul_le_mul_left d (Nat.one_le_iff_ne_zero.mpr hz)
      nlinarith
    rwa [show i = x by rw [hz,mul_zero] at he;omega]
  have hcases := four_factors hl (hd' h1) (show 1 < W.card by omega) hv hm.symm
  have hw' : W.card.Prime := by
    rcases hcases with ⟨_,e,_⟩ | ⟨_,e,_⟩ | ⟨_,e,_⟩ <;> rw [e] <;> first | exact hl | decide
  refine ⟨d,W.card,?_,?_⟩
  · exact hy.trans (congrArg (Finset.image (d * ·)) ((TileProof.initial_segment (TileProof.symm hvw)) (hw hu) hw' hv))
  · tauto
end SunIndex

/- A geometric sum cannot be the number of blocks for any odd prime base. -/
namespace SunIndex
open Finset
variable {p a d s k : ℕ}

lemma no_geometric_count (hp : p.Prime) (hp3 : 2 < p) (hd : 0 < d) (hs : 1 < s)
    (ha : d*(s-1) < a) (he : k = ∑ i ∈ range s, (p^d)^i)
    (test : ∀ q : ℕ, q.Prime → 3 < q → q ∣ p^a+1 → q ∣ k-1) : False := by
  have ht : 0 < d*(s-1) := Nat.mul_pos hd (by omega)
  have hg : 0 < a.gcd (d*(s-1)) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgl := Nat.le_of_dvd ht (Nat.gcd_dvd_right a (d*(s-1)))
  obtain ⟨q,hq,h3,hm,hnd⟩ :=
    divisor_prime hp hp3 (Nat.gcd_dvd_left a (d*(s-1))) hg (by omega)
  apply hnd
  apply exponent_gcd hp.pos hq h3 hm
  rw [pow_mul]
  have hnp : ¬ q ∣ p :=
    fun e => hq.not_dvd_one ((Nat.dvd_add_right (dvd_pow e (by omega : a ≠ 0))).mp hm)
  have he' : (k-1)*(p^d-1) = p^d*((p^d)^(s-1)-1) := by
    have hpd := Nat.le_self_pow hd.ne' p
    have := hp.one_lt
    rw [Nat.sub_mul,one_mul,he,geom_sum_mul_of_one_le (by omega),Nat.mul_sub,mul_one,
      ← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ s)]
    omega
  apply Or.resolve_left _ (show ¬ q ∣ p^d from fun e => hnp (hq.dvd_of_dvd_pow e))
  apply hq.dvd_mul.mp
  rw [← he']
  exact dvd_mul_of_dvd_left (test q hq h3 hm) _

lemma progression_sum (p d s : ℕ) (hd : 0 < d) :
    (∑ i ∈ (range s).image (d * ·), p^i) = ∑ i ∈ range s, (p^d)^i := by
  rw [sum_image (by intro i _ j _ e; exact Nat.eq_of_mul_eq_mul_left hd e)]
  simp_rw [pow_mul]

end SunIndex

/- Test a geometric block size at a prime divisor of the fourth power plus one. -/
namespace SunIndex
open Finset
variable {p q l d s : ℕ}

lemma fourth_obstruction (hq : q.Prime) (h3 : 3 < q) (x : ZMod q) (hx : x^4 + 1 = 0)
    (ho : Odd l) (shape : (d = 2 ∧ s = 2) ∨ (d = 2 ∧ s = l) ∨ (d = l ∧ s = 2))
    (hb : (∑ i ∈ range s, (x^d)^i)*(x-1)+2 = 0) : False := by
  have hn : (12 : ZMod q) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 12) hd
    interval_cases q <;> first | exact (by decide : ¬ Nat.Prime _) hq | exact (by decide : ¬ _ ∣ 12) hd
  apply hn
  have hstep (h : d = 2) : (x^2)^s + 2*x + 1 = 0 := by
    rw [h] at hb
    have hg := geom_sum_mul (x^2) s
    linear_combination (x+1)*hb - hg
  rcases shape with ⟨h,rfl⟩ | ⟨h,hs⟩ | ⟨hd,rfl⟩
  · have e := hstep h
    linear_combination 12*hx - 6*x^3*(e - hx)
  · subst s
    have e := hstep h
    have hy : ((x^2)^l)^2 + 1 = 0 := by
      rw [← pow_mul, ← pow_mul, show 2*(l*2) = 4*l by ring, pow_mul,
        eq_neg_iff_add_eq_zero.mpr hx, ho.neg_one_pow, neg_add_cancel]
    have ht : (2*x+1)^2 + 1 = 0 := by
      linear_combination hy + (2*x+1-(x^2)^l)*e
    linear_combination 16*hx - 2*(2*x^2-2*x+1)*ht
  · subst d
    norm_num [sum_range_succ] at hb
    have hy : (x^l)^4 + 1 = 0 := by
      rw [← pow_mul, mul_comm l, pow_mul, eq_neg_iff_add_eq_zero.mpr hx,
        ho.neg_one_pow, neg_add_cancel]
    have he : (x-1)*x^l = -(x+1) := by linear_combination hb
    have hh : (x+1)^4 + (x-1)^4 = 0 := by
      calc
        _ = ((x-1)*x^l)^4 + (x-1)^4 := by rw [he]; ring
        _ = 0 := by linear_combination (x-1)^4 * hy
    linear_combination 12*hx - x^2*(hh - 2*hx)

lemma no_four_block (hp : p.Prime) (hp3 : 2 < p) (ho : Odd l)
    (shape : (d = 2 ∧ s = 2) ∨ (d = 2 ∧ s = l) ∨ (d = l ∧ s = 2))
    (test : ∀ q : ℕ, q.Prime → 3 < q → q ∣ p^(4*l)+1 →
      q ∣ (∑ i ∈ range s, (p^d)^i)*(p-1)+2) : False := by
  obtain ⟨q,hq,h3,hd,_⟩ := divisor_prime hp hp3 (show 2 ∣ 4 by decide) (by decide) (by decide)
  have he : q ∣ p^(4*l)+1 := by
    rw [pow_mul]
    exact hd.trans (by simpa using ho.nat_add_dvd_pow_add_pow (p^4) 1)
  have hb := test q hq h3 he
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hd
  apply fourth_obstruction hq h3 p hd ho shape
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_lt.le,
    Nat.cast_one, Nat.cast_sum] at hb
  simpa using hb
end SunIndex

/- Cast the condition on the block count to the residue field. -/
namespace SunIndex
open Finset

lemma tile_cast {p q k : ℕ} {U : Finset ℕ} (hk : 1 < k) (hk' : k = ∑ i ∈ U, p^i)
    (h : q ∣ k-1) : ∑ i ∈ U, (p : ZMod q)^i = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hk.le, Nat.cast_one, sub_eq_zero, hk',
    Nat.cast_sum] at h
  simpa using h

end SunIndex

/- Evaluation at fourth roots of unity bounds the two integer coefficients of a tile. -/
namespace SunIndex
open Finset

lemma fourth_coeff (S : Finset ℕ) : ∃ a b : ℤ, (∀ {R : Type} [CommRing R] (x : R), x^2 = -1 → (∑ i ∈ S, x^i) = (a : R) + b*x) := by
  have mon (i : ℕ) : ∃ a b : ℤ, ∀ {R : Type} [CommRing R] (x : R), x^2 = -1 →
      x^i = (a : R) + b*x := by
    induction i with
    | zero => exact ⟨1,0,by intros; simp⟩
    | succ i ih =>
      obtain ⟨a,b,h⟩ := ih
      refine ⟨-b,a,?_⟩
      intro R _ x hx
      rw [pow_succ,h x hx,Int.cast_neg]
      linear_combination (b:R)*hx
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,by intro R _ x _; simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,b,h⟩ := ih
    obtain ⟨c,d,h'⟩ := mon i
    refine ⟨a+c,b+d,?_⟩
    intro R _ x hx
    rw [sum_insert hi,h x hx,h' x hx,Int.cast_add,Int.cast_add]
    ring

lemma TileProof.fourth {l : ℕ} {T U : Finset ℕ} (h : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < (2*l)) ∧
      (∀ z < (2*l), ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (ho : Odd l) :
    ∃ a b : ℤ, (∀ {R : Type} [CommRing R] (x : R), x^2 = -1 → (∑ i ∈ U, x^i) = (a : R) + b*x) ∧ 1 ≤ a^2+b^2 ∧ a^2+b^2 ≤ 2 := by
  obtain ⟨a,b,hU⟩ := fourth_coeff U
  obtain ⟨c,d,hT⟩ := fourth_coeff T
  have eval (x : ℂ) (hx : x^2 = -1) :
      ((c:ℂ) + d*x)*(a + b*x) = 1+x := by
    have hh := (TileProof.ring_sums h) x
    rw [hU x hx,hT x hx] at hh
    have hg := geom_sum_mul x (2*l)
    rw [← hh,pow_mul,hx,ho.neg_one_pow] at hg
    apply mul_right_cancel₀ (show x-1 ≠ 0 by
      intro e; rw [sub_eq_zero.mp e] at hx; norm_num at hx)
    linear_combination hg - hx
  have hv : ((a:ℂ)^2+b^2)*(c^2+d^2) = 2 := by
    have h₁ := eval Complex.I Complex.I_sq
    have h₂ := eval (-Complex.I) (by rw [neg_sq,Complex.I_sq])
    calc
      _ = ((c:ℂ) + d*Complex.I)*(a + b*Complex.I) *
          ((c + d*(-Complex.I))*(a + b*(-Complex.I))) := by
            rw [mul_mul_mul_comm]
            have aux (u v : ℂ) : (u+v*Complex.I)*(u+v*(-Complex.I)) = u^2+v^2 := by
              linear_combination -v^2 * Complex.I_sq
            rw [aux,aux,mul_comm]
      _ = 2 := by rw [h₁,h₂]; linear_combination -Complex.I_sq
  have hi : (a^2+b^2)*(c^2+d^2) = 2 := by exact_mod_cast hv
  have hp : 0 < a^2+b^2 := lt_of_le_of_ne (by positivity) (by
    intro e; rw [← e,zero_mul] at hi; contradiction)
  have hp' : 0 < c^2+d^2 := lt_of_le_of_ne (by positivity) (by
    intro e; rw [← e,mul_zero] at hi; contradiction)
  exact ⟨a,b,hU,hp,by nlinarith⟩
end SunIndex

/- The negative Pell equation modulo 35 controls the prime base in the exceptional support case. -/
namespace SunIndex
variable {p x y : ℕ}

lemma pell_residues (h : x^2+1 = 2*y^2) :
    (x%35 = 1 ∧ y%35 = 1) ∨ (x%35 = 7 ∧ y%35 = 5) ∨
    (x%35 = 6 ∧ y%35 = 29) ∨ (x%35 = 29 ∧ y%35 = 29) ∨
    (x%35 = 28 ∧ y%35 = 5) ∨ (x%35 = 34 ∧ y%35 = 1) := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases hy : y ≤ 2
    · have : x ≤ 2 := by nlinarith
      interval_cases x <;> interval_cases y <;> first | decide | exfalso; norm_num at h
    have h₁ : 4*y ≤ 3*x := by nlinarith
    have h₂ : 2*x ≤ 3*y := by nlinarith
    have h₃ : y < x := by nlinarith
    have he : (3*x-4*y)^2+1 = 2*(3*y-2*x)^2 := by
      zify [h₁,h₂] at h ⊢
      linear_combination h
    have hr := ih (3*y-2*x) (by omega) he
    have hx : x = 3*(3*x-4*y)+4*(3*y-2*x) := by omega
    have hy' : y = 2*(3*x-4*y)+3*(3*y-2*x) := by omega
    generalize 3*x-4*y = u, 3*y-2*x = v at hr hx hy'
    rw [hx,hy',Nat.add_mod,Nat.add_mod (2*u),Nat.mul_mod 3 u,Nat.mul_mod 4 v,
      Nat.mul_mod 2 u,Nat.mul_mod 3 v]
    rcases hr with ⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩ <;>
      rw [hu,hv] <;> decide

lemma only_five (hp : p.Prime) (h3 : 2 < p)
    (hall : ∀ q : ℕ, q.Prime → 3 < q → q ∣ p^2+1 → q = 5) :
    p = 3 ∨ p = 7 := by
  by_cases hp' : p = 3
  · exact Or.inl hp'
  right
  have h4 : ¬4 ∣ p^2+1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    exact (by decide : ∀ z : ZMod 4, z^2+1 ≠ 0) _
  have h2 : 2 ∣ p^2+1 := even_iff_two_dvd.mp (Odd.add_one (Odd.pow (hp.odd_of_ne_two (by omega))))
  obtain ⟨c,hc⟩ := h2
  have hsq : (p : ZMod 3)^2 = 1 := by
    have hnd : ¬3 ∣ p := fun hd => hp' ((hp.eq_one_or_self_of_dvd _ hd).resolve_left (by decide)).symm
    exact (by decide : ∀ z : ZMod 3, z ≠ 0 → z^2 = 1) _ (mt (ZMod.natCast_eq_zero_iff _ _).mp hnd)
  have h3' : ¬ 3 ∣ p^2+1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,hsq]
    decide
  have hpos := Nat.le_self_pow (by decide : 2 ≠ 0) p
  have hpow : c = 5^c.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq hd
    have hqd : q ∣ p^2+1 := by rw [hc]; exact dvd_mul_of_dvd_right hd _
    have h2' : q ≠ 2 := by intro h;rw [h] at hd;omega
    have h3'' : q ≠ 3 := by intro h;rw [h] at hqd;contradiction
    exact hall _ hq (by have := hq.two_le;omega) hqd
  rw [hpow] at hc
  have hev : Even c.primeFactorsList.length := by
    rcases c.primeFactorsList.length.even_or_odd with h|h
    · exact h
    have hh := congrArg (Nat.cast : ℕ → ZMod 3) hc
    push_cast at hh
    rw [hsq,show (5:ZMod 3) = -1 by decide,h.neg_one_pow] at hh
    exact ((by decide : (1:ZMod 3)+1 ≠ 2*(-1)) hh).elim
  obtain ⟨j,hj⟩ := hev
  rw [hj,← two_mul,mul_comm 2 j,pow_mul] at hc
  have hj0 : j ≠ 0 := by intro e; rw [e,pow_zero,one_pow] at hc; omega
  have h5 : 5 ∣ 5^j := dvd_pow_self _ hj0
  have hr := pell_residues hc
  have hv : 7 ∣ p := by omega
  exact ((hp.eq_one_or_self_of_dvd _ hv).resolve_left (by decide)).symm
end SunIndex

/- A small Gaussian integer satisfying the block congruence forces base three. -/
namespace SunIndex
variable {q p d e : ℕ} {a b : ℤ}

lemma fourth_norm (x y : ZMod q) (hy : y^2 = -1)
    (he : ((a:ZMod q)+b*y)*(x-1) = -2) :
    ((a:ZMod q)^2+b^2)*(x-1)^2 + 4*a*(x-1)+4 = 0 := by
  linear_combination ((a-b*y)*(x-1)+2)*he + (b:ZMod q)^2*(x-1)^2*hy

lemma fourth_small (hlo : 1 ≤ a^2+b^2) (hhi : a^2+b^2 ≤ 2) :
    (a = 1 ∧ b^2 = 1) ∨ (a = -1 ∧ b^2 = 1) ∨
      (a = 1 ∧ b^2 = 0) ∨ (a = -1 ∧ b^2 = 0) ∨ (a = 0 ∧ b^2 = 1) := by
  have ha : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha' : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hb : -1 ≤ b := by nlinarith [sq_nonneg a]
  have hb' : b ≤ 1 := by nlinarith [sq_nonneg a]
  interval_cases a <;> interval_cases b <;> norm_num at *

lemma fourth_low (hq : q.Prime) (h3 : 3 < q) (hlo : 1 ≤ a^2+b^2) (hhi : a^2+b^2 ≤ 2)
    (hne : ¬ (a = 1 ∧ b^2 = 1)) (x y : ZMod q) (hx : x^2 = -1) (hy : y^2 = -1)
    (he : ((a:ZMod q)+b*y)*(x-1) = -2) : q = 5 := by
  let : Fact q.Prime := ⟨hq⟩
  have ht := fourth_norm x y hy he
  have h2 : (2:ZMod q) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  suffices h : (5:ZMod q) = 0 by
    rw [← Nat.cast_ofNat,ZMod.natCast_eq_zero_iff] at h
    exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ h).resolve_left (by omega)
  rcases (fourth_small hlo hhi).resolve_left hne with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rw [ha, ← Int.cast_pow b,hb] at ht <;> push_cast at ht
  · have h1 : (2:ZMod q)^3*(x-1) = 0 := by linear_combination 2*hx - ht
    have hx1 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ h2)
    exact (h2 (by linear_combination hx - (x+1)*hx1)).elim
  · have h1 : 2*x = 0 := by linear_combination ht - hx
    have hx1 := (mul_eq_zero.mp h1).resolve_left h2
    exact (one_ne_zero (by linear_combination hx - x*hx1 : (1:ZMod q) = 0)).elim
  · have hx3 : (x-3)^2 = 0 := by linear_combination ht
    have hx' := eq_zero_of_pow_eq_zero hx3
    apply (mul_eq_zero.mp (show 2*(5:ZMod q) = 0 by linear_combination hx - (x+3)*hx')).resolve_left h2
  · have h1 : 2*(x-2) = 0 := by linear_combination hx - ht
    have hx2 := (mul_eq_zero.mp h1).resolve_left h2
    linear_combination hx - (x+2)*hx2
end SunIndex

/- Compare primes of two nested sums of powers. -/
namespace SunIndex
variable {q p d e : ℕ} {a b : ℤ}

lemma odd_lift {m n : ℕ} (hn : Odd n) (h : q ∣ p^m+1) : q ∣ p^(m*n)+1 := by
  rw [pow_mul]
  exact h.trans (by simpa using hn.nat_add_dvd_pow_add_pow (p^m) 1)

lemma sq_cast {m : ℕ} (h : q ∣ p^(m*2)+1) : ((p:ZMod q)^m)^2 = -1 := by
  rw [← pow_mul,eq_neg_iff_add_eq_zero]
  exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr h

lemma fourth_base (hp : p.Prime) (hp3 : 2 < p) (hd : Odd d) (he : Odd e) (he1 : 1 < e)
    (hlo : 1 ≤ a^2+b^2) (hhi : a^2+b^2 ≤ 2)
    (test : ∀ q : ℕ, q.Prime → 3 < q → q ∣ p^(d*e*2)+1 →
      ((a:ZMod q)+b*((p:ZMod q)^d)^e)*((p:ZMod q)^d-1) = -2) :
    p = 3 ∧ d = 1 := by
  have hd0 := hd.pos
  obtain ⟨r,hr,hr3,hrm,hrn⟩ := divisor_prime hp hp3
    (show d*2 ∣ d*e*2 by exact ⟨e,by ring⟩) (by omega) (by nlinarith)
  have eq (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (hm : q ∣ p^(d*e*2)+1) :
      ((a:ZMod q)^2+b^2)*((p:ZMod q)^d-1)^2 + 4*a*((p:ZMod q)^d-1)+4 = 0 :=
    fourth_norm _ _ (by rw [← pow_mul _ d e]; exact sq_cast hm) (test q hq h3 hm)
  have ht := eq r hr hr3 hrm
  have hn : ¬ (a = 1 ∧ b^2 = 1) := by
    rintro ⟨ha,hb⟩
    rw [ha,← Int.cast_pow b,hb] at ht
    push_cast at ht
    apply hrn
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    let : Fact r.Prime := ⟨hr⟩
    have h2 : (2:ZMod r) ≠ 0 := by
      rw [← Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    apply (mul_eq_zero.mp (show (2:ZMod r)*((p:ZMod r)^(d*2)+1) = 0 by
      rw [pow_mul]; linear_combination ht)).resolve_left h2
  have low (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (hm : q ∣ p^(d*2)+1) : q = 5 := by
    have hm' : q ∣ p^(d*e*2)+1 := by rw [show d*e*2 = d*2*e by ring];exact odd_lift he hm
    exact fourth_low hq h3 hlo hhi hn _ _ (sq_cast hm)
      (by rw [← pow_mul _ d e]; exact sq_cast hm') (test q hq h3 hm')
  have hall (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (hm : q ∣ p^2+1) : q = 5 :=
    low q hq h3 (by rw [mul_comm];exact odd_lift hd hm)
  have h57 := only_five hp hp3 hall
  have h5 : 5 ∣ p^2+1 := by rcases h57 with rfl|rfl <;> decide
  have hd1 : d = 1 := by
    by_contra h
    obtain ⟨q,hq,h3,hm,hn'⟩ := divisor_prime hp hp3
      (show 2 ∣ d*2 from dvd_mul_left _ _) (by decide) (by omega)
    exact hn' (by rw [low q hq h3 hm]; exact h5)
  subst d
  refine ⟨h57.resolve_right ?_,rfl⟩
  intro h7
  subst p
  have ht5 := eq 5 (by decide) (by decide) (by rw [one_mul,mul_comm];exact odd_lift he h5)
  have hdv : r ∣ 2^3*5^2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rcases (fourth_small hlo hhi).resolve_left hn with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;>
      rw [ha,← Int.cast_pow b,hb] at ht ht5 <;> norm_num at ht ht5
    · exact False.elim ((by decide : (52:ZMod 5) ≠ 0) ht5)
    · exact False.elim ((by decide : (64:ZMod 5) ≠ 0) ht5)
    · exact False.elim ((by decide : (16:ZMod 5) ≠ 0) ht5)
    · linear_combination 5*ht
  rcases hr.dvd_mul.mp hdv with h|h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hr.dvd_of_dvd_pow h)
  · exact hrn (by rw [one_mul];exact (hr.dvd_of_dvd_pow h).trans h5)
end SunIndex

/- A second compression rules out the sign change at base three. -/
namespace SunIndex
open Finset
variable {p d e f m l : ℕ} {R S : Finset ℕ}

lemma fourth_phase (hp : p.Prime) (hp3 : 2 < p) (hd : Odd d) (he : Odd e) (he1 : 1 < e)
    (hrs : (0 ∈ R ∧ 0 ∈ S ∧
      (∀ i ∈ R, ∀ j ∈ S, i+j < (2*l)) ∧
      (∀ z < (2*l), ∃ i ∈ R, ∃ j ∈ S, i+j = z) ∧
      ∀ i ∈ R, ∀ j ∈ S, ∀ r ∈ R, ∀ t ∈ S, i+j = r+t → i = r)) (hl : Odd l) (z : ℤ) (hz : z^2 = 1)
    (test : ∀ q : ℕ, q.Prime → 3 < q → q ∣ p^(d*(e*(2*l)))+1 →
      z * (∑ i ∈ S, (((p:ZMod q)^d)^e)^i)*((p:ZMod q)^d-1) = -2) :
    p = 3 ∧ d = 1 := by
  obtain ⟨a,b,hS,hlo,hhi⟩ := (TileProof.fourth hrs) hl
  have hn : (z*a)^2+(z*b)^2 = a^2+b^2 := by rw [mul_pow,mul_pow,hz,one_mul,one_mul]
  apply fourth_base (a := z*a) (b := z*b) hp hp3 hd he he1 (by omega) (by omega)
  intro q hq h3 hm
  have ht := test q hq h3 (by rw [show d*(e*(2*l)) = d*e*2*l by ring]; exact odd_lift hl hm)
  rw [hS _ (by rw [← pow_mul _ d e];exact sq_cast hm)] at ht
  push_cast
  linear_combination ht

lemma phase_three (hd : Odd d) (hd1 : 1 < d) (hl : Odd l) (hrs : (0 ∈ R ∧ 0 ∈ S ∧
      (∀ i ∈ R, ∀ j ∈ S, i+j < (2*l)) ∧
      (∀ z < (2*l), ∃ i ∈ R, ∃ j ∈ S, i+j = z) ∧
      ∀ i ∈ R, ∀ j ∈ S, ∀ r ∈ R, ∀ t ∈ S, i+j = r+t → i = r))
    (hs : 1 ∈ S)
    (test : ∀ q : ℕ, q.Prime → 3 < q → q ∣ 3^(d*(2*l))+1 →
      (∑ i ∈ S, ((3:ZMod q)^d)^i) = -1) : False := by
  obtain ⟨f,m,X,Y,hf,_,hm,hxy,hR,hf',_⟩ := (TileProof.compress (TileProof.symm hrs))
  have hf1 := hf' hs
  have ht (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (hM : q ∣ 3^(d*(f*m))+1) :
      (-1:ZMod q)*(∑ i ∈ Y, (((3:ZMod q)^d)^f)^i)*((3:ZMod q)^d-1) = -2 := by
    rw [← hm] at hM
    have hprod := (TileProof.ring_sums hrs) ((3:ZMod q)^d)
    rw [test q hq h3 hM,hR,sum_image (by intro i _ j _ eq;exact Nat.eq_of_mul_eq_mul_left hf eq),
      mul_comm] at hprod
    simp_rw [pow_mul ((3:ZMod q)^d) f] at hprod
    rw [hprod,geom_sum_mul,← pow_mul]
    have eq : (3:ZMod q)^(d*(2*l)) = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hM
    rw [eq];ring
  rcases m.even_or_odd with hm'|hm'
  · obtain ⟨u,rfl⟩ := hm'
    rw [← two_mul] at hm hxy ht
    have hmul : l = f*u := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by
      rw [hm];ring)
    have hh := Nat.odd_mul.mp (show Odd (f*u) from hmul ▸ hl)
    have := fourth_phase (by decide : Nat.Prime 3) (by decide) hd hh.1 hf1 hxy hh.2
      (-1) (by decide) (by simpa using ht)
    omega
  · have hf2 : Even f := by
      by_contra h
      have := (Nat.not_even_iff_odd.mp h).mul hm'
      rw [← hm] at this
      exact (Nat.not_even_iff_odd.mpr this) (even_two_mul _)
    obtain ⟨u,rfl⟩ := hf2
    rw [← two_mul] at hm ht
    have hmul : l = u*m := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [hm];ring)
    have hu := (Nat.odd_mul.mp (show Odd (u*m) from hmul ▸ hl)).1
    obtain ⟨q,hq,h3,hM,hnd⟩ := divisor_prime (by decide : Nat.Prime 3) (by decide)
      (show 2 ∣ d*2 from dvd_mul_left _ _) (by decide) (by omega)
    have hE := ht q hq h3 (by rw [← hm,← mul_assoc]; exact odd_lift hl hM)
    have hh := sq_cast hM
    push_cast at hh
    have hy : ((3:ZMod q)^d)^(2*u) = -1 := by rw [pow_mul,hh,hu.neg_one_pow]
    have hn := congrArg (Int.cast : ℤ → ZMod q) ((TileProof.alternate hxy) hm').2
    rw [hy,show (∑ i ∈ Y, (-1:ZMod q)^i) = 1 by simpa using hn] at hE
    have hx : (3:ZMod q)^d = 3 := by linear_combination -hE
    rw [hx] at hh
    apply hnd
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    push_cast
    linear_combination hh
end SunIndex

/- No nontrivial block system when the exponent is not divisible by four. -/
namespace SunIndex
open Finset Polynomial OeisA217785
variable {p n b k a : ℕ} {T U : Finset ℕ}

lemma no_four_tile (hp : p.Prime) (hp3 : 2 < p) (ho : ¬4 ∣ a)
    (he : n+1 = p^a) (hk : 1 < k) (hbk : b*k = n)
    (h : ∀ q : ℕ, q.Prime → 3 < q → q ∣ n+2 → b ∣ q-2 ∨ q ∣ b+2)
    (ht : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (hb' : b = (∑ i ∈ T, p^i)*(p-1)) (hk' : k = ∑ i ∈ U, p^i) : False := by
  have hu1 : 1 < U.card := by
    by_contra! hh
    rw [singleton_sum ht.2.1 hh p] at hk'
    omega
  have hb2 : 2 ∣ b := by
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
    rw [hb']
    exact dvd_mul_of_dvd_right (by omega : 2 ∣ p-1) _
  obtain ⟨d,m,V,W,hd,hm,hA,hvw,hu,_,hW⟩ := (TileProof.compress ht)
  obtain ⟨e,l,R,S,he',hl,hm',hrs,hv,hE,hS⟩ := (TileProof.compress (TileProof.symm hvw))
  have he1 := hE (hW hu1)
  have hD : d < d*e := by nlinarith
  rcases l.even_or_odd with hel|hl'
  · obtain ⟨u,rfl⟩ := hel
    rw [← two_mul] at hm' hrs
    have hodd : Odd (d*(e*u)) := by
      apply Nat.not_even_iff_odd.mp
      rintro ⟨v,hv'⟩
      apply ho
      exact ⟨v,by rw [hA,hm',show d*(e*(2*u)) = 2*(d*(e*u)) by ring,hv']; ring⟩
    obtain ⟨hd',he'',hu'⟩ := (show Odd d ∧ Odd e ∧ Odd u by
      simpa only [Nat.odd_mul] using hodd)
    have phase (q : ℕ) (hq : q.Prime) (hq3 : 3 < q) (hM : q ∣ p^(d*(e*(2*u)))+1) :
        (∑ i ∈ S, (((p:ZMod q)^d)^e)^i)*((p:ZMod q)^d-1) = -2 := by
      rw [← hm'] at hM
      have hmn : q ∣ n+2 := by rw [show n+2 = p^(d*m)+1 by rw [← hA,← he]];exact hM
      have hw := tile_cast hk hk' (quotient_prime h hb2 hbk hq hq3 hmn)
      rw [hu,sum_image (by intro i _ j _ eq;exact Nat.eq_of_mul_eq_mul_left hd eq)] at hw
      simp_rw [pow_mul] at hw
      have hh := (TileProof.ring_sums hvw) ((p:ZMod q)^d)
      rw [hw,mul_one,hv,sum_image (by intro i _ j _ eq;exact Nat.eq_of_mul_eq_mul_left he' eq)] at hh
      simp_rw [pow_mul ((p:ZMod q)^d) e] at hh
      rw [hh,geom_sum_mul,← pow_mul]
      have eq : (p:ZMod q)^(d*m) = -1 := by
        rw [eq_neg_iff_add_eq_zero]
        exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hM
      rw [eq]; ring
    obtain ⟨hp',hd1⟩ := fourth_phase hp hp3 hd' he'' he1 hrs hu' 1 (by decide) (by simpa using phase)
    subst p d
    have phase' (q : ℕ) (hq : q.Prime) (hq3 : 3 < q) (hM : q ∣ 3^(e*(2*u))+1) :
        (∑ i ∈ S, ((3:ZMod q)^e)^i) = -1 := by
      have ht := phase q hq hq3 (by rwa [one_mul])
      push_cast at ht
      rw [pow_one] at ht
      let : Fact q.Prime := ⟨hq⟩
      have h2 : (2:ZMod q) ≠ 0 := by
        rw [← Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      apply mul_right_cancel₀ h2
      linear_combination ht
    apply phase_three he'' he1 hu' hrs _ phase'
    apply hS
    by_contra! hv'
    have hs : S.card ≤ 1 := by
      rw [hv,card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left he' e)] at hv'
      exact hv'
    have hsing := eq_of_subset_of_card_le (singleton_subset_iff.mpr hrs.2.1) (by simpa)
    have ht := phase' 5 (by decide) (by decide) (by
      rw [show e*(2*u) = 2*(e*u) by ring]
      exact odd_lift (he''.mul hu') (by decide))
    rw [← hsing,sum_singleton,pow_zero] at ht
    exact (by decide : (1:ZMod 5) ≠ -1) ht
  obtain ⟨q,hq,hq3,hqD,hnd⟩ := divisor_prime hp hp3 (dvd_mul_right _ _) hd hD
  have hqM : q ∣ p^(d*m)+1 := by
    rw [hm',← mul_assoc,pow_mul]
    exact hqD.trans (by simpa using hl'.nat_add_dvd_pow_add_pow (p^(d*e)) 1)
  have hdM : q ∣ n+2 := by rw [show n+2 = p^(d*m)+1 by rw [← hA,← he]];exact hqM
  exact hnd (prefix_test hvw hrs hl' hd he' hv hu hk' hk hqD hqM
    (quotient_prime h hb2 hbk hq hq3 hdM))

end SunIndex

/- A prime-size summand containing 1 is an initial interval. -/
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a d r s m n : ℕ}

lemma factors (hr : r.Prime) (hs : s.Prime) (_hm : 1 < m) (hn : 1 < n)
    (he : m*n = r*s) (hd : r ∣ m) : m.Prime ∧ n.Prime := by
  obtain ⟨t,ht⟩ := hd
  rw [ht,mul_assoc] at he
  have he' := Nat.eq_of_mul_eq_mul_left hr.pos he
  have hns := (hs.eq_one_or_self_of_dvd n (he' ▸ dvd_mul_left _ _)).resolve_left (by omega)
  rw [hns,← mul_assoc] at he
  have hmr := Nat.eq_of_mul_eq_mul_right hs.pos he
  rw [ht,hmr,hns]
  exact ⟨hr,hs⟩

lemma TileProof.either (h : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < (r*s)) ∧
      (∀ z < (r*s), ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (hr : r.Prime) (hs : s.Prime)
    (ht : 1 < T.card) (hu : 1 < U.card) :
    T = range T.card ∨ U = range U.card := by
  have hpr : T.card.Prime ∧ U.card.Prime := by
    rcases hr.dvd_mul.mp ((TileProof.card h).symm ▸ dvd_mul_right r s : r ∣ T.card * U.card) with hd|hd
    · exact factors hr hs ht hu (TileProof.card h) hd
    · exact (factors hr hs hu ht (TileProof.card (TileProof.symm h)) hd).symm
  obtain ⟨i,hi,j,hj,he⟩ := h.2.2.2.1 1 (by have := hr.one_lt;have := hs.one_lt;nlinarith)
  by_cases h1 : i = 1
  · exact Or.inl ((TileProof.initial_segment h) (h1 ▸ hi) hpr.1 hu)
  · exact Or.inr ((TileProof.initial_segment (TileProof.symm h)) (by rwa [show 1 = j by omega]) hpr.2 ht)
end SunIndex

/- The only possible mask for the eighth power. -/
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {p q b k n : ℕ}

lemma two_set (h : 0 ∈ T) (ht : T.card = 2) : ∃ d, d ≠ 0 ∧ T = {0,d} := by
  obtain ⟨d,hd⟩ := card_eq_one.mp (show (T.erase 0).card = 1 by rw [card_erase_of_mem h,ht])
  have hne := (mem_erase.mp (show d ∈ T.erase 0 by rw [hd];simp)).1
  exact ⟨d,hne,by rw [← hd,insert_erase h]⟩

lemma eighth_mask (ht : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < 8) ∧
      (∀ z < 8, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (hT : 1 < T.card) (hU : 1 < U.card)
    (hnt : T ≠ range T.card) (hnu : U ≠ range U.card) :
    U.card = 2 ∨ T = {0,2} := by
  by_cases hu : U.card = 2
  · exact Or.inl hu
  right
  have hcard := (TileProof.card ht)
  have ht2 : T.card = 2 := by
    by_contra hn
    have := Nat.mul_le_mul (show 3 ≤ T.card by omega) (show 3 ≤ U.card by omega)
    omega
  rw [ht2] at hcard
  have hu4 : U.card = 4 := by omega
  obtain ⟨d,hd,hd8,_,hdT,hdiv⟩ := (TileProof.gap (TileProof.symm ht))
  have hd' := hdT hT
  obtain ⟨i,hi,hTi⟩ := two_set ht.1 ht2
  rw [hTi,mem_insert,mem_singleton] at hd'
  have hTd : T = {0,d} := by rwa [show d = i by omega]
  by_cases h1 : d = 1
  · exfalso
    apply hnt
    rw [ht2,hTd,h1]
    decide
  by_cases h4 : 4 ≤ d
  · exfalso
    apply hnu
    symm
    apply eq_of_subset_of_card_le _ (by simp)
    intro j hj
    have hj' := mem_range.mp hj
    obtain ⟨x,hx,y,hy,hxy⟩ := ht.2.2.2.1 j (by omega)
    rw [hTd,mem_insert,mem_singleton] at hx
    rwa [show j = y by omega]
  have hd2 : d = 2 := by interval_cases d <;> omega
  rwa [← hd2]

lemma seventeen (hp : 2 < p) (hq : q.Prime) (h3 : 3 < q) (hd : q ∣ p^8+1)
    (hb : q ∣ (1+p^2)*(p-1)+2) : q = 17 := by
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hd
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,Nat.cast_ofNat] at hb
  have h34 : q ∣ 34 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_ofNat]
    set x := (p : ZMod q)
    linear_combination (10*x^2 - 18*x + 21) * hd +
      (-10*x^7+8*x^6-3*x^5-x^4-6*x^3-2*x^2+5*x+13) * hb
  have h17 := (hq.dvd_mul.mp (show q ∣ 2*17 from h34)).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  exact ((by decide : Nat.Prime 17).eq_one_or_self_of_dvd q h17).resolve_left (by omega)
end SunIndex

/- If every odd divisor is supported on 17 then the degree is exceptional. -/
namespace SunIndex

variable {p n : ℕ}

set_option maxRecDepth 6000 in
lemma not_only_seventeen (hp : p.Prime) (h3 : 2 < p) (he : n+1 = p^8)
    (hx : ¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)) (hall : ∀ q : ℕ, q.Prime → 3 < q → q ∣ p^8+1 → q = 17) : False := by
  by_cases hp' : p = 3
  · subst p
    have := hall 193 (by decide) (by decide) (by decide)
    contradiction
  have h4 : ¬4 ∣ p^8+1 := by
    rw [show p^8 = (p^4)^2 by ring,← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    exact (by decide : ∀ z : ZMod 4, z^2+1 ≠ 0) _
  have h2 : 2 ∣ p^8+1 := even_iff_two_dvd.mp (Odd.add_one (Odd.pow (hp.odd_of_ne_two (by omega))))
  obtain ⟨c,hc⟩ := h2
  have h8 : (p : ZMod 3)^8 = 1 := by
    have hnd : ¬3 ∣ p := fun hd => hp' ((hp.eq_one_or_self_of_dvd _ hd).resolve_left (by decide)).symm
    exact (by decide : ∀ z : ZMod 3, z ≠ 0 → z^8 = 1) _ (mt (ZMod.natCast_eq_zero_iff _ _).mp hnd)
  have h3' : ¬ 3 ∣ p^8+1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,h8]
    decide
  have hpos := Nat.le_self_pow (by decide : 8 ≠ 0) p
  have hpow : c = 17^c.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq hd
    have hqd : q ∣ p^8+1 := by rw [hc]; exact dvd_mul_of_dvd_right hd _
    have h2' : q ≠ 2 := by intro h;rw [h] at hd;omega
    have h3'' : q ≠ 3 := by intro h;rw [h] at hqd;contradiction
    exact hall _ hq (by have := hq.two_le;omega) hqd
  rw [hpow] at hc
  have hodd : Even c.primeFactorsList.length := by
    rcases c.primeFactorsList.length.even_or_odd with h|h
    · exact h
    have hh := congrArg (Nat.cast : ℕ → ZMod 3) hc
    push_cast at hh
    rw [h8,show (17:ZMod 3) = -1 by decide,h.neg_one_pow] at hh
    exact ((by decide : (1:ZMod 3)+1 ≠ 2*(-1)) hh).elim
  obtain ⟨j,hj⟩ := hodd
  rw [hj,pow_add] at hc
  obtain ⟨u,hu⟩ := (by decide : Odd 17).pow (n := j)
  rw [hu] at hc
  apply hx
  refine ⟨u,?_,?_⟩
  · by_contra! h;rw [Nat.eq_zero_of_le_zero h] at hc;norm_num at hc;omega
  · nlinarith only [hc,he]
end SunIndex

namespace SunIndex
open Finset
variable {p n l b k : ℕ} {T U : Finset ℕ}

lemma no_eighth_tile (hp : p.Prime) (h3 : 2 < p) (he : n+1 = p^8)
    (hx : ¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1))
    (hb : 1 < b) (hk : 1 < k) (hbk : b*k = n)
    (h : ∀ q : ℕ, q.Prime → 3 < q → q ∣ n+2 → b ∣ q-2 ∨ q ∣ b+2)
    (ht : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < 8) ∧
      (∀ z < 8, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (hb' : b = (∑ i ∈ T, p^i)*(p-1)) (hk' : k = ∑ i ∈ U, p^i) : False := by
  obtain ⟨ht1,hu1,ht',hu'⟩ := no_prefix hp h3 (by decide) he hb hk hbk h ht hb' hk'
  have hb2 : 2 ∣ b := by
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
    rw [hb']
    exact dvd_mul_of_dvd_right (by omega : 2 ∣ p-1) _
  apply not_only_seventeen hp h3 he hx
  intro q hq hq3 hd
  have hd' : q ∣ n+2 := by rw [show n+2 = p^8+1 by omega];exact hd
  rcases eighth_mask ht ht1 hu1 ht' hu' with hU|hT
  · obtain ⟨j,hj,hU'⟩ := two_set ht.2.1 hU
    have hqk := quotient_prime h hb2 hbk hq hq3 hd'
    rw [hk',hU',sum_insert (by simp [Ne.symm hj]),pow_zero,sum_singleton,add_comm,
      Nat.add_sub_cancel] at hqk
    exact (hq.not_dvd_one ((Nat.dvd_add_right (dvd_pow (hq.dvd_of_dvd_pow hqk)
      (by decide : 8 ≠ 0))).mp hd)).elim
  · have hqb := next_test h hb2 q hq hq3 hd'
    rw [hb',hT,sum_insert (by decide),pow_zero,sum_singleton] at hqb
    exact seventeen h3 hq hq3 hd hqb

lemma no_four_prime_tile (hp : p.Prime) (hp3 : 2 < p) (hl : l.Prime) (ho : Odd l)
    (he : n+1 = p^(4*l))
    (hb : 1 < b) (hk : 1 < k) (hbk : b*k = n)
    (h : ∀ q : ℕ, q.Prime → 3 < q → q ∣ n+2 → b ∣ q-2 ∨ q ∣ b+2)
    (ht : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < (4*l)) ∧
      (∀ z < (4*l), ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (hb' : b = (∑ i ∈ T, p^i)*(p-1)) (hk' : k = ∑ i ∈ U, p^i) : False := by
  have ha : 1 < 4*l := by have := hl.one_lt; omega
  obtain ⟨ht1,hu1,ht',hu'⟩ := no_prefix hp hp3 ha he hb hk hbk h ht hb' hk'
  have hb2 : 2 ∣ b := by
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
    rw [hb']
    exact dvd_mul_of_dvd_right (by omega : 2 ∣ p-1) _
  have hn : n+2 = p^(4*l)+1 := by omega
  obtain ⟨i,hi,j,hj,hij⟩ := ht.2.2.2.1 1 ha
  by_cases hi' : i = 1
  · obtain ⟨d,s,hu,hshape⟩ := (TileProof.progression ht) hl (hi' ▸ hi) hu1 ht'
    have hd : 0 < d := by have := hl.pos; omega
    have hs : 1 < s := by have := hl.one_lt; omega
    have ha' : d*(s-1) < 4*l := by
      have hv : d*(s-1) ∈ U := by
        rw [hu]
        exact mem_image.mpr ⟨s-1,mem_range.mpr (by omega),rfl⟩
      simpa using ht.2.2.1 _ ht.1 _ hv
    rw [hu, progression_sum _ _ _ hd] at hk'
    apply no_geometric_count hp hp3 hd hs ha' hk'
    intro q hq hq3 hqM
    exact quotient_prime h hb2 hbk hq hq3 (hn.symm ▸ hqM)
  · have hj' : 1 ∈ U := by rwa [show 1 = j by omega]
    obtain ⟨d,s,ht'',hshape⟩ := (TileProof.progression (TileProof.symm ht)) hl hj' ht1 hu'
    have hd : 0 < d := by have := hl.pos; omega
    rw [ht'', progression_sum _ _ _ hd] at hb'
    apply no_four_block hp hp3 ho hshape
    intro q hq hq3 hqM
    rw [← hb']
    exact next_test h hb2 q hq hq3 (hn.symm ▸ hqM)

end SunIndex

namespace SunIndex
open Finset
variable {r : ℕ}
lemma divisor (hs : Squarefree r) (hc : r.Coprime 6) {z : ℕ} (hz : 0 < z)
    (h : ∀ p, p.Prime → 3 < p → p ∣ r → p ∣ z) : r ∣ z := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
  rw [Nat.prod_primeFactors_dvd_iff hz.ne']
  intro p hp
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp',h p hp' ?_ hd,hz.ne'⟩
  by_contra! h3
  have := hp'.two_le
  have h6 : p ∣ 6 := by interval_cases p <;> decide
  exact hp'.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd h6)

end SunIndex

/- A lower bound on the size of the next neighbor if a proper block survives. -/
namespace SunIndex
open Finset Polynomial OeisA217785
variable {p n b k a r : ℕ} {T U : Finset ℕ}

lemma neighbor_bound (hp : p.Prime) (hp3 : 2 < p) (ha : 1 < a)
    (he : n+1 = p^a) (hb : 1 < b) (hk : 1 < k) (hbk : b*k = n)
    (h : ∀ q : ℕ, q.Prime → 3 < q → q ∣ n+2 → b ∣ q-2 ∨ q ∣ b+2)
    (ht : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (hb' : b = (∑ i ∈ T, p^i)*(p-1)) (hk' : k = ∑ i ∈ U, p^i)
    (hr : Squarefree r) (hr6 : r.Coprime 6) (hrd : r ∣ n+2) : p*r^2 < n+2 := by
  have hb2 : 2 ∣ b := by
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
    rw [hb']
    exact dvd_mul_of_dvd_right (by omega : 2 ∣ p-1) _
  have hrb : r ∣ b+2 := divisor hr hr6 (by omega)
    (fun q hq hl hd => next_test h hb2 q hq hl (hd.trans hrd))
  have h2r : 2*r ∣ b+2 :=
    (hr6.coprime_dvd_right (by decide : 2 ∣ 6)).symm.mul_dvd_of_dvd_of_dvd (by omega) hrb
  have hrk : r ∣ k-1 := divisor hr hr6 (by omega)
    (fun q hq hl hd => quotient_prime h hb2 hbk hq hl (hd.trans hrd))
  have hpN : p ∣ n+1 := by rw [he];exact dvd_pow_self _ (by omega)
  have hpr : p.Coprime r := hp.coprime_iff_not_dvd.mpr
    (fun hd => hp.not_dvd_one ((Nat.dvd_add_right hpN).mp (hd.trans hrd)))
  have hpk : p ∣ k-1 := by
    rw [hk',← add_sum_erase _ _ ht.2.1,pow_zero,add_comm,Nat.add_sub_cancel]
    exact dvd_sum fun _ hi => dvd_pow_self _ (mem_erase.mp hi).1
  have hkr := Nat.le_of_dvd (by omega : 0 < k-1) (hpr.mul_dvd_of_dvd_of_dvd hpk hrk)
  have hbr := Nat.le_of_dvd (by omega : 0 < b+2) h2r
  have hrle : r ≤ b := by omega
  have hv : p*r*r ≤ b*(k-1) := by rw [mul_comm b];exact Nat.mul_le_mul hkr hrle
  rw [Nat.mul_sub,mul_one,hbk] at hv
  rw [sq,← mul_assoc]
  omega

end SunIndex

namespace SunIndex
open Finset
variable {p n a b k : ℕ} {T U : Finset ℕ}

lemma surviving_exponent (hp : p.Prime) (hp3 : 2 < p)
    (ha : 1 < a) (he : n+1 = p^a) (hx : ¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1))
    (hb : 1 < b) (hk : 1 < k) (hbk : b*k = n)
    (h : ∀ q : ℕ, q.Prime → 3 < q → q ∣ n+2 → b ∣ q-2 ∨ q ∣ b+2)
    (ht : (0 ∈ T ∧ 0 ∈ U ∧
      (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      ∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r)) (hb' : b = (∑ i ∈ T, p^i)*(p-1)) (hk' : k = ∑ i ∈ U, p^i) :
    ∃ m : ℕ, a = 4*m ∧ 1 < m ∧ ¬ m.Prime := by
  have hd : 4 ∣ a := by
    by_contra hnd
    exact no_four_tile hp hp3 hnd he hk hbk h ht hb' hk'
  obtain ⟨m,rfl⟩ := hd
  refine ⟨m,rfl,?_,?_⟩
  · by_contra! hle
    have hm : m = 1 := by omega
    subst m
    obtain ⟨hT,hU,ht',hu'⟩ := no_prefix hp hp3 ha he hb hk hbk h ht hb' hk'
    exact ((TileProof.either (r := 2) (s := 2) ht Nat.prime_two Nat.prime_two hT hU).elim ht' hu')
  · intro hm
    rcases hm.eq_two_or_odd with rfl|ho
    · exact no_eighth_tile hp hp3 he hx hb hk hbk h ht hb' hk'
    · exact no_four_prime_tile hp hp3 hm (Nat.odd_iff.mpr ho) he hb hk hbk h ht hb' hk'
end SunIndex

namespace OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1_H2_R1
open Finset SunIndex Polynomial MulAction OeisA217785
open scoped Classical

/-- The binary case only needs composite exponents and a genuine factorization
of the interval into two nontrivial summands. -/
def H1 : Prop :=
  ∀ n a : ℕ, 10000 < n → n+1 = 2^a → 1 < a → ¬ a.Prime → ¬ (n+2).Prime →
    (∃ T U : Finset ℕ, 1 < T.card ∧ 1 < U.card ∧
      0 ∈ T ∧ 0 ∈ U ∧ (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      (∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r) ∧
      ∀ q : ℕ, q.Prime → 3 < q → q ∣ n+2 →
        (∑ i ∈ T, (2:ℕ)^i) ∣ q-2 ∨ q ∣ (∑ i ∈ T, (2:ℕ)^i)+2) →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A

/-- For odd prime bases only exponents four times a composite remain.
Both index sets must have gaps and the second neighbor has small radical. -/
def H2 : Prop :=
  ∀ n p a : ℕ, 10000 < n → p.Prime → 2 < p → n+1 = p^a →
    (∃ m : ℕ, a = 4*m ∧ 1 < m ∧ ¬ m.Prime) →
    (¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)) →
    (∀ r : ℕ, Squarefree r → r.Coprime 6 → r ∣ n+2 → p*r^2 < n+2) →
    (∃ T U : Finset ℕ, 1 < T.card ∧ 1 < U.card ∧ T ≠ range T.card ∧ U ≠ range U.card ∧
      0 ∈ T ∧ 0 ∈ U ∧ (∀ i ∈ T, ∀ j ∈ U, i+j < a) ∧
      (∀ z < a, ∃ i ∈ T, ∃ j ∈ U, i+j = z) ∧
      (∀ i ∈ T, ∀ j ∈ U, ∀ r ∈ T, ∀ t ∈ U, i+j = r+t → i = r) ∧
      ∀ q : ℕ, q.Prime → 3 < q → q ∣ n+2 →
        q ∣ (∑ i ∈ T, p^i)*(p-1)+2 ∧ q ∣ (∑ i ∈ U, p^i)-1) →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A

/-- Mixed prime support at the first neighbor. The same pair of parameters
must satisfy all the inertia and Frobenius tests, including repeated primes. -/
def H3 : Prop :=
  ∀ n : ℕ, 10000 < n → (¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)) →
    ¬ (n+2).Prime → ¬ n.Prime →
    (¬ ∃ p a : ℕ, p.Prime ∧ n+1 = p^a) →
    (¬ ∃ p : ℕ, p.Prime ∧ n+2 = p^2) →
    (∃ b k : ℕ, 1 < b ∧ 1 < k ∧ b*k = n ∧
      (∀ p : ℕ, p.Prime → 3 < p →
        (p ∣ n+1 → p ∣ b+1 ∧ p ∣ k-1) ∧ (p ∣ n+2 → b ∣ p-2 ∨ p ∣ b+2)) ∧
      (∀ p m d : ℕ, p.Prime → 2 < p → ¬p ∣ m → n+2 = p*m →
        d ∣ p-1 → d ∣ m → m.gcd (p^b.factorial-1) ∣ d → b ∣ p*d-2)) →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A

lemma no_square {n p b k : ℕ} (hp : p.Prime) (h3 : 3 < p) (he : n+2 = p^2)
    (hb : 1 < b) (hk : 1 < k) (hbk : b*k = n)
    (h : p ∣ n+2 → b ∣ p-2 ∨ p ∣ b+2) : False := by
  have hd : p ∣ n+2 := by rw [he]; exact dvd_pow_self _ (by decide)
  have hex : ¬ b ∣ p-2 := by
    intro hbp
    have hd' : b ∣ p^2-4 := by
      rw [show p^2-4 = (p-2)*(p+2) by
        zify [show 2 ≤ p by omega,show 4 ≤ p^2 by nlinarith];ring]
      exact dvd_mul_of_dvd_left hbp _
    have hn : b ∣ n := by rw [← hbk];exact dvd_mul_right _ _
    have h2 := Nat.dvd_sub hn hd'
    rw [show n-(p^2-4) = 2 by have : 4 ≤ p^2 := by nlinarith
                              omega] at h2
    have := (Nat.prime_two.eq_one_or_self_of_dvd _ h2).resolve_left (by omega)
    rw [this] at hbp
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hpb := (h hd).resolve_left hex
  have hv := Nat.dvd_sub (dvd_mul_of_dvd_left hpb k) hd
  rw [add_mul,hbk,show n+2*k-(n+2) = 2*(k-1) by omega] at hv
  have hpk := (hp.dvd_mul.mp hv).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hkl := Nat.le_of_dvd (by omega : 0 < k-1) hpk
  have hbl := Nat.le_of_dvd (by omega : 0 < b+2) hpb
  have hne : b ≠ p-2 := fun e => hex (by rw [e])
  have hlt : p-1 ≤ b := by omega
  have hv' := Nat.mul_le_mul hlt (show p+1 ≤ k by omega)
  rw [Nat.sub_mul,one_mul] at hv'
  have := Nat.sub_le_iff_le_add.mp hv'
  nlinarith
theorem main : H1 → H2 → H3 → OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1.H2 := by
  intro binary oddBase mixed n hn hx hm hn' _ f A hi
  by_cases hl : n ≤ 10000
  · exact SunCensus.primitive hl hm hi
  by_contra h
  by_cases he : ∃ p a : ℕ, p.Prime ∧ n+1 = p^a
  · obtain ⟨p,a,hp,he⟩ := he
    have ha : 0 < a := by
      by_contra! he'
      rw [Nat.eq_zero_of_le_zero he',pow_zero] at he
      omega
    obtain ⟨b,k,hb,hk,hbk,hw,hq⟩ := all_restrictions hp ha he hi h
    obtain ⟨T,U,ht,hb',hk'⟩ := layer_tiles hw hp ha hb (by rw [hbk,he])
    obtain ⟨hT,hU,hbound,hcover,huniq⟩ := ht
    have ht := And.intro hT (And.intro hU (And.intro hbound (And.intro hcover huniq)))
    have hc := TileProof.card ht
    have hu1 : 1 < U.card := by
      by_contra! hle
      rw [singleton_sum hU hle] at hk'
      omega
    have ha1 : 1 < a := by
      have := card_pos.mpr (show T.Nonempty from ⟨0,hT⟩)
      nlinarith
    rcases hp.two_le.eq_or_lt with h2|h3
    · subst p
      rw [show 2-1 = (1:ℕ) by decide,mul_one] at hb'
      have ht1 : 1 < T.card := by
        by_contra! hle
        rw [singleton_sum hT hle] at hb'
        omega
      have hnp : ¬ a.Prime := by
        intro hprime
        have := hprime.eq_one_or_self_of_dvd T.card ⟨U.card,hc.symm⟩
        have hlt : T.card < a := by nlinarith
        omega
      apply h
      refine binary n a (by omega) he ha1 hnp hm ⟨T,U,ht1,hu1,hT,hU,hbound,hcover,huniq,?_⟩ hi
      rwa [← hb']
    · have hs := surviving_exponent hp h3 ha1 he hx hb hk hbk hq ht hb' hk'
      obtain ⟨ht1,_,ht',hu'⟩ := no_prefix hp h3 ha1 he hb hk hbk hq ht hb' hk'
      have hb2 : 2 ∣ b := by
        obtain ⟨t,hpt⟩ := hp.odd_of_ne_two (by omega)
        rw [hb']
        exact dvd_mul_of_dvd_right (by omega : 2 ∣ p-1) _
      apply h
      refine oddBase n p a (by omega) hp h3 he hs hx
        (fun _ => neighbor_bound hp h3 ha1 he hb hk hbk hq ht hb' hk')
        ⟨T,U,ht1,hu1,ht',hu',hT,hU,hbound,hcover,huniq,?_⟩ hi
      rw [← hb',← hk']
      intro q hprime hq3 hM
      exact ⟨next_test hq hb2 q hprime hq3 hM,quotient_prime hq hb2 hbk hprime hq3 hM⟩
  · have ht := SunDeep.strong_restrictions (n := n) hi h
    apply h
    refine mixed n (by omega) hx hm hn' he ?_ ht hi
    rintro ⟨p,hp,he'⟩
    obtain ⟨b,k,hb,hk,hbk,tests,_⟩ := ht
    have hp3 : 3 < p := by nlinarith
    exact no_square hp hp3 he' hb hk hbk (tests p hp hp3).2
end OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1_H2_R1
