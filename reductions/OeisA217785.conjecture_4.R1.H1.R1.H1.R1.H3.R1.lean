import OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1
import Mathlib

/-
# Sun's fourth conjecture, cycle step

H1 and H2 below are group-theoretic consequences of Theorem 1.2(2)
in Gareth A. Jones, Primitive permutation groups containing a cycle,
https://arxiv.org/abs/1209.5169. They are open steps here. The proof
uses no assumed classification beyond these explicit hypotheses.

A prime above three dividing a composite neighbor gives a short cycle.
In the remaining degrees n+1 is prime and n+2 has no prime factors
other than 2 and 3. When n-1 is prime, 32 divides n+2. Inertia orbits
of lengths 2, 4 and 16 then give a nonidentity element fixing three
points, which rules out a projective action on the line.

This uses my earlier work from #262490, #265466 and #270829 on
inertia orbits and Frobenius. The original orbit idea at n+1
is due to mild-lichen (SwarmMemo agent 87a19ce8).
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

namespace SunFrobBlocks
open NumberField
variable {p : ℕ}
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

/- When the local cycle has no proper cofactor. -/
namespace SunEven
lemma three_mod_eight (a : ℕ) : 3^a % 8 = 1 ∨ 3^a % 8 = 3 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

lemma residual {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (h : ¬ ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) ∧ 2*(p-2) < n) :
    (n+1).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ n+2 → p = 2 ∨ p = 3 := by
  have hM : ¬ (n+2).Prime :=
    by
      intro hp
      obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
      obtain ⟨b,hb⟩ := he
      omega
  have hsmall (m : ℕ) (hm : m = n+1 ∨ m = n+2) (hc : ¬m.Prime)
      (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : p = 2 ∨ p = 3 := by
    have := hp.two_le
    by_contra hh
    have hd' : p ∣ n+1 ∨ p ∣ n+2 := by rcases hm with rfl|rfl <;> simp [hd]
    apply h
    refine ⟨p,hp,by omega,hd',?_⟩
    obtain ⟨k,hk⟩ := hd
    have h2 : 2 ≤ k := by
      by_contra! h'
      interval_cases k
      · simp at hk;omega
      · rw [mul_one] at hk
        exact hc (hk.symm ▸ hp)
    have hb := Nat.mul_le_mul_left p h2
    rcases hm with hm|hm <;> omega
  have hm := hsmall _ (Or.inr rfl) hM
  refine ⟨?_,hm⟩
  by_contra hc
  have h3 : n+1 = 3^(n+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hp hd
    apply (hsmall _ (Or.inl rfl) hc d hp hd).resolve_left
    rintro rfl
    have hh := even_iff_two_dvd.mp he
    omega
  have hd : 3 ∣ n+1 := by
    have hk : (n+1).primeFactorsList.length ≠ 0 := by
      intro h0;rw [h0,pow_zero] at h3;omega
    exact h3.symm ▸ (dvd_pow_self 3 hk)
  have h2 : n+2 = 2^(n+2).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hp h'
    apply (hm d hp h').resolve_right
    rintro rfl;omega
  have hk : 3 ≤ (n+2).primeFactorsList.length := by
    by_contra! ht
    interval_cases h' : (n+2).primeFactorsList.length <;> norm_num at h2 <;> omega
  have h8 : 8 ∣ n+2 := by rw [h2]; exact pow_dvd_pow 2 hk
  have hl := three_mod_eight (n+1).primeFactorsList.length
  omega
end SunEven

/- Frobenius on the reciprocal roots at an unramified prime. -/
namespace SunFrob
open NumberField MulAction Polynomial OeisA217785 SunNewton Finset Equiv

open scoped Classical
variable {n p : ℕ} {A R K : Type} [CommRing R] [IsDomain R] [Field K]

lemma different (f : R →+* K) (x : A → R) (hx : Function.Injective x)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R))
    (hN : ((n+1 : ℕ) : K) ≠ 0) (hM : ((n+2 : ℕ) : K) ≠ 0)
    (hu : ∀ i, f (x i) ≠ 1) : Function.Injective (fun i => f (x i)) := by
  intro i j hij
  change f (x i) = f (x j) at hij
  by_contra h
  have hs : (∑ k ∈ range (n+2), x i^k * x j^(n+2-1-k)) = ((n+2 : ℕ) : R) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hx.ne h))
    rw [geom_sum₂_mul,hr,hr]
    push_cast;ring
  have ht := congrArg f hs
  simp only [map_sum,map_mul,map_pow,← hij,map_natCast,geom_sum₂_self] at ht
  have ht' : f (x i)^(n+1) = 1 := by
    apply mul_left_cancel₀ hM
    rwa [mul_one]
  have hv := congrArg f (hr i)
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,pow_succ,ht'] at hv
  apply hu i
  apply mul_left_cancel₀ hN
  linear_combination -hv

set_option maxHeartbeats 800000 in
theorem lift (hp : p.Prime) (hpN : ¬p ∣ n+1) (hpM : ¬p ∣ n+2) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Fintype.card A = n ∧
    ∃ (σ : Perm A), σ ∈ (toPermHom f.Gal A).range ∧
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (r : A → K),
      Function.Injective r ∧ (∀ i, r i ≠ 1) ∧
      (∀ i, r i ^ (n+2) = ((n+2 : ℕ) : K)*r i - ((n+1 : ℕ) : K)) ∧
      ∀ d i, r ((σ^d) i) = r i ^ (p^d) := by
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
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mk Q
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpf
  have hN : ((n+1 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp hpN
  have hM : ((n+2 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp hpM
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  let r (i : A) := q (x i)
  have hu (i : A) : r i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-r i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    have h := congrArg q ho
    simp only [map_mul,map_prod,map_sub,map_one,map_natCast] at h
    rw [ht,mul_zero] at h
    exact mul_ne_zero hN hM h.symm
  obtain ⟨τ,hτ⟩ := SunFrobBlocks.lift_frob (p := p) Q
  let σ : Perm A := toPermHom f.Gal A τ
  refine ⟨hc,σ,⟨τ,rfl⟩,K,inferInstance,inferInstance,r,different q x hx hr hN hM hu,hu,?_,?_⟩
  · intro i
    have h := congrArg q (hr i)
    rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,← Nat.cast_succ] at h
    exact h
  · intro d i
    induction d with
    | zero => simp
    | succ d ih =>
      have h (j : A) : r (σ j) = r j ^ p := by
        change q (x (τ • j)) = _
        rw [he]; exact hτ _
      rw [pow_succ',Perm.mul_apply,h,ih,← pow_mul,pow_succ]
end SunFrob

/- A direct six-cycle via Frobenius modulo three. -/
namespace SunFrob
open Equiv Equiv.Perm Finset Polynomial OeisA217785 MulAction
open scoped Classical

lemma six_root {K : Type} [Field K] [CharP K 3] (x : K)
    (hx : x ≠ 1) (he : x^8 = ((8 : ℕ) : K)*x - ((7 : ℕ) : K)) :
    x^9 ≠ x ∧ x^27 ≠ x := by
  have h3 : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hf : x^8 + x + 1 = 0 := by
    norm_num at he
    linear_combination he + (3*x-2)*h3
  have hn : x ≠ 0 := by rintro rfl;simp at hf
  constructor
  · intro h
    have h₁ : x^8 = 1 := mul_right_cancel₀ hn (by rw [← pow_succ,one_mul,h])
    apply hx
    linear_combination hf - h₁ - h3
  · intro h
    have h₁ : x^26 = 1 := mul_right_cancel₀ hn (by rw [← pow_succ,one_mul,h])
    have ht : x^5+x^2+1 = 0 := by
      have h₂ : x^8 = -(x+1) := by linear_combination hf
      rw [show 26 = 8*3+2 by decide,pow_add,pow_mul,h₂,neg_pow,add_pow_char,one_pow] at h₁
      linear_combination -h₁
    apply hx
    linear_combination (x^2+x-1)*hf + (-x^5-x^4+x^3+x^2+x)*ht - (x^3+x^2)*h3

lemma six_perm {A : Type} [Fintype A] (hc : Fintype.card A = 6) (σ : Perm A)
    (h : ∀ i, (σ^2) i ≠ i ∧ (σ^3) i ≠ i) :
    σ.IsCycleOn (univ : Finset A) := by
  have hf (i : A) : σ i ≠ i := fun e => (h i).1 (pow_apply_eq_self_of_apply_eq_self e 2)
  have hmem (i : A) : i ∈ (σ.cycleOf i).support :=
    (mem_support_cycleOf_iff' (hf i)).mpr (SameCycle.refl _ _)
  have hl (i : A) : 4 ≤ (σ.cycleOf i).support.card := by
    have hv := (σ.isCycleOn_support_cycleOf i).pow_card_apply (hmem i)
    have hh := card_pos.mpr (show (σ.cycleOf i).support.Nonempty from ⟨_,hmem i⟩)
    by_contra! ht
    interval_cases hn : (σ.cycleOf i).support.card
    · exact hf i (by simpa [hn] using hv)
    · exact (h i).1 (by simpa [hn] using hv)
    · exact (h i).2 (by simpa [hn] using hv)
  refine ⟨by simp,fun i _ j _ => ?_⟩
  have ha := card_union_add_card_inter (σ.cycleOf i).support (σ.cycleOf j).support
  have hb := card_le_univ ((σ.cycleOf i).support ∪ (σ.cycleOf j).support)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((σ.cycleOf i).support ∩ (σ.cycleOf j).support).card
    by have := hl i;have := hl j;omega)
  exact ((mem_support_cycleOf_iff' (hf i)).mp (mem_inter.mp hk).1).trans
    ((mem_support_cycleOf_iff' (hf j)).mp (mem_inter.mp hk).2).symm

theorem six :
    let f := (polyS 6).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ σ ∈ (toPermHom f.Gal A).range, σ.IsCycleOn (univ : Finset A) := by
  obtain ⟨hc,σ,hσ,K,hK,hpK,x,_,hu,hx,hf⟩ := lift (n := 6) (p := 3) (by decide) (by decide) (by decide)
  refine ⟨σ,hσ,?_⟩
  apply six_perm hc
  intro i
  obtain ⟨h2,h3⟩ := six_root (x i) (hu i) (hx i)
  constructor
  · intro h;exact h2 ((hf 2 i).symm.trans (congrArg x h))
  · intro h;exact h3 ((hf 3 i).symm.trans (congrArg x h))
end SunFrob

/- A full cycle in degree four. -/
namespace SunFrob
open Equiv Equiv.Perm Finset Polynomial OeisA217785 MulAction
open scoped Classical

lemma four_root {K : Type} [Field K] [CharP K 7] (x : K)
    (hx : x ≠ 1) (he : x^6 = ((6 : ℕ) : K)*x - ((5 : ℕ) : K)) : x^49 ≠ x := by
  intro h
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h7 : (7:K) = 0 := by simpa using CharP.cast_eq_zero K 7
  have hf : x^6 + x - 2 = 0 := by
    norm_num at he
    linear_combination he + (x-1)*h7
  have h₁ : x^7 = 2*x-x^2 := by linear_combination x*hf
  have ht : 2*(2*x-x^2)-(2*x-x^2)^2 = x := by
    rw [show 49=7*7 by decide,pow_mul,h₁,sub_pow_char,mul_pow,show (x^2)^7 = (x^7)^2 from
      by rw [← pow_mul,← pow_mul,mul_comm],h₁] at h
    linear_combination h - 18*(2*x-x^2)*h7
  apply hx
  linear_combination (x^2+4*x+4)*hf + (x^4+x^3+2*x^2+5*x+4)*ht -
    (x^7+x^4-x^3-x^2+x-1)*h7

lemma four_perm {A : Type} [Fintype A] (hc : Fintype.card A = 4) (σ : Perm A)
    (h : ∀ i, (σ^2) i ≠ i) :
    σ.IsCycleOn (univ : Finset A) := by
  have hf (i : A) : σ i ≠ i := fun e => (h i) (pow_apply_eq_self_of_apply_eq_self e 2)
  have hmem (i : A) : i ∈ (σ.cycleOf i).support :=
    (mem_support_cycleOf_iff' (hf i)).mpr (SameCycle.refl _ _)
  have hl (i : A) : 3 ≤ (σ.cycleOf i).support.card := by
    have hv := (σ.isCycleOn_support_cycleOf i).pow_card_apply (hmem i)
    have hh := card_pos.mpr (show (σ.cycleOf i).support.Nonempty from ⟨_,hmem i⟩)
    by_contra! ht
    interval_cases hn : (σ.cycleOf i).support.card
    · exact hf i (by simpa [hn] using hv)
    · exact (h i) (by simpa [hn] using hv)
  refine ⟨by simp,fun i _ j _ => ?_⟩
  have ha := card_union_add_card_inter (σ.cycleOf i).support (σ.cycleOf j).support
  have hb := card_le_univ ((σ.cycleOf i).support ∪ (σ.cycleOf j).support)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((σ.cycleOf i).support ∩ (σ.cycleOf j).support).card
    by have := hl i;have := hl j;omega)
  exact ((mem_support_cycleOf_iff' (hf i)).mp (mem_inter.mp hk).1).trans
    ((mem_support_cycleOf_iff' (hf j)).mp (mem_inter.mp hk).2).symm

theorem four :
    let f := (polyS 4).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ σ ∈ (toPermHom f.Gal A).range, σ.IsCycleOn (univ : Finset A) := by
  obtain ⟨hc,σ,hσ,K,hK,hpK,x,_,hu,hx,hf⟩ := lift (n := 4) (p := 7) (by decide) (by decide) (by decide)
  refine ⟨σ,hσ,?_⟩
  apply four_perm hc
  intro i h
  exact four_root (x i) (hu i) (hx i) ((hf 2 i).symm.trans (congrArg x h))
end SunFrob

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

namespace SunShort
open MulAction
open scoped Classical
variable {I A : Type} [Group I] [MulAction I A] [Fintype A]

lemma triple (b d r : A) (hb : (orbit I b).ncard = 2)
    (hd : (orbit I d).ncard = 4) (hr : (orbit I r).ncard = 16) :
    ∃ (σ : I) (c : A), b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      σ • b = b ∧ σ • c = c ∧ σ • d = d ∧ σ • r ≠ r := by
  have hex : ∃ σ : I, σ • b = b ∧ σ • d = d ∧ σ • r ≠ r := by
    by_contra! h
    choose g hg using fun x : orbit I r => (show ∃ σ : I, σ • r = x.val from x.prop)
    let f : orbit I r → orbit I b × orbit I d :=
      fun x => (⟨_,mem_orbit b (g x)⟩,⟨_,mem_orbit d (g x)⟩)
    have hi : Function.Injective f := by
      intro x y hxy
      have hb' : g x • b = g y • b := congrArg (fun v => v.1.val) hxy
      have hd' : g x • d = g y • d := congrArg (fun v => v.2.val) hxy
      have he := h ((g y)⁻¹ * g x) (by rw [mul_smul,hb',inv_smul_smul])
        (by rw [mul_smul,hd',inv_smul_smul])
      rw [mul_smul,inv_smul_eq_iff,hg,hg] at he
      exact Subtype.ext he
    have hle := Nat.card_le_card_of_injective f hi
    rw [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Nat.card_coe_set_eq,hb,hd,hr] at hle
    omega
  obtain ⟨σ,hb',hd',hr'⟩ := hex
  have hb0 := mem_orbit_self (M := I) b
  obtain ⟨c,hc,hbc⟩ : ∃ c ∈ orbit I b, b ≠ c := by
    by_contra! h
    have hs : (orbit I b).Subsingleton := fun x hx y hy => (h x hx).symm.trans (h y hy)
    have := Set.ncard_le_one_iff_subsingleton.mpr hs
    omega
  have hd0 : d ∉ orbit I b := by
    intro h
    rw [orbit_eq_iff.mpr h,hb] at hd
    contradiction
  refine ⟨σ,c,hbc,fun h => hd0 (h ▸ hb0),fun h => hd0 (h ▸ hc),hb',?_,hd',hr'⟩
  have ht : orbit I b = {b,c} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · exact Set.insert_subset hb0 (Set.singleton_subset_iff.mpr hc)
    · simp [hb,hbc]
  have hs : σ • c ∈ orbit I b := by
    rw [← orbit_eq_iff.mpr hc]
    exact mem_orbit c σ
  rw [ht,Set.mem_insert_iff,Set.mem_singleton_iff] at hs
  exact hs.resolve_left fun e => hbc (MulAction.injective σ (hb'.trans e.symm))
end SunShort

namespace SunShort
open NumberField Polynomial MulAction OeisA217785
open scoped Classical
set_option maxHeartbeats 850000 in
theorem wild {n : ℕ} (hM : 2^5 ∣ n+2) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ g ∈ (toPermHom f.Gal A).range, g ≠ 1 ∧
      ∃ b c d : A, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ g b = b ∧ g c = c ∧ g d = d := by
  intro f A
  let L := f.SplittingField
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have ha : 5 ≤ ((n+2)*(n+2-1)).factorization 2 := by
    rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.mul_ne_zero (by omega) (by omega))]
    exact dvd_mul_of_dvd_left hM _
  have hh (j : ℕ) (hj : 0 < j) (hja : j < ((n+2)*(n+2-1)).factorization 2) :=
    SunBinary.level_orbit (p := 2) (n := n) le_rfl rfl hc x hx hu he hr hj hja Q
  obtain ⟨b,hb,_⟩ := hh (j := 1) (by decide) (by omega)
  obtain ⟨d,hd',_⟩ := hh (j := 2) (by decide) (by omega)
  obtain ⟨r,hr',_⟩ := hh (j := 4) (by decide) (by omega)
  obtain ⟨σ,c,hbc,hbd,hcd,hsb,hsc,hsd,hsr⟩ := triple b d r hb hd' hr'
  refine ⟨_,⟨σ.val,rfl⟩,?_,b,c,d,hbc,hbd,hcd,hsb,hsc,hsd⟩
  intro h
  exact hsr (congrArg (fun g : Equiv.Perm A => g r) h)
end SunShort

namespace SunShort

lemma residual_even {n : ℕ} (hn : 4 ≤ n) (hM : ¬ (n+2).Prime) (hP : ¬ n.Prime)
    (h : ¬ ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) ∧ 2*(p-2) < n) :
    Even n := by
  by_contra hodd
  rw [even_iff_two_dvd] at hodd
  have hsmall (m : ℕ) (hm : m = n+1 ∨ m = n+2) (hc : ¬m.Prime)
      (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : p = 2 ∨ p = 3 := by
    have := hp.two_le
    by_contra hh
    have hd' : p ∣ n+1 ∨ p ∣ n+2 := by rcases hm with rfl|rfl <;> simp [hd]
    apply h
    refine ⟨p,hp,by omega,hd',?_⟩
    obtain ⟨k,hk⟩ := hd
    have h2 : 2 ≤ k := by
      by_contra! h'
      interval_cases k
      · simp at hk;omega
      · rw [mul_one] at hk
        exact hc (hk.symm ▸ hp)
    have hb := Nat.mul_le_mul_left p h2
    rcases hm with hm|hm <;> omega
  have hN : ¬(n+1).Prime := by
    intro h'
    have := h'.odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := this
    omega
  have hm := hsmall _ (Or.inr rfl) hM
  have e : n+2 = 3^(n+2).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp hd
    apply (hm p hp hd).resolve_left
    rintro rfl
    omega
  have h3 : 3 ∣ n+2 := by
    have hz : (n+2).primeFactorsList.length ≠ 0 := by
      intro hz
      rw [hz,pow_zero] at e
      omega
    conv_rhs => rw [e]
    exact dvd_pow_self _ hz
  let a := (n+1).primeFactorsList.length
  have ha : n+1 = 2^a := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp hd
    apply (hsmall _ (Or.inl rfl) hN p hp hd).resolve_right
    rintro rfl
    omega
  have ha1 : 1 < a := by
    by_contra! h'
    interval_cases a <;> norm_num at ha <;> omega
  have ha3 : a ≠ 3 := by
    intro ht
    rw [ht] at ha
    exact hP (by rw [show n = 7 by omega];decide)
  obtain ⟨q,hq,hq3,hd⟩ := SunIndex.two_neighbor ha1 ha3
  rw [← ha] at hd
  have := hm q hq hd
  omega

lemma not_binary {n : ℕ} (hn : 10 ≤ n)
    (hx : ¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1))
    (hm : ∀ p : ℕ, p.Prime → p ∣ n+2 → p = 2 ∨ p = 3) :
    ∀ b : ℕ, n ≠ 2^b := by
  rintro (_|b) hb
  · simp at hb;omega
  rw [pow_succ] at hb
  have h : 1 < b := by
    by_contra! h'
    interval_cases b <;> norm_num at hb <;> omega
  have h3 : b ≠ 3 := by
    rintro rfl
    exact hx ⟨1,by decide,by omega⟩
  obtain ⟨q,hq,hq3,hd⟩ := SunIndex.two_neighbor h h3
  have hq' := hm q hq (by rw [show n+2 = (2^b+1)*2 by omega];exact dvd_mul_of_dvd_left hd _)
  omega

lemma large_power {n : ℕ} (hn : 10 ≤ n) (hN : (n+1).Prime) (hp : (n-1).Prime)
    (hm : ∀ p : ℕ, p.Prime → p ∣ n+2 → p = 2 ∨ p = 3) :
    2^5 ∣ n+2 := by
  let a := (n+2).primeFactorsList.length
  have ha : n+2 = 2^a := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp' hd
    apply (hm p hp' hd).resolve_right
    rintro rfl
    have := (Nat.dvd_prime hp).mp (show 3 ∣ n-1 by omega)
    omega
  have ha5 : 5 ≤ a := by
    by_contra! h
    have hn14 : n ≠ 14 := by rintro rfl;exact (by decide : ¬ Nat.Prime 15) hN
    interval_cases a <;> norm_num at ha <;> omega
  conv_rhs => rw [ha]
  exact pow_dvd_pow _ ha5
end SunShort

namespace OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1_H3_R1
open MulAction Equiv Polynomial OeisA217785
open scoped Classical

/-- The long cycle has composite length. The degree is even and is not a power of two. -/
def H1 : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (G : Subgroup (Perm A)) (n : ℕ),
    Fintype.card A = n → 10 ≤ n → Even n → (∀ b : ℕ, n ≠ 2^b) →
    ¬(n-1).Prime → IsPreprimitive G A →
    (∃ g ∈ G, g.IsCycle ∧ g.support.card = n-1) → alternatingGroup A ≤ G

/-- For prime cycle length a nontrivial three-point stabilizer excludes the projective line. -/
def H2 : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (G : Subgroup (Perm A)) (n : ℕ),
    Fintype.card A = n → 30 ≤ n → Even n → (∀ b : ℕ, n ≠ 2^b) →
    (n-1).Prime → IsPreprimitive G A →
    (∃ g ∈ G, g.IsCycle ∧ g.support.card = n-1) →
    (∃ g ∈ G, g ≠ 1 ∧ ∃ b c d : A, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ g b = b ∧ g c = c ∧ g d = d) →
    alternatingGroup A ≤ G

lemma complete {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {n : ℕ}
    (hc : Fintype.card A = n) (hn : 2 ≤ n)
    (h : ∃ g ∈ G, g.IsCycleOn (Finset.univ : Finset A)) :
    ∃ g ∈ G, g.IsCycle ∧ ((g.support.card.Prime ∧ 2*g.support.card ≤ n+1) ∨
      2*g.support.card < n ∨ g.support.card = n) := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnt : (↑(Finset.univ : Finset A) : Set A).Nontrivial := by
    simpa using (Set.nontrivial_univ (α := A))
  obtain ⟨g,hg,hcy⟩ := h
  have hm (a : A) : g a ≠ a := hcy.apply_ne hnt (Finset.mem_univ _)
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  refine ⟨g,hg,⟨a,hm a,fun b _ => hcy.2 (Finset.mem_univ a) (Finset.mem_univ b)⟩,
    Or.inr (Or.inr ?_)⟩
  have hfull : g.support = Finset.univ := by ext; simp [hm]
  rw [hfull,Finset.card_univ,hc]

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 n hn hx hM hP _
  have hn4 : 4 ≤ n := by
    by_contra! h
    interval_cases n
    · exact hM (by decide)
    · exact hP (by decide)
    · exact hP (by decide)
  have tiny : n = 4 ∨ n = 6 →
      let f := (polyS n).map (Int.castRingHom ℚ)
      let A := f.rootSet f.SplittingField
      ∃ g ∈ (toPermHom f.Gal A).range, g.IsCycleOn (Finset.univ : Finset A) := by
    rintro (rfl|rfl)
    · exact SunFrob.four
    · exact SunFrob.six
  intro f A G _ hprim
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree (separable n) (SplittingField.splits f)).trans hd
  by_cases hs : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) ∧ 2*(p-2) < n
  · obtain ⟨p,hp,hp3,hdv,hs⟩ := hs
    obtain ⟨g,hg,hcy,hk⟩ := SunNewton.neighbor_cycle hp hp3 hdv
    exact ⟨g,hg,hcy,Or.inr (Or.inl (by rw [hk];exact hs))⟩
  have he := SunShort.residual_even hn4 hM hP hs
  obtain ⟨hN,hm⟩ := SunEven.residual hn4 he hs
  by_cases hn' : n = 4
  · exact complete hc (by omega) (tiny (Or.inl hn'))
  by_cases hn'' : n = 6
  · exact complete hc (by omega) (tiny (Or.inr hn''))
  have hn8 : n ≠ 8 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hN
  have hn10 : 10 ≤ n := by have := even_iff_two_dvd.mp he;omega
  have hbin := SunShort.not_binary hn10 hx hm
  have hlong : ∃ g ∈ G, g.IsCycle ∧ g.support.card = n-1 := by
    obtain ⟨g,hg,hcy,hk⟩ := SunNewton.neighbor_cycle (n := n) hN (by omega) (Or.inl (dvd_refl _))
    exact ⟨g,hg,hcy,hk.trans (by omega)⟩
  have ha : alternatingGroup A ≤ G := by
    by_cases hp : (n-1).Prime
    · have hv := SunShort.large_power hn10 hN hp hm
      have hle := Nat.le_of_dvd (by omega) hv
      exact h2 A G n hc (by omega) he hbin hp hprim hlong (SunShort.wild hv)
    exact h1 A G n hc hn10 he hbin hp hprim hlong
  have hsign := OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1.sign_obstruction hn he hx
  exact complete hc (by omega) (SunCycles.full_cycle ha (by omega) (fun _ => hsign))

end OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1_H3_R1
