import OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1
import Mathlib

/-
# Primitivity in the remaining cases of Sun’s fourth conjecture

The argument works for every multiplicity of a prime p > 3 dividing
either neighbor, assuming rational irreducibility and composite n+2.

* Inertia has one orbit of each size p, p(p−1), ..., p^(a−1)(p−1)
  in each nonzero noncentral residue class. Use the derivative to
  bound the sum of the orders and then count the possible orbits.
* In a moving block, the intersections of cardinal prime to p have
  total size 0, p or a divisor of p−1. The key is a comparison of
  equal levels by successive approximation. This settles n+2.
* At n+1, a moving block would meet a noncentral orbit at level k
  in more than one point, in order prime to p. A larger level j in
  the same block would force a p^(j−k)-th power approximation. One
  more Frobenius divisibility test contradicts the exact order.
  The central orbit of size p(p−1) then forces a block too large.

This develops the earlier inertia arguments of #262490, #270829 and
#273001. The idea of using the short orbit for a prime exactly
dividing n+1 is due to mild-lichen, SwarmMemo agent 87a19ce8.
-/

namespace SunFamilies
open OeisA217785 Polynomial
open scoped Classical

def Primitive (n : ℕ) : Prop :=
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  MulAction.IsPreprimitive (MulAction.toPermHom f.Gal A).range A

end SunFamilies

/- Finite orders at a prime of a Dedekind domain. -/
namespace SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hp : P.IsMaximal]
  {x y : R} {m n : ℕ}

def Exact (P : Ideal R) (x : R) (m : ℕ) : Prop := x ∈ P^m ∧ x ∉ P^(m+1)

noncomputable def ord (P : Ideal R) (x : R) : ℕ := multiplicity P (Ideal.span {x})

omit hp in
lemma Exact.eq (h : Exact P x m) : ord P x = m := by
  apply multiplicity_eq_of_dvd_of_not_dvd
  · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact h.1
  · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact h.2

lemma exact_ord (P : Ideal R) [hP : P.IsMaximal] (hx : x ≠ 0) : Exact P x (ord P x) := by
  classical
  have h : ∃ n : ℕ, x ∉ P^n := by
    by_contra! he
    have ht : x ∈ ⨅ n : ℕ, P^n := Ideal.mem_iInf.mpr he
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hP.isPrime.ne_top,Ideal.mem_bot] at ht
    exact hx ht
  have h1 := Nat.find_spec h
  have h2 : Nat.find h ≠ 0 := fun hh => h1 (by simp [hh])
  have he : Exact P x (Nat.find h - 1) := by
    refine ⟨by_contradiction (Nat.find_min h (by omega)),?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]
  rwa [he.eq]

omit hp in
lemma Exact.unique (h : Exact P x m) (g : Exact P x n) : m = n := h.eq.symm.trans g.eq

omit hp in
lemma Exact.emul (h : Exact P x m) : emultiplicity P (Ideal.span {x}) = ↑m := by
  rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem]
  exact h

lemma Exact.mul (h : Exact P x m) (g : Exact P y n) (h0 : P ≠ ⊥) : Exact P (x*y) (m+n) := by
  have ht : emultiplicity P (Ideal.span {x*y}) = ↑(m+n) := by
    rw [← Ideal.span_singleton_mul_span_singleton,emultiplicity_mul (Ideal.prime_of_isPrime h0 hp.isPrime),
      h.emul,g.emul,Nat.cast_add]
  rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem] at ht
  exact ht

omit [IsDedekindDomain R] hp in
lemma unit (hx : x ∉ P) : Exact P x 0 := ⟨by simp,by simpa using hx⟩

lemma Exact.pow (h : Exact P x m) (h0 : P ≠ ⊥) (k : ℕ) : Exact P (x^k) (k*m) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact unit (fun h => hp.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h h0

omit [IsDedekindDomain R] hp in
lemma Exact.pos (h : Exact P x m) : 0 < m ↔ x ∈ P := by
  constructor
  · exact fun he => Ideal.pow_le_self he.ne' h.1
  · intro he
    by_contra! hn
    exact h.2 (by simpa [show m = 0 by omega] using he)

omit [IsDedekindDomain R] hp in
lemma Exact.nz (h : Exact P x m) : x ≠ 0 := by
  rintro rfl
  exact h.2 (Ideal.zero_mem _)

omit [IsDedekindDomain R] hp in
lemma Exact.lower (h : Exact P x m) (hn : n ≤ m) : x ∈ P^n := Ideal.pow_le_pow_right hn h.1

omit [IsDedekindDomain R] hp in
lemma Exact.add_hi (h : Exact P x m) (hy : y ∈ P^(m+1)) : Exact P (x+y) m := by
  refine ⟨(P^m).add_mem h.1 (Ideal.pow_le_pow_right (by omega : m ≤ m+1) hy),fun he => h.2 ?_⟩
  simpa using (P^(m+1)).sub_mem he hy

lemma Exact.div (h : Exact P (x*y) n) (g : Exact P x m) (h0 : P ≠ ⊥) :
    m ≤ n ∧ Exact P y (n-m) := by
  have hy := exact_ord P (right_ne_zero_of_mul h.nz)
  rw [h.unique (g.mul hy h0),Nat.add_sub_cancel_left]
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

def node (p i : ℕ) := if i = 0 then 2 else p^i

lemma node_pos (hp : 2 < p) (i : ℕ) : 2 ≤ node p i := by
  unfold node
  split
  · exact le_rfl
  · exact (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)

lemma node_le (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) : node p i ≤ M := by
  unfold node
  split
  · exact hM
  · exact split_bound hp hM hi

lemma node_eq (hp : p.Prime) (hp2 : 2 < p) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) :
    (M.choose (node p i)).factorization p + i = (M*(M-1)).factorization p := by
  by_cases h : i = 0
  · subst i
    have he := double_choose hM (show 2 ≤ 2 from le_rfl)
    have he' : M.choose 2 * 2 = M*(M-1) := by simpa using he
    have hv := congrArg (fun z : ℕ => z.factorization p) he'
    rw [Nat.factorization_mul (Nat.choose_pos hM).ne' (by decide),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hp2)] at hv
    exact hv
  rw [node,if_neg h]
  exact choose_node hp (by omega) hM (split_pow hp hM hi)

lemma dominates (hp : p.Prime) (hk : 2 ≤ k) (hk' : k ≤ M) :
    ∃ i ≤ (M*(M-1)).factorization p, node p i ≤ k ∧
      (M*(M-1)).factorization p - i ≤ (M.choose k).factorization p := by
  have := choose_lower hp hk hk'
  let i := (M*(M-1)).factorization p - (M.choose k).factorization p
  refine ⟨i, Nat.sub_le _ _,?_,by unfold i; omega⟩
  unfold node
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
    Exact P (p : 𝓞 L) (P.ramificationIdx ℤ) := by
  have he := exact_ord P (show (p : 𝓞 L) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  let J := Ideal.span {(p : ℤ)}
  have hJ : J ≠ ⊥ := by simpa [J] using hp.out.ne_zero
  have hmap : J.map (algebraMap ℤ (𝓞 L)) = Ideal.span {(p : 𝓞 L)} := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx J P hJ]
  rwa [Ideal.ramificationIdx'_spec (n := ord P p)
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
    Exact P (n : 𝓞 L) (n.factorization p * P.ramificationIdx ℤ) := by
  let m := n / p^(n.factorization p)
  have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp.out hn
  have he : p^(n.factorization p) * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have h := ((ram_exact (p := p) P).pow (over_ne p P) (n.factorization p)).mul
    (unit (mt (under_nat (p := p) P).mp hm)) (over_ne p P)
  rwa [← Nat.cast_pow,← Nat.cast_mul,he,add_zero] at h

omit hP in
lemma exact_smul (σ : P.inertia Gal(L/ℚ)) {x : 𝓞 L} {m : ℕ} (hx : Exact P x m) :
    Exact P (σ.val • x) m := by
  refine ⟨SunLift.preserves σ _ hx.1,fun h => hx.2 ?_⟩
  simpa using SunLift.preserves σ⁻¹ _ h

end SunNewton

namespace SunNewton
variable {p a e d i j w : ℕ}

def width (p i : ℕ) := if i = 0 then p-2 else p^i*(p-1)
def weight (p a e d i : ℕ) := (a-i)*e + node p i*d
def Low (p a e d i : ℕ) := i ≤ a ∧ ∀ j ≤ a, weight p a e d i ≤ weight p a e d j

lemma node_step (hp : 2 < p) (i : ℕ) : node p (i+1) = node p i + width p i := by
  simp only [node,width,Nat.succ_ne_zero,if_false,pow_succ]
  split
  · subst i
    simp only [pow_zero,one_mul]
    omega
  · rw [Nat.mul_sub,mul_one,Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (by omega))]

lemma width_mono (hp : 2 < p) (h : i ≤ j) : width p i ≤ width p j := by
  unfold width
  split
  · split
    · exact le_rfl
    · exact (show p-2 ≤ p-1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · rw [if_neg (by omega : j ≠ 0)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

lemma weight_step (hp : 2 < p) (hi : i < a) :
    weight p a e d (i+1) + e = weight p a e d i + width p i*d := by
  unfold weight
  rw [node_step hp,add_mul,show a-i = a-(i+1)+1 by omega, add_mul,one_mul]
  omega

lemma two_low (hp : 2 < p) (hi : Low p a e d i) (hj : Low p a e d j) (hij : i < j) :
    width p i*d = e := by
  have h₁ := hi.2 (i+1) (by have := hj.1; omega)
  have h₂ := hj.2 (j-1) (by have := hj.1; omega)
  have h₃ := weight_step (e := e) (d := d) hp (show i < a by have := hj.1; omega)
  have h₄ := weight_step (e := e) (d := d) hp (show j-1 < a by have := hj.1; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h₄
  have h₅ := Nat.mul_le_mul_right d (width_mono hp (by omega : i ≤ j-1))
  omega

lemma low_exists (p a e d : ℕ) : ∃ i, Low p a e d i := by
  obtain ⟨i,hi,h⟩ := Finset.exists_min_image (Finset.range (a+1)) (weight p a e d)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),
    fun j hj => h j (Finset.mem_range.mpr (by omega))⟩

lemma two_slopes (hp : 2 < p) (hi : Low p a e d i) (hj : Low p a e d j) (h : i ≠ j) :
    ∃ t < a, width p t*d = e := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨i,lt_of_lt_of_le h hj.1,two_low hp hi hj h⟩
  · exact ⟨j,lt_of_lt_of_le h hi.1,two_low hp hj hi h⟩

lemma first_low (hp : 2 < p) (h : e ≤ (p-2)*d) : Low p a e d 0 := by
  refine ⟨Nat.zero_le _,?_⟩
  intro j hj
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have he := weight_step (e := e) (d := d) hp (show j < a by omega)
    have hm := Nat.mul_le_mul_right d (width_mono hp (Nat.zero_le j))
    rw [show width p 0 = p-2 from rfl] at hm
    exact (ih (by omega)).trans (by omega)

lemma low_derivative (hp : 2 < p) (ha : 1 ≤ a) (he : 0 < e)
    (hw : (p-2)*w < e) (hi : Low p a e d i)
    (ht : weight p a e d i = a*e+w+d) :
    (p-1)*d = e+w := by
  have h1 := hi.2 1 ha
  have hu : weight p a e d 1 + e = a*e + p*d := by
    unfold weight
    rw [show node p 1 = p by simp [node],add_right_comm,← Nat.succ_mul,Nat.succ_eq_add_one,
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
  · rw [weight,show node p 0 = 2 from rfl,Nat.sub_zero,two_mul] at ht
    omega
  rcases i with _|i
  · change weight p a e d 1 = a*e+w+d at ht
    rw [Nat.sub_mul,one_mul]
    omega
  have hv := hi.2 (i+1) (by have := hi.1; omega)
  have hs := weight_step (e := e) (d := d) hp (show i+1 < a from hi.1)
  have hh : p^(i+1) ≥ 2 := (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)
  rw [width,if_neg (by omega : i+1 ≠ 0), mul_assoc (p^(i+1))] at hs
  have hm := Nat.mul_le_mul hh hd
  omega
end SunNewton

namespace SunNewton
open NumberField Finset
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x t : 𝓞 L} {M a d e i k : ℕ}

lemma term_le (_hp2 : 2 < p) (ha : (M*(M-1)).factorization p = a)
    (hd : 0 < d) (hi : Low p a e d i) (hk : 2 ≤ k) (hk' : k ≤ M) :
    weight p a e d i ≤ (M.choose k).factorization p * e + k*d ∧
    ((M.choose k).factorization p * e + k*d = weight p a e d i →
      ∃ j, Low p a e d j ∧ k = node p j) := by
  obtain ⟨j,hj,hjk,hv⟩ := dominates hp.out hk hk'
  rw [ha] at hj hv
  have hle := hi.2 j hj
  have hm := Nat.mul_le_mul_right e hv
  have hm' := Nat.mul_le_mul_right d hjk
  have ht : weight p a e d j ≤ (M.choose k).factorization p * e + k*d :=
    Nat.add_le_add hm hm'
  refine ⟨hle.trans ht,fun he => ⟨j,⟨hj,fun r hr => ht.trans (he.symm ▸ hi.2 r hr)⟩,?_⟩⟩
  apply le_antisymm _ hjk
  by_contra! hn
  have hlt := Nat.mul_lt_mul_of_pos_right hn hd
  unfold weight at *
  omega

lemma term_exact (hx : x ∉ P) (ht : Exact P t d) (hk : k ≤ M) :
    Exact P (t^k*x^(M-k)*(M.choose k : 𝓞 L))
      ((M.choose k).factorization p * P.ramificationIdx ℤ + k*d) := by
  have h0 := over_ne p P
  have h := ((ht.pow h0 k).mul ((unit hx).pow h0 (M-k)) h0).mul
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
    (ht : Exact P t d) (hd : 0 < d) (hi : Low p a e d i) :
    let S := (x+t)^M - x^M - M*x^(M-1)*t
    S ∈ P^(weight p a e d i) ∧
      (Exact P S (weight p a e d i) ∨ ∃ r < a, width p r*d = e) := by
  intro S
  let f := fun k => t^k*x^(M-k)*(M.choose k : 𝓞 L)
  have hf (k : ℕ) (hk : k ∈ Icc 2 M) : Exact P (f k) ((M.choose k).factorization p * e + k*d) :=
    he ▸ term_exact (p := p) hx ht (mem_Icc.mp hk).2
  have hS : S = ∑ k ∈ Icc 2 M, f k := (taylor x t hM).symm
  rw [hS]
  refine ⟨Ideal.sum_mem _ fun k hk => (hf k hk).lower
    (term_le hp2 ha hd hi (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).1,?_⟩
  by_cases hc : ∃ r < a, width p r*d = e
  · exact Or.inr hc
  left
  have hi' : i ≤ (M*(M-1)).factorization p := ha.symm ▸ hi.1
  have hmem := mem_Icc.mpr ⟨node_pos hp2 i,node_le hp.out hM hi'⟩
  have heq := node_eq hp.out hp2 hM hi'
  rw [ha] at heq
  have ht' : Exact P (f (node p i)) (weight p a e d i) := by
    unfold weight
    rw [show a-i = (M.choose (node p i)).factorization p by omega]
    exact hf _ hmem
  rw [← add_sum_erase _ f hmem]
  apply ht'.add_hi
  apply Ideal.sum_mem
  intro k hk
  obtain ⟨hne,hk'⟩ := mem_erase.mp hk
  obtain ⟨hle,hmin⟩ := term_le hp2 ha hd hi (mem_Icc.mp hk').1 (mem_Icc.mp hk').2
  apply (hf _ hk').lower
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
lemma exact_prod (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact P (x i) (w i))
    (s : Finset A) : Exact P (∏ i ∈ s, x i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact unit (fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (hw i).mul ih h0

lemma threshold_exact (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact P (x i) (w i))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ u*w i < e) :
    Exact P ((∏ i, (X + C (x i))).coeff (Fintype.card A - s.card)) (∑ i ∈ s, w i) := by
  classical
  rw [Finset.prod_X_add_C_coeff _ _ (by rw [card_univ];omega),card_univ,
    Nat.sub_sub_self (card_le_univ s)]
  have hmem : s ∈ univ.powersetCard s.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  rw [← add_sum_erase _ _ hmem]
  apply (exact_prod h0 x w hw s).add_hi
  apply Ideal.sum_mem
  intro t ht
  obtain ⟨hne,ht'⟩ := mem_erase.mp ht
  have he := (mem_powersetCard.mp ht').2
  have hlt := cost_strict w s t hs (fun h => hne (eq_of_subset_of_card_le h he.le).symm)
  rw [he] at hlt
  apply (exact_prod h0 x w hw t).lower
  by_contra! hn
  have := Nat.mul_le_mul_left u (show (∑ i ∈ t, w i) ≤ ∑ i ∈ s, w i by omega)
  omega

lemma threshold_bound (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact P (x i) (w i))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ u*w i < e) {k v : ℕ} (hk : k ≤ Fintype.card A)
    (hv : Exact P ((∏ i, (X + C (x i))).coeff k) v) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e ≤ u*v + k*e ∧
    (Fintype.card A - s.card < k → u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e < u*v + k*e) := by
  classical
  rw [Finset.prod_X_add_C_coeff _ _ (by rwa [card_univ]),card_univ] at hv
  obtain ⟨t,ht,hle⟩ : ∃ t ∈ univ.powersetCard (Fintype.card A - k), (∑ i ∈ t, w i) ≤ v := by
    by_contra! hn
    exact hv.2 (Ideal.sum_mem _ fun t ht => (exact_prod h0 x w hw t).lower (hn t ht))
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

lemma width_strict (hp : 2 < p) (h : i < j) : width p i < width p j := by
  rw [width,width,if_neg (show j ≠ 0 by omega)]
  split
  · exact (show p-2 < p-1 by omega).trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega : 1 < p) h) (by omega)

lemma node_mono (hp : 2 < p) (h : i ≤ j) : node p i ≤ node p j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [node_step hp]; exact ih.trans (Nat.le_add_right _ _)

lemma last_vertex (hp : 2 < p) (hj : j < a) (hi : i ≤ a) :
    weight p a (width p j) 1 (j+1) ≤ weight p a (width p j) 1 i ∧
    (j+1 < i → weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 i) := by
  rcases le_or_gt i (j+1) with h|h
  · refine ⟨?_,fun ht => (not_lt_of_ge h ht).elim⟩
    suffices aux : ∀ r, i ≤ r → r ≤ j+1 →
        weight p a (width p j) 1 r ≤ weight p a (width p j) 1 i from aux _ h le_rfl
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r _ ih =>
      intro hl
      have hs := weight_step (d := 1) (e := width p j) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_mono hp (show r ≤ j by omega)
      exact le_trans (by omega) (ih (by omega))
  · suffices aux : weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 i from
      ⟨aux.le,fun _ => aux⟩
    have hl : j+1 ≤ i := h.le
    suffices aux : ∀ r, j+1 ≤ r → r ≤ a → j+1 < r →
        weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 r from aux _ hl hi (by omega)
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => omega
    | succ r hr ih =>
      intro hle _
      have hs := weight_step (d := 1) (e := width p j) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_strict hp (show j < r by omega)
      rcases hr.eq_or_lt with he|he
      · rw [he]
        omega
      · exact (ih (by omega) he).trans (by omega)

lemma last_coeff (hp : p.Prime) (hp2 : 2 < p) (ha : (M*(M-1)).factorization p = a)
    (hj : j < a) (hk : 2 ≤ k) (hk' : k ≤ M) :
    let f := fun t => (M.choose t).factorization p * width p j + t
    f (node p (j+1)) ≤ f k ∧ (node p (j+1) < k → f (node p (j+1)) < f k) := by
  let : Fact p.Prime := ⟨hp⟩
  intro f
  have hi : Low p a (width p j) 1 (j+1) := ⟨hj, fun i hi => (last_vertex hp2 hj hi).1⟩
  have heq := node_eq hp hp2 (by omega : 2 ≤ M) (by rw [ha]; exact hj : j+1 ≤ (M*(M-1)).factorization p)
  rw [ha] at heq
  have h : f (node p (j+1)) = weight p a (width p j) 1 (j+1) := by
    unfold f weight
    rw [show a-(j+1) = (M.choose (node p (j+1))).factorization p by omega,mul_one]
  rw [h]
  obtain ⟨hle,hm⟩ := term_le hp2 ha (show 0 < 1 by decide) hi hk hk'
  rw [mul_one] at hle hm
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
    (hs : ∀ i, i ∈ s ↔ width p j * ord P (1-x i) < P.ramificationIdx ℤ) :
    n-s.card+2 = p^(j+1) := by
  classical
  let w (i : A) := ord P (1-x i)
  let f (k : ℕ) := ((n+2).choose k).factorization p
  have hw (i : A) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have h0 := over_ne p P
  have he := ((ram_exact (p := p) P).pos).mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hcoeff (k : ℕ) (hk : k ≤ n) :
      Exact P ((∏ i, (X + C (1-x i))).coeff k) (f (k+2)*P.ramificationIdx ℤ) := by
    rw [binomial_coeff hc x hx hu hr]
    exact nat_exact P (Nat.choose_pos (by omega)).ne'
  have hsmall := card_le_univ s
  rw [hc] at hsmall
  have hsum := threshold_exact h0 _ w hw s hs
  rw [hc] at hsum
  have hval := hsum.unique (hcoeff (n-s.card) (by omega))
  let b := node p (j+1)
  have hb : 2 ≤ b := node_pos hp2 _
  have hb' : b ≤ n+2 := node_le hp.out (by omega) (by rw [ha];exact hj)
  have ht := threshold_bound h0 _ w hw s hs (by rw [hc];omega : b-2 ≤ Fintype.card A)
    (hcoeff (b-2) (by omega))
  rw [hc,hval,Nat.sub_add_cancel hb] at ht
  have hh := count_at_vertex he f hb hb' (fun _ => last_coeff hp.out hp2 ha hj)
    (Nat.sub_le _ _) ht.1 ht.2
  simpa [b,node] using hh
end SunNewton

namespace SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x y : 𝓞 L} {n a d e w : ℕ}

lemma root_order (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (ht : Exact P (1-x) d) (hd : 0 < d) :
    ∃ r < a, width p r*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  have ht' : Exact P (x-1) d := by
    constructor
    · simpa using (P^d).neg_mem ht.1
    · exact fun h => ht.2 (by simpa using (P^(d+1)).neg_mem h)
  have h₁ : (1 : 𝓞 L) ∉ P := fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h := (minimum_terms hp2 (by omega : 2 ≤ n+2) h₁ ha he ht' hd hi).2
  apply h.resolve_left
  intro h
  apply h.nz
  rw [add_sub_cancel,hr,one_pow,one_pow]
  push_cast
  ring

lemma derivative_order (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e) (hx : x ∉ P)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hy : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hw : Exact P (1-x) w) (hd : Exact P (y-x) d) :
    Exact P ((x+(y-x))^(n+2) - x^(n+2) - ((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) (a*e+w+d) := by
  have h₀ := over_ne p P
  have h := nat_exact (p := p) P (Nat.mul_ne_zero (by omega) (by omega) : (n+2)*(n+2-1) ≠ 0)
  rw [ha,he] at h
  have h' := (h.mul hw h₀).mul hd h₀
  have heq : (((n+2)*(n+2-1) : ℕ) : 𝓞 L)*(1-x)*(y-x) =
      x * ((x+(y-x))^(n+2) - x^(n+2) - ((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) := by
    rw [add_sub_cancel,hy,hr,mul_sub x,show x*(((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) =
      ((n+2 : ℕ) : 𝓞 L)*x^(n+2)*(y-x) by rw [show n+2-1 = n+1 by omega,pow_succ' x (n+1)]; ring,hr]
    rw [show n+2-1 = n+1 by omega]
    push_cast
    ring
  rw [heq] at h'
  exact (h'.div (unit hx) h₀).2

lemma pair_order (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (ha' : 1 ≤ a) (he : P.ramificationIdx ℤ = e) (hx : x ∉ P)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hy : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hw : Exact P (1-x) w) (hd : Exact P (y-x) d)
    (hw' : (p-2)*w < e) (hd' : 0 < d) :
    (p-1)*d = e+w ∨ ∃ r < a, 1 ≤ r ∧ width p r*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  obtain ⟨hmem,h⟩ := minimum_terms hp2 (by omega : 2 ≤ n+2) hx ha he hd hd' hi
  have hder := derivative_order ha he hx hr hy hw hd
  rcases h with h|⟨r,hra,h⟩
  · exact Or.inl (low_derivative hp2 ha' (by omega) hw' hi (h.unique hder))
  by_cases hr0 : r = 0
  · subst r
    rw [show width p 0 = p-2 from rfl] at h
    have hz := first_low (a := a) hp2 h.ge
    have hv := hz.2 i hi.1
    change a*e+2*d ≤ weight p a e d i at hv
    rw [two_mul] at hv
    have hwd : w < d := lt_of_not_ge fun hn => by
      have := Nat.mul_le_mul_left (p-2) hn
      omega
    exact (hder.2 (Ideal.pow_le_pow_right (by omega : a*e+w+d+1 ≤ weight p a e d i) hmem)).elim
  exact Or.inr ⟨r,hra,by omega,h⟩
end SunNewton

namespace SunNewton
open NumberField IsDedekindDomain MulAction Finset
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hP : P.IsMaximal]
    {x y : R} {k : ℕ}

lemma fraction (hx : Exact P x k) (hy : Exact P y k) (h0 : P ≠ ⊥) :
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
  exact (hx.mul (unit hap) h0).2 hh

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] {p : ℕ} [hp : Fact p.Prime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

lemma order_fixed (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
    ∀ (z : 𝓞 M) (d : ℕ), Exact Q (algebraMap (𝓞 M) (𝓞 L) z) d →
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
  have ht : Exact J (p : 𝓞 M) 1 := ⟨by simpa using h1,SunTame.unramified (p := p) Q⟩
  have hz0 : z ≠ 0 := fun h => hz.nz (by rw [h,map_zero])
  let m := ord J z
  have hm := ht.pow h0 m
  rw [mul_one] at hm
  obtain ⟨a,b,ha,hb,he⟩ := fraction (exact_ord J hz0) hm h0
  let f := algebraMap (𝓞 M) (𝓞 L)
  have ha' : f a ∉ Q := mt (Ideal.mem_under _ _).mpr ha
  have hb' : f b ∉ Q := mt (Ideal.mem_under _ _).mpr hb
  have he' := congrArg f he
  rw [map_mul,map_mul,map_pow,map_natCast] at he'
  have h := hz.mul (unit ha') (over_ne p Q)
  rw [show algebraMap (𝓞 M) (𝓞 L) z * f a = _ from he'] at h
  have ht' := ((ram_exact (p := p) Q).pow (over_ne p Q) m).mul (unit hb') (over_ne p Q)
  exact ⟨m, (h.unique ht').trans (mul_comm _ _)⟩

lemma orbit_order {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x : A → 𝓞 L)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (i : A) {d : ℕ} (hd : Exact Q (x i) d) :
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
  have ht : ∀ j ∈ s, Exact Q (x j) d := by
    intro j hj
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hj
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact exact_smul σ hd
  change Exact Q (∏ j ∈ s, x j) (∑ _j ∈ s, d)
  suffices h : ∀ t ⊆ s, Exact Q (∏ j ∈ t, x j) (∑ _j ∈ t, d) from h _ (subset_refl _)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    rw [prod_empty,sum_empty]
    exact unit (fun he => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr he))
  | @insert j t hj ih =>
    intro h
    rw [prod_insert hj,sum_insert hj]
    exact (ht j (h (mem_insert_self _ _))).mul (ih (fun _ hu => h (mem_insert_of_mem hu))) (over_ne p Q)

end SunNewton

/- A bound on the prime-to-p part of inertia acting on a difference of roots. -/
namespace SunNewton
open NumberField IsDedekindDomain MulAction
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hP : P.IsMaximal]
    {x y : R} {d k : ℕ}

lemma expand (hx : Exact P x d) (hy : y ∈ P^d) (h0 : P ≠ ⊥) :
    ∃ c : R, y-c*x ∈ P^(d+1) := by
  have he := Ideal.irreducible_pow_sup_of_ge (show Ideal.span {x} ≠ ⊥ by
    rw [Ne,Ideal.span_singleton_eq_bot];exact hx.nz) (Ideal.prime_of_isPrime h0 hP.isPrime).irreducible
    (d+1) (by rw [hx.emul]; exact_mod_cast Nat.le_succ d)
  rw [show multiplicity P (Ideal.span {x}) = d from hx.eq] at he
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

lemma fixed_order {z t : 𝓞 L} (h0 : Q ≠ ⊥) (ht : Exact Q t d)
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

lemma denominator {z t : 𝓞 L} (h0 : Q ≠ ⊥) (hz : Exact Q z d)
    (ht : Exact Q t (k*d)) (hf : σ.val • t = t) :
    (σ^k).val • z-z ∈ Q^(d+1) := by
  obtain ⟨c,hc⟩ := expand hz (SunLift.preserves σ d hz.1) h0
  have hpow := pow_error (SunLift.preserves σ d hz.1) (Ideal.mul_mem_left _ _ hz.1) hc k
  rw [← smul_pow',mul_pow] at hpow
  have hpow' := hz.pow h0 k
  have hu := (Q^(k*d+1)).sub_mem (fixed_order σ h0 ht hpow'.1 hf) hpow
  have h1 : c^k-1 ∈ Q := by
    by_contra hn
    apply ((unit hn).mul hpow' h0).2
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

lemma moved (h0 : Q ≠ ⊥) (hd : Exact Q (σ.val • x-x) d)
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
  apply ((unit hm).mul hd h0).2
  rw [zero_add]
  simpa [z] using (Q^(d+1)).neg_mem h

lemma cannot_move (hd : Exact Q (σ.val • x-x) d)
    (hc : p.Coprime (orderOf σ)) (hk : k.Coprime (orderOf σ))
    (he : k*d = l*Q.ramificationIdx ℤ) : False := by
  have h0 := over_ne p Q
  have ht := (ram_exact (p := p) Q).pow h0 l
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
    (hw : Exact Q (1-x) w) (hw' : (p-2)*w < Q.ramificationIdx ℤ)
    (hc : (p*(p-1)).Coprime (orderOf σ)) : σ.val • x = x := by
  by_contra h
  have hd := exact_ord Q (sub_ne_zero.mpr h)
  have hd' := hd.pos.mpr (σ.prop x)
  have hy := congrArg (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) hr
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one] at hy
  obtain ⟨hp',hp1⟩ := Nat.coprime_mul_iff_left.mp hc
  rcases pair_order (y := σ.val • x) hp2 ha ha' rfl hx hr hy hw hd hw' hd' with hδ|⟨r,_,hr',hδ⟩
  · by_cases h0 : w = 0
    · exact cannot_move σ hd hp' hp1 (l := 1) (by rw [one_mul,hδ,h0,add_zero])
    obtain ⟨r,_,hwid⟩ := root_order hp2 ha rfl hr hw (by omega)
    have hr0 : r ≠ 0 := by rintro rfl; exact hw'.ne hwid
    rw [width,if_neg hr0] at hwid
    apply cannot_move σ hd hp' (((hp'.pow_left r).mul_left hp1).mul_left hp1)
      (l := p^r*(p-1)+1)
    rw [mul_assoc (p^r*(p-1)),hδ,mul_add,hwid,add_mul,one_mul]
  · rw [width,if_neg (by omega : r ≠ 0)] at hδ
    exact cannot_move σ hd hp' ((hp'.pow_left r).mul_left hp1) (l := 1) (by rw [one_mul];exact hδ)
end SunNewton

/- Each nonzero order near 1 occurs on exactly one inertia orbit. -/
namespace SunNewton
open NumberField Finset MulAction
variable {p a j e n : ℕ} {A : Type} [Fintype A]

lemma level_count (hp : 2 < p) (he : 0 < e) (w : A → ℕ)
    (hv : ∀ i, 0 < w i → ∃ r < a, width p r*w i = e)
    (hc : ∀ r < a, (univ.filter fun i => e ≤ width p r*w i).card + 2 = p^(r+1))
    (hj : j < a) :
    (univ.filter fun i => width p j*w i = e).card = width p j := by
  classical
  let S (r : ℕ) := univ.filter fun i => e ≤ width p r*w i
  have hm (r t : ℕ) (i : A) (h : r < t) (hi : 0 < w i) : width p r*w i < width p t*w i :=
    Nat.mul_lt_mul_of_pos_right (width_strict hp h) hi
  have hS (r i) : i ∈ S r ↔ e ≤ width p r*w i := by simp [S]
  have hC (r : ℕ) (h : r < a) : (S r).card + 2 = p^(r+1) := hc r h
  cases j with
  | zero =>
    have h : (univ.filter fun i => width p 0*w i = e) = S 0 := by
      ext i
      rw [hS,mem_filter]
      refine ⟨fun h => h.2.ge,fun h => ⟨mem_univ _,?_⟩⟩
      have hi : 0 < w i := by by_contra! ht; simp [Nat.eq_zero_of_le_zero ht] at h;omega
      obtain ⟨r,_,hr⟩ := hv i hi
      have hle := Nat.mul_le_mul_right (w i) (width_mono hp (Nat.zero_le r))
      omega
    have hh := hC 0 hj
    rw [pow_one] at hh
    rw [h,show width p 0 = p-2 from rfl]
    omega
  | succ j =>
    have hs : S j ⊆ S (j+1) := fun i hi =>
      (hS _ _).mpr (((hS _ _).mp hi).trans (Nat.mul_le_mul_right _ (width_mono hp (Nat.le_succ j))))
    have h : (univ.filter fun i => width p (j+1)*w i = e) = S (j+1) \ S j := by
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
    rw [h,card_sdiff_of_subset hs,width,if_neg (by omega : j+1 ≠ 0),Nat.mul_sub,mul_one]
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
    ∃ i : A, (orbit (P.inertia Gal(L/ℚ)) i).ncard = width p j ∧
       ∀ k, k ∈ orbit (P.inertia Gal(L/ℚ)) i ↔ width p j * ord P (1-x k) = P.ramificationIdx ℤ := by
  classical
  let w (i : A) := ord P (1-x i)
  let e := P.ramificationIdx ℤ
  have hpos : 0 < e := (ram_exact (p := p) P).pos.mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hw (i : A) : Exact P (1-x i) (w i) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have hv (i : A) (h : 0 < w i) := root_order hp2 ha rfl (hr i) (hw i) h
  let S := univ.filter fun i => width p j*w i = e
  have hcard : S.card = width p j := by
    refine level_count hp2 hpos w hv ?_ hj
    intro r h
    let t := univ.filter fun i => e ≤ width p r*w i
    have hh := count_layers (P := P) hp2 ha hc x hx hu hr h tᶜ (by
      intro i; simp [t,w,e])
    rw [card_compl,← hc,Nat.sub_sub_self (card_le_univ t)] at hh
    exact hh
  have hw' : 0 < width p j := by
    unfold width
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
      apply (hw _).unique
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
  change k ∈ orbit I i ↔ width p j*w k = e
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
    (hx : Exact Q (x-1) d) (ht : 0 < d) (hy : Exact Q (x^p-1) d') :
    (p*d < d+e ∧ d' = p*d) ∨ (p*d = d+e ∧ d+e ≤ d') ∨ (d+e < p*d ∧ d' = d+e) := by
  obtain ⟨c,hc⟩ := expansion_p hp.out (x-1)
  rw [sub_add_cancel] at hc
  have hu : 1+(x-1)*c ∉ Q := by
    intro h
    have hh := Q.sub_mem h (Ideal.mul_mem_right c Q (hx.pos.mp ht))
    rw [add_sub_cancel_right] at hh
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hh)
  have h0 := over_ne p Q
  have h1 := hx.pow h0 p
  have h2 := ((ram_exact (p := p) Q).mul hx h0).mul (unit hu) h0
  rw [add_zero,he,add_comm e d] at h2
  rw [hc] at hy
  rcases lt_trichotomy (p*d) (d+e) with h|h|h
  · exact Or.inl ⟨h,hy.unique (h1.add_hi (h2.lower h))⟩
  · refine Or.inr (Or.inl ⟨h,?_⟩)
    by_contra! hl
    exact hy.2 (Ideal.add_mem _ (h1.lower (by omega)) (h2.lower hl))
  · rw [add_comm] at hy
    exact Or.inr (Or.inr ⟨h,hy.unique (h2.add_hi (h1.lower h))⟩)
end SunNewton

namespace SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {x : 𝓞 L} {a d e k : ℕ}

lemma power_order (he : Q.ramificationIdx ℤ = e) (he' : 0 < e)
    (hx : Exact Q (x-1) d) (ht : 0 < d)
    (hy : Exact Q (x^(p^a)-1) ((a+k)*e)) :
    d = k*e ∨ (0 < k ∧ (p-1)*d = e) ∨ ∃ m, p ∣ m ∧ m*d = e := by
  induction a generalizing k x d with
  | zero =>
    rw [pow_zero,pow_one,zero_add] at hy
    exact Or.inl (hx.unique hy)
  | succ a ih =>
    rw [pow_succ' p,pow_mul,show a+1+k = a+(k+1) by omega] at hy
    have h0 : x^p - 1 ≠ 0 := fun h => hy.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self])
    have hw := exact_ord Q h0
    let b := ord Q (x^p-1)
    have hs := raise_step he hx ht hw
    have hb : 0 < b := by
      change 0 < ord Q (x^p-1)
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
      change ord Q (x^p-1) ≤ e at hle
      have h' : ord Q (x^p-1) = p*d := by rcases hs with h|h|h <;> omega
      exact Or.inr (Or.inr ⟨(p-1)*p,dvd_mul_left _ _,by rw [mul_assoc,← h'];exact hj.2⟩)
    · have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm';omega)
      have hle := (Nat.le_mul_of_pos_left b hmpos).trans hm'.le
      change ord Q (x^p-1) ≤ e at hle
      have h' : ord Q (x^p-1) = p*d := by rcases hs with h|h|h <;> omega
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
    (hv : Exact Q (z^M-1) (M.factorization p * Q.ramificationIdx ℤ)) :
    ∃ m d l : ℕ, Exact Q (z^m-1) d ∧ 0 < d ∧ p ∣ l ∧ l*d = Q.ramificationIdx ℤ := by
  let a := M.factorization p
  let m := M / p^a
  have hme : m*p^a = M := Nat.div_mul_cancel (Nat.ordProj_dvd M p)
  have ha : 0 < a := (hp.out.dvd_iff_one_le_factorization hM.ne').mp hpM
  have he := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hy : Exact Q ((z^m)^(p^a)-1) ((a+0)*Q.ramificationIdx ℤ) := by rw [← pow_mul,hme];exact hv
  have hz : z^m-1 ≠ 0 := fun h => hy.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self])
  have ht := exact_ord Q hz
  have hd : 0 < ord Q (z^m-1) := by
    apply ht.pos.mpr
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
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hy.pos.mp (by rw [add_zero];exact Nat.mul_pos ha he))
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
  have hex : ∃ m d l : ℕ, Exact Q (x i^m-1) d ∧ 0 < d ∧ p ∣ l ∧ l*d = Q.ramificationIdx ℤ := by
    rcases hN with hN|hN
    · apply away_order (by omega : 0 < n+1) hN
      have ht := (nat_exact (p := p) Q (show n+1 ≠ 0 by omega)).mul (unit hx1) (over_ne p Q)
      have heq : ((n+1 : ℕ) : 𝓞 L)*(x i-1) = x i*(x i^(n+1)-1) := by
        rw [mul_sub (x i),← pow_succ',hr];ring
      rw [heq,add_zero] at ht
      exact (ht.div (unit hx) (over_ne p Q)).2
    · apply away_order (by omega : 0 < n+2) hN
      rw [show x i^(n+2)-1 = ((n+2 : ℕ) : 𝓞 L)*(x i-1) by rw [hr];push_cast;ring]
      exact (nat_exact (p := p) Q (show n+2 ≠ 0 by omega)).mul (unit hx1) (over_ne p Q)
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
  rw [show width p 0 = p-2 from rfl] at hb hb'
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
    by_cases hd : ord Q (1-x i) = 0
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
      obtain ⟨r,hr',hv⟩ := root_order hp2 ha rfl (hr i) hw (hw.pos.mpr h)
      have h0 : r ≠ 0 := by rintro rfl; exact hi ((hb' i).mpr hv)
      obtain ⟨j,hj,hj'⟩ := level_orbit hp2 ha hc x hx hu he hr hr' Q
      have hij : orbit I i = orbit I j := orbit_eq_iff.mpr ((hj' i).mpr hv)
      rw [hij,hj,width,if_neg h0]
      exact dvd_mul_of_dvd_left (dvd_pow_self p h0) _
    · exact away hN x he hr i hz h
end SunNewton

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
    (hb : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • b = b) (hd : Exact Q b d) :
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
    (hd : Exact Q z d) : w ∣ d := by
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
  have hv : ∀ x : B, Exact Q (b x) d := fun x => exact_smul _ hd
  have hb : Exact Q (∏ x, b x) (s*d) := by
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
    (hw : Exact Q v w)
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
      have hl : r ≤ ord Q a := by
        by_contra! hl
        exact he.2 (Ideal.pow_le_pow_right hl hm)
      obtain ⟨j,hj⟩ := sub_order (p := p) hsize hidx hs ha he
      have ht := hw.pow (over_ne p Q) j
      rw [mul_comm,← hj] at ht
      obtain ⟨b,hb⟩ := expand ht he.1 (over_ne p Q)
      obtain ⟨c,hc,hbc⟩ := lift_residue Q b
      have hmem : a-c*v^j ∈ Q^(ord Q a+1) := by
        have hm' := Ideal.mul_mem_mul ht.1 hbc
        rw [← pow_succ] at hm'
        convert (Q^(ord Q a+1)).add_mem hb hm' using 1
        ring
      have hh := ih (ord Q a+1) (by omega) (a-c*v^j) (by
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

noncomputable def onRoots (y : A → R) (S : Set A) : R[X] :=
  ∏ i ∈ S.toFinset, (X - C (y i))

lemma onRoots_eval (y : A → R) (S : Set A) (x : R) :
    (onRoots y S).eval x = ∏ i ∈ S.toFinset, (x-y i) := by
  simp [onRoots,eval_prod]

lemma onRoots_deriv (y : A → R) {S : Set A} {i : A} (hi : i ∈ S) :
    (derivative (onRoots y S)).eval (y i) = ∏ j ∈ S.toFinset.erase i, (y i-y j) := by
  rw [onRoots,derivative_prod_finset,eval_finsetSum,sum_eq_single i]
  · simp only [derivative_X_sub_C,mul_one,eval_prod,eval_sub,eval_X,eval_C]
  · intro j _ hj
    rw [eval_mul,eval_prod,prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,Set.mem_toFinset.mpr hi⟩),zero_mul]
    simp
  · simp [hi]

lemma onRoots_map {T : Type} [CommRing T] (f : R →+* T) (y : A → R) (S : Set A) :
    (onRoots y S).map f = onRoots (f ∘ y) S := by
  simp [onRoots,Polynomial.map_prod]

lemma onRoots_reduction {Q : Ideal R} (y : A → R) {S : Set A} (h : ∀ i ∈ S, y i ∈ Q) :
    (onRoots y S).map (Ideal.Quotient.mk Q) = X^S.ncard := by
  rw [onRoots_map,onRoots,Set.ncard_eq_toFinset_card',← prod_const]
  apply prod_congr rfl
  intro i hi
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr (h i (Set.mem_toFinset.mp hi))]

lemma onRoots_monic (y : A → R) (S : Set A) : (onRoots y S).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

lemma onRoots_degree [Nontrivial R] (y : A → R) (S : Set A) :
    (onRoots y S).natDegree = S.ncard := by
  rw [onRoots,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _),Set.ncard_eq_toFinset_card']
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
    (onRoots y (σ • S)).coeff k = σ.val • (onRoots y S).coeff k := by
  let f := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val
  change _ = f _
  rw [← coeff_map,onRoots_map]
  congr 1
  unfold onRoots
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
  exact Ideal.pow_le_pow_right (Nat.le_of_dvd (he.pos.mpr hm)
    (sub_order (p := p) hsize hidx hs h he)) he.1

include p in
lemma inner {S : Set A} (ht : S.ncard = t) (htp : ¬ p ∣ t) (ht0 : 0 < t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ i ∈ S, Exact Q (y i) w) {i : A} (hi : i ∈ S) :
    Exact Q (∏ j ∈ S.toFinset.erase i, (y i-y j)) ((t-1)*w) := by
  let F := onRoots y S - X^t
  have hred : F.map (Ideal.Quotient.mk Q) = 0 := by
    rw [show F = onRoots y S - X^t from rfl,Polynomial.map_sub,Polynomial.map_pow,map_X,
      onRoots_reduction y (fun i hi => (hy i hi).pos.mp hw),ht,sub_self]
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
  have hv := (unit h0).mul ((hy i hi).pow (over_ne p Q) (t-1)) (over_ne p Q)
  rw [zero_add] at hv
  have hu := hv.add_hi (Ideal.pow_le_pow_right hx hd)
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
    {s : Finset B} (ha : ∀ i ∈ s, Exact P (f i) (g i)) :
    Exact P (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact unit (fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (ha i (mem_insert_self ..)).mul (ih (fun j hj => ha j (mem_insert_of_mem hj))) h0

include p in
omit [IsGalois ℚ L] [MulAction (Q.inertia Gal(L/ℚ)) A] in
lemma constant_order {S : Set A} (ht : S.ncard = t)
    (y : A → 𝓞 L) (hy : ∀ i ∈ S, Exact Q (y i) w) :
    Exact Q ((onRoots y S).coeff 0) (t*w) := by
  rw [coeff_zero_eq_eval_zero,onRoots_eval,← ht,Set.ncard_eq_toFinset_card',
    ← smul_eq_mul,← sum_const]
  apply exact_prod_on (over_ne p Q)
  intro i hi
  have hz := hy i (Set.mem_toFinset.mp hi)
  simpa [Exact] using hz

include p in
lemma neighbor {S D : Set A} (ht : S.ncard = t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L) (hinj : Function.Injective y)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ i ∈ S, Exact Q (y i) w) {i : A} (hi : i ∈ S)
    (hD : D ∈ orbit (Q.inertia Gal(L/ℚ)) S) (hni : i ∉ D) :
    ∃ d : ℕ, Exact Q ((onRoots y D).coeff 0 - (onRoots y S).coeff 0) d ∧
      Exact Q (∏ j ∈ D.toFinset, (y i-y j)) d := by
  let F := onRoots y D - onRoots y S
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
        τ.val • (onRoots y S).coeff j = (onRoots y S).coeff j := by
      rw [← coeff_move y he,hτ]
    exact precision (p := p) hsize hidx hs (hf 0) (constant_order (p := p) ht y hy) (hf l) σ h
  have hu (k : ℕ) (h : F.coeff 0 ∈ Q^k) :=
    eval_error ((hy i hi).pos.mp hw) F (hc k h)
  have hv : F.coeff 0 ≠ 0 := by
    intro h0
    have hh := exact_ord Q hn
    have ht := hu _ (show F.coeff 0 ∈ Q^(ord Q (F.eval (y i))) by simp [h0])
    rw [h0,sub_zero] at ht
    exact hh.2 ht
  have hd := exact_ord Q hv
  have hz := hd.add_hi (hu _ hd.1)
  rw [add_sub_cancel,heq] at hz
  exact ⟨_,by simpa only [F,coeff_sub] using hd,hz⟩
end SunTower

/- A congruence for the order of the derivative on one inertia orbit. -/
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise

lemma matching_prod {B R : Type} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsMaximal] (h0 : P ≠ ⊥) {f g : B → R}
    {s : Finset B} (ha : ∀ i ∈ s, ∃ d, Exact P (f i) d ∧ Exact P (g i) d) :
    ∃ d, Exact P (∏ i ∈ s, f i) d ∧ Exact P (∏ i ∈ s, g i) d := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    have h := unit (show (1:R) ∉ P from fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
    exact ⟨0,h,h⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    obtain ⟨a,hf,hg⟩ := ha i (mem_insert_self ..)
    obtain ⟨b,hf',hg'⟩ := ih (fun j hj => ha j (mem_insert_of_mem hj))
    exact ⟨_,hf.mul hf' h0,hg.mul hg' h0⟩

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
    (hy : ∀ i ∈ S, Exact Q (y i) w) {i : A} (hi : i ∈ S)
    (hB : IsBlock (Q.inertia Gal(L/ℚ)) S) :
    let V := (orbit (Q.inertia Gal(L/ℚ)) S).toFinset.erase S
    ∃ d : ℕ, t*w ∣ d ∧ Exact Q (∏ D ∈ V, ∏ j ∈ D.toFinset, (y i-y j)) d := by
  intro V
  let I := Q.inertia Gal(L/ℚ)
  let b (D : Set A) := (onRoots y D).coeff 0
  have ha (D : Set A) (hD : D ∈ V) :
      ∃ d, Exact Q (b D-b S) d ∧ Exact Q (∏ j ∈ D.toFinset, (y i-y j)) d := by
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
    (hy : ∀ i ∈ S, Exact Q (y i) w) {i : A} (hi : i ∈ S)
    (hsub : S ⊆ orbit (Q.inertia Gal(L/ℚ)) i) (hB : IsBlock (Q.inertia Gal(L/ℚ)) S)
    {d : ℕ} (hd : Exact Q (∏ j ∈ (orbit (Q.inertia Gal(L/ℚ)) i).toFinset.erase i, (y i-y j)) d)
    (hdiv : t*w ∣ d) : False := by
  have hin := inner (p := p) ht htp (by omega) hsize hidx hs hw y he hy hi
  obtain ⟨v,hv,hout⟩ := outer (p := p) ht hsize hidx hs hw y hinj he hy hi hB
  rw [orbit_product hi hsub hB] at hd
  have hsum := hd.unique (hin.mul hout (over_ne p Q))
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
    simpa [onRoots] using onRoots_deriv x (Set.mem_univ i)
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
lemma flip {P : Ideal R} {r : R} {d : ℕ} (h : Exact P (1-r) d) : Exact P (r-1) d := by
  rw [← neg_sub]
  simp only [Exact,neg_mem_iff]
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
    (i : A) (hw : Exact Q (1-x i) w) :
    let D := univ.filter fun k => ord Q (1-x k) < w
    ∃ d, Q.ramificationIdx ℤ ∣ d ∧ Exact Q (∏ k ∈ D, (x i-x k)) d := by
  intro D
  let f := fun k => ord Q (1-x k)
  have hf (k : A) : Exact Q (1-x k) (f k) := exact_ord Q (sub_ne_zero.mpr (hu k).symm)
  have h0 := over_ne p Q
  refine ⟨∑ k ∈ D, f k,?_,?_⟩
  · have hp' := exact_prod h0 (fun k => 1-x k) f hf D
    apply fixed_dvd p Q _ hp'
    intro σ
    have hmem (k : A) : σ • k ∈ D ↔ k ∈ D := by
      have he' : f (σ • k) = f k := by
        apply (hf _).unique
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
    have h := (hf k).add_hi ((flip hw).lower hh)
    rwa [show 1-x k+(x i-1) = x i-x k by ring] at h

include p in
omit [IsGalois ℚ L] [Fintype A] [MulAction Gal(L/ℚ) A] in
lemma near (x : A → 𝓞 L) (hu : ∀ i, x i ≠ 1)
    (i : A) (hw : Exact Q (1-x i) w) (T : Finset A)
    (hT : ∀ k ∈ T, w < ord Q (1-x k)) :
    Exact Q (∏ k ∈ T, (x i-x k)) (T.card*w) := by
  rw [← smul_eq_mul,← sum_const]
  apply exact_prod_on (over_ne p Q)
  intro k hk
  have h := (flip hw).add_hi ((exact_ord Q (sub_ne_zero.mpr (hu k).symm)).lower (hT k hk))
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
    (i : A) (hi : Exact Q (1-x i) w)
    (ho : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hf : ∀ k, k ∈ orbit (Q.inertia Gal(L/ℚ)) i ↔ ord Q (1-x k) = w) :
    ∃ d, Exact Q (∏ k ∈ (orbit (Q.inertia Gal(L/ℚ)) i).toFinset.erase i, (x i-x k)) d ∧
      (p-1)*w ∣ d := by
  let D := univ.filter fun k => ord Q (1-x k) < w
  let O := (orbit (Q.inertia Gal(L/ℚ)) i).toFinset
  let T := Dᶜ \ O
  have ho' (k : A) : k ∈ O ↔ ord Q (1-x k) = w := Set.mem_toFinset.trans (hf k)
  have hd' (k : A) : k ∈ D ↔ ord Q (1-x k) < w := by simp [D]
  have hs : O ⊆ Dᶜ := fun k hk => mem_compl.mpr (fun h => (hd' k |>.mp h).ne ((ho' k).mp hk))
  have ht (k : A) (hk : k ∈ T) : w < ord Q (1-x k) := by
    simp only [T,mem_sdiff,mem_compl,ho',hd'] at hk
    omega
  have hcard : T.card+2 = p^j := by
    have hv := count_layers (P := Q) hp ha hc x hx hu hr hj' D (by
      intro k
      rw [hd',width,if_neg hj.ne',← hidx]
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
    have h1 := Q.add_mem (hi.pos.mp hw) h
    rw [sub_add_cancel] at h1
    exact (inferInstance : Q.IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have htot := ((unit hxi).mul (flip hi) h0).mul (hD.mul (hT.mul hd h0) h0) h0
  have heq := identity hc x hx hu hr i
  rw [hprod,prod_union hdis',prod_union hdis] at heq
  rw [heq,zero_add] at htot
  have hn := nat_exact (p := p) Q (by positivity : (n+2)*(n+1) ≠ 0)
  have hv := htot.unique hn
  have hq : (p-1)*w ∣ Q.ramificationIdx ℤ := by rw [← hidx,mul_assoc];exact dvd_mul_left _ _
  have h1 := dvd_mul_of_dvd_right hq (((n+2)*(n+1)).factorization p)
  rw [← hv,show w+(r+(T.card*w+_)) = r+((T.card+1)*w+ord Q (∏ k ∈ O.erase i, (x i-x k))) by ring] at h1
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

lemma cancel (h0 : Q ≠ ⊥) (hx : Exact Q x e) (h : x*y ∈ Q^(e+w)) : y ∈ Q^w := by
  by_cases hy : y = 0
  · simp [hy]
  have hd := exact_ord Q hy
  apply hd.lower
  by_contra! hn
  exact (hx.mul hd h0).2 (Ideal.pow_le_pow_right (by omega : e+ord Q y+1 ≤ e+w) h)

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

lemma compare (h0 : Q ≠ ⊥) (hp : p.Prime) (he : Exact Q (p:R) e) (hw : p*w = e)
    (hm : m ∉ Q) (hε : ε ∉ Q) (hu : u ∉ Q) (hd : d ∉ Q)
    (hx : Exact Q x w) (hw' : 0 < w)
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
    have hx' := hx.pos.mp hw'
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
  exact hv.lower (Nat.le_of_dvd (hv.pos.mpr hx) (fixed_dvd p Q h hv))

lemma point_order (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hidx : p*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (hx : x ∈ Q) : x ∈ Q^w := by
  by_cases h0 : x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  exact hv.lower (Nat.le_of_dvd (hv.pos.mpr hx) (sub_order (p := p) hs hidx hp.out.pos h hv))

lemma ratio (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hidx : p*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : Exact Q x w) (hy : Exact Q y w) :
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
  have hlt : w < ord Q (y-c*x) :=
    lt_of_not_ge (fun hn => hv.2 (Ideal.pow_le_pow_right (Nat.succ_le_succ hn) hmem))
  have hd' : 2 ≤ d := by
    by_contra! hn
    have := Nat.mul_le_mul_left w (by omega : d ≤ 1)
    omega
  apply hv.lower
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
    ∃ w, 0 < w ∧ p*w = Q.ramificationIdx ℤ ∧ Exact Q (x^m-1) w := by
  let e := Q.ramificationIdx ℤ
  have h0 := over_ne p Q
  have hxi : x-1 ∉ Q := fun h => hx' (by simpa using Q.neg_mem h)
  have ht := ((ram_exact (p := p) Q).mul
    (unit (show (m:𝓞 L) ∉ Q from mt (under_nat (p := p) Q).mp hm)) h0).mul (unit hxi) h0
  rw [add_zero,add_zero] at ht
  have hv : Exact Q ((x^m)^p-1) e := by
    rcases hN with h|h
    · rw [← (equations hr).1 h,sub_add_cancel] at ht
      exact (ht.div (unit hx) h0).2
    rw [← (equations hr).2 h,sub_add_cancel] at ht
    exact ht
  have hd := exact_ord Q (show x^m-1 ≠ 0 from fun h =>
    hv.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self]))
  have hpos : 0 < e := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hw : 0 < ord Q (x^m-1) := by
    apply hd.pos.mpr
    obtain ⟨c,hc⟩ := expansion_p hp.out (x^m-1)
    rw [sub_add_cancel] at hc
    apply hQ.isPrime.mem_of_pow_mem p
    have hh := hv.pos.mp hpos
    rw [hc] at hh
    exact (Q.add_mem_iff_left (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_right _ _ ((under_nat (p := p) Q).mpr (dvd_refl p))))).mp hh
  refine ⟨_,hw,?_,hd⟩
  rcases raise_step (p := p) (rfl : Q.ramificationIdx ℤ = e) hd hw hv with h|h|h <;>
    change p*ord Q (x^m-1) = e <;> omega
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
  obtain ⟨a,ha,hia,ha'⟩ := constant hs hidx hxi (hx.pos.mp hw)
  obtain ⟨b,hb,hjb,hb'⟩ := constant hs hidx hxj (hy.pos.mp hw)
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
open SunPartitions SunNewton Finset SunFamilies
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise

set_option maxHeartbeats 1500000 in
theorem primitive {n p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : ¬p ∣ m)
    (hN : n+1 = p*m ∨ n+2 = p*m) (hlt : p-2 < n)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Primitive n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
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

end SunLayer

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
  have hlt : k*w < ord Q x :=
    lt_of_not_ge (fun hn => hv.2 (Ideal.pow_le_pow_right (Nat.succ_le_succ hn) hx))
  have hk : k < d := by
    by_contra! h'
    exact hlt.not_ge (by rw [hd,mul_comm];exact Nat.mul_le_mul_right _ h')
  apply hv.lower
  rw [hd,mul_comm w]
  exact Nat.mul_le_mul_right _ hk

include p in
lemma approx (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : Exact Q x (k*w)) (hy : y ∈ Q^(k*w)) :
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

end SunLayer

namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}

omit [IsGalois ℚ L] [Q.IsMaximal] in
lemma invariant_nat (m : ℕ) (σ : Q.inertia Gal(L/ℚ)) : σ.val • (m:𝓞 L) = (m:𝓞 L) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ,smul_add,smul_one,ih]

end SunLayer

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

end SunLayer

namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

omit [IsGalois ℚ L] [Q.IsMaximal] [Fintype A] in
lemma orbit_close (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    {j : A} (hj : j ∈ orbit (Q.inertia Gal(L/ℚ)) i) : x j-x i ∈ Q := by
  obtain ⟨σ,rfl⟩ := hj
  rw [show x (σ • i) = σ.val • x i from he _ _]
  exact σ.prop _

include p in
lemma orbit_width {D : ℕ} (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hw : 0 < w) (hx : Exact Q (x i^m-1) w) (hi : D*w = Q.ramificationIdx ℤ) :
    D ∣ (orbit (Q.inertia Gal(L/ℚ)) i).ncard := by
  have hh := orbit_order p Q (fun j => x j^m - 1) (by
    intro σ j;rw [he,smul_sub,smul_pow',smul_one]) i hx
  rw [← hi] at hh
  exact Nat.dvd_of_mul_dvd_mul_right hw hh

end SunLayer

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
lemma first_order (hx : Exact Q x w) (hy : y ∈ Q^w)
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
    (hv : ∀ i ∈ S, v i ∈ Q^w) (ht : Exact Q (∏ i ∈ S, v i) (S.card*w))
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
    (hy : ∀ k ∈ S, Exact Q (y k) w) (hj : j ∈ S)
    (hi : Exact Q (y i) w) (σ : Q.inertia Gal(L/ℚ)) (hσ : σ • i = i)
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

end
end SunLayer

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
    (hf : ∀ k, k ∈ orbit (Q.inertia Gal(L/ℚ)) i ↔ p^j*(p-1)*ord Q (1-x k) = Q.ramificationIdx ℤ)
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
  let w := ord Q (1-x i)
  have hw' : p^j*(p-1)*w = Q.ramificationIdx ℤ := (hf i).mp (mem_orbit_self _)
  have hw : 0 < w := by
    have he' := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
    rw [← hw'] at he'
    exact Nat.pos_of_mul_pos_left he'
  have hiff (k : A) : k ∈ orbit I i ↔ ord Q (1-x k) = w := by
    rw [hf,← hw',mul_right_inj' (by exact mul_ne_zero (pow_ne_zero _ (by omega)) (by omega) : p^j*(p-1) ≠ 0)]
  have hex (k : A) : Exact Q (1-x k) (ord Q (1-x k)) := exact_ord Q (sub_ne_zero.mpr (hu k).symm)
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

end SunLayer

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

end SunLayer

namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] [Q.IsMaximal] in
lemma residue (hy : y-1 ∈ Q^s) (h : x-y ∈ Q^s) (p : ℕ) (c : R) :
    y^(p-1)+(x-y)*c-1 ∈ Q^s := by
  convert (Q^s).add_mem (unit_diff hy (p-1)) (Ideal.mul_mem_right c _ h) using 1
  ring

lemma slow (hp : p.Prime) (he : Exact Q (p:R) e) (h0 : Q ≠ ⊥)
    (hy : y-1 ∈ Q) (hd : Exact Q (x-y) d) (hl : d+e < p*d) (a : ℕ) :
    Exact Q (x^(p^a)-y^(p^a)) (d+a*e) := by
  induction a generalizing x y d with
  | zero => simpa using hd
  | succ a ih =>
    have hpos : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hl)
    obtain ⟨c,hc⟩ := SunLayer.shift hp x y
    have hh : y^(p-1)+(x-y)*c-1 ∈ Q := by
      simpa using residue (s := 1) (by simpa using hy) (by simpa using hd.pos.mp hpos) p c
    have hu : y^(p-1)+(x-y)*c ∉ Q := by
      intro h
      have h1 := Q.sub_mem h hh
      rw [sub_sub_cancel] at h1
      exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have ht := ((he.mul hd h0).mul (unit hu) h0)
    rw [add_zero,add_comm e] at ht
    have ht' : Exact Q (x^p-y^p) (d+e) := by
      rw [hc,add_comm]
      exact ht.add_hi ((hd.pow h0 p).lower hl)
    have hh' : d+e+e < p*(d+e) := by
      have := Nat.le_mul_of_pos_left e hp.pos
      rw [mul_add]
      omega
    rw [pow_succ' p,pow_mul x,pow_mul y,Nat.succ_mul,show d+(a*e+e)=d+e+a*e by omega]
    exact ih (by simpa using unit_diff (s := 1) (by simpa using hy : y-1 ∈ Q^1) p) ht' hh'

lemma descend_slow (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hy : y-1 ∈ Q) (hd : x-y ∈ Q^e)
    (ha : x^(p^a)-y^(p^a) ∈ Q^((a+2)*e)) : x-y ∈ Q^(2*e) := by
  by_cases hz : x-y = 0
  · simp [hz]
  have hx := exact_ord Q hz
  have hl : e ≤ ord Q (x-y) := le_of_not_gt fun h => hx.2 (Ideal.pow_le_pow_right h hd)
  by_contra hn
  have ht : ord Q (x-y) < 2*e := lt_of_not_ge (fun h => hn (hx.lower h))
  have hδ : ord Q (x-y)+e < p*ord Q (x-y) := by
    have := Nat.mul_le_mul_right (ord Q (x-y)) (show 3 ≤ p by omega)
    omega
  apply (slow hp he h0 hy hx hδ a).2
  rw [add_mul] at ha
  exact Ideal.pow_le_pow_right (by omega) ha
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

lemma threshold (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hs : 0 < s) (hs' : s ≤ d)
    (hy : y-1 ∈ Q^s) (hd : Exact Q (x-y) d) (hl : (p-1)*d = e)
    (ha : x^(p^(a+1))-y^(p^(a+1)) ∈ Q^((a+2)*e)) :
    (x-y)^(p-1)+(p:R) ∈ Q^(e+s) := by
  have h2 : d+s ≤ e := by
    have := Nat.mul_le_mul_right d (show 2 ≤ p-1 by omega)
    omega
  have hpd : p*d = e+d := by rw [← hl,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp.pos]
  have ht := pow_error hp he.1 hd.1 (by omega : e ≤ p*d) (by omega)
  rw [pow_succ' p,pow_mul x,pow_mul y] at ha
  have hy' : y^p-1 ∈ Q := by
    simpa using Ideal.pow_le_pow_right (show 1 ≤ s from hs) (unit_diff hy p)
  have h1 := descend_slow hp hp3 he h0 hy' ht ha
  apply cancel h0 hd
  obtain ⟨c,hc⟩ := SunLayer.shift hp x y
  have hh := mem_mul (mem_mul he.1 hd.1) (residue hy (hd.lower hs') p c)
  rw [show e+d+s = d+(e+s) by omega] at hh
  rw [hc] at h1
  convert (Q^(d+(e+s))).sub_mem (Ideal.pow_le_pow_right
    (by omega : d+(e+s) ≤ 2*e) h1) hh using 1
  rw [mul_add (x-y),← pow_succ',Nat.sub_add_cancel hp.pos]
  ring

lemma fast (hp : p.Prime) (he : Exact Q (p:R) e) (h0 : Q ≠ ⊥)
    (hd : Exact Q (x-y) d) (hl : (p-1)*d < e) : Exact Q (x^p-y^p) (p*d) := by
  rw [Nat.sub_mul,one_mul] at hl
  have ht := near_pow hp he.1 hd.1
  simpa using (hd.pow h0 p).add_hi (Ideal.pow_le_pow_right (by omega : p*d+1 ≤ e+d) ht)

lemma early {r : ℕ} (hp : p.Prime) (he : Exact Q (p:R) e) (h0 : Q ≠ ⊥)
    (hy : y-1 ∈ Q) (hd : Exact Q (x-y) d) (hl : d < r*e)
    (ha : x^(p^a)-y^(p^a) ∈ Q^((a+r)*e)) : (p-1)*d ≤ e := by
  by_contra! h
  rw [Nat.sub_mul,one_mul] at h
  apply (slow hp he h0 hy hd (by omega) a).2
  rw [add_mul] at ha
  exact Ideal.pow_le_pow_right (by omega) ha
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

lemma large_index (hp : 3 < p) (j : ℕ) : 2 ≤ p^j*(p-1) :=
  le_trans (by omega : 2 ≤ p-1) (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))

omit [IsDedekindDomain R] hQ in
lemma rewind (hp : p.Prime) (hp3 : 3 < p) (he : (p:R) ∈ Q^e)
    (hs : s ≤ 2*d) (hd : x-y ∈ Q^d) (hd' : x^p-y^p ∈ Q^(p*d))
    (hr : (x^p-y^p)^(p^j*(p-1))+(p:R) ∈ Q^(e+s)) :
    (x-y)^(p^(j+1)*(p-1))+(p:R) ∈ Q^(e+s) := by
  have hv := pow_improve hd' (mem_pow hd p) (near_pow hp he hd) (large_index hp3 j)
  have := Nat.le_mul_of_pos_left d hp.pos
  have hh := Ideal.pow_le_pow_right (by omega : e+s ≤ e+d+p*d) hv
  rw [← pow_mul,← mul_assoc,← pow_succ' p j] at hh
  convert (Q^(e+s)).sub_mem hr hh using 1
  ring

set_option maxHeartbeats 700000 in
lemma path {r : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hs : 0 < s) (hs' : s ≤ d)
    (hy : y-1 ∈ Q^s) (hd : Exact Q (x-y) d) (hl : d < r*e)
    (ha : x^(p^a)-y^(p^a) ∈ Q^((a+r)*e)) :
    ∃ j < a, p^j*(p-1)*d = e ∧ (x-y)^(p^j*(p-1))+(p:R) ∈ Q^(e+s) := by
  induction a generalizing x y d r with
  | zero =>
    simp only [pow_zero,pow_one,zero_add] at ha
    exact (hd.2 (Ideal.pow_le_pow_right hl ha)).elim
  | succ a ih =>
    have hy' : y-1 ∈ Q := by
      simpa using Ideal.pow_le_pow_right (show 1 ≤ s from hs) hy
    rcases (early hp he h0 hy' hd hl ha).eq_or_lt with hh|hh
    · refine ⟨0,by omega,?_,?_⟩
      · simpa using hh
      · simpa using threshold (a := a) hp hp3 he h0 hs hs' hy hd hh
          (Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (by omega)) ha)
    have hd' := fast hp he h0 hd hh
    have h2 : 2*d ≤ (p-1)*d := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.sub_mul,one_mul] at hh h2
    rw [pow_succ' p a,pow_mul x,pow_mul y] at ha
    obtain ⟨j,hj,hj',hj''⟩ := ih (r := r+1) (by omega) (by omega) (unit_diff hy p) hd'
      (by have := Nat.mul_le_mul_right e (show 2 ≤ r+1 by omega);omega)
      (by rwa [show a+(r+1)=a+1+r by omega])
    exact ⟨j+1,by omega,by rw [pow_succ'];convert hj' using 1;ring,
      rewind hp hp3 he.1 (by omega) hd.1 hd'.1 hj''⟩

lemma near_path (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hs : 0 < s) (hs' : s ≤ 2*d) (ha0 : 0 < a)
    (hy : y-1 ∈ Q^s) (hd : Exact Q (x-y) d) (hl : p*d < e)
    (ha : x^(p^a)-y^(p^a) ∈ Q^(a*e)) :
    ∃ j < a, 0 < j ∧ p^j*(p-1)*d = e ∧ (x-y)^(p^j*(p-1))+(p:R) ∈ Q^(e+s) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0.ne'
  have hd' := fast hp he h0 hd (by rw [Nat.sub_mul,one_mul];omega)
  rw [pow_succ' p a,pow_mul x,pow_mul y] at ha
  have hsd : s ≤ p*d := hs'.trans (Nat.mul_le_mul_right d hp.two_le)
  obtain ⟨j,hj,hj',hj''⟩ := path (r := 1) le_rfl hp hp3 he h0 hs hsd
    (unit_diff hy p) hd' (by simpa using hl) ha
  exact ⟨j+1,by omega,by omega,by rw [pow_succ'];convert hj' using 1;ring,
    rewind hp hp3 he.1 hs' hd.1 hd'.1 hj''⟩
end SunFull

/- The leading ratio of equal-order differences is a prime-field digit. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {p w : ℕ}
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}

omit [IsGalois ℚ L] in
lemma digit {j : ℕ}
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (hx : Exact Q x w) (hy : Exact Q y w)
    (hl : x^(p^j*(p-1))+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+1))
    (hl' : y^(p^j*(p-1))+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+1)) :
    ∃ c : ℕ, (c : 𝓞 L) ∉ Q ∧ y-(c:𝓞 L)*x ∈ Q^(w+1) := by
  let e := Q.ramificationIdx ℤ
  let D := p^j*(p-1)
  have h0 := over_ne p Q
  obtain ⟨u,hu⟩ := expand hx hy.1 h0
  have hxu : u*x ∈ Q^w := Ideal.mul_mem_left _ _ hx.1
  have hpow := pow_scale hy.1 hxu hu D
  rw [mul_pow,show D*w=e from hidx] at hpow
  have ht : x^D*(u^D-1) ∈ Q^(e+1) := by
    have hm := (Q^(e+1)).sub_mem ((Q^(e+1)).sub_mem hl' hl) hpow
    convert hm using 1
    unfold D
    ring
  have hxe := hx.pow h0 D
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
  have hlow : (q u)^(p-1) = 1 := by
    have h : ((q u)^(p-1)-1)^(p^j) = 0 := by
      rw [sub_pow_char_pow,one_pow,← pow_mul,mul_comm (p-1),hqu,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  obtain ⟨c,hc,hc'⟩ := prime_field (p := p) (q u) (by rw [mul_comm,pow_mul,hlow,one_pow])
  rw [← map_natCast q] at hc hc'
  refine ⟨c,mt Ideal.Quotient.eq_zero_iff_mem.mpr hc',?_⟩
  have hm := Ideal.mul_mem_mul hx.1 (Ideal.Quotient.eq.mp hc)
  rw [← pow_succ] at hm
  convert (Q^(w+1)).sub_mem hu hm using 1
  ring
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

lemma travel (hp : p.Prime) (he : Exact Q (p:R) e) (h0 : Q ≠ ⊥)
    (hx : Exact Q (x-1) w) (hl : p^k*w < e) :
    Exact Q (x^(p^k)-1) (p^k*w) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ'] at hl ⊢
    have hh : p^k*w < e := lt_of_le_of_lt
      (by rw [mul_assoc];exact Nat.le_mul_of_pos_left _ hp.pos) hl
    have hd := fast hp he h0 (ih hh) (by rw [Nat.sub_mul,one_mul];rw [mul_assoc] at hl;omega)
    rw [mul_comm p (p^k),pow_mul x,mul_comm (p^k) p,mul_assoc]
    simpa using hd

lemma reconstruct (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (ha : 0 < a) (hd : 0 < d) (hx : Exact Q (x-1) d)
    (hl : p*d < e) (hidx : p^j*(p-1)*d=e) (hh : x^(p^a)-1 ∈ Q^(a*e)) :
    (x-1)^(p^j*(p-1))+(p:R) ∈ Q^(e+2*d) := by
  obtain ⟨k,_,_,hk,hk'⟩ := near_path hp hp3 he h0 (by omega : 0 < 2*d) le_rfl ha
    (by simp : (1:R)-1 ∈ Q^(2*d)) hx hl (by simpa)
  rw [Nat.eq_of_mul_eq_mul_right hd (hidx.trans hk.symm)]
  exact hk'

omit [IsDedekindDomain R] hQ in
lemma lift_digit (hy : y-1 ∈ Q) (hu : 0 < d)
    (hx : Exact Q (x-1) d) (c : ℕ) :
    y*(x^c-1)-(c:R)*(x-1) ∈ Q^(d+1) := by
  have ht := linear 1 hx.1 c
  rw [add_sub_cancel,one_pow,one_pow,mul_one] at ht
  have hh := Ideal.mul_mem_mul (unit_diff hx.1 c) hy
  rw [← pow_succ] at hh
  convert (Q^(d+1)).add_mem hh (Ideal.pow_le_pow_right (by omega : d+1 ≤ 2*d) ht) using 1
  ring
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 950000 in
omit [IsGalois ℚ L] in
lemma improve (hp3 : 3 < p) (ha : 0 < a) (hw : 0 < w) (hwd : w ≤ d)
    (hx : Exact Q (x-1) w) (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (hx' : x^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hy' : y^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hl : p*d < Q.ramificationIdx ℤ) (c : ℕ) (hc : Exact Q (y-x^c) d) :
    ∃ b : ℕ, y-x^b ∈ Q^(d+1) := by
  let e := Q.ramificationIdx ℤ
  have h0 := over_ne p Q
  have he := ram_exact (p := p) Q
  have hxc : x^c-1 ∈ Q^1 := unit_diff (hx.lower hw) c
  have ht : y^(p^a)-(x^c)^(p^a) ∈ Q^(a*e) := by
    rw [← pow_mul,mul_comm c,pow_mul x]
    simpa using (Q^(a*e)).sub_mem hy' (unit_diff hx' c)
  obtain ⟨k,_,_,hk,hk'⟩ := near_path hp.out hp3 he h0 (by decide : 0 < 1) (by omega) ha hxc hc hl ht
  have hk1 : p^k*(p-1) ≤ p^j*(p-1) := by
    apply le_of_mul_le_mul_right _ hw
    rw [hidx,← hk]
    exact Nat.mul_le_mul_left _ hwd
  have hkj : k ≤ j := by
    have h1 := le_of_mul_le_mul_right hk1 (by omega : 0 < p-1)
    exact (pow_le_pow_iff_right₀ hp.out.one_lt).mp h1
  have hd : p^(j-k)*w = d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hp.out.pos k) (by omega : 0 < p-1))
    rw [hk,← hidx,← mul_assoc,mul_right_comm (p^k) (p-1),← pow_add,Nat.add_sub_of_le hkj]
  have hd0 : 0 < d := by omega
  have hv := travel hp.out he h0 hx (k := j-k) (by rw [hd];exact lt_of_le_of_lt (Nat.le_mul_of_pos_left d hp.out.pos) hl)
  rw [hd] at hv
  have hv' : (x^(p^(j-k)))^(p^a)-1 ∈ Q^(a*e) := by
    rw [← pow_mul,mul_comm (p^(j-k)),pow_mul x]
    exact unit_diff hx' _
  have hr := reconstruct hp.out hp3 he h0 ha hd0 hv hl hk hv'
  obtain ⟨u,_,hu⟩ := digit hk hv hc (Ideal.pow_le_pow_right (by omega :
    Q.ramificationIdx ℤ+1 ≤ Q.ramificationIdx ℤ+2*d) hr) hk'
  refine ⟨c+p^(j-k)*u,?_⟩
  rw [pow_add x,pow_mul x]
  have h1 := lift_digit (by simpa using hxc : x^c-1 ∈ Q) hd0 hv u
  convert (Q^(d+1)).sub_mem hu h1 using 1
  ring

omit [IsGalois ℚ L] in
lemma exponent (hp3 : 3 < p) (ha : 0 < a) (hw : 0 < w)
    (hx : Exact Q (x-1) w) (hy : Exact Q (y-1) w)
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (hx' : x^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hy' : y^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hwd : w ≤ d) (hl : p*d ≤ Q.ramificationIdx ℤ) :
    ∃ c : ℕ, y-x^c ∈ Q^d := by
  induction d,hwd using Nat.le_induction with
  | base => exact ⟨0,by simpa using hy.1⟩
  | succ d hd ih =>
    have hlt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self d) hp.out.pos) hl
    obtain ⟨c,hc⟩ := ih hlt.le
    by_cases h : y-x^c ∈ Q^(d+1)
    · exact ⟨c,h⟩
    exact improve hp3 ha hw hd hx hidx hx' hy' hlt c ⟨hc,h⟩
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] hQ in
lemma amplify (hp : p.Prime) (hp3 : 3 < p) (he : (p:R) ∈ Q^e)
    (hs : s ≤ e) (hy : y-1 ∈ Q^s) (hk : e ≤ k) (hd : x-y ∈ Q^k) (a : ℕ) :
    x^(p^a)-y^(p^a)-(p:R)^a*(x-y) ∈ Q^(a*e+k+s) := by
  induction a generalizing x y k with
  | zero => simp
  | succ a ih =>
    have hpe : e+k+s ≤ p*k := by
      have := Nat.mul_le_mul_right k (show 3 ≤ p by omega)
      omega
    obtain ⟨c,hc⟩ := SunLayer.shift hp x y
    have h1 := mem_mul (mem_mul he hd) (residue hy (Ideal.pow_le_pow_right (hs.trans hk) hd) p c)
    have h2 : x^p-y^p-(p:R)*(x-y) ∈ Q^(e+k+s) := by
      rw [hc]
      convert (Q^(e+k+s)).add_mem (Ideal.pow_le_pow_right hpe (mem_pow hd p)) h1 using 1
      ring
    have hv := pow_error hp he hd (by omega : e+k ≤ p*k) le_rfl
    have hi := ih (unit_diff hy p) (by omega : e ≤ e+k) hv
    have hh := mem_mul (mem_pow he a) h2
    rw [show a*e+(e+k+s)=(a+1)*e+k+s by ring] at hh
    rw [pow_succ' p,pow_mul x,pow_mul y,pow_succ (p:R)]
    rw [show a*e+(e+k)+s=(a+1)*e+k+s by ring] at hi
    convert (Q^((a+1)*e+k+s)).add_mem hi hh using 1
    ring

omit [IsDedekindDomain R] hQ in
lemma propagate (hp : p.Prime) (hp3 : 3 < p) (he : (p:R) ∈ Q^e)
    (ha : 0 < a) (hs : s ≤ d) (hidx : p*d = e) (hy : y-1 ∈ Q^w) (hw : s ≤ p*w)
    (hd : x-y ∈ Q^d) {u : R} (hδ : (x-y)^p-(p:R)*u ∈ Q^(e+s)) :
    x^(p^a)-y^(p^a)-(p:R)^a*u ∈ Q^(a*e+s) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have ht := Ideal.pow_le_pow_right (Nat.add_le_add_left hs e) (near_pow hp he hd)
  have hh : x^p-y^p-(p:R)*u ∈ Q^(e+s) := by simpa using (Q^(e+s)).add_mem ht hδ
  have hd' := pow_error hp he hd hidx.ge (by omega)
  have hs' : s ≤ e := hs.trans ((Nat.le_mul_of_pos_left d hp.pos).trans_eq hidx)
  have hy' : y^p-1 ∈ Q^s := by simpa using pow_error hp he hy hw (by omega)
  have hi := amplify hp hp3 he hs' hy' le_rfl hd' a
  rw [← Nat.succ_mul] at hi
  have h1 := mem_mul (mem_pow he a) hh
  rw [show a*e+(e+s)=(a+1)*e+s by ring] at h1
  rw [pow_succ' p,pow_mul x,pow_mul y,pow_succ (p:R)]
  convert (Q^((a+1)*e+s)).add_mem hi h1 using 1
  ring
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1600000 in
theorem pair (hp3 : 3 < p) (ha : 0 < a) (hw : 0 < w) (hj : 0 < j)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : Exact Q (x-1) w) (hy : Exact Q (y-1) w)
    (hx2 : x^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hy2 : y^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ)) :
    ∃ (c d : 𝓞 L), c ∉ Q ∧ (∀ σ : Q.inertia Gal(L/ℚ), σ.val • c = c ∧ σ.val • d = d) ∧
      (y-1)-c*(x-1) ∈ Q^(2*w) ∧
      (y^(p^a)-1)-c*(x^(p^a)-1)-(p:𝓞 L)^a*d ∈ Q^(a*Q.ramificationIdx ℤ+2*w) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let e := Q.ramificationIdx ℤ
  let k := p^j*(p-1)
  have hk : 2 ≤ k := large_index hp3 j
  have hkw : 2*w ≤ k*w := Nat.mul_le_mul_right w hk
  have heq : p*(k*w) = e := by unfold k e;rw [← hidx,pow_succ'];ring
  have hew : k*w ≤ e := (Nat.le_mul_of_pos_left _ hp.out.pos).trans_eq heq
  have hl : p*w < e := by rw [← heq];exact Nat.mul_lt_mul_of_pos_left (by omega) hp.out.pos
  have hw' : 2*w ≤ p*w := Nat.mul_le_mul_right _ hp.out.two_le
  have h0 := over_ne p Q
  have he := ram_exact (p := p) Q
  obtain ⟨c,hc⟩ := exponent hp3 ha hw hx hy hidx hx2 hy2 (by omega : w ≤ k*w) heq.le
  have hxy : (y-1)-(c:𝓞 L)*(x-1) ∈ Q^(2*w) := by
    have ht := linear 1 hx.1 c
    rw [add_sub_cancel,one_pow,one_pow,mul_one] at ht
    convert (Q^(2*w)).add_mem (Ideal.pow_le_pow_right hkw hc) ht using 1
    ring
  have hcu : (c:𝓞 L) ∉ Q := by
    intro hq
    have hm := Ideal.mul_mem_mul hx.1 hq
    rw [← pow_succ,mul_comm (x-1)] at hm
    exact hy.2 (by simpa using (Q^(w+1)).add_mem (Ideal.pow_le_pow_right (by omega : w+1 ≤ 2*w) hxy) hm)
  obtain ⟨u,hu,hu'⟩ := approx (p := p) hs hidx (lt_of_lt_of_le (by decide : 0 < 2) (large_index hp3 _))
    (fun σ hσ => by rw [smul_pow',smul_sub,h σ hσ,smul_one])
    (fun σ hσ => by rw [smul_sub,h' σ hσ,smul_pow',h σ hσ]) (hx.pow h0 k) hc
  have hδ : (y-x^c)^p-(p:𝓞 L)*(-(u^p)) ∈ Q^(e+2*w) := by
    have h1 : e+2*w ≤ p*((k+1)*w) := by rw [Nat.succ_mul k,mul_add,heq]; omega
    have hh := pow_error hp.out he.1 hu' h1 (by unfold e at *;rw [Nat.succ_mul k];omega)
    have ht : (x-1)^(p^(j+1)*(p-1))+(p:𝓞 L) ∈ Q^(e+2*w) := reconstruct hp.out hp3 he h0 ha hw hx hl hidx (by simpa using hx2)
    rw [mul_pow,← pow_mul,show k*p=p^(j+1)*(p-1) by unfold k;ring] at hh
    convert (Q^(e+2*w)).add_mem hh (Ideal.mul_mem_left _ (u^p) ht) using 1
    ring
  have hv := propagate hp.out hp3 he.1 ha hkw heq (unit_diff hx.1 c) hw' hc hδ
  have hlast := linear 1 hx2 c
  rw [add_sub_cancel,one_pow,one_pow,mul_one,← pow_mul,mul_comm (p^a),pow_mul x] at hlast
  have he' := Nat.le_mul_of_pos_left e ha
  have hlast' := Ideal.pow_le_pow_right
    (by unfold e at *;omega : a*e+2*w ≤ 2*(a*Q.ramificationIdx ℤ)) hlast
  refine ⟨c,-(u^p),hcu,fun σ => ⟨invariant_nat c σ,by rw [smul_neg,smul_pow',hu]⟩,hxy,?_⟩
  convert (Q^(a*e+2*w)).add_mem hv hlast' using 1
  ring
end SunFull

/- The unramified ambiguity disappears on comparison of linear terms. -/
namespace SunFull
open SunSimple SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p k m e w : ℕ} {x y a b c d u v u' v' Y Z : R}

lemma determinant (h0 : Q ≠ ⊥) (he : Exact Q (p:R) e) (hw : 0 < w)
    (hx : Exact Q x w) (hc : c ∉ Q)
    (ha : u*Y-(p:R)^k*(m*(a-1)+v*x) ∈ Q^(k*e+2*w))
    (hb : u'*Z-(p:R)^k*(m*(b-1)+v'*y) ∈ Q^(k*e+2*w))
    (h1 : y-c*x ∈ Q^(2*w))
    (h2 : Z-c*Y-(p:R)^k*d ∈ Q^(k*e+2*w))
    (hf : u*(m*(b-1))-c*u'*(m*(a-1))-u*u'*d ∈ Q →
      u*(m*(b-1))-c*u'*(m*(a-1))-u*u'*d ∈ Q^(2*w)) :
    u*v'-u'*v ∈ Q := by
  let J := Q^(k*e+2*w)
  let K := Q^(2*w)
  let t := u*(m*(b-1))-c*u'*(m*(a-1))-u*u'*d
  have h3 : t + (u*v'-u'*v)*c*x ∈ K := by
    apply cancel h0 (he.pow h0 k)
    have hh := J.sub_mem (J.add_mem (Ideal.mul_mem_left J (u*u') h2)
      (Ideal.mul_mem_left J (c*u') ha)) (Ideal.mul_mem_left J u hb)
    have hh' := Ideal.mul_mem_left J (u*v') (mem_mul (he.pow h0 k).1 h1)
    convert J.sub_mem hh hh' using 1
    unfold t
    ring
  have ht : t ∈ K := by
    apply hf
    have h' := Ideal.pow_le_pow_right (by omega : 1 ≤ 2*w) h3
    rw [pow_one] at h'
    exact (Q.add_mem_iff_left (Ideal.mul_mem_left Q _ (hx.pos.mp hw))).mp h'
  have h4 := (K.add_mem_iff_right ht).mp h3
  have h5 : (u*v'-u'*v)*c ∈ Q^w := by
    apply cancel h0 hx
    rw [mul_comm x,← two_mul]
    exact h4
  have h6 : (u*v'-u'*v)*c ∈ Q := by
    simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) h5
  exact (Ideal.IsPrime.mem_or_mem inferInstance h6).resolve_right hc

lemma left (h0 : Q ≠ ⊥) (he : Exact Q (p:R) e) (hm : 0 < m) (hx : x ∉ Q)
    (hw : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w)) (hy : x^m-1 ∈ Q^w)
    (h : x*Y = (p:R)^k*m*(x-1)) :
    a*Y-(p:R)^k*(m*(a-1)+1*(x^m-1)) ∈ Q^(k*e+2*w) := by
  apply cancel h0 (unit hx)
  rw [zero_add]
  have ht := linear_x hm hw ha (rfl : x^m-1 = x^m-1)
  have hh := mem_mul hw hy
  rw [← two_mul] at hh
  rw [mul_sub,← mul_assoc x,mul_comm x a,mul_assoc a,h]
  convert mem_mul (he.pow h0 k).1 ((Q^(2*w)).sub_mem ht hh) using 1
  ring

lemma right (h0 : Q ≠ ⊥) (he : Exact Q (p:R) e) (hm : 0 < m)
    (hw : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (h : Y = (p:R)^k*m*(x-1)) :
    1*Y-(p:R)^k*(m*(a-1)+a*(x^m-1)) ∈ Q^(k*e+2*w) := by
  rw [h]
  convert mem_mul (he.pow h0 k).1 (linear_x hm hw ha (rfl : x^m-1 = x^m-1)) using 1
  ring
end SunFull

/- At every positive level, isomorphic large inertia orbits lie in the same residue class. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w k j : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}

omit [IsGalois ℚ L] [NumberField L] hp in
lemma equations (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L)) :
    (n+1 = p^k*m → x*((x^m)^(p^k)-1) = (p:𝓞 L)^k*m*(x-1)) ∧
    (n+2 = p^k*m → (x^m)^(p^k)-1 = (p:𝓞 L)^k*m*(x-1)) := by
  constructor <;> intro h <;> rw [← pow_mul,mul_comm m,← h,← Nat.cast_pow,← Nat.cast_mul,← h]
  · rw [mul_sub,← pow_succ',hr];ring
  · rw [hr];push_cast;ring

omit [IsGalois ℚ L] in
lemma high_value (hN : n+1 = p^k*m ∨ n+2 = p^k*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∉ Q) : (x^m)^(p^k)-1 ∈ Q^(k*Q.ramificationIdx ℤ) := by
  have h0 := over_ne p Q
  have hh := ((ram_exact (p := p) Q).pow h0 k).1
  have ht := Ideal.mul_mem_right (x-1) _ (Ideal.mul_mem_right (m:𝓞 L) _ hh)
  rcases hN with h|h
  · rw [← (SunFull.equations hr).1 h] at ht
    apply cancel h0 (unit hx)
    rw [zero_add]
    exact ht
  rw [(SunFull.equations hr).2 h]
  exact ht

set_option maxHeartbeats 1400000 in
theorem high_twin (hk : 0 < k) (hj : 0 < j) (hp3 : 3 < p) (hm : 0 < m) (hN : n+1 = p^k*m ∨ n+2 = p^k*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hr' : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hx0 : x ∉ Q) (hy0 : y ∉ Q) (hw : 0 < w)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : Exact Q (x^m-1) w) (hy : Exact Q (y^m-1) w) : x-y ∈ Q := by
  have h0 := over_ne p Q
  have he := ram_exact (p := p) Q
  obtain ⟨c,d,hc,hfix,h1,h2⟩ := SunFull.pair hp3 hk hw hj hs hidx
    (fun σ hσ => by rw [smul_pow',h σ hσ]) (fun σ hσ => by rw [smul_pow',h' σ hσ]) hx hy
    (SunFull.high_value hN hr hx0) (SunFull.high_value hN hr' hy0)
  have hs0 : 2 ≤ p^j*(p-1) := large_index hp3 j
  obtain ⟨a,ha,hxa,ha'⟩ := anchor (p := p) hs hidx hs0 h (hx.pos.mp hw)
  obtain ⟨b,hb,hyb,hb'⟩ := anchor (p := p) hs hidx hs0 h' (hy.pos.mp hw)
  have hh (z : 𝓞 L) (hz : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • z = z) (hm : z ∈ Q) :
      z ∈ Q^(2*w) :=
    Ideal.pow_le_pow_right (hidx ▸ Nat.mul_le_mul_right w hs0) (fixed_high (p := p) hz hm)
  have hab : a-b ∈ Q := by
    rcases hN with hn|hn
    · have hl := SunFull.left (k := k) h0 he hm hx0 hxa ha' hx.1 ((SunFull.equations hr).1 hn)
      have hl' := SunFull.left (k := k) h0 he hm hy0 hyb hb' hy.1 ((SunFull.equations hr').1 hn)
      have hd := SunFull.determinant h0 he hw hx hc hl hl' h1 h2 (hh _ (by
        intro σ
        simp only [smul_sub,smul_mul',smul_one,ha σ,hb σ,(hfix σ).1,(hfix σ).2,invariant_nat]))
      simpa using hd
    · have hl := SunFull.right (k := k) h0 he hm hxa ha' ((SunFull.equations hr).2 hn)
      have hl' := SunFull.right (k := k) h0 he hm hyb hb' ((SunFull.equations hr').2 hn)
      have hd := SunFull.determinant h0 he hw hx hc hl hl' h1 h2 (hh _ (by
        intro σ
        simp only [smul_sub,smul_mul',smul_one,ha σ,hb σ,(hfix σ).1,(hfix σ).2,invariant_nat]))
      simpa using Q.neg_mem hd
  have hxa' : x-a ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hxa
  have hyb' : y-b ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hyb
  convert Q.sub_mem (Q.add_mem hxa' hab) hyb' using 1
  ring
end SunFull

/- A second lift changes the first-layer equation only beyond the linear term. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p m e w k : ℕ} {x y a u : R}

lemma peel (hk : 0 < k) (h0 : Q ≠ ⊥) (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (hw : p*w = e) (hy : y ∈ Q^w)
    (h : u*((y+1)^(p^k)-1) = (p:R)^k*m*(x-1)) :
    u*((y+1)^p-1)-p*m*(x-1) ∈ Q^(e+2*w) := by
  have h2 : 2*w ≤ e := hw ▸ Nat.mul_le_mul_right w hp.two_le
  let v := (y+1)^p-1
  have hv : v ∈ Q^e := by
    simpa using pow_error hp he.1 (x := y+1) (y := 1) (s := w) (by simpa) hw.ge (by omega : e ≤ e+w)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hh := amplify hp hp3 he.1 h2 (by simp : (1:R)-1 ∈ Q^(2*w)) le_rfl
    (by exact hv : (y+1)^p-1 ∈ Q^e) k
  rw [one_pow,← pow_mul,← pow_succ' p] at hh
  have hh' := Ideal.mul_mem_left _ u hh
  apply cancel h0 (he.pow h0 k)
  rw [← add_assoc]
  rw [pow_succ (p:R),pow_succ' p] at h
  rw [pow_succ' p] at hh'
  convert (Q^(k*e+e+2*w)).neg_mem hh' using 1
  linear_combination h

lemma low_left (hk : 0 < k) (h0 : Q ≠ ⊥) (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e) (hw : p*w = e)
    (hm : 0 < m) (hm' : (m:R) ∉ Q) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : x*((y+1)^(p^k)-1) = (p:R)^k*m*(x-1)) :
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
  have hr := J.sub_mem hr (SunFull.peel hk h0 hp hp3 he hw hy' hx)
  have h1 : x*y^p-(p:R)*m*(a-1) ∈ J := by
    convert J.sub_mem (mem_mul he.1 ht') hr using 1
    ring
  have hpow := mem_pow hy' p
  rw [hw] at hpow
  apply cancel (w := e+2*w) h0 (unit hm')
  rw [zero_add]
  convert J.sub_mem (Ideal.mul_mem_left _ ((m:R)-y) h1) (mem_mul hpow ht') using 1
  ring

lemma low_right (hk : 0 < k) (h0 : Q ≠ ⊥) (hp : p.Prime) (hp3 : 3 < p) (hw : p*w = e) (he : Exact Q (p:R) e)
    (hm : 0 < m) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : (y+1)^(p^k)-1 = (p:R)^k*m*(x-1)) :
    y^p - (p:R)*(a-1)*(m+y) ∈ Q^(e+2*w) := by
  have ht := linear_x hm hu ha hy
  have hr := raise hp he.1 hy'
  have hpeel := SunFull.peel (x := x) (m := m) (u := 1) hk h0 hp hp3 he hw hy' (by rw [one_mul];exact hx)
  rw [one_mul] at hpeel
  have hr := (Q^(e+2*w)).sub_mem hr hpeel
  convert (Q^(e+2*w)).sub_mem (mem_mul he.1 ht) hr using 1
  ring
end SunFull

/- Distinct peripheral classes cannot give isomorphic inertia orbits. -/
namespace SunFull
open SunLayer SunSimple
open SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p n m k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

set_option maxHeartbeats 1000000 in
lemma low_twin (hk : 0 < k) (hp3 : 3 < p) (hm : ¬ p ∣ m) (hN : n+1 = p^k*m ∨ n+2 = p^k*m)
    (x : A → 𝓞 L) (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), x (σ • i) = σ.val • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i j : A) (hi : x i ∉ Q) (hj' : 1-x j ∉ Q)
    {w : ℕ} (hw : 0<w) (hidx : p*w = Q.ramificationIdx ℤ)
    (hx : Exact Q (x i^m-1) w) (hy : Exact Q (x j^m-1) w)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hfix : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ • j = j) :
    x i-x j ∈ Q := by
  let I := Q.inertia Gal(L/ℚ)
  have hmQ : (m:𝓞 L) ∉ Q := mt (under_nat (p := p) Q).mp hm
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hxi (σ : I) (h : σ • i = i) : σ.val • x i = x i := by rw [← he,h]
  have hxj (σ : I) (h : σ • i = i) : σ.val • x j = x j := by rw [← he,hfix σ h]
  obtain ⟨a,ha,hia,ha'⟩ := constant hs hidx hxi (hx.pos.mp hw)
  obtain ⟨b,hb,hjb,hb'⟩ := constant hs hidx hxj (hy.pos.mp hw)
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
    · have h2 := SunFull.low_left hk h0 hp.out hp3 hp' hidx hm' hmQ hia ha' rfl hx.1 (by rw [sub_add_cancel]; exact (SunFull.equations (hr i)).1 hn)
      have h3 := SunFull.low_left hk h0 hp.out hp3 hp' hidx hm' hmQ hjb hb' rfl hy.1 (by rw [sub_add_cancel]; exact (SunFull.equations (hr j)).1 hn)
      have h4 := SunSimple.compare (ε := -1) (v := b) (b := a-1) h0 hp.out hp' hidx hmQ (by simpa using h1) hau
        hbu hx hw (by simpa [sub_eq_add_neg] using h2) (by simpa [sub_eq_add_neg] using h3)
        hc' (fixed_high (p := p) (fun σ => by
          simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      convert h4 using 1
      ring
    · have h2 := SunFull.low_right hk h0 hp.out hp3 hidx hp' hm' hia ha' rfl hx.1 (by rw [sub_add_cancel]; exact (SunFull.equations (hr i)).2 hn)
      have h3 := SunFull.low_right hk h0 hp.out hp3 hidx hp' hm' hjb hb' rfl hy.1 (by rw [sub_add_cancel]; exact (SunFull.equations (hr j)).2 hn)
      have h4 := SunSimple.compare (ε := 1) (v := 1) (b := a-1) h0 hp.out hp' hidx hmQ h1 h1
        hbu hx hw (by simpa using h2) (by simpa using h3) hc'
        (fixed_high (p := p) (fun σ => by simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      simpa using h4
  convert Q.sub_mem (Q.add_mem hia' hab) hjb' using 1
  ring
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

open Finset
def size (p i : ℕ) := if i = 0 then p else p^i*(p-1)

lemma size_ge (hp : 3 < p) (i : ℕ) : p ≤ size p i := by
  unfold size
  split
  · exact le_rfl
  · exact (Nat.le_self_pow (by assumption) p).trans (Nat.le_mul_of_pos_right _ (by omega))

lemma size_strict (hp : 3 < p) : StrictMono (size p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
    simpa [size] using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p-1) (by omega : 0 < p)
  | succ n =>
    simp only [size,Nat.succ_ne_zero,if_false]
    exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by omega : 1 < p)
      (Nat.lt_succ_self _)) (by omega)

lemma pos_first (hp : 3 < p) (r : ℕ → ℕ)
    (hs : (∑ i ∈ range a, size p i*r i) = p^a) : 0 < r 0 := by
  by_contra! h
  have hd : p-1 ∣ p^a := by
    rw [← hs]
    apply dvd_sum
    intro i _
    by_cases hi : i = 0
    · simp [hi,Nat.eq_zero_of_le_zero h]
    · simp only [size,if_neg hi]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hcp : Nat.Coprime (p-1) p := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
    simp [Nat.Coprime]
  have := Nat.eq_one_of_dvd_coprimes (hcp.pow_right a) (dvd_refl _) hd
  omega

lemma merge_first (hp : 3 < p) {u v b : ℕ} (hu : 0 < u) (he : u+(p-1)*v=p*b) :
    b+1 ≤ u+v ∧ (b+1 = u+v → u = 1 ∧ v = 1) := by
  have hp' : 0 < p := by omega
  have hh : 0 < b := Nat.pos_of_mul_pos_left (show 0 < p*b by omega)
  constructor
  · suffices p*b < p*(u+v) from lt_of_mul_lt_mul_left this (by omega)
    rw [mul_add,← he,Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left v hp'
    have := Nat.mul_le_mul_right u (show 2 ≤ p by omega)
    omega
  intro h
  have hev : (p-1)*u+v = p := by
    have hh := congrArg (p * ·) h
    rw [mul_add,mul_add,← he,mul_one,Nat.sub_mul,one_mul] at hh
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left v hp'
    have := Nat.le_mul_of_pos_left u hp'
    omega
  have hl := Nat.mul_le_mul_left (p-1) (show 1 ≤ u from hu)
  have ht : u = 1 := by
    by_contra h'
    have := Nat.mul_le_mul_left (p-1) (show 2 ≤ u by omega)
    omega
  rw [ht,mul_one] at hev
  omega
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

open Finset
set_option maxHeartbeats 800000 in
lemma digits (hp : 3 < p) (ha : 0 < a) (r : ℕ → ℕ)
    (hs : (∑ i ∈ range a, size p i*r i) = p^a)
    (hr : ∑ i ∈ range a, r i ≤ a) :
    (∑ i ∈ range a, r i) = a ∧ ∀ i < a, r i = 1 := by
  have hp' : 0 < p := by omega
  induction a,ha using Nat.le_induction generalizing r with
  | base =>
    have := pos_first hp r hs
    simp at hr
    simp [show r 0 = 1 by omega]
  | succ a ha ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have h0 := pos_first hp r hs
    let T := ∑ i ∈ range l, size p (i+1)*r (i+1+1)
    have hh : T+((p-1)*r 1+r 0) = p^(l+1) := by
      apply Nat.eq_of_mul_eq_mul_left hp'
      conv_rhs => rw [← pow_succ',← hs,sum_range_succ',sum_range_succ']
      rw [mul_add,mul_add p,← add_assoc]
      have ht : p*T = ∑ i ∈ range l, size p (i+1+1)*r (i+1+1) := by
        unfold T
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        simp only [size,Nat.succ_ne_zero,if_false,pow_succ]
        ring
      rw [ht,show size p 0 = p by simp [size],show size p (0+1)=p*(p-1) by simp [size]]
      ring
    have ht : p ∣ T := by
      apply dvd_sum
      intro i _
      simp only [size,Nat.succ_ne_zero,if_false]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
    have hd : p ∣ (p-1)*r 1+r 0 := (Nat.dvd_add_right ht).mp
      (by rw [hh]; exact dvd_pow_self _ (by omega))
    obtain ⟨b,hb⟩ := hd
    obtain ⟨hle,he⟩ := merge_first hp h0 ((add_comm ..).trans hb)
    let t : ℕ → ℕ := fun i => if i = 0 then b else r (i+1)
    have hst : (∑ i ∈ range (l+1), size p i*t i) = p^(l+1) := by
      rw [sum_range_succ',← hh,hb]
      simp [T,t,size]
    have ht' : (∑ i ∈ range l.succ, t i) = (∑ i ∈ range l, r (i+1+1))+b := by
      rw [sum_range_succ']
      simp [t]
    rw [sum_range_succ',sum_range_succ'] at hr ⊢
    simp only [zero_add] at hr ⊢
    obtain ⟨hc,hv⟩ := ih t hst (by rw [ht']; omega)
    rw [ht'] at hc
    obtain ⟨hu,hv'⟩ := he (by omega)
    refine ⟨by omega,fun i hi => ?_⟩
    match i with
    | 0 => exact hu
    | 1 => exact hv'
    | i+2 => simpa [t] using hv (i+1) (by omega)
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

open Finset
variable {G A : Type} [Group G] [Fintype A] [MulAction G A]

set_option maxHeartbeats 950000 in
lemma distribution (hp : 3 < p) (ha : 0 < a) (he : 0 < e)
    (T : Set A) (hc : T.ncard = p^a) (v : A → ℕ)
    (hval : ∀ i ∈ T, ∃ j < a, size p j*v i = e)
    (hinv : ∀ (σ : G) i, σ • i ∈ T ↔ i ∈ T)
    (hv : ∀ (σ : G) i, v (σ • i) = v i)
    (hdvd : ∀ i ∈ T, ∀ j, size p j*v i = e → size p j ∣ (orbit G i).ncard)
    (hs : ∑ i ∈ T.toFinset, v i < (a+1)*e) :
    ∀ j < a, {i ∈ T | size p j*v i = e}.ncard = size p j := by
  choose! f hf hval' using hval
  let S (j : ℕ) := {i ∈ T | size p j*v i = e}
  have hdiv (j : ℕ) : size p j ∣ (S j).ncard := by
    apply SunDeep.count (G := G)
    · intro σ i
      simp only [S,Set.mem_ofPred_eq,hinv,hv]
    exact fun i hi => hdvd i hi.1 j hi.2
  choose r hr using hdiv
  have hsum (g : A → ℕ) : (∑ j ∈ range a, ∑ i ∈ (S j).toFinset, g i) =
      ∑ i ∈ T.toFinset, g i := by
    have hmap (i : A) (hi : i ∈ T.toFinset) : f i ∈ range a :=
      mem_range.mpr (hf i (Set.mem_toFinset.mp hi))
    rw [← Finset.sum_fiberwise_of_maps_to hmap g]
    refine sum_congr rfl fun j _ => ?_
    have heq : (S j).toFinset = T.toFinset.filter (fun i => f i = j) := by
      ext i
      simp only [S,Set.mem_toFinset,Set.mem_ofPred_eq,mem_filter,and_congr_right_iff]
      intro hi
      have hi' := hval' i hi
      have hpv : 0 < v i := Nat.pos_of_mul_pos_left (hi'.symm ▸ he)
      exact ⟨fun h => (size_strict hp).injective
        (Nat.eq_of_mul_eq_mul_right hpv (hi'.trans h.symm)),fun h => h ▸ hi'⟩
    rw [heq]
  have hr' : (∑ j ∈ range a, size p j*r j) = p^a := by
    have hh := hsum (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one,← Set.ncard_eq_toFinset_card',hr,hc] at hh
    exact hh
  have ht (j : ℕ) : ∑ i ∈ (S j).toFinset, v i = r j*e := by
    apply Nat.eq_of_mul_eq_mul_left ((by omega : 0 < p).trans_le (size_ge hp j))
    rw [mul_sum,← mul_assoc,← hr,Set.ncard_eq_toFinset_card',← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun i hi => ?_
    exact (show i ∈ S j from Set.mem_toFinset.mp hi).2
  rw [← hsum] at hs
  simp_rw [ht] at hs
  rw [← sum_mul] at hs
  have hr'' := (digits hp ha r hr' (Nat.le_of_lt_succ (lt_of_mul_lt_mul_right hs he.le))).2
  intro j hj
  change (S j).ncard = _
  rw [hr,hr'' j hj,mul_one]
end SunFull

/- Inertia at a prime occurring exactly twice. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w a : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

open Polynomial Finset SunResidue
set_option maxHeartbeats 800000 in
omit [IsGalois ℚ L] [NumberField L] [MulAction Gal(L/ℚ) A] in
lemma counts (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∉ Q) :
    {j | x i-x j ∈ Q}.ncard = if 1-x i ∈ Q then p^a-2 else p^a := by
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
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [pow_succ' p,mul_assoc] at hN
  obtain ⟨d,hd⟩ := mod_factor f hpf hN hc x hx hu hr
  have hp2 : 2 < p^(a+1) := by have := Nat.le_self_pow (by omega : a+1 ≠ 0) p;omega
  have hd' : (∏ j, (X - C (r j))) * (X - 1)^2 = X^d * ((X : F[X])^m - 1)^(p^(a+1)) := by
    rw [pow_succ p a,pow_mul ((X : F[X])^m - 1),sub_pow_char_pow ((X : F[X])^m) 1,one_pow,← pow_mul,mul_comm m]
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
lemma arithmetic (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m) :
    (p ∣ n+1 ∨ p ∣ n+2) ∧ ((n+2)*(n+1)).factorization p = a := by
  have hd : p ∣ p^a*m := dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have hf : (p^a*m).factorization p = a := by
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

end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] hQ in
lemma bump (hp : p.Prime) (he : (p:R) ∈ Q^e)
    (h : x-1 ∈ Q^(e+1)) (a : ℕ) : x^(p^a)-1 ∈ Q^((a+1)*e+1) := by
  induction a with
  | zero => simpa
  | succ a ih =>
    have h2 := Nat.mul_le_mul_right ((a+1)*e+1) hp.two_le
    have h3 := Nat.le_mul_of_pos_left e (by omega : 0 < a+1)
    have hl : (a+1+1)*e+1 ≤ p*((a+1)*e+1) := by
      rw [Nat.succ_mul (a+1)]
      omega
    rw [pow_succ p,pow_mul x]
    simpa using pow_error hp he ih hl (by rw [Nat.succ_mul (a+1)];omega)

omit [IsDedekindDomain R] hQ in
lemma valid (hp : p.Prime) (ha : 0 < a) (he : (p:R) ∈ Q^e)
    (hd : x-1 ∈ Q^d) (hd' : 0 < d) (hh : Exact Q (x^(p^a)-1) (a*e)) : p*d ≤ e := by
  by_contra! hn
  have hv : x^p-1 ∈ Q^(e+1) := by simpa using pow_error hp he hd hn (by omega)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  apply hh.2
  rw [pow_succ' p,pow_mul x]
  exact bump hp he hv a
end SunFull

/- Inertia at a prime occurring exactly twice. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w a : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

open Polynomial Finset SunResidue
set_option maxHeartbeats 800000 in
omit [IsGalois ℚ L] in
lemma orders (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∉ Q) (hx' : 1-x ∉ Q) :
    Exact Q (x^m-1) (ord Q (x^m-1)) ∧
      ∃ j < a, size p j * ord Q (x^m-1) = Q.ramificationIdx ℤ := by
  let e := Q.ramificationIdx ℤ
  have h0 := over_ne p Q
  have hxi : x-1 ∉ Q := fun h => hx' (by simpa using Q.neg_mem h)
  have ht := (((ram_exact (p := p) Q).pow h0 a).mul
    (unit (show (m:𝓞 L) ∉ Q from mt (under_nat (p := p) Q).mp hm)) h0).mul (unit hxi) h0
  rw [add_zero,add_zero] at ht
  have hv : Exact Q ((x^m)^(p^a)-1) (a*e) := by
    rcases hN with h|h
    · rw [← (SunFull.equations hr).1 h] at ht
      exact (ht.div (unit hx) h0).2
    rw [← (SunFull.equations hr).2 h] at ht
    exact ht
  have he := ram_exact (p := p) Q
  have he' := he.pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hz : x^m-1 ≠ 0 := fun h => hv.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self])
  have ht := exact_ord Q hz
  have hd : 0 < ord Q (x^m-1) := by
    apply ht.pos.mpr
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
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hv.pos.mp (Nat.mul_pos ha he'))
  refine ⟨ht,?_⟩
  rcases (valid hp.out ha he.1 ht.1 hd hv).eq_or_lt with hl|hl
  · exact ⟨0,ha,hl⟩
  obtain ⟨j,hj,hj',hh,_⟩ := near_path hp.out hp3 he h0 (by decide : 0 < 1)
    (by omega) ha (by simp : (1:𝓞 L)-1 ∈ Q^1) ht hl (by simpa using hv.1)
  exact ⟨j,hj,by simpa [size,hj'.ne'] using hh⟩
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

open Finset
omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] in
lemma bound (hp3 : 3 < p) (hm : ¬p ∣ m) (ha : ((n+2)*(n+1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (T : Set A) (hT : T.Nonempty) (v : A → ℕ)
    (hunit : ∀ i ∈ T, x i ∉ Q)
    (hclose : ∀ i ∈ T, ∀ j ∈ T, x i-x j ∈ Q)
    (hval : ∀ i ∈ T, Exact Q (x i^m-1) (v i) ∧
      ∃ j < a, size p j * v i = Q.ramificationIdx ℤ) :
    ∑ j ∈ T.toFinset, v j < (a+1)*Q.ramificationIdx ℤ := by
  obtain ⟨i,hi,hi'⟩ := exists_max_image T.toFinset v (by simpa using hT)
  have hiT := T.mem_toFinset.mp hi
  obtain ⟨hti,k,_,hk⟩ := hval i hiT
  have hd (j : A) (hj : j ∈ T.toFinset.erase i) : x i-x j ∈ Q^(v j) := by
    have hj' := (mem_erase.mp hj).2
    have hjT := T.mem_toFinset.mp hj'
    apply cancel (w := v j) (over_ne p Q) (unit (slope hm (hunit i hiT) (hclose i hiT j hjT)))
    rw [zero_add,geom_sum₂_mul]
    simpa using (Q^(v j)).sub_mem (hti.lower (hi' j hj')) (hval j hjT).1.1
  have ht := Ideal.prod_mem_prod (I := fun j => Q^(v j)) (x := fun j => x i-x j) hd
  rw [prod_pow_eq_pow_sum] at ht
  have hv := Ideal.mem_of_dvd _ (prod_dvd_prod_of_subset _ (univ.erase i) (fun j => x i-x j)
    (erase_subset_erase _ (subset_univ T.toFinset))) ht
  have hh := Ideal.mul_mem_left _ (x i*(x i-1)) hv
  rw [SunTower.identity hc x hx hu hr i] at hh
  have he := nat_exact (p := p) Q (by positivity : (n+2)*(n+1) ≠ 0)
  rw [ha] at he
  have hl : ∑ j ∈ T.toFinset.erase i, v j ≤ a*Q.ramificationIdx ℤ := by
    by_contra! h
    exact he.2 (Ideal.pow_le_pow_right h hh)
  have hep := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hle := Nat.mul_le_mul_right (v i) (show 2 ≤ size p k from (by omega : 2 ≤ p).trans (size_ge hp3 k))
  rw [← add_sum_erase _ _ hi,Nat.succ_mul]
  omega
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1400000 in
lemma peripheral (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) :
    let I := Q.inertia Gal(L/ℚ)
    (∃ j < a, (orbit I i).ncard = size p j) ∧
    (∃ w, 0 < w ∧ Exact Q (x i^m-1) w ∧ (orbit I i).ncard*w = Q.ramificationIdx ℤ) ∧
    ∀ j, x i-x j ∈ Q → (orbit I j).ncard = (orbit I i).ncard → j ∈ orbit I i := by
  intro I
  let T := {j | x i-x j ∈ Q}
  let v (j : A) := ord Q (x j^m-1)
  let e := Q.ramificationIdx ℤ
  have hep : 0 < e := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hiT : i ∈ T := by simp [T]
  have hc' : T.ncard = p^a := (counts hp3 ha hm hN hc x hx hu hr i hi).trans (if_neg hi')
  have hs (j : A) (hj : j ∈ T) : orbit I j ⊆ T := by
    intro k hk
    change x i-x j ∈ Q at hj
    change x i-x k ∈ Q
    simpa using Q.sub_mem hj (orbit_close x he hk)
  have hinv (σ : I) (j : A) : σ • j ∈ T ↔ j ∈ T := by
    refine ⟨fun h => ?_,fun h => hs j h ⟨_,rfl⟩⟩
    exact hs _ h ⟨σ⁻¹,inv_smul_smul _ _⟩
  have hv (σ : I) (j : A) : v (σ • j) = v j := by
    unfold v
    rw [show x (σ • j) = σ.val • x j from he _ _,← smul_pow',← smul_one σ.val,← smul_sub,smul_one]
    by_cases hh : x j^m-1 = 0
    · rw [hh,smul_zero]
    exact (exact_smul σ (exact_ord Q hh)).eq
  have hunit (j : A) (hj : j ∈ T) : x j ∉ Q := by
    change x i-x j ∈ Q at hj
    exact fun h' => hi (by simpa using Q.add_mem hj h')
  have hval (j : A) (hj : j ∈ T) : Exact Q (x j^m-1) (v j) ∧
      ∃ k < a, size p k * v j = e := by
    change x i-x j ∈ Q at hj
    exact orders hp3 ha hm hN (hr j) (hunit j hj) (fun h' => hi' (by simpa using Q.sub_mem h' hj))
  have hdvd (j : A) (hj : j ∈ T) (k : ℕ) (hk : size p k * v j = e) :
      size p k ∣ (orbit I j).ncard :=
    orbit_width (p := p) x he (Nat.pos_of_mul_pos_left (hk.symm ▸ hep)) (hval j hj).1 hk
  have hclose (j : A) (hj : j ∈ T) (k : A) (hk : k ∈ T) : x j-x k ∈ Q := by
    change x i-x j ∈ Q at hj
    change x i-x k ∈ Q at hk
    simpa using Q.sub_mem hk hj
  have hsum := bound hp3 hm (arithmetic ha hm hN).2 hc x hx hu hr T ⟨i,hiT⟩ v hunit hclose hval
  have hdist := distribution (G := I) hp3 ha hep T hc' v (fun j hj => (hval j hj).2) hinv hv hdvd hsum
  have hor (j : A) (hj : j ∈ T) : (orbit I j).ncard*v j = e ∧
      ∃ k < a, (orbit I j).ncard = size p k ∧ orbit I j = {u ∈ T | size p k*v u = e} := by
    obtain ⟨k,hk,hk'⟩ := (hval j hj).2
    have hsub : orbit I j ⊆ {u ∈ T | size p k*v u = e} := by
      rintro u hu
      refine ⟨hs _ hj hu,?_⟩
      obtain ⟨σ,rfl⟩ := hu
      rwa [hv]
    have heq := Set.eq_of_subset_of_ncard_le hsub ((hdist k hk).le.trans
      (Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩) (hdvd j hj k hk')))
    have hw := (congrArg Set.ncard heq).trans (hdist k hk)
    exact ⟨by rw [hw,hk'],k,hk,hw,heq⟩
  obtain ⟨hvi,k,hk,hk',heq⟩ := hor i hiT
  refine ⟨⟨k,hk,hk'⟩,⟨v i,Nat.pos_of_mul_pos_left (hvi.symm ▸ hep),(hval i hiT).1,hvi⟩,?_⟩
  intro j hj hj'
  rw [heq]
  exact ⟨hj,by rw [← hk',← hj']; exact (hor j hj).1⟩
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1000000 in
lemma profile (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∉ Q) (hsize : (orbit (Q.inertia Gal(L/ℚ)) i).ncard ≠ p-2) :
    let I := Q.inertia Gal(L/ℚ)
    ((orbit I i).ncard = p → 1-x i ∉ Q) ∧
    (∃ j < a, (orbit I i).ncard = size p j) ∧
    (∃ w, 0 < w ∧ Exact Q (x i^m-1) w ∧ (orbit I i).ncard*w = Q.ramificationIdx ℤ) ∧
    ∀ j, x i-x j ∈ Q → (orbit I j).ncard = (orbit I i).ncard → j ∈ orbit I i := by
  intro I
  by_cases h : 1-x i ∈ Q
  case neg => exact ⟨fun _ => h, SunFull.peripheral hp3 ha hm hN hc x hx hu he hr i hi h⟩
  have haf : ((n+2)*(n+2-1)).factorization p = a := by
    rw [show n+2-1=n+1 by omega]
    exact (arithmetic ha hm hN).2
  have h2 : 2 < p := by omega
  have central (k : A) (hk : 1-x k ∈ Q) :
      ∃ r < a, (orbit I k).ncard = width p r ∧ width p r * ord Q (1-x k) = Q.ramificationIdx ℤ := by
    have hw := exact_ord Q (sub_ne_zero.mpr (hu k).symm)
    obtain ⟨r,hr',hv⟩ := SunNewton.root_order h2 haf rfl (hr k) hw (hw.pos.mpr hk)
    obtain ⟨b,hb,hb'⟩ := SunNewton.level_orbit h2 haf hc x hx hu he hr hr' Q
    exact ⟨r,hr',(congrArg Set.ncard (orbit_eq_iff.mpr ((hb' k).mpr hv))).trans hb,hv⟩
  obtain ⟨r,hr',hsize',hv⟩ := central i h
  have hr0 : r ≠ 0 := by rintro rfl;exact hsize hsize'
  have hs : (orbit I i).ncard = size p r := by simpa [size,width,hr0] using hsize'
  have hlt : p < size p r := size_strict hp3 (Nat.pos_of_ne_zero hr0)
  refine ⟨fun h' => (by omega : False).elim,⟨r,hr',hs⟩,?_,?_⟩
  · have ht := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    refine ⟨_,ht.pos.mpr h,?_,by rw [hsize'];exact hv⟩
    have hh := (unit (slope hm hi (by simpa using Q.neg_mem h : x i-1 ∈ Q))).mul (flip ht) (over_ne p Q)
    rwa [geom_sum₂_mul,one_pow,zero_add] at hh
  intro j hj hj'
  obtain ⟨s,_,hs',hv'⟩ := central j (by simpa using Q.add_mem h hj)
  obtain ⟨b,_,hb'⟩ := SunNewton.level_orbit h2 haf hc x hx hu he hr hr' Q
  rw [orbit_eq_iff.mpr ((hb' i).mpr hv)]
  apply (hb' j).mpr
  rwa [← hsize',← hj',hs']
end SunFull

/- Inertia at a prime occurring to arbitrary order. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w a : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

set_option maxHeartbeats 800000 in
lemma same {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C)
    {j : A} (hi : i ∈ C) (hj : j ∈ C)
    (htp : ¬p ∣ (C ∩ orbit (Q.inertia Gal(L/ℚ)) j).ncard)
    (hidx : (orbit (Q.inertia Gal(L/ℚ)) j).ncard*w = Q.ramificationIdx ℤ) (hw : 0 < w)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hxi : Exact Q (x i^m-1) w) (hxj : Exact Q (x j^m-1) w)
    (σ : Q.inertia Gal(L/ℚ)) (hσ : σ • i = i) : σ • j = j := by
  let I := Q.inertia Gal(L/ℚ)
  let S := C ∩ orbit I j
  have hj' : j ∈ S := ⟨hj,mem_orbit_self _⟩
  have ht0 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,hj'⟩
  have hs0 : 0 < (orbit I C).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩
  have he' (σ : I) (k : A) : x (σ • k)^m-1 = σ.val • (x k^m-1) := by
    rw [smul_sub,smul_pow',smul_one,show x (σ • k) = σ.val • x k from he _ _]
  rw [mass hC hj,mul_assoc] at hidx
  refine action (p := p) (S := S) rfl htp ht0 (cut hC hj).2 hidx
    hs0 hw (fun k => x k^m-1) he' ?_ hj' hxi σ hσ ?_
  · rintro k ⟨_,τ,rfl⟩
    rw [he']
    exact exact_smul τ hxj
  · have hfix := hC.smul_eq_of_mem hi (by rw [hσ];exact hi)
    exact ⟨hfix ▸ (show σ • j ∈ σ • C from Set.smul_mem_smul_set hj),mem_orbit j σ⟩
set_option maxHeartbeats 1100000 in
lemma twins (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C)
    (hs : p ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard)
    {j : A} (hi : i ∈ C) (hj : j ∈ C)
    (htp : ¬p ∣ (C ∩ orbit (Q.inertia Gal(L/ℚ)) j).ncard)
    (ho : (orbit (Q.inertia Gal(L/ℚ)) j).ncard = (orbit (Q.inertia Gal(L/ℚ)) i).ncard) :
    j ∈ orbit (Q.inertia Gal(L/ℚ)) i := by
  let I := Q.inertia Gal(L/ℚ)
  have hd (k : A) (hk : k ∈ C) : p ∣ (orbit I k).ncard :=
    hs.trans (SunPartitions.orbit_dvd hC hk)
  have hz (k : A) (hk : k ∈ C) : x k ∉ Q := fun h =>
    hp.out.not_dvd_one (by have := hd k hk; rwa [zero_size x hx he hr k h] at this)
  have h2 (k : A) (hk : k ∈ C) : (orbit I k).ncard ≠ p-2 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (h ▸ hd k hk)
  obtain ⟨_,_,⟨w,hw,hxi,hidx⟩,hfin⟩ := profile hp3 ha hm hN hc x hx hu he hr i (hz i hi) (h2 i hi)
  obtain ⟨hj',hj'',⟨v,_,hxj,hidx'⟩,_⟩ := profile hp3 ha hm hN hc x hx hu he hr j (hz j hj) (h2 j hj)
  have hh : w = v := Nat.eq_of_mul_eq_mul_left ((Set.ncard_pos (Set.toFinite _)).mpr
    ⟨_,mem_orbit_self _⟩) (hidx.trans (by rw [← ho]; exact hidx'.symm))
  subst v
  have hfix := same hC hi hj htp hidx' hw x he hxi hxj
  apply hfin j _ ho
  obtain ⟨r,_,h⟩ := hj''
  rw [h] at hidx'
  by_cases hn : r ≠ 0
  · simp only [size,hn,if_false] at h hidx'
    exact SunFull.high_twin ha (Nat.pos_of_ne_zero hn) hp3 (Nat.pos_of_ne_zero (by rintro rfl; simp at hm))
      hN (hr i) (hr j) (hz i hi) (hz j hj) hw (ho.symm.trans h) hidx'
      (fun σ hσ => by rw [← he,show σ.val • i = i from hσ])
      (fun σ hσ => by rw [← he,show σ.val • j = j from hfix σ hσ]) hxi hxj
  simp only [not_not.mp hn,size,if_true] at h hidx'
  exact SunFull.low_twin ha hp3 hm hN x (fun σ k => he σ.val k) hr i j (hz i hi) (hj' h)
    hw hidx' hxi hxj (ho.symm.trans h) hfix
end SunFull

/- The block system for arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

lemma prime_size (hp : p.Prime) (hp3 : 3 < p) (j : ℕ) :
    p ∣ size p j ∧ (size p j).Coprime (p-2) := by
  have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have h₂ : (p-1).Coprime (p-2) := by
    rw [show p-1 = p-2+1 by omega]
    simp [Nat.Coprime]
  unfold size
  split
  · exact ⟨dvd_refl _,h₁⟩
  exact ⟨dvd_mul_of_dvd_left (dvd_pow_self _ (by assumption)) _,(h₁.pow_left _).mul_left h₂⟩

lemma moving (hp : p.Prime) (hp3 : 3 < p) (ha : (orbit G b).ncard = p-2)
    (hor : ∀ i ∉ orbit G b, (orbit G i).ncard = 1 ∨ ∃ j, (orbit G i).ncard = size p j)
    (hC : IsBlock G C) (hc : ¬ p ∣ C.ncard) (hi : i ∈ C) (hi' : i ∉ orbit G b)
    (hm : (orbit G C).ncard ≠ 1) : p ∣ (orbit G C).ncard := by
  have hD := orbit_dvd hC hi
  obtain ⟨j,hj⟩ := (hor i hi').resolve_left (fun h => hm (Nat.eq_one_of_dvd_one (h ▸ hD)))
  rw [hj] at hD
  by_contra hn
  apply hc
  apply SunDeep.count (G := stabilizer G C)
  · intro σ k
    exact preserves_set (show σ.val • C = C from σ.prop) k
  intro k hk
  have hd := orbit_dvd hC hk
  have hne : k ∉ orbit G b := by
    intro h
    rw [orbit_eq_iff.mpr h,ha] at hd
    exact hm (Nat.eq_one_of_dvd_coprimes (prime_size hp hp3 j).2 hD hd)
  obtain ⟨r,hr⟩ := (hor k hne).resolve_left (fun h => hm (Nat.eq_one_of_dvd_one (h ▸ hd)))
  have hdiv : p ∣ (orbit G k).ncard := hr ▸ (prime_size hp hp3 r).1
  rw [mass hC hk] at hdiv
  rw [cap hC hk]
  exact (hp.dvd_mul.mp hdiv).resolve_left hn

lemma high (hp : p.Prime) (hp3 : 3 < p) (ht : ¬p ∣ t) (he : l*t = p^j*(p-1)) :
    l.factorization p = j ∧ t ∣ p-1 := by
  have h0 : 0 < l*t := by rw [he]; exact Nat.mul_pos (pow_pos hp.pos _) (by omega)
  have hpr : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  constructor
  · have hf := congrArg (fun x : ℕ => x.factorization p) he
    simp only [Nat.factorization_mul (Nat.pos_of_mul_pos_right h0).ne'
      (Nat.pos_of_mul_pos_left h0).ne',Nat.factorization_mul (pow_ne_zero j hp.ne_zero)
      (by omega : p-1 ≠ 0),Finsupp.add_apply,hp.factorization_pow,Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd ht,Nat.factorization_eq_zero_of_not_dvd hpr,add_zero] at hf
    exact hf
  apply ((hp.coprime_iff_not_dvd.mpr ht).symm.pow_right j).dvd_of_dvd_mul_left
  rw [← he];exact dvd_mul_left _ _
end SunFull

/- The block system for arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

def good (p : ℕ) (G : Type) [Group G] [MulAction G A] (C : Set A) : Set A :=
  {i ∈ C | ¬p ∣ (C ∩ orbit G i).ncard}

lemma rest (hC : IsBlock G C) : p ∣ (C \ good p G C).ncard := by
  apply SunDeep.count (G := stabilizer G C)
  · intro σ k
    have he := preserves_set (show σ.val • C = C from σ.prop) k
    have ho : orbit G (σ.val • k) = orbit G k := orbit_eq_iff.mpr (mem_orbit k σ.val)
    change σ.val • k ∈ C \ good p G C ↔ _
    simp only [Set.mem_sdiff,good,Set.mem_ofPred_eq,ho,he]
  intro i hi
  rw [cap hC hi.1]
  exact not_not.mp fun h => hi.2 ⟨hi.1,h⟩

set_option maxHeartbeats 850000 in
lemma good_size (hp : p.Prime) (hp3 : 3 < p)
    (hC : IsBlock G C) (hs : p ∣ (orbit G C).ncard)
    (ho : ∀ i ∈ C, ∃ j, (orbit G i).ncard = size p j)
    (htwin : ∀ i ∈ C, ∀ j ∈ C, ¬p ∣ (C ∩ orbit G j).ncard →
      (orbit G j).ncard = (orbit G i).ncard → j ∈ orbit G i) :
    (good p G C).ncard = 0 ∨ (good p G C).ncard ∣ p-1 ∨ (good p G C).ncard = p := by
  let l := (orbit G C).ncard
  let D := good p G C
  let U := {i ∈ D | (orbit G i).ncard = p}
  let V := {i ∈ D | (orbit G i).ncard ≠ p}
  have he : D.ncard = U.ncard + V.ncard := by
    have hh : D = U ∪ V := by ext i; simp only [U,V,Set.mem_union,Set.mem_ofPred_eq]; tauto
    rw [hh,Set.ncard_union_eq (Set.disjoint_left.mpr (fun _ hu hv => hv.2 hu.2))]
  have hU : U.ncard = 0 ∨ U.ncard = 1 ∧ l = p := by
    rcases U.eq_empty_or_nonempty with h|⟨i,hi,hio⟩
    · simp [h]
    have heq : U = C ∩ orbit G i := by
      ext j
      refine ⟨fun h => ⟨h.1.1,htwin _ hi.1 _ h.1.1 h.1.2 (h.2.trans hio.symm)⟩,?_⟩
      rintro ⟨hj,hj'⟩
      exact ⟨⟨hj,by rw [orbit_eq_iff.mpr hj'];exact hi.2⟩,by rw [orbit_eq_iff.mpr hj'];exact hio⟩
    have h₁ := mass hC hi.1
    have hl : l = p := Nat.dvd_antisymm (hio ▸ orbit_dvd hC hi.1) hs
    right
    refine ⟨?_,hl⟩
    rw [heq]
    change _ = l*_ at h₁
    rw [hl,hio] at h₁
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one];exact h₁.symm)
  have hV : V.ncard = 0 ∨ V.ncard ∣ p-1 ∧ l*V.ncard = p^(l.factorization p)*(p-1) := by
    have hhigh (i : A) (hi : i ∈ V) :
        (orbit G i).ncard = p^(l.factorization p)*(p-1) ∧ (C ∩ orbit G i).ncard ∣ p-1 := by
      obtain ⟨j,hj⟩ := ho i hi.1.1
      have hj' : j ≠ 0 := by rintro rfl;exact hi.2 hj
      simp only [size,if_neg hj'] at hj
      have hmass : l*(C ∩ orbit G i).ncard = p^j*(p-1) := (mass hC hi.1.1).symm.trans hj
      obtain ⟨he',hd⟩ := high hp hp3 hi.1.2 hmass
      exact ⟨by rw [he',hj],hd⟩
    rcases V.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [h]
    have heq : V = C ∩ orbit G i := by
      ext j
      refine ⟨fun h => ⟨h.1.1,htwin _ hi.1.1 _ h.1.1 h.1.2
        ((hhigh j h).1.trans (hhigh i hi).1.symm)⟩,?_⟩
      rintro ⟨hj,hj'⟩
      exact ⟨⟨hj,by rw [orbit_eq_iff.mpr hj'];exact hi.1.2⟩,by rw [orbit_eq_iff.mpr hj'];exact hi.2⟩
    right
    rw [heq]
    exact ⟨(hhigh i hi).2,(mass hC hi.1.1).symm.trans (hhigh i hi).1⟩
  change D.ncard = 0 ∨ D.ncard ∣ p-1 ∨ D.ncard = p
  rw [he]
  rcases hU with hu|⟨hu,hl⟩
  · rw [hu,zero_add]
    exact hV.imp_right (fun h => Or.inl h.1)
  rcases hV with hv|⟨_,hv⟩
  · rw [hu,hv,add_zero];exact Or.inr (Or.inl (one_dvd _))
  rw [hl,hp.factorization_self,pow_one] at hv
  have := Nat.eq_of_mul_eq_mul_left hp.pos hv
  omega
end SunFull

/- The block system for arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

lemma possible (hp : p.Prime) (hp3 : 3 < p)
    (hC : IsBlock G C) (hs : p ∣ (orbit G C).ncard)
    (ho : ∀ i ∈ C, ∃ j, (orbit G i).ncard = size p j)
    (htwin : ∀ i ∈ C, ∀ j ∈ C, ¬p ∣ (C ∩ orbit G j).ncard →
      (orbit G j).ncard = (orbit G i).ncard → j ∈ orbit G i) (hc : ¬p ∣ C.ncard) :
    C.ncard % p ∣ p-1 := by
  have hd := rest (p := p) hC
  have he := Set.ncard_sdiff_add_ncard_of_subset (show good p G C ⊆ C from fun _ h => h.1)
  have hh : C.ncard % p = (good p G C).ncard % p := by
    rw [← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
  have hn : ¬p ∣ (good p G C).ncard := fun h => hc (he ▸ dvd_add hd h)
  rcases good_size hp hp3 hC hs ho htwin with h|h|h
  · exact (hn (h ▸ dvd_zero p)).elim
  · have hl := Nat.le_of_dvd (by omega : 0 < p-1) h
    rwa [hh,Nat.mod_eq_of_lt (by omega : (good p G C).ncard < p)]
  exact (hn (dvd_of_eq h.symm)).elim

lemma impossible (hp3 : 3 < p) (ht : 1 < t)
    (h : t ∣ p-2 ∨ p ∣ t+2) (hmod : t % p ∣ p-1) : False := by
  have hcp : (p-1).Coprime (p-2) := by
    rw [show p-1 = p-2+1 by omega]
    simp [Nat.Coprime]
  rcases h with h|h
  · have hl := Nat.le_of_dvd (by omega : 0 < p-2) h
    rw [Nat.mod_eq_of_lt (by omega)] at hmod
    have := Nat.eq_one_of_dvd_coprimes hcp hmod h
    omega
  have he : t % p = p-2 := by
    have heq : t = (t+2-p)+(p-2) := by have := Nat.le_of_dvd (by omega : 0 < t+2) h; omega
    conv_lhs => rw [heq,Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_sub h (dvd_refl _)),zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : p-2 < p)]
  rw [he] at hmod
  have := Nat.eq_one_of_dvd_coprimes hcp hmod (dvd_refl _)
  omega
end SunFull

/- A nontrivial system would require two disjoint fixed blocks of incompatible sizes. -/
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] [ht : IsPretransitive G A]
    {p : ℕ} {a : A}

set_option maxHeartbeats 1200000 in
lemma force (I : Subgroup G) (hp : p.Prime) (hp3 : 3 < p)
    (ha : (orbit I a).ncard = p-2) (hc : p-2 < Nat.card A) (hn : ¬p ∣ Nat.card A)
    (hor : ∀ i ∉ orbit I a, ∃ j, (orbit I i).ncard = size p j)
    (hmix : ∀ C : Set A, IsBlock I C → a ∈ C → ¬ C ⊆ orbit I a → (orbit I C).ncard = 1)
    (htwin : ∀ C : Set A, IsBlock I C → p ∣ (orbit I C).ncard → ∀ i ∈ C, ∀ j ∈ C,
      ¬p ∣ (C ∩ orbit I j).ncard → (orbit I j).ncard = (orbit I i).ncard → j ∈ orbit I i)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) : B = Set.univ := by
  have hmain (j : A) (hj : j ∉ orbit I a) : p ∣ (orbit I j).ncard := by
    obtain ⟨r,hr⟩ := hor j hj
    rw [hr]
    exact (prime_size hp hp3 r).1
  have hdiv (T : Set A) (hT : IsBlock G T) (i : A) (hi : i ∈ T) : ¬p ∣ T.ncard :=
    fun h => hn (h.trans (hT.ncard_dvd_card ⟨i,hi⟩))
  have hfixed {T : Set A} (hT : IsBlock G T) (hb' : 1 < T.ncard) {i : A}
      (hi : i ∈ T) (hi' : i ∉ orbit I a) : (orbit I T).ncard = 1 := by
    by_contra h
    have hnd := hdiv T hT i hi
    have hs := SunFull.moving hp hp3 ha (fun j hj => Or.inr (hor j hj)) hT.subgroup hnd hi hi' h
    have ho (j : A) (hj : j ∈ T) : ∃ r, (orbit I j).ncard = size p r := by
      apply hor
      intro he
      have hd := hs.trans (orbit_dvd hT.subgroup hj)
      rw [orbit_eq_iff.mpr he,ha] at hd
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
    exact impossible hp3 hb' (SunDeep.no_simple I hp (by omega) ha hmain hmix hT hb')
      (possible hp hp3 hT.subgroup hs ho (htwin T hT.subgroup hs) hnd)
  have all (T : Set A) (hT : IsBlock G T) (hb' : 1 < T.ncard) {i : A}
      (hi : i ∈ T) (hi' : i ∉ orbit I a) : a ∈ T := by
    have hst := hfixed hT hb' hi hi'
    by_contra hnT
    have hdis (j : A) (hj : j ∈ T) : j ∉ orbit I a := by
      rintro ⟨σ,rfl⟩
      exact hnT ((stable hst σ _).mp hj)
    exact hdiv T hT i hi (SunDeep.count T (stable hst) (fun j hj => hmain j (hdis j hj)))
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
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1200000 in
lemma blocks [IsPretransitive Gal(L/ℚ) A] (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m)
    (hN : n+2 = p^a*m) (hlt : p < n+2)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {B : Set A} (hB : IsBlock Gal(L/ℚ) B) (ht : 1 < B.ncard) : B = Set.univ := by
  let I := Q.inertia Gal(L/ℚ)
  have hd : p ∣ n+2 := by rw [hN];exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have hn : ¬ p ∣ Nat.card A := by
    rw [Nat.card_eq_fintype_card,hc]
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
      ((Nat.dvd_add_right h).mp hd)
  have hz (i : A) : x i ∉ Q := by
    intro hi
    have h1 := Ideal.pow_mem_of_mem Q hi (n+2) (by omega)
    rw [hr] at h1
    have h2 := Q.sub_mem (Ideal.mul_mem_left Q (((n+1 : ℕ) : 𝓞 L)+1) hi) h1
    rw [sub_sub_cancel] at h2
    exact hp.out.not_dvd_one ((Nat.dvd_add_right ((under_nat (p := p) Q).mp h2)).mp hd)
  obtain ⟨b,hb,_,hdiv,hmix⟩ := inertia_structure hp.out hp3 (Or.inr hd) Q hc x hx hu he hr
  refine SunFull.force I hp.out hp3 hb (by rw [Nat.card_eq_fintype_card,hc];omega) hn ?_ hmix ?_ hB ht
  · intro i hi
    have hne : (orbit I i).ncard ≠ p-2 := fun h =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (h ▸ hdiv i hi (hz i))
    obtain ⟨j,_,hj⟩ := (profile hp3 ha hm (Or.inr hN) hc x hx hu he hr i (hz i) hne).2.1
    exact ⟨j,hj⟩
  intro C hC hs i hi j hj
  exact SunFull.twins hp3 ha hm (Or.inr hN) hc x hx hu he hr hC hs hi hj
end SunFull

/- Primitivity when a prime larger than three divides the second neighbor. -/
namespace SunFull
open SunPartitions SunNewton Finset SunFamilies
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise

set_option maxHeartbeats 1500000 in
theorem primitive {n p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hdv : p ∣ n+2) (hlt : p < n+2)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Primitive n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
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
  have hn0 : n+2 ≠ 0 := by omega
  have ha : 0 < (n+2).factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hdv
  let m := (n+2) / p^((n+2).factorization p)
  have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hN : n+2 = p^((n+2).factorization p)*m := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  exact hnt (Or.inr (blocks hp3 ha hm hN hlt hc x hx hu he hr Q hblock hb))

end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] hQ in
lemma fresh (hp : p.Prime) (he : (p:R) ∈ Q^e) (j : ℕ) :
    x^(p^j)-y^(p^j)-(x-y)^(p^j) ∈ Q^e := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ p j,pow_mul x,pow_mul y,pow_mul (x-y)]
    have hh := near_pow hp he (by simp : x^(p^j)-y^(p^j) ∈ Q^0)
    simpa using (Q^e).add_mem hh (pow_close ih p)

lemma uniform (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hj : 0 < j) (hj' : j < a) (hw : 0 < w)
    (hx : Exact Q (x-1) w) (hidx : p^j*(p-1)*w = e)
    (hh : x^(p^a)-1 ∈ Q^(a*e)) :
    (x-1)^(p^j*(p-1))+(p:R) ∈ Q^(e+p^j*w) := by
  let D := p^j*w
  have hD : 0 < D := Nat.mul_pos (pow_pos hp.pos _) hw
  have hD' : (p-1)*D = e := by unfold D;rw [← mul_assoc,mul_comm (p-1),hidx]
  have hle : D < e := by have := Nat.mul_le_mul_right D (by omega : 2 ≤ p-1);omega
  have ht := travel hp he h0 hx (k := j) hle
  have hl : x^(p^j)-1-(x-1)^(p^j) ∈ Q^e := by simpa using fresh (x := x) (y := 1) hp he.1 j
  have hm := pow_improve ht.1 (mem_pow hx.1 (p^j)) hl (by omega : 2 ≤ p-1)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hj'
  have ha : (x^(p^j))^(p^(b+1))-1^(p^(b+1)) ∈ Q^((b+2)*e) := by
    rw [one_pow,← pow_mul,← pow_add,show j+(b+1)=a by omega]
    exact Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (by omega)) hh
  have hth := threshold hp hp3 he h0 hD le_rfl (by simp : (1:R)-1 ∈ Q^D) ht hD' ha
  rw [← pow_mul] at hm
  convert (Q^(e+D)).sub_mem hth hm using 1
  ring
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

lemma scale {D : ℕ} (hp : p.Prime) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hD : (p-1)*D=e) (ht : d < e+D)
    (h : Exact Q (x^(p^j)-y^(p^j)) d) : ∃ t, Exact Q (x-y) t ∧ p^j*t = d := by
  induction j generalizing x y d with
  | zero => exact ⟨d,by simpa using h,by simp⟩
  | succ j ih =>
    rw [pow_succ p j,pow_mul x,pow_mul y] at h
    have hh : x^(p^j)-y^(p^j) ∉ Q^D := by
      intro h'
      apply h.2
      have he' : e+D = p*D := by rw [← hD,Nat.sub_mul,one_mul,Nat.sub_add_cancel
        (Nat.le_mul_of_pos_left D hp.pos)]
      exact Ideal.pow_le_pow_right ht (pow_error hp he.1 h' he'.le le_rfl)
    have hv := exact_ord Q (show x^(p^j)-y^(p^j) ≠ 0 from fun hz => hh (hz ▸ (Q^D).zero_mem))
    have hl : ord Q (x^(p^j)-y^(p^j)) < D := lt_of_not_ge fun h => hh (hv.lower h)
    obtain ⟨t,hx,ht'⟩ := ih (by omega) hv
    have hf := fast hp he h0 hv (by rw [← hD];exact Nat.mul_lt_mul_of_pos_left hl (Nat.sub_pos_of_lt hp.one_lt))
    exact ⟨t,hx,by rw [pow_succ',mul_assoc,ht']; exact hf.unique h⟩

lemma boost (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) {D r : ℕ} (hD : (p-1)*D=e) (hDe : D ≤ e) (ha : 0 < a)
    (hr : p*r=e) (hx : x-1 ∈ Q^r) {u : R}
    (hz : x^(p^a)-1-(p:R)^a*u ∈ Q^(a*e+D)) :
    (x-1)^p-(p:R)*(u-(x-1)) ∈ Q^(e+D) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have h2 : D ≤ 2*r := by
    apply le_of_mul_le_mul_left _ hp.pos
    rw [mul_left_comm p 2,hr]
    rw [Nat.sub_mul,one_mul] at hD
    have := Nat.le_mul_of_pos_left D hp.pos
    omega
  have hxp : x^p-1 ∈ Q^e := by simpa using pow_error hp he.1 hx hr.ge (by omega)
  have ht := amplify hp hp3 he.1 hDe (by simp : (1:R)-1 ∈ Q^D) le_rfl hxp a
  rw [one_pow,← pow_mul,← pow_succ',← Nat.succ_mul] at ht
  have hh := (Q^((a+1)*e+D)).sub_mem hz ht
  have hf : x^p-1-(p:R)*u ∈ Q^(e+D) := by
    apply cancel h0 (he.pow h0 a)
    rw [← add_assoc,← Nat.succ_mul]
    convert hh using 1
    simp only [Nat.succ_eq_add_one,pow_succ (p:R)]
    ring
  obtain ⟨c,hc⟩ := SunLayer.shift hp x 1
  rw [one_pow,one_pow] at hc
  have hm := Ideal.pow_le_pow_right (Nat.add_le_add_left h2 e) (mem_mul he.1 (mem_pow hx 2))
  rw [hc] at hf
  convert (Q^(e+D)).sub_mem hf (Ideal.mul_mem_right c _ hm) using 1
  ring
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

def kept (Q : Ideal (𝓞 L)) {A : Type} [MulAction (Q.inertia Gal(L/ℚ)) A] (i : A) (x : 𝓞 L) : Prop :=
  ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x

def rep (Q : Ideal (𝓞 L)) {A : Type} [MulAction (Q.inertia Gal(L/ℚ)) A] (i : A)
    (p k d : ℕ) (x : 𝓞 L) : Prop :=
  ∃ y : 𝓞 L, kept Q i y ∧ x-y^(p^k) ∈ Q^d

omit [Finite A] in
lemma residue_power (b : 𝓞 L) (k : ℕ) :
    ∃ v : 𝓞 L, kept Q i v ∧ b-v^(p^k) ∈ Q := by
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mk Q
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
  have hs : Function.Surjective (fun z : K => z^(p^k)) := by
    apply Finite.surjective_of_injective
    intro a b h
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := p^k)
    change a^(p^k) = b^(p^k) at h
    rw [sub_pow_char_pow,h,sub_self]
  obtain ⟨a,ha⟩ := hs (q b)
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v,hv,hv'⟩ := lift_residue Q u
  refine ⟨v,fun σ _ => hv σ,Ideal.Quotient.eq.mp ?_⟩
  change q b = q _
  change (q u)^(p^k) = q b at ha
  rw [map_pow,← ha,show q u = q v from Ideal.Quotient.eq.mpr hv']

omit [Finite A] in
lemma represent {D : ℕ} (hD : D ≤ Q.ramificationIdx ℤ)
    (hπ : Exact Q x w) (hk : kept Q i x)
    (hl : ∀ z, kept Q i z → ∀ t < D, Exact Q (y-z^(p^k)) t → p^k*w ∣ t) :
    rep Q i p k D y := by
  induction D with
  | zero => exact ⟨0,fun σ _ => smul_zero _,by simp⟩
  | succ D ih =>
    obtain ⟨u,hu,hu'⟩ := ih (by omega) (fun z hz t ht => hl z hz t (by omega))
    by_cases h : y-u^(p^k) ∈ Q^(D+1)
    · exact ⟨u,hu,h⟩
    obtain ⟨r,hr⟩ := hl u hu D (by omega) ⟨hu',h⟩
    have ht : Exact Q ((x^r)^(p^k)) D := by
      rw [hr,show p^k*w*r=p^k*(r*w) by ring]
      exact (hπ.pow (over_ne p Q) r).pow (over_ne p Q) _
    obtain ⟨b,hb⟩ := expand ht hu' (over_ne p Q)
    obtain ⟨v,hv,hv'⟩ := residue_power (p := p) (i := i) b k (Q := Q)
    have hm := Ideal.mul_mem_mul ht.1 hv'
    rw [← pow_succ] at hm
    have hf := fresh (x := u+v*x^r) (y := u) hp.out (ram_exact (p := p) Q).1 k
    rw [show u+v*x^r-u=v*x^r by ring,mul_pow] at hf
    refine ⟨u+v*x^r,fun σ hσ => ?_,?_⟩
    · rw [smul_add,smul_mul',smul_pow',hu σ hσ,hv σ hσ,hk σ hσ]
    convert (Q^(D+1)).sub_mem ((Q^(D+1)).add_mem hb hm) (Ideal.pow_le_pow_right hD hf) using 1
    ring
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

def law {R : Type} [CommRing R] (m n : ℕ) (u t : R) :=
  (m:R)*(1-t^n*u)-(t^m-1)

omit [IsDedekindDomain R] hQ in
lemma tilt (ht : y-x ∈ Q^d) (hd : 0 < d) {r : ℕ} (hr : 0 < r) :
    x*(y^r-x^r)-(r:R)*x^r*(y-x) ∈ Q^(d+1) := by
  have hh := linear x ht r
  rw [add_sub_cancel] at hh
  have hf := Ideal.mul_mem_left _ x (Ideal.pow_le_pow_right (by omega : d+1 ≤ 2*d) hh)
  have h : x*x^(r-1)=x^r := by rw [← pow_succ',Nat.sub_add_cancel hr]
  convert hf using 1
  linear_combination (r:R)*(y-x)*h

lemma incline {u : R} {n : ℕ} (h0 : Q ≠ ⊥) (hd : 0 < d)
    (hm : 0 < m) (hn : 0 < n) (hm' : (m:R) ∉ Q) (hn' : (n:R)+1 ∈ Q)
    (hx : x^m-1 ∈ Q) (hu : 1-x^n*u ∉ Q) (ht : Exact Q (y-x) d) :
    Exact Q (law m n u y-law m n u x) d := by
  let b := (m:R)*(-(n:R)*x^n*u-x^m)
  have hb : b ∉ Q := by
    have hu' : -(n:R)*x^n*u-x^m ∉ Q := by
      intro h
      apply hu
      convert Q.neg_mem (Q.add_mem (Q.add_mem h hx) (Ideal.mul_mem_right (x^n*u) _ hn')) using 1
      ring
    exact hQ.isPrime.mul_notMem hm' hu'
  have hl : x*(law m n u y-law m n u x)-b*(y-x) ∈ Q^(d+1) := by
    have h1 := Ideal.mul_mem_left _ (-(m:R)*u) (tilt ht.1 hd hn)
    convert (Q^(d+1)).sub_mem h1 (tilt ht.1 hd hm) using 1
    unfold law b
    ring
  have hb' := (unit hb).mul ht h0
  rw [zero_add] at hb'
  have hh := hb'.add_hi hl
  rw [add_sub_cancel] at hh
  have hx' : x ∉ Q := by
    intro h
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (by simpa using Q.sub_mem (Ideal.pow_mem_of_mem Q h m hm) hx))
  exact (hh.div (unit hx') h0).2
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] in
lemma fresh_law (hp : p.Prime) (he : (p:R) ∈ Q^e) (he' : 0 < e) (j m n : ℕ) :
    law m n (x^(p^j)) (y^(p^j)) - (law m n x y)^(p^j) ∈ Q^e := by
  let K := R ⧸ Q^e
  have hne : Q^e ≠ ⊤ := fun ht => hQ.isPrime.ne_top (top_unique
    (ht ▸ (show Q^e ≤ Q by simpa using Ideal.pow_le_pow_right (I := Q) he')))
  let : Nontrivial K := Ideal.Quotient.nontrivial_iff.mpr hne
  let q := Ideal.Quotient.mk (Q^e)
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr he
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpf
  apply Ideal.Quotient.eq.mp
  have hr (z : R) : q (z^(p^j)) = iterateFrobenius K p j (q z) := map_pow q _ _
  rw [hr]
  simp only [law,map_sub,map_mul,map_one,map_natCast,map_pow,iterateFrobenius_def]
  rfl

omit [IsDedekindDomain R] hQ in
lemma power_delta (hp : p.Prime) (he : (p:R) ∈ Q^e) {D : ℕ} (hD : (p-1)*D=e)
    (hDe : D ≤ e) (h : x-y^(p^k) ∈ Q^D) (m : ℕ) :
    (x^m-1)^p-(y^m-1)^(p^(k+1)) ∈ Q^(e+D) := by
  have hm := pow_close h m
  rw [← pow_mul,mul_comm (p^k),pow_mul y] at hm
  have hf := fresh (x := y^m) (y := 1) hp he k
  rw [one_pow] at hf
  have hh : x^m-1-(y^m-1)^(p^k) ∈ Q^D := by
    convert (Q^D).add_mem hm (Ideal.pow_le_pow_right hDe hf) using 1
    ring
  rw [pow_succ p k,pow_mul (y^m-1)]
  apply pow_error hp he hh _ le_rfl
  rw [← hD,Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left D hp.pos)]
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1000000 in
lemma test (hp3 : 3 < p) {f : 𝓞 L} {D : ℕ}
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (hD : (p-1)*D=Q.ramificationIdx ℤ) (hDe : D ≤ Q.ramificationIdx ℤ)
    (hπ : kept Q i x) (hπ' : x^s+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+D))
    (hk : p^(k+1) ∣ s)
    (h : (y^m-1)^p-(p:𝓞 L)*f ∈ Q^(Q.ramificationIdx ℤ+D))
    (hy : rep Q i p k D y) (hz : kept Q i z)
    (hd : d < D) (hf : Exact Q (z^(p^(k+1))-f) d) :
    p^(k+1)*w ∣ d := by
  let e := Q.ramificationIdx ℤ
  obtain ⟨r,hr⟩ := hk
  obtain ⟨v,hv,hv'⟩ := hy
  have he := ram_exact (p := p) Q
  have hv1 := power_delta hp.out he.1 hD hDe hv' m
  have ho : Odd (p^(k+1)) := (hp.out.odd_of_ne_two (by omega)).pow
  have h1 : (-(x^r*z))^(p^(k+1))-(p:𝓞 L)*z^(p^(k+1)) ∈ Q^(e+D) := by
    rw [ho.neg_pow,mul_pow,← pow_mul,mul_comm r,← hr]
    convert (Q^(e+D)).neg_mem (Ideal.mul_mem_right (z^(p^(k+1))) _ hπ') using 1
    ring
  have h2 := he.mul hf (over_ne p Q)
  have hv2 : Exact Q ((-(x^r*z))^(p^(k+1))-(v^m-1)^(p^(k+1))) (e+d) := by
    have hl := (Q^(e+D)).add_mem ((Q^(e+D)).sub_mem h1 h) hv1
    have hh := h2.add_hi (Ideal.pow_le_pow_right (Nat.add_le_add_left hd e) hl)
    convert hh using 1
    ring
  obtain ⟨t,ht,ht'⟩ := scale hp.out he (over_ne p Q) hD (by omega) hv2
  have hw := sub_order (p := p) hs hidx hs0 (fun σ hσ => by
    rw [smul_sub,smul_neg,smul_mul',smul_pow',smul_sub,smul_pow',smul_one,hπ σ hσ,hz σ hσ,hv σ hσ]) ht
  have hdiv : p^(k+1)*w ∣ e+d := ht' ▸ Nat.mul_dvd_mul_left _ hw
  exact (Nat.dvd_add_right (show p^(k+1)*w ∣ e by
    unfold e;rw [← hidx];exact Nat.mul_dvd_mul_right (show p^(k+1) ∣ s from ⟨r,hr⟩) _)).mp hdiv
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

omit [IsGalois ℚ L] [NumberField L] hQ in
lemma switch {t : ℕ} (h : Exact Q (x-y) t) : Exact Q (y-x) t := by
  rw [← neg_sub]
  simpa only [Exact,neg_mem_iff] using h

set_option maxHeartbeats 1300000 in
lemma step (hp3 : 3 < p) {D : ℕ}
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (hD : (p-1)*D=Q.ramificationIdx ℤ) (hDe : D ≤ Q.ramificationIdx ℤ)
    (hπ : kept Q i x) (hπ' : x^s+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+D))
    (hx : Exact Q x w) (hm : 0 < m) (hn : 0 < n) (hm' : ¬p ∣ m)
    (hn' : p ∣ n+1) (hy : y^m-1 ∈ Q)
    (hk : p^(k+1) ∣ s) (hz : kept Q i z)
    (hu : 1-y^n*z^(p^(k+1)) ∉ Q)
    (h : (y^m-1)^p-(p:𝓞 L)*law m n (z^(p^(k+1))) y ∈ Q^(Q.ramificationIdx ℤ+D))
    (hv : rep Q i p k D y) :
    rep Q i p (k+1) D y := by
  apply represent hDe hx hπ
  intro b hb t ht hbt
  by_cases ht' : t = 0
  · rw [ht'];exact dvd_zero _
  have h0 := over_ne p Q
  have hnt : (n:𝓞 L)+1 ∈ Q := by rw [← Nat.cast_add_one];exact (under_nat (p := p) Q).mpr hn'
  have h1 := incline h0 (Nat.pos_of_ne_zero ht') hm hn (mt (under_nat (p := p) Q).mp hm')
    hnt hy hu (switch hbt)
  have he := ram_exact (p := p) Q
  have h2 := fresh_law (x := z) (y := b) hp.out he.1 (by omega) (k+1) m n
  have h3 := h1.add_hi (Ideal.pow_le_pow_right (ht.trans_le hDe) ((Q^_).neg_mem h2))
  have hf : Exact Q ((law m n z b)^(p^(k+1))-law m n (z^(p^(k+1))) y) t := by
    convert h3 using 1
    ring
  exact test hp3 hs hidx hs0 hD hDe hπ hπ' hk h hv (fun σ hσ => by
    simp only [law,smul_sub,smul_mul',smul_pow',smul_one,invariant_nat,hz σ hσ,hb σ hσ]) ht hf

lemma lift_power (hp3 : 3 < p) {D : ℕ}
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (hD : (p-1)*D=Q.ramificationIdx ℤ) (hDe : D ≤ Q.ramificationIdx ℤ)
    (hπ : kept Q i x) (hπ' : x^s+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+D))
    (hx : Exact Q x w) (hm : 0 < m) (hn : 0 < n) (hm' : ¬p ∣ m)
    (hn' : p ∣ n+1) (hy : y^m-1 ∈ Q) (hy' : kept Q i y)
    (hk : p^k ∣ s) (hz : kept Q i z)
    (hu : 1-y^n*z^(p^k) ∉ Q)
    (h : (y^m-1)^p-(p:𝓞 L)*law m n (z^(p^k)) y ∈ Q^(Q.ramificationIdx ℤ+D)) :
    rep Q i p k D y := by
  induction k generalizing z with
  | zero => exact ⟨y,hy',by simp⟩
  | succ k ih =>
    refine step hp3 hs hidx hs0 hD hDe hπ hπ' hx hm hn hm' hn' hy hk hz hu h ?_
    apply ih ((pow_dvd_pow p (Nat.le_succ k)).trans hk) (z := z^p)
      (fun σ hσ => by rw [smul_pow',hz σ hσ])
    · rwa [← pow_mul,← pow_succ']
    rwa [← pow_mul,← pow_succ']
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

omit [Finite A] in
lemma deep_fixed (hf : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • x = x) (k : ℕ) :
    ∃ v, kept Q i v ∧ v^(p^k)-x ∈ Q^(Q.ramificationIdx ℤ) := by
  obtain ⟨u,_,hu⟩ := residue_power (p := p) (i := i) x k (Q := Q)
  obtain ⟨v,hv,hv'⟩ := lift_residue Q u
  refine ⟨v,fun σ _ => hv σ,fixed_high (p := p) (fun σ => ?_) ?_⟩
  · rw [smul_sub,smul_pow',hv σ,hf σ]
  · have h := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow u v (p^k)) hv'
    simpa using Q.neg_mem (Q.add_mem hu h)

set_option maxHeartbeats 900000 in
omit [Finite A] in
lemma offset {u : 𝓞 L} (hm : ¬p ∣ m) (hn : p ∣ n+1)
    (hy : y ∉ Q) (hd : 0 < d) (hd' : d < Q.ramificationIdx ℤ)
    (hw : Exact Q (y^m-1) d) (hu : u^(n+1)-1 ∈ Q^(d+1))
    (hδ : (y*u)^m-1 ∈ Q^(d+1)) (k : ℕ) :
    ∃ v, kept Q i v ∧ Exact Q (v^(p^k)-law m n u (y*u)) d := by
  obtain ⟨b,hb,hb'⟩ := lift_residue Q y
  have h0 := over_ne p Q
  have hb1 : b^m-1 ∈ Q := by
    have ht := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow y b m) hb'
    simpa using Q.sub_mem (hw.pos.mp hd) ht
  have hb2 := fixed_high (p := p) (x := b^m-1)
    (fun σ => by rw [smul_sub,smul_pow',hb σ,smul_one]) hb1
  have hdiff : Exact Q (y^m-b^m) d := by
    simpa using hw.add_hi ((Q^(d+1)).neg_mem (Ideal.pow_le_pow_right hd' hb2))
  have hx : Exact Q (y-b) d := by
    have ht := unit (slope hm hy hb')
    rw [← geom_sum₂_mul] at hdiff
    exact (hdiff.div ht h0).2
  have hn' : ¬p ∣ n := fun h => hp.out.not_dvd_one ((Nat.dvd_add_right h).mp hn)
  have ht := (unit (slope hn' hy hb')).mul hx h0
  rw [geom_sum₂_mul,zero_add] at ht
  have ht' := (unit (show (m:𝓞 L) ∉ Q from mt (under_nat (p := p) Q).mp hm)).mul ht h0
  rw [zero_add] at ht'
  obtain ⟨v,hv,hv'⟩ := deep_fixed (p := p) (i := i) (Q := Q) (x := (m:𝓞 L)*(1-b^n))
    (fun σ => by rw [smul_mul',invariant_nat,smul_sub,smul_one,smul_pow',hb σ]) k
  have h1 := (Q^(d+1)).add_mem (Ideal.pow_le_pow_right hd' hv')
    (Ideal.mul_mem_left _ ((m:𝓞 L)*y^n) hu)
  refine ⟨v,hv,?_⟩
  convert ht'.add_hi ((Q^(d+1)).add_mem h1 hδ) using 1
  unfold law
  rw [mul_pow y u n,pow_succ u]
  ring
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1300000 in
lemma conflict (hp3 : 3 < p) {D : ℕ}
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (hD : (p-1)*D=Q.ramificationIdx ℤ) (hDe : D ≤ Q.ramificationIdx ℤ)
    (hπ : kept Q i x) (hπ' : x^s+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+D))
    (hx : Exact Q x w) (hm : ¬p ∣ m) (hn : 0 < n) (hn' : p ∣ n+1)
    (hk : p^(k+1) ∣ s)
    (hy : y ∉ Q) (hy1 : 1-y^n ∉ Q) (hy' : kept Q i y) (hz : kept Q i z)
    (hd : 0 < d) (hd' : d < D) (hd'' : d = p^k*w) (hw : Exact Q (y^m-1) d)
    (hu : (z^(p^k))^(n+1)-1 ∈ Q^(d+1))
    (hδ : (y*z^(p^k))^m-1 ∈ Q^(d+1))
    (h : ((y*z^(p^k))^m-1)^p-(p:𝓞 L)*law m n (z^(p^k)) (y*z^(p^k)) ∈ Q^(Q.ramificationIdx ℤ+D)) :
    False := by
  have hq : (z^(p^k))^(n+1)-1 ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ d+1 by omega) hu
  have hh : 1-(y*z^(p^k))^n*z^(p^k) ∉ Q := by
    intro hf
    apply hy1
    convert Q.add_mem hf (Ideal.mul_mem_left Q (y^n) hq) using 1
    rw [mul_pow,pow_succ]
    ring
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl;simp at hm)
  have hyy : (y*z^(p^k))^m-1 ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ d+1 by omega) hδ
  have hl := lift_power hp3 hs hidx hs0 hD hDe hπ hπ' hx hm' hn hm hn' hyy
    (fun σ hσ => by rw [smul_mul',smul_pow',hy' σ hσ,hz σ hσ])
    ((pow_dvd_pow p (Nat.le_succ k)).trans hk) hz hh h
  obtain ⟨v,hv,hv'⟩ := offset (i := i) hm hn' hy hd (hd'.trans_le hDe) hw hu hδ (k+1)
  have hdvd := test hp3 hs hidx hs0 hD hDe hπ hπ' hk h hl hv hd' hv'
  rw [pow_succ',mul_assoc,← hd''] at hdvd
  exact (show d < p*d by simpa using Nat.mul_lt_mul_of_pos_right hp.out.one_lt hd).not_ge (Nat.le_of_dvd hd hdvd)
end SunFull

/- Inertia at a prime of arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] hQ in
lemma rotate {r t : ℕ} (hp : p.Prime) (he : (p:R) ∈ Q^e)
    (ha : 0 < a) (ht : 0 < t) (hr : r ≤ e)
    (hx : (x^m)^(p^a)-1 ∈ Q^(a*e))
    (c : ℕ) (hc : y^m-((x^m)^(p^t))^c ∈ Q^r) :
    let z := x^(c*(p^a-1))
    let u := z^(p^t)
    (y*u)^m-1 ∈ Q^r ∧ (u^m)^(p^a)-1 ∈ Q^(a*e+e) := by
  intro z u
  have ha' := Nat.le_mul_of_pos_left e ha
  have hu : u^m = (((x^m)^(p^t))^c)^(p^a-1) := by
    unfold u z
    simp only [← pow_mul]
    ring_nf
  constructor
  · have h1 := Ideal.mul_mem_right (u^m) _ hc
    have h2 := unit_diff hx (p^t*c)
    rw [mul_pow]
    have h3 : ((x^m)^(p^t))^c*u^m-1 ∈ Q^r := by
      rw [hu,← pow_succ',Nat.sub_add_cancel (pow_pos hp.pos _),← pow_mul ((x^m)^(p^t)),← pow_mul (x^m),← mul_assoc,mul_comm _ (p^a),pow_mul (x^m)]
      exact Ideal.pow_le_pow_right (hr.trans ha') h2
    convert (Q^r).add_mem h1 h3 using 1
    ring
  obtain ⟨b,hb⟩ := dvd_pow_self p ht.ne'
  have h4 : ((x^m)^(p^a))^p-1 ∈ Q^(a*e+e) := by
    simpa using pow_error hp he hx (by have := Nat.mul_le_mul_right (a*e) hp.two_le;omega)
      (by omega : a*e+e ≤ e+a*e)
  rw [hu]
  convert unit_diff h4 (b*c*(p^a-1)) using 2
  simp only [← pow_mul,hb]
  ring_nf

omit [IsDedekindDomain R] hQ in
lemma law_value {u : R} {n D : ℕ} (hN : n+1 = p^a*m)
    (he : (p:R) ∈ Q^e) (hD : D ≤ a*e) (hD' : D ≤ e)
    (hu : (u^m)^(p^a)-1 ∈ Q^(a*e+e))
    (hy : y*((y^m)^(p^a)-1) = (p:R)^a*m*(y-1))
    (hy' : (y^m)^(p^a)-1 ∈ Q^(a*e)) :
    ((y*u)^m)^(p^a)-1-(p:R)^a*((m:R)*(1-(y*u)^n*u)) ∈ Q^(a*e+D) := by
  have hy0 : y^(n+1)-1 ∈ Q^(a*e) := by rw [hN,mul_comm (p^a),pow_mul y]; exact hy'
  have hy1 : y*(y^(n+1)-1) = (p:R)^a*m*(y-1) := by rw [hN,mul_comm (p^a),pow_mul y];exact hy
  have hu' : u^(n+1)-1 ∈ Q^(a*e+D) := by
    rw [hN,mul_comm (p^a),pow_mul u]
    exact Ideal.pow_le_pow_right (Nat.add_le_add_left hD' _) hu
  have ht := (Q^(a*e+D)).add_mem
    (Ideal.mul_mem_left _ (y^(n+1)+(p:R)^a*m*y^n) hu')
    ((Q^(a*e+D)).sub_mem (Ideal.mul_mem_left _ (y^n) (show
      y*(y^(n+1)-1)-(p:R)^a*m*(y-1) ∈ Q^(a*e+D) from by rw [hy1,sub_self];simp))
      (mem_mul hy0 (Ideal.pow_le_pow_right hD hy0)))
  have hv := mem_mul (mem_pow he a) (Ideal.mul_mem_left _ (m:R) (Ideal.pow_le_pow_right hD hy0))
  rw [← pow_mul,mul_comm m,← hN,mul_pow]
  convert (Q^(a*e+D)).add_mem ht hv using 1
  rw [mul_pow y u n,pow_succ y,pow_succ u]
  ring
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 2000000 in
lemma unequal {t : ℕ} (hp3 : 3 < p) (ht : 0 < t) (htj : t < j) (hja : j < a)
    (hm : ¬p ∣ m) (hn : 0 < n) (hN : n+1 = p^a*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hr' : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hx0 : x ∉ Q) (hy0 : y ∉ Q) (hy1 : 1-y ∉ Q)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ) (hw : 0 < w)
    (hxk : kept Q i x) (hyk : kept Q i y)
    (hx : Exact Q (x^m-1) w) (hy : Exact Q (y^m-1) (p^t*w)) : False := by
  let e := Q.ramificationIdx ℤ
  let D := p^j*w
  let r := p^(j-1)*(p-1)*w
  let d := p^t*w
  have hD : (p-1)*D=e := by unfold D e;rw [← mul_assoc,mul_comm (p-1),hidx]
  have hDe : D ≤ e := (Nat.le_mul_of_pos_left D (by omega : 0 < p-1)).trans_eq hD
  have hrp : p*r=e := by
    unfold r e
    rw [← mul_assoc,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ j),hidx]
  have hre : r ≤ e := (Nat.le_mul_of_pos_left r hp.out.pos).trans_eq hrp
  have hd : 0 < d := Nat.mul_pos (pow_pos hp.out.pos _) hw
  have hdD : d < D := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.out.one_lt htj) hw
  have hdr : d < r := by
    have h1 := Nat.pow_le_pow_right hp.out.pos (show t ≤ j-1 by omega)
    have h2 : p^(j-1) < p^(j-1)*(p-1) := by
      simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p-1) (pow_pos hp.out.pos (j-1))
    exact Nat.mul_lt_mul_of_pos_right (h1.trans_lt h2) hw
  have h0 := over_ne p Q
  have he := ram_exact (p := p) Q
  have ha : 0 < a := by omega
  have hpN : p ∣ n+1 := by rw [hN];exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have hx' := high_value (Or.inl hN) hr hx0
  have hy' := high_value (Or.inl hN) hr' hy0
  have hπ' := uniform hp.out hp3 he h0 (by omega) hja hw hx hidx hx'
  have hv := travel hp.out he h0 hx (k := t) (hdD.trans_le hDe)
  have hv' : ((x^m)^(p^t))^(p^a)-1 ∈ Q^(a*e) := by
    rw [← pow_mul,mul_comm (p^t),pow_mul (x^m)]
    exact unit_diff hx' _
  have hidx' : p^(j-t)*(p-1)*d=e := by
    unfold d e
    rw [← mul_assoc,mul_right_comm (p^(j-t)) (p-1),← pow_add,Nat.sub_add_cancel htj.le,hidx]
  obtain ⟨c,hc⟩ := exponent hp3 ha hd hv hy hidx' hv' hy' hdr.le hrp.le
  let z := x^(c*(p^a-1))
  let u := z^(p^t)
  obtain ⟨hδ,hu⟩ := rotate hp.out he.1 ha ht hre hx' c hc
  have hDe' : D ≤ a*e := hDe.trans (Nat.le_mul_of_pos_left e ha)
  have hv0 := law_value hN he.1 hDe' hDe hu ((equations hr').1 hN) hy'
  have hboost := boost hp.out hp3 he h0 hD hDe ha hrp hδ hv0
  have hys : y^(n+1)-1 ∈ Q := by
    rw [hN,mul_comm (p^a),pow_mul y]
    simpa using Ideal.pow_le_pow_right (show 1 ≤ a*e by omega) hy'
  have hys' : 1-y^n ∉ Q := by
    intro h
    exact hy1 (by convert Q.neg_mem (Q.add_mem hys (Ideal.mul_mem_left Q y h)) using 1
                  rw [pow_succ'];ring)
  have hsu : u^(n+1)-1 ∈ Q^(d+1) := by
    rw [hN,mul_comm (p^a),pow_mul u]
    exact Ideal.pow_le_pow_right (by omega : d+1 ≤ a*e+e) hu
  exact conflict hp3 hs hidx (by have := pow_pos hp.out.pos j;exact Nat.mul_pos this (by omega))
    hD hDe (fun σ hσ => by rw [smul_sub,smul_pow',smul_one,hxk σ hσ]) hπ'
    hx hm hn hpN (dvd_mul_of_dvd_left (pow_dvd_pow p htj) _) hy0 hys' hyk
    (z := z) (fun σ hσ => by unfold z;rw [smul_pow',hxk σ hσ])
    hd hdD rfl hy hsu (Ideal.pow_le_pow_right hdr hδ) hboost
end SunFull

/- The block system for arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

set_option maxHeartbeats 1000000 in
lemma pick (hp : p.Prime) (hp3 : 3 < p)
    (hC : IsBlock G C) (hs : p ∣ (orbit G C).ncard)
    (ho : ∀ i ∈ C, ∃ j, (orbit G i).ncard = size p j)
    (htwin : ∀ i ∈ C, ∀ j ∈ C, ¬p ∣ (C ∩ orbit G j).ncard →
      (orbit G j).ncard = (orbit G i).ncard → j ∈ orbit G i)
    (hc : p ∣ C.ncard+1) :
    ∃ i ∈ C, ¬p ∣ (C ∩ orbit G i).ncard ∧ 1 < (C ∩ orbit G i).ncard ∧
      ∃ k : ℕ, 0 < k ∧ (orbit G i).ncard = p^k*(p-1) ∧ p^k ∣ (orbit G C).ncard := by
  let D := good p G C
  have hD : p ∣ D.ncard+1 := by
    have hh := Set.ncard_sdiff_add_ncard_of_subset (show D ⊆ C from fun _ h => h.1)
    rw [← hh,add_assoc] at hc
    exact (Nat.dvd_add_right (rest hC)).mp hc
  let U := {i ∈ D | (orbit G i).ncard = p}
  let V := {i ∈ D | (orbit G i).ncard ≠ p}
  have he : D.ncard = U.ncard + V.ncard := by
    have hh : D = U ∪ V := by ext i; simp only [U,V,Set.mem_union,Set.mem_ofPred_eq]; tauto
    rw [hh,Set.ncard_union_eq (Set.disjoint_left.mpr (fun _ hu hv => hv.2 hu.2))]
  have hU : U.ncard ≤ 1 := by
    rcases U.eq_empty_or_nonempty with h|⟨i,hi,hio⟩
    · simp [h]
    have heq : U ⊆ C ∩ orbit G i :=
      fun _ h => ⟨h.1.1,htwin _ hi.1 _ h.1.1 h.1.2 (h.2.trans hio.symm)⟩
    let : Fact p.Prime := ⟨hp⟩
    exact (Set.ncard_le_ncard heq).trans (Nat.le_of_dvd (by decide : 0<1)
      (small_cut hC hi.1 hs (by simpa)))
  have hV : 1 < V.ncard := by
    have := Nat.le_of_dvd (by omega : 0 < D.ncard+1) hD
    omega
  let l := (orbit G C).ncard
  have hhigh (i : A) (hi : i ∈ V) :
      (orbit G i).ncard = p^(l.factorization p)*(p-1) := by
    obtain ⟨j,hj⟩ := ho i hi.1.1
    have hj' : j ≠ 0 := by rintro rfl;exact hi.2 hj
    simp only [size,if_neg hj'] at hj
    have hmass : l*(C ∩ orbit G i).ncard = p^j*(p-1) := (mass hC hi.1.1).symm.trans hj
    rw [(high hp hp3 hi.1.2 hmass).1,hj]
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite V)).mp (by omega)
  have hsub : V ⊆ C ∩ orbit G i := fun j h => ⟨h.1.1,htwin _ hi.1.1 _ h.1.1 h.1.2
    ((hhigh j h).trans (hhigh i hi).symm)⟩
  have hpos : 0 < l := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩
  exact ⟨i,hi.1.1,hi.1.2,hV.trans_le (Set.ncard_le_ncard hsub),l.factorization p,
    (hp.dvd_iff_one_le_factorization hpos.ne').mp hs,hhigh i hi,Nat.ordProj_dvd l p⟩

lemma next_index (hp : p.Prime) (hp3 : 3 < p) (hk : 0 < k)
    (hC : IsBlock G C) (hs : p^k ∣ (orbit G C).ncard)
    (hi : i ∈ C) (hi' : p ∣ (C ∩ orbit G i).ncard)
    (ho : (orbit G i).ncard = size p j) : k < j := by
  have hl : p^(k+1) ∣ size p j := by
    rw [← ho,mass hC hi,pow_succ]
    exact Nat.mul_dvd_mul hs hi'
  by_contra! h
  have hh := (pow_dvd_pow p (Nat.succ_le_succ h)).trans hl
  rw [pow_succ] at hh
  by_cases hj : j = 0
  · change p^(k+1) ∣ _ at hl
    rw [hj] at hl
    exact (Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < k+1)).not_ge (by
      rw [pow_one];exact Nat.le_of_dvd hp.pos hl)
  rw [size,if_neg hj] at hh
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hh)
end SunFull

/- Inertia at a prime occurring exactly twice. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

open Finset
set_option maxHeartbeats 700000 in
include p in
lemma power_action {u : 𝓞 L} {s t : ℕ} {S : Set A} {j : A}
    (ht : S.ncard = t) (htp : ¬ p ∣ t) (ht0 : 0 < t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ k ∈ S, Exact Q (y k) w) (hj : j ∈ S)
    (hi : Exact Q u w) (hkept : kept Q i u) (σ : Q.inertia Gal(L/ℚ)) (hσ : σ • i = i)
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
  exact first_order (p := p) hi (hy j hj).1 σ (hkept σ hσ)
set_option maxHeartbeats 800000 in
lemma same_power {u : 𝓞 L} {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C)
    {j : A} (hi : i ∈ C) (hj : j ∈ C)
    (htp : ¬p ∣ (C ∩ orbit (Q.inertia Gal(L/ℚ)) j).ncard)
    (hidx : (orbit (Q.inertia Gal(L/ℚ)) j).ncard*w = Q.ramificationIdx ℤ) (hw : 0 < w)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hxi : Exact Q u w) (hxj : Exact Q (x j^m-1) w)
    (hkept : kept Q i u)
    (σ : Q.inertia Gal(L/ℚ)) (hσ : σ • i = i) : σ • j = j := by
  let I := Q.inertia Gal(L/ℚ)
  let S := C ∩ orbit I j
  have hj' : j ∈ S := ⟨hj,mem_orbit_self _⟩
  have ht0 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,hj'⟩
  have hs0 : 0 < (orbit I C).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩
  have he' (σ : I) (k : A) : x (σ • k)^m-1 = σ.val • (x k^m-1) := by
    rw [smul_sub,smul_pow',smul_one,show x (σ • k) = σ.val • x k from he _ _]
  rw [mass hC hj,mul_assoc] at hidx
  refine power_action (p := p) (S := S) rfl htp ht0 (cut hC hj).2 hidx
    hs0 hw (fun k => x k^m-1) he' ?_ hj' hxi hkept σ hσ ?_
  · rintro k ⟨_,τ,rfl⟩
    rw [he']
    exact exact_smul τ hxj
  · have hfix := hC.smul_eq_of_mem hi (by rw [hσ];exact hi)
    exact ⟨hfix ▸ (show σ • j ∈ σ • C from Set.smul_mem_smul_set hj),mem_orbit j σ⟩
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1200000 in
lemma outside (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C) (hi : i ∈ C)
    (hlt : 1 < (C ∩ orbit (Q.inertia Gal(L/ℚ)) i).ncard)
    (hk : 0 < k) (ho : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^k*(p-1))
    (hs : p^k ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard) : 1-x i ∉ Q := by
  intro h
  have h2 : 2 < p := by omega
  have haf : ((n+2)*(n+2-1)).factorization p = a := by
    rw [show n+2-1=n+1 by omega]
    exact (arithmetic ha hm (Or.inl hN)).2
  have ht := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  obtain ⟨r,hr',hv⟩ := SunNewton.root_order h2 haf rfl (hr i) ht (ht.pos.mpr h)
  obtain ⟨b,hb,hb'⟩ := SunNewton.level_orbit h2 haf hc x hx hu he hr hr' Q
  have heq := orbit_eq_iff.mpr ((hb' i).mpr hv)
  have hh : width p k = width p r := by
    rw [← hb,← heq,ho]
    simp [width,hk.ne']
  have hkr : k = r := (show StrictMono (width p) from fun _ _ h => SunNewton.width_strict h2 h).injective hh
  subst r
  apply hlt.not_ge
  apply center_cut h2 haf hc x hx hu he hr hk hr' i ho _ hC hi hs
  intro j
  rw [heq,hb']
  simp [width,hk.ne']

lemma regular (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C) (hs : p ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard) (hi : i ∈ C) :
    let I := Q.inertia Gal(L/ℚ)
    x i ∉ Q ∧ (∃ j < a, (orbit I i).ncard = size p j) ∧
    ∃ w, 0 < w ∧ Exact Q (x i^m-1) w ∧ (orbit I i).ncard*w = Q.ramificationIdx ℤ := by
  intro I
  have hd := hs.trans (SunPartitions.orbit_dvd hC hi)
  have hz : x i ∉ Q := fun h => hp.out.not_dvd_one (by rwa [zero_size x hx he hr i h] at hd)
  have h2 : (orbit I i).ncard ≠ p-2 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (h ▸ hd)
  have hh := (profile hp3 ha hm hN hc x hx hu he hr i hz h2).2
  exact ⟨hz,hh.1,hh.2.1⟩
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1800000 in
lemma limited (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C)
    (hs : p ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard) (hc' : p ∣ C.ncard+1) :
    let I := Q.inertia Gal(L/ℚ)
    C.ncard ≤ p ∧ ∀ j ∈ C, (orbit I j).ncard = p*(p-1) → 1-x j ∉ Q := by
  intro I
  have ho (i : A) (hi : i ∈ C) : ∃ j, (orbit I i).ncard = size p j := by
    obtain ⟨j,_,hh⟩ := (regular hp3 ha hm (Or.inl hN) hc x hx hu he hr hC hs hi).2.1
    exact ⟨j,hh⟩
  have ht (i : A) (hi : i ∈ C) (j : A) (hj : j ∈ C) :=
    SunFull.twins hp3 ha hm (Or.inl hN) hc x hx hu he hr hC hs hi hj
  obtain ⟨b,hb,hb',hb'',k,hk,hbk,hsk⟩ := pick hp.out hp3 hC hs ho ht hc'
  have hb0 := outside hp3 ha hm hN hc x hx hu he hr hC hb hb'' hk hbk hsk
  obtain ⟨hb1,_,v,hv,hbv,hidx'⟩ := regular hp3 ha hm (Or.inl hN) hc x hx hu he hr hC hs hb
  have hall (i : A) (hi : i ∈ C) : ¬p ∣ (C ∩ orbit I i).ncard := by
    intro hdiv
    obtain ⟨hi0,⟨j,hja,hij⟩,w,hw,hxw,hidx⟩ := regular hp3 ha hm (Or.inl hN) hc x hx hu he hr hC hs hi
    have hkj := next_index hp.out hp3 hk hC hsk hi hdiv hij
    simp only [size,if_neg (by omega : j ≠ 0)] at hij
    have hvw : v = p^(j-k)*w := by
      apply Nat.eq_of_mul_eq_mul_left (by have := pow_pos hp.out.pos k;exact Nat.mul_pos this (by omega) : 0 < p^k*(p-1))
      rw [hbk] at hidx'
      rw [hidx',← mul_assoc,mul_right_comm (p^k) (p-1),← pow_add,Nat.add_sub_of_le hkj.le,← hij,hidx]
    subst v
    have hpow := (hxw.pow (over_ne p Q) (p^(j-k)))
    have hfix := same_power hC hi hb hb' hidx' hv x he hpow hbv (by
      intro σ hσ
      rw [smul_pow',smul_sub,smul_pow',smul_one,← he,show σ.val • i = i from hσ])
    exact unequal (i := i) hp3 (by omega : 0 < j-k) (by omega) hja hm
      (by rw [← hc]; exact Fintype.card_pos_iff.mpr ⟨b⟩) hN (hr i) (hr b) hi0 hb1 hb0 hij
      (by rw [← hij];exact hidx) hw
      (fun σ hσ => by rw [← he,show σ.val • i = i from hσ])
      (fun σ hσ => by rw [← he,show σ.val • b = b from hfix σ hσ]) hxw hbv
  constructor
  · have heq : good p I C = C := Set.ext fun i => ⟨fun h => h.1,fun h => ⟨h,hall i h⟩⟩
    have hh := good_size hp.out hp3 hC hs ho ht
    rw [heq] at hh
    rcases hh with h|h|h
    · omega
    · have := Nat.le_of_dvd (by omega : 0 < p-1) h
      omega
    omega
  intro i hi hi'
  have heq : (orbit I i).ncard = (orbit I b).ncard := by
    have hi1 := (high hp.out hp3 (hall i hi) (j := 1)
      ((mass hC hi).symm.trans (by rw [pow_one];exact hi'))).1
    have hb1 := (high hp.out hp3 hb' ((mass hC hb).symm.trans hbk)).1
    rw [hi',hbk,← hb1,hi1,pow_one]
  have hmem := ht b hb i hi (hall i hi) heq
  exact fun h => hb0 (by simpa using Q.add_mem h (orbit_close x he hmem))
end SunFull

/- The block system for arbitrary multiplicity. -/
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

set_option maxHeartbeats 1200000 in
lemma collapse [ht : IsPretransitive G A] {z : A} (I : Subgroup G) (hp : p.Prime) (hp3 : 3 < p)
    (ha : (orbit I b).ncard = p-2) (hn : p ∣ Nat.card A+1)
    (hz : (orbit I z).ncard = 1)
    (hor : ∀ i ∉ orbit I b, i ≠ z → ∃ j, (orbit I i).ncard = size p j)
    (hmix : ∀ C : Set A, IsBlock I C → b ∈ C → ¬ C ⊆ orbit I b → (orbit I C).ncard = 1)
    (hlarge : p < (orbit I i).ncard)
    (hl : ∀ C : Set A, IsBlock I C → p ∣ (orbit I C).ncard → p ∣ C.ncard+1 →
      C.ncard ≤ p ∧ i ∉ C)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) : B = Set.univ := by
  have hmain (j : A) (hj : j ∉ orbit I b) (hj' : j ≠ z) : p ∣ (orbit I j).ncard := by
    obtain ⟨r,hr⟩ := hor j hj hj'
    rw [hr]
    exact (prime_size hp hp3 r).1
  have hd := SunDeep.with_simple I hp hp3 ha hz hmain hmix hB hb
  have hle : B.ncard ≤ Nat.card A := by simpa using Set.ncard_le_ncard (Set.subset_univ B)
  have hcon : p ∣ B.ncard+1 := by
    rw [show B.ncard+1 = Nat.card A+1-(Nat.card A-B.ncard) by omega]
    exact Nat.dvd_sub hn hd
  have hm {T : Set A} (hT : IsBlock G T) (hc : T.ncard = B.ncard) {j : A} (hj : j ∈ T)
      (hj' : j ∉ orbit I b) (hs : (orbit I T).ncard ≠ 1) : p ∣ (orbit I T).ncard := by
    refine SunFull.moving hp hp3 ha ?_ hT.subgroup ?_ hj hj' hs
    · intro r hr
      by_cases h : r = z
      · exact Or.inl (h.symm ▸ hz)
      exact Or.inr (hor r hr h)
    rw [hc]
    exact fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hcon)
  obtain ⟨U,hU,hi,hc⟩ := translate_to hB hb i
  have hs : (orbit I U).ncard = 1 := by
    by_contra h
    have hne : i ∉ orbit I b := fun h => by rw [orbit_eq_iff.mpr h,ha] at hlarge;omega
    exact (hl U hU.subgroup (hm hU hc hi hne h) (hc ▸ hcon)).2 hi
  have hsub : orbit I i ⊆ U := by
    rintro _ ⟨σ,rfl⟩
    exact (stable hs σ i).mpr hi
  have hbig : p < B.ncard := hlarge.trans_le ((Set.ncard_le_ncard hsub).trans hc.le)
  have all (T : Set A) (hT : IsBlock G T) (hct : T.ncard = B.ncard) : z ∈ T := by
    have hne : ¬T ⊆ orbit I b := fun h => by have := Set.ncard_le_ncard h; omega
    obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp hne
    have hs' : (orbit I T).ncard = 1 := by
      by_contra h
      have := (hl T hT.subgroup (hm hT hct hj hj' h) (hct ▸ hcon)).1
      omega
    by_contra h
    have hnt : b ∉ T := by
      intro hb'
      have hh := SunDeep.main_orbit (by omega : 2 < p) ha hb' hs'
        (fun k hk hk' => hmain k hk' (fun he => h (he ▸ hk)))
      rw [hct] at hh
      exact hp.not_dvd_one ((Nat.dvd_add_right hcon).mp hh)
    have hh : p ∣ T.ncard := by
      apply SunDeep.count T (stable hs')
      intro k hk
      refine hmain k ?_ (fun he => h (he ▸ hk))
      rintro ⟨σ,rfl⟩
      exact hnt ((stable hs' σ b).mp hk)
    rw [hct] at hh
    exact hp.not_dvd_one ((Nat.dvd_add_right hh).mp hcon)
  have hzB := all B hB rfl
  apply Set.eq_univ_of_forall
  intro j
  obtain ⟨g,hg⟩ := ht.exists_smul_eq z j
  have hj : j ∈ g • B := ⟨z,hzB,hg⟩
  exact (hB.smul_eq_of_nonempty ⟨z,all _ (hB.translate g) (Set.ncard_smul_set _ _),hzB⟩) ▸ hj
end SunFull

/- Comparing arbitrary levels by successive approximation. -/
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1500000 in
lemma left_blocks [IsPretransitive Gal(L/ℚ) A] (ha' : 1 < a)
    (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hz : (∏ i, -x i) = ((n+1 : ℕ) : 𝓞 L))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {B : Set A} (hB : IsBlock Gal(L/ℚ) B) (ht : 1 < B.ncard) : B = Set.univ := by
  let I := Q.inertia Gal(L/ℚ)
  have hp2 : 2 < p := by omega
  have hd : p ∣ n+1 := by rw [hN];exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have haf : ((n+2)*(n+2-1)).factorization p = a := by
    rw [show n+2-1=n+1 by omega]
    exact (arithmetic ha hm (Or.inl hN)).2
  have hNQ : ((n+1 : ℕ) : 𝓞 L) ∈ Q := (under_nat (p := p) Q).mpr hd
  obtain ⟨z,_,hz'⟩ := Ideal.IsPrime.prod_mem_iff.mp (hz.symm ▸ hNQ : (∏ i, -x i) ∈ Q)
  rw [neg_mem_iff] at hz'
  obtain ⟨b,hb,_,hdiv,hmix⟩ := inertia_structure hp.out hp3 (Or.inl hd) Q hc x hx hu he hr
  obtain ⟨i,hi,hi'⟩ := SunNewton.level_orbit hp2 haf hc x hx hu he hr ha' Q
  simp only [width,one_ne_zero,if_false,pow_one] at hi hi'
  have hil : p < (orbit I i).ncard := by
    rw [hi]
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p-1) hp.out.pos
  refine collapse I hp.out hp3 hb (by rw [Nat.card_eq_fintype_card,hc];exact hd)
    (zero_size x hx he hr z hz') ?_ hmix hil ?_ hB ht
  · intro j hj hj'
    have h0 : x j ∉ Q := fun h => hj' (zero_unique x hx hr j z h hz')
    have hne : (orbit I j).ncard ≠ p-2 := fun h =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (h ▸ hdiv j hj h0)
    obtain ⟨r,_,hr'⟩ := (profile hp3 ha hm (Or.inl hN) hc x hx hu he hr j h0 hne).2.1
    exact ⟨r,hr'⟩
  intro C hC hs hc'
  have ht' := limited hp3 ha hm hN hc x hx hu he hr hC hs hc'
  refine ⟨ht'.1,fun hiC => ht'.2 i hiC hi ?_⟩
  have hv := (hi' i).mp (mem_orbit_self _)
  have he' := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  exact (exact_ord Q (sub_ne_zero.mpr (hu i).symm)).pos.mp
    (Nat.pos_of_mul_pos_left (hv.symm ▸ he'))
end SunFull

/- Primitivity when a prime larger than three divides the first neighbor. -/
namespace SunFull
open SunPartitions SunNewton Finset SunFamilies
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise

set_option maxHeartbeats 1500000 in
theorem first_primitive {n p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hdv : p ∣ n+1)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Primitive n := by
  have hn0 : n+1 ≠ 0 := by omega
  have ha : 0 < (n+1).factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hdv
  let m := (n+1) / p^((n+1).factorization p)
  have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hN : n+1 = p^((n+1).factorization p)*m := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  by_cases ha' : (n+1).factorization p = 1
  · rw [ha',pow_one] at hN
    have hl := Nat.le_of_dvd (Nat.succ_pos n) hdv
    exact SunSimple.primitive hp hp3 hm (Or.inl hN) (by omega) hi
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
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
  obtain ⟨x,hx,he,hr,hz,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  exact hnt (Or.inr (left_blocks (by omega) hp3 ha hm hN hc x hx hu he hr hz Q hblock hb))
end SunFull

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

namespace SunFull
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

lemma even_prime (hn : 4 ≤ n) (ho : Even n) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) := by
  by_contra! h
  obtain ⟨b,hb⟩ := ho
  let a := (n+1).primeFactorsList.length
  have he : n+1 = 3^a := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq hd
    have := hq.two_le
    have hl : q ≤ 3 := by by_contra! h'; exact (h q hq h').1 hd
    have h2 : q ≠ 2 := by rintro rfl;omega
    omega
  have ha : 1 < a := by
    by_contra! h'
    interval_cases a <;> norm_num at he <;> omega
  obtain ⟨q,hq,h3,hd⟩ := SunIndex.three_neighbor ha
  rw [← he] at hd
  exact (h q hq h3).2 hd

end SunFull

theorem OMA.solution : OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1.H2 := by
  intro n hn _ hM hc _ f A hi
  have h4 : 4 ≤ n := by
    by_contra! h
    interval_cases n <;> norm_num at *
  have hex : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) := by
    rcases n.even_or_odd with ho|ho
    · exact SunFull.even_prime h4 ho
    exact SunFull.found h4 ho hc
  obtain ⟨p,hp,h3,hd|hd⟩ := hex
  · exact SunFull.first_primitive hp h3 hd hi
  have hl := Nat.le_of_dvd (by omega : 0 < n+2) hd
  exact SunFull.primitive hp h3 hd (lt_of_le_of_ne hl (fun he => hM (he ▸ hp))) hi
