import OMAReductions.R_OeisA217785_conjecture_4_R2_H2_R2
import Mathlib

/-
# Sun's fourth conjecture in the remaining even degrees

When n+1 is prime, inertia supplies an (n-1)-cycle. We treat n+2
supported on 2 and 3 by separating two cases at the prime 2.

* If n+2 = 2*3^b, a Frobenius lift rotates the pairs of roots.
  A binary code supplies a permutation moving at most eight roots.
  Conjugating by the long cycle gives a three-cycle.
* If n+2 = 4*m with m odd, the unique closest pairs are stable under
  inertia. The difference in the central pair has nonintegral order
  and the other differences have integral order. This isolates a swap.

The local calculations build on #265466, #270829 and #273001.

The remaining cases have n+2 divisible by eight. H1 concerns pure
powers of two and H2 concerns products with a positive power of three.
-/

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

/- Polynomials of finite root sets and their first-order terms. -/
namespace SunTower
open NumberField SunNewton MulAction Finset Polynomial
open scoped Classical Pointwise
variable {A R : Type} [Fintype A] [CommRing R]

lemma onRoots_deriv (y : A → R) {S : Set A} {i : A} (hi : i ∈ S) :
    (derivative ((∏ k ∈ S.toFinset, (X - C (y k))))).eval (y i) = ∏ j ∈ S.toFinset.erase i, (y i-y j) := by
  rw [derivative_prod_finset,eval_finsetSum,sum_eq_single i]
  · simp only [derivative_X_sub_C,mul_one,eval_prod,eval_sub,eval_X,eval_C]
  · intro j _ hj
    rw [eval_mul,eval_prod,prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,Set.mem_toFinset.mpr hi⟩),zero_mul]
    simp
  · simp [hi]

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

end SunLayer

/- The multiplicative order of two modulo a power of three.
A rotation counting lemma for binary codes. -/
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical

lemma two_order (a : ℕ) : orderOf (2 : ZMod (3^(a+1))) = 2 * 3^a := by
  let u : ZMod (3^(a+1)) := 2
  have h4 : orderOf (u^2) = 3^a := by
    have h := ZMod.orderOf_one_add_mul_prime Nat.prime_three (by decide) 1 (by norm_num) a
    norm_num [u] at h ⊢
    exact h
  have hd : 3^a ∣ orderOf u := h4 ▸ orderOf_pow_dvd 2
  have he : u^(2*3^a) = 1 := by rw [pow_mul,← h4,pow_orderOf_eq_one]
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one he)
  apply (show Nat.Coprime 2 (3^a) from (by decide : Nat.Coprime 2 3).pow_right a).mul_dvd_of_dvd_of_dvd _ hd
  have hu : (2 : ℕ)^orderOf u ≡ 1 [MOD 3^(a+1)] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    exact pow_orderOf_eq_one u
  have h3 := hu.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero a))
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at h3
  have hh := orderOf_dvd_of_pow_eq_one h3
  rwa [show orderOf (2 : ZMod 3) = 2 by
    apply orderOf_eq_prime <;> decide] at hh

lemma rotation {A : Type} [Fintype A] [Zero A] (f : Perm A) (a : ℕ)
    (h : f^(3^(a+1)) = 1) (h0 : f 0 = 0) (h' : ∀ x, (f^(3^a)) x = x → x = 0) :
    3^(a+1) ∣ Fintype.card A - 1 := by
  have hs : f.support = univ.erase 0 := by
    ext x
    simp only [mem_support,mem_erase,mem_univ,and_true]
    constructor
    · rintro hx rfl;exact hx h0
    intro hx hy
    exact hx (h' x (pow_apply_eq_self_of_apply_eq_self hy _))
  rw [← card_univ,← card_erase_of_mem (mem_univ (0 : A)),← hs,← sum_cycleType]
  apply Multiset.dvd_sum
  intro n hn
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    ((dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one h))
  by_cases hh : a+1 ≤ i
  · exact pow_dvd_pow _ hh
  rw [cycleType,Multiset.mem_map] at hn
  obtain ⟨c,hc,hcard⟩ := hn
  have hc' := (mem_cycleFactorsFinset_iff.mp hc).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < c.support.card from
    (two_le_card_support_of_ne_one hc'.ne_one).trans' (by decide : 0 < 2))
  have hcx := cycle_is_cycleOf hx hc
  have hf : c^(3^a) = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    change c.support.card = 3^i at hcard
    rw [hc'.orderOf,hcard]
    exact pow_dvd_pow _ (by omega)
  have he : x = 0 := h' x (by rw [← cycleOf_pow_apply_self,← hcx,hf];rfl)
  subst x
  rw [hcx] at hc
  exact ((mem_support.mp (cycleOf_mem_cycleFactorsFinset_iff.mp hc)) h0).elim
end SunPair

/- Rotation-invariant binary codes with a three-term relation. -/
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical
variable {t a : ℕ} {u : (ℕ → ZMod 2)}

lemma periodic (h : (∀ j : ℕ, u j + u (j+t) = u (j+2*t))) (i : ℕ) : u (i+3*t) = u i := by
  rw [show i+3*t = i+t+2*t by omega,← h,show i+t+t=i+2*t by omega,← h]
  exact (by decide : ∀ a b : (ZMod 2), b+(a+b)=a) _ _

lemma code {S : Submodule (ZMod 2) (ℕ → ZMod 2)} (ht : t = 3^a)
    (hr : ∀ u ∈ S, (∀ j : ℕ, u j + u (j+t) = u (j+2*t))) (hs : ∀ u ∈ S, (fun j : ℕ => u (j+1)) ∈ S)
    (hu : u ∈ S) (hne : u ≠ 0) (w : Fin (2*t) → (ZMod 2)) :
    ∃ v ∈ S, ∀ i : Fin (2*t), v i = w i := by
  have ht0 : 0 < t := ht ▸ by positivity
  let R : S → (Fin (2*t) → (ZMod 2)) := fun v i => v.val i
  have hR : Function.Injective R := by
    intro x y he
    apply Subtype.ext
    funext i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < 2*t
      · exact congrFun he ⟨i,hi⟩
      let k := i-2*t
      have hx := hr _ x.prop k
      have hy := hr _ y.prop k
      rw [show k+2*t = i by omega] at hx hy
      rw [← hx,← hy,ih k (by omega),ih (k+t) (by omega)]
  let : Finite S := Finite.of_injective R hR
  let : Fintype S := Fintype.ofFinite _
  let f : S → S := fun v => ⟨(fun j : ℕ => v.val (j+1)),hs _ v.prop⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    rw [← periodic (hr _ x.prop) i, ← periodic (hr _ y.prop) i,
      show i+3*t = (i+3*t-1)+1 by omega]
    exact congrFun (congrArg Subtype.val he) _
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hp (k : ℕ) (x : S) (i : ℕ) : ((σ^k) x).val i = x.val (i+k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change ((σ^k) x).val (i+1) = _
      rw [ih,show i+1+k = i+k.succ by omega]
  have h0 : σ^(3^(a+1)) = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    funext i
    rw [hp,pow_succ',← ht,periodic (hr _ x.prop)]
    rfl
  have h1 (x : S) (h : (σ^(3^a)) x = x) : x = 0 := by
    have eq (i : ℕ) : x.val (i+t) = x.val i := by rw [ht,← hp,h]
    apply Subtype.ext
    funext i
    have hx := hr _ x.prop i
    rw [show i+2*t=i+t+t by omega,eq (i+t),eq] at hx
    exact add_right_cancel (hx.trans (zero_add _).symm)
  let d := Module.finrank (ZMod 2) S
  have hd : Fintype.card S = 2^d := by
    rw [Module.card_eq_pow_finrank (K := (ZMod 2)),ZMod.card]
  have hp2 : 0 < d := by
    by_contra! hh
    have hc := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial S from
      ⟨⟨⟨u,hu⟩,0,fun h => hne (congrArg Subtype.val h)⟩⟩)
    rw [hd,show d = 0 by omega,pow_zero] at hc
    omega
  have hm := rotation σ a h0 rfl h1
  rw [hd,← Nat.modEq_iff_dvd' (Nat.one_le_pow d 2 (by decide)),← ZMod.natCast_eq_natCast_iff,
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at hm
  have he := orderOf_dvd_of_pow_eq_one hm.symm
  rw [two_order,← ht] at he
  have he' := Nat.le_of_dvd hp2 he
  have hi := Fintype.card_le_of_injective R hR
  have hc : Fintype.card (Fin (2*t) → (ZMod 2)) = 2^(2*t) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have hsur := (Fintype.bijective_iff_injective_and_card R).mpr
    ⟨hR,hi.antisymm (by rw [hc,hd];exact Nat.pow_le_pow_right (by decide) he')⟩
  obtain ⟨v,hv⟩ := hsur.2 w
  exact ⟨v,v.prop,fun i => congrFun hv i⟩
end SunPair

/- A sparse element of a cyclic code on six blocks of length t. -/
namespace SunPair
open Finset
open scoped Classical
variable {t a : ℕ}
lemma add_self (b : (ZMod 2)) : b+b=0 := (by decide : ∀ a : (ZMod 2), a+a=0) b

theorem sparse (ht : t = 3^a) {C : Submodule (ZMod 2) (ℕ → ZMod 2)}
    (hs : ∀ u ∈ C, (fun j : ℕ => u (j+1)) ∈ C) {v : (ℕ → ZMod 2)} (hv : v ∈ C)
    (hn : v ≠ 0) (he : ∀ i, v i + v (i+2*t) = v (i+4*t)) :
    ∃ u ∈ C, u 0 = 1 ∧ ∀ k < 6*t, u k ≠ 0 → k ∈ ({0,2*t,3*t,5*t} : Finset ℕ) := by
  have ht0 : 0 < t := ht ▸ by positivity
  let D : Submodule (ZMod 2) (ℕ → ZMod 2) := {
    carrier := {u | u ∈ C ∧ (∀ j : ℕ, u j + u (j+t) = u (j+2*t))}
    zero_mem' := ⟨C.zero_mem,by intro i;simp⟩
    add_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      exact ⟨C.add_mem hx hy, fun i => by
        simp only [Pi.add_apply,← hx' i,← hy' i];abel⟩
    smul_mem' := by
      rintro c x ⟨hx,hx'⟩
      exact ⟨C.smul_mem c hx, fun i => by
        simp only [Pi.smul_apply,← hx' i,smul_add]⟩ }
  have hD (u : (ℕ → ZMod 2)) (hu : u ∈ D) : (∀ j : ℕ, u j + u (j+t) = u (j+2*t)) := hu.2
  have hS (u : (ℕ → ZMod 2)) (hu : u ∈ D) : (fun j : ℕ => u (j+1)) ∈ D := by
    refine ⟨hs _ hu.1,fun i => ?_⟩
    simp only [show i+t+1=i+1+t by omega,show i+2*t+1=i+1+2*t by omega]
    exact hD u hu (i+1)
  have hne : ∃ u ∈ D, u ≠ 0 := by
    have hC (k : ℕ) : (fun j : ℕ => v (j+k)) ∈ C := by
      induction k with
      | zero => exact hv
      | succ k ih =>
        convert hs _ ih using 1
        funext i
        rw [show i+k.succ = i+1+k by omega]
    by_cases h : (∀ j : ℕ, v j + v (j+t) = v (j+2*t))
    · exact ⟨v,⟨hv,h⟩,hn⟩
    let u := v + (fun j : ℕ => v (j+(3*t)))
    have he' (i : ℕ) : v (i+6*t) = v i := by
      have h' := he (i+2*t)
      rw [show i+2*t+2*t=i+4*t by omega,show i+2*t+4*t=i+6*t by omega,← he i] at h'
      rw [← h']
      exact (by decide : ∀ a b : (ZMod 2),b+(a+b)=a) _ _
    have hu (i : ℕ) : u (i+3*t) = u i := by
      simp only [u,Pi.add_apply,show i+3*t+3*t=i+6*t by omega,he']
      exact add_comm _ _
    have hu' (i : ℕ) : u i + u (i+2*t) = u (i+4*t) := by
      simp only [u,Pi.add_apply,show i+2*t+3*t=i+3*t+2*t by omega,
        show i+4*t+3*t=i+3*t+4*t by omega,← he i,← he (i+3*t)]
      abel
    have hrel : (∀ j : ℕ, u j + u (j+t) = u (j+2*t)) := by
      intro i
      have h' := hu' i
      rw [show i+4*t=i+t+3*t by omega,hu] at h'
      rw [← h',← add_assoc,add_self,zero_add]
    refine ⟨u,⟨C.add_mem hv (hC _),hrel⟩,fun hz => ?_⟩
    apply h
    intro i
    have h' := congrFun hz (i+t)
    change v (i+t)+v (i+t+3*t) = 0 at h'
    rw [show i+t+3*t=i+4*t by omega,← he i] at h'
    exact (by decide : ∀ a b c : (ZMod 2),b+(a+c)=0 → a+b=c) _ _ _ h'
  obtain ⟨x,hx,hx'⟩ := hne
  obtain ⟨u,hu,hw⟩ := code ht hD hS hx hx' (fun i => if i.val = 0 then 1 else 0)
  have low (k : ℕ) (hk : k < 2*t) : u k = if k = 0 then 1 else 0 := hw ⟨k,hk⟩
  have mid (k : ℕ) (hk : k < 3*t) (hn : u k ≠ 0) : k = 0 ∨ k = 2*t := by
    by_cases h : k < 2*t
    · exact Or.inl (by by_contra hh;exact hn ((low k h).trans (if_neg hh)))
    right
    by_contra hh
    apply hn
    have hl := hD _ hu (k-2*t)
    rw [low _ (by omega), low (k-2*t+t) (by omega), if_neg (by omega), if_neg (by omega),
      show k-2*t+2*t=k by omega,add_zero] at hl
    exact hl.symm
  refine ⟨u,hu.1,(low 0 (by omega)).trans (if_pos rfl),fun k hk hn => ?_⟩
  simp only [mem_insert,mem_singleton]
  by_cases hl : k < 3*t
  · have := mid k hl hn;omega
  have heq : u k = u (k-3*t) := by
    have hy := periodic (hD _ hu) (k-3*t)
    rwa [Nat.sub_add_cancel (by omega : 3*t ≤ k)] at hy
  have := mid (k-3*t) (by omega) (fun h => hn (heq.trans h))
  omega
end SunPair

/- Coordinates of permutations preserving a collection of pairs. -/
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical
variable {A F : Type} [Fintype A] [DecidableEq A]
    {r : A → F} {f g h : Perm A} {i j : A}
omit [Fintype A] in
lemma zero_bit : (if g i = i then (0 : (ZMod 2)) else 1) = 0 ↔ g i = i := by simp

lemma third (hp : (∀ a, (univ.filter fun c => r c = r a).card = 2)) {x y z : A} (hy : r y = r x) (hz : r z = r x)
    (h1 : y ≠ x) (h2 : z ≠ x) : y = z := by
  by_contra h
  have he : ({x,y,z} : Finset A) ⊆ univ.filter fun i => r i = r x := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp_all
  have hl := card_le_card he
  rw [hp x] at hl
  simp [h1.symm,h2.symm,h] at hl

lemma same (hp : (∀ a, (univ.filter fun c => r c = r a).card = 2)) (hg : (∀ a, r (g a) = r a)) (hr : r j = r i) : (if g j = j then (0 : (ZMod 2)) else 1) = (if g i = i then (0 : (ZMod 2)) else 1) := by
  by_cases h : j = i
  · rw [h]
  have move {x y : A} (hxy : x ≠ y) (h' : r x = r y) (hy : g y = y) : g x = x := by
    by_contra hx
    have hh : g x = y := third hp (hg x) h'.symm hx hxy.symm
    exact hxy (g.injective (hh.trans hy.symm))
  simp [show g j = j ↔ g i = i from ⟨move (Ne.symm h) hr.symm,move h hr⟩]

lemma bit_mul (hp : (∀ a, (univ.filter fun c => r c = r a).card = 2)) (hg : (∀ a, r (g a) = r a)) (hh : (∀ a, r (h a) = r a)) (i : A) :
    (if (g*h) i = i then (0 : (ZMod 2)) else 1) = (if g i = i then (0 : (ZMod 2)) else 1) + (if h i = i then (0 : (ZMod 2)) else 1) := by
  by_cases hi : h i = i
  · simp [hi]
  have hj : (if g (h i) = (h i) then (0 : (ZMod 2)) else 1) = (if g i = i then (0 : (ZMod 2)) else 1) := same hp hg (hh i)
  by_cases hg' : g i = i
  · have hg'' := zero_bit.mp (hj.trans (zero_bit.mpr hg'))
    simp [hg',hg'',hi]
  have hm : g (h i) = i := by
    by_contra ht
    have ha := third hp ((hg _).trans (hh i)) (hh i) ht hi
    exact hg' (zero_bit.mp ((same hp hg (hh i)).symm.trans (zero_bit.mpr ha)))
  simp only [mul_apply,hm,if_neg hi,if_neg hg']
  decide

omit [Fintype A] [DecidableEq A] in
lemma rot_pow (hf : (∀ a c, r (f a) = r (f c) ↔ r a = r c)) (k : ℕ) : (∀ a c, r ((f^k) a) = r ((f^k) c) ↔ r a = r c) := by
  induction k with
  | zero => simp
  | succ k ih => intro i j;rw [pow_succ',mul_apply,mul_apply,hf,ih]

omit [Fintype A] [DecidableEq A] in
lemma rotate (hf : (∀ a c, r (f a) = r (f c) ↔ r a = r c)) (hg : (∀ a, r (g a) = r a)) : (∀ a, r ((f⁻¹*g*f) a) = r a) := by
  intro i
  apply (hf _ _).mp
  simp [hg _]

omit [Fintype A] in
lemma bit_rotate (f g : Perm A) (i : A) : (if (f⁻¹*g*f) i = i then (0 : (ZMod 2)) else 1) = (if g (f i) = (f i) then (0 : (ZMod 2)) else 1) := by
  simp only [mul_apply,inv_eq_iff_eq]
end SunPair

/- A permutation moving at most four pairs. -/
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical
variable {A F : Type} [Fintype A] [DecidableEq A]
    {r : A → F} {G : Subgroup (Perm A)} {f g : Perm A} {b : A} {a t : ℕ}

set_option maxHeartbeats 850000 in
theorem four_pairs (ht : t = 3^a) (hp : (∀ a, (univ.filter fun c => r c = r a).card = 2)) (hf : f ∈ G) (hf' : (∀ a c, r (f a) = r (f c) ↔ r a = r c))
    (hc : r ((f^(6*t)) b) = r b)
    (hcover : ∀ i, r ((f^(2*t)) i) = r i ∨ ∃ k < 6*t, r i = r ((f^k) b))
    (hg : g ∈ G) (hg' : (∀ a, r (g a) = r a)) (hb : g b = b) (hn : g ((f^(2*t)) b) ≠ (f^(2*t)) b) :
    ∃ u ∈ G, u ≠ 1 ∧ u.support.card ≤ 8 := by
  let low (i : A) := r ((f^(2*t)) i) = r i
  let seq (q : Perm A) : (ℕ → ZMod 2) := fun k => (if q ((f^k) b) = ((f^k) b) then (0 : (ZMod 2)) else 1)
  let C : Submodule (ZMod 2) (ℕ → ZMod 2) := {
    carrier := {v | ∃ q ∈ G, (∀ a, r (q a) = r a) ∧ (∀ i, low i → q i = i) ∧ seq q = v}
    zero_mem' := by
      refine ⟨1,G.one_mem,fun i => rfl,fun i _ => rfl,?_⟩
      funext k; exact zero_bit.mpr rfl
    add_mem' := by
      rintro x y ⟨p,hp',hpr,hpl,rfl⟩ ⟨q,hq,hqr,hql,rfl⟩
      refine ⟨p*q,G.mul_mem hp' hq,fun i => (hpr _).trans (hqr i),?_,?_⟩
      · intro i hi; rw [mul_apply,hql i hi,hpl i hi]
      funext i; exact bit_mul hp hpr hqr _
    smul_mem' := by
      intro c x hx
      rcases (by decide : ∀ c : (ZMod 2), c = 0 ∨ c = 1) c with rfl|rfl
      · rw [zero_smul]
        refine ⟨1,G.one_mem,fun i => rfl,fun i _ => rfl,?_⟩
        funext k; exact zero_bit.mpr rfl
      rwa [one_smul] }
  have hS (u : (ℕ → ZMod 2)) (hu : u ∈ C) : (fun j : ℕ => u (j+1)) ∈ C := by
    obtain ⟨q,hq,hqr,hql,rfl⟩ := hu
    refine ⟨f⁻¹*q*f,G.mul_mem (G.mul_mem (G.inv_mem hf) hq) hf,rotate hf' hqr,?_,?_⟩
    · intro i hi
      have hli : low (f i) := by
        unfold low
        rw [← mul_apply,← pow_succ,pow_succ',mul_apply,hf']
        exact hi
      simp [hql _ hli]
    funext k
    simp only [seq,bit_rotate,pow_succ',mul_apply]
  let v := seq (g*((f^(2*t))⁻¹*g*f^(2*t)))
  have hv : v ∈ C := by
    have hft := G.pow_mem hf (2*t)
    have hr := rotate (rot_pow hf' (2*t)) hg'
    refine ⟨_,G.mul_mem hg (G.mul_mem (G.mul_mem (G.inv_mem hft) hg) hft),
      fun i => (hg' _).trans (hr i),fun i hi => zero_bit.mp ?_,rfl⟩
    rw [bit_mul hp hg' hr,bit_rotate,same hp hg' (show r ((f^(2*t)) i) = r i from hi),add_self]
  have hv' (i : ℕ) : v i = seq g i + seq g (i+2*t) := by
    unfold v seq
    rw [bit_mul hp hg' (rotate (rot_pow hf' _) hg'),bit_rotate,add_comm i (2*t),pow_add,mul_apply]
  have hn' : v ≠ 0 := by
    intro h
    have h' := hv' 0
    rw [h,Pi.zero_apply,zero_add] at h'
    simp only [seq,pow_zero,one_apply,zero_bit.mpr hb,zero_add] at h'
    exact hn (zero_bit.mp h'.symm)
  have he (i : ℕ) : v i + v (i+2*t) = v (i+4*t) := by
    have hh : seq g (i+6*t) = seq g i := by
      unfold seq
      apply same hp hg'
      rw [pow_add,mul_apply]
      exact (rot_pow hf' i _ _).mpr hc
    rw [hv',hv',hv',show i+2*t+2*t=i+4*t by omega,show i+4*t+2*t=i+6*t by omega,hh]
    exact (by decide : ∀ x y z : (ZMod 2), x+y+(y+z)=z+x) _ _ _
  obtain ⟨w,hw,hw',htop⟩ := sparse ht hS hv hn' he
  obtain ⟨q,hq,hqr,hql,rfl⟩ := hw
  refine ⟨q,hq,?_,?_⟩
  · rintro rfl
    exact zero_ne_one ((zero_bit.mpr (by rfl : (1 : Perm A) ((f^0) b) = _)).symm.trans hw')
  let T : Finset ℕ := {0,2*t,3*t,5*t}
  let U (k : ℕ) := univ.filter fun i => r i = r ((f^k) b)
  have hsub : q.support ⊆ T.biUnion U := by
    intro i hi
    have hnq := mem_support.mp hi
    obtain ⟨k,hk,hki⟩ := (hcover i).resolve_left (fun h => hnq (hql i h))
    have hwk : seq q k ≠ 0 := fun h => hnq (zero_bit.mp ((same hp hqr hki).trans h))
    exact mem_biUnion.mpr ⟨k,htop k hk hwk,mem_filter.mpr ⟨mem_univ _,hki⟩⟩
  have hcT : T.card ≤ 4 := by
    have hp0 : 0 < t := ht ▸ by positivity
    simp [T,show 2*t ≠ 3*t by omega,show 2*t ≠ 5*t by omega,show 3*t ≠ 5*t by omega,hp0.ne']
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul T U 2 (fun k _ =>
    (hp ((f^k) b)).le)).trans (by omega))
end SunPair

/- A long cycle and a small nonidentity permutation give a three-cycle. -/
namespace SunPair
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)}
    {f g h : Perm A} {a : A}

lemma separate (hf : f.IsCycle) (T : Finset A) (ht : T ⊆ f.support)
    (hc : T.card * T.card < f.support.card) :
    ∃ k : ℕ, ∀ i ∈ T, (f^k) i ∉ T := by
  by_contra! hx
  choose y hy h using hx
  let F (i : Fin f.support.card) : T × T := (⟨_,hy i⟩,⟨_,h i⟩)
  have hi : Function.Injective F := by
    intro i j hij
    have he : y i = y j := congrArg (fun u => u.1.val) hij
    have he' : (f^(i:ℕ)) (y i) = (f^(j:ℕ)) (y j) := congrArg (fun u => u.2.val) hij
    rw [← he] at he'
    have hp := hf.pow_eq_pow_iff.mpr ⟨y i,mem_support.mp (ht (hy _)),he'⟩
    have hm := (pow_eq_pow_iff_modEq.mp hp)
    rw [hf.orderOf] at hm
    exact Fin.ext (hm.eq_of_lt_of_lt i.isLt j.isLt)
  have hl := Fintype.card_le_of_injective F hi
  rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at hl
  exact hc.not_ge hl

theorem three_cycle (hg : g ∈ G) (hh : h ∈ G) (ha : g a ≠ a) (hb : h a ≠ a)
    (hi : ∀ i, g i ≠ i → h i ≠ i → i = a) :
    ∃ k ∈ G, IsThreeCycle k := by
  have ga : h (g a) = g a := by
    by_contra h'
    exact ha (hi _ (fun e => ha (g.injective e)) h')
  have ha' : g (h a) = h a := by
    by_contra h'
    exact hb (hi _ h' (fun e => hb (h.injective e)))
  have hab : g a ≠ h a := by intro he;rw [he] at ga;exact hb (h.injective ga)
  let k := (h*g)⁻¹*(g*h)
  refine ⟨k,G.mul_mem (G.inv_mem (G.mul_mem hh hg)) (G.mul_mem hg hh),?_⟩
  have hm (i : A) : i ∈ k.support ↔ g (h i) ≠ h (g i) := by
    rw [mem_support,show k = _ from rfl,mul_apply,Ne,inv_eq_iff_eq]
    rfl
  let b := g⁻¹ a
  let c := h⁻¹ a
  have hba : b ≠ a := fun he => ha ((congrArg g he.symm).trans (by simp [b]))
  have hca : c ≠ a := fun he => hb ((congrArg h he.symm).trans (by simp [c]))
  have hgb : g b = a := by simp [b]
  have hhc : h c = a := by simp [c]
  have hhb : h b = b := by
    by_contra h'
    exact hba (hi _ (hgb ▸ hba.symm) h')
  have hgc : g c = c := by
    by_contra h'
    exact hca (hi _ h' (hhc ▸ hca.symm))
  have hbc : b ≠ c := by intro he;rw [he,hgc] at hgb;contradiction
  have heq : k.support = {a,b,c} := by
    ext i
    rw [hm,mem_insert,mem_insert,mem_singleton]
    constructor
    · intro he
      by_cases gi : g i = i
      · rw [gi] at he
        have hne : h i ≠ i := fun e => he (by rw [e,gi])
        have ht := hi (h i) he (fun e => hne (h.injective e))
        exact Or.inr (Or.inr (h.injective (ht.trans hhc.symm)))
      by_cases hj : h i = i
      · rw [hj] at he
        have ht := hi (g i) (fun e => gi (g.injective e)) (Ne.symm he)
        exact Or.inr (Or.inl (g.injective (ht.trans hgb.symm)))
      exact Or.inl (hi i gi hj)
    rintro (rfl|rfl|rfl)
    · rw [ha',ga];exact hab.symm
    · rw [hhb,hgb];exact hb.symm
    · rw [hgc,hhc];exact ha
  rw [← card_support_eq_three_iff,heq]
  simp [hba.symm,hca.symm,hbc]

theorem small (hpr : IsPreprimitive G A) (hf : f ∈ G) (hcy : f.IsCycle)
    (hl : f.support.card + 1 = Fintype.card A) (hg : g ∈ G) (hne : g ≠ 1)
    (hs : (g.support.card - 1) * (g.support.card - 1) < f.support.card) :
    alternatingGroup A ≤ G := by
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_support_of_ne_one hne))
  obtain ⟨b,hb⟩ := card_eq_one.mp (show f.supportᶜ.card = 1 by rw [card_compl];omega)
  have hb' : f b = b := notMem_support.mp (mem_compl.mp (by rw [hb];simp))
  obtain ⟨s,he⟩ := exists_smul_eq G a b
  have hsa : s.val a = b := he
  let T := (g.support.erase a).image s.val
  have ht : T ⊆ f.support := by
    intro i hi
    by_contra h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hm := mem_compl.mpr h
    rw [hb,mem_singleton,← hsa] at hm
    exact (mem_erase.mp hj).1 (s.val.injective hm)
  have hc : T.card = g.support.card - 1 :=
    (card_image_of_injective _ s.val.injective).trans (card_erase_of_mem ha)
  obtain ⟨k,hk⟩ := separate hcy T ht (by rwa [hc])
  let q := s.val⁻¹ * f^k * s.val
  have hq : q ∈ G := G.mul_mem (G.mul_mem (G.inv_mem s.prop) (G.pow_mem hf k)) s.prop
  have hqa : q a = a := by
    simp only [q,mul_apply,hsa,pow_apply_eq_self_of_apply_eq_self hb']
    rw [← hsa];exact s.val.symm_apply_apply a
  have hu := G.mul_mem (G.mul_mem hq hg) (G.inv_mem hq)
  have hmov (i : A) : (q*g*q⁻¹) i ≠ i ↔ g (q⁻¹ i) ≠ q⁻¹ i := by
    rw [mul_apply,mul_apply,Ne,eq_inv_iff_eq.symm]
  have ha' := mem_support.mp ha
  obtain ⟨v,hv,h3⟩ := three_cycle hg hu ha' ((hmov a).mpr (by rwa [inv_eq_iff_eq.mpr hqa.symm]))
    (by
      intro i hi hi'
      by_contra hia
      have hxi : q⁻¹ i ≠ a := fun h => hia ((inv_eq_iff_eq.mp h).trans hqa)
      have hmem : s.val (q⁻¹ i) ∈ T :=
        mem_image_of_mem _ (mem_erase.mpr ⟨hxi,mem_support.mpr ((hmov i).mp hi')⟩)
      apply hk _ hmem
      have heq : (f^k) (s.val (q⁻¹ i)) = s.val i := by
        have hiq := q.apply_symm_apply i
        change s.val⁻¹ ((f^k) (s.val (q⁻¹ i))) = i at hiq
        exact inv_eq_iff_eq.mp hiq
      rw [heq]
      exact mem_image_of_mem _ (mem_erase.mpr ⟨hia,mem_support.mpr hi⟩))
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hpr h3 hv
end SunPair

/- Orbits of the squaring map on roots of unity of order a power of three. -/
namespace SunPair
open Equiv Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {t a : ℕ}

lemma period (a : ℕ) {z : F} (hz : z^(3^(a+1)) = 1) :
    z^(2^(2*3^a)) = z := by
  have he : (2:ℕ)^(2*3^a) ≡ 1 [MOD 3^(a+1)] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      ← two_order a,pow_orderOf_eq_one]
  exact (pow_eq_pow_of_modEq he hz).trans (pow_one z)

lemma distinct {z : F} (hz : IsPrimitiveRoot z (3^(a+1)))
    {i j : ℕ} (hi : i < 2*3^a) (hj : j < 2*3^a) (h : z^(2^i) = z^(2^j)) : i = j := by
  have hz' := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,by positivity,hz.pow_eq_one⟩
  rw [hz'.pow_eq_pow_iff_modEq,← hz.eq_orderOf,← ZMod.natCast_eq_natCast_iff,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at h
  have h2 : IsOfFinOrder (2:ZMod (3^(a+1))) := orderOf_pos_iff.mp (by rw [two_order];positivity)
  rw [h2.pow_eq_pow_iff_modEq,two_order] at h
  exact h.eq_of_lt_of_lt hi hj

lemma cover {z y : F} (hz : IsPrimitiveRoot z (3^(a+1))) (hy : IsPrimitiveRoot y (3^(a+1))) :
    ∃ k < 2*3^a, y = z^(2^k) := by
  let T := range (2*3^a)
  let f (i : ℕ) := z^(2^i)
  have hs : T.image f ⊆ primitiveRoots (3^(a+1)) F := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (mem_primitiveRoots (by positivity)).mpr (hz.pow_of_coprime _
      (((by decide : Nat.Coprime 2 3).pow_right _).pow_left _))
  have he := eq_of_subset_of_card_le hs (by
    rw [hz.card_primitiveRoots,Nat.totient_prime_pow_succ Nat.prime_three,card_image_of_injOn]
    · simp [T,mul_comm]
    intro i hi j hj
    exact distinct hz (mem_range.mp hi) (mem_range.mp hj))
  have hmem := (mem_primitiveRoots (by positivity)).mpr hy
  rw [← he] at hmem
  obtain ⟨k,hk,he⟩ := mem_image.mp hmem
  exact ⟨k,mem_range.mp hk,he.symm⟩

lemma top {z : F} (h : z^(3^(a+1)) = 1) (hn : z^(3^a) ≠ 1) :
    IsPrimitiveRoot z (3^(a+1)) := by
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h)
  have hh : i = a+1 := by
    by_contra h'
    exact hn (orderOf_dvd_iff_pow_eq_one.mp (he ▸ pow_dvd_pow _ (by omega : i ≤ a)))
  rw [hh] at he
  exact he ▸ IsPrimitiveRoot.orderOf z

variable {A : Type} [Fintype A] [DecidableEq A] {r : A → F} {f : Perm A}
lemma primitive_point (ht : t = 3^a) (hp : (∀ a, (univ.filter fun c => r c = r a).card = 2)) (hn : 6*t < Fintype.card A) :
    ∃ i, r i ^ (3*t) ≠ 1 := by
  by_contra! h
  let S := univ.image r
  have hsub : S ⊆ nthRootsFinset (3*t) (1:F) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (mem_nthRootsFinset (ht ▸ by positivity) _).mpr (h i)
  have hc : S.card ≤ 3*t :=
    (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _))
  let U (z : F) := univ.filter fun i => r i = z
  have hh : (univ : Finset A) ⊆ S.biUnion U := by
    intro i hi
    exact mem_biUnion.mpr ⟨r i,mem_image_of_mem _ hi,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hl := (card_le_card hh).trans (card_biUnion_le_card_mul _ _ 2 (by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (hp i).le))
  rw [card_univ] at hl
  omega
end SunPair

/- A group criterion for a doubled set of nonidentity roots of unity. -/
namespace SunPair
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A F : Type} [Fintype A] [DecidableEq A] [Field F] [CharP F 2]
    {r : A → F} {G : Subgroup (Perm A)} {f g : Perm A} {a t : ℕ}

theorem alternating (ht : t = 3^a) (hp : (∀ a, (univ.filter fun c => r c = r a).card = 2)) (hn : Fintype.card A + 2 = 18*t)
    (hl : 3 ≤ t) (hr : ∀ i, r i ^ (9*t) = 1)
    (hf : f ∈ G) (hf' : ∀ i, r (f i) = (r i)^2)
    (hd : ∀ i j, r i ≠ r j → ∃ q ∈ G, (∀ a, r (q a) = r a) ∧ q i = i ∧ q j ≠ j)
    (hpr : IsPreprimitive G A) (hg : g ∈ G) (hcy : g.IsCycle)
    (hcard : g.support.card + 1 = Fintype.card A) : alternatingGroup A ≤ G := by
  obtain ⟨b,hb⟩ := primitive_point ht hp (by omega)
  have h1 : 3*t = 3^(a+1) := by rw [pow_succ',ht]
  have h2 : 9*t = 3^(a+1+1) := by rw [pow_succ',← h1];ring
  have h3 : 6*t = 2*3^(a+1) := by rw [← h1];ring
  rw [h1] at hb
  simp only [h2] at hr
  have hz := top (hr b) hb
  have hrot : (∀ a c, r (f a) = r (f c) ↔ r a = r c) := by
    intro i j
    rw [hf',hf']
    exact (frobenius_inj F 2).eq_iff
  have hit (k : ℕ) (i : A) : r ((f^k) i) = (r i)^(2^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_apply,hf',ih,← pow_mul,pow_succ]
  have hc : r ((f^(6*t)) b) = r b := by rw [hit,h3];exact period _ (hr b)
  have hne : r b ≠ r ((f^(2*t)) b) := by
    rw [hit]
    intro h
    have he : (r b)^(2^0) = (r b)^(2^(2*t)) := by simpa using h
    have := distinct hz (by omega : 0 < 2*3^(a+1)) (by omega : 2*t < 2*3^(a+1)) he
    omega
  have hcov (i : A) : r ((f^(2*t)) i) = r i ∨ ∃ k < 6*t, r i = r ((f^k) b) := by
    by_cases hi : r i ^ (3^(a+1)) = 1
    · left
      rw [hit,ht]
      exact period a hi
    obtain ⟨k,hk,he⟩ := cover hz (top (hr i) hi)
    exact Or.inr ⟨k,h3 ▸ hk,he.trans (hit k b).symm⟩
  obtain ⟨q,hq,hq',hx,hy⟩ := hd _ _ hne
  obtain ⟨u,hu,hu',hu8⟩ := four_pairs ht hp hf hrot hc hcov hq hq' hx hy
  apply small hpr hg hcy hcard hu hu'
  have hle : u.support.card-1 ≤ 7 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul hle hle) (by omega)
end SunPair

/- Fibers for a simple divisor two of the second neighbor. -/
namespace SunPair
open SunResidue SunNewton SunTower SunSimple NumberField Polynomial Finset MulAction
open scoped Classical
variable {A F : Type} [Fintype A] [Field F]

lemma cluster [DecidableEq F] {p m d : ℕ} (hp : 2 ≤ p) (hm : (m : F) ≠ 0)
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

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {m n : ℕ}

set_option maxHeartbeats 1100000 in
theorem paired [Fact (Nat.Prime 2)] (hm : ¬ 2 ∣ m) (hN : n+2 = 2*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hu : ∀ i, x i ≠ 1) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {((2:ℕ):ℤ)})] :
    let r (i : A) := Ideal.Quotient.mk Q (x i)
    let G := (toPermHom Gal(L/ℚ) A).range
    (∀ a, (univ.filter fun c => r c = r a).card = 2) ∧ (∀ i, r i ^ m = 1) ∧
      ∀ i j, r i ≠ r j → ∃ q ∈ G, (∀ a, r (q a) = r a) ∧ q i = i ∧ q j ≠ j := by
  intro r G
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let I := Q.inertia Gal(L/ℚ)
  have hpf : ((2:ℕ) : K) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := 2) Q).mpr (dvd_refl _))
  have hmf : (m : K) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (mt (under_nat (p := 2) Q).mp hm)
  let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr hpf
  obtain ⟨d,hfac⟩ := mod_factor f hpf (Or.inr hN) hc x hx hu hr
  have hr' (i : A) : r i^m = 1 := by
    have heq : r i^(n+2) = 1 := by
      have h := congrArg f (hr i)
      have h0 : (((n+1 : ℕ) : K)+1) = 0 := by
        rw [← Nat.cast_succ,show (n+1).succ = n+2 from rfl,hN,Nat.cast_mul,hpf,zero_mul]
      rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,h0,zero_mul] at h
      change f (x i) ^ (n+2) = _
      linear_combination h - h0
    have hz : (r i^m-1)^2 = 0 := by
      rw [sub_pow_char,one_pow,← pow_mul,mul_comm m 2,← hN,heq,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  have hne (i : A) : r i ≠ 0 := by
    intro h
    have h' := hr' i
    rw [h,zero_pow (show m ≠ 0 by rintro rfl;simp at hm)] at h'
    exact zero_ne_one h'
  have hnr (i : A) : r i ≠ 1 := by
    intro h
    have h1 := cluster le_rfl hmf r hfac 1 one_ne_zero (one_pow _)
    have h2 := card_pos.mpr (show (univ.filter fun j => r j = 1).Nonempty from
      ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    rw [h1,if_pos rfl] at h2
    omega
  have hp : (∀ a, (univ.filter fun c => r c = r a).card = 2) := fun i => (cluster le_rfl hmf r hfac _ (hne i) (hr' i)).trans (if_neg (hnr i))
  have hinv (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  have hx0 (i : A) : x i ∉ Q := mt Ideal.Quotient.eq_zero_iff_mem.mpr (hne i)
  have hx1 (i : A) : 1-x i ∉ Q := mt Ideal.Quotient.eq.mpr
    (show Ideal.Quotient.mk Q 1 ≠ Ideal.Quotient.mk Q (x i) by rw [map_one];exact (hnr i).symm)
  refine ⟨hp,hr',fun i j hij => ?_⟩
  have hs : (orbit I i).ncard = 2 := by
    have hsub : (orbit I i).toFinset ⊆ univ.filter fun k => r k = r i := by
      intro k hk
      obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk
      exact mem_filter.mpr ⟨mem_univ _,hinv σ i⟩
    have hle := card_le_card hsub
    rw [hp i,← Set.ncard_eq_toFinset_card'] at hle
    by_contra h
    have hss := Set.ncard_le_one_iff_subsingleton.mp (show (orbit I i).ncard ≤ 1 by omega)
    have hfix (σ : I) : σ.val • x i = x i := by
      rw [← he]
      exact congrArg x (hss (mem_orbit i σ) (mem_orbit_self _))
    obtain ⟨w,hw,he',hd⟩ := uniform hm (Or.inr hN) (hr i) (hx0 i) (hx1 i)
    have hl := fixed_dvd 2 Q (fun σ => by rw [smul_sub,smul_one,smul_pow',hfix σ]) hd
    have := Nat.le_of_dvd hw hl
    omega
  by_contra! hh
  have he' := twins hm (Or.inr hN) x (fun σ i => he σ.val i) hr i j
    (hx0 i) (hx1 i) (hx0 j) (hx1 j) hs (fun σ hσ =>
      hh _ ⟨σ.val,rfl⟩ (hinv σ) hσ)
  exact hij (Ideal.Quotient.eq.mpr he')
end SunPair

/- Sun's modular conjecture for the case of a simple factor two in n+2. -/
namespace SunPair
open Polynomial NumberField MulAction OeisA217785
open scoped Classical
variable {n a t : ℕ}

set_option maxHeartbeats 1200000 in
theorem cycle (ht : t = 3^a) (hl : 3 ≤ t) (hm : n+2 = 18*t)
    (hN : (n+1).Prime) (h : (¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)))
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ)))
    (hprim : let f := (polyS n).map (Int.castRingHom ℚ)
              let A := f.rootSet f.SplittingField
              IsPreprimitive (toPermHom f.Gal A).range A) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  let G := (toPermHom f.Gal A).range
  let L := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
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
  have h2 : ¬ 2 ∣ 9*t := by
    have ho : Odd (9*t) := (by decide : Odd 9).mul (by rw [ht];exact (by decide : Odd 3).pow)
    exact ho.not_two_dvd_nat
  have heq : n+2 = 2*(9*t) := by omega
  obtain ⟨hp,hu',hd⟩ := paired h2 heq hc x hx he hr hu Q
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field _
  let r (i : A) := Ideal.Quotient.mk Q (x i)
  let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk Q)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((SunNewton.under_nat (p := 2) Q).mpr (dvd_refl _)))
  obtain ⟨σ,hσ⟩ := SunFrobBlocks.lift_frob (p := 2) Q
  have hr' (i : A) : r (σ • i) = (r i)^2 := by unfold r;rw [he];exact hσ _
  obtain ⟨g,hg,hcy,hcard⟩ := SunNewton.neighbor_cycle (n := n) hN (by omega) (Or.inl (dvd_refl _))
  have halt := alternating (G := G) (r := r) ht hp (by omega) hl hu' (f := toPermHom f.Gal A σ)
    ⟨σ,rfl⟩ hr' hd hprim hg hcy (by omega)
  have hsign := SunBasic.sign_obstruction
    (by omega : 1 ≤ n) (even_iff_two_dvd.mpr (by omega)) h
  obtain ⟨g,hg,hcy⟩ := SunCycles.full_cycle halt (by omega) (fun _ => hsign)
  exact SunCycles.lift_cycle hg hcy

theorem smooth (_hn : 1 ≤ n) (h4 : 4 ∣ n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n+2 → p = 2 ∨ p = 3) :
    ∃ b : ℕ, n+2 = 2*3^b := by
  obtain ⟨m,hm⟩ := (show 2 ∣ n+2 by omega)
  have he : m = 3^m.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp hd
    have hh := hs p hp (by rw [hm];exact dvd_mul_of_dvd_right hd _)
    rcases hh with rfl | rfl
    · omega
    rfl
  exact ⟨_,hm.trans (congrArg (2*·) he)⟩

end SunPair

namespace SunWild
open SunTower SunNewton NumberField Polynomial Finset
open scoped Classical Pointwise
variable {R A : Type} [CommRing R] [IsDomain R] [Fintype A] {n : ℕ}

omit [IsDomain R] [Fintype A] in
lemma diff_ne (x : A → R) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (i : A) (k : Option A) : (fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k)) k ≠ 0 := by
  cases k with
  | none => exact sub_ne_zero.mpr (hu i)
  | some k =>
    by_cases h : k = i
    · simpa [Option.elim,h] using sub_ne_zero.mpr (hu i)
    · simpa [Option.elim,h] using sub_ne_zero.mpr (hx.ne (Ne.symm h))

omit [IsDomain R] in
lemma augmented (x : A → R) (i : A) {M : Type} [CommMonoid M] (g : R → M) :
    (∏ k, g ((fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k)) k)) = g (x i-1)^2 * ∏ k ∈ univ.erase i, g (x i-x k) := by
  rw [Fintype.prod_option,← mul_prod_erase _ _ (mem_univ i),pow_two,← mul_assoc]
  simp only [Option.elim,if_true]
  congr 1
  exact prod_congr rfl (fun k hk => by rw [if_neg (mem_erase.mp hk).1])

lemma centered (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) (i : A)
    (k : ℕ) (hk : 1 ≤ k) :
    (∏ j, (X + C ((fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k)) j))).coeff k =
      x i ^ (n+2-(k+1)) * ((n+2).choose (k+1) : R) := by
  have h := congrArg (fun f : R[X] => f.comp (X + C (x i))) (SunResidue.sparse_factor hc x hx hu hr)
  simp only [mul_comp,Polynomial.prod_comp,sub_comp,X_comp,C_comp,one_comp,pow_comp,add_comp] at h
  simp only [← add_sub_assoc] at h
  rw [← mul_prod_erase _ _ (mem_univ i),add_sub_cancel_right] at h
  rw [← coeff_mul_X,augmented x i (fun r => X+C r)]
  simp only [map_sub,map_one,← add_sub_assoc]
  rw [show (X + C (x i) - 1)^2 * (∏ j ∈ univ.erase i, (X + C (x i) - C (x j))) * X =
      X * (∏ j ∈ univ.erase i, (X + C (x i) - C (x j))) * (X + C (x i) - 1)^2 by ring,
      h,coeff_sub,coeff_add,coeff_X_add_C_pow,coeff_C,if_neg (by omega),coeff_C_mul,
      coeff_add,coeff_X,coeff_C]
  simp [show k ≠ 0 by omega]
end SunWild

/- Both supporting lines at every binary vertex, starting with degree two. -/
namespace SunWild
open SunNewton Finset
variable {a l i M k u e : ℕ}

lemma convex (hl : l < a) (hi : i ≤ a)
    (hu : 2^l ≤ u) (hu' : u ≤ 2^(l+1)) :
    (a-(l+1))*u + 2^(l+1) ≤ (a-i)*u + 2^i ∧
      (u < 2^(l+1) → l+1 < i → (a-(l+1))*u + 2^(l+1) < (a-i)*u + 2^i) := by
  rcases le_or_gt i (l+1) with h|h
  · refine ⟨?_,by omega⟩
    suffices ∀ j, i ≤ j → j ≤ l+1 → (a-j)*u + 2^j ≤ (a-i)*u + 2^i from this _ h le_rfl
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ l)).trans hu
      specialize ih (by omega)
      rw [show a-j = a-(j+1)+1 by omega,add_mul,one_mul] at ih
      rw [pow_succ]
      omega
  have step (j : ℕ) (hj : l+1 ≤ j) (ha : j+1 ≤ a) :
      (a-j)*u + 2^j ≤ (a-(j+1))*u + 2^(j+1) ∧
      (u < 2^(l+1) → (a-j)*u + 2^j < (a-(j+1))*u + 2^(j+1)) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    rw [show a-j = a-(j+1)+1 by omega,add_mul,one_mul,pow_succ 2 j]
    omega
  have hh : l+1 ≤ i := h.le
  clear h
  induction i,hh using Nat.le_induction with
  | base => exact ⟨le_rfl,by omega⟩
  | succ i h ih =>
    have hle := (ih (by omega)).1
    exact ⟨hle.trans (step i h hi).1,fun h' _ => hle.trans_lt ((step i h hi).2 h')⟩

lemma vertex (ha : (M*(M-1)).factorization 2 = a) (hl : l < a)
    (hk : k+1 ≤ M) (hu : 2^l ≤ u) (hu' : u ≤ 2^(l+1)) (he : 0 < e)
    {v : ℕ} (hv : (k = 0 → a*e ≤ v) ∧
      (0 < k → (M.choose (k+1)).factorization 2 * e ≤ v)) :
    u*((a-(l+1))*e)+(2^(l+1)-1)*e ≤ u*v+k*e ∧
    (u < 2^(l+1) → 2^(l+1)-1 < k → u*((a-(l+1))*e)+(2^(l+1)-1)*e < u*v+k*e) := by
  obtain ⟨i,hi,hk',hv'⟩ : ∃ i ≤ a, 2^i ≤ k+1 ∧ (a-i)*e ≤ v := by
    by_cases h : k = 0
    · exact ⟨0,by omega,by simp,hv.1 h⟩
    obtain ⟨i,hi,hk',hv'⟩ := dominates Nat.prime_two (by omega : 2 ≤ k+1) hk
    rw [ha] at hi hv'
    refine ⟨i,hi,?_,(Nat.mul_le_mul_right _ hv').trans (hv.2 (by omega))⟩
    split at hk'
    · subst i; simp
    · exact hk'
  have hpos : 0 < 2^(l+1) := by positivity
  have h1 : u*((a-(l+1))*e)+(2^(l+1)-1)*e + e = ((a-(l+1))*u+2^(l+1))*e := by
    rw [add_assoc,← Nat.succ_mul,show Nat.succ (2^(l+1)-1) = 2^(l+1) by omega];ring
  have h2 : (a-i)*u*e ≤ u*v := by rw [mul_right_comm,mul_comm];exact Nat.mul_le_mul_left _ hv'
  have hh := convex hl hi hu hu'
  have h3 := Nat.mul_le_mul_right e hh.1
  rw [add_mul ((a-i)*u)] at h3
  have h4 := Nat.mul_le_mul_right e hk'
  rw [add_mul,one_mul] at h4
  constructor
  · omega
  intro h hlt
  rcases hk'.eq_or_lt with hh'|hh'
  · have hlt' : l+1 < i := lt_of_not_ge fun hn => by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      omega
    have h5 := Nat.mul_lt_mul_of_pos_right (hh.2 h hlt') he
    rw [add_mul ((a-i)*u)] at h5
    omega
  have h5 := Nat.mul_lt_mul_of_pos_right hh' he
  rw [add_mul,one_mul] at h5
  omega
end SunWild

/- The two slopes bound the gap at the edge of a ball. -/
namespace SunWild
open SunTower SunNewton NumberField Polynomial Finset
open scoped Classical Pointwise
variable {R A : Type} [CommRing R] [IsDedekindDomain R] [Fintype A]
    {Q : Ideal R} [Q.IsMaximal] {a l M e : ℕ}

set_option maxHeartbeats 700000 in
lemma closest (h0 : Q ≠ ⊥) (he : 0 < e) (hc : Fintype.card A + 1 = M)
    (ha : (M*(M-1)).factorization 2 = a) (hl : l < a)
    (x : A → R) (w : A → ℕ) (hw : ∀ i, ((x i) ∈ Q^(w i) ∧ (x i) ∉ Q^((w i)+1)))
    (hlo : ∀ k ≤ Fintype.card A, ∀ v, (((∏ i, (X+C (x i))).coeff k) ∈ Q^v ∧ ((∏ i, (X+C (x i))).coeff k) ∉ Q^(v+1)) →
      (k = 0 → a*e ≤ v) ∧ (0 < k → (M.choose (k+1)).factorization 2*e ≤ v))
    (hv : (((∏ i, (X+C (x i))).coeff (2^(l+1)-1)) ∈ Q^((a-(l+1))*e) ∧ ((∏ i, (X+C (x i))).coeff (2^(l+1)-1)) ∉ Q^(((a-(l+1))*e)+1)))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ 2^l*w i < e) :
    Fintype.card A - s.card + 1 = 2^(l+1) ∧
    (∑ i ∈ s, w i) = (a-(l+1))*e ∧ (∀ i ∈ s, 2^(l+1)*w i ≤ e) := by
  have hM : 2 ≤ M := by
    by_contra! hh
    rw [show M = 1 by omega] at ha
    simp at ha
    omega
  have ht : 2^(l+1) ≤ M := by
    simpa only [if_neg (Nat.succ_ne_zero l)] using
      (node_le Nat.prime_two hM (by rw [ha];omega : l+1 ≤ _))
  have hv' := threshold_exact h0 x w hw s hs
  have ht' := threshold_bound h0 x w hw s hs (by omega : 2^(l+1)-1 ≤ Fintype.card A) hv
  have hu : 2^l < 2^(l+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc' := vertex ha hl (by omega : Fintype.card A - s.card + 1 ≤ M) le_rfl hu.le he
    (hlo _ (Nat.sub_le _ _) _ hv')
  have hcard : Fintype.card A - s.card = 2^(l+1)-1 := by
    rcases lt_trichotomy (Fintype.card A - s.card) (2^(l+1)-1) with h|h|h
    · exact (hc'.1.not_gt (ht'.2 h)).elim
    · exact h
    · exact (ht'.1.not_gt (hc'.2 hu h)).elim
  rw [hcard] at hv'
  have heq := (exact_unique hv') hv
  refine ⟨by omega,heq,?_⟩
  let t := univ.filter (fun i => 2^(l+1)*w i < e)
  have htf (i : A) : i ∈ t ↔ 2^(l+1)*w i < e := by simp [t]
  have hv'' := threshold_exact h0 x w hw t htf
  have hle := (vertex ha hl (by omega : Fintype.card A - t.card + 1 ≤ M) hu.le le_rfl he
    (hlo _ (Nat.sub_le _ _) _ hv'')).1
  rw [← heq,← hcard,scaled_cost,scaled_cost] at hle
  intro i hi
  by_contra! h
  apply hle.not_gt
  apply sum_lt_sum
  · intro k _
    split_ifs with hh hh' hh'
    · exact le_rfl
    · exact ((htf _).mp hh).le
    · exact le_of_not_gt (mt (htf _).mpr hh)
    · exact le_rfl
  · exact ⟨i,mem_univ i,by rw [if_pos hi,if_neg (mt (htf i).mp (by omega))];exact h⟩
end SunWild

/- The nonconstant Taylor coefficients are binomial up to units.
The constant term after removing X has order ae+w. -/
namespace SunQuart
open SunWild
open SunTower SunNewton NumberField Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    {n a w l e : ℕ}

lemma coeff_orders (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = a)
    (he : Q.ramificationIdx ℤ = e) (i : A) (hi : ((1-x i) ∈ Q^w ∧ (1-x i) ∉ Q^(w+1))) (hxi : x i ∉ Q) :
    let F := ∏ j, (X+C ((fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k)) j))
    ((∏ j, (fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k)) j) ∈ Q^(a*e+w) ∧ (∏ j, (fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k)) j) ∉ Q^((a*e+w)+1)) ∧
      ∀ k, 0 < k → k ≤ n+1 → ((F.coeff k) ∈ Q^(((n+2).choose (k+1)).factorization 2*e) ∧ (F.coeff k) ∉ Q^((((n+2).choose (k+1)).factorization 2*e)+1)) := by
  intro F
  have h0 := over_ne 2 Q
  constructor
  · have hn := nat_exact (p := 2) Q (by positivity : (n+2)*(n+1) ≠ 0)
    rw [show n+2-1 = n+1 by omega] at ha
    rw [ha,he,← identity hc x hx hu hr i] at hn
    have hh := (exact_mul hn) (flip hi) h0
    rw [show x i*(x i-1)*(∏ j ∈ univ.erase i, (x i-x j))*(x i-1) =
        x i * ∏ j, (fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k)) j by
      rw [augmented x i (fun r => r)]
      ring] at hh
    exact ((exact_div hh) (unit hxi) h0).2
  · intro k hk hk'
    have hh := (exact_mul ((exact_pow (unit hxi)) h0 (n+2-(k+1))))
      (nat_exact (p := 2) Q (Nat.choose_pos (by omega : k+1 ≤ n+2)).ne') h0
    rw [he,mul_zero,zero_add,← centered hc x hx hu hr i k hk] at hh
    exact hh

set_option maxHeartbeats 650000 in
lemma ball_stats (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = a) (hl : l < a)
    (he : Q.ramificationIdx ℤ = e) (i : A) (hi : ((1-x i) ∈ Q^w ∧ (1-x i) ∉ Q^(w+1))) (hxi : x i ∉ Q)
    (s : Finset (Option A)) (hs : ∀ k, k ∈ s ↔ 2^l*(multiplicity Q (Ideal.span {((fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k)) k)})) < e) :
    sᶜ.card+1 = 2^(l+1) ∧
    ((∏ k ∈ sᶜ, (fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k)) k) ∈ Q^((l+1)*e+w) ∧ (∏ k ∈ sᶜ, (fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k)) k) ∉ Q^(((l+1)*e+w)+1)) ∧
    ∀ k ∈ s, 2^(l+1)*(multiplicity Q (Ideal.span {((fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k)) k)})) ≤ e := by
  obtain ⟨ht,hk⟩ := coeff_orders hc x hx hu hr ha he i hi hxi
  have hw' (k : Option A) := exact_ord Q (diff_ne x hx hu i k)
  have he' : 0 < e := he ▸ (exact_pos (ram_exact (p := 2) Q)).mpr ((under_nat (p := 2) Q).mpr (dvd_refl _))
  have hp := Nat.prime_two
  have hnode : (if l+1 = 0 then 2 else 2^(l+1)) = 2^(l+1) := by simp
  have hbound := node_le hp (by omega : 2 ≤ n+2) (by rw [ha];omega : l+1 ≤ _)
  have hv := SunBinary.node_eq hp (by omega : 2 ≤ n+2) (Nat.succ_pos l)
    (by rw [ha];omega)
  rw [ha,hnode] at hv
  rw [hnode] at hbound
  have hpos : 1 < 2^(l+1) := one_lt_pow₀ (by decide) (by omega)
  have hm := hk (2^(l+1)-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel hpos.le,show ((n+2).choose (2^(l+1))).factorization 2 = a-(l+1) by omega] at hm
  have hc' : Fintype.card (Option A) = n+1 := by simp [hc]
  have h0 := over_ne 2 Q
  obtain ⟨hc'',hv',hout⟩ := closest h0 he' (by rw [hc'] : Fintype.card (Option A)+1 = n+2)
    ha hl ((fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k))) (fun k => (multiplicity Q (Ideal.span {((fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k)) k)}))) hw' (by
      intro k hnk v hv
      constructor
      · rintro rfl
        rw [coeff_zero_eq_eval_zero,eval_prod] at hv
        simp only [eval_add,eval_X,eval_C,zero_add] at hv
        rw [(exact_unique hv) ht]
        omega
      · intro hk'
        exact ((exact_unique hv) (hk k hk' (by omega))).symm.le) hm s hs
  rw [← card_compl] at hc''
  refine ⟨hc'',?_,hout⟩
  have hprod := exact_prod h0 ((fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k))) _ hw' s
  rw [hv'] at hprod
  rw [← prod_mul_prod_compl s] at ht
  have hh := ((exact_div ht) hprod h0).2
  rw [show a*e+w-(a-(l+1))*e = (l+1)*e+w by
    have h := congrArg (· * e) (Nat.sub_add_cancel hl : a-(l+1)+(l+1) = a)
    rw [add_mul] at h
    omega] at hh
  exact hh
end SunQuart

/- Transfer the distance calculation from the augmented roots to the simple roots. -/
namespace SunQuart
open SunWild
open SunTower SunNewton NumberField Polynomial Finset MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    {n a w l e : ℕ}

set_option maxHeartbeats 650000 in
lemma ball (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = a) (hl : l < a)
    (he : Q.ramificationIdx ℤ = e) (i : A) (hi : ((1-x i) ∈ Q^w ∧ (1-x i) ∉ Q^(w+1)))
    (hxi : x i ∉ Q) (hlt : 2^l*w < e) :
    ∃ B : Finset A, i ∈ B ∧ B.card = 2^(l+1) ∧
      ((∏ k ∈ B.erase i, (x i-x k)) ∈ Q^((l+1)*e+w) ∧ (∏ k ∈ B.erase i, (x i-x k)) ∉ Q^(((l+1)*e+w)+1)) ∧
      (∀ k, k ∈ B ↔ k = i ∨ e ≤ 2^l*(multiplicity Q (Ideal.span {(x i-x k)}))) ∧
      (∀ k ∉ B, 2^(l+1)*(multiplicity Q (Ideal.span {(x i-x k)})) ≤ e) ∧
      ∀ k ∈ B, (multiplicity Q (Ideal.span {(1-x k)})) = w := by
  let s := univ.filter fun k => 2^l*(multiplicity Q (Ideal.span {((fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k)) k)})) < e
  have hs (k : Option A) : k ∈ s ↔ 2^l*(multiplicity Q (Ideal.span {((fun u => Option.elim u (x i-1) (fun k => if k = i then x i-1 else x i-x k)) k)})) < e := by simp [s]
  obtain ⟨hcard,ht,hout⟩ := ball_stats hc x hx hu hr ha hl he i hi hxi s hs
  let B := univ.filter fun k => k = i ∨ e ≤ 2^l*(multiplicity Q (Ideal.span {(x i-x k)}))
  have hB (k : A) : k ∈ B ↔ k = i ∨ e ≤ 2^l*(multiplicity Q (Ideal.span {(x i-x k)})) := by simp [B]
  have hBi := (hB i).mpr (Or.inl rfl)
  have heq : sᶜ = (B.erase i).image some := by
    ext k
    cases k with
    | none => simp [hs,Option.elim,(exact_eq (flip hi)),hlt]
    | some k =>
      by_cases h : k = i
      · subst k; simp [hs,Option.elim,(exact_eq (flip hi)),hlt]
      · simp [hs,hB,Option.elim,h]
  rw [heq,card_image_of_injective _ (Option.some_injective A),card_erase_add_one hBi] at hcard
  rw [heq,prod_image (Option.some_injective A).injOn] at ht
  refine ⟨B,hBi,hcard,?_,hB,?_,?_⟩
  · have hd : (∏ j ∈ B.erase i, Option.elim (some j) (x i-1)
          (fun k => if k = i then x i-1 else x i-x k)) = ∏ j ∈ B.erase i, (x i-x j) := by
      apply prod_congr rfl
      intro k hk
      simp [Option.elim,(mem_erase.mp hk).1]
    rw [hd] at ht
    exact ht
  · intro k hk
    have hne : k ≠ i := fun h => hk (h.symm ▸ hBi)
    have hm : some k ∈ s := by
      rw [hs]
      simpa [Option.elim,hne] using lt_of_not_ge (fun h => hk ((hB k).mpr (Or.inr h)))
    simpa [Option.elim,hne] using hout (some k) hm
  · intro k hk
    rcases (hB k).mp hk with rfl|hk
    · exact (exact_eq hi)
    by_cases h : k = i
    · rw [h];exact (exact_eq hi)
    have hlt' : w < (multiplicity Q (Ideal.span {(x i-x k)})) := by
      exact lt_of_not_ge fun h => hlt.not_ge (hk.trans (Nat.mul_le_mul_left _ h))
    have hd := exact_ord Q (sub_ne_zero.mpr (hx.ne (Ne.symm h)))
    have h1 := (exact_add_hi hi) ((exact_lower hd) hlt')
    rw [sub_add_sub_cancel] at h1
    exact (exact_eq h1)
end SunQuart

/- At a second neighbor divisible by four inertia moves points by more than half a unit. -/
namespace SunQuart
open SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {m n e : ℕ} {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(2:ℤ)})] {x : 𝓞 L}

omit [IsGalois ℚ L] in
lemma high (he : Q.ramificationIdx ℤ = e) (h : x^2-1 ∈ Q^(2*e)) : x-1 ∈ Q^e := by
  have hh := ram_exact (p := 2) Q
  rw [he,Nat.cast_ofNat] at hh
  by_contra hn
  have hx := exact_ord Q (show x-1 ≠ 0 by intro hz;rw [hz] at hn;simp at hn)
  have hl : (multiplicity Q (Ideal.span {(x-1)})) < e := lt_of_not_ge fun h' => hn ((exact_lower hx) h')
  have h0 := over_ne 2 Q
  have h2 := (exact_add_hi ((exact_pow hx) h0 2)) ((exact_lower ((exact_mul hh) hx h0)) (by omega))
  rw [show (x-1)^2+(2:𝓞 L)*(x-1) = x^2-1 by ring] at h2
  exact h2.2 (Ideal.pow_le_pow_right (by omega : 2*(multiplicity Q (Ideal.span {(x-1)}))+1 ≤ 2*e) h)

omit [IsGalois ℚ L] in
lemma deeper (he : Q.ramificationIdx ℤ = e) (h : x ∈ Q^e)
    (σ : Q.inertia Gal(L/ℚ)) : σ.val • x - x ∈ Q^(e+1) := by
  have hh := ram_exact (p := 2) Q
  rw [he,Nat.cast_ofNat] at hh
  obtain ⟨c,hc⟩ := expand hh h (over_ne 2 Q)
  have ht := SunLift.preserves σ _ hc
  rw [smul_sub,smul_mul',show σ.val • (2:𝓞 L) = 2 by rw [one_add_one_eq_two.symm,smul_add,smul_one]] at ht
  have hm := Ideal.mul_mem_mul hh.1 (σ.prop c)
  rw [← pow_succ] at hm
  convert (Q^(e+1)).add_mem ((Q^(e+1)).sub_mem ht hc) hm using 1
  ring

omit [IsGalois ℚ L] in
lemma close (he : Q.ramificationIdx ℤ = e) (hm : ¬2 ∣ m) (hn : n+2 = 4*m)
    (hx : x ∉ Q) (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (σ : Q.inertia Gal(L/ℚ)) (hne : σ.val • x ≠ x) :
    e < 2*(multiplicity Q (Ideal.span {(σ.val • x - x)})) := by
  have h0 := over_ne 2 Q
  have hh := ram_exact (p := 2) Q
  rw [he,Nat.cast_ofNat] at hh
  have hsq : (x^m)^2-1 ∈ Q^e := by
    apply high he
    rw [← pow_mul,← pow_mul,show m*(2*2) = n+2 by omega,hr,
      show (((n+1:ℕ):𝓞 L)+1)*x-((n+1:ℕ):𝓞 L)-1 = (2:𝓞 L)^2 * (m*(x-1)) by
        have h : ((n+2:ℕ):𝓞 L) = 4*m := by exact_mod_cast hn
        push_cast at h ⊢
        linear_combination (x-1)*h]
    exact Ideal.mul_mem_right _ _ ((exact_pow hh) h0 2).1
  have h := deeper he hsq σ
  rw [smul_sub,smul_one,smul_pow',smul_pow',sub_sub_sub_cancel_right] at h
  have ht : (σ.val • x)^m-x^m ∈ Q := by rw [← smul_pow'];exact σ.prop _
  have hm' := Ideal.mul_mem_mul hh.1 ht
  rw [← pow_succ] at hm'
  have hs : ((σ.val • x)^m-x^m)^2 ∈ Q^(e+1) := by
    convert (Q^(e+1)).sub_mem h (Ideal.mul_mem_right (x^m) _ hm') using 1
    ring
  have hx' : σ.val • x ∉ Q := by
    intro h'
    exact hx (by simpa using Q.sub_mem h' (σ.prop x))
  have hd := SunLayer.slope (p := 2) hm hx' (σ.prop x)
  have hm2 : (σ.val • x-x)^2 ∈ Q^(e+1) := by
    apply SunSimple.cancel h0 ((exact_pow (unit hd)) h0 2)
    rw [mul_zero,zero_add,← mul_pow,geom_sum₂_mul]
    exact hs
  exact lt_of_not_ge (fun h' => ((exact_pow (exact_ord Q (sub_ne_zero.mpr hne))) h0 2).2
    (Ideal.pow_le_pow_right (Nat.succ_le_succ h') hm2))
end SunQuart

/- A character of non-integral valuation is independent of the unit characters. -/
namespace SunQuart
open SunTower SunNewton NumberField Finset
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]

lemma separate {A : Type} (S : Finset A) (z : A → 𝓞 L)
    (hv : ∀ i ∈ S, ((z i) ∈ Q^(Q.ramificationIdx ℤ) ∧ (z i) ∉ Q^((Q.ramificationIdx ℤ)+1))) (hz : ∀ i ∈ S, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • (z i) = (z i) ∨ σ.val • (z i) = -(z i)))
    {d : ℕ} {y : 𝓞 L} (he : (y ∈ Q^d ∧ y ∉ Q^(d+1))) (hd : ¬Q.ramificationIdx ℤ ∣ d)
    (hy : (∀ σ : Q.inertia Gal(L/ℚ), σ.val • y = y ∨ σ.val • y = -y)) :
    ∃ σ : Q.inertia Gal(L/ℚ), σ.val • y ≠ y ∧ ∀ i ∈ S, σ.val • z i = z i := by
  induction S using Finset.induction_on generalizing d y with
  | empty =>
    by_contra! h
    apply hd (fixed_dvd 2 Q _ he)
    intro σ
    by_contra hh
    simpa using h σ hh
  | @insert i S hi ih =>
    have hz' := hz i (mem_insert_self i _)
    have ht := hv i (mem_insert_self i _)
    have hv0 (j) (hj : j ∈ S) := hv j (mem_insert_of_mem hj)
    have hz0 (j) (hj : j ∈ S) := hz j (mem_insert_of_mem hj)
    obtain ⟨σ,hσ,hσ'⟩ := ih hv0 hz0 he hd hy
    by_cases hs : σ.val • z i = z i
    · exact ⟨σ,hσ,by simpa only [forall_mem_insert] using And.intro hs hσ'⟩
    have hp : (∀ σ : Q.inertia Gal(L/ℚ), σ.val • (y*z i) = (y*z i) ∨ σ.val • (y*z i) = -(y*z i)) := by
      intro τ
      rw [smul_mul']
      rcases hy τ with h|h <;> rcases hz' τ with h'|h' <;> simp [h,h']
    obtain ⟨τ,hτ,hτ'⟩ := ih hv0 hz0 ((exact_mul he) ht (over_ne 2 Q))
      (fun h => hd (by simpa using Nat.dvd_sub h (dvd_refl (Q.ramificationIdx ℤ)))) hp
    by_cases ht' : τ.val • z i = z i
    · refine ⟨τ,fun h => hτ (by rw [smul_mul',h,ht']),?_⟩
      simpa only [forall_mem_insert] using And.intro ht' hτ'
    have hty : τ.val • y = y := (hy τ).resolve_right (fun h =>
      hτ (by rw [smul_mul',h,(hz' τ).resolve_left ht',neg_mul_neg]))
    refine ⟨σ*τ,?_,?_⟩
    · rw [Subgroup.coe_mul,mul_smul,hty];exact hσ
    rw [forall_mem_insert]
    constructor
    · rw [Subgroup.coe_mul,mul_smul,(hz' τ).resolve_left ht',smul_neg,
        (hz' σ).resolve_left hs,neg_neg]
    intro j hj
    rw [Subgroup.coe_mul,mul_smul,hτ' j hj,hσ' j hj]
end SunQuart

/- An inertia eigenvector from the nearest other root. -/
namespace SunQuart
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype A] [MulAction Gal(L/ℚ) A]
    {m n w : ℕ} {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]

set_option maxHeartbeats 950000 in
omit [IsGalois ℚ L] in
theorem mate (hm : ¬ 2 ∣ m) (hn : n+2 = 4*m)
    (ha : ((n+2)*(n+2-1)).factorization 2 = 2)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hu : ∀ i, x i ≠ 1) (i : A) (hi : ((1-x i) ∈ Q^w ∧ (1-x i) ∉ Q^(w+1)))
    (hlt : w < Q.ramificationIdx ℤ) (hxi : x i ∉ Q) :
    ∃ z, (z ∈ Q^(Q.ramificationIdx ℤ + w) ∧ z ∉ Q^((Q.ramificationIdx ℤ + w)+1)) ∧ (∀ σ : Q.inertia Gal(L/ℚ), σ.val • z = z ∨ σ.val • z = -z) ∧
      ∀ σ : Q.inertia Gal(L/ℚ), σ.val • z = z ↔ σ.val • i = i := by
  let e := Q.ramificationIdx ℤ
  obtain ⟨T,hiT,hcT,ht,hT,hout,_⟩ := ball hc x hx hu hr ha (by decide : 0 < 2)
    rfl i hi hxi (by simpa using hlt)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (T.erase i).card = 1 by rw [card_erase_of_mem hiT,hcT];decide)
  have hij : i ≠ j := (mem_erase.mp (show j ∈ T.erase i by rw [hj];simp)).1.symm
  have heT : T = {i,j} := by rw [← insert_erase hiT,hj]
  rw [hj,prod_singleton,zero_add,one_mul] at ht
  let I := Q.inertia Gal(L/ℚ)
  have hc' (σ : I) : σ.val • i ∈ T := by
    by_contra h
    have hne : σ.val • i ≠ i := fun h' => h (h'.symm ▸ hiT)
    have h' := close rfl hm hn hxi (hr i) σ (by rw [← he];exact hx.ne hne)
    have hh := hout _ h
    have hd := exact_ord Q (sub_ne_zero.mpr (hx.ne hne))
    have hh' : (multiplicity Q (Ideal.span {(x i-x (σ.val • i))})) = (multiplicity Q (Ideal.span {(x (σ.val • i)-x i)})) := by
      apply exact_eq
      constructor
      · simpa using (Q^_).neg_mem hd.1
      intro h''
      exact hd.2 (by simpa using (Q^_).neg_mem h'')
    rw [hh',he] at hh
    norm_num at hh
    omega
  have hmem (l : A) (h : x i-x l ∈ Q^e) : l ∈ T := by
    apply (hT l).mpr
    by_cases hl : l = i
    · exact Or.inl hl
    right
    rw [pow_zero,one_mul]
    exact le_of_not_gt (fun h' => (exact_ord Q (sub_ne_zero.mpr (hx.ne (Ne.symm hl)))).2
      (Ideal.pow_le_pow_right h' h))
  have hd (σ : I) : σ.val • j ∈ T := by
    have hx' : x i-x (σ.val • i) ∈ Q^e := by
      rcases (hT _).mp (hc' σ) with h|h
      · rw [h,sub_self];exact Ideal.zero_mem _
      rw [pow_zero,one_mul] at h
      by_cases hl : σ.val • i = i
      · simp [hl]
      exact (exact_lower (exact_ord Q (sub_ne_zero.mpr (hx.ne (Ne.symm hl))))) h
    have hxy := SunLift.preserves σ e ((exact_lower ht) (Nat.le_add_right _ _))
    rw [smul_sub,← he,← he] at hxy
    apply hmem
    simpa using (Q^e).add_mem hx' hxy
  have hnz : x j-x i ≠ x i-x j := by
    intro hh
    have h2 : (2 : 𝓞 L)*(x i-x j) = 0 := by linear_combination -hh
    exact (exact_nz ht) ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  refine ⟨_,ht,?_,?_⟩
  all_goals
    intro σ
    have hh := hc' σ
    have hk := hd σ
    have hn' := (MulAction.injective σ.val).ne hij
    rw [heT,mem_insert,mem_singleton] at hh hk
    rw [smul_sub,← he,← he]
    rcases hh with hi'|hi' <;> rcases hk with hj'|hj' <;>
      simp [hi',hj',hnz,hij.symm] at hn' ⊢
end SunQuart

/- The central pair can be swapped with all other roots fixed. -/
namespace SunQuart
open SunTower SunNewton NumberField Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype A] [MulAction Gal(L/ℚ) A] {n m : ℕ}

set_option maxHeartbeats 1200000 in
theorem transposition (hm : ¬ 2 ∣ m) (hn : n+2 = 4*m)
    (ha : ((n+2)*(n+2-1)).factorization 2 = 2)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hu : ∀ i, x i ≠ 1) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] :
    ∃ g ∈ (toPermHom Gal(L/ℚ) A).range, g.IsSwap := by
  let e := Q.ramificationIdx ℤ
  let I := Q.inertia Gal(L/ℚ)
  have hx0 (i : A) : x i ∉ Q := by
    intro h
    have h' := Q.sub_mem (Ideal.mul_mem_left _ (((n+1:ℕ):𝓞 L)+1) h)
      (Ideal.mem_of_dvd Q (dvd_pow_self _ (by omega : n+2 ≠ 0)) h)
    rw [hr,sub_sub_cancel] at h'
    have := (under_nat (p := 2) Q).mp h'
    omega
  have he0 : 0 < e := (exact_pos (ram_exact (p := 2) Q)).mpr ((under_nat (p := 2) Q).mpr (dvd_refl _))
  obtain ⟨b,hb,hb'⟩ := SunBinary.level_orbit (p := 2) le_rfl ha hc x hx hu he hr
    (by decide : 0 < 1) (by decide) Q
  change (orbit I b).ncard = 2 at hb
  change ∀ i, i ∈ orbit I b ↔ 2*(multiplicity Q (Ideal.span {(1-x i)})) = e at hb'
  have hb0 := (hb' b).mp (mem_orbit_self _)
  have hval (i : A) := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  have hlt : (multiplicity Q (Ideal.span {(1-x b)})) < e := by omega
  obtain ⟨y,hy,hy',hby⟩ := mate hm hn ha hc x hx he hr hu b (hval b) hlt (hx0 b)
  let S := (orbit I b).toFinsetᶜ
  have hall (i : A) (hi : i ∈ S) :
      ∃ z, (z ∈ Q^e ∧ z ∉ Q^(e+1)) ∧ (∀ σ : Q.inertia Gal(L/ℚ), σ.val • z = z ∨ σ.val • z = -z) ∧ ∀ σ : I, σ.val • z = z ↔ σ.val • i = i := by
    have hn0 : i ∉ orbit I b := fun h => (mem_compl.mp hi) (Set.mem_toFinset.mpr h)
    have hz : (multiplicity Q (Ideal.span {(1-x i)})) = 0 := by
      by_contra! h'
      obtain ⟨j,hj,hj'⟩ := SunBinary.root_order (p := 2) (by decide : 0 < 2) he0
        le_rfl ha rfl (hr i) (hval i) (Nat.pos_of_ne_zero h')
      interval_cases j
      · change 0*(multiplicity Q (Ideal.span {(1-x i)})) = e at hj';omega
      exact hn0 ((hb' i).mpr hj')
    have hv := hval i
    rw [hz] at hv
    simpa only [add_zero] using mate hm hn ha hc x hx he hr hu i hv he0 (hx0 i)
  choose! z hz using hall
  have hnd : ¬ e ∣ e + (multiplicity Q (Ideal.span {(1-x b)})) := by
    intro h
    have hd : e ∣ (multiplicity Q (Ideal.span {(1-x b)})) := by simpa using Nat.dvd_sub h (dvd_refl e)
    have := Nat.le_of_dvd (by omega : 0 < (multiplicity Q (Ideal.span {(1-x b)}))) hd
    omega
  obtain ⟨σ,hσ,hfix⟩ := separate S z (fun i h => (hz i h).1)
    (fun i h => (hz i h).2.1) hy hnd hy'
  let g := toPermHom Gal(L/ℚ) A σ.val
  have hg : g b ≠ b := fun h => hσ ((hby σ).mpr h)
  have hsub : g.support ⊆ (orbit I b).toFinset := by
    intro i hi
    by_contra h
    have hh : i ∈ S := mem_compl.mpr h
    exact mem_support.mp hi (((hz i hh).2.2 σ).mp (hfix i hh))
  refine ⟨g,⟨σ.val,rfl⟩,card_support_eq_two.mp ?_⟩
  have h2 := two_le_card_support_of_ne_one (show g ≠ 1 by rintro h;exact hg (by rw [h];rfl))
  exact le_antisymm ((card_le_card hsub).trans (by rw [← Set.ncard_eq_toFinset_card',hb])) h2
end SunQuart

/- The full symmetric group in degrees congruent to two modulo eight. -/
namespace SunQuart
open Polynomial NumberField MulAction OeisA217785 Equiv Equiv.Perm
open scoped Classical
variable {n : ℕ}

lemma force {A : Type} [Fintype A] (G : Subgroup (Perm A))
    (h : IsPreprimitive G A) (g : Perm A) (hs : g.IsSwap) (hg : g ∈ G) : G = ⊤ :=
  subgroup_eq_top_of_isPreprimitive_of_isSwap_mem h g hs hg

set_option maxHeartbeats 1100000 in
theorem symmetric (h8 : n % 8 = 2)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ)))
    (hprim : let f := (polyS n).map (Int.castRingHom ℚ)
              let A := f.rootSet f.SplittingField
              IsPreprimitive (toPermHom f.Gal A).range A) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    (toPermHom f.Gal A).range = ⊤ := by
  obtain ⟨m,hm⟩ := (show 4 ∣ n+2 by omega)
  have hmo : ¬ 2 ∣ m := by omega
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  let G := (toPermHom f.Gal A).range
  let L := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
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
  have ha : ((n+2)*(n+2-1)).factorization 2 = 2 := by
    rw [show n+2-1 = n+1 by omega]
    exact (SunLayer.arithmetic (n := n) hmo (Or.inr hm)).2
  have hQ2 : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa [P] using hQP
  let : Q.LiesOver (Ideal.span {(2 : ℤ)}) := hQ2
  obtain ⟨g,hg,hg'⟩ := transposition hmo hm ha hc x hx he hr hu Q

  exact force G hprim g hg' hg

theorem cycle (h8 : n % 8 = 2)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ)))
    (hprim : let f := (polyS n).map (Int.castRingHom ℚ)
              let A := f.rootSet f.SplittingField
              IsPreprimitive (toPermHom f.Gal A).range A) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  have h := symmetric h8 hi hprim
  obtain ⟨g,hg,_⟩ := Finset.exists_cycleOn (Finset.univ : Finset A)
  exact SunCycles.lift_cycle (B := f.Gal) (by rw [h];trivial) hg

end SunQuart

namespace OMA.R_OeisA217785_conjecture_4_R2_H2_R2_H3_R1
open Polynomial OeisA217785 MulAction
open scoped Classical

variable {n a b : ℕ}

theorem exponents (hp : (n+1).Prime) (ha : 2 ≤ a) (he : n+2 = 2^a*3^b) :
    (b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b) := by
  have h : (2^a*3^b-1).Prime := by rw [← he,show n+2-1=n+1 by omega];exact hp
  by_cases hb : b = 0
  · rw [hb,pow_zero,mul_one] at h
    exact Or.inl ⟨hb,(Nat.prime_of_pow_sub_one_prime (by omega) h).2⟩
  refine Or.inr ⟨by omega,?_⟩
  let d := a.gcd b
  change d = 1
  by_contra hd
  obtain ⟨i,hi⟩ := (show d ∣ a from Nat.gcd_dvd_left a b)
  obtain ⟨j,hj⟩ := (show d ∣ b from Nat.gcd_dvd_right a b)
  have h' : ((2^i*3^j)^d-1).Prime := by
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm i,mul_comm j,← hi,← hj];exact h
  have he' := (Nat.prime_of_pow_sub_one_prime hd h').1
  have hj' : j ≠ 0 := fun hz => hb (by rw [hj,hz,mul_zero])
  have h3 := Nat.le_self_pow hj' 3
  have hle := Nat.le_mul_of_pos_left (3^j) (by positivity : 0 < 2^i)
  omega

lemma smooth (he : Even n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n+2 → p = 2 ∨ p = 3) :
    ∃ a b : ℕ, 0 < a ∧ n+2 = 2^a*3^b := by
  let a := (n+2).factorization 2
  let m := (n+2)/2^a
  have hm : ¬2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega : n+2 ≠ 0)
  have h : n+2 = 2^a*m := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hd := even_iff_two_dvd.mp he
  have ha : 0 < a := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : n+2 ≠ 0)).mp (by omega)
  refine ⟨a,m.primeFactorsList.length,ha,?_⟩
  have h3 : m = 3^m.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by intro h';rw [h',mul_zero] at h;omega)
    intro q hq hq'
    exact (hs q hq (by rw [h];exact dvd_mul_of_dvd_right hq' _)).resolve_left
      (fun e => hm (e ▸ hq'))
  exact h.trans (congrArg (2^a*·) h3)

/-- Pure powers, with Mersenne prime first neighbor. -/
def H1 : Prop :=
  ∀ n a : ℕ, 5 ≤ a → a.Prime → n+2 = 2^a →
    (n+1).Prime →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A →
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y

/-- Both primes occur, necessarily with coprime exponents. -/
def H2 : Prop :=
  ∀ n a b : ℕ, 3 ≤ a → 0 < b → a.Coprime b → n+2 = 2^a*3^b →
    (n+1).Prime →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A →
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y

theorem main : H1 → H2 → OMA.R_OeisA217785_conjecture_4_R2_H2_R2.H3 := by
  intro h1 h2 n hn he hx hp hs f A hi hprim
  obtain ⟨a,b,ha,hab⟩ := smooth he hs
  by_cases ha1 : a = 1
  · rw [ha1,pow_one] at hab
    have hb : 3 ≤ b := by
      by_contra! h
      interval_cases b <;> norm_num at hab
      · omega
      · omega
      exact hx ⟨1,by decide,by omega⟩
    have hm : n+2 = 18*3^(b-2) := by
      rw [hab,show 18*3^(b-2) = 2*(3^2 * 3^(b-2)) by ring,← pow_add,show 2+(b-2) = b by omega]
    exact SunPair.cycle rfl (Nat.le_self_pow (by omega : b-2 ≠ 0) 3) hm hp hx hi hprim
  by_cases ha2 : a = 2
  · rw [ha2] at hab
    obtain ⟨k,hk⟩ := (show Odd (3^b) from (by decide : Odd 3).pow)
    exact SunQuart.cycle (by omega : n % 8 = 2) hi hprim
  rcases exponents hp (by omega) hab with ⟨rfl,ha'⟩ | ⟨hb,hc⟩
  · rw [pow_zero,mul_one] at hab
    have hl : 5 ≤ a := by
      by_contra! h
      interval_cases a <;> norm_num at hab ha' <;> omega
    exact h1 n a hl ha' hab hp hi hprim
  exact h2 n a b (by omega) hb hc hab hp hi hprim

end OMA.R_OeisA217785_conjecture_4_R2_H2_R2_H3_R1
