import OMAStatements.S_mo_88084
import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

open OMA.S_mo_88084
open Finset PowerSeries
namespace OMA.P_mo_88084

variable {R : Type*} [CommRing R]

lemma sum_eq (f : ℕ → R) (n : ℕ) : finSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, sum_range_succ]

lemma mul_eq (f g : ℕ → R) (n : ℕ) :
    coeff n (mk f * mk g) = fpsMul f g n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, fpsMul, sum_eq]
  simp only [coeff_mk]

lemma fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, Nat.factorial_succ, ih]

lemma p1 : Part1 := by
  intro F h
  have he : mk expSeries = exp ℚ := by ext n; simp [expSeries, fact_eq]
  have hd : (X : PowerSeries ℚ) * mk toddDenom = exp ℚ - 1 := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp [coeff_succ_X_mul, toddDenom, fact_eq, Nat.succ_ne_zero]
  have hf : mk F * mk toddDenom = exp ℚ := by
    rw [← he]
    ext n
    simpa [mul_eq] using h n
  have hb : mk F * (exp ℚ - 1) = bernoulli'PowerSeries ℚ * (exp ℚ - 1) := by
    rw [bernoulli'PowerSeries_mul_exp_sub_one, ← hd, ← hf]
    ring
  have hn : exp ℚ - 1 ≠ 0 := by
    intro hz
    have hh := congrArg (coeff 1) hz
    norm_num at hh
  have H := mul_right_cancel₀ hn hb
  have hc (n : ℕ) : F n = bernoulli' n / (n.factorial : ℚ) := by
    simpa [bernoulli'PowerSeries] using congrArg (coeff n) H
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [hc]
  · norm_num [hc]
  · norm_num [hc, Nat.factorial]
  · norm_num [hc]
  · intro m hm
    rw [hc, bernoulli'_eq_zero_of_odd ⟨m, by omega⟩ (by omega), zero_div]

noncomputable def D (f : PowerSeries R) : PowerSeries R := X * derivative R f

lemma coeffD (f : PowerSeries R) (n : ℕ) : coeff n (D f) = (n : R) * coeff n f := by
  cases n with
  | zero => simp [D]
  | succ n => simp [D, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

lemma D_mul (f g : PowerSeries R) : D (f * g) = D f * g + f * D g := by
  rw [D, Derivation.leibniz]
  simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, D]
  ring

lemma D_alt (f : PowerSeries R) : D (rescale (-1) f) = rescale (-1) (D f) := by
  ext n
  simp only [coeffD, coeff_rescale]
  ring

lemma alt_mk (f : ℕ → R) : rescale (-1) (mk f) = mk (altSeries f) := by
  rw [rescale_mk]
  rfl

lemma e_eq (p : ℕ → R) :
    mk (newtonCoeff p) + rescale (-1) (mk (newtonCoeff p)) = mk (evenNegTwo p) := by
  ext n
  cases n with
  | zero => simp only [map_add, coeff_rescale, coeff_mk, newtonCoeff, evenNegTwo, if_pos rfl, if_true, mul_zero, add_zero]
  | succ n =>
    simp only [map_add, coeff_rescale, coeff_mk, newtonCoeff, evenNegTwo, Nat.succ_ne_zero, if_false]
    by_cases h : (n + 1) % 2 = 0
    · rw [if_pos h, (show Even (n + 1) from ⟨(n+1)/2, by omega⟩).neg_one_pow,
        (show Odd n from ⟨n/2, by omega⟩).neg_one_pow]
      ring
    · rw [if_neg h, (show Odd (n + 1) from ⟨(n+1)/2, by omega⟩).neg_one_pow]
      ring

lemma p2 : Part2 := by
  intro R _ l p ht h0 hN
  let L := mk l
  let Q := mk (newtonCoeff p)
  let M := rescale (-1) L * L
  let E := mk (evenNegTwo p)
  have hM (n : ℕ) : coeff n M = mumfordRel l n := by
    simp [M, L, alt_mk, mul_eq, mumfordRel]
  have hn : D L = L * Q := by ext n; simpa [L, Q, coeffD, mul_eq] using hN n
  have hm : D M = M * E := by
    dsimp only [M]
    rw [D_mul, D_alt, hn, map_mul]
    have he : E = Q + rescale (-1) Q := (e_eq p).symm
    rw [he]
    ring
  have hm0 : coeff 0 M = 1 := by simp [hM, mumfordRel, fpsMul, finSum, altSeries, h0]
  have ha : rescale (-1) M = M := by
    simp only [M, map_mul, rescale_rescale, neg_mul_neg, one_mul, rescale_one, RingHom.id_apply]
    exact mul_comm _ _
  have oddz (m : ℕ) : mumfordRel l (2*m+1) = 0 := by
    have hv := congrArg (coeff (2*m+1)) ha
    rw [coeff_rescale, (show Odd (2*m+1) from ⟨m, rfl⟩).neg_one_pow, hM] at hv
    apply ht 2 (by decide)
    push_cast
    linear_combination -hv
  have der (k : ℕ) : (k : R) * mumfordRel l k = fpsMul (mumfordRel l) (evenNegTwo p) k := by
    have hv := congrArg (coeff k) hm
    have hmk : M = mk (mumfordRel l) := by ext n; simp [hM]
    simpa [coeffD, hM, hmk, E, mul_eq] using hv
  have iff1 : (∀ m : ℕ, 1 ≤ m → p (2*m) = 0) ↔ (∀ k : ℕ, 1 ≤ k → mumfordRel l k = 0) := by
    constructor
    · intro hp
      have hz : E = 0 := by
        ext n
        simp only [E, coeff_mk, map_zero, evenNegTwo]
        split_ifs with h h'
        · rfl
        · have hh := hp (n/2) (by omega)
          rw [show 2*(n/2)=n by omega] at hh
          simp [hh]
        · rfl
      intro k hk
      apply ht k (by omega)
      have hv := congrArg (coeff k) hm
      simpa [hz, coeffD, hM] using hv
    · intro hp m hm'
      have h1 : M = 1 := by
        ext n
        cases n with
        | zero => simpa using hm0
        | succ n => simp [hM, hp _ (by omega : 1 ≤ n+1)]
      have hz : E = 0 := by simpa [h1, D, derivative_one] using hm.symm
      have hv := congrArg (coeff (2*m)) hz
      simp only [E, coeff_mk, map_zero, evenNegTwo, if_neg (show 2*m ≠ 0 by omega),
        if_pos (show 2*m % 2 = 0 by omega)] at hv
      apply ht 2 (by decide)
      push_cast
      linear_combination -hv
  refine ⟨oddz, der, iff1, iff1.trans ⟨fun h m hm => h _ (by omega), ?_⟩⟩
  intro h k hk
  by_cases he : k % 2 = 0
  · rw [show k = 2*(k/2) by omega]; exact h _ (by omega)
  · rw [show k = 2*(k/2)+1 by omega]; exact oddz _

lemma genMono (l : ℕ → R) (half : R) {a b : ℕ} (hab : a ≤ b) {x : R}
    (h : InOddGen l half a x) : InOddGen l half b x := by
  induction h with
  | of_zero => exact .of_zero
  | of_one => exact .of_one
  | of_half => exact .of_half
  | of_odd j hj => exact .of_odd j (hj.trans hab)
  | neg _ ih => exact .neg ih
  | add _ _ ih ih' => exact .add ih ih'
  | mul _ _ ih ih' => exact .mul ih ih'

lemma genSum (l : ℕ → R) (half : R) (b : ℕ) (f : ℕ → R) (n : ℕ)
    (h : ∀ i < n, InOddGen l half b (f i)) : InOddGen l half b (finSum f n) := by
  induction n with
  | zero => exact .of_zero
  | succ n ih => exact .add (ih fun i hi => h i (by omega)) (h n (by omega))

lemma p3 : Part3 := by
  intro R _ l half hh h0 h
  have h2 := h 1 (by decide)
  have h4 := h 2 (by decide)
  have h6 := h 3 (by decide)
  norm_num [mumfordRel, fpsMul, finSum, altSeries, h0] at h2 h4 h6
  have a : l 1 ^ 2 = 2 * l 2 := by linear_combination -h2
  have b : l 2 ^ 2 - 2 * l 1 * l 3 + 2 * l 4 = 0 := by linear_combination h4
  refine ⟨a, b, ?_, ?_, ?_⟩
  · linear_combination 4*b + (l 1^2 + 2*l 2)*a
  · linear_combination -h6
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · subst k; rw [h0]; exact .of_one
    by_cases he : k % 2 = 0
    · have hk := h (k/2) (by omega)
      rw [show 2*(k/2)=k by omega, mumfordRel, fpsMul, sum_eq, sum_range_succ] at hk
      have hsplit := sum_range_succ' (fun x => altSeries l x * l (k-x)) (k-1)
      rw [show k-1+1=k by omega] at hsplit
      rw [hsplit] at hk
      let f := fun i => (-1 : R)^(i+1) * l (i+1) * l (k-(i+1))
      have hsign : (-1 : R)^k = 1 := (show Even k from ⟨k/2, by omega⟩).neg_one_pow
      have hsum : l k = -(half * finSum f (k-1)) := by
        simp only [altSeries, pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, h0, mul_one] at hk
        rw [hsign, one_mul] at hk
        rw [sum_eq]
        dsimp [f]
        linear_combination half*hk - l k*hh
      rw [hsum]
      apply InOddGen.neg
      apply InOddGen.mul InOddGen.of_half
      apply genSum
      intro i hi
      have hsign' : InOddGen l half k ((-1 : R)^(i+1)) := by
        rcases Nat.even_or_odd (i+1) with h' | h'
        · rw [h'.neg_one_pow]; exact .of_one
        · rw [h'.neg_one_pow]; exact .neg .of_one
      exact .mul (.mul hsign' (genMono l half (by omega) (ih (i+1) (by omega))))
        (genMono l half (by omega) (ih (k-(i+1)) (by omega)))
    · rw [show k = 2*(k/2)+1 by omega]
      exact .of_odd _ (by omega)

lemma sign_sq (k : ℕ) : (-1 : R)^k * (-1 : R)^k = 1 := by
  rw [← mul_pow]; simp

lemma p4 : Part4 := by
  intro R _ g l h0 h hc
  have eqn (k : ℕ) (hk : 1 ≤ k) :
      (∑ i ∈ range (2*k+1), (-1 : R)^i * l i * l (2*k-i)) = 0 := by
    simpa [mumfordRel, fpsMul, sum_eq, altSeries] using h k hk
  have top (hg : 1 ≤ g) : l g ^ 2 = 0 := by
    have hs := eqn g hg
    rw [sum_eq_single g] at hs
    · rw [show 2*g-g=g by omega, mul_assoc, ← pow_two] at hs
      have H := congrArg (fun x => (-1 : R)^g * x) hs
      simpa [← mul_assoc, sign_sq] using H
    · intro i hi hn
      rw [mem_range] at hi
      by_cases hh : g < i
      · simp [hc i hh]
      · simp [hc _ (by omega : g < 2*g-i)]
    · simp; omega
  refine ⟨top, fun hg => hg ▸ top (by omega), ?_, ?_⟩
  · intro hg
    have htop := top (by omega)
    subst g
    have h2 := eqn 1 (by decide)
    norm_num [sum_range_succ, h0] at h2
    refine ⟨htop, ?_⟩
    linear_combination (-(l 1^2 + 2*l 2))*h2 + 4*htop
  · have H (d : ℕ) : ∀ k, 1 ≤ k → g < k+d → IsNilpotent (l k) := by
      induction d with
      | zero => intro k hk hg; rw [hc k (by omega)]; exact IsNilpotent.zero
      | succ d ih =>
        intro k hk hg
        let f := fun i => (-1 : R)^i * l i * l (2*k-i)
        have hn : IsNilpotent (∑ i ∈ (range (2*k+1)).erase k, f i) := by
          apply isNilpotent_sum
          intro i hi
          have hi' := mem_erase.mp hi
          have hr := mem_range.mp hi'.2
          by_cases hki : k < i
          · exact (Commute.all _ _).isNilpotent_mul_right
              ((Commute.all _ _).isNilpotent_mul_left (ih i (by omega) (by omega)))
          · exact (Commute.all _ _).isNilpotent_mul_left (ih (2*k-i) (by omega) (by omega))
        have hs := sum_erase_add (s := range (2*k+1)) (f := f) (a := k) (by simp; omega)
        have hz := eqn k hk
        change (∑ i ∈ range (2*k+1), f i) = 0 at hz
        rw [hz] at hs
        have hf : f k = -(∑ i ∈ (range (2*k+1)).erase k, f i) := by linear_combination hs
        have hn' : IsNilpotent (f k) := by rw [hf, isNilpotent_neg_iff]; exact hn
        dsimp [f] at hn'
        rw [show 2*k-k=k by omega, mul_assoc, ← pow_two] at hn'
        have hh := (Commute.all ((-1 : R)^k) _).isNilpotent_mul_left hn'
        rw [← mul_assoc, sign_sq, one_mul] at hh
        exact IsNilpotent.of_pow hh
    intro k hk
    exact H (g+1) k hk (by omega)

end OMA.P_mo_88084

theorem OMA.solution : type_of% @OMA.S_mo_88084.main := by
  exact ⟨OMA.P_mo_88084.p1, OMA.P_mo_88084.p2, OMA.P_mo_88084.p3, OMA.P_mo_88084.p4⟩
