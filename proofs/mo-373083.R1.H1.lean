import OMAReductions.R_mo_373083_R1

-- Step mo-373083.R1.H1: hypothesis H1 of reduction mo-373083.R1
-- Credit: @MatEE404
-- H1 := local reciprocity of the defect D = sum_{x<z<=y} kappa(x,z) g(z).
-- Proof: kappa * bar(kappa) = delta says A * B = 1 for the two upper-triangular matrices over Z[t];
-- over a commutative ring this gives B * A = 1, i.e. sum_{x<z<=t} bar(kappa)(x,z) kappa(z,t) = -kappa(x,t).
-- Reflecting each term with reflect_mul, substituting rev(g z) and swapping the double sum gives rev D = -D.

namespace OMA.G20_mo_373083_H1

open Polynomial OMA.S_mo_373083

lemma rev_coeff' (r k : ℕ) (p : Polynomial ℤ) :
    (revPoly r p).coeff k = if k ≤ r then p.coeff (r - k) else 0 := by
  classical
  simp only [revPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k ≤ r
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp [Finset.mem_range, Nat.lt_succ_iff, hk]
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro b hb
    have hn : k ≠ b := by simp only [Finset.mem_range] at hb; omega
    simp [hn]

lemma rev_eq_reflect' {r : ℕ} {p : Polynomial ℤ} (hp : p.natDegree ≤ r) :
    revPoly r p = p.reflect r := by
  ext k
  rw [rev_coeff', coeff_reflect]
  change (if k ≤ r then p.coeff (r - k) else 0) = p.coeff (if k ≤ r then r - k else k)
  by_cases hk : k ≤ r
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk, coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hk))]

lemma reflect_fsum {ι : Type} (s : Finset ι) (f : ι → Polynomial ℤ) (N : ℕ) :
    reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, reflect N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

end OMA.G20_mo_373083_H1

open Polynomial OMA.S_mo_373083 OMA.G20_mo_373083_H1
open scoped Classical

theorem OMA.solution : OMA.R_mo_373083_R1.H1 := by
  intro P _ _ _ _ ρ κ hρ hκ x y hxy g hgdeg hgrev
  dsimp only
  obtain ⟨hd, hdeg, hinv⟩ := hκ
  have mono : ∀ a b : P, a ≤ b → ρ a ≤ ρ b := fun a b h =>
    (eq_or_lt_of_le h).elim (fun e => e ▸ le_rfl) (fun l => (hρ a b l).le)
  have kdeg : ∀ a b : P, a ≤ b → (κ a b).natDegree ≤ ρ b - ρ a := fun a b h =>
    natDegree_le_iff_coeff_eq_zero.mpr (hdeg a b h)
  have bar_diag : ∀ a : P, barInv ρ κ a a = 1 := by
    intro a
    simp [barInv, revPoly, hd]
  -- left inverse identity
  have linv : ∀ a b : P, a < b →
      ∑ z ∈ Finset.univ.filter (fun z => a < z ∧ z ≤ b), barInv ρ κ a z * κ z b = -κ a b := by
    let A : Matrix P P (Polynomial ℤ) := fun a b => if a ≤ b then κ a b else 0
    let B : Matrix P P (Polynomial ℤ) := fun a b => if a ≤ b then barInv ρ κ a b else 0
    have hAB : A * B = 1 := by
      refine Matrix.ext fun a b => ?_
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hab : a ≤ b
      · have e := hinv a b hab
        rw [incConv, Finset.sum_filter] at e
        rw [show (if a = b then (1 : Polynomial ℤ) else 0) = incDelta a b from rfl, ← e]
        apply Finset.sum_congr rfl
        intro z _
        simp only [A, B]
        by_cases h1 : a ≤ z <;> by_cases h2 : z ≤ b <;> simp [h1, h2]
      · have hne : a ≠ b := fun e => hab (e ▸ le_rfl)
        rw [if_neg hne]
        apply Finset.sum_eq_zero
        intro z _
        simp only [A, B]
        by_cases h1 : a ≤ z <;> by_cases h2 : z ≤ b <;> simp [h1, h2]
        exact absurd (h1.trans h2) hab
    have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
    intro a b hab
    have e := congrFun (congrFun hBA a) b
    rw [Matrix.mul_apply, Matrix.one_apply, if_neg hab.ne] at e
    have e2 : ∑ z, B a z * A z b = κ a b +
        ∑ z ∈ Finset.univ.filter (fun z => a < z ∧ z ≤ b), barInv ρ κ a z * κ z b := by
      have hk : κ a b = ∑ z, if z = a then κ a b else 0 := by simp
      rw [hk, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      simp only [A, B]
      by_cases h3 : z = a
      · subst h3
        simp [hab.le, bar_diag]
      · by_cases h1 : a ≤ z
        · have h4 : a < z := lt_of_le_of_ne h1 (Ne.symm h3)
          by_cases h2 : z ≤ b
          · simp [h1, h2, h3, h4]
          · simp [h1, h2, h3, h4]
        · have h4 : ¬ a < z := fun h => h1 h.le
          simp [h1, h3, h4]
    rw [e2] at e
    linear_combination e
  set r := ρ y - ρ x with hr
  have tdeg : ∀ z ∈ Finset.univ.filter (fun z => x < z ∧ z ≤ y),
      (κ x z * g z).natDegree ≤ r := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have h1 := hρ x z hz.1
    have h2 := mono z y hz.2
    exact natDegree_mul_le.trans ((add_le_add (kdeg x z hz.1.le) (hgdeg z hz.1 hz.2)).trans
      (by omega))
  have Ddeg := natDegree_sum_le_of_forall_le _ _ tdeg
  refine ⟨Ddeg, ?_⟩
  have term : ∀ z ∈ Finset.univ.filter (fun z => x < z ∧ z ≤ y),
      reflect r (κ x z * g z) = barInv ρ κ x z *
        ∑ t ∈ Finset.univ.filter (fun t => z ≤ t ∧ t ≤ y), κ z t * g t := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have h1 := hρ x z hz.1
    have h2 := mono z y hz.2
    have b1 := kdeg x z hz.1.le
    have b2 := hgdeg z hz.1 hz.2
    rw [show r = (ρ z - ρ x) + (ρ y - ρ z) by omega, reflect_mul _ _ b1 b2,
      ← rev_eq_reflect' b1, ← rev_eq_reflect' b2, hgrev z hz.1 hz.2]
    rfl
  rw [rev_eq_reflect' Ddeg, reflect_fsum, Finset.sum_congr rfl term]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ.filter (fun t => x < t ∧ t ≤ y))
    (s' := fun t => Finset.univ.filter (fun z => x < z ∧ z ≤ t))]
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, linv x t ht.1, neg_mul]
  · intro z t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h3⟩, lt_of_lt_of_le h1 h3, h4⟩
    · rintro ⟨⟨h1, h3⟩, _, h4⟩
      exact ⟨⟨h1, h3.trans h4⟩, h3, h4⟩
