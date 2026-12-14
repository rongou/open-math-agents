import OMAReductions.R_oeis_a309580_R1
import Mathlib

/-!
For inert primes the Frobenius power of I+R is I-R, since R²=2I.
For split primes the eigenvalues u=1+r and v=1-r have product -1.
Their common scalar powers are all the identity exactly when the order
of u is not divisible by four. Quadratic reciprocity for 2 then gives
the stated classification modulo eight.

Credit: @Aranduil.
-/

namespace OMA.PellScalarClassification

private abbrev Mat (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)
private def pellM (p : ℕ) : Mat p := !![0, 1; 1, 2]

private def NoScalar (p : ℕ) : Prop :=
  ∀ k : ℕ, k < orderOf (pellM p) → (∃ t : ZMod p, pellM p ^ k = t • 1) → k = 0

private theorem noScalar_iff {p : ℕ} (hp : p.Prime) :
    NoScalar p ↔ ∀ (k : ℕ) (t : ZMod p), pellM p ^ k = t • 1 → t = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hunit : IsUnit (pellM p) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [pellM]
  have hpos := orderOf_pos_iff.mpr hunit.isOfFinOrder
  constructor
  · intro h k t he
    have hmod := h (k % orderOf (pellM p)) (Nat.mod_lt _ hpos)
      ⟨t, (pow_mod_orderOf _ _).trans he⟩
    rw [← pow_mod_orderOf (pellM p) k, hmod, pow_zero] at he
    have hh := congrArg (fun A : Mat p => A 0 0) he
    simpa [Matrix.smul_apply] using hh.symm
  · rintro h k hk ⟨t, he⟩
    rw [h k t he, one_smul] at he
    have hd := orderOf_dvd_of_pow_eq_one he
    by_contra hne
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) hk) hd

private theorem power_components {p : ℕ} {r : ZMod p} (hr : r^2 = 2) (k : ℕ) :
    ∃ a b : ZMod p, pellM p ^ k = !![a-b,b;b,a+b] ∧
      (1+r)^k = a+b*r ∧ (1-r)^k = a-b*r := by
  induction k with
  | zero =>
    refine ⟨1, 0, ?_, by simp, by simp⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    obtain ⟨a,b,hm,hu,hv⟩ := ih
    refine ⟨a+2*b,a+b, ?_, ?_, ?_⟩
    · rw [pow_succ, hm]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pellM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · rw [pow_succ, hu]
      linear_combination b * hr
    · rw [pow_succ, hv]
      linear_combination b * hr

private theorem two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  have h : ¬ p ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  exact mt (ZMod.natCast_eq_zero_iff 2 p).mp h

private theorem neg_one_ne_one_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (-1 : ZMod p) ≠ 1 := by
  intro h
  apply two_ne_zero_zmod hp hp2
  linear_combination -h

private theorem split_scalar_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {r : ZMod p} (hr : r^2 = 2) (k : ℕ) (t : ZMod p) :
    pellM p ^ k = t • 1 ↔ (1+r)^k = t ∧ (1-r)^k = t := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hm,hu,hv⟩ := power_components hr k
  rw [hm, hu, hv]
  constructor
  · intro h
    have h01 := congrArg (fun A : Mat p => A 0 1) h
    have h11 := congrArg (fun A : Mat p => A 1 1) h
    simp [Matrix.smul_apply] at h01 h11
    simp_all
  · rintro ⟨h₁,h₂⟩
    have hprod : 2 * r * b = 0 := by linear_combination h₁ - h₂
    have hr0 : r ≠ 0 := by rintro rfl; exact two_ne_zero_zmod hp hp2 (by simpa using hr.symm)
    have hb : b = 0 := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (two_ne_zero_zmod hp hp2) hr0)
    subst b
    simp only [zero_mul, add_zero] at h₁
    subst t
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem split_order {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {r : ZMod p}
    (hr : r^2 = 2) : NoScalar p ↔ ¬ 4 ∣ orderOf (1+r) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let u := 1+r
  let v := 1-r
  have huv : u*v = -1 := by dsimp [u,v]; linear_combination -hr
  have hu0 : u ≠ 0 := by intro h; rw [h, zero_mul] at huv; simp at huv
  let m := orderOf u
  have hm : 0 < m := orderOf_pos_iff.mpr (isUnit_iff_ne_zero.mpr hu0).isOfFinOrder
  change NoScalar p ↔ ¬4 ∣ m
  rw [noScalar_iff hp]
  constructor
  · intro h h4
    obtain ⟨w, hw⟩ := h4
    let k := 2*w
    have hk : 0 < k ∧ k < m := by dsimp [k]; omega
    have hku : u^k ≠ 1 := fun hh => (Nat.not_dvd_of_pos_of_lt hk.1 hk.2) (orderOf_dvd_of_pow_eq_one hh)
    have hsq : (u^k)^2 = 1 := by
      rw [← pow_mul, show k*2 = m by dsimp [k]; omega]
      exact pow_orderOf_eq_one u
    have hu : u^k = -1 := (sq_eq_one_iff.mp hsq).resolve_left hku
    have hprod : u^k*v^k = 1 := by rw [← mul_pow, huv, (even_two_mul w).neg_one_pow]
    have hv : v^k = -1 := by rw [hu] at hprod; linear_combination -hprod
    exact neg_one_ne_one_zmod hp hp2 (h k (-1) ((split_scalar_iff hp hp2 hr k (-1)).mpr ⟨hu,hv⟩))
  · intro h4 k t hkt
    obtain ⟨hu,hv⟩ := (split_scalar_iff hp hp2 hr k t).mp hkt
    change u^k = t at hu
    change v^k = t at hv
    have ht2 : t^2 = (-1)^k := by
      calc
        t^2 = u^k*v^k := by rw [hu,hv,sq]
        _ = (-1)^k := by rw [← mul_pow, huv]
    obtain ⟨j, hj, hjm⟩ : ∃ j : ℕ, Odd j ∧ m ∣ 2*j := by
      by_cases h : Odd m
      · exact ⟨m, h, dvd_mul_left _ _⟩
      · refine ⟨m/2, Nat.odd_iff.mpr ?_, ?_⟩
        · rw [Nat.odd_iff] at h
          omega
        · rw [Nat.odd_iff] at h
          have : 2*(m/2) = m := by omega
          rw [this]
    have hju : u^(2*j) = 1 := orderOf_dvd_iff_pow_eq_one.mp hjm
    rcases Nat.even_or_odd k with he | ho
    · have hsq : t^2 = 1 := ht2.trans he.neg_one_pow
      obtain ⟨l,hl⟩ := he
      have htj : t^j = 1 := by
        rw [← hu, ← pow_mul, show k*j = (2*j)*l by rw [hl]; ring, pow_mul, hju, one_pow]
      obtain ⟨i,hi⟩ := hj
      rw [hi, pow_succ, pow_mul, hsq, one_pow, one_mul] at htj
      exact htj
    · have hsq := ht2.trans ho.neg_one_pow
      have htj : (t^2)^j = 1 := by
        rw [← pow_mul, ← hu, ← pow_mul, Nat.mul_comm k, pow_mul, hju, one_pow]
      rw [hsq, hj.neg_one_pow] at htj
      exact (neg_one_ne_one_zmod hp hp2 htj).elim

private theorem nonsplit_bad {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hns : ¬ IsSquare (2 : ZMod p)) : ¬ NoScalar p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let R : Mat p := !![-1, 1; 1, 1]
  have hM : pellM p = 1 + R := by
    ext i j; fin_cases i <;> fin_cases j <;> (simp [R, pellM]; try ring)
  have hR : R ^ 2 = (2 : ZMod p) • (1 : Mat p) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h2 := two_ne_zero_zmod hp hp2
  have he : (2 : ZMod p) ^ (p/2) = -1 :=
    (ZMod.pow_div_two_eq_neg_one_or_one p h2).resolve_left (fun h => hns ((ZMod.euler_criterion p h2).mpr h))
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hRp : R^p = -R := calc
    R^p = R^(2*(p/2)+1) := by congr 1; omega
    _ = (R^2)^(p/2) * R := by rw [pow_succ, pow_mul]
    _ = -R := by rw [hR, smul_pow, he]; simp
  have hMp : pellM p ^ p = 1 - R := by
    rw [hM, add_pow_char_of_commute p (Commute.one_left _), one_pow, hRp, sub_eq_add_neg]
  have hbad : pellM p ^ (p+1) = (-1 : ZMod p) • (1 : Mat p) := by
    rw [pow_succ, hMp, hM]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  exact fun h => neg_one_ne_one_zmod hp hp2 ((noScalar_iff hp).mp h (p+1) (-1) hbad)

private theorem small_prime : NoScalar 2 := by
  apply (noScalar_iff Nat.prime_two).mpr
  intro k t he
  have hunit : IsUnit (pellM 2) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [pellM]
  fin_cases t
  · change pellM 2 ^ k = (0 : ZMod 2) • (1 : Mat 2) at he
    have hh : pellM 2 ^ k = 0 := by rwa [zero_smul] at he
    exact ((hunit.pow k).ne_zero hh).elim
  · rfl

private theorem classification (p : ℕ) (hp : p.Prime) :
    NoScalar p ↔ (p = 2 ∨ p % 8 = 7 ∨
      (p % 8 = 1 ∧ ∃ r : ZMod p, r^2 = 2 ∧ ¬ 4 ∣ orderOf (1+r))) := by
  by_cases h2 : p = 2
  · subst p
    exact iff_of_true small_prime (Or.inl rfl)
  let _ : Fact p.Prime := ⟨hp⟩
  have crit := ZMod.exists_sq_eq_two_iff (p := p) h2
  by_cases hs : IsSquare (2 : ZMod p)
  · obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp hs
    rcases crit.mp hs with h1 | h7
    · constructor
      · intro h
        exact Or.inr (Or.inr ⟨h1,r,hr.symm,(split_order hp h2 hr.symm).mp h⟩)
      · rintro (he | h7 | ⟨_,u,hu,ho⟩)
        · exact (h2 he).elim
        · omega
        · exact (split_order hp h2 hu).mpr ho
    · apply iff_of_true _ (Or.inr (Or.inl h7))
      apply (split_order hp h2 hr.symm).mpr
      have hu : (1+r) ≠ 0 := by
        intro he
        have hprod : (1+r)*(1-r) = -1 := by linear_combination hr
        rw [he, zero_mul] at hprod
        simp at hprod
      have horder := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu)
      exact fun h => (show ¬4 ∣ p-1 by omega) (dvd_trans h horder)
  · refine iff_of_false (nonsplit_bad hp h2 hs) ?_
    rintro (he | h7 | ⟨h1,_⟩)
    · exact h2 he
    · exact hs (crit.mpr (Or.inr h7))
    · exact hs (crit.mpr (Or.inl h1))

end OMA.PellScalarClassification

open OMA.PellScalarClassification in
theorem OMA.solution : OMA.R_oeis_a309580_R1.H1 := by
  intro p hp
  exact classification p hp
