import OMAStatements.S_mo_69772
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open OMA.S_mo_69772 Finset Polynomial
open scoped BigOperators

namespace OMA.P_mo_69772
variable {K : Type} [CommRing K] [IsDomain K] {N : ℕ}

lemma doubleRoots (f : Fin N → K) :
    (∏ i, f i) = 0 ∧ (∑ i, ∏ j ∈ univ.erase i, f j) = 0 ↔
      ∃ i j, i ≠ j ∧ f i = 0 ∧ f j = 0 := by
  classical
  constructor
  · rintro ⟨hp, hd⟩
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
    rw [Finset.sum_eq_single i (fun j _ hji =>
      Finset.prod_eq_zero (by simp [hji.symm]) hi) (by simp)] at hd
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp hd
    exact ⟨i, j, Ne.symm (Finset.ne_of_mem_erase hj), hi, hj0⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨Finset.prod_eq_zero (mem_univ i) hi, Finset.sum_eq_zero ?_⟩
    intro k _
    by_cases h : k = i
    · subst k
      exact Finset.prod_eq_zero (by simp [hij.symm]) hj
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h, mem_univ i⟩) hi

noncomputable abbrev pp (a : Fin N → K) : K[X] := ∏ i, (X + C (a i ^ 2))
noncomputable def qq (a : Fin N → K) : K[X] :=
  ∑ s ∈ univ.powerset.filter (fun s : Finset (Fin N) => s.Nonempty),
    X ^ (s.card - 1) * C (∏ i ∈ univ.filter (fun i => i ∉ s), a i ^ 2)

lemma pp_eq (a : Fin N → K) : pp a = X * qq a + C ((∏ i, a i) ^ 2) := by
  classical
  unfold pp qq
  rw [Finset.prod_add, ← Finset.sum_filter_add_sum_filter_not _ Finset.Nonempty,
    Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro s hs
    have h : 0 < s.card := Finset.card_pos.mpr (Finset.mem_filter.mp hs).2
    have he : s.card = (s.card - 1) + 1 := by omega
    have hf : (univ \ s) = univ.filter (fun i => i ∉ s) := by ext; simp
    rw [Finset.prod_const, hf, ← map_prod, ← mul_assoc, mul_comm X, ← pow_succ, ← he]
  · rw [Finset.sum_eq_single ∅]
    · simp only [Finset.prod_empty, Finset.sdiff_empty, one_mul, ← map_prod, ← Finset.prod_pow]
    · intro s hs hne
      exact ((Finset.mem_filter.mp hs).2 (Finset.nonempty_iff_ne_empty.mpr hne)).elim
    · simp

lemma qeval (a : Fin N → K) (z : K) : (qq a).eval z = Q_D a z := by
  simp only [qq, Q_D, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]

lemma qder (a : Fin N → K) (z : K) : (qq a).derivative.eval z = dQ_D_dz a z := by
  unfold qq dQ_D_dz
  simp only [Polynomial.derivative_sum, Polynomial.derivative_mul, Polynomial.derivative_C,
    mul_zero, add_zero, Polynomial.derivative_X_pow, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  apply Finset.sum_congr rfl
  intro s _
  congr 2

lemma peval (a : Fin N → K) (z : K) :
    (∏ i, (z + a i ^ 2)) = z * Q_D a z + (∏ i, a i) ^ 2 := by
  simpa only [pp, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, qeval] using congrArg (Polynomial.eval z) (pp_eq a)

lemma pder (a : Fin N → K) (z : K) :
    (∑ i, ∏ j ∈ univ.erase i, (z + a j ^ 2)) = Q_D a z + z * dQ_D_dz a z := by
  have h := congrArg (fun p : K[X] => p.derivative.eval z) (pp_eq a)
  simpa only [pp, Polynomial.derivative_prod_finset, Polynomial.derivative_add,
    Polynomial.derivative_X_add_C, Polynomial.derivative_C, Polynomial.derivative_mul,
    Polynomial.derivative_X, mul_one, one_mul, add_zero, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_finsetSum, qeval, qder] using h

lemma dSurface (a : Fin N → K) (h2 : (2 : K) ≠ 0) :
    IsSingular_D a ↔ ∃ i j : Fin N, i ≠ j ∧ a i ^ 2 = a j ^ 2 := by
  constructor
  · rintro ⟨x, y, z, hw, hx, hy, hz⟩
    have hx0 := (mul_eq_zero.mp hx).resolve_left h2
    have hy' : y * z = ∏ i, a i := by
      apply mul_left_cancel₀ h2
      linear_combination hy
    have hq : Q_D a z = -(y ^ 2 * z) := by
      simp only [W_D, hx0, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hw
      linear_combination -hw + 2 * y * hy'
    obtain ⟨i, j, hij, hi, hj⟩ := (doubleRoots (fun i => z + a i ^ 2)).mp
      ⟨by rw [peval, hq, ← hy']; ring, by rw [pder, hq, ← sub_eq_zero.mp hz]; ring⟩
    exact ⟨i, j, hij, by linear_combination hi - hj⟩
  · rintro ⟨i, j, hij, ha⟩
    let z := -(a i ^ 2)
    let s := (univ.erase i : Finset (Fin N)).erase j
    let r := ∏ k ∈ s, a k
    have hj : j ∈ (univ : Finset (Fin N)).erase i := by simp [hij.symm]
    have hp : (∏ k, a k) = a i * a j * r := by
      rw [← Finset.mul_prod_erase _ _ (mem_univ i), ← Finset.mul_prod_erase _ _ hj, mul_assoc]
    have hroots := (doubleRoots (fun k => z + a k ^ 2)).mpr
      ⟨i, j, hij, by simp [z], by simp [z, ha]⟩
    obtain ⟨y, hy, hy2⟩ : ∃ y : K, y * z = ∏ k, a k ∧ y ^ 2 = r ^ 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with hh | hh
      · refine ⟨-r, ?_, by ring⟩
        rw [hp, ← hh]
        dsimp [z]
        ring
      · refine ⟨r, ?_, rfl⟩
        have hneg : a j = -a i := by rw [hh, neg_neg]
        rw [hp, hneg]
        dsimp [z]
        ring
    have hdiff : Q_D a z + z * dQ_D_dz a z = 0 := (pder a z).symm.trans hroots.2
    have hq : Q_D a z = -(y ^ 2 * z) := by
      by_cases hz : z = 0
      · rw [hz, zero_mul, add_zero] at hdiff
        simpa [hz] using hdiff
      · apply mul_left_cancel₀ hz
        have he := (peval a z).symm.trans hroots.1
        rw [← hy] at he
        linear_combination he
    have hd : dQ_D_dz a z = y ^ 2 := by
      by_cases hz : z = 0
      · have hi0 : a i = 0 := by
          have : a i ^ 2 = 0 := by simpa [z] using hz
          simpa [pow_two] using this
        have hj0 : a j = 0 := by
          have : a j ^ 2 = 0 := by simp [← ha, hi0]
          simpa [pow_two] using this
        let p : K[X] := ∏ k ∈ s, (X + C (a k ^ 2))
        have hpoly : pp a = X * (X * p) := by
          unfold pp
          rw [← Finset.mul_prod_erase _ _ (mem_univ i), ← Finset.mul_prod_erase _ _ hj]
          simp [hi0, hj0, p, s]
        have hqq : qq a = X * p := by
          apply mul_left_cancel₀ Polynomial.X_ne_zero
          rw [← hpoly, pp_eq, hp]
          simp [hi0]
        rw [hz, ← qder, hqq, Polynomial.derivative_mul, hy2]
        simp [p, r, Polynomial.eval_prod, Finset.prod_pow]
      · apply mul_left_cancel₀ hz
        rw [hq] at hdiff
        linear_combination hdiff
    refine ⟨0, y, z, ?_, by simp, ?_, sub_eq_zero.mpr hd.symm⟩
    · unfold W_D
      rw [hq, ← hy]
      ring
    · rw [← hy]
      ring

end OMA.P_mo_69772

open OMA.P_mo_69772

theorem OMA.solution : type_of% @OMA.S_mo_69772.main := by
  classical
  intro K _ _ h2
  constructor
  · intro N a
    refine ⟨?_, by simp [W_A], ?_, ?_⟩
    · intro σ x₁ x₂ x₃
      simp only [W_A, Function.comp_apply]
      rw [σ.prod_comp univ (fun i => x₁ - a i) (by simp)]
    · constructor
      · rintro ⟨x, y, z, hw, hd, hy, hz⟩
        have hp : (∏ i, (x - a i)) = 0 := by
          simpa [W_A, (mul_eq_zero.mp hy).resolve_left h2,
            (mul_eq_zero.mp hz).resolve_left h2] using hw
        obtain ⟨i, j, hij, hi, hj⟩ := (doubleRoots (fun i => x - a i)).mp ⟨hp, hd⟩
        exact ⟨i, j, hij, by linear_combination hj - hi⟩
      · rintro ⟨i, j, hij, ha⟩
        obtain ⟨hp, hd⟩ := (doubleRoots (fun k => a i - a k)).mpr
          ⟨i, j, hij, sub_self _, sub_eq_zero.mpr ha⟩
        exact ⟨a i, 0, 0, by simp [W_A, hp], hd, by simp, by simp⟩
    · intro m
      constructor
      · rintro ⟨x, y, z, t, hw, _, hy, hz, hx⟩
        have hx' : x = m := sub_eq_zero.mp hx
        have hp : (∏ i, (m - a i)) = 0 := by
          simpa [F_A_fund, W_A, X_A_fund, hx', (mul_eq_zero.mp hy).resolve_left h2,
            (mul_eq_zero.mp hz).resolve_left h2] using hw
        obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
        exact ⟨i, (sub_eq_zero.mp hi).symm⟩
      · rintro ⟨i, hi⟩
        have hp : (∏ k, (m - a k)) = 0 :=
          Finset.prod_eq_zero (mem_univ i) (by simp [hi])
        exact ⟨m, 0, 0, -dW_A_dx₁ a m, by simp [F_A_fund, W_A, X_A_fund, hp],
          by simp, by simp, by simp, by simp [X_A_fund]⟩
  · intro N hN a
    refine ⟨?_, ?_, dSurface a h2, ?_⟩
    · intro σ ε hε hp x y z
      let b : Fin N → K := fun i => ε i * a (σ i)
      have hb : ∀ i, b i ^ 2 = a (σ i) ^ 2 := fun i => by simp [b, mul_pow, hε]
      have he : (∏ i, b i) = ∏ i, a i := by
        unfold b
        rw [Finset.prod_mul_distrib, hp, one_mul, σ.prod_comp univ a (by simp)]
      have hq : qq b = qq a := by
        apply mul_left_cancel₀ Polynomial.X_ne_zero
        have hf : pp b = pp a := by
          unfold pp
          simp_rw [hb]
          exact σ.prod_comp univ (fun i => X + C (a i ^ 2)) (by simp)
        rw [pp_eq b, pp_eq a, he] at hf
        exact add_right_cancel hf
      have hz := congrArg (Polynomial.eval z) hq
      change W_D b x y z = _
      simp [W_D, he, qeval] at hz ⊢
      rw [hz]
    · intro x y z
      let b : Fin N → K := fun _ => 0
      have hp : (∏ i, b i) = 0 := Finset.prod_eq_zero
        (mem_univ (⟨0, by omega⟩ : Fin N)) rfl
      have he : N = (N - 1) + 1 := by omega
      have hq : qq b = X ^ (N - 1) := by
        apply mul_left_cancel₀ Polynomial.X_ne_zero
        have hf := pp_eq b
        rw [hp, zero_pow (by decide : (2 : ℕ) ≠ 0), map_zero, add_zero] at hf
        rw [← hf]
        simp [pp, b, ← pow_succ', ← he]
      have hz := congrArg (Polynomial.eval z) hq
      change W_D b x y z = _
      simp only [W_D, hp, mul_zero, sub_zero]
      simpa only [qeval, Polynomial.eval_pow, Polynomial.eval_X] using
        congrArg (fun v : K => x ^ 2 + y ^ 2 * z - v) hz
    · intro m hm
      obtain ⟨u, hu⟩ := hm
      let z := -(m ^ 2)
      have hz : z ≠ 0 := by
        have h : m ≠ 0 := by intro hh; simp [hh] at hu
        simp [z, h]
      constructor
      · rintro ⟨x, y, w, t, hw, hx, hy, _, hmass⟩
        have hwz : w = z := eq_neg_of_add_eq_zero_left hmass
        subst w
        have hy' : y * z = ∏ i, a i := by
          apply mul_left_cancel₀ h2
          linear_combination hy
        have hq : Q_D a z = -(y ^ 2 * z) := by
          have h : W_D a 0 y z = 0 := by
            simpa [F_D_vec, hmass, (mul_eq_zero.mp hx).resolve_left h2] using hw
          simp [W_D] at h
          linear_combination -h + 2 * y * hy'
        have hp : (∏ i, (z + a i ^ 2)) = 0 := by rw [peval, hq, ← hy']; ring
        obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
        refine ⟨i, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
        dsimp [z] at hi
        linear_combination hi
      · rintro ⟨i, hi⟩
        have hi' := sq_eq_sq_iff_eq_or_eq_neg.mpr hi
        have hp : (∏ k, (z + a k ^ 2)) = 0 :=
          Finset.prod_eq_zero (mem_univ i) (by simp [z, hi'])
        let y := -(u ^ 2) * ∏ k, a k
        have hy : y * z = ∏ i, a i := by
          calc
            y * z = (m * u) ^ 2 * ∏ i, a i := by dsimp [y, z]; ring
            _ = _ := by rw [hu]; simp
        have hq : Q_D a z = -(y ^ 2 * z) := by
          apply mul_left_cancel₀ hz
          rw [peval, ← hy] at hp
          linear_combination hp
        refine ⟨0, y, z, -(y ^ 2 - dQ_D_dz a z), ?_, by simp, ?_, by ring,
          by simp [X_D_vec, z]⟩
        · simp [F_D_vec, X_D_vec, z, W_D, hq, ← hy]
          ring
        · rw [← hy]
          ring
