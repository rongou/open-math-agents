import OMAStatements.S_mo_244262
import Mathlib

-- Problem: mo-244262
-- Upstream: https://mathoverflow.net/questions/244262
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_244262

open OMA.S_mo_244262
open scoped BigOperators

variable {R : Type*} [CommRing R]

private def geom (m : ℕ) (x y : R) : R :=
  ∑ j : Fin (m + 1), x ^ (j : ℕ) * y ^ (m - (j : ℕ))

private theorem geom_zero (x y : R) : geom 0 x y = 1 := by
  simp [geom]

private theorem geom_succ (m : ℕ) (x y : R) :
    geom (m + 1) x y = y * geom m x y + x ^ (m + 1) := by
  rw [geom, Fin.sum_univ_castSucc, geom, Finset.mul_sum]
  simp only [Fin.val_last, tsub_self, pow_zero, mul_one, Fin.val_castSucc]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show m + 1 - (j : ℕ) = m - (j : ℕ) + 1 by omega, pow_succ]
  ring

private theorem geom_even (m : ℕ) (x y : R) :
    geom (2 * (m + 1)) x y =
      geom (m + 1) (x ^ 2) (y ^ 2) + x * y * geom m (x ^ 2) (y ^ 2) := by
  induction m with
  | zero =>
    simp [geom_succ, geom_zero]
    ring
  | succ m ih =>
    rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 1 + 1 by omega,
      geom_succ, geom_succ, ih, geom_succ (m + 1) (x ^ 2) (y ^ 2)]
    rw [show 2 * (m + 1) + 1 + 1 = 2 * (m + 1 + 1) by omega, pow_mul,
      pow_succ x (2 * (m + 1)), pow_mul]
    rw [geom_succ m (x ^ 2) (y ^ 2)]
    ring

private theorem geom_diff (m : ℕ) (u v : R) :
    (u - v) * geom m u v = u ^ (m + 1) - v ^ (m + 1) := by
  induction m with
  | zero => simp [geom_zero]
  | succ m ih =>
    rw [geom_succ, pow_succ u (m + 1), pow_succ v (m + 1)]
    calc
      _ = v * ((u - v) * geom m u v) + (u - v) * u ^ (m + 1) := by ring
      _ = _ := by rw [ih]; ring

private def altSchur (m : ℕ) (x y : R) : R :=
  ∑ b : Fin (m + 1), (-1 : R) ^ (b : ℕ) * schur2 (2 * m - (b : ℕ)) (b : ℕ) x y

private theorem altSchur_succ (m : ℕ) (x y : R) :
    altSchur (m + 1) x y = geom (2 * (m + 1)) x y - (x * y) * altSchur m x y := by
  rw [altSchur, Fin.sum_univ_succ, altSchur, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Fin.val_zero, tsub_zero, pow_zero, one_mul]
  congr 1
  · simp [schur2, geom]
  · apply Finset.sum_congr rfl
    intro b _
    change (-1 : R) ^ ((b : ℕ) + 1) *
        ((x * y) ^ ((b : ℕ) + 1) * geom (2 * (m + 1) - ((b : ℕ) + 1) - ((b : ℕ) + 1)) x y) =
      -(x * y * ((-1 : R) ^ (b : ℕ) * ((x * y) ^ (b : ℕ) *
        geom (2 * m - (b : ℕ) - (b : ℕ)) x y)))
    rw [show 2 * (m + 1) - ((b : ℕ) + 1) - ((b : ℕ) + 1) =
      2 * m - (b : ℕ) - (b : ℕ) by omega, pow_succ, pow_succ]
    ring

private theorem altSchur_eq (m : ℕ) (x y : R) :
    altSchur m x y = geom m (x ^ 2) (y ^ 2) := by
  induction m with
  | zero => simp [altSchur, schur2, geom]
  | succ m ih => rw [altSchur_succ, geom_even, ih, add_sub_cancel_right]

private theorem esymm_cons (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map,
    ← Multiset.sum_map_mul_left, add_comm]

private def roots : (n : ℕ) → (Fin n → R) → Multiset R
  | 0, _ => 0
  | n + 1, z => (z (Fin.last n)) ^ 2 ::ₘ roots n (fun i => z i.castSucc)

private theorem roots_card (n : ℕ) (z : Fin n → R) : (roots n z).card = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [roots, ih]

private theorem roots_prod {M : Type*} [CommMonoid M] (n : ℕ) (z : Fin n → R) (f : R → M) :
    ((roots n z).map f).prod = ∏ i : Fin n, f ((z i) ^ 2) := by
  induction n with
  | zero => simp [roots]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp [roots, ih, mul_comm]

private theorem esymm_roots (n : ℕ) (z : Fin n → R) (k : ℕ) :
    (roots n z).esymm k = elemSymSq n z k := by
  induction n generalizing k with
  | zero => cases k <;> simp [roots, Multiset.esymm, Multiset.powersetCard_zero_right, elemSymSq]
  | succ n ih =>
    cases k with
    | zero => simp [Multiset.esymm, elemSymSq]
    | succ k => simp only [roots, esymm_cons, elemSymSq, ih]

private theorem prod_expand (n : ℕ) (z : Fin n → R) (t : R) :
    (∏ i : Fin n, ((z i) ^ 2 - t)) =
      ∑ k ∈ Finset.range (n + 1), elemSymSq n z k * (-t) ^ (n - k) := by
  have h := congrArg (Polynomial.evalRingHom (-t))
    (Multiset.prod_X_add_C_eq_sum_esymm (roots n z))
  rw [roots_prod] at h
  simpa only [map_prod, map_sum, map_mul, map_pow, map_add, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, Polynomial.eval_C,
    roots_card, esymm_roots, sub_eq_add_neg, add_comm] using h

private theorem altSchur_reindex (m l : ℕ) (h : l = m + 1) (x y : R) :
    (∑ b : Fin l, (-1 : R) ^ (b : ℕ) * schur2 (2 * m - (b : ℕ)) (b : ℕ) x y) =
      geom m (x ^ 2) (y ^ 2) := by
  subst l
  exact altSchur_eq m x y

private theorem factor_sign {n k : ℕ} (hk : k < n) :
    (-1 : R) ^ (n - 1) * (-1) ^ k = -((-1 : R) ^ (n - k)) := by
  have hh : (-1 : R) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  rw [show n - 1 = (n - 1 - k) + k by omega, pow_add, mul_assoc, hh, mul_one,
    show n - k = (n - 1 - k) + 1 by omega, pow_succ]
  ring

theorem hp_diff (n : ℕ) (_hn : 1 ≤ n) (z : Fin n → R) (x y : R) :
    (x ^ 2 - y ^ 2) * hpClass n z x y =
      -((∏ s : Fin n, ((z s) ^ 2 - x ^ 2)) - (∏ s : Fin n, ((z s) ^ 2 - y ^ 2))) := by
  rw [prod_expand, prod_expand, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [tsub_self, pow_zero, mul_one, add_sub_add_right_eq_sub]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  rw [hpClass, Finset.mul_sum, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      -(elemSymSq n z k * (-(x ^ 2)) ^ (n - k) - elemSymSq n z k * (-(y ^ 2)) ^ (n - k)))]
  apply Finset.sum_congr rfl
  intro k _
  have hk := k.isLt
  rw [altSchur_reindex _ _ (by omega), sympChern]
  calc
    _ = ((-1 : R) ^ (n - 1) * (-1) ^ (k : ℕ)) * elemSymSq n z k *
        ((x ^ 2 - y ^ 2) * geom (n - 1 - k) (x ^ 2) (y ^ 2)) := by ring
    _ = _ := by
      rw [geom_diff, factor_sign hk, show n - 1 - k + 1 = n - k by omega]
      rw [neg_pow (x ^ 2), neg_pow (y ^ 2)]
      ring

private theorem split_prod {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid A]
    (f : ι → A) (r : ι) :
    (∏ i, f i) = f r * ∏ i, if i = r then 1 else f i := by
  calc
    _ = f r * ∏ i ∈ Finset.univ.erase r, f i :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
    _ = _ := by
      congr 1
      calc
        _ = ∏ i ∈ Finset.univ.erase r, if i = r then 1 else f i := by
          apply Finset.prod_congr rfl
          intro i hi
          simp [(Finset.mem_erase.mp hi).1]
        _ = _ := by
          have hh := Finset.prod_erase_mul Finset.univ
            (fun i => if i = r then 1 else f i) (Finset.mem_univ r)
          simpa using hh

private theorem map_elem {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (n : ℕ) (z : Fin n → A) (k : ℕ) :
    φ (elemSymSq n z k) = elemSymSq n (fun i => φ (z i)) k := by
  induction n generalizing k with
  | zero => cases k <;> simp [elemSymSq]
  | succ n ih => cases k <;> simp [elemSymSq, ih]

private theorem map_hp {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (n : ℕ) (z : Fin n → A) (x y : A) :
    φ (hpClass n z x y) = hpClass n (fun i => φ (z i)) (φ x) (φ y) := by
  simp only [hpClass, sympChern, schur2, map_mul, map_sum, map_pow, map_neg, map_one, map_elem]

theorem hp_diagonal (n : ℕ) (hn : 1 ≤ n) (z : Fin n → R) (r : Fin n) :
    hpClass n z (-z r) (z r) =
      ∏ s : Fin n, if s = r then 1 else ((z s) ^ 2 - (z r) ^ 2) := by
  let Z : Fin n → Polynomial R := fun i => Polynomial.C (z i)
  let d : Polynomial R := Polynomial.X ^ 2 - Polynomial.C ((z r) ^ 2)
  let Q : Polynomial R :=
    ∏ s : Fin n, if s = r then 1 else ((Z s) ^ 2 - Polynomial.X ^ 2)
  have fX : (∏ s : Fin n, ((Z s) ^ 2 - Polynomial.X ^ 2)) = -d * Q := by
    rw [split_prod _ r]
    simp only [d, Q, Z, map_pow]
    ring
  have fZ : (∏ s : Fin n, ((Z s) ^ 2 - (Z r) ^ 2)) = 0 := by
    rw [split_prod _ r, sub_self, zero_mul]
  have h := hp_diff n hn Z Polynomial.X (Z r)
  rw [fX, fZ, sub_zero, neg_mul, neg_neg] at h
  have hd : Polynomial.X ^ 2 - (Z r) ^ 2 = d := by simp [d, Z]
  rw [hd] at h
  have hm : d.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
  have hq : hpClass n Z Polynomial.X (Z r) = Q := by
    have hh := congrArg (fun P : Polynomial R => P /ₘ d) h
    simpa only [Polynomial.mul_divByMonic_cancel_left _ hm] using hh
  have he := congrArg (Polynomial.evalRingHom (-z r)) hq
  simp only [map_hp, Q, map_prod, apply_ite (Polynomial.evalRingHom (-z r)), map_one, map_sub, map_pow,
    Polynomial.coe_evalRingHom, Polynomial.eval_X, Z, Polynomial.eval_C, neg_sq] at he
  exact he

private theorem root_sq {K : Type*} [CommRing K] {n : ℕ}
    (z : Fin n → K) (p : Fin n × Bool) : (-pairedRoot z p) ^ 2 = (z p.1) ^ 2 := by
  rcases p with ⟨r, b⟩
  cases b <;> simp [pairedRoot]

theorem hp_offDiagonal {K : Type*} [Field K] (n : ℕ) (hn : 1 ≤ n) (z : Fin n → K)
    (p q : Fin n × Bool) (hs : (z p.1) ^ 2 ≠ (z q.1) ^ 2) :
    hpClass n z (-pairedRoot z p) (-pairedRoot z q) = 0 := by
  have h := hp_diff n hn z (-pairedRoot z p) (-pairedRoot z q)
  have hz (r : Fin n) : (∏ s : Fin n, ((z s) ^ 2 - (z r) ^ 2)) = 0 :=
    Finset.prod_eq_zero (i := r) (Finset.mem_univ _) (sub_self _)
  rw [root_sq, root_sq, hz, hz, sub_self, neg_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hs)

private theorem denominator_sq {K : Type*} [Field K] {n : ℕ}
    (z : Fin n → K) (r : Fin n) :
    (∏ k : Fin n × Bool,
      if k = (r, false) ∨ k = (r, true) then 1
      else (pairedRoot z k - pairedRoot z (r, false)) *
        (pairedRoot z k - pairedRoot z (r, true))) =
      (∏ s : Fin n, if s = r then 1 else ((z s) ^ 2 - (z r) ^ 2)) ^ 2 := by
  rw [Fintype.prod_prod_type, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro s _
  rw [Fintype.prod_bool]
  by_cases hs : s = r
  · subst s
    simp
  · simp [hs, pairedRoot]
    ring

private theorem fixed_summand {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (z : Fin n → K)
    (hz : ∀ r s : Fin n, r ≠ s → (z r) ^ 2 ≠ (z s) ^ 2) (f : K → K → K)
    (p q : Fin n × Bool) :
    (if pairLt p q then
      hpClass n z (-pairedRoot z p) (-pairedRoot z q) * f (-pairedRoot z p) (-pairedRoot z q) /
        ∏ k : Fin n × Bool,
          if k = p ∨ k = q then 1
          else (pairedRoot z k - pairedRoot z p) * (pairedRoot z k - pairedRoot z q)
     else 0) =
      if q = (p.1, true) ∧ p.2 = false then
        f (-z p.1) (z p.1) / ∏ s : Fin n, if s = p.1 then 1 else ((z s) ^ 2 - (z p.1) ^ 2)
      else 0 := by
  rcases p with ⟨r, b⟩
  rcases q with ⟨s, c⟩
  by_cases hrs : r = s
  · subst s
    cases b <;> cases c
    · simp [pairLt]
    · have hprod : (∏ s : Fin n, if s = r then 1 else ((z s) ^ 2 - (z r) ^ 2)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro s _
        by_cases hs : s = r
        · simp [hs]
        · simpa only [if_neg hs] using sub_ne_zero.mpr (hz s r hs)
      rw [if_pos (by simp [pairLt]), if_pos (by simp), denominator_sq]
      simp only [pairedRoot, Bool.false_eq_true, if_false, if_true, neg_neg]
      rw [hp_diagonal n hn, mul_comm _ (f _ _)]
      let u : K := ∏ s : Fin n, if s = r then 1 else ((z s) ^ 2 - (z r) ^ 2)
      change f (-z r) (z r) * u / u ^ 2 = f (-z r) (z r) / u
      rw [pow_two u]
      exact mul_div_mul_right _ _ hprod
    · simp [pairLt]
    · simp [pairLt]
  · have h := hp_offDiagonal n hn z (r, b) (s, c) (hz r s hrs)
    have hrq : ¬ ((s, c) = (r, true) ∧ b = false) :=
      fun hp => hrs (congrArg Prod.fst hp.1).symm
    rw [if_neg hrq]
    simp [h]

theorem hp_push {K : Type*} [Field K] (n : ℕ) (hn : 1 ≤ n) (z : Fin n → K)
    (hz : ∀ r s : Fin n, r ≠ s → (z r) ^ 2 ≠ (z s) ^ 2) (f : K → K → K) :
    grassmannPushforward z (fun x y => hpClass n z x y * f x y) = hpPushforward z f := by
  unfold grassmannPushforward hpPushforward
  simp_rw [fixed_summand hn z hz f]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_bool]
  simp

theorem hp_rank_two (z : Fin 2 → R) (x y : R) :
    hpClass 2 z x y =
      -schur2 2 0 x y + schur2 1 1 x y + 0 * schur2 1 0 x y -
        sympChern 2 z 1 * schur2 0 0 x y ∧
    sympChern 2 z 1 = -((z 0) ^ 2 + (z 1) ^ 2) := by
  constructor
  · have hc : sympChern 2 z 0 = 1 := by simp [sympChern, elemSymSq]
    unfold hpClass
    rw [Fin.sum_univ_two]
    norm_num [Fin.sum_univ_two, Fin.sum_univ_one, hc]
    change -(sympChern 2 z 1 * schur2 0 0 x y) +
      -(∑ j : Fin 2, (-1 : R) ^ (j : ℕ) * schur2 (2 - (j : ℕ)) (j : ℕ) x y) = _
    rw [Fin.sum_univ_two]
    norm_num
    ring
  · simp [sympChern, elemSymSq, add_comm]

private theorem schur20 (x y : R) : schur2 2 0 x y = x ^ 2 + x * y + y ^ 2 := by
  norm_num [schur2, Fin.sum_univ_succ]
  ring

private theorem schur11 (x y : R) : schur2 1 1 x y = x * y := by
  norm_num [schur2, Fin.sum_univ_succ]

private theorem schur10 (x y : R) : schur2 1 0 x y = x + y := by
  norm_num [schur2, Fin.sum_univ_succ]
  ring

private theorem schur00 (x y : R) : schur2 0 0 x y = 1 := by
  norm_num [schur2, Fin.sum_univ_succ]

theorem hp_rank_two_unique {K : Type*} [Field K] (z : Fin 2 → K)
    (htwo : (2 : K) ≠ 0) (hdiff : (z 0) ^ 2 ≠ (z 1) ^ 2)
    (a2 a11 a1 a0 : K)
    (h : ∀ p q : Fin 2 × Bool, pairLt p q = true →
      a2 * schur2 2 0 (-pairedRoot z p) (-pairedRoot z q) +
      a11 * schur2 1 1 (-pairedRoot z p) (-pairedRoot z q) +
      a1 * schur2 1 0 (-pairedRoot z p) (-pairedRoot z q) +
      a0 * schur2 0 0 (-pairedRoot z p) (-pairedRoot z q) =
      hpClass 2 z (-pairedRoot z p) (-pairedRoot z q)) :
    a2 = -1 ∧ a11 = 1 ∧ a1 = 0 ∧ a0 = -sympChern 2 z 1 := by
  let A := a2 + 1
  let B := a11 - 1
  let D := a0 + sympChern 2 z 1
  let E (x y : K) := A * (x ^ 2 + x * y + y ^ 2) + B * (x * y) + a1 * (x + y) + D
  have he (p q : Fin 2 × Bool) (hpq : pairLt p q = true) :
      E (-pairedRoot z p) (-pairedRoot z q) = 0 := by
    have hh := h p q hpq
    rw [(hp_rank_two z _ _).1] at hh
    simp only [schur20, schur11, schur10, schur00] at hh
    dsimp [E, A, B, D]
    linear_combination hh
  have hd (r : Fin 2) : (A - B) * (z r) ^ 2 + D = 0 := by
    have hh := he (r, false) (r, true) (by simp [pairLt])
    simp only [pairedRoot, Bool.false_eq_true, if_false, if_true, neg_neg, E] at hh
    linear_combination hh
  have hab : A = B := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp (show (A - B) * ((z 0) ^ 2 - (z 1) ^ 2) = 0 by
      linear_combination hd 0 - hd 1)).resolve_right (sub_ne_zero.mpr hdiff)
  have hd0 : D = 0 := by simpa [hab] using hd 0
  have hsum : z 0 + z 1 ≠ 0 := by
    intro hz
    apply hdiff
    linear_combination (z 0 - z 1) * hz
  have hcross : pairLt ((0 : Fin 2), true) (1, true) = true := by decide
  have hcross' : pairLt ((0 : Fin 2), false) (1, false) = true := by decide
  have hpos := he (0, true) (1, true) hcross
  have hneg := he (0, false) (1, false) hcross'
  simp only [pairedRoot, Bool.false_eq_true, if_false, if_true, neg_neg, E, ← hab, hd0] at hpos hneg
  have hp : A * (z 0 + z 1) + a1 = 0 := by
    refine (mul_eq_zero.mp (show (z 0 + z 1) * (A * (z 0 + z 1) + a1) = 0 by
      linear_combination hpos)).resolve_left hsum
  have hm : A * (z 0 + z 1) - a1 = 0 := by
    refine (mul_eq_zero.mp (show (z 0 + z 1) * (A * (z 0 + z 1) - a1) = 0 by
      linear_combination hneg)).resolve_left hsum
  have ha1 : a1 = 0 :=
    (mul_eq_zero.mp (show (2 : K) * a1 = 0 by linear_combination hp - hm)).resolve_left htwo
  have ha : A = 0 :=
    (mul_eq_zero.mp (show A * (z 0 + z 1) = 0 by simpa [ha1] using hp)).resolve_right hsum
  have hb : B = 0 := hab.symm.trans ha
  exact ⟨eq_neg_of_add_eq_zero_left ha, sub_eq_zero.mp hb, ha1, eq_neg_of_add_eq_zero_left hd0⟩

end OMA.Aux_mo_244262

theorem OMA.solution : type_of% @OMA.S_mo_244262.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ n hn z x y => OMA.Aux_mo_244262.hp_diff n hn z x y
  · exact fun _ _ n hn z r => OMA.Aux_mo_244262.hp_diagonal n hn z r
  · exact fun _ _ n hn z p q _ hs => OMA.Aux_mo_244262.hp_offDiagonal n hn z p q hs
  · exact fun _ _ n hn z hz f => OMA.Aux_mo_244262.hp_push n hn z hz f
  · exact fun _ _ z x y => OMA.Aux_mo_244262.hp_rank_two z x y
  · exact fun _ _ z htwo _ _ hdiff a2 a11 a1 a0 h =>
      OMA.Aux_mo_244262.hp_rank_two_unique z htwo hdiff a2 a11 a1 a0 h

