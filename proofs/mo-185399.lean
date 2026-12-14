import OMAStatements.S_mo_185399
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

open OMA.S_mo_185399

namespace OMA.P_mo_185399

section Part1

variable {R : Type*} [CommRing R] {r : ℕ}

private lemma simpleCoroot_eq_bracket (i : Fin r) :
    simpleCoroot (R := R) i =
      rootVec i.castSucc i.succ * rootVec i.succ i.castSucc -
      rootVec i.succ i.castSucc * rootVec i.castSucc i.succ := by
  simp [simpleCoroot, rootVec, Matrix.single_mul_single_same]

private lemma corootDual_simpleCoroot (i j : Fin r) :
    corootDual i (simpleCoroot (R := R) j) = if i = j then 1 else 0 := by
  unfold corootDual
  have hterm : ∀ k : Fin (r + 1),
      (if k.val ≤ i.val then simpleCoroot (R := R) j k k else 0) =
      (if k = j.castSucc ∧ k.val ≤ i.val then (1 : R) else 0) -
      (if k = j.succ ∧ k.val ≤ i.val then (1 : R) else 0) := by
    intro k
    unfold simpleCoroot rootVec
    have hjs : j.castSucc ≠ j.succ := fun h => by
      have hv := congrArg Fin.val h
      simp at hv
    simp only [Matrix.sub_apply, Matrix.single_apply]
    by_cases hk : k.val ≤ i.val <;> by_cases h1 : k = j.castSucc <;>
      by_cases h2 : k = j.succ <;> simp [hk, h1, h2, hjs, hjs.symm, eq_comm] <;>
      split_ifs <;> simp
  simp_rw [hterm, Finset.sum_sub_distrib]
  have s1 : (∑ k : Fin (r + 1), if k = j.castSucc ∧ k.val ≤ i.val then (1 : R) else 0) =
      if j.val ≤ i.val then 1 else 0 := by
    rw [Finset.sum_eq_single j.castSucc]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  have s2 : (∑ k : Fin (r + 1), if k = j.succ ∧ k.val ≤ i.val then (1 : R) else 0) =
      if j.val + 1 ≤ i.val then 1 else 0 := by
    rw [Finset.sum_eq_single j.succ]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [s1, s2]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hle : j.val ≤ i.val
    · have hlt : j.val + 1 ≤ i.val := by omega
      simp [hij, hle, hlt]
    · have hnot : ¬ (j.val + 1 ≤ i.val) := by omega
      simp [hij, hle, hnot]

private lemma corootDual_rootVec (i : Fin r) (a b : Fin (r + 1)) (hab : a ≠ b) :
    corootDual i (rootVec (R := R) a b) = 0 := by
  unfold corootDual rootVec
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with hj
  · simp only [Matrix.single_apply]
    split_ifs with h
    · exact False.elim (hab (h.1.trans h.2.symm))
    · rfl
  · rfl

private lemma rootDual_simpleCoroot (a b : Fin (r + 1)) (j : Fin r) (hab : a ≠ b) :
    rootDual a b (simpleCoroot (R := R) j) = 0 := by
  unfold rootDual simpleCoroot rootVec
  simp only [Matrix.sub_apply, Matrix.single_apply]
  split_ifs with h1 h2 h2
  · exact False.elim (hab (h1.1.symm.trans h1.2))
  · exact False.elim (hab (h1.1.symm.trans h1.2))
  · exact False.elim (hab (h2.1.symm.trans h2.2))
  · simp

private lemma rootDual_rootVec (a b c d : Fin (r + 1)) :
    rootDual a b (rootVec (R := R) c d) = if a = c ∧ b = d then 1 else 0 := by
  simp [rootDual, rootVec, Matrix.single_apply, eq_comm]

private lemma diagWeight_corootDual (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hX : Matrix.trace X = 0) (j : Fin (r + 1)) :
    diagWeight (fun i => corootDual i X) j = X j j := by
  unfold diagWeight corootDual
  by_cases hj : j.val < r
  · by_cases hj0 : 0 < j.val
    · simp only [hj, hj0, ↓reduceDIte]
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j]
      · have hlt : ¬ (j.val ≤ j.val - 1) := by omega
        simp [hlt]
      · intro k _ hkj
        have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        by_cases hk : k.val ≤ j.val
        · have hk1 : k.val ≤ j.val - 1 := by omega
          simp [hk, hk1]
        · have hk1 : ¬ (k.val ≤ j.val - 1) := by omega
          simp [hk, hk1]
      · simp
    · have hjz : j.val = 0 := by omega
      simp only [hj, hj0, ↓reduceDIte, sub_zero]
      rw [Finset.sum_eq_single j]
      · simp [hjz]
      · intro k _ hkj
        have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        split_ifs with hk
        · exact False.elim (by
            have hk' : k.val ≤ j.val := by simpa using hk
            omega)
        · rfl
      · simp
  · have hjr : j.val = r := by omega
    by_cases hj0 : 0 < j.val
    · simp only [hj, hj0, ↓reduceDIte, zero_sub]
      have htr : ∑ k : Fin (r + 1), X k k = 0 := hX
      have hsplit : (∑ k : Fin (r + 1), X k k) =
          X j j + ∑ k : Fin (r + 1), if k.val ≤ j.val - 1 then X k k else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        congr 1
        rw [← Finset.sum_filter]
        congr 1
        ext k
        simp only [Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        constructor
        · intro hkne
          have : k.val ≠ j.val := fun h => hkne (Fin.ext h)
          omega
        · intro hk h
          subst h
          omega
      rw [hsplit] at htr
      exact neg_eq_of_add_eq_zero_right (add_comm (X j j) _ ▸ htr)
    · have hr0 : r = 0 := by omega
      have hjz : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      simp only [hj, hj0, ↓reduceDIte, sub_self]
      have htr : ∑ k : Fin (r + 1), X k k = 0 := hX
      rw [Finset.sum_eq_single j] at htr
      · exact htr.symm
      · intro k _ hkj
        exfalso
        apply hkj
        ext
        omega
      · simp

private lemma rootSpace_expansion (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hX : Matrix.trace X = 0) :
    X = (∑ i : Fin r, corootDual i X • simpleCoroot i) +
        ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
          if a ≠ b then rootDual a b X • rootVec a b else 0 := by
  ext u v
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hoff : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
      (if a ≠ b then rootDual a b X • rootVec (R := R) a b else 0) u v) =
      if u ≠ v then X u v else 0 := by
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · by_cases huv : u = v <;> simp [huv, rootDual, rootVec, Matrix.single_apply]
      · intro b _ hbv
        by_cases hub : u = b <;> simp [hub, rootVec, Matrix.single_apply, hbv]
      · simp
    · intro a _ hau
      apply Finset.sum_eq_zero
      intro b _
      by_cases hab : a = b <;> simp [hab, rootVec, Matrix.single_apply, hau]
    · simp
  have hdiag : (∑ i : Fin r, corootDual i X * simpleCoroot (R := R) i u v) =
      if u = v then X u u else 0 := by
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, simpleCoroot, rootVec, Matrix.sub_apply, Matrix.single_apply]
      have hsplit : (∑ i : Fin r, corootDual i X *
          ((if i.castSucc = u ∧ i.castSucc = u then (1 : R) else 0) -
           (if i.succ = u ∧ i.succ = u then 1 else 0))) =
          (∑ i : Fin r, if i.castSucc = u then corootDual i X else 0) -
          (∑ i : Fin r, if i.succ = u then corootDual i X else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : i.castSucc = u <;> by_cases h2 : i.succ = u <;> simp [h1, h2]
      rw [hsplit]
      have s1 : (∑ i : Fin r, if i.castSucc = u then corootDual i X else 0) =
          if hu : u.val < r then corootDual ⟨u.val, hu⟩ X else 0 := by
        by_cases hu : u.val < r
        · simp only [hu, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨u.val, hu⟩]
          · simp [Fin.ext_iff]
          · intro i _ hi
            have hne : i.castSucc ≠ u := fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))
            simp [hne]
          · simp
        · simp only [hu, ↓reduceDIte]
          apply Finset.sum_eq_zero
          intro i _
          have hne : i.castSucc ≠ u := fun h => hu (by rw [← congrArg Fin.val h]; exact i.isLt)
          simp [hne]
      have s2 : (∑ i : Fin r, if i.succ = u then corootDual i X else 0) =
          if hu0 : 0 < u.val then corootDual ⟨u.val - 1, by omega⟩ X else 0 := by
        by_cases hu0 : 0 < u.val
        · simp only [hu0, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨u.val - 1, by omega⟩]
          · have : (⟨u.val - 1, by omega⟩ : Fin r).succ = u := by
              ext; simp; omega
            simp [this]
          · intro i _ hi
            have hne : i.succ ≠ u := by
              intro h
              apply hi
              ext
              have hv := congrArg Fin.val h
              simp at hv ⊢
              omega
            simp [hne]
          · simp
        · simp only [hu0, ↓reduceDIte]
          apply Finset.sum_eq_zero
          intro i _
          have hne : i.succ ≠ u := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
            omega
          simp [hne]
      rw [s1, s2]
      exact diagWeight_corootDual X hX u
    · simp only [huv, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro i _
      simp only [simpleCoroot, rootVec, Matrix.sub_apply, Matrix.single_apply]
      by_cases h1 : i.castSucc = u ∧ i.castSucc = v
      · exact False.elim (huv (h1.1.symm.trans h1.2))
      · by_cases h2 : i.succ = u ∧ i.succ = v
        · exact False.elim (huv (h2.1.symm.trans h2.2))
        · simp [h1, h2]
  rw [hdiag, hoff]
  by_cases huv : u = v <;> simp [huv]

private lemma eq_coordMatrix (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hX : Matrix.trace X = 0) :
    X = coordMatrix (fun i => corootDual i X) (fun a b => rootDual a b X) := by
  ext a b
  simp only [coordMatrix, Matrix.of_apply, rootDual]
  split_ifs with h
  · subst h
    exact (diagWeight_corootDual X hX a).symm
  · rfl

end Part1

section Part2

variable {R : Type*} [CommRing R]

private lemma pow_succ_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (k : ℕ) (a b : Fin n) :
    (M ^ (k + 1)) a b =
      ∑ w : Fin (k + 1) → Fin n,
        if w 0 = a then
          (∏ t : Fin k, M (w t.castSucc) (w t.succ)) * M (w ⟨k, Nat.lt_succ_self k⟩) b
        else 0 := by
  induction k generalizing a with
  | zero =>
    simp only [zero_add, pow_one, Fin.prod_univ_zero, one_mul]
    rw [Finset.sum_eq_single (fun _ => a)]
    · simp
    · intro w _ hw
      have hne : w 0 ≠ a := fun h => hw (funext fun t => by fin_cases t; exact h)
      simp [hne]
    · simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    have hsplit : ∀ c : Fin n,
        M a c * (∑ w : Fin (k + 1) → Fin n,
          if w 0 = c then
            (∏ t : Fin k, M (w t.castSucc) (w t.succ)) *
              M (w ⟨k, Nat.lt_succ_self k⟩) b
          else 0) =
        ∑ w : Fin (k + 1) → Fin n,
          if w 0 = c then
            M a (w 0) * (∏ t : Fin k, M (w t.castSucc) (w t.succ)) *
              M (w ⟨k, Nat.lt_succ_self k⟩) b
          else 0 := by
      intro c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hcollapse : (∑ w : Fin (k + 1) → Fin n, ∑ c : Fin n,
        if w 0 = c then
          M a (w 0) * (∏ t : Fin k, M (w t.castSucc) (w t.succ)) *
            M (w ⟨k, Nat.lt_succ_self k⟩) b
        else 0) =
        ∑ w : Fin (k + 1) → Fin n,
          M a (w 0) * (∏ t : Fin k, M (w t.castSucc) (w t.succ)) *
            M (w ⟨k, Nat.lt_succ_self k⟩) b := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single (w 0)]
      · simp
      · intro c _ hcw
        simp [hcw.symm]
      · simp
    rw [hcollapse]
    symm
    let e : (Fin (k + 2) → Fin n) ≃ Fin n × (Fin (k + 1) → Fin n) :=
      { toFun := fun w => (w 0, fun t => w t.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by
          ext t
          cases t using Fin.cases with
          | zero => rfl
          | succ t => rfl
        right_inv := fun p => by
          ext
          · rfl
          · rfl }
    rw [Fintype.sum_equiv e _ (fun p =>
        if p.1 = a then
          M p.1 (p.2 0) * (∏ t : Fin k, M (p.2 t.castSucc) (p.2 t.succ)) *
            M (p.2 ⟨k, Nat.lt_succ_self k⟩) b
        else 0)]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa
        apply Finset.sum_eq_zero
        intro w _
        simp [hxa]
      · simp
    · intro w
      simp only [e, Equiv.coe_fn_mk, Fin.isValue]
      split_ifs with hw0
      · congr 1
        rw [Fin.prod_univ_succ]
        simp [Fin.succ_zero_eq_one, Fin.castSucc_zero]
      · rfl

private lemma trace_pow_succ_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    Matrix.trace (M ^ (k + 1)) =
      ∑ w : Fin (k + 1) → Fin n,
        ∏ t : Fin (k + 1),
          M (w t) (w ⟨(t.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) := by
  unfold Matrix.trace Matrix.diag
  simp_rw [pow_succ_entry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (w 0)]
  · simp only [↓reduceIte]
    symm
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_
      have hidx : (⟨(t.castSucc.val + 1) % (k + 1),
          Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) = t.succ := by
        ext
        simp [Nat.mod_eq_of_lt t.isLt]
      rw [hidx]
    · have hidx : (⟨((Fin.last k).val + 1) % (k + 1),
          Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) = 0 := by
        ext
        simp
      rw [hidx]
      rfl
  · intro a _ haw
    simp [haw.symm]
  · simp

private lemma trace_closedWalkPoly {r : ℕ} (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hX : Matrix.trace X = 0) (k : ℕ) :
    Matrix.trace (X ^ (k + 1)) =
      closedWalkPoly k (fun i => corootDual i X) (fun a b => rootDual a b X) := by
  unfold closedWalkPoly
  rw [← eq_coordMatrix X hX]
  exact trace_pow_succ_eq X k

private lemma units_conj_pow {n : ℕ} (g : (Matrix (Fin n) (Fin n) R)ˣ)
    (X : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (g.val * X * g.inv) ^ k = g.val * X ^ k * g.inv := by
  induction k with
  | zero =>
    simp [g.val_inv]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      (g.val * X ^ k * g.inv) * (g.val * X * g.inv)
          = g.val * X ^ k * (g.inv * g.val) * X * g.inv := by simp only [Matrix.mul_assoc]
      _ = g.val * (X ^ k * X) * g.inv := by
          rw [g.inv_val, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

private lemma trace_units_conj_pow {n : ℕ} (g : (Matrix (Fin n) (Fin n) R)ˣ)
    (X : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    Matrix.trace ((g.val * X * g.inv) ^ k) = Matrix.trace (X ^ k) := by
  rw [units_conj_pow, Matrix.trace_mul_cycle, g.inv_val, Matrix.one_mul]

private lemma trace_ad_invariance {n : ℕ} (X Y : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    Matrix.trace (∑ j : Fin (k + 1), X ^ j.val * (Y * X - X * Y) * X ^ (k - j.val)) = 0 := by
  rw [Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
  have t1 : Matrix.trace (X ^ j.val * (Y * X) * X ^ (k - j.val)) =
      Matrix.trace (X ^ (k + 1) * Y) := by
    have hassoc : X ^ j.val * (Y * X) * X ^ (k - j.val) =
        (X ^ j.val * Y) * (X * X ^ (k - j.val)) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_comm]
    have hpow : X * X ^ (k - j.val) * (X ^ j.val * Y) = X ^ (k + 1) * Y := by
      have hk : 1 + (k - j.val) + j.val = k + 1 := by omega
      calc
        X * X ^ (k - j.val) * (X ^ j.val * Y)
            = (X ^ 1 * X ^ (k - j.val) * X ^ j.val) * Y := by
              simp only [pow_one, Matrix.mul_assoc]
        _ = X ^ (1 + (k - j.val) + j.val) * Y := by
              rw [← pow_add, ← pow_add]
        _ = X ^ (k + 1) * Y := by rw [hk]
    rw [hpow]
  have t2 : Matrix.trace (X ^ j.val * (X * Y) * X ^ (k - j.val)) =
      Matrix.trace (X ^ (k + 1) * Y) := by
    have hassoc : X ^ j.val * (X * Y) * X ^ (k - j.val) =
        (X ^ j.val * X) * Y * X ^ (k - j.val) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_cycle]
    have hk : (k - j.val) + j.val + 1 = k + 1 := by omega
    have hpow : X ^ (k - j.val) * (X ^ j.val * X) * Y = X ^ (k + 1) * Y := by
      calc
        X ^ (k - j.val) * (X ^ j.val * X) * Y
            = (X ^ (k - j.val) * X ^ j.val * X ^ 1) * Y := by
              simp only [pow_one, Matrix.mul_assoc]
        _ = X ^ ((k - j.val) + j.val + 1) * Y := by
              rw [← pow_add, ← pow_add]
        _ = X ^ (k + 1) * Y := by rw [hk]
    rw [hpow]
  rw [t1, t2, sub_self]

end Part2

section Part3

variable {R : Type*} [CommRing R] {r : ℕ}

private lemma diagWeight_eq_sum (h : Fin r → R) (a : Fin (r + 1)) :
    diagWeight h a =
      ∑ i : Fin r, ((if i.castSucc = a then (1 : R) else 0) -
        (if i.succ = a then 1 else 0)) * h i := by
  unfold diagWeight
  have hsplit : (∑ i : Fin r, ((if i.castSucc = a then (1 : R) else 0) -
      (if i.succ = a then 1 else 0)) * h i) =
      (∑ i : Fin r, if i.castSucc = a then h i else 0) -
      (∑ i : Fin r, if i.succ = a then h i else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : i.castSucc = a <;> by_cases h2 : i.succ = a <;> simp [h1, h2]
  rw [hsplit]
  congr 1
  · symm
    by_cases ha : a.val < r
    · simp only [ha, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨a.val, ha⟩]
      · simp [Fin.ext_iff]
      · intro i _ hi
        have hne : i.castSucc ≠ a := fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hne]
      · simp
    · simp only [ha, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro i _
      have hne : i.castSucc ≠ a := fun h => ha (by rw [← congrArg Fin.val h]; exact i.isLt)
      simp [hne]
  · symm
    by_cases ha0 : 0 < a.val
    · simp only [ha0, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨a.val - 1, by omega⟩]
      · have : (⟨a.val - 1, by omega⟩ : Fin r).succ = a := by ext; simp; omega
        simp [this]
      · intro i _ hi
        have hne : i.succ ≠ a := by
          intro h
          apply hi
          ext
          have hv := congrArg Fin.val h
          simp at hv ⊢
          omega
        simp [hne]
      · simp
    · simp only [ha0, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro i _
      have hne : i.succ ≠ a := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      simp [hne]

private lemma sum_diagWeight_sq (h : Fin r → R) :
    ∑ a : Fin (r + 1), diagWeight h a * diagWeight h a =
      ∑ i : Fin r, ∑ j : Fin r, cartanEntry (R := R) i j * h i * h j := by
  let c : Fin r → Fin (r + 1) → R := fun i a =>
    (if i.castSucc = a then 1 else 0) - (if i.succ = a then 1 else 0)
  have hdw : ∀ a, diagWeight h a = ∑ i : Fin r, c i a * h i := fun a => diagWeight_eq_sum h a
  simp_rw [hdw, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : (∑ i : Fin r, ∑ a : Fin (r + 1), ∑ j : Fin r, c i a * h i * (c j a * h j)) =
      ∑ i : Fin r, ∑ j : Fin r, (∑ a : Fin (r + 1), c i a * c j a) * h i * h j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 2
  have hinner : ∀ a : Fin (r + 1), c i a * c j a =
      (if i.castSucc = a ∧ j.castSucc = a then (1 : R) else 0) +
      (if i.succ = a ∧ j.succ = a then 1 else 0) -
      (if i.castSucc = a ∧ j.succ = a then 1 else 0) -
      (if i.succ = a ∧ j.castSucc = a then 1 else 0) := by
    intro a
    simp only [c]
    by_cases h1 : i.castSucc = a <;> by_cases h2 : i.succ = a <;>
      by_cases h3 : j.castSucc = a <;> by_cases h4 : j.succ = a <;>
      simp [h1, h2, h3, h4] <;> ring
  simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have s1 : (∑ a : Fin (r + 1), if i.castSucc = a ∧ j.castSucc = a then (1 : R) else 0) =
      if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i.castSucc]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : j.castSucc ≠ i.castSucc :=
            fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)).symm
        simp [hij, hne]
    · intro a _ ha
      simp [ha.symm]
    · simp
  have s2 : (∑ a : Fin (r + 1), if i.succ = a ∧ j.succ = a then (1 : R) else 0) =
      if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i.succ]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : j.succ ≠ i.succ := fun h => hij (by
          ext; have hv := congrArg Fin.val h; simp at hv; exact hv.symm)
        simp [hij, hne]
    · intro a _ ha
      simp [ha.symm]
    · simp
  have s3 : (∑ a : Fin (r + 1), if i.castSucc = a ∧ j.succ = a then (1 : R) else 0) =
      if j.val + 1 = i.val then 1 else 0 := by
    rw [Finset.sum_eq_single i.castSucc]
    · by_cases hji : j.val + 1 = i.val
      · have heq : j.succ = i.castSucc := Fin.ext hji
        simp [hji, heq]
      · have hne : j.succ ≠ i.castSucc := fun h => hji (congrArg Fin.val h)
        simp [hji, hne]
    · intro a _ ha
      simp [ha.symm]
    · simp
  have s4 : (∑ a : Fin (r + 1), if i.succ = a ∧ j.castSucc = a then (1 : R) else 0) =
      if i.val + 1 = j.val then 1 else 0 := by
    rw [Finset.sum_eq_single i.succ]
    · by_cases hij : i.val + 1 = j.val
      · have heq : j.castSucc = i.succ := Fin.ext hij.symm
        simp [hij, heq]
      · have hne : j.castSucc ≠ i.succ := fun h => hij (congrArg Fin.val h).symm
        simp [hij, hne]
    · intro a _ ha
      simp [ha.symm]
    · simp
  rw [s1, s2, s3, s4]
  unfold cartanEntry
  by_cases hij : i = j
  · subst hij
    have h1 : ¬ (i.val + 1 = i.val) := by omega
    simp [h1]
    ring
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases h1 : i.val + 1 = j.val
    · have h2 : ¬ (j.val + 1 = i.val) := by omega
      simp [hij, h1, h2]
    · by_cases h2 : j.val + 1 = i.val
      · simp [hij, h1, h2]
      · simp [hij, h1, h2]

private lemma trace_sq_formula (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hX : Matrix.trace X = 0) :
    Matrix.trace (X ^ 2) =
      (∑ i : Fin r, ∑ j : Fin r,
        cartanEntry (R := R) i j * corootDual i X * corootDual j X) +
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        if a ≠ b then rootDual a b X * rootDual b a X else 0 := by
  rw [sq, Matrix.trace_mul_comm, Matrix.trace]
  simp_rw [Matrix.diag, Matrix.mul_apply]
  have hsplit : ∀ a b : Fin (r + 1),
      X a b * X b a =
        (if a = b then X a b * X b a else 0) +
        (if a ≠ b then X a b * X b a else 0) := by
    intro a b
    by_cases h : a = b <;> simp [h]
  have hsum : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), X a b * X b a) =
      (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), if a = b then X a b * X b a else 0) +
      (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), if a ≠ b then X a b * X b a else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsplit a b
  rw [hsum]
  have hdiag : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), if a = b then X a b * X b a else 0) =
      ∑ a : Fin (r + 1), diagWeight (fun i => corootDual i X) a *
        diagWeight (fun i => corootDual i X) a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [diagWeight_corootDual X hX a]
    · intro b _ hba
      simp [hba.symm]
    · simp
  rw [hdiag, sum_diagWeight_sq]
  rfl

private lemma trace_cube_formula (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hX : Matrix.trace X = 0) :
    Matrix.trace (X ^ 3) =
      (∑ j : Fin (r + 1), diagWeight (fun i => corootDual i X) j ^ 3) +
      3 * (∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        if a ≠ b then
          diagWeight (fun i => corootDual i X) a * rootDual a b X * rootDual b a X
        else 0) +
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
        if a ≠ b ∧ b ≠ c ∧ c ≠ a then
          rootDual a b X * rootDual b c X * rootDual c a X
        else 0 := by
  have hpow3 : Matrix.trace (X ^ 3) =
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1), X a b * X b c * X c a := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', sq, Matrix.trace]
    simp_rw [Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hpow3]
  have hpart : ∀ a b c : Fin (r + 1),
      X a b * X b c * X c a =
        (if a = b ∧ b = c then X a b * X b c * X c a else 0) +
        (if a = b ∧ b ≠ c then X a b * X b c * X c a else 0) +
        (if b = c ∧ c ≠ a then X a b * X b c * X c a else 0) +
        (if c = a ∧ a ≠ b then X a b * X b c * X c a else 0) +
        (if a ≠ b ∧ b ≠ c ∧ c ≠ a then X a b * X b c * X c a else 0) := by
    intro a b c
    by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hca : c = a <;>
      simp_all
  have hsum : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
        X a b * X b c * X c a) =
      (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
        if a = b ∧ b = c then X a b * X b c * X c a else 0) +
      (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
        if a = b ∧ b ≠ c then X a b * X b c * X c a else 0) +
      (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
        if b = c ∧ c ≠ a then X a b * X b c * X c a else 0) +
      (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
        if c = a ∧ a ≠ b then X a b * X b c * X c a else 0) +
      (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
        if a ≠ b ∧ b ≠ c ∧ c ≠ a then X a b * X b c * X c a else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => hpart a b c
  rw [hsum]
  have s_diag : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
      if a = b ∧ b = c then X a b * X b c * X c a else 0) =
      ∑ j : Fin (r + 1), diagWeight (fun i => corootDual i X) j ^ 3 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp [diagWeight_corootDual X hX a]; ring
      · intro c _ hca
        simp [hca.symm]
      · simp
    · intro b _ hba
      apply Finset.sum_eq_zero
      intro c _
      simp [hba.symm]
    · simp
  have s_ab : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
      if a = b ∧ b ≠ c then X a b * X b c * X c a else 0) =
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        if a ≠ b then
          diagWeight (fun i => corootDual i X) a * rootDual a b X * rootDual b a X
        else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hac : a = c
      · subst hac; simp
      · simp [hac, diagWeight_corootDual X hX a, rootDual]
    · intro b _ hba
      apply Finset.sum_eq_zero
      intro c _
      simp [hba.symm]
    · simp
  have s_bc : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
      if b = c ∧ c ≠ a then X a b * X b c * X c a else 0) =
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        if a ≠ b then
          diagWeight (fun i => corootDual i X) a * rootDual a b X * rootDual b a X
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hinner : ∀ a : Fin (r + 1), (∑ c : Fin (r + 1),
        if b = c ∧ c ≠ a then X a b * X b c * X c a else 0) =
        if b ≠ a then
          diagWeight (fun i => corootDual i X) b * rootDual b a X * rootDual a b X
        else 0 := by
      intro a
      rw [Finset.sum_eq_single b]
      · by_cases hba : b = a
        · subst hba; simp
        · simp [hba, diagWeight_corootDual X hX b, rootDual]
          ring
      · intro c _ hcb
        simp [hcb.symm]
      · simp
    simp_rw [hinner]
  have s_ca : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
      if c = a ∧ a ≠ b then X a b * X b c * X c a else 0) =
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        if a ≠ b then
          diagWeight (fun i => corootDual i X) a * rootDual a b X * rootDual b a X
        else 0 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, diagWeight_corootDual X hX a, rootDual]
        ring
    · intro c _ hca
      simp [hca]
    · simp
  rw [s_diag, s_ab, s_bc, s_ca]
  simp only [rootDual]
  ring

end Part3

section Part4

variable {R : Type*} [CommRing R] {r : ℕ}

private lemma chevalley_restriction (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hX : Matrix.trace X = 0)
    (hCartan : ∀ a b : Fin (r + 1), a ≠ b → rootDual a b X = 0) (k : ℕ) :
    Matrix.trace (X ^ (k + 1)) =
      powerSum (k + 1) (diagWeight (fun i => corootDual i X)) := by
  have hdiag : X = Matrix.diagonal (diagWeight (fun i => corootDual i X)) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [diagWeight_corootDual X hX a]
    · simpa [rootDual, hab] using hCartan a b hab
  conv_lhs => rw [hdiag]
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private lemma permMatrix_mul_inv (σ : Equiv.Perm (Fin (r + 1))) :
    permMatrix (R := R) σ * permMatrix σ⁻¹ = 1 := by
  ext a c
  simp only [permMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ⁻¹ c)]
  · simp [eq_comm]
  · intro b _ hb
    split_ifs with h1 h2
    · exact False.elim (hb h2.symm)
    · simp
    · simp
    · simp
  · simp

private lemma permMatrix_conj_trace (σ : Equiv.Perm (Fin (r + 1)))
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (k : ℕ) :
    Matrix.trace ((permMatrix (R := R) σ * X * permMatrix σ⁻¹) ^ k) = Matrix.trace (X ^ k) := by
  let g : (Matrix (Fin (r + 1)) (Fin (r + 1)) R)ˣ :=
    ⟨permMatrix σ, permMatrix σ⁻¹, permMatrix_mul_inv σ, by
      have h := permMatrix_mul_inv (R := R) (r := r) σ⁻¹
      simpa using h⟩
  exact trace_units_conj_pow g X k

private lemma powerSum_perm (σ : Equiv.Perm (Fin (r + 1))) (d : Fin (r + 1) → R) (k : ℕ) :
    powerSum k (d ∘ σ) = powerSum k d := by
  unfold powerSum
  exact Equiv.sum_comp σ (fun j => d j ^ k)

private lemma elemSym_perm (σ : Equiv.Perm (Fin (r + 1))) (d : Fin (r + 1) → R) (k : ℕ) :
    elemSym k (d ∘ σ) = elemSym k d := by
  unfold elemSym
  refine Finset.sum_bij (fun s _ => s.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_powersetCard, Finset.subset_univ, Finset.card_map, true_and] at hs ⊢
    exact hs
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective σ.toEmbedding h
  · intro t ht
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at ht
    refine ⟨t.map σ⁻¹.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_powersetCard, Finset.subset_univ, Finset.card_map, true_and]
      exact ht
    · ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hx
        exact ⟨σ⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩
  · intro s _
    simp [Finset.prod_map]

private lemma newton_identities (d : Fin (r + 1) → R) (k : ℕ) :
    (k : R) * elemSym k d =
      ∑ m : Fin k, (-1 : R) ^ m.val *
        elemSym (k - 1 - m.val) d * powerSum (m.val + 1) d := by
  have hmv := congrArg (MvPolynomial.eval d) (MvPolynomial.mul_esymm_eq_sum (Fin (r + 1)) R k)
  have heval_esymm : ∀ n : ℕ,
      MvPolynomial.eval d (MvPolynomial.esymm (Fin (r + 1)) R n) = elemSym n d := by
    intro n
    simp [MvPolynomial.esymm, elemSym]
  have heval_psum : ∀ n : ℕ,
      MvPolynomial.eval d (MvPolynomial.psum (Fin (r + 1)) R n) = powerSum n d := by
    intro n
    simp [MvPolynomial.psum, powerSum]
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, heval_esymm,
    heval_psum] at hmv
  rw [hmv, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun m _ => (k - 1 - m.val, m.val + 1)) ?_ ?_ ?_ ?_
  · intro m _
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    refine ⟨by omega, by omega⟩
  · intro m₁ _ m₂ _ h
    ext
    have h2 := congrArg Prod.snd h
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    refine ⟨⟨a.2 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    ext <;> dsimp <;> omega
  · intro m _
    have hexp : k + 1 + (k - 1 - m.val) = 2 * (k - m.val) + m.val := by omega
    have hpow : (-1 : R) ^ (k + 1) * (-1 : R) ^ (k - 1 - m.val) = (-1 : R) ^ m.val := by
      rw [← pow_add, hexp, pow_add, pow_mul]
      norm_num
    calc
      (-1 : R) ^ m.val * elemSym (k - 1 - m.val) d * powerSum (m.val + 1) d
          = ((-1 : R) ^ (k + 1) * (-1 : R) ^ (k - 1 - m.val)) *
              elemSym (k - 1 - m.val) d * powerSum (m.val + 1) d := by rw [hpow]
      _ = (-1 : R) ^ (k + 1) *
            ((-1 : R) ^ (k - 1 - m.val) * elemSym (k - 1 - m.val) d * powerSum (m.val + 1) d) := by
          ring

end Part4

end OMA.P_mo_185399

theorem OMA.solution : type_of% @OMA.S_mo_185399.main := by
  intro R _ r
  refine ⟨⟨OMA.P_mo_185399.simpleCoroot_eq_bracket,
    OMA.P_mo_185399.corootDual_simpleCoroot,
    OMA.P_mo_185399.corootDual_rootVec,
    OMA.P_mo_185399.rootDual_simpleCoroot,
    OMA.P_mo_185399.rootDual_rootVec,
    OMA.P_mo_185399.rootSpace_expansion,
    OMA.P_mo_185399.eq_coordMatrix⟩,
    ⟨OMA.P_mo_185399.trace_closedWalkPoly,
    OMA.P_mo_185399.trace_units_conj_pow,
    OMA.P_mo_185399.trace_ad_invariance⟩,
    ⟨OMA.P_mo_185399.trace_sq_formula,
    OMA.P_mo_185399.trace_cube_formula⟩,
    ⟨OMA.P_mo_185399.chevalley_restriction,
    fun σ => ⟨OMA.P_mo_185399.permMatrix_mul_inv σ,
      OMA.P_mo_185399.permMatrix_conj_trace σ,
      fun d k => ⟨OMA.P_mo_185399.powerSum_perm σ d k,
        OMA.P_mo_185399.elemSym_perm σ d k⟩⟩,
    OMA.P_mo_185399.newton_identities⟩⟩
