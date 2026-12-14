import OMAStatements.S_oeis_a296299

/-!
For pivot level `j`, the coefficient monomials use subsets of the indices below `j - 1`.
The two q72 actions preserve this family, and every basis vector above degree one
has a predecessor under one of the actions. Evaluation on individual variables proves
linear independence.

The weighted subset counts for these monomials give finite lists of dimensions. Their
recursion alternates between concatenation and joining two lists at a common endpoint.
Dekking's substitution carries each pair of successive lists to the next pair.
-/

namespace OMA.P_oeis_a296299

open OMA.S_oeis_a296299
open Finset

private abbrev q0 := ZMod 2
private abbrev q1 := Module.End q0 Lambda

private noncomputable def q2 (S : Finset ℕ) : Lambda := Finsupp.single S 1

private lemma q3 (S : Finset ℕ) : q2 S = Finsupp.single S 1 := rfl

private noncomputable def q4 (S : Finset ℕ) : q1 :=
  Finsupp.linearCombination q0 fun T => if Disjoint S T then q2 (S ∪ T) else 0

private noncomputable def q5 : Lambda →ₗ[q0] q1 :=
  Finsupp.linearCombination q0 q4

private noncomputable def q6 (i : ℕ) : q1 :=
  Finsupp.linearCombination q0 fun S => if i ∈ S then q2 (S.erase i) else 0

private lemma q7 {f g : q1} (h : ∀ S, f (q2 S) = g (q2 S)) : f = g := by
  apply Finsupp.lhom_ext'
  intro S
  apply LinearMap.ext_ring
  exact h S

@[simp] private lemma mulMono_mono (S T : Finset ℕ) :
    q4 S (q2 T) = if Disjoint S T then q2 (S ∪ T) else 0 := by
  simp [q4, q2]

@[simp] private lemma mulOp_mono (S : Finset ℕ) : q5 (q2 S) = q4 S := by
  simp [q5, q2]

@[simp] private lemma partial_mono (i : ℕ) (S : Finset ℕ) :
    q6 i (q2 S) = if i ∈ S then q2 (S.erase i) else 0 := by
  simp [q6, q2]

@[simp] private lemma pivot_mono (i : ℕ) (S : Finset ℕ) :
    pivot i (q2 S) = pivotOnBasis i S := by
  simp [pivot, q2]

private lemma q8 (S T : Finset ℕ) :
    q4 S * q4 T = if Disjoint S T then q4 (S ∪ T) else 0 := by
  apply q7
  intro U
  simp only [Module.End.mul_apply, mulMono_mono]
  by_cases hST : Disjoint S T <;> by_cases hTU : Disjoint T U <;>
    by_cases hSU : Disjoint S U <;>
    simp [hST, hTU, hSU, disjoint_union_left, disjoint_union_right, union_assoc]

private lemma q9 (S T : Finset ℕ) : q4 S * q4 T = q4 T * q4 S := by
  simp only [q8]
  by_cases h : Disjoint S T
  · simp [h, h.symm, union_comm S T]
  · have h' : ¬ Disjoint T S := fun h' => h h'.symm
    simp [h, h']

@[simp] private lemma mulMono_empty : q4 ∅ = 1 := by
  apply q7
  simp

private lemma q10 (T : Finset ℕ) (c : q0) :
    Finsupp.single T c = c • q2 T := by
  simp [q2, Finsupp.smul_single]

private lemma q11 (S : Finset ℕ) (u : Lambda) :
    q5 (q4 S u) = q4 S * q5 u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add]
  | single T c =>
    rw [q10]
    simp [q8]
    split <;> simp

private lemma q12 (u : Lambda) (S : Finset ℕ) :
    q5 u * q4 S = q4 S * q5 u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, mul_add, hx, hy]
  | single T c =>
    rw [q10]
    simp [q9 T S]

private lemma q13 (u : Lambda) : q5 u (q2 ∅) = u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single T c =>
    rw [q10]
    simp

private noncomputable abbrev q14 (f g : q1) : q1 := lieBracket f g

private lemma q15 (f g : q1) : q14 f g = f * g - g * f := rfl

private lemma q16 (f g : q1) : q14 f g = q14 g f := by
  ext u S
  simp [q15, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]

private lemma q17 {f g : q1} (h : f * g = g * f) : q14 f g = 0 := by
  apply LinearMap.ext
  intro u
  simp only [q15, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero]
  exact LinearMap.congr_fun h u

private lemma q18 (f g h : q1) : q14 (f + g) h = q14 f h + q14 g h := by
  apply LinearMap.ext
  intro u
  simp only [q15, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_add]
  abel

private lemma q19 (f g h : q1) : q14 f (g + h) = q14 f g + q14 f h := by
  apply LinearMap.ext
  intro u
  simp only [q15, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_add]
  abel

private lemma q20 (f g h : q1) :
    q14 (f * g) h = f * q14 g h + q14 f h * g := by
  apply LinearMap.ext
  intro u
  simp only [q15, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_sub]
  abel

private lemma q21 (f g h : q1) :
    q14 f (g * h) = q14 f g * h + g * q14 f h := by
  apply LinearMap.ext
  intro u
  simp only [q15, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_sub]
  abel

private lemma q22 (f g h : q1) :
    q14 (q14 f g) h = q14 f (q14 g h) - q14 g (q14 f h) := by
  apply LinearMap.ext
  intro u
  simp only [q15, LinearMap.sub_apply, Module.End.mul_apply, map_sub]
  abel

private lemma q23 (i : ℕ) (S : Finset ℕ) :
    q14 (q6 i) (q4 S) = q5 (q6 i (q2 S)) := by
  apply q7
  intro T
  simp only [q15, LinearMap.sub_apply, Module.End.mul_apply, partial_mono, mulMono_mono]
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
  · have hn : ¬ Disjoint S T := fun h => (disjoint_left.mp h hiS) hiT
    have hd : Disjoint S (T.erase i) ↔ Disjoint (S.erase i) T := by
      simp only [disjoint_left, mem_erase]
      aesop
    have hu : S ∪ T.erase i = S.erase i ∪ T := by
      ext k
      by_cases hk : k = i <;> simp_all
    simp only [hiS, hiT, if_true, hn, if_false, map_zero, zero_sub, mulOp_mono, mulMono_mono,
      hd, hu]
    split <;> simp [q2, ZMod.neg_eq_self_mod_two, Finsupp.ext_iff]
  · have hd : Disjoint (S.erase i) T ↔ Disjoint S T := by
      simp only [disjoint_left, mem_erase]
      aesop
    have hu : (S ∪ T).erase i = S.erase i ∪ T := by
      ext k
      by_cases hk : k = i <;> simp_all
    simp [hiS, hiT, hd]
    split <;> simp [hiS, hu]
  · have hd : Disjoint S (T.erase i) ↔ Disjoint S T := by
      simp only [disjoint_left, mem_erase]
      aesop
    have hu : (S ∪ T).erase i = S ∪ T.erase i := by
      ext k
      by_cases hk : k = i <;> simp_all
    simp [hiS, hiT, hd]
    split <;> simp [hiT, hu]
  · by_cases hd : Disjoint S T <;> simp [hiS, hiT, hd]

private lemma q24 {i : ℕ} {S : Finset ℕ} (h : ∀ k ∈ S, k < i) :
    pivotOnBasis i S = 0 := by
  unfold pivotOnBasis
  apply sum_eq_zero
  intro k hk
  simp [show ¬ i ≤ k by have := h k hk; omega]

private lemma q25 {i k : ℕ} {S : Finset ℕ} (hik : i ≤ k) (hk : k ∈ S)
    (hd : Disjoint (Ico i k) S) :
    pivotOnBasis i S = if (k - i) % 2 = 0 then q2 (Ico i k ∪ S.erase k) else 0 := by
  unfold pivotOnBasis
  rw [sum_eq_single k]
  · simp [hik, hd, q2]
  · intro l hl hne
    have hbad : ¬ (i ≤ l ∧ (l - i) % 2 = 0 ∧ Disjoint (Ico i l) S) := by
      rintro ⟨hil, _, hd'⟩
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact disjoint_left.mp hd (mem_Ico.mpr ⟨hil, hlt⟩) hl
      · exact disjoint_left.mp hd' (mem_Ico.mpr ⟨hik, hlt⟩) hk
    simp [hbad]
  · exact fun h => (h hk).elim

private lemma q26 (i : ℕ) :
    pivot i = q6 i + q4 (Ico i (i + 2)) * pivot (i + 2) := by
  apply q7
  intro S
  simp only [LinearMap.add_apply, Module.End.mul_apply, pivot_mono, partial_mono,
    pivotOnBasis, map_sum]
  have hsingle : (if i ∈ S then q2 (S.erase i) else 0) =
      ∑ k ∈ S, if k = i then q2 (S.erase i) else 0 := by
    by_cases hi : i ∈ S
    · rw [if_pos hi, sum_eq_single_of_mem i hi]
      · simp
      · intro k _ hki
        simp [hki]
    · rw [if_neg hi]
      symm
      exact sum_eq_zero fun k hk => if_neg (by rintro rfl; exact hi hk)
  rw [hsingle, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  by_cases hki : k = i
  · subst k
    simp [q2]
  have hsmall : k < i + 2 → ¬ (i ≤ k ∧ (k - i) % 2 = 0 ∧ Disjoint (Ico i k) S) := by
    omega
  by_cases hik : i + 2 ≤ k
  · have hu : Ico i (i + 2) ∪ Ico (i + 2) k = Ico i k :=
      Ico_union_Ico_eq_Ico (by omega) hik
    have hd : Disjoint (Ico i (i + 2)) (S.erase k) ↔ Disjoint (Ico i (i + 2)) S := by
      simp only [disjoint_left, mem_erase, mem_Ico]
      aesop (add safe (by omega))
    have hpar : (k - i) % 2 = (k - (i + 2)) % 2 := by omega
    have hi : i ≤ k := by omega
    simp only [hki, if_false, zero_add, hi, hik, true_and, hpar, ← hu,
      disjoint_union_left]
    by_cases hpar' : (k - (i + 2)) % 2 = 0 <;>
      by_cases hdis : Disjoint (Ico (i + 2) k) S <;>
      simp [hpar', hdis, ← q3, mulMono_mono, disjoint_union_right,
        Ico_disjoint_Ico_consecutive, hd, union_assoc]
  · simp [hik, hki, hsmall (by omega)]

private def q27 (d : q1) : Prop :=
  ∀ u : Lambda, q14 d (q5 u) = q5 (d u)

private lemma q28 {d : q1}
    (h : ∀ S, q14 d (q4 S) = q5 (d (q2 S))) : q27 d := by
  intro u
  induction u using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact q17 (by simp)
  | add x y hx hy => simp [q19, hx, hy]
  | single S c =>
    rw [q10]
    simp only [map_smul, mulOp_mono, q15, mul_smul_comm, smul_mul_assoc]
    apply LinearMap.ext
    intro u
    have hu := LinearMap.congr_fun (h S) u
    simp only [q15, LinearMap.sub_apply] at hu
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_sub] using congrArg (c • ·) hu

private lemma q29 (i : ℕ) : q27 (q6 i) :=
  q28 (q23 i)

private lemma q30 (d i : ℕ) (S T : Finset ℕ)
    (hS : ∀ k ∈ S, k < i + d) (hT : ∀ k ∈ T, k < i + d) :
    q14 (pivot i) (q4 S) (q2 T) = q5 (pivot i (q2 S)) (q2 T) := by
  induction d generalizing i with
  | zero =>
    have hs : pivot i (q2 S) = 0 := by
      rw [pivot_mono, q24]
      simpa using hS
    have ht : pivot i (q2 T) = 0 := by
      rw [pivot_mono, q24]
      simpa using hT
    have hu : pivot i (q2 (S ∪ T)) = 0 := by
      rw [pivot_mono, q24]
      intro k hk
      rcases mem_union.mp hk with hk | hk
      · simpa using hS k hk
      · simpa using hT k hk
    simp only [q15, LinearMap.sub_apply, Module.End.mul_apply, hs, ht, mulMono_mono,
      map_zero, LinearMap.zero_apply, sub_zero]
    split <;> simp [hu]
  | succ d ih =>
    have hr := ih (i + 2) (fun k hk => by have := hS k hk; omega)
      (fun k hk => by have := hT k hk; omega)
    rw [q26 i, q18, q23, q20]
    rw [show q14 (q4 (Ico i (i + 2))) (q4 S) = 0 by
      exact q17 (q9 _ _)]
    simp only [zero_mul, add_zero, LinearMap.add_apply, Module.End.mul_apply, hr,
      map_add, q11]

private lemma q31 (i : ℕ) : q27 (pivot i) := by
  apply q28
  intro S
  apply q7
  intro T
  let d := (S ∪ T).sup id + 1
  apply q30 d i S T
  · intro k hk
    have h : k ≤ (S ∪ T).sup id := le_sup (f := id) (mem_union_left T hk)
    omega
  · intro k hk
    have h : k ≤ (S ∪ T).sup id := le_sup (f := id) (mem_union_right S hk)
    omega

private lemma q32 {d e : q1} (hd : q27 d) (he : q27 e) : q27 (q14 d e) := by
  intro u
  rw [q22, he, hd, hd, he]
  simp [q15, Module.End.mul_apply]

private lemma q33 : q27 (0 : q1) := by
  intro u
  rw [LinearMap.zero_apply, map_zero]
  exact q17 (by simp)

private lemma q34 {d : q1} (hd : q27 d) : d (q2 ∅) = 0 := by
  have h := hd (q2 ∅)
  rw [mulOp_mono, mulMono_empty, q17 (by simp)] at h
  simpa [q13] using congrArg (fun f : q1 => f (q2 ∅)) h.symm

private lemma q35 {d : q1} (hd : q27 d) (u v : Lambda) :
    d (q5 u v) = q5 (d u) v + q5 u (d v) := by
  have h := congrArg (fun f : q1 => f v) (hd u)
  simp only [q15, LinearMap.sub_apply, Module.End.mul_apply] at h
  exact sub_eq_iff_eq_add.mp h

private lemma q36 {d e : q1} (hd : q27 d) (he : q27 e)
    (h : ∀ k, d (q2 {k}) = e (q2 {k})) : d = e := by
  apply q7
  intro S
  induction S using Finset.induction_on with
  | empty => rw [q34 hd, q34 he]
  | @insert k S hk ih =>
    have hm : q5 (q2 {k}) (q2 S) = q2 (insert k S) := by simp [hk]
    rw [← hm, q35 hd, q35 he, h, ih]

private lemma q37 (i k : ℕ) : pivot i (q2 {k}) =
    if i ≤ k ∧ (k - i) % 2 = 0 then q2 (Ico i k) else 0 := by
  simp only [pivot_mono, pivotOnBasis, sum_singleton, erase_singleton, union_empty]
  have hd : Disjoint (Ico i k) ({k} : Finset ℕ) := by
    simp [disjoint_singleton_right, mem_Ico]
  simp [hd, q2]

private lemma q38 {i j : ℕ} (hij : i < j) : q14 (q6 i) (pivot j) = 0 := by
  apply q36 (q32 (q29 i) (q31 j)) q33
  intro k
  have hi : i ∉ Ico j k := by simp [mem_Ico, show ¬ j ≤ i by omega]
  have hp : pivot j (q2 ∅) = 0 := q34 (q31 j)
  simp only [q15, LinearMap.sub_apply, Module.End.mul_apply,
    q37, partial_mono, LinearMap.zero_apply]
  by_cases hki : i = k
  · subst k
    simp [show ¬ j ≤ i by omega, hp]
  · by_cases hk : j ≤ k ∧ (k - j) % 2 = 0 <;> simp [hki, hk, hi]

private lemma q39 (i : ℕ) (S : Finset ℕ) :
    q14 (pivot i) (q4 S) = q5 (pivot i (q2 S)) := by
  simpa using q31 i (q2 S)

private lemma q40 (i : ℕ) : Ico i (i + 2) = {i, i + 1} := by
  ext k
  simp [mem_Ico]
  omega

private lemma q41 (i : ℕ) :
    pivot (i + 1) (q2 (Ico i (i + 2))) = q2 {i} := by
  rw [pivot_mono, q25 (k := i + 1) le_rfl]
  · simp only [Nat.sub_self, Nat.zero_mod, if_true, Ico_self, empty_union]
    congr 1
    ext k
    simp [q40]
    omega
  · simp [q40]
  · simp

private lemma q42 (i : ℕ) :
    q14 (pivot i) (pivot (i + 1)) = q4 {i} * pivot (i + 2) := by
  let A := Ico i (i + 2)
  rw [q26 i, q18, q38 (by omega), zero_add, q20,
    q16 (q4 A), q39, q41, mulOp_mono]
  suffices h : q4 A * q14 (pivot (i + 2)) (pivot (i + 1)) = 0 by rw [h, zero_add]
  have h₁ : q4 A * q4 (Ico (i + 1) (i + 1 + 2)) = 0 := by
    rw [q8, if_neg]
    exact fun h => (disjoint_left.mp h) (a := i + 1) (by simp [A, mem_Ico]) (by simp [mem_Ico])
  have h₂ : q4 A * q4 {i + 1} = 0 := by
    rw [q8, if_neg]
    exact fun h => disjoint_left.mp h (by simp [A, mem_Ico]) (mem_singleton_self _)
  rw [q16 (pivot (i + 2)), q26 (i + 1), q18, q38 (by omega),
    zero_add, q20, q16 (q4 (Ico (i + 1) (i + 1 + 2))),
    q39, q41, mulOp_mono, mul_add, ← mul_assoc, h₁, zero_mul,
    ← mul_assoc, h₂, zero_mul, add_zero]

private lemma q43 (i d : ℕ) :
    q14 (pivot i) (pivot (i + d)) =
      if d % 2 = 0 then 0 else q4 (Ico i (i + d)) * pivot (i + d + 1) := by
  induction d using Nat.twoStepInduction generalizing i with
  | zero => simpa using (q17 (f := pivot i) (g := pivot i) rfl)
  | one => simpa [Nat.Ico_succ_singleton] using q42 i
  | more d ih _ =>
    have hpos : i + 2 ≤ i + (d + 2) := by omega
    have hz : pivot (i + (d + 2)) (q2 (Ico i (i + 2))) = 0 := by
      rw [pivot_mono, q24]
      intro k hk
      have := (mem_Ico.mp hk).2
      omega
    have he : i + 2 + d = i + (d + 2) := by omega
    have hp : (d + 2) % 2 = d % 2 := by omega
    rw [q26 i, q18, q38 (by omega), zero_add, q20,
      q16 (q4 _), q39, hz, map_zero, zero_mul, add_zero, ← he, ih, hp]
    split
    · simp
    · rw [← mul_assoc, q8, if_pos (Ico_disjoint_Ico_consecutive _ _ _),
        Ico_union_Ico_eq_Ico (by omega) (by omega)]

private lemma q44 {i j : ℕ} (h : i ≤ j) :
    q14 (pivot i) (pivot j) =
      if (j - i) % 2 = 0 then 0 else q4 (Ico i j) * pivot (j + 1) := by
  simpa [Nat.add_sub_of_le h] using q43 i (j - i)

/-! Each pivot contributes one basis vector per subset of the indices below its predecessor. -/

private def q45 (m : ℕ) : ℕ := if m % 2 = 0 then 1 else 0

private def q46 : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * q46 m + q45 m

private def q47 (m : ℕ) : ℕ := q46 m + q45 m

private lemma q48 (m : ℕ) : q46 (m + 1) = q46 m + q47 m := by
  simp [q46, q47]
  omega

private lemma q49 (m : ℕ) : Finset.sum (range m) q47 = q46 m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sum_range_succ, ih, q48]

private lemma q50 (m : ℕ) : q45 m + q45 (m + 1) = 1 := by
  unfold q45
  split <;> split <;> omega

private lemma q51 (m : ℕ) : q47 (m + 1) = 2 * q46 m + 1 := by
  have := q50 m
  unfold q47
  rw [q46]
  omega

private lemma q52 (m : ℕ) : 0 < q47 m := by
  cases m with
  | zero => decide
  | succ m => rw [q51]; omega

private lemma q53 (m : ℕ) : m ≤ q46 m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [q48]
    have := q52 m
    omega

private lemma q54 : Monotone q46 :=
  monotone_nat_of_le_succ fun m => by rw [q48]; omega

private lemma q55 {i k : ℕ} (h : i ≤ k) :
    q46 i + Finset.sum (Ico i k) q47 = q46 k := by
  rw [← q49 i, ← q49 k, ← sum_union]
  · have hu := Ico_union_Ico_eq_Ico (a := 0) (b := i) (c := k) (Nat.zero_le _) h
    simpa [Nat.Ico_zero_eq_range] using congrArg (fun S : Finset ℕ => Finset.sum S q47) hu
  · rw [← Nat.Ico_zero_eq_range]
    exact Ico_disjoint_Ico_consecutive _ _ _

private lemma q56 {i k : ℕ} (h : i ≤ k) (hp : (k - i) % 2 = 0) :
    q47 i + Finset.sum (Ico i k) q47 = q47 k := by
  have he : q45 k = q45 i := by
    have : k % 2 = i % 2 := by omega
    simp [q45, this]
  have hs := q55 h
  change q46 i + q45 i + (Ico i k).sum q47 = q46 k + q45 k
  omega

private lemma q57 {i j : ℕ} (hi : i ≤ 1) (h : i ≤ j) (hp : (j - i) % 2 ≠ 0) :
    q47 j + Finset.sum (Ico i j) q47 + 1 = q47 (j + 1) := by
  have hs := q55 h
  have he : q45 j = q46 i := by
    interval_cases i <;> simp [q45, q46] <;> omega
  rw [q51]
  change q46 j + q45 j + (Ico i j).sum q47 + 1 = 2 * q46 j + 1
  omega

private lemma q58 {i : ℕ} (hi : i ≤ 1) : q47 i = 1 := by
  interval_cases i <;> decide

private noncomputable def q59 (j : ℕ) (S : Finset ℕ) : q1 := q4 S * pivot j

@[simp] private lemma act_empty (j : ℕ) : q59 j ∅ = pivot j := by simp [q59]

private lemma q60 {i j k : ℕ} {S : Finset ℕ} (hik : i ≤ k) (hkj : k < j)
    (hk : k ∈ S) (hd : Disjoint (Ico i k) S) :
    q14 (pivot i) (q59 j S) =
      if (k - i) % 2 = 0 then q59 j (Ico i k ∪ S.erase k) else 0 := by
  have hn : ¬ Disjoint S (Ico i j) :=
    fun h => disjoint_left.mp h hk (mem_Ico.mpr ⟨hik, hkj⟩)
  unfold q59
  rw [q21, q39, pivot_mono, q25 hik hk hd,
    q44 (by omega)]
  have hz : q4 S * (if (j - i) % 2 = 0 then 0 else q4 (Ico i j) * pivot (j + 1)) =
      0 := by
    split <;> simp [← mul_assoc, q8, hn]
  rw [hz, add_zero]
  split <;> simp

private lemma q61 {i j : ℕ} {S : Finset ℕ} (hij : i ≤ j) (hS : ∀ k ∈ S, k < i) :
    q14 (pivot i) (q59 j S) =
      if (j - i) % 2 = 0 then 0 else q59 (j + 1) (S ∪ Ico i j) := by
  have hd : Disjoint S (Ico i j) := by
    refine disjoint_left.mpr fun k hk hk' => ?_
    have := hS k hk
    have := (mem_Ico.mp hk').1
    omega
  unfold q59
  rw [q21, q39, pivot_mono, q24 hS,
    map_zero, zero_mul, zero_add, q44 hij]
  split <;> simp [← mul_assoc, q8, hd]

private structure Index where
  level : ℕ
  coeff : Finset ℕ
  bounded : coeff ⊆ range (level - 1)

private noncomputable def q62 (p : Index) : q1 := q59 p.level p.coeff

private def q63 (n : ℕ) (p : Index) : Prop := n + Finset.sum p.coeff q47 = q47 p.level

private lemma q64 {p : Index} {n : ℕ} (hp : q63 n p) (hj : 0 < p.level) :
    q46 (p.level - 1) + 1 ≤ n := by
  have hm : Finset.sum p.coeff q47 ≤ Finset.sum (range (p.level - 1)) q47 :=
    sum_le_sum_of_subset p.bounded
  rw [q49] at hm
  have hw : q47 p.level = 2 * q46 (p.level - 1) + 1 := by
    conv_lhs => rw [show p.level = (p.level - 1) + 1 by omega]
    exact q51 _
  unfold q63 at hp
  omega

private lemma q65 {p : Index} {n : ℕ} (hp : q63 n p) : p.level ≤ n := by
  obtain hj | hj := Nat.eq_zero_or_pos p.level
  · simp [hj]
  · have := q64 hp hj
    have := q53 (p.level - 1)
    omega

private lemma q66 {p : Index} (h : q63 0 p) : False := by
  have hj : p.level = 0 := Nat.le_zero.mp (q65 h)
  have hc : p.coeff = ∅ := by simpa [hj] using p.bounded
  simp [q63, hj, hc, q47, q45, q46] at h

private lemma q67 {p : Index} {n : ℕ} (hp : q63 n p) : n ≤ q47 p.level := by
  unfold q63 at hp
  omega

private lemma q68 {i n : ℕ} (hi : i ≤ 1) {p : Index} (hp : q63 n p) :
    q14 (pivot i) (q62 p) = 0 ∨
      ∃ q : Index, q63 (n + 1) q ∧ q14 (pivot i) (q62 p) = q62 q := by
  rcases p with ⟨j, S, hS⟩
  change n + Finset.sum S q47 = q47 j at hp
  change q14 (pivot i) (q59 j S) = 0 ∨ _
  by_cases hij : i ≤ j
  · classical
    by_cases h : (S.filter fun k => i ≤ k).Nonempty
    · obtain ⟨k, hk, hkmin⟩ := exists_min_image _ id h
      obtain ⟨hkS, hik⟩ := mem_filter.mp hk
      have hkj : k < j - 1 := mem_range.mp (hS hkS)
      have hd : Disjoint (Ico i k) S := by
        refine disjoint_left.mpr fun l hl hlS => ?_
        obtain ⟨hil, hlk⟩ := mem_Ico.mp hl
        have hkl : k ≤ l := hkmin l (mem_filter.mpr ⟨hlS, hil⟩)
        omega
      rw [q60 hik (by omega) hkS hd]
      by_cases hp' : (k - i) % 2 = 0
      · right
        have hq : Ico i k ∪ S.erase k ⊆ range (j - 1) := by
          refine union_subset ?_ ((erase_subset _ _).trans hS)
          intro l hl
          have := (mem_Ico.mp hl).2
          exact mem_range.mpr (by omega)
        refine ⟨⟨j, _, hq⟩, ?_, (q60 (j := j) hik (by omega) hkS hd).trans (if_pos hp')⟩
        have ha := q56 hik hp'
        have hb : (S.erase k).sum q47 + q47 k = S.sum q47 := sum_erase_add S q47 hkS
        have hc : Disjoint (Ico i k) (S.erase k) := hd.mono_right (erase_subset _ _)
        change n + 1 + Finset.sum (Ico i k ∪ S.erase k) q47 = q47 j
        have hs : (Ico i k ∪ S.erase k).sum q47 = (Ico i k).sum q47 + (S.erase k).sum q47 :=
          sum_union hc
        rw [hs]
        have := q58 hi
        omega
      · exact Or.inl (if_neg hp')
    · have hsmall : ∀ k ∈ S, k < i := by
        intro k hk
        by_contra! hki
        exact h ⟨k, mem_filter.mpr ⟨hk, hki⟩⟩
      rw [q61 hij hsmall]
      by_cases hp' : (j - i) % 2 = 0
      · exact Or.inl (if_pos hp')
      · right
        have hq : S ∪ Ico i j ⊆ range (j + 1 - 1) := by
          simp only [Nat.add_sub_cancel]
          exact union_subset
            (hS.trans (range_mono (Nat.sub_le _ _)))
            (fun k hk => mem_range.mpr (mem_Ico.mp hk).2)
        refine ⟨⟨j + 1, _, hq⟩, ?_, (q61 hij hsmall).trans (if_neg hp')⟩
        have hd : Disjoint S (Ico i j) := disjoint_left.mpr fun k hk hk' => by
          have := hsmall k hk
          have := (mem_Ico.mp hk').1
          omega
        change n + 1 + Finset.sum (S ∪ Ico i j) q47 = q47 (j + 1)
        have hs : (S ∪ Ico i j).sum q47 = S.sum q47 + (Ico i j).sum q47 := sum_union hd
        rw [hs]
        have := q57 hi hij hp'
        omega
  · have hj : j = 0 := by omega
    have hi' : i = 1 := by omega
    subst j
    subst i
    have hS' : S = ∅ := by simpa using hS
    subst S
    have hn : n = 1 := by simpa [q47, q45, q46] using hp
    subst n
    right
    refine ⟨⟨2, {0}, by decide⟩, (by change 2 + Finset.sum {0} q47 = q47 2; decide), ?_⟩
    change q14 (pivot 1) (q59 0 ∅) = q59 2 {0}
    rw [act_empty, q16, q42]
    rfl

private lemma q69 {p : Index} {n : ℕ} (hp : q63 (n + 2) p) :
    ∃ i ≤ 1, ∃ q : Index, q63 (n + 1) q ∧ q14 (pivot i) (q62 q) = q62 p := by
  classical
  have hj : 2 ≤ p.level := by
    by_contra! h
    have hu := q67 hp
    rw [q58 (by omega : p.level ≤ 1)] at hu
    omega
  rcases p with ⟨j, S, hS⟩
  change 2 ≤ j at hj
  change n + 2 + Finset.sum S q47 = q47 j at hp
  by_cases hfull : S = range (j - 1)
  · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hS hfull
    subst S
    let i := if l % 2 = 0 then 1 else 0
    have hi : i ≤ 1 := by unfold i; split <;> omega
    have hil : i ≤ l - 1 := by unfold i; split <;> omega
    have hil' : i ≤ l := by omega
    have hpar : (l - i) % 2 ≠ 0 := by unfold i; split <;> omega
    have hq : range i ⊆ range (l - 1) := range_mono hil
    refine ⟨i, hi, ⟨l, range i, hq⟩, ?_, ?_⟩
    · have h₁ := q57 hi hil' hpar
      have h₂ := q55 hil'
      rw [q49] at hp
      change n + 1 + Finset.sum (range i) q47 = q47 l
      rw [q49]
      omega
    · change q14 (pivot i) (q59 l (range i)) = q59 (l + 1) (range l)
      rw [q61 hil' (fun k hk => mem_range.mp hk), if_neg hpar]
      congr 1
      simpa [Nat.Ico_zero_eq_range] using
        (Ico_union_Ico_eq_Ico (Nat.zero_le i) hil')
  · have hne : (range (j - 1) \ S).Nonempty := by
      by_contra! h
      exact hfull (subset_antisymm hS (sdiff_eq_empty_iff_subset.mp h))
    obtain ⟨k, hk, hmin⟩ := exists_min_image _ id hne
    obtain ⟨hkr, hkS⟩ := mem_sdiff.mp hk
    have hkj := mem_range.mp hkr
    let i := k % 2
    have hi : i ≤ 1 := by dsimp [i]; omega
    have hik : i ≤ k := by dsimp [i]; omega
    have hpar : (k - i) % 2 = 0 := by dsimp [i]; omega
    let A := Ico i k
    have hA : A ⊆ S := by
      intro t ht
      have htk := (mem_Ico.mp ht).2
      by_contra! htS
      have hkt : k ≤ t :=
        hmin t (mem_sdiff.mpr ⟨mem_range.mpr (by omega), htS⟩)
      omega
    let U := insert k (S \ A)
    have hU : U ⊆ range (j - 1) :=
      insert_subset_iff.mpr ⟨hkr, (sdiff_subset : S \ A ⊆ S).trans hS⟩
    have hk' : k ∉ S \ A := fun h => hkS (mem_sdiff.mp h).1
    have hErase : U.erase k = S \ A := erase_insert hk'
    have hDisj : Disjoint A U := by
      refine disjoint_left.mpr fun t ht htU => ?_
      rcases mem_insert.mp htU with rfl | ht'
      · exact (Nat.lt_irrefl _) (mem_Ico.mp ht).2
      · exact (mem_sdiff.mp ht').2 ht
    have hUnion : A ∪ U.erase k = S := by
      rw [hErase, union_comm, sdiff_union_of_subset hA]
    refine ⟨i, hi, ⟨j, U, hU⟩, ?_, ?_⟩
    · change n + 1 + Finset.sum U q47 = q47 j
      have hu : Finset.sum U q47 = q47 k + Finset.sum (S \ A) q47 := sum_insert hk'
      have hs : Finset.sum (S \ A) q47 + Finset.sum A q47 = Finset.sum S q47 := sum_sdiff hA
      have hw : q47 i + Finset.sum A q47 = q47 k := q56 hik hpar
      have hi' := q58 hi
      omega
    · change q14 (pivot i) (q59 j U) = q59 j S
      rw [q60 hik (by omega) (mem_insert_self _ _) hDisj, if_pos hpar, hUnion]

private noncomputable def q70 (n : ℕ) : Submodule q0 q1 :=
  Submodule.span q0 (Set.range fun p : {p : Index // q63 n p} => q62 p.val)

private lemma q71 {p : Index} {n : ℕ} (h : q63 n p) :
    q62 p ∈ q70 n :=
  Submodule.subset_span ⟨⟨p, h⟩, rfl⟩

private noncomputable def q72 (x : q1) : q1 →ₗ[q0] q1 where
  toFun := q14 x
  map_add' := q19 x
  map_smul' c y := by
    apply LinearMap.ext
    intro u
    simp only [q15, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      map_smul, smul_sub, RingHom.id_apply]

private lemma q73 (n : ℕ) : Rcomp n = q70 n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Rcomp, q70]
    apply le_antisymm bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    exact (q66 hp).elim
  | one =>
    rw [Rcomp, q70]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨⟨0, ∅, by simp⟩, by change 1 + Finset.sum ∅ q47 = q47 0; decide⟩, act_empty 0⟩
      · exact ⟨⟨⟨1, ∅, by simp⟩, by change 1 + Finset.sum ∅ q47 = q47 1; decide⟩, act_empty 1⟩
    · rintro ⟨⟨p, hp⟩, rfl⟩
      have hj := q65 hp
      have he : p.coeff = ∅ := by
        have hn : p.level - 1 = 0 := by omega
        simpa [hn] using p.bounded
      have h : p.level = 0 ∨ p.level = 1 := by omega
      rcases h with h | h <;> simp [q62, he, h]
  | more n _ ih =>
    rw [Rcomp, ih]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have h : ∃ i ≤ 1, x = pivot i := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
      obtain ⟨i, hi, rfl⟩ := h
      change q72 (pivot i) y ∈ q70 (n + 2)
      have hm : (q70 (n + 1)).map (q72 (pivot i)) ≤ q70 (n + 2) := by
        rw [q70, Submodule.map_span]
        apply Submodule.span_le.mpr
        rintro _ ⟨_, ⟨⟨p, hp⟩, rfl⟩, rfl⟩
        obtain hzero | ⟨q, hq, he⟩ := q68 hi hp
        · change q14 (pivot i) (q62 p) ∈ q70 (n + 2)
          rw [hzero]
          exact Submodule.zero_mem _
        · change q14 (pivot i) (q62 p) ∈ q70 (n + 2)
          rw [he]
          exact q71 hq
      exact hm (Submodule.mem_map_of_mem hy)
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨i, hi, q, hq, he⟩ := q69 hp
      apply Submodule.subset_span
      refine ⟨pivot i, ?_, q62 q, q71 hq, he.symm⟩
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> simp

private lemma q74 (p : Index) : q62 p (q2 {p.level}) = q2 p.coeff := by
  rw [q62, q59, Module.End.mul_apply, q37]
  simp

private lemma q75 (p : Index) {k : ℕ} (hk : k < p.level) :
    q62 p (q2 {k}) = 0 := by
  rw [q62, q59, Module.End.mul_apply, q37]
  simp [show ¬ p.level ≤ k by omega]

private lemma q76 : LinearIndependent q0 q62 := by
  classical
  refine (linearIndependent_iff (R := q0) (v := q62)).mpr ?_
  intro f hf
  by_contra! hn
  have hs : f.support.Nonempty := by simpa [Finsupp.support_eq_empty] using hn
  obtain ⟨p, hp, hmin⟩ := exists_min_image f.support Index.level hs
  have h := congrArg (fun e : q1 => e (q2 {p.level}) p.coeff) hf
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    Finsupp.finsetSum_apply, LinearMap.smul_apply, Finsupp.smul_apply, LinearMap.zero_apply,
    Finsupp.zero_apply] at h
  rw [sum_eq_single p] at h
  · rw [q74] at h
    have h' : f p = 0 := by simpa [q2] using h
    exact (Finsupp.mem_support_iff.mp hp) h'
  · intro q hq hne
    have hle := hmin q hq
    obtain he | hlt := eq_or_lt_of_le hle
    · have hc : p.coeff ≠ q.coeff := by
        intro hc
        apply hne
        cases p
        cases q
        simp_all
      have hq' := q74 q
      rw [← he] at hq'
      rw [hq']
      simp [q2, hc.symm]
    · rw [q75 q hlt]
      simp
  · exact fun h => (h hp).elim

/-! Complementing the coefficient subset lists each pivot's degrees in increasing weight order. -/

private def q77 (m n : ℕ) : Finset (Finset ℕ) :=
  (range m).powerset.filter fun S => n = q46 m + 1 + Finset.sum S q47

private lemma q78 {m n : ℕ} {S : Finset ℕ} :
    S ∈ q77 m n ↔ S ⊆ range m ∧ n = q46 m + 1 + Finset.sum S q47 := by
  simp [q77]

private lemma q79 {m : ℕ} {S : Finset ℕ} (h : S ⊆ range m) :
    Finset.sum (range m \ S) q47 + Finset.sum S q47 = q46 m := by
  rw [← q49]
  exact sum_sdiff h

private def q80 {m n : ℕ} (s : ↥(q77 m n)) : {p : Index // q63 n p} := by
  have hs := q78.mp s.property
  refine ⟨⟨m + 1, range m \ s.val, by simp only [Nat.add_sub_cancel]; exact sdiff_subset⟩, ?_⟩
  change n + Finset.sum (range m \ s.val) q47 = q47 (m + 1)
  have := q79 hs.1
  rw [q51]
  omega

private lemma q81 {m : ℕ} {S : Finset ℕ} (h : S ⊆ range m) :
    range m \ (range m \ S) = S := by
  ext k
  have := @h k
  simp_all

private lemma q82 (m n : ℕ) :
    Function.Injective (q80 (m := m) (n := n)) := by
  intro s t h
  have he := congrArg (fun p : {p : Index // q63 n p} => range m \ p.val.coeff) h
  dsimp [q80] at he
  rw [q81 (q78.mp s.property).1, q81 (q78.mp t.property).1] at he
  exact Subtype.ext he

private lemma q83 {m n : ℕ} (p : {p : Index // q63 n p})
    (hl : p.val.level = m + 1) : ∃ s : ↥(q77 m n), q80 s = p := by
  rcases p with ⟨⟨j, S, hS⟩, hp⟩
  change j = m + 1 at hl
  subst j
  have hs : S ⊆ range m := by simpa using hS
  have hg : n + Finset.sum S q47 = 2 * q46 m + 1 := by
    simpa [q63, q51] using hp
  have hc := q79 hs
  have hm : range m \ S ∈ q77 m n :=
    q78.mpr ⟨sdiff_subset, by omega⟩
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  simp [q80, q81 hs]

private lemma q84 (m n : ℕ)
    (h : ∀ p : Index, q63 n p → p.level = m + 1 ∨ p.level = m + 2) :
    a n = (q77 m n).card + (q77 (m + 1) n).card := by
  classical
  let e : (↥(q77 m n) ⊕ ↥(q77 (m + 1) n)) ≃ {p : Index // q63 n p} :=
    Equiv.ofBijective (Sum.elim q80 q80) (by
      constructor
      · intro s t hst
        cases s with
        | inl s =>
          cases t with
          | inl t => exact congrArg Sum.inl (q82 m n hst)
          | inr t =>
            have he := congrArg (fun p : {p : Index // q63 n p} => p.val.level) hst
            change m + 1 = m + 1 + 1 at he
            omega
        | inr s =>
          cases t with
          | inl t =>
            have he := congrArg (fun p : {p : Index // q63 n p} => p.val.level) hst
            change m + 1 + 1 = m + 1 at he
            omega
          | inr t => exact congrArg Sum.inr (q82 (m + 1) n hst)
      · intro p
        obtain h₁ | h₂ := h p.val p.property
        · obtain ⟨s, hs⟩ := q83 p h₁
          exact ⟨Sum.inl s, hs⟩
        · obtain ⟨s, hs⟩ := q83 (m := m + 1) p h₂
          exact ⟨Sum.inr s, hs⟩)
  let _ : Fintype {p : Index // q63 n p} := Fintype.ofEquiv _ e
  have hi : LinearIndependent q0 (fun p : {p : Index // q63 n p} => q62 p.val) :=
    q76.comp _ Subtype.val_injective
  rw [a, q73, q70, finrank_span_eq_card hi, ← Fintype.card_congr e,
    Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]

private def q85 (m t : ℕ) : Finset (Finset ℕ) :=
  (range m).powerset.filter fun S => Finset.sum S q47 = t

private def q86 (m t : ℕ) : ℕ := (q85 m t).card

private lemma q87 {m t : ℕ} {S : Finset ℕ} :
    S ∈ q85 m t ↔ S ⊆ range m ∧ Finset.sum S q47 = t := by simp [q85]

private lemma q88 (m n : ℕ) :
    (q77 m n).card =
      if q46 m + 1 ≤ n then q86 m (n - (q46 m + 1)) else 0 := by
  by_cases hn : q46 m + 1 ≤ n
  · rw [if_pos hn, q86]
    congr 1
    ext S
    simp only [q78, q87]
    constructor <;> intro h <;> exact ⟨h.1, by have := h.2; omega⟩
  · rw [if_neg hn, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro S h
    have := (q78.mp h).2
    omega

private lemma q89 {m t : ℕ} (h : q46 m < t) : q86 m t = 0 := by
  rw [q86, card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  have hm : Finset.sum S q47 ≤ Finset.sum (range m) q47 := sum_le_sum_of_subset (q87.mp hs).1
  rw [q49, (q87.mp hs).2] at hm
  omega

private lemma q90 {S : Finset ℕ} (h : Finset.sum S q47 = 0) : S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro k hk
  have h₁ : (S.erase k).sum q47 + q47 k = S.sum q47 := sum_erase_add S q47 hk
  rw [h] at h₁
  have h₂ := q52 k
  omega

private lemma q91 (m : ℕ) : q86 m 0 = 1 := by
  have h : q85 m 0 = {∅} := by
    ext S
    simp only [q87, mem_singleton]
    exact ⟨fun h => q90 h.2, by rintro rfl; simp⟩
  simp [q86, h]

private lemma q92 (m : ℕ) : q86 m (q46 m) = 1 := by
  have h : q85 m (q46 m) = {range m} := by
    ext S
    simp only [q87, mem_singleton]
    constructor
    · rintro ⟨hs, he⟩
      have hh := q79 hs
      exact subset_antisymm hs (sdiff_eq_empty_iff_subset.mp (q90 (by omega)))
    · rintro rfl
      simp [q49]
  simp [q86, h]

private lemma q93 (m t : ℕ) :
    q86 (m + 1) t = q86 m t + if q47 m ≤ t then q86 m (t - q47 m) else 0 := by
  let A := q85 m t
  let B := (range m).powerset.filter fun S => Finset.sum S q47 + q47 m = t
  have hmB : ∀ S ∈ B, m ∉ S := by
    intro S hs hm
    have hsub := mem_powerset.mp (mem_filter.mp hs).1
    exact (Nat.lt_irrefl m) (mem_range.mp (hsub hm))
  have hset : q85 (m + 1) t = A ∪ B.image (insert m) := by
    ext S
    simp only [mem_union, mem_image, q87, A, B, mem_filter, mem_powerset]
    constructor
    · rintro ⟨hs, he⟩
      by_cases hm : m ∈ S
      · right
        refine ⟨S.erase m, ⟨?_, sum_erase_add _ _ hm |>.trans he⟩, insert_erase hm⟩
        intro k hk
        obtain ⟨hne, hkS⟩ := mem_erase.mp hk
        have := mem_range.mp (hs hkS)
        exact mem_range.mpr (by omega)
      · left
        refine ⟨?_, he⟩
        intro k hk
        have hne : k ≠ m := fun e => hm (e ▸ hk)
        have := mem_range.mp (hs hk)
        exact mem_range.mpr (by omega)
    · rintro (⟨hs, he⟩ | ⟨U, ⟨hU, he⟩, rfl⟩)
      · exact ⟨hs.trans (range_mono (Nat.le_succ m)), he⟩
      · have hm := hmB U (mem_filter.mpr ⟨mem_powerset.mpr hU, he⟩)
        rw [sum_insert hm]
        exact ⟨by rw [range_add_one]; exact insert_subset_insert _ hU, (Nat.add_comm _ _).trans he⟩
  have hd : Disjoint A (B.image (insert m)) := by
    refine disjoint_left.mpr fun S hS hS' => ?_
    obtain ⟨U, _, rfl⟩ := mem_image.mp hS'
    have hsub := (q87.mp hS).1
    exact (Nat.lt_irrefl m) (mem_range.mp (hsub (mem_insert_self _ _)))
  have hi : Set.InjOn (fun S : Finset ℕ => insert m S) (B : Set (Finset ℕ)) := by
    intro S hS U hU h
    simpa [erase_insert (hmB S hS), erase_insert (hmB U hU)] using congrArg (erase · m) h
  have hB : B.card = if q47 m ≤ t then q86 m (t - q47 m) else 0 := by
    by_cases hw : q47 m ≤ t
    · rw [if_pos hw, q86]
      congr 1
      ext S
      simp only [B, mem_filter, mem_powerset, q87]
      constructor <;> intro h <;> exact ⟨h.1, by have := h.2; omega⟩
    · rw [if_neg hw, card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro S h
      have := (mem_filter.mp h).2
      omega
  rw [q86, hset, card_union_of_disjoint hd, card_image_of_injOn hi, hB]
  rfl

/-! Each q94 is the list of coefficients of the subset-weight generating polynomial. -/

private def q94 (m : ℕ) : List ℕ :=
  (List.range (q46 m + 1)).map (q86 m)

@[simp] private lemma profile_length (m : ℕ) : (q94 m).length = q46 m + 1 := by
  simp [q94]

private lemma q95 (m x : ℕ) (h : x < (q94 m).length) :
    (q94 m)[x] = q86 m x := by
  simp [q94]

private lemma q96 (m : ℕ) : q94 m ≠ [] := by
  intro h
  have := profile_length m
  rw [h, List.length_nil] at this
  omega

private lemma q97 (m : ℕ) : q94 m = 1 :: (q94 m).drop 1 := by
  have h := q95 m 0 (by simp)
  cases hp : q94 m with
  | nil => exact (q96 m hp).elim
  | cons x L =>
    simp only [hp, List.getElem_cons_zero, q91] at h
    simp [h]

private lemma q98 (m : ℕ) : (q94 m).dropLast ++ [1] = q94 m := by
  have h := List.dropLast_append_getLast (q96 m)
  rw [List.getLast_eq_getElem, q95, profile_length, Nat.add_sub_cancel, q92] at h
  exact h

private def q99 (L R : List ℕ) : List ℕ :=
  L.dropLast ++ (2 :: R.drop 1)

private lemma q100 {L R : List ℕ} (hR : R ≠ []) :
    (q99 L R).length = L.length - 1 + R.length := by
  have := List.length_pos_iff.mpr hR
  simp only [q99, List.length_append, List.length_dropLast, List.length_cons, List.length_drop]
  omega

private lemma q101 {L R : List ℕ} {x : ℕ} (hx : x < L.length - 1)
    (hg : x < (q99 L R).length) : (q99 L R)[x] = L[x]'(by omega) := by
  have h : x < L.dropLast.length := by simpa using hx
  unfold q99 at hg ⊢
  rw [List.getElem_append_left h, List.getElem_dropLast]

private lemma q102 (L R : List ℕ) (hg : L.length - 1 < (q99 L R).length) :
    (q99 L R)[L.length - 1] = 2 := by
  have h : L.dropLast.length ≤ L.length - 1 := by simp
  unfold q99 at hg ⊢
  rw [List.getElem_append_right h]
  simp

private lemma q103 {L R : List ℕ} {x : ℕ} (hx : L.length - 1 < x)
    (hg : x < (q99 L R).length) (hr : x - (L.length - 1) < R.length) :
    (q99 L R)[x] = R[x - (L.length - 1)] := by
  have h : L.dropLast.length ≤ x := by simpa using hx.le
  unfold q99 at hg ⊢
  rw [List.getElem_append_right h, List.getElem_cons]
  simp only [List.length_dropLast]
  rw [dif_neg (by omega), List.getElem_drop]
  congr 1
  omega

private lemma q104 (m : ℕ) (hm : m % 2 = 0) :
    q94 (m + 1) = q94 m ++ q94 m := by
  have hw : q47 m = q46 m + 1 := by simp [q47, q45, hm]
  have ht : q46 (m + 1) = 2 * q46 m + 1 := by simp [q46, q45, hm]
  apply List.ext_getElem
  · simp [ht]
    omega
  · intro x hx hy
    by_cases h : x < q46 m + 1
    · rw [List.getElem_append_left (by simpa using h), q95, q95, q93,
        if_neg (by omega)]
      omega
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h), q95, q95,
        profile_length, q93, if_pos (by omega), q89 (by omega : q46 m < x),
        zero_add, hw]

private lemma q105 (m : ℕ) (hm : m % 2 ≠ 0) :
    q94 (m + 1) = q99 (q94 m) (q94 m) := by
  have hw : q47 m = q46 m := by simp [q47, q45, hm]
  have ht : q46 (m + 1) = 2 * q46 m := by simp [q46, q45, hm]
  apply List.ext_getElem
  · rw [q100 (q96 m)]
    simp [ht]
    omega
  · intro x hx hy
    have hlen : (q94 m).length - 1 = q46 m := by simp
    rw [q95, q93]
    rcases lt_trichotomy x (q46 m) with h | rfl | h
    · rw [q101 (by omega) hy, q95, if_neg (by omega)]
      omega
    · have hmid := q102 (q94 m) (q94 m) (by omega)
      have hmid' : (q99 (q94 m) (q94 m))[q46 m] = 2 := by
        simpa only [hlen] using hmid
      rw [hmid']
      simp [hw, q92, q91]
    · have hlt : x < q46 (m + 1) + 1 := by simpa using hx
      rw [q103 (by omega) hy (by simp; omega), q95, hlen, if_pos (by omega),
        q89 h, zero_add, hw]

private def q106 (L : List ℕ) : List ℕ := L.flatMap mu

private lemma q107 {L R : List ℕ}
    (hL : L.dropLast ++ [1] = L) (hR : R = 1 :: R.drop 1) :
    q106 (q99 L R) = q99 (q106 L) (q106 R) := by
  have h (A B : List ℕ) :
      q106 (q99 (A ++ [1]) (1 :: B)) =
        q99 (q106 (A ++ [1])) (q106 (1 :: B)) := by
    simp [q106, q99, mu, List.append_assoc]
  simpa only [hL, ← hR] using h L.dropLast (R.drop 1)

private lemma q108 (m : ℕ) : q106 (q94 m) = q94 (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hpar : (m + 2) % 2 = m % 2 := by omega
    by_cases hm : m % 2 = 0
    · rw [q104 m hm, show m + 1 + 2 = (m + 2) + 1 by omega,
        q104 (m + 2) (by omega), q106, List.flatMap_append]
      exact congrArg₂ List.append ih ih
    · rw [q105 m hm, show m + 1 + 2 = (m + 2) + 1 by omega,
        q105 (m + 2) (by omega),
        q107 (q98 m) (q97 m), ih]

private def q109 (k : ℕ) : List ℕ :=
  q99 (q94 (2 * k + 1)) (q94 (2 * k + 2))

private lemma q110 : q109 0 = [1, 2, 2, 1] := by decide

private lemma q111 (k : ℕ) : q106 (q109 k) = q109 (k + 1) := by
  rw [q109, q107 (q98 _) (q97 _), q108, q108, q109]
  congr 2

private def q112 (k : ℕ) : ℕ := q46 (2 * k + 1) + 1

private lemma q113 (k : ℕ) : 2 * k + 2 ≤ q112 k := by
  have := q53 (2 * k + 1)
  unfold q112
  omega

private lemma q114 (k : ℕ) : q46 (2 * k + 2) = 2 * q46 (2 * k + 1) := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, q46]
  simp [q45]

private lemma q115 (k : ℕ) : q46 (2 * k + 1) = 2 * q46 (2 * k) + 1 := by
  have hp : (2 * k) % 2 = 0 := by omega
  simp [q46, q45, hp]

private lemma q116 (k : ℕ) : q112 k + (q109 k).length = q112 (k + 1) := by
  rw [q109, q100 (q96 _), profile_length, profile_length, Nat.add_sub_cancel]
  unfold q112
  have hh : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [q115 (k + 1), hh, q114]
  omega

private lemma q117 (k n : ℕ) (hl : q112 k ≤ n) (hu : n < q112 (k + 1))
    (p : Index) (hp : q63 n p) :
    p.level = (2 * k + 1) + 1 ∨ p.level = (2 * k + 1) + 2 := by
  have hmax := q67 hp
  have hmin : 0 < p.level := by
    by_contra! h
    have := q113 k
    rw [q58 (by omega : p.level ≤ 1)] at hmax
    omega
  have hlow := q64 hp hmin
  obtain ⟨j, hj⟩ : ∃ j, p.level = j + 1 := ⟨p.level - 1, by omega⟩
  rw [hj, q51] at hmax
  rw [hj, Nat.add_sub_cancel] at hlow
  have hj₁ : 2 * k + 1 ≤ j := by
    by_contra! h
    have hmono := q54 (show j ≤ 2 * k by omega)
    rw [q112, q115] at hl
    omega
  have hj₂ : j < (2 * k + 1) + 2 := by
    by_contra! h
    have hmono := q54 (show 2 * (k + 1) + 1 ≤ j by omega)
    unfold q112 at hu
    omega
  omega

private lemma q118 (k x : ℕ) (hx : x < (q109 k).length) :
    a (q112 k + x) = (q109 k)[x] := by
  have hnext := q116 k
  let m := 2 * k + 1
  have hn : q112 k = q46 m + 1 := rfl
  have hm : q46 (m + 1) = 2 * q46 m := q114 k
  have hlen : (q94 m).length - 1 = q46 m := by simp
  have hhx : x < (q99 (q94 m) (q94 (m + 1))).length := hx
  have htwo := q117 k (q112 k + x) (by omega) (by omega)
  rw [q84 m _ htwo, q88, q88, if_pos (by omega : q46 m + 1 ≤ q112 k + x),
    show q112 k + x - (q46 m + 1) = x by omega]
  change q86 m x + _ = (q99 (q94 m) (q94 (m + 1)))[x]
  rcases lt_trichotomy x (q46 m) with h | rfl | h
  · rw [if_neg (by omega), add_zero, q101 (by omega) hhx, q95]
  · have hmid := q102 (q94 m) (q94 (m + 1)) (by omega)
    have hmid' : (q99 (q94 m) (q94 (m + 1)))[q46 m] = 2 := by
      simpa only [hlen] using hmid
    rw [if_pos (by omega), show q112 k + q46 m - (q46 (m + 1) + 1) = 0 by omega,
      q92, q91, hmid']
  · have hright : x - ((q94 m).length - 1) < (q94 (m + 1)).length := by
      have hh := q100 (q96 (m + 1)) (L := q94 m)
      omega
    rw [if_pos (by omega), q89 h, zero_add, q103 (by omega) hhx hright,
      q95, hlen]
    congr 1
    omega

private def q119 : ℕ → List ℕ
  | 0 => []
  | k + 1 => q119 k ++ q109 k

private lemma q120 (k : ℕ) : q119 (k + 1) = [1, 2, 2, 1] ++ q106 (q119 k) := by
  induction k with
  | zero => simp [q119, q110, q106]
  | succ k ih =>
    change q119 (k + 1) ++ q109 (k + 1) =
      [1, 2, 2, 1] ++ q106 (q119 k ++ q109 k)
    rw [ih, ← q111 k, List.append_assoc]
    simp [q106]

private lemma q121 (k : ℕ) : wordPrefix b (q112 k - 2) = q119 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep := q116 k
    have hge := q113 k
    have he : q112 (k + 1) - 2 = (q112 k - 2) + (q109 k).length := by omega
    rw [he, wordPrefix, List.range_add, List.map_append, ← wordPrefix, ih, q119]
    congr 1
    apply List.ext_getElem
    · simp
    · intro x _ hx
      simp only [List.getElem_map, List.getElem_range]
      have h := q118 k x hx
      unfold b
      rw [show q112 k - 2 + x + 2 = q112 k + x by omega]
      exact h

private lemma q122 (w : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) :
    wordPrefix w n <+: wordPrefix w m := by
  refine ⟨(List.range (m - n)).map (fun i => w (n + i)), ?_⟩
  conv_rhs => rw [show m = n + (m - n) by omega]
  simp [wordPrefix, List.range_add, List.map_map, Function.comp_def]

private lemma q123 : type_of% @OMA.S_oeis_a296299.main := by
  intro N
  let rhs := [1, 2, 2, 1] ++ (wordPrefix b N).flatMap mu
  change wordPrefix b rhs.length = rhs
  have hge := q113 N
  obtain ⟨t, ht⟩ := q122 b (show N ≤ q112 N - 2 by omega)
  rw [q121] at ht
  have h : rhs <+: q119 (N + 1) := by
    refine ⟨q106 t, ?_⟩
    rw [q120, ← ht]
    simp [rhs, q106]
  rw [← q121] at h
  have hlen : rhs.length ≤ q112 (N + 1) - 2 := by
    simpa [wordPrefix] using h.length_le
  have hl := q122 b hlen
  have he : (wordPrefix b rhs.length).length = rhs.length := by simp [wordPrefix]
  rcases List.prefix_or_prefix_of_prefix hl h with h₁ | h₂
  · exact h₁.eq_of_length he
  · exact (h₂.eq_of_length he.symm).symm

end OMA.P_oeis_a296299

theorem OMA.solution : type_of% @OMA.S_oeis_a296299.main :=
  OMA.P_oeis_a296299.q123
