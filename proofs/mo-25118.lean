import OMAStatements.S_mo_25118

open OMA.S_mo_25118
open scoped BigOperators Matrix Pointwise

noncomputable section

private abbrev q0 := AddMonoidAlgebra ℂ Exp
private abbrev q1 := ℤ ×ₗ ℤ

private def q2 (s : Bool) (x : ℤ) : ℤ := if s then x else -x

private def q3 (s t : Bool) : Exp →+ q1 where
  toFun e := toLex (q2 s e.1, q2 t e.2)
  map_zero' := by cases s <;> cases t <;> rfl
  map_add' := by
    intro a b
    apply ofLex.injective
    cases s <;> cases t <;>
      simp [q2, Prod.add_def, add_comm]

private theorem q4 (s t : Bool) : Function.Injective (q3 s t) := by
  intro a b h
  have e := congrArg ofLex h
  apply Prod.ext
  · have h1 := congrArg Prod.fst e
    cases s <;> simpa [q3, q2] using h1
  · have h2 := congrArg Prod.snd e
    cases t <;> simpa [q3, q2] using h2

private structure AtTop {R : Type} [Semiring R]
    (d : Exp →+ q1) (a : AddMonoidAlgebra R Exp) (e : Exp) : Prop where
  nonzero : a.coeff e ≠ 0
  upper : ∀ f, a.coeff f ≠ 0 → d f ≤ d e

private theorem q5 {R : Type} [Semiring R] (d : Exp →+ q1)
    (e : Exp) (r : R) (hr : r ≠ 0) : AtTop d (AddMonoidAlgebra.single e r) e := by
  classical
  refine ⟨by simpa using hr, ?_⟩
  intro f h
  by_cases hf : f = e
  · simp [hf]
  · simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hf, Ne.symm hf] at h

private theorem q6 {R : Type} [Semiring R] {d : Exp →+ q1}
    (hd : Function.Injective d) {a : AddMonoidAlgebra R Exp} {e f : Exp}
    (he : AtTop d a e) (hf : AtTop d a f) : e = f :=
  hd (le_antisymm (hf.upper e he.nonzero) (he.upper f hf.nonzero))

private theorem q7 {R : Type} [Semiring R] (d : Exp →+ q1)
    (a : AddMonoidAlgebra R Exp) (ha : a ≠ 0) : ∃ e, AtTop d a e := by
  classical
  have hs := Finsupp.support_nonempty_iff.mpr
    (show a.coeff ≠ 0 from fun h => ha (AddMonoidAlgebra.coeff_injective h))
  let s := a.coeff.support.image d
  have hn : s.Nonempty := hs.image d
  obtain ⟨e, he, ee⟩ := Finset.mem_image.mp (Finset.max'_mem s hn)
  refine ⟨e, Finsupp.mem_support_iff.mp he, fun f hf => ?_⟩
  rw [ee]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨f, Finsupp.mem_support_iff.mpr hf, rfl⟩)

private theorem q8 {R : Type} [Semiring R]
    {d : Exp →+ q1} (hd : Function.Injective d)
    {a b : AddMonoidAlgebra R Exp} {e f : Exp}
    (he : AtTop d a e) (hf : AtTop d b f) :
    (a * b).coeff (e + f) = a.coeff e * b.coeff f := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  have unique (i j : Exp) (hi : i ∈ a.coeff.support) (hj : j ∈ b.coeff.support)
      (hij : i + j = e + f) : i = e ∧ j = f := by
    have h₁ := he.upper i (Finsupp.mem_support_iff.mp hi)
    have h₂ := hf.upper j (Finsupp.mem_support_iff.mp hj)
    have h := congrArg d hij
    simp only [map_add] at h
    constructor
    · by_contra hn
      have hlt : d i < d e := lt_of_le_of_ne h₁ (fun h => hn (hd h))
      exact (ne_of_lt (add_lt_add_of_lt_of_le hlt h₂)) h
    · by_contra hn
      have hlt : d j < d f := lt_of_le_of_ne h₂ (fun h => hn (hd h))
      exact (ne_of_lt (add_lt_add_of_le_of_lt h₁ hlt)) h
  rw [Finset.sum_eq_single e]
  · rw [Finset.sum_eq_single f, if_pos rfl]
    · intro j hj hne
      apply if_neg
      exact fun h => hne ((unique e j (Finsupp.mem_support_iff.mpr he.nonzero) hj h).2)
    · intro h
      exact (h (Finsupp.mem_support_iff.mpr hf.nonzero)).elim
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    apply if_neg
    exact fun h => hne ((unique i j hi hj h).1)
  · intro h
    exact (h (Finsupp.mem_support_iff.mpr he.nonzero)).elim

private theorem q9 {R : Type} [Semiring R]
    {d : Exp →+ q1} (hd : Function.Injective d)
    {a b : AddMonoidAlgebra R Exp} {e f : Exp}
    (he : AtTop d a e) (hf : AtTop d b f)
    (hn : a.coeff e * b.coeff f ≠ 0) : AtTop d (a * b) (e + f) := by
  refine ⟨(q8 hd he hf).trans_ne hn, ?_⟩
  intro g hg
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset a b (Finsupp.mem_support_iff.mpr hg))
  simpa only [map_add] using add_le_add
    (he.upper i (Finsupp.mem_support_iff.mp hi)) (hf.upper j (Finsupp.mem_support_iff.mp hj))

private theorem q10 (a : LaurentMatrix) (e : Exp) :
    (adjoint a).coeff e = (a.coeff (-e)).conjTranspose := by
  classical
  simp only [adjoint, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : -e ∈ a.coeff.support
  · rw [Finset.sum_eq_single (-e)]
    · simp
    · intro f hf hne
      apply if_neg
      exact fun h => hne (by simpa using congrArg Neg.neg h)
    · intro he
      exact (he h).elim
  · rw [Finsupp.notMem_support_iff.mp h, Matrix.conjTranspose_zero]
    apply Finset.sum_eq_zero
    intro f hf
    have hfne : f ≠ -e := fun hh => h (hh ▸ hf)
    apply if_neg
    exact fun h => hfne (by simpa using congrArg Neg.neg h)

private noncomputable def q11 (a : LaurentMatrix) (i j : Fin 2) : q0 :=
  AddMonoidAlgebra.ofCoeff (a.coeff.mapRange (fun c => c i j) (by simp))

private theorem q12 (a : LaurentMatrix) (i j : Fin 2) (e : Exp) :
    (q11 a i j).coeff e = a.coeff e i j := rfl

private theorem q13 (a b : LaurentMatrix) (i j : Fin 2) (e : Exp) :
    (a * b).coeff e i j = ∑ k, (q11 a i k * q11 b k j).coeff e := by
  classical
  have ha {i k : Fin 2} : (q11 a i k).coeff.support ⊆ a.coeff.support := by
    intro p hp
    simp only [Finsupp.mem_support_iff, q12] at hp ⊢
    exact fun h => hp (by simp [h])
  have hb {k j : Fin 2} : (q11 b k j).coeff.support ⊆ b.coeff.support := by
    intro p hp
    simp only [Finsupp.mem_support_iff, q12] at hp ⊢
    exact fun h => hp (by simp [h])
  have expand (k : Fin 2) :
      (q11 a i k * q11 b k j).coeff e =
        ∑ p ∈ a.coeff.support, ∑ q ∈ b.coeff.support,
          if p + q = e then a.coeff p i k * b.coeff q k j else 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum, q12]
    calc
      _ = ∑ p ∈ a.coeff.support, ∑ q ∈ (q11 b k j).coeff.support,
          if p + q = e then a.coeff p i k * b.coeff q k j else 0 := by
        apply Finset.sum_subset ha
        intro p _ hp
        have hz := Finsupp.notMem_support_iff.mp hp
        rw [q12] at hz
        simp [hz]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_subset hb
        intro q _ hq
        have hz := Finsupp.notMem_support_iff.mp hq
        rw [q12] at hz
        simp [hz]
  simp only [expand, AddMonoidAlgebra.coeff_mul, Finsupp.sum, Matrix.sum_apply]
  rw [Finset.sum_comm (s := Finset.univ) (t := a.coeff.support)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm (s := Finset.univ) (t := b.coeff.support)]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : p + q = e <;> simp [h, Matrix.mul_apply]

private noncomputable def q14 (a : q0) : q0 :=
  a.coeff.sum (fun e c => AddMonoidAlgebra.single (-e) (star c))

private theorem q15 (a : q0) (e : Exp) :
    (q14 a).coeff e = star (a.coeff (-e)) := by
  classical
  simp only [q14, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : -e ∈ a.coeff.support
  · rw [Finset.sum_eq_single (-e)]
    · simp
    · intro f hf hne
      apply if_neg
      exact fun h => hne (by simpa using congrArg Neg.neg h)
    · intro he
      exact (he h).elim
  · rw [Finsupp.notMem_support_iff.mp h, star_zero]
    apply Finset.sum_eq_zero
    intro f hf
    have hfne : f ≠ -e := fun hh => h (hh ▸ hf)
    apply if_neg
    exact fun h => hfne (by simpa using congrArg Neg.neg h)

private theorem q16 (a : LaurentMatrix) (ha : Diagonal a) (hu : Paraunitary a)
    (i : Fin 2) : q14 (q11 a i i) * q11 a i i = 1 := by
  ext e
  have hentry (k : Fin 2) (hk : k ≠ i) : q11 a k i = 0 := by
    ext f
    simp [q12, ha _ _ _ hk]
  have had : q11 (adjoint a) i i = q14 (q11 a i i) := by
    ext f
    simp [q12, q10, q15, Matrix.conjTranspose_apply]
  have h := q13 (adjoint a) a i i e
  rw [show adjoint a * a = 1 from hu, Finset.sum_eq_single i, had] at h
  · rw [← h]
    by_cases he : e = 0 <;> simp [he, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  · intro k _ hk
    rw [hentry k hk, mul_zero]
    simp
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem q17 (a : q0) (h : q14 a * a = 1) :
    ∃ e : Exp, ∃ c : ℂ, star c * c = 1 ∧ a = AddMonoidAlgebra.single e c := by
  let d := q3 true true
  have hd : Function.Injective d := q4 _ _
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, mul_zero] at h
    exact zero_ne_one h
  have hb : q14 a ≠ 0 := by
    intro hb
    rw [hb, zero_mul] at h
    exact zero_ne_one h
  obtain ⟨e, he⟩ := q7 d a ha
  obtain ⟨f, hf⟩ := q7 d (q14 a) hb
  have hprod : (q14 a).coeff f * a.coeff e ≠ 0 := mul_ne_zero hf.nonzero he.nonzero
  have ht := q9 hd hf he hprod
  rw [h] at ht
  have h1 : AtTop d (1 : q0) 0 := by simpa only [← AddMonoidAlgebra.one_def] using q5 d 0 (1 : ℂ) one_ne_zero
  have ef : f + e = 0 := q6 hd ht h1
  have fe : f = -e := eq_neg_of_add_eq_zero_left ef
  have eq (g : Exp) (hg : a.coeff g ≠ 0) : g = e := by
    have hanti : (q14 a).coeff (-g) ≠ 0 := by simpa [q15] using hg
    have h₁ := he.upper g hg
    have h₂ := hf.upper (-g) hanti
    rw [fe, map_neg, map_neg] at h₂
    exact hd (le_antisymm h₁ (neg_le_neg_iff.mp h₂))
  refine ⟨e, a.coeff e, ?_, ?_⟩
  · have hprod := q8 hd hf he
    rw [h, ef, fe, q15, neg_neg] at hprod
    simpa using hprod.symm
  · ext g
    by_cases hg : g = e
    · simp [hg]
    · have hzero : a.coeff g = 0 := by by_contra hn; exact hg (eq g hn)
      simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hg, Ne.symm hg, hzero]

private def q18 (u : Mat) : LaurentMatrix := AddMonoidAlgebra.single 0 u
private def q19 (e : Exp) : LaurentMatrix := AddMonoidAlgebra.single e 1
private def q20 (i : Fin 2) : Mat := Matrix.diagonal (fun j => if j = i then 1 else 0)
private def q21 (e : Exp) : LaurentMatrix := q18 (q20 0) + AddMonoidAlgebra.single e (q20 1)
private def q22 (c : Mat) : Prop := cᴴ * c = 1

private theorem q23 : q19 0 = 1 := AddMonoidAlgebra.one_def.symm

private theorem q24 (a b : Exp) : q19 a * q19 b = q19 (a + b) := by
  simp [q19]

private theorem q25 (a : Exp) (b : LaurentMatrix) : q19 a * b = b * q19 a := by
  classical
  simp [q19, AddMonoidAlgebra.mul_def, add_comm]

private theorem q26 (a b : Mat) : q18 a * q18 b = q18 (a * b) := by
  simp [q18]

private theorem q27 : q18 1 = 1 := AddMonoidAlgebra.one_def.symm

private theorem q28 : q22 1 := by simp [q22]
private theorem q29 {a b : Mat} (ha : q22 a) (hb : q22 b) : q22 (a * b) := by
  change (a * b)ᴴ * (a * b) = 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a b, ha, one_mul, hb]

private theorem q30 {a : Mat} (h : q22 a) : a ≠ 0 := by
  intro e
  simp [q22, e] at h

private theorem q31 (i j : Fin 2) :
    q20 i * q20 j = if i = j then q20 i else 0 := by
  fin_cases i <;> fin_cases j <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [q20, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]

private theorem q32 : q20 0 + q20 1 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [q20, Matrix.diagonal, Matrix.one_apply]

private theorem q33 : q21 0 = 1 := by
  rw [q21, q18, ← AddMonoidAlgebra.single_add, q32, ← AddMonoidAlgebra.one_def]

private theorem q34 (a b : Exp) : q21 a * q21 b = q21 (a + b) := by
  simp [q21, q18, add_mul, mul_add, AddMonoidAlgebra.single_mul_single, q31]

private theorem q35 (a b : ℂ) (ha : star a * a = 1) (hb : star b * b = 1) :
    q22 (Matrix.diagonal ![a, b]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply, ha, hb]
  all_goals first | exact ha | exact hb

private theorem q36 (a : LaurentMatrix) (ha : Diagonal a) (hu : Paraunitary a) :
    ∃ z d c, q22 c ∧ a = q19 z * (q18 c * q21 d) := by
  obtain ⟨e, p, hp, he⟩ := q17 _ (q16 a ha hu 0)
  obtain ⟨f, q, hq, hf⟩ := q17 _ (q16 a ha hu 1)
  refine ⟨e, f - e, Matrix.diagonal ![p, q], q35 p q hp hq, ?_⟩
  have h0 : ∀ g, a.coeff g 0 0 = (AddMonoidAlgebra.single e p).coeff g := by
    intro g
    rw [← he, q12]
  have h1 : ∀ g, a.coeff g 1 1 = (AddMonoidAlgebra.single f q).coeff g := by
    intro g
    rw [← hf, q12]
  ext g i j
  rw [q21, mul_add, mul_add]
  have hdeg : e + (f - e) = f := by abel
  simp only [q19, q18, AddMonoidAlgebra.single_mul_single, zero_add, add_zero, one_mul, hdeg,
    AddMonoidAlgebra.coeff_add]
  fin_cases i <;> fin_cases j <;> by_cases ee : e = g <;> by_cases ef : f = g <;>
    simp [h0, h1, ha, ee, ef, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, q20,
      Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals apply ha <;> decide

private def q37 : List (Mat × Exp) → Mat → LaurentMatrix
  | [], u => q18 u
  | (c, e) :: l, u => q18 c * q21 e * q37 l u

private theorem q38 (c u : Mat) (l : List (Mat × Exp)) :
    ∃ l' u', (∀ p ∈ l, q22 p.1) → q22 u → q22 c →
      (∀ p ∈ l', q22 p.1) ∧ q22 u' ∧ q18 c * q37 l u = q37 l' u' := by
  cases l with
  | nil =>
    exact ⟨[], c * u, fun _ hu hc => ⟨by simp, q29 hc hu, by simp [q37, q26]⟩⟩
  | cons p l =>
    rcases p with ⟨c', e⟩
    refine ⟨(c * c', e) :: l, u, fun h hu hc => ⟨?_, hu, by simp [q37, ← q26, mul_assoc]⟩⟩
    simp only [List.mem_cons, Prod.fst, forall_eq_or_imp] at h ⊢
    exact ⟨q29 hc h.1, h.2⟩

private theorem q39 (l : List LaurentMatrix) (h : ∀ a ∈ l, Factor a) :
    ∃ (z : Exp) (word : List (Mat × Exp)) (u : Mat), q22 u ∧ (∀ p ∈ word, q22 p.1) ∧
      l.prod = q19 z * q37 word u := by
  induction l with
  | nil =>
    exact ⟨0, [], 1, q28, by simp, by simp [q37, q23, q27]⟩
  | cons a l ih =>
    obtain ⟨z, w, u, hu, hw, hl⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rcases h a List.mem_cons_self with ⟨hd, hp⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨e, d, c, hc, ha⟩ := q36 a hd hp
      refine ⟨e + z, (c, d) :: w, u, hu, ?_, ?_⟩
      · intro p hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hc
        · exact hw p hmem
      · rw [List.prod_cons, ha, hl, q37]
        have move := (q25 z (q18 c * q21 d)).symm
        calc
          _ = q19 e * ((q18 c * q21 d) * q19 z) * q37 w u := by simp [mul_assoc]
          _ = _ := by rw [move]; simp [← mul_assoc, q24]
    · obtain ⟨w', u', he⟩ := q38 c u w
      obtain ⟨hw', hu', hh⟩ := he hw hu hc
      refine ⟨z, w', u', hu', hw', ?_⟩
      change q18 c * l.prod = _
      rw [hl, ← mul_assoc, ← q25 z (q18 c), mul_assoc, hh]

private def q40 (c : Mat) : Prop := ∀ i j, c i j ≠ 0

private theorem q41 {c : Mat} (h : q22 c) :
    star (c 0 0) * c 0 0 + star (c 1 0) * c 1 0 = 1 ∧
    star (c 0 1) * c 0 1 + star (c 1 1) * c 1 1 = 1 ∧
    star (c 0 0) * c 0 1 + star (c 1 0) * c 1 1 = 0 := by
  have apply (i j : Fin 2) := congrFun (congrFun h i) j
  exact ⟨by simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using apply 0 0,
    by simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using apply 1 1,
    by simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
      using apply 0 1⟩

private theorem q42 {c : Mat} (h : q22 c) (hz : ¬ q40 c) :
    (c 0 1 = 0 ∧ c 1 0 = 0) ∨ (c 0 0 = 0 ∧ c 1 1 = 0) := by
  classical
  have hz' : ∃ i j, c i j = 0 := by
    by_contra! hn
    exact hz hn
  obtain ⟨i, j, hz'⟩ := hz'
  obtain ⟨h₀, h₁, h₂⟩ := q41 h
  fin_cases i <;> fin_cases j
  · change c 0 0 = 0 at hz'
    have hn : c 1 0 ≠ 0 := by
      intro e
      simp [hz', e] at h₀
    exact Or.inr ⟨hz', by simpa [hz', hn] using h₂⟩
  · change c 0 1 = 0 at hz'
    have hn : c 1 1 ≠ 0 := by
      intro e
      simp [hz', e] at h₁
    exact Or.inl ⟨hz', by simpa [hz', hn] using h₂⟩
  · change c 1 0 = 0 at hz'
    have hn : c 0 0 ≠ 0 := by
      intro e
      simp [hz', e] at h₀
    exact Or.inl ⟨by simpa [hz', hn] using h₂, hz'⟩
  · change c 1 1 = 0 at hz'
    have hn : c 0 1 ≠ 0 := by
      intro e
      simp [hz', e] at h₁
    exact Or.inr ⟨by simpa [hz', hn] using h₂, hz'⟩

private theorem q43 (c : Mat) (h01 : c 0 1 = 0) (h10 : c 1 0 = 0) (e : Exp) :
    q21 e * q18 c = q18 c * q21 e := by
  have commute (k : Fin 2) : q20 k * c = c * q20 k := by
    ext i j
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [q20, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, h01, h10]
  simp [q21, q18, add_mul, mul_add, commute]

private theorem q44 (c : Mat) (h00 : c 0 0 = 0) (h11 : c 1 1 = 0) (e : Exp) :
    q21 e * q18 c = q19 e * (q18 c * q21 (-e)) := by
  have h₀ : q20 0 * c = c * q20 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [q20, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, h00, h11]
  have h₁ : q20 1 * c = c * q20 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [q20, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, h00, h11]
  simp [q21, q18, q19, add_mul, mul_add, h₀, h₁, add_comm]

private def q45 (l : List (Mat × Exp)) : Prop :=
  (∀ p ∈ l, q22 p.1 ∧ p.2 ≠ 0) ∧ (∀ p ∈ l.tail, q40 p.1)

private theorem q46 : q45 [] := by simp [q45]

private theorem q47 {p : Mat × Exp} {l : List (Mat × Exp)} (h : q45 (p :: l)) :
    q45 l := ⟨fun p hp => h.1 p (List.mem_cons_of_mem _ hp),
      fun p hp => h.2 p (List.mem_of_mem_tail hp)⟩

private theorem q48 (c : Mat) (e : Exp) (w : List (Mat × Exp)) (u : Mat)
    (hc : q22 c) (hu : q22 u) (hw : q45 w) (hd : ∀ p ∈ w, q40 p.1) :
    ∃ w' u', q22 u' ∧ q45 w' ∧ q18 c * q21 e * q37 w u = q37 w' u' := by
  by_cases he : e = 0
  · rw [he, q33, mul_one]
    cases w with
    | nil =>
      exact ⟨[], c * u, q29 hc hu, q46, by simp [q37, q26]⟩
    | cons p l =>
      rcases p with ⟨v, f⟩
      refine ⟨(c * v, f) :: l, u, hu, ⟨?_, hw.2⟩, by simp [q37, ← q26, mul_assoc]⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨q29 hc (hw.1 _ List.mem_cons_self).1, (hw.1 _ List.mem_cons_self).2⟩
      · exact hw.1 p (List.mem_cons_of_mem _ hp)
  · refine ⟨(c, e) :: w, u, hu, ⟨?_, hd⟩, rfl⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hc, he⟩
    · exact hw.1 p hp

private theorem q49 (c : Mat) (e : Exp) (w : List (Mat × Exp)) (u : Mat)
    (hc : q22 c) (hu : q22 u) (hw : q45 w) :
    ∃ z w' u', q22 u' ∧ q45 w' ∧ q18 c * q21 e * q37 w u = q19 z * q37 w' u' := by
  by_cases hd : ∀ p ∈ w, q40 p.1
  · obtain ⟨w', u', hu', hw', he⟩ := q48 c e w u hc hu hw hd
    exact ⟨0, w', u', hu', hw', by simpa [q23] using he⟩
  cases w with
  | nil => simp at hd
  | cons p l =>
    rcases p with ⟨v, f⟩
    have hdl : ∀ p ∈ l, q40 p.1 := hw.2
    have hv : q22 v := (hw.1 _ List.mem_cons_self).1
    have hbad : ¬ q40 v := fun h => hd (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h
      · exact hdl p hp)
    rcases q42 hv hbad with ⟨h01, h10⟩ | ⟨h00, h11⟩
    · obtain ⟨w', u', hu', hw', he⟩ :=
        q48 (c * v) (e + f) l u (q29 hc hv) hu (q47 hw) hdl
      refine ⟨0, w', u', hu', hw', ?_⟩
      rw [q23, one_mul, ← he]
      simp only [q37, ← mul_assoc]
      rw [mul_assoc (q18 c) (q21 e) (q18 v), q43 v h01 h10,
        ← mul_assoc, q26, mul_assoc (q18 (c * v)), q34]
    · obtain ⟨w', u', hu', hw', he⟩ :=
        q48 (c * v) (-e + f) l u (q29 hc hv) hu (q47 hw) hdl
      refine ⟨e, w', u', hu', hw', ?_⟩
      rw [← he]
      simp only [q37, ← mul_assoc]
      rw [mul_assoc (q18 c) (q21 e) (q18 v), q44 v h00 h11,
        ← mul_assoc (q18 c), ← q25 e (q18 c)]
      have he' := q34 (-e) f
      rw [← q26] at he
      simp only [← mul_assoc, ← q26, ← he']

private theorem q50 (w : List (Mat × Exp)) (u : Mat)
    (hu : q22 u) (hw : ∀ p ∈ w, q22 p.1) :
    ∃ z w' u', q22 u' ∧ q45 w' ∧ q37 w u = q19 z * q37 w' u' := by
  induction w with
  | nil => exact ⟨0, [], u, hu, q46, by simp [q23]⟩
  | cons p w ih =>
    rcases p with ⟨c, e⟩
    obtain ⟨z, w', u', hu', hw', he⟩ := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
    obtain ⟨s, w'', u'', hu'', hw'', hs⟩ :=
      q49 c e w' u' (hw _ List.mem_cons_self) hu' hw'
    refine ⟨z + s, w'', u'', hu'', hw'', ?_⟩
    rw [q37, he, ← mul_assoc, ← q25 z (q18 c * q21 e), mul_assoc, hs,
      ← mul_assoc, q24]

private def q51 (u v : Fin 2 → ℂ) : Mat := Matrix.of (fun i j => u i * v j)

private theorem q52 {u v : Fin 2 → ℂ} (hu : ∃ i, u i ≠ 0) (hv : ∃ j, v j ≠ 0) :
    q51 u v ≠ 0 := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  intro e
  exact mul_ne_zero hi hj (congrFun (congrFun e i) j)

private theorem q53 {c : Mat} (h : q22 c) (j : Fin 2) : ∃ i, c i j ≠ 0 := by
  by_contra! e
  have h' := congrFun (congrFun h j) j
  simpa [q22, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, e] using h'

private theorem q54 {c : Mat} (h : q22 c) (i : Fin 2) : ∃ j, c i j ≠ 0 := by
  by_contra! e
  have h' : c * cᴴ = 1 := (mul_eq_one_comm).mp h
  have hh := congrFun (congrFun h' i) i
  simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, e] using hh

private theorem q55 (c b : Mat) (i : Fin 2) :
    c * q20 i * b = q51 (fun j => c j i) (b i) := by
  ext j k
  fin_cases i <;>
    simp [q20, q51, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two]

private theorem q56 (d : Exp →+ q1) (hd : Function.Injective d)
    {e : Exp} (he : e ≠ 0) :
    ∃ p i, AtTop d (q21 e) p ∧ (q21 e).coeff p = q20 i := by
  have hz : d e ≠ 0 := by intro h; exact he (hd (h.trans d.map_zero.symm))
  have pn (i : Fin 2) : q20 i ≠ 0 := by
    intro h
    have eq := congrFun (congrFun h i) i
    simpa [q20, Matrix.diagonal] using eq
  have c0 : (q21 e).coeff 0 = q20 0 := by
    simp [q21, q18, he, AddMonoidAlgebra.coeff_single]
  have ce : (q21 e).coeff e = q20 1 := by
    simp [q21, q18, he, Ne.symm he, AddMonoidAlgebra.coeff_single]
  have support (p : Exp) (hp : (q21 e).coeff p ≠ 0) : p = 0 ∨ p = e := by
    by_contra! h
    exact hp (by simp [q21, q18, h.1, h.2, Ne.symm h.1, Ne.symm h.2,
      AddMonoidAlgebra.coeff_single])
  rcases lt_or_gt_of_ne hz with h | h
  · refine ⟨0, 0, ⟨c0.trans_ne (pn 0), fun p hp => ?_⟩, c0⟩
    rcases support p hp with rfl | rfl
    · rfl
    · simpa using h.le
  · refine ⟨e, 1, ⟨ce.trans_ne (pn 1), fun p hp => ?_⟩, ce⟩
    rcases support p hp with rfl | rfl
    · simpa using h.le
    · rfl

private theorem q57 (d : Exp →+ q1) (hd : Function.Injective d)
    (w : List (Mat × Exp)) (u : Mat) (hw : q45 w) (hu : q22 u) :
    ∃ p, AtTop d (q37 w u) p ∧
      match w with
      | [] => (q37 w u).coeff p = u
      | (c, _) :: _ => ∃ i v, (∃ j, v j ≠ 0) ∧ (q37 w u).coeff p = q51 (fun j => c j i) v := by
  induction w with
  | nil => exact ⟨0, q5 d 0 u (q30 hu), by simp [q37, q18]⟩
  | cons p w ih =>
    rcases p with ⟨c, e⟩
    have hc : q22 c := (hw.1 _ List.mem_cons_self).1
    have he : e ≠ 0 := (hw.1 _ List.mem_cons_self).2
    obtain ⟨p, i, htopD, hD⟩ := q56 d hd he
    obtain ⟨q, htopR, hR⟩ := ih (q47 hw)
    have hcTop := q5 d 0 c (q30 hc)
    have hcP : c * q20 i ≠ 0 := by
      rw [← mul_one (c * q20 i), q55]
      exact q52 (q53 hc i) ⟨i, by simp⟩
    have hpTop : AtTop d (q18 c * q21 e) p := by
      have n : (q18 c).coeff 0 * (q21 e).coeff p ≠ 0 := by
        simpa [q18, hD] using hcP
      simpa only [q18, zero_add] using q9 hd hcTop htopD n
    have hpCoeff : (q18 c * q21 e).coeff p = c * q20 i := by
      simpa [q18, hD] using q8 hd hcTop htopD
    have row : ∃ j, (q37 w u).coeff q i j ≠ 0 := by
      cases w with
      | nil =>
        change (q37 [] u).coeff q = u at hR
        rw [hR]
        exact q54 hu i
      | cons a l =>
        rcases a with ⟨b, f⟩
        obtain ⟨k, v, ⟨j, hj⟩, hv⟩ := hR
        have hb : q40 b := hw.2 _ List.mem_cons_self
        exact ⟨j, by rw [hv]; exact mul_ne_zero (hb i k) hj⟩
    have heq : (q18 c * q21 e).coeff p * (q37 w u).coeff q =
        q51 (fun j => c j i) ((q37 w u).coeff q i) := by
      rw [hpCoeff, q55]
    have hn : (q18 c * q21 e).coeff p * (q37 w u).coeff q ≠ 0 := by
      rw [heq]
      exact q52 (q53 hc i) row
    exact ⟨p + q, q9 hd hpTop htopR hn,
      i, (q37 w u).coeff q i, row, (q8 hd hpTop htopR).trans heq⟩

private theorem q58 {a : LaurentMatrix} {d : Exp →+ q1}
    (hd : Function.Injective d) {p : Exp} (h : AtTop d a p) (z : Exp) :
    AtTop d (q19 z * a) (z + p) ∧ (q19 z * a).coeff (z + p) = a.coeff p := by
  have htop := q5 d z (1 : Mat) one_ne_zero
  have hn : (q19 z).coeff z * a.coeff p ≠ 0 := by simpa [q19] using h.nonzero
  exact ⟨q9 hd htop h hn, by
    simpa [q19] using q8 hd htop h⟩

-- Park's degree-(2,2) q59, scaled to use only integers and sqrt 35.
private def q59 (s : ℂ) : Exp → ℂ × ℂ
  | (0, 0) => (0, 12 * s)
  | (1, 0) => (-30, 72)
  | (2, 0) => (-3 * s, 3 * s)
  | (0, 1) => (-2 * s, 16 * s)
  | (1, 1) => (-132, -122)
  | (2, 1) => (22 * s, -4 * s)
  | (0, 2) => (-3 * s, -3 * s)
  | (1, 2) => (-102, -60)
  | (2, 2) => (-24 * s, 0)
  | _ => (0, 0)

private def q60 : Finset Exp := (Finset.Icc (0 : ℤ) 2) ×ˢ (Finset.Icc 0 2)

private def q61 (s : ℂ) (e : Exp) : Mat :=
  if e ∈ q60 then
    let v := q59 s e
    let w := q59 s ((2, 2) - e)
    !![v.1, -w.2; v.2, w.1]
  else 0

private def q62 (s : ℂ) : LaurentMatrix :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset q60 (q61 s) (by
    intro e h
    by_contra hn
    exact h (if_neg hn)))

private theorem q63 (s : ℂ) (e : Exp) :
    (q62 s).coeff e = q61 s e := rfl

private theorem q64 (s : ℂ) (e : Exp) :
    (adjoint (q62 s) * q62 s).coeff e =
      ∑ g ∈ q60, (q61 s (g - e)).conjTranspose * q61 s g := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_right]
  simp only [Finsupp.sum, q10, neg_add, neg_neg, q63, sub_eq_add_neg, add_comm]
  apply Finset.sum_subset
  · intro g h
    by_contra hn
    exact (Finsupp.mem_support_iff.mp h) (by simp [q63, q61, hn])
  · intro g _ hg
    have h := Finsupp.notMem_support_iff.mp hg
    rw [q63] at h
    simp [h]

private theorem q65 (e : Exp) :
    e ∈ q60 ↔ (0 ≤ e.1 ∧ e.1 ≤ 2) ∧ (0 ≤ e.2 ∧ e.2 ≤ 2) := by
  simp [q60, Finset.mem_product, Finset.mem_Icc]

private theorem q66 : Finset.Icc (0 : ℤ) 2 = {0, 1, 2} := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem q67 (e : Exp) :
    (1 : LaurentMatrix).coeff e = if e = 0 then 1 else 0 := by
  change Finsupp.single (0 : Exp) (1 : Mat) e = _
  rw [Finsupp.single_apply]
  by_cases h : e = 0
  · simp [h]
  · simp [h, Ne.symm h]

set_option maxHeartbeats 10000000 in
private theorem q68 (s : ℂ) (hs : star s = s) (hsq : s ^ 2 = 35) :
    adjoint (q62 s) * q62 s = (105456 : ℂ) • (1 : LaurentMatrix) := by
  classical
  ext ⟨x, y⟩ i j
  rw [q64, AddMonoidAlgebra.coeff_smul_apply, q67]
  by_cases he : (-2 ≤ x ∧ x ≤ 2) ∧ (-2 ≤ y ∧ y ≤ 2)
  · obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := he
    have hs' : (starRingEnd ℂ) s = s := hs
    interval_cases x <;> interval_cases y <;> fin_cases i <;> fin_cases j <;>
      norm_num [q60, q66, Finset.sum_product, q61, q59, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Finset.mem_product,
        Matrix.one_apply, hs', hs, map_natCast, map_ofNat, map_intCast, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num [hsq, map_natCast, map_ofNat, map_intCast]
  · have e0 : (x, y) ≠ (0 : Exp) := by
      intro h
      have hx : x = 0 := congrArg Prod.fst h
      have hy : y = 0 := congrArg Prod.snd h
      subst x
      subst y
      simp at he
    have hz : ∑ g ∈ q60, (q61 s (g - (x, y)))ᴴ * q61 s g = 0 := by
      apply Finset.sum_eq_zero
      intro g hg
      have hg' := (q65 g).mp hg
      have hneg : g - (x, y) ∉ q60 := by
        intro h
        have hh := (q65 _).mp h
        simp only [Prod.fst_sub, Prod.snd_sub] at hh
        exact he ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      simp [q61, hneg]
    rw [hz]
    simp [e0]

private def q69 : ℂ := (Real.sqrt 35 : ℝ)
private def q70 : ℂ := ((Real.sqrt 105456)⁻¹ : ℝ)

private theorem q71 : q69 ≠ 0 := by
  unfold q69
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 35)).ne'

private theorem q72 : q70 ≠ 0 := by
  unfold q70
  exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 105456)).ne'

private theorem q73 : (star q70 * q70) * 105456 = 1 := by
  have h : (Real.sqrt 105456) ^ 2 = (105456 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 105456 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hr : (Real.sqrt 105456)⁻¹ * (Real.sqrt 105456)⁻¹ * 105456 = (1 : ℝ) := by
    calc
      _ = (Real.sqrt 105456)⁻¹ * (Real.sqrt 105456)⁻¹ * (Real.sqrt 105456)^2 := by
        rw [h]
      _ = 1 := by field_simp
  simp only [q70, Complex.star_def, Complex.conj_ofReal]
  exact_mod_cast hr

private theorem q74 (c : ℂ) (a : LaurentMatrix) :
    adjoint (c • a) = star c • adjoint a := by
  ext e i j
  simp [q10, AddMonoidAlgebra.coeff_smul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, mul_comm]

private def q75 : LaurentMatrix := q70 • q62 q69

private theorem q76 : Paraunitary q75 := by
  have hs : star q69 = q69 := by simp [q69, Complex.star_def]
  have hs' : q69 ^ 2 = 35 := by
    unfold q69
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 35)
  unfold Paraunitary q75
  rw [q74, smul_mul_assoc, mul_smul_comm, smul_smul, q68 q69 hs hs',
    smul_smul, q73, one_smul]

private theorem q77 (e : Exp) (i j : Fin 2) :
    q75.coeff e i j = q70 * q61 q69 e i j := rfl

private theorem q78 (e : Exp) (h : q75.coeff e ≠ 0) : e ∈ q60 := by
  by_contra hn
  apply h
  ext i j
  simp [q77, q61, hn]

private theorem q79 (sx sy : Bool) (e : Exp)
    (hx : e.1 = if sx then 2 else 0) (hy : e.2 = if sy then 2 else 0)
    (hn : q75.coeff e ≠ 0) :
    AtTop (q3 sx sy) q75 e := by
  refine ⟨hn, ?_⟩
  intro f hf
  have hb := (q65 f).mp (q78 f hf)
  change toLex (q2 sx f.1, q2 sy f.2) ≤ toLex (q2 sx e.1, q2 sy e.2)
  rw [Prod.Lex.toLex_le_toLex']
  cases sx <;> cases sy <;> simp [q2] at hx hy ⊢ <;> omega

private theorem q80 : AtTop (q3 false false) q75 (0, 0) := by
  apply q79 false false _ rfl rfl
  intro h
  have hz := congrFun (congrFun h 1) 0
  norm_num [q77, q61, q65, q59, q72, q71] at hz

private theorem q81 : AtTop (q3 true false) q75 (2, 0) := by
  apply q79 true false _ rfl rfl
  intro h
  have hz := congrFun (congrFun h 1) 0
  norm_num [q77, q61, q65, q59, q72, q71] at hz

private theorem q82 : AtTop (q3 true true) q75 (2, 2) := by
  apply q79 true true _ rfl rfl
  intro h
  have hz := congrFun (congrFun h 0) 0
  norm_num [q77, q61, q65, q59, q72, q71] at hz

private def q83 (a b : Mat) : ℂ := a 0 0 * b 1 0 - a 1 0 * b 0 0

private theorem q84 (c : Mat) (i : Fin 2) (v w : Fin 2 → ℂ) :
    q83 (q51 (fun j => c j i) v) (q51 (fun j => c j i) w) = 0 := by
  simp only [q83, q51, Matrix.of_apply]
  ring

private theorem q85 :
    q83 (q75.coeff (0, 0)) (q75.coeff (2, 0)) ≠ 0 := by
  norm_num [q83, q77, q61, q65, q59, q72, q71]

private theorem q86 :
    q83 (q75.coeff (0, 0)) (q75.coeff (2, 2)) ≠ 0 := by
  norm_num [q83, q77, q61, q65, q59, q72, q71]

private theorem q87 :
    q83 (q75.coeff (2, 0)) (q75.coeff (2, 2)) ≠ 0 := by
  norm_num [q83, q77, q61, q65, q59, q72, q71]

theorem OMA.solution : type_of% @OMA.S_mo_25118.main := by
  refine ⟨q75, q76, ?_⟩
  rintro ⟨l, hl, he⟩
  obtain ⟨z, w, u, hu, hw, hr⟩ := q39 l hl
  obtain ⟨s, w', u', hu', hw', hn⟩ := q50 w u hu hw
  have ha : q75 = q19 (z + s) * q37 w' u' := by
    rw [← he, hr, hn, ← mul_assoc, q24]
  cases w' with
  | nil =>
    have h : q75 = AddMonoidAlgebra.single (z + s) u' := by
      simpa [q37, q19, q18] using ha
    have h00 : (0,0) = z + s := q6 (q4 false false) q80
      (by rw [h]; exact q5 _ _ _ (q30 hu'))
    have h22 : (2,2) = z + s := q6 (q4 true true) q82
      (by rw [h]; exact q5 _ _ _ (q30 hu'))
    have bad : ((0,0) : Exp) = (2,2) := h00.trans h22.symm
    exact (by decide : ((0,0) : Exp) ≠ (2,2)) bad
  | cons p w =>
    rcases p with ⟨c, d⟩
    have shape (sx sy : Bool) (p : Exp) (hp : AtTop (q3 sx sy) q75 p) :
        ∃ i v, q75.coeff p = q51 (fun j => c j i) v := by
      obtain ⟨q, hq, i, v, _, hv⟩ :=
        q57 _ (q4 sx sy) ((c, d) :: w) u' hw' hu'
      obtain ⟨ht, ht'⟩ := q58 (q4 sx sy) hq (z + s)
      rw [← ha] at ht ht'
      have e := q6 (q4 sx sy) hp ht
      exact ⟨i, v, by rw [e, ht', hv]⟩
    obtain ⟨i, v, hv⟩ := shape false false (0,0) q80
    obtain ⟨j, wv, hwv⟩ := shape true false (2,0) q81
    obtain ⟨k, tv, htv⟩ := shape true true (2,2) q82
    have cl : i = j ∨ i = k ∨ j = k := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
    rcases cl with rfl | rfl | rfl
    · exact q85 (by simpa [hv, hwv] using q84 c i v wv)
    · exact q86 (by simpa [hv, htv] using q84 c i v tv)
    · exact q87 (by simpa [hwv, htv] using q84 c j wv tv)
