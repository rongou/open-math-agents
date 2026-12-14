import OMAStatements.S_mo_89001
import Mathlib

open scoped BigOperators
open Finset
open OMA.S_mo_89001

namespace OMA.Mo89001

variable {A B R : Type*}

private def leftPart (s : Multiset (A ⊕ B)) : Multiset A :=
  s.filterMap (Sum.elim some (fun _ => none))

private def rightPart (s : Multiset (A ⊕ B)) : Multiset B :=
  s.filterMap (Sum.elim (fun _ => none) some)

private theorem part_join (s : Multiset (A ⊕ B)) :
    (leftPart s).map Sum.inl + (rightPart s).map Sum.inr = s := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    unfold leftPart rightPart at *
    cases a with
    | inl a =>
        simp only [Multiset.filterMap_cons, Sum.elim_inl]
        simp [Multiset.cons_add, ih]
    | inr b =>
        simp only [Multiset.filterMap_cons, Sum.elim_inr]
        simp [Multiset.add_cons, ih]

private theorem filterMap_none (s : Multiset A) :
    (s.filterMap (fun _ => (none : Option B))) = 0 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih => rw [Multiset.filterMap_cons_none _ _ rfl, ih]

private theorem left_join (a : Multiset A) (b : Multiset B) :
    leftPart (a.map Sum.inl + b.map Sum.inr) = a := by
  simp [leftPart, Multiset.filterMap_add, Multiset.filterMap_map, Function.comp_def, filterMap_none]

private theorem right_join (a : Multiset A) (b : Multiset B) :
    rightPart (a.map Sum.inl + b.map Sum.inr) = b := by
  simp [rightPart, Multiset.filterMap_add, Multiset.filterMap_map, Function.comp_def, filterMap_none]

private theorem symSigma_ext {n : ℕ}
    {x y : Σ i : Fin (n+1), Sym A i × Sym B (n-i)}
    (hi : x.1 = y.1) (ha : x.2.1.1 = y.2.1.1) (hb : x.2.2.1 = y.2.2.1) : x = y := by
  rcases x with ⟨i, a, b⟩
  rcases y with ⟨j, c, d⟩
  dsimp at hi ha hb
  subst j
  cases Subtype.ext ha
  cases Subtype.ext hb
  rfl

private def symSplit (n : ℕ) :
    Sym (A ⊕ B) n ≃ Σ i : Fin (n+1), Sym A i × Sym B (n-i) where
  toFun s := by
    have h := congrArg Multiset.card (part_join s.1)
    simp only [Multiset.card_add, Multiset.card_map, s.2] at h
    exact ⟨⟨(leftPart s.1).card, by omega⟩, ⟨leftPart s.1, rfl⟩,
      ⟨rightPart s.1, by change (rightPart s.1).card = n - (leftPart s.1).card; omega⟩⟩
  invFun t := ⟨t.2.1.1.map Sum.inl + t.2.2.1.map Sum.inr, by
    simp only [Multiset.card_add, Multiset.card_map, t.2.1.2, t.2.2.2]
    have := t.1.isLt
    omega⟩
  left_inv s := Subtype.ext (part_join s.1)
  right_inv := by
    rintro ⟨i, ⟨a, ha⟩, ⟨b, hb⟩⟩
    apply symSigma_ext
    · apply Fin.ext
      exact (congrArg Multiset.card (left_join a b)).trans ha
    · exact left_join a b
    · exact right_join a b

private noncomputable def W [CommMonoid R] (w : A → R) (s : Multiset A) : R :=
  (s.map w).prod

private noncomputable def P [CommSemiring R] [Fintype A] [DecidableEq A]
    (e : Bool) (n : ℕ) (w : A → R) : R :=
  ∑ s : Sym A n, if e = true → s.1.Nodup then W w s.1 else 0

private theorem W_join [CommMonoid R] (a : Multiset A) (b : Multiset B)
    (u : A → R) (v : B → R) :
    W (Sum.elim u v) (a.map Sum.inl + b.map Sum.inr) = W u a * W v b := by
  simp [W, Multiset.map_map, Function.comp_def]

private theorem nodup_join (a : Multiset A) (b : Multiset B) :
    (a.map (@Sum.inl A B) + b.map Sum.inr).Nodup ↔ a.Nodup ∧ b.Nodup := by
  simp [Multiset.nodup_add, Multiset.nodup_map_iff_of_injective Sum.inl_injective,
    Multiset.nodup_map_iff_of_injective Sum.inr_injective, Multiset.disjoint_left]

private theorem P_sum [CommSemiring R] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : Bool) (n : ℕ) (u : A → R) (v : B → R) :
    P e n (Sum.elim u v) = ∑ i ∈ range (n+1), P e i u * P e (n-i) v := by
  classical
  unfold P
  rw [← (symSplit (A := A) (B := B) n).symm.sum_comp, Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change (if e = true → (a.1.map Sum.inl + b.1.map Sum.inr).Nodup
    then W (Sum.elim u v) (a.1.map Sum.inl + b.1.map Sum.inr) else 0) = _
  cases e
  · simp [W_join]
  · simp only [W_join, nodup_join, true_implies]
    split_ifs <;> first | rfl | simp_all

private theorem P_false {d : ℕ} [Fintype A] [DecidableEq A]
    (n : ℕ) (w : A → MvPolynomial (Fin d) ℤ) :
    P false n w = compSym n w := by simp [P, compSym, W]

private def nodupEquiv [DecidableEq A] (n : ℕ) :
    {s : Sym A n // s.1.Nodup} ≃ {s : Finset A // s.card = n} where
  toFun s := ⟨⟨s.1.1, s.2⟩, s.1.2⟩
  invFun s := ⟨⟨s.1.1, s.2⟩, s.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem P_true [CommSemiring R] [Fintype A] [DecidableEq A] (n : ℕ) (w : A → R) :
    P true n w = ∑ s ∈ (univ : Finset A).powersetCard n, ∏ i ∈ s, w i := by
  classical
  simp only [P, true_implies, ← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  let e : {s : Sym A n // s.1.Nodup} ≃ {s : Finset A // s ∈ (univ : Finset A).powersetCard n} :=
    (nodupEquiv n).trans (Equiv.subtypeEquivRight (by simp [Finset.mem_powersetCard]))
  have hu : Finset.subtype (fun s : Sym A n => s.1.Nodup) univ =
      (univ : Finset {s : Sym A n // s.1.Nodup}) := by
    ext x
    exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_subtype.mpr (Finset.mem_univ _)⟩
  rw [hu]
  calc
    _ = ∑ s : {s : Finset A // s ∈ (univ : Finset A).powersetCard n}, ∏ i ∈ s.1, w i :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach _ (fun s => ∏ i ∈ s, w i)

private theorem P_reindex [CommSemiring R] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (f : A ≃ B) (e : Bool) (n : ℕ) (w : B → R) :
    P e n (w ∘ f) = P e n w := by
  unfold P
  refine Fintype.sum_equiv (Sym.equivCongr f) _ _ ?_
  intro s
  change _ = (if e = true → (s.1.map f).Nodup then W w (s.1.map f) else 0)
  simp [Multiset.nodup_map_iff_of_injective f.injective, W, Multiset.map_map]

private theorem P_map {T : Type*} [CommSemiring R] [CommSemiring T]
    [Fintype A] [DecidableEq A] (f : R →+* T) (e : Bool) (n : ℕ) (w : A → R) :
    f (P e n w) = P e n (f ∘ w) := by
  simp only [P, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · simp [W, map_multiset_prod, Multiset.map_map]
  · exact map_zero f

private theorem P_zero [CommSemiring R] [Fintype A] [DecidableEq A]
    (e : Bool) (w : A → R) : P e 0 w = 1 := by
  unfold P
  rw [Finset.sum_eq_single (Sym.nil : Sym A 0)]
  · cases e <;> simp [W, Sym.nil]
  · intro s _ h
    exact (h (Subtype.ext (Multiset.card_eq_zero.mp s.2))).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem P_const [CommSemiring R] [Fintype A] [DecidableEq A] [Unique A]
    (n : ℕ) (x : R) : P false n (fun _ : A => x) = x^n := by
  unfold P
  let s : Sym A n := ⟨Multiset.replicate n default, by simp⟩
  rw [Finset.sum_eq_single s]
  · simp [W, s]
  · intro t _ h
    exact (h (Subtype.ext (Multiset.eq_replicate.mpr ⟨t.2, fun _ _ => Subsingleton.elim _ _⟩))).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem P_singleExt [CommSemiring R] (n : ℕ) (x : R) :
    P true n (fun _ : Fin 1 => x) = if n = 0 then 1 else if n = 1 then x else 0 := by
  rcases n with _ | _ | n
  · simp [P_zero]
  · rw [P_true, Finset.powersetCard_one]
    simp
  · rw [P_true, Finset.powersetCard_eq_empty.mpr (by simp)]
    simp

private theorem P_one [CommSemiring R] [Fintype A] [DecidableEq A]
    (e : Bool) (w : A → R) : P e 1 w = ∑ i, w i := by
  cases e
  · let f : A ≃ Sym A 1 :=
      { toFun := fun a => ⟨{a}, rfl⟩
        invFun := fun s => (Multiset.card_eq_one.mp s.2).choose
        left_inv := fun a => by
          have h := (Multiset.card_eq_one.mp (show ({a} : Multiset A).card = 1 from rfl)).choose_spec
          simpa only [Multiset.singleton_inj] using h.symm
        right_inv := fun s => Subtype.ext (Multiset.card_eq_one.mp s.2).choose_spec.symm }
    unfold P
    rw [← f.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    change (if false = true → ({i} : Multiset A).Nodup then W w {i} else 0) = w i
    simp [W]
  · rw [P_true, Finset.powersetCard_one]
    simp

private def headEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n+1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))

private theorem head_inl (n : ℕ) (i : Fin 1) : headEquiv n (Sum.inl i) = 0 := by
  apply Fin.ext
  exact Fin.val_eq_zero i

private theorem head_inr (n : ℕ) (i : Fin n) : headEquiv n (Sum.inr i) = i.succ := by
  apply Fin.ext
  change 1 + i.val = i.val + 1
  omega

private theorem P_head [CommSemiring R] (e : Bool) (n d : ℕ) (w : Fin (d+1) → R) :
    P e n w = ∑ i ∈ range (n+1), P e i (fun _ : Fin 1 => w 0) * P e (n-i) (w ∘ Fin.succ) := by
  have h : w ∘ headEquiv d = Sum.elim (fun _ : Fin 1 => w 0) (w ∘ Fin.succ) := by
    funext a
    cases a <;> simp [Function.comp_def, head_inl, head_inr]
  rw [← P_reindex (headEquiv d), h, P_sum]

private theorem P_empty [CommSemiring R] [Fintype A] [DecidableEq A] [IsEmpty A]
    (e : Bool) (n : ℕ) (w : A → R) : P e (n+1) w = 0 := by
  have : IsEmpty (Sym A (n+1)) := ⟨fun s => by
    have h : s.1 ≠ 0 := fun h => Nat.succ_ne_zero n (s.2.symm.trans (congrArg Multiset.card h))
    exact (Multiset.exists_mem_of_ne_zero h).elim (fun a _ => isEmptyElim a)⟩
  simp [P]

private theorem hs_head [CommSemiring R] (m d : ℕ) (w : Fin (d+1) → R) :
    P false (m+1) w = P false (m+1) (w ∘ Fin.succ) + w 0 * P false m w := by
  rw [P_head false (m+1), P_head false m, Finset.sum_range_succ']
  simp only [P_const, pow_zero, Nat.sub_zero, one_mul, Finset.mul_sum, pow_succ']
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have he : m+1-(i+1) = m-i := by omega
  rw [he, mul_assoc]

private theorem es_head [CommSemiring R] (m d : ℕ) (w : Fin (d+1) → R) :
    P true (m+1) w = P true (m+1) (w ∘ Fin.succ) + w 0 * P true m (w ∘ Fin.succ) := by
  rw [P_head, Finset.sum_range_succ', Finset.sum_range_succ']
  simp [P_singleExt, add_comm]

private noncomputable def series [CommRing R] [Fintype A] [DecidableEq A]
    (e : Bool) (w : A → R) : PowerSeries R :=
  PowerSeries.mk fun n => (if e then (-1 : R)^n else 1) * P e n w

private theorem series_head [CommRing R] (e : Bool) (d : ℕ) (w : Fin (d+1) → R) :
    series e w = series e (fun _ : Fin 1 => w 0) * series e (w ∘ Fin.succ) := by
  apply PowerSeries.ext
  intro n
  simp only [series, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [P_head, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h : i + (n-i) = n := by omega
  cases e
  · simp
  · simp only [if_true]
    have hp : (-1 : R)^n = (-1 : R)^i * (-1 : R)^(n-i) := by
      conv_lhs => rw [← h, pow_add]
    rw [hp]
    ring

private theorem series_single [CommRing R] (x : R) :
    series true (fun _ : Fin 1 => x) * series false (fun _ : Fin 1 => x) = 1 := by
  apply PowerSeries.ext
  intro n
  simp only [series, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_one]
  rcases n with _ | n
  · simp [P_singleExt, P_const]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [P_singleExt, P_const, pow_succ', add_comm]

private theorem series_cancel [CommRing R] (d : ℕ) (w : Fin d → R) :
    series true w * series false w = 1 := by
  induction d with
  | zero =>
      apply PowerSeries.ext
      intro n
      simp only [series, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_one]
      cases n with
      | zero => simp [P_zero]
      | succ n =>
        apply Finset.sum_eq_zero
        intro i hi
        cases i with
        | zero => simp [P_empty]
        | succ i => simp [P_empty]
  | succ d ih =>
      rw [series_head true, series_head false]
      rw [mul_mul_mul_comm, series_single, ih, mul_one]

private theorem newton [CommRing R] (d n : ℕ) (w : Fin d → R) (hn : 0 < n) :
    ∑ i ∈ range (n+1), (-1 : R)^i * (P false (n-i) w * P true i w) = 0 := by
  have h := congrArg (PowerSeries.coeff n) (series_cancel d w)
  simp only [series, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_one,
    if_neg (Nat.ne_of_gt hn)] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  ring

private theorem split2 [CommRing R] (d : ℕ) (w : Fin d → R) :
    P false 2 w + P true 2 w = (∑ i, w i)^2 := by
  have h := newton d 2 w (by decide)
  simp [Finset.sum_range_succ, P_zero, P_one] at h
  linear_combination h

private theorem ext2 [CommRing R] (d : ℕ) (w : Fin d → R) :
    2 * P true 2 w = (∑ i, w i)^2 - ∑ i, (w i)^2 := by
  induction d with
  | zero => simp [P_empty]
  | succ d ih =>
    rw [es_head, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [P_one] at *
    have h := ih (w ∘ Fin.succ)
    simp only [Function.comp_apply] at h ⊢
    linear_combination h

private theorem symChar_eq_P (d n : ℕ) : symChar d n = P false n MvPolynomial.X := by
  simp [symChar, symWeights, P, W]

private theorem extChar_eq_P (d n : ℕ) : extChar d n = P true n MvPolynomial.X := by
  rw [P_true, extChar, Finset.univ_eq_attach]
  exact Finset.sum_attach _ (fun s => ∏ i ∈ s, MvPolynomial.X i)

private theorem P_ext {d : ℕ} [Fintype A] [DecidableEq A]
    (n : ℕ) (w : A → MvPolynomial (Fin d) ℤ) :
    P true n w = compExt n w := P_true n w

private theorem split2_gen [CommRing R] [Fintype A] [DecidableEq A] (w : A → R) :
    P false 2 w + P true 2 w = (∑ i, w i)^2 := by
  classical
  let e := (Fintype.equivFin A).symm
  rw [← P_reindex e, ← P_reindex e, ← Fintype.sum_equiv e (fun j => w (e j)) w (fun _ => rfl)]
  exact split2 (Fintype.card A) (w ∘ e)

private theorem ext2_gen [CommRing R] [Fintype A] [DecidableEq A] (w : A → R) :
    2 * P true 2 w = (∑ i, w i)^2 - ∑ i, (w i)^2 := by
  classical
  let e := (Fintype.equivFin A).symm
  rw [← P_reindex e, ← Fintype.sum_equiv e (fun j => w (e j)) w (fun _ => rfl),
    ← Fintype.sum_equiv e (fun j => (w (e j))^2) (fun i => (w i)^2) (fun _ => rfl)]
  exact ext2 (Fintype.card A) (w ∘ e)

private theorem sym2_gen [CommRing R] [Fintype A] [DecidableEq A] (w : A → R) :
    2 * P false 2 w = (∑ i, w i)^2 + ∑ i, (w i)^2 := by
  have h1 := split2_gen w
  have h2 := ext2_gen w
  linear_combination 2 * h1 - h2

private theorem schur21Char_eq_sum (d : ℕ) :
    schur21Char d = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      if a ≤ b ∧ a < c then MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c else 0 := by
  rw [schur21Char, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]

private theorem schur21Char_succ (d : ℕ) :
    schur21Char (d + 1) =
      MvPolynomial.X 0 * P false 1 MvPolynomial.X * P false 1 (MvPolynomial.X ∘ Fin.succ) +
      MvPolynomial.rename Fin.succ (schur21Char d) := by
  rw [schur21Char_eq_sum (d + 1), Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.zero_le, true_and, P_one, Function.comp_apply, Finset.mul_sum,
      Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_pos]
  · rw [schur21Char_eq_sum d, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fin.sum_univ_succ, map_sum]
    have ha : ¬ a.succ ≤ (0 : Fin (d + 1)) := not_le_of_gt (Fin.succ_pos a)
    simp only [ha, false_and, if_false, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro b _
    rw [Fin.sum_univ_succ, map_sum]
    have hc : ¬ a.succ < (0 : Fin (d + 1)) := not_lt_of_ge (Fin.zero_le _)
    simp only [hc, and_false, if_false, zero_add,
      Fin.succ_le_succ_iff, Fin.succ_lt_succ_iff]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs
    · simp [map_mul, MvPolynomial.rename_X]
    · simp

private theorem schur21_sym (d : ℕ) :
    schur21Char d = symChar d 2 * symChar d 1 - symChar d 3 := by
  simp only [symChar_eq_P]
  induction d with
  | zero =>
    simp [schur21Char, P_empty]
  | succ d ih =>
    rw [schur21Char_succ]
    have hih := congrArg (MvPolynomial.rename Fin.succ) ih
    have hmap (k : ℕ) : MvPolynomial.rename Fin.succ
        (P false k (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ)) =
        P false k (MvPolynomial.X ∘ Fin.succ) := by
      simpa [Function.comp_def, MvPolynomial.rename_X] using
        P_map (MvPolynomial.rename Fin.succ :
          MvPolynomial (Fin d) ℤ →ₐ[ℤ] MvPolynomial (Fin (d + 1)) ℤ).toRingHom
          false k MvPolynomial.X
    simp only [map_sub, map_mul, hmap] at hih
    have hs1 := hs_head 0 d (MvPolynomial.X : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℤ)
    have hs2 := hs_head 1 d (MvPolynomial.X : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℤ)
    have hs3 := hs_head 2 d (MvPolynomial.X : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℤ)
    rw [P_zero, mul_one] at hs1
    rw [hih, hs3, hs2, hs1]
    ring

private theorem schur21_all (d : ℕ) :
    schur21Char d = symChar d 2 * symChar d 1 - symChar d 3 ∧
    schur21Char d = extChar d 2 * extChar d 1 - extChar d 3 ∧
    (symChar d 1) ^ 3 = symChar d 3 + extChar d 3 + 2 * schur21Char d := by
  have h1 := schur21_sym d
  have hn3 := newton d 3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ) (by decide)
  have hs2 := split2 d (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ)
  simp [Finset.sum_range_succ, P_zero, P_one] at hn3
  simp only [symChar_eq_P, extChar_eq_P, P_one] at h1 ⊢
  refine ⟨h1, ?_, ?_⟩
  · linear_combination h1 - hn3
  · linear_combination hn3 - (∑ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℤ)) * hs2 - 2 * h1

private theorem mul_left_cancel_four {d : ℕ} {a b : MvPolynomial (Fin d) ℤ}
    (h : (4 : MvPolynomial (Fin d) ℤ) * a = 4 * b) : a = b := by
  have h4 : (4 : MvPolynomial (Fin d) ℤ) ≠ 0 := by
    intro hc
    have he : (4 : ℤ) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (MvPolynomial.constantCoeff : MvPolynomial (Fin d) ℤ →+* ℤ) hc
    exact (by decide : (4 : ℤ) ≠ 0) he
  exact mul_left_cancel₀ h4 h

private theorem cauchy2 {d : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (w₁ : ι₁ → MvPolynomial (Fin d) ℤ) (w₂ : ι₂ → MvPolynomial (Fin d) ℤ) :
    compSym 2 (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) =
      compSym 2 w₁ * compSym 2 w₂ + compExt 2 w₁ * compExt 2 w₂ ∧
    compExt 2 (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) =
      compSym 2 w₁ * compExt 2 w₂ + compExt 2 w₁ * compSym 2 w₂ := by
  simp only [← P_false, ← P_ext]
  have hs1 := sym2_gen w₁
  have hs2 := sym2_gen w₂
  have he1 := ext2_gen w₁
  have he2 := ext2_gen w₂
  have hs12 := sym2_gen (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2)
  have he12 := ext2_gen (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2)
  have hp1 : (∑ p : ι₁ × ι₂, w₁ p.1 * w₂ p.2) = (∑ i, w₁ i) * (∑ j, w₂ j) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hp2 : (∑ p : ι₁ × ι₂, (w₁ p.1 * w₂ p.2)^2) = (∑ i, (w₁ i)^2) * (∑ j, (w₂ j)^2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp only [mul_pow]
  rw [hp1, hp2] at hs12 he12
  refine ⟨mul_left_cancel_four ?_, mul_left_cancel_four ?_⟩
  · calc
      (4 : MvPolynomial (Fin d) ℤ) * P false 2 (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2)
        = 2 * (2 * P false 2 (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2)) := by ring
      _ = 2 * (((∑ i, w₁ i) * (∑ j, w₂ j))^2 + (∑ i, w₁ i ^ 2) * (∑ j, w₂ j ^ 2)) := by rw [hs12]
      _ = ((∑ i, w₁ i)^2 + ∑ i, w₁ i ^ 2) * ((∑ j, w₂ j)^2 + ∑ j, w₂ j ^ 2) +
          ((∑ i, w₁ i)^2 - ∑ i, w₁ i ^ 2) * ((∑ j, w₂ j)^2 - ∑ j, w₂ j ^ 2) := by ring
      _ = (2 * P false 2 w₁) * (2 * P false 2 w₂) + (2 * P true 2 w₁) * (2 * P true 2 w₂) := by
          rw [hs1, hs2, he1, he2]
      _ = 4 * (P false 2 w₁ * P false 2 w₂ + P true 2 w₁ * P true 2 w₂) := by ring
  · calc
      (4 : MvPolynomial (Fin d) ℤ) * P true 2 (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2)
        = 2 * (2 * P true 2 (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2)) := by ring
      _ = 2 * (((∑ i, w₁ i) * (∑ j, w₂ j))^2 - (∑ i, w₁ i ^ 2) * (∑ j, w₂ j ^ 2)) := by rw [he12]
      _ = ((∑ i, w₁ i)^2 + ∑ i, w₁ i ^ 2) * ((∑ j, w₂ j)^2 - ∑ j, w₂ j ^ 2) +
          ((∑ i, w₁ i)^2 - ∑ i, w₁ i ^ 2) * ((∑ j, w₂ j)^2 + ∑ j, w₂ j ^ 2) := by ring
      _ = (2 * P false 2 w₁) * (2 * P true 2 w₂) + (2 * P true 2 w₁) * (2 * P false 2 w₂) := by
          rw [hs1, hs2, he1, he2]
      _ = 4 * (P false 2 w₁ * P true 2 w₂ + P true 2 w₁ * P false 2 w₂) := by ring

private theorem P_false_ones [Fintype A] [DecidableEq A] (k : ℕ) :
    P false k (fun _ : A => (1 : ℤ)) = (Fintype.card (Sym A k) : ℤ) := by
  simp [P, W]

private theorem P_true_ones [Fintype A] [DecidableEq A] (k : ℕ) :
    P true k (fun _ : A => (1 : ℤ)) = (Nat.choose (Fintype.card A) k : ℤ) := by
  simp [P_true, Finset.card_powersetCard]

private theorem eval_symWeights (d k : ℕ) :
    MvPolynomial.eval (fun _ : Fin d => (1 : ℤ)) ∘ symWeights d k = fun _ => 1 := by
  funext m
  simp [symWeights, map_multiset_prod, Multiset.map_map]

private theorem noncomm1 : compSym 2 (extWeights 2 2) ≠ compExt 2 (symWeights 2 2) := by
  intro h
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℤ))) h
  rw [← P_false, ← P_ext, P_map, P_map] at h1
  have hw1 : (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℤ)) ∘ extWeights 2 2) = fun _ => 1 := by
    funext s
    simp [extWeights]
  rw [hw1, eval_symWeights, P_false_ones, P_true_ones] at h1
  have hc : Fintype.card { s : Finset (Fin 2) // s ∈ (univ : Finset (Fin 2)).powersetCard 2 } = 1 := by
    simp
  simp only [Sym.card_sym_eq_choose, Fintype.card_fin, hc] at h1
  norm_num at h1

private theorem noncomm2 : compSym 2 (symWeights 3 3) ≠ compSym 3 (symWeights 3 2) := by
  intro h
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℤ))) h
  rw [← P_false, ← P_false, P_map, P_map, eval_symWeights, eval_symWeights,
    P_false_ones, P_false_ones] at h1
  simp only [Sym.card_sym_eq_choose, Fintype.card_fin] at h1
  norm_num [Nat.choose] at h1

private theorem fin2_count_sum (u : Multiset (Fin 2)) : u.count 0 + u.count 1 = u.card := by
  rw [← Multiset.sum_count_eq_card (s := univ) (m := u) (fun a _ => mem_univ a),
    Fin.sum_univ_two]

private def sym2Equiv (n : ℕ) : Sym (Fin 2) n ≃ Fin (n + 1) where
  toFun s := ⟨s.1.count 1, by
    have := Multiset.count_le_card (1 : Fin 2) s.1
    rw [s.2] at this
    omega⟩
  invFun k := ⟨Multiset.replicate (n - k.1) 0 + Multiset.replicate k.1 1, by
    simp only [Multiset.card_add, Multiset.card_replicate]
    omega⟩
  left_inv s := by
    apply Subtype.ext
    ext x
    have hsum := fin2_count_sum s.1
    rw [s.2] at hsum
    have hzero : n - s.1.count 1 = s.1.count 0 := (Nat.eq_sub_of_add_eq hsum).symm
    change (Multiset.replicate (n - s.1.count 1) (0 : Fin 2) +
      Multiset.replicate (s.1.count 1) (1 : Fin 2)).count x = s.1.count x
    fin_cases x
    · simpa [Multiset.count_add, Multiset.count_replicate] using hzero
    · simp [Multiset.count_add, Multiset.count_replicate]
  right_inv k := by
    apply Fin.ext
    simp [Multiset.count_add, Multiset.count_replicate]

private theorem symWeights2_equiv (n : ℕ) (k : Fin (n + 1)) :
    symWeights 2 n ((sym2Equiv n).symm k) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (n - k.1) *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ k.1 := by
  change (Multiset.map MvPolynomial.X
    (Multiset.replicate (n - k.1) (0 : Fin 2) + Multiset.replicate k.1 (1 : Fin 2))).prod = _
  simp [Multiset.map_replicate]

private theorem w_fin_prod (m n : ℕ) (s : Sym (Fin (n + 1)) m) :
    W (fun k : Fin (n + 1) => (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (n - k.1) *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ k.1) s.1 =
      MvPolynomial.X 0 ^ (m * n - (s.1.map Fin.val).sum) *
      MvPolynomial.X 1 ^ (s.1.map Fin.val).sum := by
  have h1 : ∀ u : Multiset (Fin (n + 1)),
      W (fun k : Fin (n + 1) => (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (n - k.1) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ k.1) u =
        MvPolynomial.X 0 ^ (u.map (fun k => n - k.1)).sum *
        MvPolynomial.X 1 ^ (u.map Fin.val).sum := by
    intro u
    induction u using Multiset.induction_on with
    | empty => simp [W]
    | cons a u ih =>
      simp only [W, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at ih ⊢
      rw [ih]
      simp only [pow_add]
      ring
  have h2 : ∀ u : Multiset (Fin (n + 1)),
      (u.map (fun k : Fin (n + 1) => n - k.1)).sum + (u.map Fin.val).sum = u.card * n := by
    intro u
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a u ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
      have ha : a.1 ≤ n := Nat.lt_succ_iff.mp a.2
      omega
  have hs := h2 s.1
  rw [s.2] at hs
  have he : (s.1.map (fun k => n - k.1)).sum = m * n - (s.1.map Fin.val).sum := by omega
  rw [h1, he]

private def countGt {n : ℕ} (u : Multiset (Fin (n + 1))) (j : Fin n) : ℕ :=
  u.countP (fun a => j.1 < a.1)

private def countGe {n : ℕ} (u : Multiset (Fin (n + 1))) (k : ℕ) : ℕ :=
  u.countP (fun a => k ≤ a.1)

private theorem count_add_countGe {n : ℕ} (u : Multiset (Fin (n + 1))) (k : Fin (n + 1)) :
    u.count k + countGe u (k.1 + 1) = countGe u k.1 := by
  induction u using Multiset.induction_on with
  | empty => simp [countGe]
  | cons a u ih =>
    simp only [countGe, Multiset.count_cons, Multiset.countP_cons] at ih ⊢
    by_cases h : k = a
    · subst a
      simp only [Nat.not_succ_le_self, if_false, le_refl]
      omega
    · have hne : k.1 ≠ a.1 := fun hv => h (Fin.ext hv)
      simp only [if_neg h]
      split_ifs <;> omega

private theorem eq_of_countGt {n : ℕ} {u v : Multiset (Fin (n + 1))}
    (hc : u.card = v.card) (hg : ∀ j : Fin n, countGt u j = countGt v j) : u = v := by
  have hge : ∀ k : ℕ, k ≤ n + 1 → countGe u k = countGe v k := by
    intro k hk
    rcases k with _ | k
    · simpa [countGe, Multiset.countP_eq_card_filter] using hc
    · by_cases hkn : k < n
      · exact hg ⟨k, hkn⟩
      · have hk1 : k = n := by omega
        have hn1 (w : Multiset (Fin (n + 1))) : countGe w (n + 1) = 0 := by
          simp only [countGe, Multiset.countP_eq_card_filter, Multiset.card_eq_zero,
            Multiset.filter_eq_nil]
          intro a _
          exact Nat.not_le_of_lt a.2
        rw [hk1, hn1, hn1]
  ext k
  have hu := count_add_countGe u k
  have hv := count_add_countGe v k
  have h1 := hge k.1 (by omega)
  have h2 := hge (k.1 + 1) (by omega)
  omega

private theorem countGt_antitone {n : ℕ} (u : Multiset (Fin (n + 1))) :
    Antitone (countGt u) := by
  intro r₁ r₂ hr
  have hr' : r₁.1 ≤ r₂.1 := hr
  induction u using Multiset.induction_on with
  | empty => simp [countGt]
  | cons a u ih =>
    simp only [countGt, Multiset.countP_cons] at ih ⊢
    split_ifs <;> omega

private theorem fin_card_lt (n k : ℕ) (hk : k ≤ n) :
    ((univ : Finset (Fin n)).filter (fun r : Fin n => r.1 < k)).card = k := by
  have h : (range n).filter (· < k) = range k := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun x => if x < k then 1 else 0) n,
    ← Finset.sum_filter, ← Finset.card_eq_sum_ones, h, Finset.card_range]

private theorem card_filter_antitone {n : ℕ} (b : Fin n → ℕ)
    (hb : Antitone b) (j : Fin n) (i : ℕ) :
    j.1 < ((univ : Finset (Fin n)).filter (fun r => i < b r)).card ↔ i < b j := by
  constructor
  · intro hj
    by_contra hi
    have hsub : (univ : Finset (Fin n)).filter (fun r => i < b r) ⊆
        (univ : Finset (Fin n)).filter (fun r => r.1 < j.1) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      by_contra hrj
      have hbr : b r ≤ b j := hb (show j ≤ r from Nat.le_of_not_gt hrj)
      omega
    have hle := Finset.card_le_card hsub
    rw [fin_card_lt n j.1 (Nat.le_of_lt j.2)] at hle
    omega
  · intro hi
    have hsub : (univ : Finset (Fin n)).filter (fun r => r.1 < j.1 + 1) ⊆
        (univ : Finset (Fin n)).filter (fun r => i < b r) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hbj : b j ≤ b r := hb (show r ≤ j from Nat.lt_succ_iff.mp hr)
      omega
    have hle := Finset.card_le_card hsub
    rw [fin_card_lt n (j.1 + 1) j.2] at hle
    omega

private theorem countGt_le_card {n : ℕ} (u : Multiset (Fin (n+1))) (j : Fin n) :
    countGt u j ≤ u.card := Multiset.countP_le_card _ _

private def hermiteMap (m n : ℕ) (s : Sym (Fin (n + 1)) m) : Sym (Fin (m + 1)) n :=
  ⟨(univ : Finset (Fin n)).val.map fun j =>
    ⟨countGt s.1 j, Nat.lt_succ_of_le ((countGt_le_card s.1 j).trans_eq s.2)⟩,
   by simp⟩

private theorem hermiteMap_count (m n : ℕ) (s : Sym (Fin (n + 1)) m) (i : Fin m) :
    countGt (hermiteMap m n s).1 i =
      ((univ : Finset (Fin n)).filter (fun j => i.1 < countGt s.1 j)).card := by
  simp only [countGt, Multiset.countP_eq_card_filter, hermiteMap, Multiset.filter_map,
    Multiset.card_map]
  rfl

private theorem hermiteMap_invol (m n : ℕ) (s : Sym (Fin (n + 1)) m) :
    hermiteMap n m (hermiteMap m n s) = s := by
  apply Subtype.ext
  apply eq_of_countGt
  · exact (hermiteMap n m (hermiteMap m n s)).2.trans s.2.symm
  · intro j
    rw [hermiteMap_count]
    have hf : (univ : Finset (Fin m)).filter
        (fun i => j.1 < countGt (hermiteMap m n s).1 i) =
        univ.filter (fun i : Fin m => i.1 < countGt s.1 j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hermiteMap_count]
      exact card_filter_antitone (countGt s.1) (countGt_antitone s.1) j i.1
    rw [hf, fin_card_lt m _ ((countGt_le_card s.1 j).trans_eq s.2)]

private theorem hermiteMap_sum (m n : ℕ) (s : Sym (Fin (n + 1)) m) :
    ((hermiteMap m n s).1.map Fin.val).sum = (s.1.map Fin.val).sum := by
  simp only [hermiteMap, Multiset.map_map, Function.comp_def]
  change ∑ j : Fin n, countGt s.1 j = (s.1.map Fin.val).sum
  have aux (u : Multiset (Fin (n + 1))) :
      ∑ j : Fin n, countGt u j = (u.map Fin.val).sum := by
    induction u using Multiset.induction_on with
    | empty => simp [countGt]
    | cons a u ih =>
      simp only [countGt, Multiset.countP_cons, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
      rw [Finset.sum_add_distrib, ih, add_comm]
      congr 1
      rw [← Finset.card_filter]
      exact fin_card_lt n a.1 (Nat.lt_succ_iff.mp a.2)
  exact aux s.1

private def hermiteEquiv (m n : ℕ) : Sym (Fin (n + 1)) m ≃ Sym (Fin (m + 1)) n where
  toFun := hermiteMap m n
  invFun := hermiteMap n m
  left_inv := hermiteMap_invol m n
  right_inv := hermiteMap_invol n m

private theorem hermite (m n : ℕ) :
    compSym m (symWeights 2 n) = compSym n (symWeights 2 m) := by
  rw [← P_false, ← P_false]
  rw [← P_reindex (sym2Equiv n).symm, ← P_reindex (sym2Equiv m).symm]
  have hw (k : ℕ) : symWeights 2 k ∘ (sym2Equiv k).symm =
      fun x : Fin (k + 1) => (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (k - x.1) *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ x.1 := by
    funext x
    exact symWeights2_equiv k x
  rw [hw n, hw m]
  unfold P
  refine Fintype.sum_equiv (hermiteEquiv m n) _ _ ?_
  intro s
  change W _ s.1 = W _ (hermiteMap m n s).1
  rw [w_fin_prod m n s, w_fin_prod n m (hermiteMap m n s), hermiteMap_sum m n s, mul_comm n m]

private theorem solution_aux : type_of% @OMA.S_mo_89001.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, noncomm1, noncomm2⟩, hermite⟩
  · intro d n hn
    simp only [symChar_eq_P, extChar_eq_P, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact newton d n MvPolynomial.X hn
  · exact schur21_all
  · intro d ι _ _ w
    rw [← P_false, ← P_ext]
    exact split2_gen w
  · intro d n ι₁ ι₂ _ _ _ _ w₁ w₂
    simp only [← P_false, P_sum]
  · intro d n ι₁ ι₂ _ _ _ _ w₁ w₂
    simp only [← P_ext, P_sum]
  · intro d ι₁ ι₂ _ _ _ _ w₁ w₂
    exact cauchy2 w₁ w₂
  · intro d m n
    simp [compPow, powChar, ← pow_mul, Nat.mul_comm n m]

end OMA.Mo89001

theorem OMA.solution : type_of% @OMA.S_mo_89001.main := OMA.Mo89001.solution_aux
