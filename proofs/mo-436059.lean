import OMAStatements.S_mo_436059

namespace OMA.P_mo_436059

open OMA.S_mo_436059

section Helpers

variable {R : Type} [CommRing R]

private theorem listRingSum_append (l1 l2 : List R) :
    listRingSum (l1 ++ l2) = listRingSum l1 + listRingSum l2 := by
  induction l1 with
  | nil => simp [listRingSum]
  | cons a t ih =>
    simp only [List.cons_append, listRingSum, ih, add_assoc]

private theorem listRingSum_map_mul (a : R) {α : Type} (l : List α) (f : α → R) :
    listRingSum (l.map (fun x => a * f x)) = a * listRingSum (l.map f) := by
  induction l with
  | nil => simp [listRingSum]
  | cons x t ih =>
    simp only [List.map_cons, listRingSum, ih, mul_add]

private theorem listRingSum_map_add {α : Type} (l : List α) (f g : α → R) :
    listRingSum (l.map (fun x => f x + g x)) =
      listRingSum (l.map f) + listRingSum (l.map g) := by
  induction l with
  | nil => simp [listRingSum]
  | cons x t ih =>
    simp only [List.map_cons, listRingSum, ih]
    rw [add_assoc, ← add_assoc (g x), add_comm (g x), add_assoc, ← add_assoc]

private theorem schurLinForm_ext {V : RMod R} {mu : Partition}
    {f1 f2 : SchurLinForm R V mu} (h : ∀ x, f1.toFun x = f2.toFun x) : f1 = f2 := by
  cases f1; cases f2; simp only [SchurLinForm.mk.injEq]; funext x; exact h x

private theorem schurDual_ext {V : RMod R} {mu : Partition}
    {φ1 φ2 : SchurDual R V mu} (h : ∀ T, φ1.toFun T = φ2.toFun T) : φ1 = φ2 := by
  cases φ1; cases φ2; simp only [SchurDual.mk.injEq]; funext T; exact h T

private theorem symForm_ext {V : RMod R} {d : Nat}
    {ψ1 ψ2 : SymForm R V d} (h : ∀ f, ψ1.toFun f = ψ2.toFun f) : ψ1 = ψ2 := by
  cases ψ1; cases ψ2; simp only [SymForm.mk.injEq]; funext f; exact h f

private theorem altForm_ext {V : RMod R} {d : Nat}
    {ψ1 ψ2 : AltForm R V d} (h : ∀ f, ψ1.toFun f = ψ2.toFun f) : ψ1 = ψ2 := by
  cases ψ1; cases ψ2; simp only [AltForm.mk.injEq]; funext f; exact h f

private theorem schurDiffFamily_ext {V : RMod R} {lam mu : Partition}
    {I : Type} {nu : I → Partition}
    {d1 d2 : SchurDiffFamily R V lam mu I nu}
    (h : ∀ x φ i, d1.toFun x φ i = d2.toFun x φ i) : d1 = d2 := by
  cases d1; cases d2; simp only [SchurDiffFamily.mk.injEq]
  funext x φ i; exact h x φ i

private theorem schurRel_list_nil_map {V : RMod R} {mu : Partition}
    (f : SchurLinForm R V mu) : f.toFun (Quot.mk _ []) = 0 := by
  have h0 : schurSmul (0 : R) (Quot.mk (SchurRel R V mu) []) = Quot.mk _ [] := rfl
  have h1 := f.map_smul 0 (Quot.mk _ [])
  rw [h0, zero_mul] at h1
  exact h1

private theorem schurGen_list_sum {V : RMod R} {mu : Partition}
    (f : SchurLinForm R V mu) (l : List (R × Filling mu V.Carrier)) :
    f.toFun (Quot.mk _ l) = listRingSum (l.map (fun p => p.1 * f.toFun (schurGen p.2))) := by
  induction l with
  | nil =>
    simp only [List.map_nil, listRingSum]
    exact schurLinForm_list_nil f
  | cons p t ih =>
    let qt : SchurMod R V mu := Quot.mk (SchurRel R V mu) t
    have hsplit : (Quot.mk (SchurRel R V mu) (p :: t) : SchurMod R V mu) =
        schurAdd (schurSmul p.1 (schurGen p.2)) qt := by
      change Quot.mk (SchurRel R V mu) (p :: t) =
        Quot.mk (SchurRel R V mu) ([(p.1 * 1, p.2)] ++ t)
      rw [mul_one]
      rfl
    exact (congrArg f.toFun hsplit).trans (by rw [f.map_add, f.map_smul, ih]; rfl)
where
  schurLinForm_list_nil (f : SchurLinForm R V mu) : f.toFun (Quot.mk _ []) = 0 :=
    schurRel_list_nil_map f

end Helpers

/-! ### Part 1: Canonical `GL(V)`-Equivariant Identification `(S_mu V)^* ≃ SchurDual R V mu` -/
section DualIdentification

variable {R : Type} [CommRing R] {V : RMod R}

private def evalList {mu : Partition} (φ : SchurDual R V mu)
    (l : List (R × Filling mu V.Carrier)) : R :=
  listRingSum (l.map (fun p => p.1 * φ.toFun p.2))

private theorem evalList_congr {mu : Partition} (φ : SchurDual R V mu)
    {l1 l2 : List (R × Filling mu V.Carrier)} (h : SchurRel R V mu l1 l2) :
    evalList φ l1 = evalList φ l2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append_congr _ _ ih1 ih2 =>
    dsimp [evalList] at ih1 ih2 ⊢
    rw [List.map_append, List.map_append, listRingSum_append, listRingSum_append, ih1, ih2]
  | append_comm a b =>
    dsimp [evalList]
    rw [List.map_append, List.map_append, listRingSum_append, listRingSum_append, add_comm]
  | term_zero T =>
    simp [evalList, listRingSum]
  | term_add a b T =>
    simp [evalList, listRingSum, add_mul]
  | scale_congr a _ ih =>
    have hsc : ∀ (u : List (R × Filling mu V.Carrier)),
        evalList φ (scaleTerms a u) = a * evalList φ u := by
      intro u
      dsimp [evalList, scaleTerms]
      rw [List.map_map]
      have hfn : ((fun p : R × Filling mu V.Carrier => p.1 * φ.toFun p.2) ∘
          (fun p : R × Filling mu V.Carrier => (a * p.1, p.2))) = fun p => a * (p.1 * φ.toFun p.2) := by
        funext p; dsimp [Function.comp]; rw [mul_assoc]
      rw [hfn, listRingSum_map_mul]
    rw [hsc, hsc, ih]
  | multi_add T c r v1 v2 =>
    simp [evalList, listRingSum, φ.map_add]
  | multi_smul T c r a v =>
    simp [evalList, listRingSum, φ.map_smul]
  | col_alt T c r1 r2 hne heq =>
    simp [evalList, listRingSum, φ.col_alt T c r1 r2 hne heq]
  | exchange T c1 c2 hlt A hA =>
    dsimp [evalList]
    rw [List.map_map]
    simp only [List.map_cons, List.map_nil, listRingSum, one_mul, add_zero]
    rw [φ.exchange T c1 c2 hlt A hA]
    congr 1
    refine List.map_congr_left (fun B _ => ?_)
    dsimp [Function.comp]; rw [one_mul]

private def toDualFun (mu : Partition) (f : SchurLinForm R V mu) : SchurDual R V mu where
  toFun := fun T => f.toFun (schurGen T)
  map_add := fun T c r v1 v2 => by
    have h : schurGen (updateBox T c r (V.add v1 v2)) =
        schurAdd (schurGen (updateBox T c r v1)) (schurGen (updateBox T c r v2)) :=
      Quot.sound (SchurRel.multi_add T c r v1 v2)
    rw [h, f.map_add]
  map_smul := fun T c r a v => by
    have h : schurGen (updateBox T c r (V.smul a v)) =
        schurSmul a (schurGen (updateBox T c r v)) := by
      have h1 : schurSmul a (schurGen (updateBox T c r v)) =
          Quot.mk (SchurRel R V mu) [(a, updateBox T c r v)] := by
        change Quot.mk (SchurRel R V mu) [(a * 1, updateBox T c r v)] = _
        rw [mul_one]
      rw [h1]
      exact Quot.sound (SchurRel.multi_smul T c r a v)
    rw [h, f.map_smul]
  col_alt := fun T c r1 r2 hne heq => by
    have h : schurGen T = Quot.mk _ [] := Quot.sound (SchurRel.col_alt T c r1 r2 hne heq)
    rw [h]
    exact schurRel_list_nil_map f
  exchange := fun T c1 c2 hlt A hA => by
    have h : schurGen T = Quot.mk _ ((subsetsOfSize (mu.cols.get c1) A.length).map
        (fun B => (1, exchangeFilling T c1 c2 A B))) :=
      Quot.sound (SchurRel.exchange T c1 c2 hlt A hA)
    rw [h, schurGen_list_sum f, List.map_map]
    congr 1
    refine List.map_congr_left (fun B _ => ?_)
    dsimp [Function.comp]
    rw [one_mul]

private def ofDualFun (mu : Partition) (φ : SchurDual R V mu) : SchurLinForm R V mu where
  toFun := Quot.lift (evalList φ) (fun _ _ h => evalList_congr φ h)
  map_add := fun x y => by
    induction x using Quot.ind with
    | _ l1 =>
      induction y using Quot.ind with
      | _ l2 =>
        dsimp [schurAdd, evalList]
        rw [List.map_append, listRingSum_append]
  map_smul := fun a x => by
    induction x using Quot.ind with
    | _ l =>
      dsimp [schurSmul, evalList, scaleTerms]
      rw [List.map_map]
      have hfn : ((fun p : R × Filling mu V.Carrier => p.1 * φ.toFun p.2) ∘
          (fun p : R × Filling mu V.Carrier => (a * p.1, p.2))) = fun p => a * (p.1 * φ.toFun p.2) := by
        funext p; dsimp [Function.comp]; rw [mul_assoc]
      rw [hfn, listRingSum_map_mul]

private theorem ofDual_toDual (mu : Partition) (f : SchurLinForm R V mu) :
    ofDualFun mu (toDualFun mu f) = f := by
  apply schurLinForm_ext
  intro x
  induction x using Quot.ind with
  | _ l =>
    dsimp [ofDualFun, toDualFun, evalList]
    exact (schurGen_list_sum f l).symm

private theorem toDual_ofDual (mu : Partition) (φ : SchurDual R V mu) :
    toDualFun mu (ofDualFun mu φ) = φ := by
  apply schurDual_ext
  intro T
  simp [toDualFun, ofDualFun, schurGen, evalList, listRingSum]

private theorem toDual_linFormAct (mu : Partition) (g : LinAut R V) (f : SchurLinForm R V mu) :
    toDualFun mu (linFormAct g f) = dualAct g (toDualFun mu f) := by
  apply schurDual_ext
  intro T
  rfl

end DualIdentification

/-! ### Part 2: Specializations to Symmetric and Alternating Forms -/
section Specializations

variable {R : Type} [CommRing R] {V : RMod R}

private theorem singleRow_cols_length (d : Nat) : (singleRow d).cols.length = d := by
  simp [singleRow]

private theorem singleRow_cols_get (d : Nat) (c : Fin (singleRow d).cols.length) :
    (singleRow d).cols.get c = 1 := by
  have hc : c.val < (List.replicate d 1).length := c.isLt
  change (List.replicate d 1)[c.val]'hc = 1
  exact List.getElem_replicate hc

private def singleRowToFin {d : Nat} (c : Fin (singleRow d).cols.length) : Fin d :=
  ⟨c.val, Nat.lt_of_lt_of_eq c.isLt (singleRow_cols_length d)⟩

private def finToSingleRow {d : Nat} (i : Fin d) : Fin (singleRow d).cols.length :=
  ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (singleRow_cols_length d).symm⟩

private def singleRowRow0 {d : Nat} (c : Fin (singleRow d).cols.length) :
    Fin ((singleRow d).cols.get c) :=
  ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (singleRow_cols_get d c).symm⟩

private theorem singleRow_row_eq {d : Nat} {c : Fin (singleRow d).cols.length}
    (r1 r2 : Fin ((singleRow d).cols.get c)) : r1 = r2 := by
  apply Fin.ext
  have h1 : r1.val < 1 := Nat.lt_of_lt_of_eq r1.isLt (singleRow_cols_get d c)
  have h2 : r2.val < 1 := Nat.lt_of_lt_of_eq r2.isLt (singleRow_cols_get d c)
  omega

private theorem subsetsOfSize_eq_one_singleton {n : Nat} (hn : n = 1) (r : Fin n) :
    subsetsOfSize n 1 = [[r]] := by
  subst hn
  have hr : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := r.isLt; omega)
  rw [hr]; rfl

private def toSymFun (d : Nat) (φ : SchurDual R V (singleRow d)) : SymForm R V d where
  toFun := fun f => φ.toFun (fun c _ => f (singleRowToFin c))
  map_add := fun f i v1 v2 => by
    let ci := finToSingleRow i
    let ri := singleRowRow0 ci
    let T : Filling (singleRow d) V.Carrier := fun c _ => f (singleRowToFin c)
    have hupd : ∀ w : V.Carrier,
        (fun (c : Fin (singleRow d).cols.length) (_ : Fin ((singleRow d).cols.get c)) =>
          if singleRowToFin c = i then w else f (singleRowToFin c)) =
        updateBox T ci ri w := by
      intro w; funext c r; dsimp [updateBox, T]
      by_cases hc : c = ci
      · subst hc
        have h1 : singleRowToFin ci = i := Fin.ext rfl
        rw [if_pos h1, dif_pos rfl, if_pos (singleRow_row_eq r ri)]
      · have hne : singleRowToFin c ≠ i := fun h => hc (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        rw [if_neg hne, dif_neg hc]
    rw [hupd, hupd, hupd, φ.map_add]
  map_smul := fun f i a v => by
    let ci := finToSingleRow i
    let ri := singleRowRow0 ci
    let T : Filling (singleRow d) V.Carrier := fun c _ => f (singleRowToFin c)
    have hupd : ∀ w : V.Carrier,
        (fun (c : Fin (singleRow d).cols.length) (_ : Fin ((singleRow d).cols.get c)) =>
          if singleRowToFin c = i then w else f (singleRowToFin c)) =
        updateBox T ci ri w := by
      intro w; funext c r; dsimp [updateBox, T]
      by_cases hc : c = ci
      · subst hc
        have h1 : singleRowToFin ci = i := Fin.ext rfl
        rw [if_pos h1, dif_pos rfl, if_pos (singleRow_row_eq r ri)]
      · have hne : singleRowToFin c ≠ i := fun h => hc (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        rw [if_neg hne, dif_neg hc]
    rw [hupd, hupd, φ.map_smul]
  symm := fun f i j => by
    let T : Filling (singleRow d) V.Carrier := fun c _ => f (singleRowToFin c)
    have hswap : ∀ (c1 c2 : Fin (singleRow d).cols.length), c1.val < c2.val →
        φ.toFun T = φ.toFun (fun c _ =>
          if c = c1 then T c2 (singleRowRow0 c2)
          else if c = c2 then T c1 (singleRowRow0 c1)
          else T c (singleRowRow0 c)) := by
      intro c1 c2 hlt
      let r1 := singleRowRow0 c1
      let r2 := singleRowRow0 c2
      have hex := φ.exchange T c1 c2 hlt [r2] (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil)
      have hsub : subsetsOfSize ((singleRow d).cols.get c1) 1 = [[r1]] :=
        subsetsOfSize_eq_one_singleton (singleRow_cols_get d c1) r1
      rw [List.length_singleton, hsub] at hex
      simp only [List.map_cons, List.map_nil, listRingSum, add_zero] at hex
      rw [hex]
      congr 1; funext c r
      dsimp [exchangeFilling]
      by_cases hc1 : c = c1
      · subst hc1
        rw [dif_pos rfl, if_pos rfl, singleRow_row_eq r r1]
        simp [lookupSnd, r2]
      · rw [dif_neg hc1, if_neg hc1]
        by_cases hc2 : c = c2
        · subst hc2
          rw [dif_pos rfl, if_pos rfl, singleRow_row_eq r r2]
          simp [lookupFst, r1]
        · rw [dif_neg hc2, if_neg hc2]
    by_cases hij : i = j
    · subst hij
      congr 1; funext c r; dsimp [T]
      by_cases h : singleRowToFin c = i
      · rw [if_pos h, h]
      · rw [if_neg h, if_neg h]
    · by_cases hlt : i.val < j.val
      · let c1 := finToSingleRow i
        let c2 := finToSingleRow j
        rw [hswap c1 c2 hlt]
        congr 1; funext c r; dsimp [T]
        by_cases hc1 : c = c1
        · subst hc1
          have h1 : singleRowToFin c1 = i := Fin.ext rfl
          rw [if_pos rfl, if_pos h1]; rfl
        · have hne1 : singleRowToFin c ≠ i := fun h => hc1 (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
          rw [if_neg hc1, if_neg hne1]
          by_cases hc2 : c = c2
          · subst hc2
            have h2 : singleRowToFin c2 = j := Fin.ext rfl
            rw [if_pos rfl, if_pos h2]; rfl
          · have hne2 : singleRowToFin c ≠ j := fun h => hc2 (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
            rw [if_neg hc2, if_neg hne2]
      · have hgt : j.val < i.val := by
          have : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        let c1 := finToSingleRow j
        let c2 := finToSingleRow i
        rw [hswap c1 c2 hgt]
        congr 1; funext c r; dsimp [T]
        by_cases hc1 : c = c1
        · subst hc1
          have h1 : singleRowToFin c1 = j := Fin.ext rfl
          have hne : singleRowToFin c1 ≠ i := by rw [h1]; exact Ne.symm hij
          rw [if_pos rfl, if_neg hne, if_pos h1]; rfl
        · have hne1 : singleRowToFin c ≠ j := fun h => hc1 (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
          rw [if_neg hc1]
          by_cases hc2 : c = c2
          · subst hc2
            have h2 : singleRowToFin c2 = i := Fin.ext rfl
            rw [if_pos rfl, if_pos h2]; rfl
          · have hne2 : singleRowToFin c ≠ i := fun h => hc2 (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
            rw [if_neg hc2, if_neg hne2, if_neg hne1]

private def ofSymFun (d : Nat) (ψ : SymForm R V d) : SchurDual R V (singleRow d) where
  toFun := fun T => ψ.toFun (fun i => T (finToSingleRow i) (singleRowRow0 (finToSingleRow i)))
  map_add := fun T c r v1 v2 => by
    let ci := singleRowToFin c
    let f : Fin d → V.Carrier := fun i => T (finToSingleRow i) (singleRowRow0 (finToSingleRow i))
    have hupd : ∀ w : V.Carrier,
        (fun i : Fin d => updateBox T c r w (finToSingleRow i) (singleRowRow0 (finToSingleRow i))) =
        (fun i => if i = ci then w else f i) := by
      intro w; funext i; dsimp [updateBox, f]
      by_cases hi : i = ci
      · subst hi
        have hc : finToSingleRow ci = c := Fin.ext rfl
        rw [dif_pos hc, if_pos rfl, if_pos (singleRow_row_eq _ r)]
      · have hnc : finToSingleRow i ≠ c := fun h => hi (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        rw [dif_neg hnc, if_neg hi]
    rw [hupd, hupd, hupd, ψ.map_add]
  map_smul := fun T c r a v => by
    let ci := singleRowToFin c
    let f : Fin d → V.Carrier := fun i => T (finToSingleRow i) (singleRowRow0 (finToSingleRow i))
    have hupd : ∀ w : V.Carrier,
        (fun i : Fin d => updateBox T c r w (finToSingleRow i) (singleRowRow0 (finToSingleRow i))) =
        (fun i => if i = ci then w else f i) := by
      intro w; funext i; dsimp [updateBox, f]
      by_cases hi : i = ci
      · subst hi
        have hc : finToSingleRow ci = c := Fin.ext rfl
        rw [dif_pos hc, if_pos rfl, if_pos (singleRow_row_eq _ r)]
      · have hnc : finToSingleRow i ≠ c := fun h => hi (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        rw [dif_neg hnc, if_neg hi]
    rw [hupd, hupd, ψ.map_smul]
  col_alt := fun _ c r1 r2 hne _ => False.elim (hne (singleRow_row_eq r1 r2))
  exchange := fun T c1 c2 _ A hA => by
    cases A with
    | nil =>
      simp only [List.length_nil, subsetsOfSize, List.map_cons, List.map_nil, listRingSum, add_zero]
      congr 1; funext i; dsimp [exchangeFilling]
      split
      · rfl
      · split <;> rfl
    | cons a rest =>
      cases rest with
      | nil =>
        let r1 := singleRowRow0 c1
        have hsub : subsetsOfSize ((singleRow d).cols.get c1) 1 = [[r1]] :=
          subsetsOfSize_eq_one_singleton (singleRow_cols_get d c1) r1
        rw [List.length_singleton, hsub]
        simp only [List.map_cons, List.map_nil, listRingSum, add_zero]
        let i1 := singleRowToFin c1
        let i2 := singleRowToFin c2
        have hsym := ψ.symm (fun i => T (finToSingleRow i) (singleRowRow0 (finToSingleRow i))) i1 i2
        rw [← hsym]
        congr 1; funext i
        dsimp [exchangeFilling]
        by_cases hi1 : i = i1
        · subst hi1
          have hc1 : finToSingleRow i1 = c1 := Fin.ext rfl
          rw [if_pos rfl, dif_pos hc1]
          have hr1 : hc1 ▸ singleRowRow0 (finToSingleRow i1) = r1 := singleRow_row_eq _ r1
          rw [hr1]
          simp only [lookupSnd]
          have hc2 : finToSingleRow i2 = c2 := Fin.ext rfl
          cases hc2
          exact congrArg (T c2) (singleRow_row_eq _ a)
        · have hnc1 : finToSingleRow i ≠ c1 := fun h => hi1 (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
          rw [if_neg hi1, dif_neg hnc1]
          by_cases hi2 : i = i2
          · subst hi2
            have hc2 : finToSingleRow i2 = c2 := Fin.ext rfl
            rw [if_pos rfl, dif_pos hc2]
            have hra : hc2 ▸ singleRowRow0 (finToSingleRow i2) = a := singleRow_row_eq _ a
            rw [hra]
            simp only [lookupFst]
            have hc1 : finToSingleRow i1 = c1 := Fin.ext rfl
            cases hc1
            exact congrArg (T c1) (singleRow_row_eq _ r1)
          · have hnc2 : finToSingleRow i ≠ c2 := fun h => hi2 (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
            rw [if_neg hi2, dif_neg hnc2]
      | cons b rest' =>
        exfalso
        have hab : a < b := (List.pairwise_cons.mp hA).1 b (List.mem_cons_self ..)
        have ha : a.val < 1 := Nat.lt_of_lt_of_eq a.isLt (singleRow_cols_get d c2)
        have hb : b.val < 1 := Nat.lt_of_lt_of_eq b.isLt (singleRow_cols_get d c2)
        exact Nat.not_lt_of_le (by omega) hab

private theorem ofSym_toSym (d : Nat) (φ : SchurDual R V (singleRow d)) :
    ofSymFun d (toSymFun d φ) = φ := by
  apply schurDual_ext; intro T
  dsimp [ofSymFun, toSymFun]
  congr 1; funext c r
  have hc : finToSingleRow (singleRowToFin c) = c := Fin.ext rfl
  cases hc
  exact congrArg (T c) (singleRow_row_eq _ r)

private theorem toSym_ofSym (d : Nat) (ψ : SymForm R V d) :
    toSymFun d (ofSymFun d ψ) = ψ := by
  apply symForm_ext; intro f
  rfl

private theorem singleCol_cols_pos {d : Nat} (hd : 0 < d) : (singleCol d).cols = [d] := by
  have hne : d ≠ 0 := by omega
  simp [singleCol, hne]

private theorem singleCol_cols_length {d : Nat} (hd : 0 < d) : (singleCol d).cols.length = 1 := by
  rw [singleCol_cols_pos hd]; rfl

private def singleColCol0 {d : Nat} (hd : 0 < d) : Fin (singleCol d).cols.length :=
  ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (singleCol_cols_length hd).symm⟩

private theorem singleCol_col_eq {d : Nat} (hd : 0 < d) (c : Fin (singleCol d).cols.length) :
    c = singleColCol0 hd := by
  apply Fin.ext
  have hc : c.val < 1 := Nat.lt_of_lt_of_eq c.isLt (singleCol_cols_length hd)
  dsimp [singleColCol0]; omega

private theorem singleCol_cols_get {d : Nat} (hd : 0 < d) (c : Fin (singleCol d).cols.length) :
    (singleCol d).cols.get c = d := by
  have hc0 : c = singleColCol0 hd := singleCol_col_eq hd c
  subst hc0
  have hcol := singleCol_cols_pos hd
  have hlt : 0 < (singleCol d).cols.length := (singleColCol0 hd).isLt
  change (singleCol d).cols[0]'hlt = d
  simp [hcol]

private def singleColRowToFin {d : Nat} (hd : 0 < d) {c : Fin (singleCol d).cols.length}
    (r : Fin ((singleCol d).cols.get c)) : Fin d :=
  ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (singleCol_cols_get hd c)⟩

private def finToSingleColRow {d : Nat} (hd : 0 < d) (i : Fin d) :
    Fin ((singleCol d).cols.get (singleColCol0 hd)) :=
  ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (singleCol_cols_get hd (singleColCol0 hd)).symm⟩

private def toAltFun {d : Nat} (hd : 0 < d) (φ : SchurDual R V (singleCol d)) : AltForm R V d where
  toFun := fun f => φ.toFun (fun _ r => f (singleColRowToFin hd r))
  map_add := fun f i v1 v2 => by
    let c0 := singleColCol0 hd
    let ri := finToSingleColRow hd i
    let T : Filling (singleCol d) V.Carrier := fun _ r => f (singleColRowToFin hd r)
    have hupd : ∀ w : V.Carrier,
        (fun (c : Fin (singleCol d).cols.length) (r : Fin ((singleCol d).cols.get c)) =>
          if singleColRowToFin hd r = i then w else T c r) = updateBox T c0 ri w := by
      intro w; funext c r; dsimp [updateBox]
      have hc : c = c0 := singleCol_col_eq hd c
      subst hc
      rw [dif_pos rfl]
      by_cases hr : r = ri
      · subst hr
        have h1 : singleColRowToFin hd ri = i := Fin.ext rfl
        rw [if_pos rfl, if_pos h1]
      · have hne : singleColRowToFin hd r ≠ i := fun h => hr (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        rw [if_neg hr, if_neg hne]
    rw [hupd, hupd, hupd, φ.map_add]
  map_smul := fun f i a v => by
    let c0 := singleColCol0 hd
    let ri := finToSingleColRow hd i
    let T : Filling (singleCol d) V.Carrier := fun _ r => f (singleColRowToFin hd r)
    have hupd : ∀ w : V.Carrier,
        (fun (c : Fin (singleCol d).cols.length) (r : Fin ((singleCol d).cols.get c)) =>
          if singleColRowToFin hd r = i then w else T c r) = updateBox T c0 ri w := by
      intro w; funext c r; dsimp [updateBox]
      have hc : c = c0 := singleCol_col_eq hd c
      subst hc
      rw [dif_pos rfl]
      by_cases hr : r = ri
      · subst hr
        have h1 : singleColRowToFin hd ri = i := Fin.ext rfl
        rw [if_pos rfl, if_pos h1]
      · have hne : singleColRowToFin hd r ≠ i := fun h => hr (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        rw [if_neg hr, if_neg hne]
    rw [hupd, hupd, φ.map_smul]
  alt := fun f i j hne heq => by
    let c0 := singleColCol0 hd
    let r1 := finToSingleColRow hd i
    let r2 := finToSingleColRow hd j
    exact φ.col_alt _ c0 r1 r2 (fun h => hne (Fin.ext (by have hv := congrArg Fin.val h; exact hv))) heq

private def ofAltFun {d : Nat} (hd : 0 < d) (ψ : AltForm R V d) : SchurDual R V (singleCol d) where
  toFun := fun T => ψ.toFun (fun i => T (singleColCol0 hd) (finToSingleColRow hd i))
  map_add := fun T c r v1 v2 => by
    have hc : c = singleColCol0 hd := singleCol_col_eq hd c
    subst hc
    let ri := singleColRowToFin hd r
    have hupd : ∀ w : V.Carrier,
        (fun i : Fin d => updateBox T (singleColCol0 hd) r w (singleColCol0 hd) (finToSingleColRow hd i)) =
        fun i => if i = ri then w else T (singleColCol0 hd) (finToSingleColRow hd i) := by
      intro w; funext i; dsimp [updateBox]
      by_cases hi : i = ri
      · subst hi
        have hr1 : finToSingleColRow hd ri = r := Fin.ext rfl
        rw [if_pos rfl, if_pos hr1]
      · have hnr : finToSingleColRow hd i ≠ r := fun h => hi (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        rw [if_neg hi, if_neg hnr]
    rw [hupd, hupd, hupd, ψ.map_add]
  map_smul := fun T c r a v => by
    have hc : c = singleColCol0 hd := singleCol_col_eq hd c
    subst hc
    let ri := singleColRowToFin hd r
    have hupd : ∀ w : V.Carrier,
        (fun i : Fin d => updateBox T (singleColCol0 hd) r w (singleColCol0 hd) (finToSingleColRow hd i)) =
        fun i => if i = ri then w else T (singleColCol0 hd) (finToSingleColRow hd i) := by
      intro w; funext i; dsimp [updateBox]
      by_cases hi : i = ri
      · subst hi
        have hr1 : finToSingleColRow hd ri = r := Fin.ext rfl
        rw [if_pos rfl, if_pos hr1]
      · have hnr : finToSingleColRow hd i ≠ r := fun h => hi (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        rw [if_neg hi, if_neg hnr]
    rw [hupd, hupd, ψ.map_smul]
  col_alt := fun T c r1 r2 hne heq => by
    have hc : c = singleColCol0 hd := singleCol_col_eq hd c
    subst hc
    let i1 := singleColRowToFin hd r1
    let i2 := singleColRowToFin hd r2
    exact ψ.alt _ i1 i2 (fun h => hne (Fin.ext (by have hv := congrArg Fin.val h; exact hv))) heq
  exchange := fun _ c1 c2 hlt _ _ => by
    exfalso
    have h1 := singleCol_col_eq hd c1
    have h2 := singleCol_col_eq hd c2
    subst h1; subst h2
    exact Nat.lt_irrefl _ hlt

private theorem ofAlt_toAlt {d : Nat} (hd : 0 < d) (φ : SchurDual R V (singleCol d)) :
    ofAltFun hd (toAltFun hd φ) = φ := by
  apply schurDual_ext; intro T
  dsimp [ofAltFun, toAltFun]
  congr 1; funext c r
  have hc : c = singleColCol0 hd := singleCol_col_eq hd c
  subst hc; rfl

private theorem toAlt_ofAlt {d : Nat} (hd : 0 < d) (ψ : AltForm R V d) :
    toAltFun hd (ofAltFun hd ψ) = ψ := by
  apply altForm_ext; intro f; rfl

end Specializations

/-! ### Part 3: Universal Adjoint Differentiation (Part 4 of Main Theorem) -/
section UniversalAdjoint

variable {R : Type} [CommRing R] {V : RMod R}

private def toDiffFamily {lam mu : Partition} {I : Type} {nu : I → Partition}
    (m : (i : I) → SchurMulMap R V lam (nu i) mu) :
    SchurDiffFamily R V lam mu I nu where
  toFun := fun x φ i =>
    toDualFun (nu i)
      { toFun := fun y => (ofDualFun mu φ).toFun ((m i).toFun x y)
        map_add := fun y1 y2 => by rw [(m i).map_add_right, (ofDualFun mu φ).map_add]
        map_smul := fun a y => by rw [(m i).map_smul_right, (ofDualFun mu φ).map_smul] }
  map_add_left := fun x1 x2 φ i => by
    apply schurDual_ext; intro T
    dsimp [toDualFun, dualAdd]
    rw [(m i).map_add_left, (ofDualFun mu φ).map_add]
  map_smul_left := fun a x φ i => by
    apply schurDual_ext; intro T
    dsimp [toDualFun, dualSmul]
    rw [(m i).map_smul_left, (ofDualFun mu φ).map_smul]
  map_add_right := fun x φ1 φ2 i => by
    apply schurDual_ext; intro T
    dsimp [toDualFun, dualAdd]
    have hoff : ∀ z : SchurMod R V mu,
        (ofDualFun mu (dualAdd φ1 φ2)).toFun z =
        (ofDualFun mu φ1).toFun z + (ofDualFun mu φ2).toFun z := by
      intro z
      induction z using Quot.ind with
      | _ l =>
        dsimp [ofDualFun, evalList, dualAdd]
        have hfn : l.map (fun p => p.1 * (φ1.toFun p.2 + φ2.toFun p.2)) =
            l.map (fun p => p.1 * φ1.toFun p.2 + p.1 * φ2.toFun p.2) :=
          List.map_congr_left (fun p _ => mul_add p.1 _ _)
        rw [hfn, listRingSum_map_add]
    exact hoff ((m i).toFun x (schurGen T))
  map_smul_right := fun a x φ i => by
    apply schurDual_ext; intro T
    dsimp [toDualFun, dualSmul]
    have hoff : ∀ z : SchurMod R V mu,
        (ofDualFun mu (dualSmul a φ)).toFun z = a * (ofDualFun mu φ).toFun z := by
      intro z
      induction z using Quot.ind with
      | _ l =>
        dsimp [ofDualFun, evalList, dualSmul]
        have hfn : l.map (fun p => p.1 * (a * φ.toFun p.2)) =
            l.map (fun p => a * (p.1 * φ.toFun p.2)) :=
          List.map_congr_left (fun p _ => by rw [← mul_assoc, mul_comm p.1 a, mul_assoc])
        rw [hfn, listRingSum_map_mul]
    exact hoff ((m i).toFun x (schurGen T))
  equivariant := fun g x φ i => by
    apply schurDual_ext; intro T
    dsimp [toDualFun, dualAct]
    let gInv : LinAut R V :=
      { toFun := g.invFun
        invFun := g.toFun
        left_inv := g.right_inv
        right_inv := g.left_inv
        map_add := fun u w => by
          have h := congrArg g.invFun (g.map_add (g.invFun u) (g.invFun w))
          rw [g.right_inv, g.right_inv, g.left_inv] at h; exact h.symm
        map_smul := fun a u => by
          have h := congrArg g.invFun (g.map_smul a (g.invFun u))
          rw [g.right_inv, g.left_inv] at h; exact h.symm }
    have hact_dual : ∀ z : SchurMod R V mu,
        (ofDualFun mu (dualAct g φ)).toFun z = (ofDualFun mu φ).toFun (schurAct gInv z) := by
      intro z
      induction z using Quot.ind with
      | _ l =>
        dsimp [ofDualFun, evalList, dualAct, schurAct, gInv]
        rw [List.map_map]; rfl
    have hact_inv : ∀ (mu' : Partition) (z : SchurMod R V mu'),
        schurAct gInv (schurAct g z) = z := by
      intro mu' z
      induction z using Quot.ind with
      | _ l =>
        dsimp [schurAct, gInv]
        rw [List.map_map]
        have hmap : l.map ((fun p : R × Filling mu' V.Carrier => (p.1, fun c r => g.invFun (p.2 c r))) ∘
            (fun p => (p.1, fun c r => g.toFun (p.2 c r)))) = l := by
          induction l with
          | nil => rfl
          | cons p t iht =>
            simp only [List.map_cons, Function.comp, g.left_inv, iht]
        exact congrArg (Quot.mk (SchurRel R V mu')) hmap
    change (ofDualFun mu (dualAct g φ)).toFun ((m i).toFun (schurAct g x) (schurGen T)) = _
    rw [hact_dual, ← (m i).equivariant gInv, hact_inv]
    rfl

private theorem toDiffFamily_spec {lam mu : Partition} {I : Type} {nu : I → Partition}
    (m : (i : I) → SchurMulMap R V lam (nu i) mu) :
    (∀ i x f T,
      ((toDiffFamily m).toFun x (toDualFun mu f) i).toFun T = f.toFun ((m i).toFun x (schurGen T))) ∧
    (∀ (diff' : SchurDiffFamily R V lam mu I nu),
      (∀ i x f T,
        (diff'.toFun x (toDualFun mu f) i).toFun T = f.toFun ((m i).toFun x (schurGen T))) →
      diff' = toDiffFamily m) := by
  refine ⟨fun i x f T => ?_, fun diff' hdiff' => ?_⟩
  · change (ofDualFun mu (toDualFun mu f)).toFun ((m i).toFun x (schurGen T)) = _
    rw [ofDual_toDual mu f]
  · apply schurDiffFamily_ext
    intro x φ i
    apply schurDual_ext; intro T
    have h1 := hdiff' i x (ofDualFun mu φ) T
    rw [toDual_ofDual] at h1
    exact h1

end UniversalAdjoint

/-! ### Part 4: Column Merging & Canonical Cartan Multiplication / Differentiation -/
section CartanProduct

variable {R : Type} [CommRing R] {V : RMod R}

private theorem mergeCols_length (l1 l2 : List Nat) :
    (mergeCols l1 l2).length = l1.length + l2.length := by
  induction l1 generalizing l2 with
  | nil => simp [mergeCols]
  | cons x xs ih =>
    induction l2 with
    | nil => simp [mergeCols]
    | cons y ys ihy =>
      simp only [mergeCols]
      by_cases h : y ≤ x
      · rw [if_pos h, List.length_cons, ih (y :: ys)]; simp; omega
      · rw [if_neg h, List.length_cons, ihy]; simp; omega

private def mergeSplit : ∀ (l1 l2 : List Nat),
    Fin (mergeCols l1 l2).length → Sum (Fin l1.length) (Fin l2.length)
  | [], l2, c => Sum.inr ⟨c.val, by have h := c.isLt; simp [mergeCols] at h; exact h⟩
  | x :: xs, [], c => Sum.inl ⟨c.val, by have h := c.isLt; simp [mergeCols] at h; exact h⟩
  | x :: xs, y :: ys, c =>
    if h : y ≤ x then
      match c with
      | ⟨0, _⟩ => Sum.inl ⟨0, Nat.zero_lt_succ _⟩
      | ⟨k + 1, hk⟩ =>
        have hk' : k < (mergeCols xs (y :: ys)).length := by
          simp only [mergeCols, if_pos h, List.length_cons] at hk; omega
        match mergeSplit xs (y :: ys) ⟨k, hk'⟩ with
        | Sum.inl i => Sum.inl i.succ
        | Sum.inr j => Sum.inr j
    else
      match c with
      | ⟨0, _⟩ => Sum.inr ⟨0, Nat.zero_lt_succ _⟩
      | ⟨k + 1, hk⟩ =>
        have hk' : k < (mergeCols (x :: xs) ys).length := by
          simp only [mergeCols, if_neg h, List.length_cons] at hk; omega
        match mergeSplit (x :: xs) ys ⟨k, hk'⟩ with
        | Sum.inl i => Sum.inl i
        | Sum.inr j => Sum.inr j.succ

private def mergeInl : ∀ (l1 l2 : List Nat), Fin l1.length → Fin (mergeCols l1 l2).length
  | [], _, i => Fin.elim0 i
  | x :: xs, [], i => ⟨i.val, by simp [mergeCols]⟩
  | x :: xs, y :: ys, i =>
    if h : y ≤ x then
      match i with
      | ⟨0, _⟩ => ⟨0, by simp only [mergeCols, if_pos h, List.length_cons]; exact Nat.zero_lt_succ _⟩
      | ⟨k + 1, hk⟩ =>
        let r := mergeInl xs (y :: ys) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        ⟨r.val + 1, by simp only [mergeCols, if_pos h, List.length_cons]; exact Nat.succ_lt_succ r.isLt⟩
    else
      let r := mergeInl (x :: xs) ys i
      ⟨r.val + 1, by simp only [mergeCols, if_neg h, List.length_cons]; exact Nat.succ_lt_succ r.isLt⟩

private def mergeInr : ∀ (l1 l2 : List Nat), Fin l2.length → Fin (mergeCols l1 l2).length
  | [], l2, j => ⟨j.val, by simp [mergeCols]⟩
  | _ :: _, [], j => Fin.elim0 j
  | x :: xs, y :: ys, j =>
    if h : y ≤ x then
      let r := mergeInr xs (y :: ys) j
      ⟨r.val + 1, by simp only [mergeCols, if_pos h, List.length_cons]; exact Nat.succ_lt_succ r.isLt⟩
    else
      match j with
      | ⟨0, _⟩ => ⟨0, by simp only [mergeCols, if_neg h, List.length_cons]; exact Nat.zero_lt_succ _⟩
      | ⟨k + 1, hk⟩ =>
        let r := mergeInr (x :: xs) ys ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        ⟨r.val + 1, by simp only [mergeCols, if_neg h, List.length_cons]; exact Nat.succ_lt_succ r.isLt⟩

private theorem mergeSplit_get : ∀ (l1 l2 : List Nat) (c : Fin (mergeCols l1 l2).length),
    (mergeCols l1 l2).get c =
      match mergeSplit l1 l2 c with
      | Sum.inl i => l1.get i
      | Sum.inr j => l2.get j
  | [], l2, c => by
    simp only [mergeSplit]
    have hc : c.val < l2.length := by have := c.isLt; simp [mergeCols] at this; exact this
    change (mergeCols [] l2)[c.val]'c.isLt = l2[c.val]'hc
    simp [mergeCols]
  | x :: xs, [], c => by
    simp only [mergeSplit]
    have hc : c.val < (x :: xs).length := by have := c.isLt; simp [mergeCols] at this; exact this
    change (mergeCols (x :: xs) [])[c.val]'c.isLt = (x :: xs)[c.val]'hc
    simp [mergeCols]
  | x :: xs, y :: ys, ⟨0, hk⟩ => by
    simp only [mergeSplit]
    by_cases h : y ≤ x
    · rw [dif_pos h]
      change (mergeCols (x :: xs) (y :: ys))[0] = x
      simp [mergeCols, h]
    · rw [dif_neg h]
      change (mergeCols (x :: xs) (y :: ys))[0] = y
      simp [mergeCols, h]
  | x :: xs, y :: ys, ⟨k + 1, hk⟩ => by
    simp only [mergeSplit]
    by_cases h : y ≤ x
    · rw [dif_pos h]
      have hk' : k < (mergeCols xs (y :: ys)).length := by
        simp only [mergeCols, if_pos h, List.length_cons] at hk; omega
      have ih := mergeSplit_get xs (y :: ys) ⟨k, hk'⟩
      have hlhs : (mergeCols (x :: xs) (y :: ys)).get ⟨k + 1, hk⟩ =
          (mergeCols xs (y :: ys)).get ⟨k, hk'⟩ := by
        change (mergeCols (x :: xs) (y :: ys))[k + 1] = (mergeCols xs (y :: ys))[k]
        simp [mergeCols, h]
      rw [hlhs, ih]
      cases mergeSplit xs (y :: ys) ⟨k, hk'⟩ <;> rfl
    · rw [dif_neg h]
      have hk' : k < (mergeCols (x :: xs) ys).length := by
        simp only [mergeCols, if_neg h, List.length_cons] at hk; omega
      have ih := mergeSplit_get (x :: xs) ys ⟨k, hk'⟩
      have hlhs : (mergeCols (x :: xs) (y :: ys)).get ⟨k + 1, hk⟩ =
          (mergeCols (x :: xs) ys).get ⟨k, hk'⟩ := by
        change (mergeCols (x :: xs) (y :: ys))[k + 1] = (mergeCols (x :: xs) ys)[k]
        simp [mergeCols, h]
      rw [hlhs, ih]
      cases mergeSplit (x :: xs) ys ⟨k, hk'⟩ <;> rfl

private theorem mergeSplit_inl : ∀ (l1 l2 : List Nat) (i : Fin l1.length),
    mergeSplit l1 l2 (mergeInl l1 l2 i) = Sum.inl i
  | [], _, i => Fin.elim0 i
  | x :: xs, [], i => by simp [mergeSplit, mergeInl]
  | x :: xs, y :: ys, i => by
    simp only [mergeInl]
    by_cases h : y ≤ x
    · rw [dif_pos h]
      cases i with
      | mk k hk =>
        cases k with
        | zero => simp only [mergeSplit, dif_pos h]
        | succ k' =>
          simp only [mergeSplit]
          rw [dif_pos h, mergeSplit_inl xs (y :: ys) ⟨k', Nat.lt_of_succ_lt_succ hk⟩]; rfl
    · rw [dif_neg h]
      simp only [mergeSplit]
      rw [dif_neg h, mergeSplit_inl (x :: xs) ys i]

private theorem mergeSplit_inr : ∀ (l1 l2 : List Nat) (j : Fin l2.length),
    mergeSplit l1 l2 (mergeInr l1 l2 j) = Sum.inr j
  | [], l2, j => by simp [mergeSplit, mergeInr]
  | _ :: _, [], j => Fin.elim0 j
  | x :: xs, y :: ys, j => by
    simp only [mergeInr]
    by_cases h : y ≤ x
    · rw [dif_pos h]
      simp only [mergeSplit]
      rw [dif_pos h, mergeSplit_inr xs (y :: ys) j]
    · rw [dif_neg h]
      cases j with
      | mk k hk =>
        cases k with
        | zero => simp only [mergeSplit, dif_neg h]
        | succ k' =>
          simp only [mergeSplit]
          rw [dif_neg h, mergeSplit_inr (x :: xs) ys ⟨k', Nat.lt_of_succ_lt_succ hk⟩]; rfl

private theorem mergeSplit_eq_inl : ∀ (l1 l2 : List Nat) (c : Fin (mergeCols l1 l2).length) (i : Fin l1.length),
    mergeSplit l1 l2 c = Sum.inl i → c = mergeInl l1 l2 i
  | [], l2, c, i, h => Fin.elim0 i
  | x :: xs, [], c, i, h => by
    simp only [mergeSplit] at h
    have hc : c.val < (x :: xs).length := by have := c.isLt; simp [mergeCols] at this; exact this
    have hi : i = ⟨c.val, hc⟩ := by cases h; rfl
    subst hi; apply Fin.ext; simp only [mergeInl]
  | x :: xs, y :: ys, ⟨0, hk⟩, i, h => by
    simp only [mergeSplit] at h
    by_cases hle : y ≤ x
    · rw [dif_pos hle] at h
      have hi : i = ⟨0, Nat.zero_lt_succ _⟩ := by cases h; rfl
      subst hi; apply Fin.ext; simp only [mergeInl, dif_pos hle]
    · rw [dif_neg hle] at h; cases h
  | x :: xs, y :: ys, ⟨k + 1, hk⟩, i, h => by
    simp only [mergeSplit] at h
    by_cases hle : y ≤ x
    · rw [dif_pos hle] at h
      have hk' : k < (mergeCols xs (y :: ys)).length := by
        simp only [mergeCols, if_pos hle, List.length_cons] at hk; omega
      cases hs : mergeSplit xs (y :: ys) ⟨k, hk'⟩ with
      | inl i' =>
        rw [hs] at h
        have hi : i = i'.succ := by cases h; rfl
        subst hi
        have hrec := mergeSplit_eq_inl xs (y :: ys) ⟨k, hk'⟩ i' hs
        apply Fin.ext
        simp only [mergeInl]; rw [dif_pos hle]
        exact congrArg (· + 1) (congrArg Fin.val hrec)
      | inr j' => rw [hs] at h; cases h
    · rw [dif_neg hle] at h
      have hk' : k < (mergeCols (x :: xs) ys).length := by
        simp only [mergeCols, if_neg hle, List.length_cons] at hk; omega
      cases hs : mergeSplit (x :: xs) ys ⟨k, hk'⟩ with
      | inl i' =>
        rw [hs] at h
        have hi : i = i' := by cases h; rfl
        subst hi
        have hrec := mergeSplit_eq_inl (x :: xs) ys ⟨k, hk'⟩ i hs
        apply Fin.ext
        simp only [mergeInl]; rw [dif_neg hle]
        exact congrArg (· + 1) (congrArg Fin.val hrec)
      | inr j' => rw [hs] at h; cases h

private theorem mergeSplit_eq_inr : ∀ (l1 l2 : List Nat) (c : Fin (mergeCols l1 l2).length) (j : Fin l2.length),
    mergeSplit l1 l2 c = Sum.inr j → c = mergeInr l1 l2 j
  | [], l2, c, j, h => by
    simp only [mergeSplit] at h
    have hc : c.val < l2.length := by have := c.isLt; simp [mergeCols] at this; exact this
    have hj : j = ⟨c.val, hc⟩ := by cases h; rfl
    subst hj; apply Fin.ext; simp only [mergeInr]
  | x :: xs, [], c, j, _ => Fin.elim0 j
  | x :: xs, y :: ys, ⟨0, hk⟩, j, h => by
    simp only [mergeSplit] at h
    by_cases hle : y ≤ x
    · rw [dif_pos hle] at h; cases h
    · rw [dif_neg hle] at h
      have hj : j = ⟨0, Nat.zero_lt_succ _⟩ := by cases h; rfl
      subst hj; apply Fin.ext; simp only [mergeInr, dif_neg hle]
  | x :: xs, y :: ys, ⟨k + 1, hk⟩, j, h => by
    simp only [mergeSplit] at h
    by_cases hle : y ≤ x
    · rw [dif_pos hle] at h
      have hk' : k < (mergeCols xs (y :: ys)).length := by
        simp only [mergeCols, if_pos hle, List.length_cons] at hk; omega
      cases hs : mergeSplit xs (y :: ys) ⟨k, hk'⟩ with
      | inl i' => rw [hs] at h; cases h
      | inr j' =>
        rw [hs] at h
        have hj : j = j' := by cases h; rfl
        subst hj
        have hrec := mergeSplit_eq_inr xs (y :: ys) ⟨k, hk'⟩ j hs
        apply Fin.ext
        simp only [mergeInr]; rw [dif_pos hle]
        exact congrArg (· + 1) (congrArg Fin.val hrec)
    · rw [dif_neg hle] at h
      have hk' : k < (mergeCols (x :: xs) ys).length := by
        simp only [mergeCols, if_neg hle, List.length_cons] at hk; omega
      cases hs : mergeSplit (x :: xs) ys ⟨k, hk'⟩ with
      | inl i' => rw [hs] at h; cases h
      | inr j' =>
        rw [hs] at h
        have hj : j = j'.succ := by cases h; rfl
        subst hj
        have hrec := mergeSplit_eq_inr (x :: xs) ys ⟨k, hk'⟩ j' hs
        apply Fin.ext
        simp only [mergeInr]; rw [dif_neg hle]
        exact congrArg (· + 1) (congrArg Fin.val hrec)

private theorem mergeInl_strictMono : ∀ (l1 l2 : List Nat) (i1 i2 : Fin l1.length),
    i1.val < i2.val → (mergeInl l1 l2 i1).val < (mergeInl l1 l2 i2).val
  | [], _, i1, _, _ => Fin.elim0 i1
  | x :: xs, [], i1, i2, h => by simp only [mergeInl]; exact h
  | x :: xs, y :: ys, i1, i2, hlt => by
    simp only [mergeInl]
    by_cases h : y ≤ x
    · rw [dif_pos h, dif_pos h]
      cases i1 with
      | mk k1 hk1 =>
        cases i2 with
        | mk k2 hk2 =>
          cases k2 with
          | zero => exact False.elim (Nat.not_lt_zero _ hlt)
          | succ k2' =>
            cases k1 with
            | zero => exact Nat.zero_lt_succ _
            | succ k1' =>
              exact Nat.succ_lt_succ (mergeInl_strictMono xs (y :: ys)
                ⟨k1', Nat.lt_of_succ_lt_succ hk1⟩ ⟨k2', Nat.lt_of_succ_lt_succ hk2⟩
                (Nat.lt_of_succ_lt_succ hlt))
    · rw [dif_neg h, dif_neg h]
      exact Nat.succ_lt_succ (mergeInl_strictMono (x :: xs) ys i1 i2 hlt)

private theorem mergeInr_strictMono : ∀ (l1 l2 : List Nat) (j1 j2 : Fin l2.length),
    j1.val < j2.val → (mergeInr l1 l2 j1).val < (mergeInr l1 l2 j2).val
  | [], l2, j1, j2, h => by simp only [mergeInr]; exact h
  | _ :: _, [], j1, _, _ => Fin.elim0 j1
  | x :: xs, y :: ys, j1, j2, hlt => by
    simp only [mergeInr]
    by_cases h : y ≤ x
    · rw [dif_pos h, dif_pos h]
      exact Nat.succ_lt_succ (mergeInr_strictMono xs (y :: ys) j1 j2 hlt)
    · rw [dif_neg h, dif_neg h]
      cases j1 with
      | mk k1 hk1 =>
        cases j2 with
        | mk k2 hk2 =>
          cases k2 with
          | zero => exact False.elim (Nat.not_lt_zero _ hlt)
          | succ k2' =>
            cases k1 with
            | zero => exact Nat.zero_lt_succ _
            | succ k1' =>
              exact Nat.succ_lt_succ (mergeInr_strictMono (x :: xs) ys
                ⟨k1', Nat.lt_of_succ_lt_succ hk1⟩ ⟨k2', Nat.lt_of_succ_lt_succ hk2⟩
                (Nat.lt_of_succ_lt_succ hlt))

private theorem mergeInl_get (l1 l2 : List Nat) (i : Fin l1.length) :
    (mergeCols l1 l2).get (mergeInl l1 l2 i) = l1.get i := by
  have h := mergeSplit_get l1 l2 (mergeInl l1 l2 i)
  rw [mergeSplit_inl] at h; exact h

private theorem mergeInr_get (l1 l2 : List Nat) (j : Fin l2.length) :
    (mergeCols l1 l2).get (mergeInr l1 l2 j) = l2.get j := by
  have h := mergeSplit_get l1 l2 (mergeInr l1 l2 j)
  rw [mergeSplit_inr] at h; exact h

private def mergeFilling {lam nu : Partition} {α : Type}
    (T1 : Filling lam α) (T2 : Filling nu α) : Filling (addPart lam nu) α :=
  fun c r =>
    match hs : mergeSplit lam.cols nu.cols c with
    | Sum.inl i =>
      have hget : (addPart lam nu).cols.get c = lam.cols.get i := by
        have h := mergeSplit_get lam.cols nu.cols c
        rw [hs] at h; exact h
      T1 i ⟨r.val, by rw [← hget]; exact r.isLt⟩
    | Sum.inr j =>
      have hget : (addPart lam nu).cols.get c = nu.cols.get j := by
        have h := mergeSplit_get lam.cols nu.cols c
        rw [hs] at h; exact h
      T2 j ⟨r.val, by rw [← hget]; exact r.isLt⟩

private theorem mergeFilling_inl {lam nu : Partition} {α : Type}
    (T1 : Filling lam α) (T2 : Filling nu α)
    (i : Fin lam.cols.length) (r : Fin ((addPart lam nu).cols.get (mergeInl lam.cols nu.cols i))) :
    mergeFilling T1 T2 (mergeInl lam.cols nu.cols i) r =
      T1 i ⟨r.val, by rw [← mergeInl_get lam.cols nu.cols i]; exact r.isLt⟩ := by
  dsimp [mergeFilling]
  split
  · rename_i i' hi'
    rw [mergeSplit_inl] at hi'
    cases hi'; rfl
  · rename_i j' hj'
    rw [mergeSplit_inl] at hj'; cases hj'

private theorem mergeFilling_inr {lam nu : Partition} {α : Type}
    (T1 : Filling lam α) (T2 : Filling nu α)
    (j : Fin nu.cols.length) (r : Fin ((addPart lam nu).cols.get (mergeInr lam.cols nu.cols j))) :
    mergeFilling T1 T2 (mergeInr lam.cols nu.cols j) r =
      T2 j ⟨r.val, by rw [← mergeInr_get lam.cols nu.cols j]; exact r.isLt⟩ := by
  dsimp [mergeFilling]
  split
  · rename_i i' hi'
    rw [mergeSplit_inr] at hi'; cases hi'
  · rename_i j' hj'
    rw [mergeSplit_inr] at hj'
    cases hj'; rfl

private theorem mergeFilling_update_left {lam nu : Partition} {α : Type}
    (T1 : Filling lam α) (T2 : Filling nu α)
    (c : Fin lam.cols.length) (r : Fin (lam.cols.get c)) (v : α) :
    mergeFilling (updateBox T1 c r v) T2 =
      updateBox (mergeFilling T1 T2) (mergeInl lam.cols nu.cols c)
        ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (mergeInl_get lam.cols nu.cols c).symm⟩ v := by
  funext c' r'
  dsimp only [addPart] at c' r' ⊢
  dsimp [mergeFilling, updateBox]
  split
  · rename_i i hi
    by_cases hc' : c' = mergeInl lam.cols nu.cols c
    · subst hc'
      rw [mergeSplit_inl] at hi; cases hi
      rw [dif_pos rfl, dif_pos rfl]
      by_cases hr : r'.val = r.val
      · have h1 : (⟨r'.val, Nat.lt_of_lt_of_eq r'.isLt (mergeInl_get lam.cols nu.cols c)⟩ : Fin (lam.cols.get c)) = r := Fin.ext hr
        have h2 : r' = ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (mergeInl_get lam.cols nu.cols c).symm⟩ := Fin.ext hr
        rw [if_pos h1, if_pos h2]
      · have h1 : (⟨r'.val, Nat.lt_of_lt_of_eq r'.isLt (mergeInl_get lam.cols nu.cols c)⟩ : Fin (lam.cols.get c)) ≠ r :=
          fun h => hr (congrArg Fin.val h)
        have h2 : r' ≠ ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (mergeInl_get lam.cols nu.cols c).symm⟩ :=
          fun h => hr (congrArg Fin.val h)
        rw [if_neg h1, if_neg h2]
    · rw [dif_neg hc']
      have hni : i ≠ c := fun h => by
        subst h; exact hc' (mergeSplit_eq_inl lam.cols nu.cols c' i hi)
      rw [dif_neg hni]
  · rename_i j hj
    have hnc : c' ≠ mergeInl lam.cols nu.cols c := fun h => by
      subst h; rw [mergeSplit_inl] at hj; cases hj
    rw [dif_neg hnc]

private theorem mergeFilling_update_right {lam nu : Partition} {α : Type}
    (T1 : Filling lam α) (T2 : Filling nu α)
    (c : Fin nu.cols.length) (r : Fin (nu.cols.get c)) (v : α) :
    mergeFilling T1 (updateBox T2 c r v) =
      updateBox (mergeFilling T1 T2) (mergeInr lam.cols nu.cols c)
        ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (mergeInr_get lam.cols nu.cols c).symm⟩ v := by
  funext c' r'
  dsimp only [addPart] at c' r' ⊢
  dsimp [mergeFilling, updateBox]
  split
  · rename_i i hi
    have hnc : c' ≠ mergeInr lam.cols nu.cols c := fun h => by
      subst h; rw [mergeSplit_inr] at hi; cases hi
    rw [dif_neg hnc]
  · rename_i j hj
    by_cases hc' : c' = mergeInr lam.cols nu.cols c
    · subst hc'
      rw [mergeSplit_inr] at hj; cases hj
      rw [dif_pos rfl, dif_pos rfl]
      by_cases hr : r'.val = r.val
      · have h1 : (⟨r'.val, Nat.lt_of_lt_of_eq r'.isLt (mergeInr_get lam.cols nu.cols c)⟩ : Fin (nu.cols.get c)) = r := Fin.ext hr
        have h2 : r' = ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (mergeInr_get lam.cols nu.cols c).symm⟩ := Fin.ext hr
        rw [if_pos h1, if_pos h2]
      · have h1 : (⟨r'.val, Nat.lt_of_lt_of_eq r'.isLt (mergeInr_get lam.cols nu.cols c)⟩ : Fin (nu.cols.get c)) ≠ r :=
          fun h => hr (congrArg Fin.val h)
        have h2 : r' ≠ ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (mergeInr_get lam.cols nu.cols c).symm⟩ :=
          fun h => hr (congrArg Fin.val h)
        rw [if_neg h1, if_neg h2]
    · rw [dif_neg hc']
      have hnj : j ≠ c := fun h => by
        subst h; exact hc' (mergeSplit_eq_inr lam.cols nu.cols c' j hj)
      rw [dif_neg hnj]

private theorem lookupFst_map {α1 α2 β1 β2 : Type} [DecidableEq α1] [DecidableEq α2]
    (f : α1 → α2) (g : β1 → β2) (hf : ∀ x y, f x = f y → x = y)
    (l : List (α1 × β1)) (x : α1) :
    lookupFst (l.map (fun p => (f p.1, g p.2))) (f x) = (lookupFst l x).map g := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    simp only [List.map_cons, lookupFst]
    by_cases h : x = p.1
    · subst h; simp
    · have hne : f x ≠ f p.1 := fun h' => h (hf _ _ h')
      rw [if_neg h, if_neg hne, ih]

private theorem lookupSnd_map {α1 α2 β1 β2 : Type} [DecidableEq β1] [DecidableEq β2]
    (f : α1 → α2) (g : β1 → β2) (hg : ∀ x y, g x = g y → x = y)
    (l : List (α1 × β1)) (y : β1) :
    lookupSnd (l.map (fun p => (f p.1, g p.2))) (g y) = (lookupSnd l y).map f := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    simp only [List.map_cons, lookupSnd]
    by_cases h : y = p.2
    · subst h; simp
    · have hne : g y ≠ g p.2 := fun h' => h (hg _ _ h')
      rw [if_neg h, if_neg hne, ih]

private theorem zip_map_both {α1 α2 β1 β2 : Type} (f : α1 → α2) (g : β1 → β2)
    (l1 : List α1) (l2 : List β1) :
    (l1.map f).zip (l2.map g) = (l1.zip l2).map (fun p => (f p.1, g p.2)) := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t1 ih =>
    cases l2 with
    | nil => simp
    | cons b t2 => simp [ih]

private theorem subsetsOfSize_cast {h1 h2 : Nat} (heq : h1 = h2) (k : Nat) :
    subsetsOfSize h2 k = (subsetsOfSize h1 k).map (List.map (Fin.cast heq)) := by
  subst heq
  symm
  have h1 : (List.map (Fin.cast rfl) : List (Fin h1) → List (Fin h1)) = id := by
    funext s; simp
  rw [h1, List.map_id]

private theorem mergeFilling_exchange_left {lam nu : Partition} {α : Type}
    (T1 : Filling lam α) (T2 : Filling nu α)
    (c1 c2 : Fin lam.cols.length)
    (A : List (Fin (lam.cols.get c2))) (B : List (Fin (lam.cols.get c1))) :
    let h1 : lam.cols.get c1 = (addPart lam nu).cols.get (mergeInl lam.cols nu.cols c1) :=
      (mergeInl_get lam.cols nu.cols c1).symm
    let h2 : lam.cols.get c2 = (addPart lam nu).cols.get (mergeInl lam.cols nu.cols c2) :=
      (mergeInl_get lam.cols nu.cols c2).symm
    mergeFilling (exchangeFilling T1 c1 c2 A B) T2 =
      exchangeFilling (mergeFilling T1 T2)
        (mergeInl lam.cols nu.cols c1) (mergeInl lam.cols nu.cols c2)
        (A.map (Fin.cast h2)) (B.map (Fin.cast h1)) := by
  intro h1 h2
  funext c r
  dsimp only [addPart] at h1 h2 c r ⊢
  dsimp only [exchangeFilling]
  by_cases hc1 : c = mergeInl lam.cols nu.cols c1
  · subst hc1
    rw [dif_pos rfl, zip_map_both]
    have hml : ∀ (U : Filling lam α) (i : Fin lam.cols.length) (ri : Fin ((mergeCols lam.cols nu.cols).get (mergeInl lam.cols nu.cols i))),
        mergeFilling U T2 (mergeInl lam.cols nu.cols i) ri =
          U i ⟨ri.val, Nat.lt_of_lt_of_eq ri.isLt (mergeInl_get lam.cols nu.cols i)⟩ :=
      fun U i ri => mergeFilling_inl U T2 i ri
    rw [hml]
    dsimp only [exchangeFilling]
    rw [dif_pos rfl]
    let r0 : Fin (lam.cols.get c1) := ⟨r.val, by rw [h1]; exact r.isLt⟩
    have hr : r = Fin.cast h1 r0 := Fin.ext rfl
    rw [hr, lookupSnd_map (Fin.cast h2) (Fin.cast h1) (fun x y h => Fin.ext (by have hv := congrArg Fin.val h; exact hv))]
    cases hlk : lookupSnd (A.zip B) r0 with
    | none =>
      simp only [Option.map_none]
      change (match lookupSnd (A.zip B) r0 with | some a => T1 c2 a | none => T1 c1 r0) = _
      rw [hlk]; exact (hml T1 c1 (Fin.cast h1 r0)).symm
    | some a =>
      simp only [Option.map_some]
      change (match lookupSnd (A.zip B) r0 with | some a => T1 c2 a | none => T1 c1 r0) = _
      rw [hlk]; exact (hml T1 c2 (Fin.cast h2 a)).symm
  · rw [dif_neg hc1]
    by_cases hc2 : c = mergeInl lam.cols nu.cols c2
    · subst hc2
      rw [dif_pos rfl, zip_map_both]
      have hml : ∀ (U : Filling lam α) (i : Fin lam.cols.length) (ri : Fin ((mergeCols lam.cols nu.cols).get (mergeInl lam.cols nu.cols i))),
          mergeFilling U T2 (mergeInl lam.cols nu.cols i) ri =
            U i ⟨ri.val, Nat.lt_of_lt_of_eq ri.isLt (mergeInl_get lam.cols nu.cols i)⟩ :=
        fun U i ri => mergeFilling_inl U T2 i ri
      rw [hml]
      dsimp only [exchangeFilling]
      have hne12 : c2 ≠ c1 := fun h => by subst h; exact hc1 rfl
      rw [dif_neg hne12, dif_pos rfl]
      let r0 : Fin (lam.cols.get c2) := ⟨r.val, by rw [h2]; exact r.isLt⟩
      have hr : r = Fin.cast h2 r0 := Fin.ext rfl
      rw [hr, lookupFst_map (Fin.cast h2) (Fin.cast h1) (fun x y h => Fin.ext (by have hv := congrArg Fin.val h; exact hv))]
      cases hlk : lookupFst (A.zip B) r0 with
      | none =>
        simp only [Option.map_none]
        change (match lookupFst (A.zip B) r0 with | some b => T1 c1 b | none => T1 c2 r0) = _
        rw [hlk]; exact (hml T1 c2 (Fin.cast h2 r0)).symm
      | some b =>
        simp only [Option.map_some]
        change (match lookupFst (A.zip B) r0 with | some b => T1 c1 b | none => T1 c2 r0) = _
        rw [hlk]; exact (hml T1 c1 (Fin.cast h1 b)).symm
    · rw [dif_neg hc2]
      dsimp only [mergeFilling]
      split
      · rename_i i hi
        have hni1 : i ≠ c1 := fun h => by subst h; exact hc1 (mergeSplit_eq_inl _ _ c i hi)
        have hni2 : i ≠ c2 := fun h => by subst h; exact hc2 (mergeSplit_eq_inl _ _ c i hi)
        rw [dif_neg hni1, dif_neg hni2]
      · rfl

private theorem mergeFilling_exchange_right {lam nu : Partition} {α : Type}
    (T1 : Filling lam α) (T2 : Filling nu α)
    (c1 c2 : Fin nu.cols.length)
    (A : List (Fin (nu.cols.get c2))) (B : List (Fin (nu.cols.get c1))) :
    let h1 : nu.cols.get c1 = (addPart lam nu).cols.get (mergeInr lam.cols nu.cols c1) :=
      (mergeInr_get lam.cols nu.cols c1).symm
    let h2 : nu.cols.get c2 = (addPart lam nu).cols.get (mergeInr lam.cols nu.cols c2) :=
      (mergeInr_get lam.cols nu.cols c2).symm
    mergeFilling T1 (exchangeFilling T2 c1 c2 A B) =
      exchangeFilling (mergeFilling T1 T2)
        (mergeInr lam.cols nu.cols c1) (mergeInr lam.cols nu.cols c2)
        (A.map (Fin.cast h2)) (B.map (Fin.cast h1)) := by
  intro h1 h2
  funext c r
  dsimp only [addPart] at h1 h2 c r ⊢
  dsimp only [exchangeFilling]
  by_cases hc1 : c = mergeInr lam.cols nu.cols c1
  · subst hc1
    rw [dif_pos rfl, zip_map_both]
    have hmr : ∀ (U : Filling nu α) (j : Fin nu.cols.length) (rj : Fin ((mergeCols lam.cols nu.cols).get (mergeInr lam.cols nu.cols j))),
        mergeFilling T1 U (mergeInr lam.cols nu.cols j) rj =
          U j ⟨rj.val, Nat.lt_of_lt_of_eq rj.isLt (mergeInr_get lam.cols nu.cols j)⟩ :=
      fun U j rj => mergeFilling_inr T1 U j rj
    rw [hmr]
    dsimp only [exchangeFilling]
    rw [dif_pos rfl]
    let r0 : Fin (nu.cols.get c1) := ⟨r.val, by rw [h1]; exact r.isLt⟩
    have hr : r = Fin.cast h1 r0 := Fin.ext rfl
    rw [hr, lookupSnd_map (Fin.cast h2) (Fin.cast h1) (fun x y h => Fin.ext (by have hv := congrArg Fin.val h; exact hv))]
    cases hlk : lookupSnd (A.zip B) r0 with
    | none =>
      simp only [Option.map_none]
      change (match lookupSnd (A.zip B) r0 with | some a => T2 c2 a | none => T2 c1 r0) = _
      rw [hlk]; exact (hmr T2 c1 (Fin.cast h1 r0)).symm
    | some a =>
      simp only [Option.map_some]
      change (match lookupSnd (A.zip B) r0 with | some a => T2 c2 a | none => T2 c1 r0) = _
      rw [hlk]; exact (hmr T2 c2 (Fin.cast h2 a)).symm
  · rw [dif_neg hc1]
    by_cases hc2 : c = mergeInr lam.cols nu.cols c2
    · subst hc2
      rw [dif_pos rfl, zip_map_both]
      have hmr : ∀ (U : Filling nu α) (j : Fin nu.cols.length) (rj : Fin ((mergeCols lam.cols nu.cols).get (mergeInr lam.cols nu.cols j))),
          mergeFilling T1 U (mergeInr lam.cols nu.cols j) rj =
            U j ⟨rj.val, Nat.lt_of_lt_of_eq rj.isLt (mergeInr_get lam.cols nu.cols j)⟩ :=
        fun U j rj => mergeFilling_inr T1 U j rj
      rw [hmr]
      dsimp only [exchangeFilling]
      have hne12 : c2 ≠ c1 := fun h => by subst h; exact hc1 rfl
      rw [dif_neg hne12, dif_pos rfl]
      let r0 : Fin (nu.cols.get c2) := ⟨r.val, by rw [h2]; exact r.isLt⟩
      have hr : r = Fin.cast h2 r0 := Fin.ext rfl
      rw [hr, lookupFst_map (Fin.cast h2) (Fin.cast h1) (fun x y h => Fin.ext (by have hv := congrArg Fin.val h; exact hv))]
      cases hlk : lookupFst (A.zip B) r0 with
      | none =>
        simp only [Option.map_none]
        change (match lookupFst (A.zip B) r0 with | some b => T2 c1 b | none => T2 c2 r0) = _
        rw [hlk]; exact (hmr T2 c2 (Fin.cast h2 r0)).symm
      | some b =>
        simp only [Option.map_some]
        change (match lookupFst (A.zip B) r0 with | some b => T2 c1 b | none => T2 c2 r0) = _
        rw [hlk]; exact (hmr T2 c1 (Fin.cast h1 b)).symm
    · rw [dif_neg hc2]
      dsimp only [mergeFilling]
      split
      · rfl
      · rename_i j hj
        have hnj1 : j ≠ c1 := fun h => by subst h; exact hc1 (mergeSplit_eq_inr _ _ c j hj)
        have hnj2 : j ≠ c2 := fun h => by subst h; exact hc2 (mergeSplit_eq_inr _ _ c j hj)
        rw [dif_neg hnj1, dif_neg hnj2]

private theorem pairwise_lt_map_cast {h1 h2 : Nat} (heq : h1 = h2) (A : List (Fin h1))
    (hA : A.Pairwise (· < ·)) : (A.map (Fin.cast heq)).Pairwise (· < ·) := by
  subst heq
  simpa using hA

private def mergeTermRight {lam nu : Partition}
    (T1 : Filling lam V.Carrier) (l2 : List (R × Filling nu V.Carrier)) :
    List (R × Filling (addPart lam nu) V.Carrier) :=
  l2.map (fun p => (p.1, mergeFilling T1 p.2))

private def mergeTerms {lam nu : Partition}
    (l1 : List (R × Filling lam V.Carrier)) (l2 : List (R × Filling nu V.Carrier)) :
    List (R × Filling (addPart lam nu) V.Carrier) :=
  l1.flatMap (fun p1 => l2.map (fun p2 => (p1.1 * p2.1, mergeFilling p1.2 p2.2)))

private theorem mergeTermRight_rel {lam nu : Partition}
    (T1 : Filling lam V.Carrier) {l2 l2' : List (R × Filling nu V.Carrier)}
    (h : SchurRel R V nu l2 l2') :
    SchurRel R V (addPart lam nu) (mergeTermRight T1 l2) (mergeTermRight T1 l2') := by
  induction h with
  | refl _ => exact SchurRel.refl _
  | symm _ ih => exact SchurRel.symm ih
  | trans _ _ ih1 ih2 => exact SchurRel.trans ih1 ih2
  | append_congr _ _ ih1 ih2 =>
    dsimp [mergeTermRight]; rw [List.map_append, List.map_append]
    exact SchurRel.append_congr ih1 ih2
  | append_comm _ _ =>
    dsimp [mergeTermRight]; rw [List.map_append, List.map_append]
    exact SchurRel.append_comm _ _
  | term_zero _ => exact SchurRel.term_zero _
  | term_add a b _ => exact SchurRel.term_add a b _
  | scale_congr a _ ih =>
    have hsc : ∀ u : List (R × Filling nu V.Carrier),
        mergeTermRight T1 (scaleTerms a u) = scaleTerms a (mergeTermRight T1 u) := by
      intro u; induction u with
      | nil => rfl
      | cons p t iht => simp [mergeTermRight, scaleTerms]
    rw [hsc, hsc]; exact SchurRel.scale_congr a ih
  | multi_add T2 c r v1 v2 =>
    dsimp [mergeTermRight, List.map]
    rw [mergeFilling_update_right, mergeFilling_update_right, mergeFilling_update_right]
    exact SchurRel.multi_add _ _ _ _ _
  | multi_smul T2 c r a v =>
    dsimp [mergeTermRight, List.map]
    rw [mergeFilling_update_right, mergeFilling_update_right]
    exact SchurRel.multi_smul _ _ _ _ _
  | col_alt T2 c r1 r2 hne heq =>
    dsimp [mergeTermRight, List.map]
    let c' := mergeInr lam.cols nu.cols c
    have hget := mergeInr_get lam.cols nu.cols c
    let r1' : Fin ((addPart lam nu).cols.get c') := ⟨r1.val, Nat.lt_of_lt_of_eq r1.isLt hget.symm⟩
    let r2' : Fin ((addPart lam nu).cols.get c') := ⟨r2.val, Nat.lt_of_lt_of_eq r2.isLt hget.symm⟩
    refine SchurRel.col_alt (mergeFilling T1 T2) c' r1' r2' (fun h => hne (Fin.ext (by have hv := congrArg Fin.val h; exact hv))) ?_
    rw [mergeFilling_inr, mergeFilling_inr]
    exact heq
  | exchange T2 c1 c2 hlt A hA =>
    dsimp [mergeTermRight, List.map]
    rw [List.map_map]
    let c1' := mergeInr lam.cols nu.cols c1
    let c2' := mergeInr lam.cols nu.cols c2
    have h1 : nu.cols.get c1 = (addPart lam nu).cols.get c1' := (mergeInr_get lam.cols nu.cols c1).symm
    have h2 : nu.cols.get c2 = (addPart lam nu).cols.get c2' := (mergeInr_get lam.cols nu.cols c2).symm
    have hlt' : c1'.val < c2'.val := mergeInr_strictMono lam.cols nu.cols c1 c2 hlt
    have hex := SchurRel.exchange (R := R) (V := V) (mergeFilling T1 T2) c1' c2' hlt'
      (A.map (Fin.cast h2)) (pairwise_lt_map_cast h2 A hA)
    rw [List.length_map, subsetsOfSize_cast h1 A.length, List.map_map] at hex
    have hmap : List.map ((fun p : R × Filling nu V.Carrier => (p.1, mergeFilling T1 p.2)) ∘
        (fun B => (1, exchangeFilling T2 c1 c2 A B))) (subsetsOfSize (nu.cols.get c1) A.length) =
        List.map ((fun B => (1, exchangeFilling (mergeFilling T1 T2) c1' c2' (A.map (Fin.cast h2)) B)) ∘
          List.map (Fin.cast h1)) (subsetsOfSize (nu.cols.get c1) A.length) :=
      List.map_congr_left (fun B _ => by
        dsimp [Function.comp]; congr 1; exact mergeFilling_exchange_right T1 T2 c1 c2 A B)
    exact hmap ▸ hex

private theorem mergeTermLeft_rel {lam nu : Partition}
    {l1 l1' : List (R × Filling lam V.Carrier)} (h : SchurRel R V lam l1 l1')
    (T2 : Filling nu V.Carrier) :
    SchurRel R V (addPart lam nu)
      (l1.map (fun p => (p.1, mergeFilling p.2 T2)))
      (l1'.map (fun p => (p.1, mergeFilling p.2 T2))) := by
  induction h with
  | refl _ => exact SchurRel.refl _
  | symm _ ih => exact SchurRel.symm ih
  | trans _ _ ih1 ih2 => exact SchurRel.trans ih1 ih2
  | append_congr _ _ ih1 ih2 =>
    rw [List.map_append, List.map_append]
    exact SchurRel.append_congr ih1 ih2
  | append_comm _ _ =>
    rw [List.map_append, List.map_append]
    exact SchurRel.append_comm _ _
  | term_zero _ => exact SchurRel.term_zero _
  | term_add a b _ => exact SchurRel.term_add a b _
  | scale_congr a _ ih =>
    have hsc : ∀ u : List (R × Filling lam V.Carrier),
        (scaleTerms a u).map (fun p => (p.1, mergeFilling p.2 T2)) =
        scaleTerms a (u.map (fun p => (p.1, mergeFilling p.2 T2))) := by
      intro u; induction u with
      | nil => rfl
      | cons p t _ => simp [scaleTerms]
    rw [hsc, hsc]; exact SchurRel.scale_congr a ih
  | multi_add T1 c r v1 v2 =>
    dsimp [List.map]
    rw [mergeFilling_update_left, mergeFilling_update_left, mergeFilling_update_left]
    exact SchurRel.multi_add _ _ _ _ _
  | multi_smul T1 c r a v =>
    dsimp [List.map]
    rw [mergeFilling_update_left, mergeFilling_update_left]
    exact SchurRel.multi_smul _ _ _ _ _
  | col_alt T1 c r1 r2 hne heq =>
    dsimp [List.map]
    let c' := mergeInl lam.cols nu.cols c
    have hget := mergeInl_get lam.cols nu.cols c
    let r1' : Fin ((addPart lam nu).cols.get c') := ⟨r1.val, Nat.lt_of_lt_of_eq r1.isLt hget.symm⟩
    let r2' : Fin ((addPart lam nu).cols.get c') := ⟨r2.val, Nat.lt_of_lt_of_eq r2.isLt hget.symm⟩
    refine SchurRel.col_alt (mergeFilling T1 T2) c' r1' r2' (fun h => hne (Fin.ext (by have hv := congrArg Fin.val h; exact hv))) ?_
    rw [mergeFilling_inl, mergeFilling_inl]
    exact heq
  | exchange T1 c1 c2 hlt A hA =>
    dsimp [List.map]
    rw [List.map_map]
    let c1' := mergeInl lam.cols nu.cols c1
    let c2' := mergeInl lam.cols nu.cols c2
    have h1 : lam.cols.get c1 = (addPart lam nu).cols.get c1' := (mergeInl_get lam.cols nu.cols c1).symm
    have h2 : lam.cols.get c2 = (addPart lam nu).cols.get c2' := (mergeInl_get lam.cols nu.cols c2).symm
    have hlt' : c1'.val < c2'.val := mergeInl_strictMono lam.cols nu.cols c1 c2 hlt
    have hex := SchurRel.exchange (R := R) (V := V) (mergeFilling T1 T2) c1' c2' hlt'
      (A.map (Fin.cast h2)) (pairwise_lt_map_cast h2 A hA)
    rw [List.length_map, subsetsOfSize_cast h1 A.length, List.map_map] at hex
    have hmap : List.map ((fun p : R × Filling lam V.Carrier => (p.1, mergeFilling p.2 T2)) ∘
        (fun B => (1, exchangeFilling T1 c1 c2 A B))) (subsetsOfSize (lam.cols.get c1) A.length) =
        List.map ((fun B => (1, exchangeFilling (mergeFilling T1 T2) c1' c2' (A.map (Fin.cast h2)) B)) ∘
          List.map (Fin.cast h1)) (subsetsOfSize (lam.cols.get c1) A.length) :=
      List.map_congr_left (fun B _ => by
        dsimp [Function.comp]; congr 1; exact mergeFilling_exchange_left T1 T2 c1 c2 A B)
    exact hmap ▸ hex

private theorem mergeTerms_rel_right {lam nu : Partition}
    (l1 : List (R × Filling lam V.Carrier)) {l2 l2' : List (R × Filling nu V.Carrier)}
    (h : SchurRel R V nu l2 l2') :
    SchurRel R V (addPart lam nu) (mergeTerms l1 l2) (mergeTerms l1 l2') := by
  induction l1 with
  | nil => exact SchurRel.refl []
  | cons p1 t1 ih =>
    dsimp [mergeTerms, List.flatMap]
    have hsc : ∀ u : List (R × Filling nu V.Carrier),
        u.map (fun p2 => (p1.1 * p2.1, mergeFilling p1.2 p2.2)) =
        scaleTerms p1.1 (mergeTermRight p1.2 u) := by
      intro u; induction u with
      | nil => rfl
      | cons p2 t2 _ => simp [scaleTerms, mergeTermRight]
    change SchurRel R V (addPart lam nu)
      (List.map (fun p2 => (p1.1 * p2.1, mergeFilling p1.2 p2.2)) l2 ++ mergeTerms t1 l2)
      (List.map (fun p2 => (p1.1 * p2.1, mergeFilling p1.2 p2.2)) l2' ++ mergeTerms t1 l2')
    rw [hsc l2, hsc l2']
    exact SchurRel.append_congr (SchurRel.scale_congr p1.1 (mergeTermRight_rel p1.2 h)) ih

private theorem mergeTerms_swap_flatMap {lam nu : Partition}
    (l1 : List (R × Filling lam V.Carrier)) (l2 : List (R × Filling nu V.Carrier)) :
    SchurRel R V (addPart lam nu) (mergeTerms l1 l2)
      (l2.flatMap (fun p2 => scaleTerms p2.1 (l1.map (fun p1 => (p1.1, mergeFilling p1.2 p2.2))))) := by
  induction l2 with
  | nil =>
    have hnil : ∀ u : List (R × Filling lam V.Carrier), mergeTerms (nu := nu) u [] = [] := by
      intro u; induction u with
      | nil => rfl
      | cons _ t iht => simp [mergeTerms]
    rw [hnil]; exact SchurRel.refl []
  | cons p2 t2 ih =>
    dsimp [List.flatMap]
    have hsplit : ∀ u : List (R × Filling lam V.Carrier),
        SchurRel R V (addPart lam nu) (mergeTerms u (p2 :: t2))
          (scaleTerms p2.1 (u.map (fun p1 => (p1.1, mergeFilling p1.2 p2.2))) ++ mergeTerms u t2) := by
      intro u
      induction u with
      | nil => exact SchurRel.refl []
      | cons p1 t1 ihu =>
        dsimp [mergeTerms, List.flatMap, scaleTerms, List.map]
        have hstep1 : SchurRel R V (addPart lam nu)
            ([(p1.1 * p2.1, mergeFilling p1.2 p2.2)] ++
              (t2.map (fun q => (p1.1 * q.1, mergeFilling p1.2 q.2)) ++ mergeTerms t1 (p2 :: t2)))
            ([(p1.1 * p2.1, mergeFilling p1.2 p2.2)] ++
              (t2.map (fun q => (p1.1 * q.1, mergeFilling p1.2 q.2)) ++
                (scaleTerms p2.1 (t1.map (fun q => (q.1, mergeFilling q.2 p2.2))) ++ mergeTerms t1 t2))) :=
          SchurRel.append_congr (SchurRel.refl _) (SchurRel.append_congr (SchurRel.refl _) ihu)
        have hcomm : SchurRel R V (addPart lam nu)
            (t2.map (fun q => (p1.1 * q.1, mergeFilling p1.2 q.2)) ++
              (scaleTerms p2.1 (t1.map (fun q => (q.1, mergeFilling q.2 p2.2))) ++ mergeTerms t1 t2))
            (scaleTerms p2.1 (t1.map (fun q => (q.1, mergeFilling q.2 p2.2))) ++
              (t2.map (fun q => (p1.1 * q.1, mergeFilling p1.2 q.2)) ++ mergeTerms t1 t2)) := by
          have h1 := SchurRel.append_comm (R := R) (V := V) (mu := addPart lam nu)
            (t2.map (fun q => (p1.1 * q.1, mergeFilling p1.2 q.2)))
            (scaleTerms p2.1 (t1.map (fun q => (q.1, mergeFilling q.2 p2.2))))
          have h2 : (t2.map (fun q => (p1.1 * q.1, mergeFilling p1.2 q.2)) ++
              scaleTerms p2.1 (t1.map (fun q => (q.1, mergeFilling q.2 p2.2)))) ++ mergeTerms t1 t2 =
              t2.map (fun q => (p1.1 * q.1, mergeFilling p1.2 q.2)) ++
                (scaleTerms p2.1 (t1.map (fun q => (q.1, mergeFilling q.2 p2.2))) ++ mergeTerms t1 t2) :=
            List.append_assoc _ _ _
          have h3 : (scaleTerms p2.1 (t1.map (fun q => (q.1, mergeFilling q.2 p2.2))) ++
              t2.map (fun q => (p1.1 * q.1, mergeFilling p1.2 q.2))) ++ mergeTerms t1 t2 =
              scaleTerms p2.1 (t1.map (fun q => (q.1, mergeFilling q.2 p2.2))) ++
                (t2.map (fun q => (p1.1 * q.1, mergeFilling p1.2 q.2)) ++ mergeTerms t1 t2) :=
            List.append_assoc _ _ _
          rw [← h2, ← h3]
          exact SchurRel.append_congr h1 (SchurRel.refl _)
        have hstep2 := SchurRel.trans hstep1 (SchurRel.append_congr (SchurRel.refl _) hcomm)
        have hLHS : [(p1.1 * p2.1, mergeFilling p1.2 p2.2)] ++
              (t2.map (fun q => (p1.1 * q.1, mergeFilling p1.2 q.2)) ++ mergeTerms t1 (p2 :: t2)) =
            (p1.1 * p2.1, mergeFilling p1.2 p2.2) ::
              (t2.map (fun q => (p1.1 * q.1, mergeFilling p1.2 q.2)) ++ mergeTerms t1 (p2 :: t2)) := rfl
        have hRHS : [(p1.1 * p2.1, mergeFilling p1.2 p2.2)] ++
              (scaleTerms p2.1 (t1.map (fun q => (q.1, mergeFilling q.2 p2.2))) ++
                (t2.map (fun q => (p1.1 * q.1, mergeFilling p1.2 q.2)) ++ mergeTerms t1 t2)) =
            (p2.1 * p1.1, mergeFilling p1.2 p2.2) ::
              (scaleTerms p2.1 (t1.map (fun q => (q.1, mergeFilling q.2 p2.2))) ++
                (t2.map (fun q => (p1.1 * q.1, mergeFilling p1.2 q.2)) ++ mergeTerms t1 t2)) := by
          rw [mul_comm p1.1 p2.1]; rfl
        rw [hLHS, hRHS] at hstep2
        exact hstep2
    exact SchurRel.trans (hsplit l1) (SchurRel.append_congr (SchurRel.refl _) ih)

private theorem mergeTerms_rel_left {lam nu : Partition}
    {l1 l1' : List (R × Filling lam V.Carrier)} (h : SchurRel R V lam l1 l1')
    (l2 : List (R × Filling nu V.Carrier)) :
    SchurRel R V (addPart lam nu) (mergeTerms l1 l2) (mergeTerms l1' l2) := by
  refine SchurRel.trans (mergeTerms_swap_flatMap l1 l2)
    (SchurRel.trans ?_ (SchurRel.symm (mergeTerms_swap_flatMap l1' l2)))
  induction l2 with
  | nil => exact SchurRel.refl []
  | cons p2 t2 ih =>
    dsimp [List.flatMap]
    exact SchurRel.append_congr (SchurRel.scale_congr p2.1 (mergeTermLeft_rel h p2.2)) ih

private def cartanMulFun (lam nu : Partition) : SchurMulMap R V lam nu (addPart lam nu) where
  toFun := fun x y =>
    Quot.lift (fun l1 => Quot.lift (fun l2 => Quot.mk _ (mergeTerms l1 l2))
      (fun _ _ h => Quot.sound (mergeTerms_rel_right l1 h)) y)
      (fun _ _ h => by
        induction y using Quot.ind with
        | _ l2 => exact Quot.sound (mergeTerms_rel_left h l2))
      x
  map_add_left := fun x1 x2 y => by
    induction x1 using Quot.ind with
    | _ l1 =>
      induction x2 using Quot.ind with
      | _ l1' =>
        induction y using Quot.ind with
        | _ l2 =>
          dsimp [schurAdd, mergeTerms]
          rw [List.flatMap_append]
  map_smul_left := fun a x y => by
    induction x using Quot.ind with
    | _ l1 =>
      induction y using Quot.ind with
      | _ l2 =>
        dsimp [schurSmul, mergeTerms, scaleTerms]
        congr 1
        have hrow : ∀ p1 : R × Filling lam V.Carrier,
            l2.map (fun p2 => ((a * p1.1) * p2.1, mergeFilling p1.2 p2.2)) =
            (l2.map (fun p2 => (p1.1 * p2.1, mergeFilling p1.2 p2.2))).map (fun p => (a * p.1, p.2)) := by
          intro p1; induction l2 with
          | nil => rfl
          | cons p2 t2 ih2 => simp only [List.map_cons]; rw [ih2, mul_assoc]
        induction l1 with
        | nil => rfl
        | cons p1 t1 ih =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append, ih, hrow]
  map_add_right := fun x y1 y2 => by
    induction x using Quot.ind with
    | _ l1 =>
      induction y1 using Quot.ind with
      | _ l2 =>
        induction y2 using Quot.ind with
        | _ l2' =>
          dsimp [schurAdd]
          apply Quot.sound
          refine SchurRel.trans (mergeTerms_swap_flatMap l1 (l2 ++ l2')) ?_
          rw [List.flatMap_append]
          exact SchurRel.append_congr
            (SchurRel.symm (mergeTerms_swap_flatMap l1 l2))
            (SchurRel.symm (mergeTerms_swap_flatMap l1 l2'))
  map_smul_right := fun a x y => by
    induction x using Quot.ind with
    | _ l1 =>
      induction y using Quot.ind with
      | _ l2 =>
        dsimp [schurSmul, mergeTerms, scaleTerms]
        congr 1
        have hrow : ∀ p1 : R × Filling lam V.Carrier,
            (l2.map (fun p => (a * p.1, p.2))).map (fun p2 => (p1.1 * p2.1, mergeFilling p1.2 p2.2)) =
            (l2.map (fun p2 => (p1.1 * p2.1, mergeFilling p1.2 p2.2))).map (fun p => (a * p.1, p.2)) := by
          intro p1; induction l2 with
          | nil => rfl
          | cons p2 t2 ih2 =>
            simp only [List.map_cons, ih2]
            congr 1; congr 1
            rw [← mul_assoc, mul_comm p1.1 a, mul_assoc]
        induction l1 with
        | nil => rfl
        | cons p1 t1 ih =>
          simp only [List.flatMap_cons, List.map_append]; rw [hrow, ih]
  equivariant := fun g x y => by
    induction x using Quot.ind with
    | _ l1 =>
      induction y using Quot.ind with
      | _ l2 =>
        dsimp [schurAct, mergeTerms]
        congr 1
        have hmf : ∀ (T1 : Filling lam V.Carrier) (T2 : Filling nu V.Carrier),
            mergeFilling (fun c r => g.toFun (T1 c r)) (fun c r => g.toFun (T2 c r)) =
            fun c r => g.toFun (mergeFilling T1 T2 c r) := by
          intro T1 T2; funext c r; dsimp [mergeFilling]; split <;> rfl
        have hrow : ∀ p1 : R × Filling lam V.Carrier,
            (l2.map (fun p => (p.1, fun c r => g.toFun (p.2 c r)))).map
              (fun p2 => (p1.1 * p2.1, mergeFilling (fun c r => g.toFun (p1.2 c r)) p2.2)) =
            (l2.map (fun p2 => (p1.1 * p2.1, mergeFilling p1.2 p2.2))).map
              (fun p => (p.1, fun c r => g.toFun (p.2 c r))) := by
          intro p1; induction l2 with
          | nil => rfl
          | cons p2 t2 ih2 =>
            simp only [List.map_cons, ih2, hmf]
        induction l1 with
        | nil => rfl
        | cons p1 t1 ih =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append]
          exact congrArg₂ (· ++ ·) (hrow p1) ih

private def cartanDiffFun (lam nu : Partition) :
    SchurDiffFamily R V lam (addPart lam nu) Unit (fun _ => nu) :=
  toDiffFamily (fun _ : Unit => cartanMulFun lam nu)

/-! ### Part 4b: Column-Permutation Invariance, Associativity, Commutativity, & Specializations -/

private theorem subsetsOfSize_diag : ∀ (h : Nat), subsetsOfSize h h = [List.finRange h]
  | 0 => rfl
  | h + 1 => by
    have hgt : ∀ (m k : Nat), m < k → subsetsOfSize m k = [] := by
      intro m; induction m with
      | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
      | succ m' ihm =>
        intro k hk; cases k with
        | zero => omega
        | succ k' =>
          dsimp [subsetsOfSize]
          rw [ihm (k' + 1) (by omega), ihm k' (by omega)]; rfl
    dsimp [subsetsOfSize]
    rw [hgt h (h + 1) (Nat.lt_succ_self h), subsetsOfSize_diag h]
    simp [List.finRange_succ_last]

private theorem lookupFst_zip_finRange {h : Nat} (r : Fin h) :
    lookupFst ((List.finRange h).zip (List.finRange h)) r = some r := by
  have hgen : ∀ (l : List (Fin h)), l.Nodup → r ∈ l → lookupFst (l.zip l) r = some r := by
    intro l hnd hr
    induction l with
    | nil => cases hr
    | cons a t ih =>
      dsimp [lookupFst]
      by_cases hra : r = a
      · subst hra; simp
      · rw [if_neg hra]
        exact ih (List.nodup_cons.mp hnd).2 (by
          rcases List.mem_cons.mp hr with rfl | ht
          · exact absurd rfl hra
          · exact ht)
  exact hgen (List.finRange h) (List.nodup_finRange h) (List.mem_finRange r)

private theorem lookupSnd_zip_finRange {h : Nat} (r : Fin h) :
    lookupSnd ((List.finRange h).zip (List.finRange h)) r = some r := by
  have hgen : ∀ (l : List (Fin h)), l.Nodup → r ∈ l → lookupSnd (l.zip l) r = some r := by
    intro l hnd hr
    induction l with
    | nil => cases hr
    | cons a t ih =>
      dsimp [lookupSnd]
      by_cases hra : r = a
      · subst hra; simp
      · rw [if_neg hra]
        exact ih (List.nodup_cons.mp hnd).2 (by
          rcases List.mem_cons.mp hr with rfl | ht
          · exact absurd rfl hra
          · exact ht)
  exact hgen (List.finRange h) (List.nodup_finRange h) (List.mem_finRange r)

private theorem pairwise_lt_finRange : ∀ (h : Nat), (List.finRange h).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | h + 1 => by
    rw [List.finRange_succ_last, List.pairwise_append]
    refine ⟨?_, List.Pairwise.cons (fun _ hx => by cases hx) List.Pairwise.nil, ?_⟩
    · have := pairwise_lt_finRange h
      exact List.pairwise_map.mpr (this.imp (fun {a b} hab => hab))
    · intro a ha b hb
      rcases List.mem_map.mp ha with ⟨a0, _, rfl⟩
      rcases List.mem_singleton.mp hb with rfl
      exact a0.isLt

/-- Swapping two columns of equal height leaves `[T] ∈ S_mu V` unchanged. -/
private theorem schurGen_swapCols {mu : Partition} (T : Filling mu V.Carrier)
    (c1 c2 : Fin mu.cols.length) (hht : mu.cols.get c1 = mu.cols.get c2) :
    schurGen T = schurGen (fun c r =>
      if h1 : c = c1 then T c2 (hht ▸ h1 ▸ r)
      else if h2 : c = c2 then T c1 (hht.symm ▸ h2 ▸ r)
      else T c r) := by
  by_cases heq : c1 = c2
  · subst heq; congr 1; funext c r
    by_cases hc : c = c1
    · subst hc; simp
    · rw [dif_neg hc, dif_neg hc]
  · have hlt_case : ∀ (a b : Fin mu.cols.length), a.val < b.val →
        (h : mu.cols.get a = mu.cols.get b) →
        schurGen T = schurGen (fun c r =>
          if h1 : c = a then T b (h ▸ h1 ▸ r)
          else if h2 : c = b then T a (h.symm ▸ h2 ▸ r)
          else T c r) := by
      intro a b hlt h
      let A := List.finRange (mu.cols.get b)
      have hex := Quot.sound (SchurRel.exchange (R := R) (V := V) T a b hlt A (pairwise_lt_finRange _))
      have hlen : A.length = mu.cols.get b := List.length_finRange
      rw [hlen] at hex
      have hsub : subsetsOfSize (mu.cols.get a) (mu.cols.get b) = [(List.finRange (mu.cols.get a))] := by
        rw [h]; exact subsetsOfSize_diag _
      rw [hsub] at hex
      dsimp [List.map] at hex
      refine hex.trans (congrArg schurGen ?_)
      have hfr_cast : ∀ {n1 n2 : Nat} (hh : n1 = n2),
          List.finRange n2 = (List.finRange n1).map (Fin.cast hh) := by
        intro n1 n2 hh; subst hh; simp
      have hcast_eq : ∀ {n1 n2 : Nat} (hh : n1 = n2) (x : Fin n1),
          Fin.cast hh x = hh ▸ x := by
        intro n1 n2 hh x; subst hh; rfl
      funext c r; dsimp [exchangeFilling]
      by_cases hc1 : c = a
      · subst hc1; rw [dif_pos rfl, dif_pos rfl]
        have hzip : A.zip (List.finRange (mu.cols.get c)) =
            ((List.finRange (mu.cols.get c)).zip (List.finRange (mu.cols.get c))).map
              (fun p => (Fin.cast h p.1, p.2)) := by
          have hfr : A = (List.finRange (mu.cols.get c)).map (Fin.cast h) := hfr_cast h
          rw [hfr]
          have h2 := zip_map_both (Fin.cast h) id (List.finRange (mu.cols.get c)) (List.finRange (mu.cols.get c))
          rw [List.map_id] at h2; exact h2
        have hlk := lookupSnd_map (Fin.cast h) (fun x => x) (fun _ _ h' => h')
          ((List.finRange (mu.cols.get c)).zip (List.finRange (mu.cols.get c))) r
        rw [lookupSnd_zip_finRange] at hlk
        simp only [Option.map_some, List.get_eq_getElem] at hzip hlk
        rw [hzip, hlk]
        exact congrArg (T b) (hcast_eq h r)
      · rw [dif_neg hc1, dif_neg hc1]
        by_cases hc2 : c = b
        · subst hc2; rw [dif_pos rfl, dif_pos rfl]
          have hzip : A.zip (List.finRange (mu.cols.get a)) =
              ((List.finRange (mu.cols.get c)).zip (List.finRange (mu.cols.get c))).map
                (fun p => (p.1, Fin.cast h.symm p.2)) := by
            have hfr : List.finRange (mu.cols.get a) = (List.finRange (mu.cols.get c)).map (Fin.cast h.symm) := hfr_cast h.symm
            rw [hfr]
            have h2 := zip_map_both id (Fin.cast h.symm) (List.finRange (mu.cols.get c)) (List.finRange (mu.cols.get c))
            rw [List.map_id] at h2; exact h2
          have hlk := lookupFst_map (fun x => x) (Fin.cast h.symm) (fun _ _ h' => h')
            ((List.finRange (mu.cols.get c)).zip (List.finRange (mu.cols.get c))) r
          rw [lookupFst_zip_finRange] at hlk
          simp only [Option.map_some, List.get_eq_getElem] at hzip hlk
          rw [hzip, hlk]
          exact congrArg (T a) (hcast_eq h.symm r)
        · rw [dif_neg hc2, dif_neg hc2]
    by_cases hlt : c1.val < c2.val
    · exact hlt_case c1 c2 hlt hht
    · have hgt : c2.val < c1.val := by
        have : c1.val ≠ c2.val := fun h => heq (Fin.ext h)
        omega
      rw [hlt_case c2 c1 hgt hht.symm]
      congr 1; funext c r
      by_cases hc1 : c = c1
      · subst hc1; simp only [dif_neg heq, ↓reduceDIte]
      · by_cases hc2 : c = c2
        · subst hc2; simp only [dif_neg hc1, ↓reduceDIte]
        · simp only [dif_neg hc1, dif_neg hc2]

/-- Any height-preserving column bijection leaves `[T] ∈ S_mu V` unchanged. -/
private theorem schurGen_permCols {mu : Partition}
    (σ τ : Fin mu.cols.length → Fin mu.cols.length)
    (hleft : ∀ c, τ (σ c) = c) (hright : ∀ c, σ (τ c) = c)
    (hht : ∀ c, mu.cols.get (σ c) = mu.cols.get c)
    (T : Filling mu V.Carrier) :
    schurGen (fun c r => T (σ c) (hht c ▸ r)) = schurGen T := by
  have hgen : ∀ (k : Nat), k ≤ mu.cols.length →
      ∀ (σ τ : Fin mu.cols.length → Fin mu.cols.length),
      (∀ c, τ (σ c) = c) → (∀ c, σ (τ c) = c) →
      (hht : ∀ c, mu.cols.get (σ c) = mu.cols.get c) →
      (∀ c : Fin mu.cols.length, k ≤ c.val → σ c = c) →
      ∀ (U : Filling mu V.Carrier),
      schurGen (fun c r => U (σ c) (hht c ▸ r)) = schurGen U := by
    intro k
    induction k with
    | zero =>
      intro _ σ _ _ _ hht hfix U
      congr 1; funext c r
      have hc : σ c = c := hfix c (Nat.zero_le _)
      have hcast : ∀ (c' : Fin mu.cols.length) (heq : c' = c) (hh : mu.cols.get c' = mu.cols.get c),
          U c' (hh ▸ r) = U c r := by
        intro c' heq hh; subst heq; rfl
      exact hcast (σ c) hc (hht c)
    | succ k ih =>
      intro hk σ τ hleft hright hht hfix U
      let ck : Fin mu.cols.length := ⟨k, hk⟩
      let a : Fin mu.cols.length := σ ck
      let sw : Fin mu.cols.length → Fin mu.cols.length :=
        fun c => if c = ck then a else if c = a then ck else c
      have hsw_inv : ∀ c, sw (sw c) = c := by
        intro c; dsimp [sw]
        by_cases h1 : c = ck
        · subst h1; by_cases h2 : a = ck
          · rw [if_pos rfl, if_pos h2, h2]
          · rw [if_pos rfl, if_neg h2, if_pos rfl]
        · rw [if_neg h1]
          by_cases h2 : c = a
          · subst h2; rw [if_pos rfl, if_pos rfl]
          · rw [if_neg h2, if_neg h1, if_neg h2]
      have hht_a : mu.cols.get a = mu.cols.get ck := hht ck
      have hsw_ht : ∀ c, mu.cols.get (sw c) = mu.cols.get c := by
        intro c; dsimp [sw]
        by_cases h1 : c = ck
        · subst h1; rw [if_pos rfl]; exact hht_a
        · rw [if_neg h1]
          by_cases h2 : c = a
          · subst h2; rw [if_pos rfl]; exact hht_a.symm
          · rw [if_neg h2]
      let σ' : Fin mu.cols.length → Fin mu.cols.length := fun c => sw (σ c)
      let τ' : Fin mu.cols.length → Fin mu.cols.length := fun c => τ (sw c)
      have hleft' : ∀ c, τ' (σ' c) = c := fun c => by dsimp [σ', τ']; rw [hsw_inv, hleft]
      have hright' : ∀ c, σ' (τ' c) = c := fun c => by dsimp [σ', τ']; rw [hright, hsw_inv]
      have hht' : ∀ c, mu.cols.get (σ' c) = mu.cols.get c := fun c => (hsw_ht (σ c)).trans (hht c)
      have hfix' : ∀ c : Fin mu.cols.length, k ≤ c.val → σ' c = c := by
        intro c hc
        by_cases hck : c = ck
        · subst hck; dsimp [σ', sw, a]
          by_cases ha : σ ck = ck
          · rw [if_pos ha, ha]
          · rw [if_neg ha, if_pos rfl]
        · have hgt : k + 1 ≤ c.val := by
            have : c.val ≠ k := fun h => hck (Fin.ext h)
            omega
          have hsc : σ c = c := hfix c hgt
          have hca : c ≠ a := by
            intro heq
            have h1 : σ c = σ ck := by rw [hsc, heq]
            have h2 := congrArg τ h1
            rw [hleft, hleft] at h2
            exact hck h2
          dsimp [σ', sw]; rw [hsc, if_neg hck, if_neg hca]
      let U' : Filling mu V.Carrier := fun c r =>
        if h1 : c = ck then U a (hht_a.symm ▸ h1 ▸ r)
        else if h2 : c = a then U ck (hht_a ▸ h2 ▸ r)
        else U c r
      have hU' : schurGen U' = schurGen U := (schurGen_swapCols U ck a hht_a.symm).symm
      have hstep : (fun c r => U' (σ' c) (hht' c ▸ r)) = (fun c r => U (σ c) (hht c ▸ r)) := by
        funext c r
        have hcast_val : ∀ {n1 n2 : Nat} (hh : n1 = n2) (x : Fin n1), (hh ▸ x : Fin n2).val = x.val := by
          intro n1 n2 hh x; subst hh; rfl
        have hcast_col : ∀ {x y : Fin mu.cols.length} (hh : x = y) (r0 : Fin (mu.cols.get x)),
            (hh ▸ r0 : Fin (mu.cols.get y)).val = r0.val := by
          intro x y hh r0; subst hh; rfl
        have hEq : ∀ (x y : Fin mu.cols.length) (hxy : x = y)
            (r1 : Fin (mu.cols.get x)) (r2 : Fin (mu.cols.get y)),
            r1.val = r2.val → U x r1 = U y r2 := by
          intro x y hxy r1 r2 hr; subst hxy; exact congrArg (U x) (Fin.ext hr)
        have hEqU' : ∀ (y : Fin mu.cols.length) (hy : mu.cols.get y = mu.cols.get c),
            y = σ' c → U' y (hy ▸ r) = U (σ c) (hht c ▸ r) := by
          intro y hy hys
          dsimp only [U']
          by_cases h1 : σ c = ck
          · have hya : y = a := by rw [hys]; dsimp only [σ', sw]; rw [if_pos h1]
            by_cases h2 : y = ck
            · rw [dif_pos h2]
              have h3 : a = σ c := hya.symm.trans (h2.trans h1.symm)
              exact hEq a (σ c) h3 _ _ (by simp only [hcast_val, hcast_col])
            · rw [dif_neg h2, dif_pos hya]
              exact hEq ck (σ c) h1.symm _ _ (by simp only [hcast_val, hcast_col])
          · by_cases h2 : σ c = a
            · have hyc : y = ck := by rw [hys]; dsimp only [σ', sw]; rw [if_neg h1, if_pos h2]
              rw [dif_pos hyc]
              exact hEq a (σ c) h2.symm _ _ (by simp only [hcast_val, hcast_col])
            · have hyo : y = σ c := by rw [hys]; dsimp only [σ', sw]; rw [if_neg h1, if_neg h2]
              have hn1 : y ≠ ck := by rw [hyo]; exact h1
              have hn2 : y ≠ a := by rw [hyo]; exact h2
              rw [dif_neg hn1, dif_neg hn2]
              exact hEq y (σ c) hyo _ _ (by simp only [hcast_val])
        exact hEqU' (σ' c) (hht' c) rfl
      rw [← hstep, ih (Nat.le_of_succ_le hk) σ' τ' hleft' hright' hht' hfix' U', hU']
  exact hgen mu.cols.length (Nat.le_refl _) σ τ hleft hright hht
    (fun c hc => absurd c.isLt (Nat.not_lt_of_le hc)) T

private theorem cast_schurGen {mu1 mu2 : Partition} (h : mu1 = mu2) (T : Filling mu1 V.Carrier) :
    h ▸ schurGen (R := R) (V := V) T = schurGen (Eq.rec (motive := fun m _ => Filling m V.Carrier) T h) := by
  cases h; rfl

private theorem cast_schurAdd {mu1 mu2 : Partition} (h : mu1 = mu2) (u1 u2 : SchurMod R V mu1) :
    h ▸ schurAdd u1 u2 = schurAdd (h ▸ u1) (h ▸ u2) := by cases h; rfl

private theorem cast_schurSmul {mu1 mu2 : Partition} (h : mu1 = mu2) (a : R) (u : SchurMod R V mu1) :
    h ▸ schurSmul a u = schurSmul a (h ▸ u) := by cases h; rfl

private theorem cast_schurNil {mu1 mu2 : Partition} (h : mu1 = mu2) :
    h ▸ (Quot.mk (SchurRel R V mu1) [] : SchurMod R V mu1) = Quot.mk (SchurRel R V mu2) [] := by cases h; rfl

private theorem cast_cols_get {mu1 mu2 : Partition} (h : mu1 = mu2) (c : Fin mu1.cols.length) :
    mu2.cols.get ⟨c.val, by rw [← congrArg Partition.cols h]; exact c.isLt⟩ = mu1.cols.get c := by cases h; rfl

private theorem cast_filling_app {mu1 mu2 : Partition} (h : mu1 = mu2)
    (T : Filling mu1 V.Carrier) (c : Fin mu1.cols.length)
    (r : Fin (mu2.cols.get ⟨c.val, by rw [← congrArg Partition.cols h]; exact c.isLt⟩)) :
    (Eq.rec (motive := fun m _ => Filling m V.Carrier) T h) ⟨c.val, by rw [← congrArg Partition.cols h]; exact c.isLt⟩ r =
      T c ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (cast_cols_get h c)⟩ := by cases h; rfl

private theorem schurCons_eq (mu : Partition) (p : R × Filling mu V.Carrier) (t : List (R × Filling mu V.Carrier)) :
    (Quot.mk (SchurRel R V mu) (p :: t) : SchurMod R V mu) =
      schurAdd (schurSmul p.1 (schurGen p.2)) (Quot.mk (SchurRel R V mu) t) := by
  change Quot.mk (SchurRel R V mu) (p :: t) = Quot.mk (SchurRel R V mu) ([(p.1 * 1, p.2)] ++ t)
  rw [mul_one]; rfl

private theorem schurMod_ind {mu : Partition}
    {P : SchurMod R V mu → Prop}
    (hzero : P (Quot.mk (SchurRel R V mu) []))
    (hgen : ∀ T : Filling mu V.Carrier, P (schurGen T))
    (hsmul : ∀ (a : R) (u : SchurMod R V mu), P u → P (schurSmul a u))
    (hadd : ∀ u v : SchurMod R V mu, P u → P v → P (schurAdd u v)) :
    ∀ x : SchurMod R V mu, P x := by
  intro x; induction x using Quot.ind with
  | _ l =>
    induction l with
    | nil => exact hzero
    | cons p t ih =>
      have hc : (Quot.mk (SchurRel R V mu) (p :: t) : SchurMod R V mu) =
          schurAdd (schurSmul p.1 (schurGen p.2)) (Quot.mk (SchurRel R V mu) t) := schurCons_eq mu p t
      exact hc ▸ hadd _ _ (hsmul p.1 _ (hgen p.2)) ih

private theorem cartanMul_assoc (lam1 lam2 nu : Partition)
    (h_eq : addPart (addPart lam1 lam2) nu = addPart lam1 (addPart lam2 nu))
    (x1 : SchurMod R V lam1) (x2 : SchurMod R V lam2) (x3 : SchurMod R V nu) :
    h_eq ▸ (cartanMulFun (addPart lam1 lam2) nu).toFun ((cartanMulFun lam1 lam2).toFun x1 x2) x3 =
      (cartanMulFun lam1 (addPart lam2 nu)).toFun x1 ((cartanMulFun lam2 nu).toFun x2 x3) := by
  -- Prove on generators first, then lift by Quot.ind and bilinearity
  have hgen : ∀ (T1 : Filling lam1 V.Carrier) (T2 : Filling lam2 V.Carrier) (T3 : Filling nu V.Carrier),
      h_eq ▸ schurGen (R := R) (V := V) (mergeFilling (mergeFilling T1 T2) T3) =
        schurGen (mergeFilling T1 (mergeFilling T2 T3)) := by
    intro T1 T2 T3
    let muL := addPart (addPart lam1 lam2) nu
    let muR := addPart lam1 (addPart lam2 nu)
    have hcols : muL.cols = muR.cols := congrArg Partition.cols h_eq
    -- Transport T_L := mergeFilling (mergeFilling T1 T2) T3 along h_eq to a filling of muR
    let TL : Filling muR V.Carrier := Eq.rec (motive := fun m _ => Filling m V.Carrier)
      (mergeFilling (mergeFilling T1 T2) T3) h_eq
    have hTL : (h_eq ▸ schurGen (R := R) (V := V) (mergeFilling (mergeFilling T1 T2) T3) : SchurMod R V (addPart lam1 (addPart lam2 nu))) = schurGen TL :=
      cast_schurGen h_eq _
    rw [hTL]
    -- Build height-preserving bijection σ, τ on Fin muR.cols.length mapping muR-columns to muL-columns (via hcols)
    let toL : Fin muR.cols.length → Fin muL.cols.length := fun c => ⟨c.val, by rw [hcols]; exact c.isLt⟩
    let toR : Fin muL.cols.length → Fin muR.cols.length := fun c => ⟨c.val, by rw [← hcols]; exact c.isLt⟩
    let σ : Fin muR.cols.length → Fin muR.cols.length := fun c =>
      match mergeSplit lam1.cols (addPart lam2 nu).cols c with
      | Sum.inl i1 => toR (mergeInl (addPart lam1 lam2).cols nu.cols (mergeInl lam1.cols lam2.cols i1))
      | Sum.inr j23 =>
        match mergeSplit lam2.cols nu.cols j23 with
        | Sum.inl i2 => toR (mergeInl (addPart lam1 lam2).cols nu.cols (mergeInr lam1.cols lam2.cols i2))
        | Sum.inr i3 => toR (mergeInr (addPart lam1 lam2).cols nu.cols i3)
    let τ : Fin muR.cols.length → Fin muR.cols.length := fun c =>
      match mergeSplit (addPart lam1 lam2).cols nu.cols (toL c) with
      | Sum.inl j12 =>
        match mergeSplit lam1.cols lam2.cols j12 with
        | Sum.inl i1 => mergeInl lam1.cols (addPart lam2 nu).cols i1
        | Sum.inr i2 => mergeInr lam1.cols (addPart lam2 nu).cols (mergeInl lam2.cols nu.cols i2)
      | Sum.inr i3 => mergeInr lam1.cols (addPart lam2 nu).cols (mergeInr lam2.cols nu.cols i3)
    have htoLR : ∀ c, toL (toR c) = c := fun _ => Fin.ext rfl
    have htoRL : ∀ c, toR (toL c) = c := fun _ => Fin.ext rfl
    have hleft : ∀ c, τ (σ c) = c := by
      intro c
      have hlr : ∀ x : Fin (mergeCols (mergeCols lam1.cols lam2.cols) nu.cols).length, toL (toR x) = x := htoLR
      dsimp only [σ, τ, muL, muR, addPart] at c ⊢
      cases hs1 : mergeSplit lam1.cols (mergeCols lam2.cols nu.cols) c with
      | inl i1 =>
        dsimp only []
        rw [hlr, mergeSplit_inl]; dsimp only []; rw [mergeSplit_inl]
        exact (mergeSplit_eq_inl _ _ c i1 hs1).symm
      | inr j23 =>
        dsimp only []
        cases hs2 : mergeSplit lam2.cols nu.cols j23 with
        | inl i2 =>
          dsimp only []
          rw [hlr, mergeSplit_inl]; dsimp only []; rw [mergeSplit_inr]; dsimp only []
          have hj := mergeSplit_eq_inl lam2.cols nu.cols j23 i2 hs2
          rw [← hj]
          exact (mergeSplit_eq_inr _ _ c j23 hs1).symm
        | inr i3 =>
          dsimp only []
          rw [hlr, mergeSplit_inr]; dsimp only []
          have hj := mergeSplit_eq_inr lam2.cols nu.cols j23 i3 hs2
          rw [← hj]
          exact (mergeSplit_eq_inr _ _ c j23 hs1).symm
    have hright : ∀ c, σ (τ c) = c := by
      intro c
      have hrl : ∀ x : Fin (mergeCols lam1.cols (mergeCols lam2.cols nu.cols)).length, toR (toL x) = x := htoRL
      dsimp only [σ, τ, muL, muR, addPart] at c ⊢
      cases hs1 : mergeSplit (mergeCols lam1.cols lam2.cols) nu.cols (toL c) with
      | inl j12 =>
        dsimp only []
        cases hs2 : mergeSplit lam1.cols lam2.cols j12 with
        | inl i1 =>
          dsimp only []
          rw [mergeSplit_inl]; dsimp only []
          have hj := mergeSplit_eq_inl lam1.cols lam2.cols j12 i1 hs2
          rw [← hj]
          have hc := mergeSplit_eq_inl (mergeCols lam1.cols lam2.cols) nu.cols (toL c) j12 hs1
          rw [← hc, hrl]
        | inr i2 =>
          dsimp only []
          rw [mergeSplit_inr]; dsimp only []; rw [mergeSplit_inl]; dsimp only []
          have hj := mergeSplit_eq_inr lam1.cols lam2.cols j12 i2 hs2
          rw [← hj]
          have hc := mergeSplit_eq_inl (mergeCols lam1.cols lam2.cols) nu.cols (toL c) j12 hs1
          rw [← hc, hrl]
      | inr i3 =>
        dsimp only []
        rw [mergeSplit_inr]; dsimp only []; rw [mergeSplit_inr]; dsimp only []
        have hc := mergeSplit_eq_inr (mergeCols lam1.cols lam2.cols) nu.cols (toL c) i3 hs1
        rw [← hc, hrl]
    have htoR_get : ∀ c, muR.cols.get (toR c) = muL.cols.get c := fun c => cast_cols_get h_eq c
    have hht : ∀ c, muR.cols.get (σ c) = muR.cols.get c := by
      intro c
      have hmc := mergeSplit_get lam1.cols (addPart lam2 nu).cols c
      have hrg : ∀ x : Fin (mergeCols (mergeCols lam1.cols lam2.cols) nu.cols).length,
          (mergeCols lam1.cols (mergeCols lam2.cols nu.cols)).get (toR x) =
          (mergeCols (mergeCols lam1.cols lam2.cols) nu.cols).get x := htoR_get
      dsimp only [σ, muL, muR, addPart] at c hmc ⊢
      cases hs1 : mergeSplit lam1.cols (mergeCols lam2.cols nu.cols) c with
      | inl i1 =>
        rw [hs1] at hmc; dsimp only []
        rw [hrg, mergeInl_get, mergeInl_get]; exact hmc.symm
      | inr j23 =>
        rw [hs1] at hmc; dsimp only []
        have hmc2 := mergeSplit_get lam2.cols nu.cols j23
        cases hs2 : mergeSplit lam2.cols nu.cols j23 with
        | inl i2 =>
          rw [hs2] at hmc2; dsimp only []
          rw [hrg, mergeInl_get, mergeInr_get]; exact hmc2.symm.trans hmc.symm
        | inr i3 =>
          rw [hs2] at hmc2; dsimp only []
          rw [hrg, mergeInr_get]; exact hmc2.symm.trans hmc.symm
    have hTL_get : ∀ (c : Fin muL.cols.length) (r : Fin (muR.cols.get (toR c))),
        TL (toR c) r = mergeFilling (mergeFilling T1 T2) T3 c ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (htoR_get c)⟩ :=
      fun c r => cast_filling_app h_eq _ c r
    have hperm := schurGen_permCols σ τ hleft hright hht TL
    rw [← hperm]
    congr 1; funext c r
    have hEqTL : ∀ (c1 c2 : Fin muR.cols.length) (h12 : c1 = c2)
        (r1 : Fin (muR.cols.get c1)) (r2 : Fin (muR.cols.get c2)),
        r1.val = r2.val → TL c1 r1 = TL c2 r2 := by
      intro c1 c2 h12 r1 r2 hr; subst h12; exact congrArg (TL c1) (Fin.ext hr)
    have hcast_val : ∀ {n1 n2 : Nat} (hh : n1 = n2) (x : Fin n1), (hh ▸ x : Fin n2).val = x.val := by
      intro n1 n2 hh x; subst hh; rfl
    dsimp only [mergeFilling]
    split
    · rename_i i1 hs1
      have hσ : σ c = toR (mergeInl (addPart lam1 lam2).cols nu.cols (mergeInl lam1.cols lam2.cols i1)) := by
        dsimp only [σ]; rw [hs1]
      rw [hEqTL (σ c) _ hσ _ ⟨r.val, by rw [← hσ, hht c]; exact r.isLt⟩ (hcast_val _ r)]
      rw [hTL_get (mergeInl (addPart lam1 lam2).cols nu.cols (mergeInl lam1.cols lam2.cols i1))]
      exact (mergeFilling_inl (mergeFilling T1 T2) T3 (mergeInl lam1.cols lam2.cols i1) _).trans (mergeFilling_inl T1 T2 i1 _)
    · rename_i j23 hs1
      split
      · rename_i i2 hs2
        have hσ : σ c = toR (mergeInl (addPart lam1 lam2).cols nu.cols (mergeInr lam1.cols lam2.cols i2)) := by
          dsimp only [σ]; rw [hs1]; dsimp only []; rw [hs2]
        rw [hEqTL (σ c) _ hσ _ ⟨r.val, by rw [← hσ, hht c]; exact r.isLt⟩ (hcast_val _ r)]
        rw [hTL_get (mergeInl (addPart lam1 lam2).cols nu.cols (mergeInr lam1.cols lam2.cols i2))]
        exact (mergeFilling_inl (mergeFilling T1 T2) T3 (mergeInr lam1.cols lam2.cols i2) _).trans (mergeFilling_inr T1 T2 i2 _)
      · rename_i i3 hs2
        have hσ : σ c = toR (mergeInr (addPart lam1 lam2).cols nu.cols i3) := by
          dsimp only [σ]; rw [hs1]; dsimp only []; rw [hs2]
        rw [hEqTL (σ c) _ hσ _ ⟨r.val, by rw [← hσ, hht c]; exact r.isLt⟩ (hcast_val _ r)]
        rw [hTL_get (mergeInr (addPart lam1 lam2).cols nu.cols i3)]
        rw [mergeFilling_inr]
  -- Lift from generators to arbitrary x1, x2, x3 via Quot.ind + list induction
  have hzero : ∀ (mu : Partition), Quot.mk (SchurRel R V mu) [] = schurSmul (0 : R) (Quot.mk _ []) := fun _ => rfl
  have hcons := schurCons_eq (R := R) (V := V)
  have hmul_zero_l : ∀ (a b : Partition) (y : SchurMod R V b),
      (cartanMulFun a b).toFun (Quot.mk _ []) y = Quot.mk _ [] := by
    intro a b y; induction y using Quot.ind with | _ l => rfl
  have hmul_zero_r : ∀ (a b : Partition) (x : SchurMod R V a),
      (cartanMulFun a b).toFun x (Quot.mk _ []) = Quot.mk _ [] := by
    intro a b x
    have h0 := (cartanMulFun a b).map_smul_right 0 x (Quot.mk _ [])
    rw [← hzero b] at h0
    have hsm0 : ∀ z : SchurMod R V (addPart a b), schurSmul (0 : R) z = Quot.mk _ [] := by
      intro z; induction z using Quot.ind with
      | _ l =>
        apply Quot.sound
        induction l with
        | nil => exact SchurRel.refl []
        | cons p t iht =>
          change SchurRel R V (addPart a b) ((0 * p.1, p.2) :: scaleTerms 0 t) []
          rw [zero_mul]
          exact SchurRel.trans (SchurRel.append_congr (SchurRel.term_zero p.2) iht) (SchurRel.refl [])
    rw [hsm0] at h0; exact h0
  have hcast_add := cast_schurAdd (R := R) (V := V) h_eq
  have hcast_smul := cast_schurSmul (R := R) (V := V) h_eq
  have hcast_nil := cast_schurNil (R := R) (V := V) h_eq
  have _ := hcons
  refine schurMod_ind (P := fun u1 =>
      h_eq ▸ (cartanMulFun (addPart lam1 lam2) nu).toFun ((cartanMulFun lam1 lam2).toFun u1 x2) x3 =
        (cartanMulFun lam1 (addPart lam2 nu)).toFun u1 ((cartanMulFun lam2 nu).toFun x2 x3))
    ?_ ?_ ?_ ?_ x1
  · rw [hmul_zero_l, hmul_zero_l, hmul_zero_l]; exact hcast_nil
  · intro T1
    refine schurMod_ind (P := fun u2 =>
        h_eq ▸ (cartanMulFun (addPart lam1 lam2) nu).toFun ((cartanMulFun lam1 lam2).toFun (schurGen T1) u2) x3 =
          (cartanMulFun lam1 (addPart lam2 nu)).toFun (schurGen T1) ((cartanMulFun lam2 nu).toFun u2 x3))
      ?_ ?_ ?_ ?_ x2
    · rw [hmul_zero_r, hmul_zero_l, hmul_zero_l, hmul_zero_r]; exact hcast_nil
    · intro T2
      refine schurMod_ind (P := fun u3 =>
          h_eq ▸ (cartanMulFun (addPart lam1 lam2) nu).toFun ((cartanMulFun lam1 lam2).toFun (schurGen T1) (schurGen T2)) u3 =
            (cartanMulFun lam1 (addPart lam2 nu)).toFun (schurGen T1) ((cartanMulFun lam2 nu).toFun (schurGen T2) u3))
        ?_ ?_ ?_ ?_ x3
      · rw [hmul_zero_r, hmul_zero_r, hmul_zero_r]; exact hcast_nil
      · intro T3
        have hmul_gen : ∀ (a b : Partition) (Ta : Filling a V.Carrier) (Tb : Filling b V.Carrier),
            (cartanMulFun a b).toFun (schurGen Ta) (schurGen Tb) = schurGen (mergeFilling Ta Tb) := by
          intro a b Ta Tb; dsimp [cartanMulFun, schurGen, mergeTerms]; simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, one_mul]; rfl
        rw [hmul_gen, hmul_gen, hmul_gen, hmul_gen]
        exact hgen T1 T2 T3
      · intro a u ih
        rw [(cartanMulFun (addPart lam1 lam2) nu).map_smul_right,
            (cartanMulFun lam2 nu).map_smul_right,
            (cartanMulFun lam1 (addPart lam2 nu)).map_smul_right, hcast_smul, ih]
      · intro u v ihu ihv
        rw [(cartanMulFun (addPart lam1 lam2) nu).map_add_right,
            (cartanMulFun lam2 nu).map_add_right,
            (cartanMulFun lam1 (addPart lam2 nu)).map_add_right, hcast_add, ihu, ihv]
    · intro a u ih
      rw [(cartanMulFun lam1 lam2).map_smul_right,
          (cartanMulFun (addPart lam1 lam2) nu).map_smul_left,
          (cartanMulFun lam2 nu).map_smul_left,
          (cartanMulFun lam1 (addPart lam2 nu)).map_smul_right, hcast_smul, ih]
    · intro u v ihu ihv
      rw [(cartanMulFun lam1 lam2).map_add_right,
          (cartanMulFun (addPart lam1 lam2) nu).map_add_left,
          (cartanMulFun lam2 nu).map_add_left,
          (cartanMulFun lam1 (addPart lam2 nu)).map_add_right, hcast_add, ihu, ihv]
  · intro a u ih
    rw [(cartanMulFun lam1 lam2).map_smul_left,
        (cartanMulFun (addPart lam1 lam2) nu).map_smul_left,
        (cartanMulFun lam1 (addPart lam2 nu)).map_smul_left, hcast_smul, ih]
  · intro u v ihu ihv
    rw [(cartanMulFun lam1 lam2).map_add_left,
        (cartanMulFun (addPart lam1 lam2) nu).map_add_left,
        (cartanMulFun lam1 (addPart lam2 nu)).map_add_left, hcast_add, ihu, ihv]

private theorem cartanMul_comm (lam1 lam2 : Partition)
    (h_eq : addPart lam1 lam2 = addPart lam2 lam1)
    (x1 : SchurMod R V lam1) (x2 : SchurMod R V lam2) :
    h_eq ▸ (cartanMulFun lam1 lam2).toFun x1 x2 = (cartanMulFun lam2 lam1).toFun x2 x1 := by
  have hgen : ∀ (T1 : Filling lam1 V.Carrier) (T2 : Filling lam2 V.Carrier),
      h_eq ▸ schurGen (R := R) (V := V) (mergeFilling T1 T2) = schurGen (mergeFilling T2 T1) := by
    intro T1 T2
    let muL := addPart lam1 lam2
    let muR := addPart lam2 lam1
    have hcols : muL.cols = muR.cols := congrArg Partition.cols h_eq
    let TL : Filling muR V.Carrier := Eq.rec (motive := fun m _ => Filling m V.Carrier)
      (mergeFilling T1 T2) h_eq
    have hTL : (h_eq ▸ schurGen (R := R) (V := V) (mergeFilling T1 T2) : SchurMod R V (addPart lam2 lam1)) = schurGen TL :=
      cast_schurGen h_eq _
    rw [hTL]
    let toL : Fin muR.cols.length → Fin muL.cols.length := fun c => ⟨c.val, by rw [hcols]; exact c.isLt⟩
    let toR : Fin muL.cols.length → Fin muR.cols.length := fun c => ⟨c.val, by rw [← hcols]; exact c.isLt⟩
    let σ : Fin muR.cols.length → Fin muR.cols.length := fun c =>
      match mergeSplit lam2.cols lam1.cols c with
      | Sum.inl j => toR (mergeInr lam1.cols lam2.cols j)
      | Sum.inr i => toR (mergeInl lam1.cols lam2.cols i)
    let τ : Fin muR.cols.length → Fin muR.cols.length := fun c =>
      match mergeSplit lam1.cols lam2.cols (toL c) with
      | Sum.inl i => mergeInr lam2.cols lam1.cols i
      | Sum.inr j => mergeInl lam2.cols lam1.cols j
    have htoLR : ∀ c, toL (toR c) = c := fun _ => Fin.ext rfl
    have htoRL : ∀ c, toR (toL c) = c := fun _ => Fin.ext rfl
    have hleft : ∀ c, τ (σ c) = c := by
      intro c
      have hlr : ∀ x : Fin (mergeCols lam1.cols lam2.cols).length, toL (toR x) = x := htoLR
      dsimp only [σ, τ, muL, muR, addPart] at c ⊢
      cases hs : mergeSplit lam2.cols lam1.cols c with
      | inl j => dsimp only []; rw [hlr, mergeSplit_inr]; exact (mergeSplit_eq_inl _ _ c j hs).symm
      | inr i => dsimp only []; rw [hlr, mergeSplit_inl]; exact (mergeSplit_eq_inr _ _ c i hs).symm
    have hright : ∀ c, σ (τ c) = c := by
      intro c
      have hrl : ∀ x : Fin (mergeCols lam2.cols lam1.cols).length, toR (toL x) = x := htoRL
      dsimp only [σ, τ, muL, muR, addPart] at c ⊢
      cases hs : mergeSplit lam1.cols lam2.cols (toL c) with
      | inl i =>
        dsimp only []
        rw [mergeSplit_inr]; dsimp only []
        have hc := mergeSplit_eq_inl lam1.cols lam2.cols (toL c) i hs
        rw [← hc, hrl]
      | inr j =>
        dsimp only []
        rw [mergeSplit_inl]; dsimp only []
        have hc := mergeSplit_eq_inr lam1.cols lam2.cols (toL c) j hs
        rw [← hc, hrl]
    have htoR_get : ∀ c, muR.cols.get (toR c) = muL.cols.get c := fun c => cast_cols_get h_eq c
    have hht : ∀ c, muR.cols.get (σ c) = muR.cols.get c := by
      intro c
      have hmc := mergeSplit_get lam2.cols lam1.cols c
      have hrg : ∀ x : Fin (mergeCols lam1.cols lam2.cols).length,
          (mergeCols lam2.cols lam1.cols).get (toR x) = (mergeCols lam1.cols lam2.cols).get x := htoR_get
      dsimp only [σ, muL, muR, addPart] at c hmc ⊢
      cases hs : mergeSplit lam2.cols lam1.cols c with
      | inl j => rw [hs] at hmc; dsimp only []; rw [hrg, mergeInr_get]; exact hmc.symm
      | inr i => rw [hs] at hmc; dsimp only []; rw [hrg, mergeInl_get]; exact hmc.symm
    have hTL_get : ∀ (c : Fin muL.cols.length) (r : Fin (muR.cols.get (toR c))),
        TL (toR c) r = mergeFilling T1 T2 c ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (htoR_get c)⟩ :=
      fun c r => cast_filling_app h_eq _ c r
    have hperm := schurGen_permCols σ τ hleft hright hht TL
    rw [← hperm]
    congr 1; funext c r
    have hEqTL : ∀ (c1 c2 : Fin muR.cols.length) (h12 : c1 = c2)
        (r1 : Fin (muR.cols.get c1)) (r2 : Fin (muR.cols.get c2)),
        r1.val = r2.val → TL c1 r1 = TL c2 r2 := by
      intro c1 c2 h12 r1 r2 hr; subst h12; exact congrArg (TL c1) (Fin.ext hr)
    have hcast_val : ∀ {n1 n2 : Nat} (hh : n1 = n2) (x : Fin n1), (hh ▸ x : Fin n2).val = x.val := by
      intro n1 n2 hh x; subst hh; rfl
    dsimp only [mergeFilling]
    split
    · rename_i j hs
      have hσ : σ c = toR (mergeInr lam1.cols lam2.cols j) := by dsimp only [σ]; rw [hs]
      rw [hEqTL (σ c) _ hσ _ ⟨r.val, by rw [← hσ, hht c]; exact r.isLt⟩ (hcast_val _ r)]
      rw [hTL_get (mergeInr lam1.cols lam2.cols j)]
      rw [mergeFilling_inr]
    · rename_i i hs
      have hσ : σ c = toR (mergeInl lam1.cols lam2.cols i) := by dsimp only [σ]; rw [hs]
      rw [hEqTL (σ c) _ hσ _ ⟨r.val, by rw [← hσ, hht c]; exact r.isLt⟩ (hcast_val _ r)]
      rw [hTL_get (mergeInl lam1.cols lam2.cols i)]
      rw [mergeFilling_inl]
  have hcons := schurCons_eq (R := R) (V := V)
  have hmul_zero_l : ∀ (a b : Partition) (y : SchurMod R V b),
      (cartanMulFun a b).toFun (Quot.mk _ []) y = Quot.mk _ [] := by
    intro a b y; induction y using Quot.ind with | _ l => rfl
  have hmul_zero_r : ∀ (a b : Partition) (x : SchurMod R V a),
      (cartanMulFun a b).toFun x (Quot.mk _ []) = Quot.mk _ [] := by
    intro a b x
    have h0 := (cartanMulFun a b).map_smul_right 0 x (Quot.mk _ [])
    have hsm0 : ∀ z : SchurMod R V (addPart a b), schurSmul (0 : R) z = Quot.mk _ [] := by
      intro z; induction z using Quot.ind with
      | _ l =>
        apply Quot.sound
        induction l with
        | nil => exact SchurRel.refl []
        | cons p t iht =>
          change SchurRel R V (addPart a b) ((0 * p.1, p.2) :: scaleTerms 0 t) []
          rw [zero_mul]
          exact SchurRel.trans (SchurRel.append_congr (SchurRel.term_zero p.2) iht) (SchurRel.refl [])
    rw [hsm0] at h0; exact h0
  have hcast_add := cast_schurAdd (R := R) (V := V) h_eq
  have hcast_smul := cast_schurSmul (R := R) (V := V) h_eq
  have hcast_nil := cast_schurNil (R := R) (V := V) h_eq
  have _ := hcons
  refine schurMod_ind (P := fun u1 =>
      h_eq ▸ (cartanMulFun lam1 lam2).toFun u1 x2 = (cartanMulFun lam2 lam1).toFun x2 u1)
    ?_ ?_ ?_ ?_ x1
  · rw [hmul_zero_l, hmul_zero_r]; exact hcast_nil
  · intro T1
    refine schurMod_ind (P := fun u2 =>
        h_eq ▸ (cartanMulFun lam1 lam2).toFun (schurGen T1) u2 = (cartanMulFun lam2 lam1).toFun u2 (schurGen T1))
      ?_ ?_ ?_ ?_ x2
    · rw [hmul_zero_r, hmul_zero_l]; exact hcast_nil
    · intro T2
      have hmul_gen : ∀ (a b : Partition) (Ta : Filling a V.Carrier) (Tb : Filling b V.Carrier),
          (cartanMulFun a b).toFun (schurGen Ta) (schurGen Tb) = schurGen (mergeFilling Ta Tb) := by
        intro a b Ta Tb; dsimp [cartanMulFun, schurGen, mergeTerms]; simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, one_mul]; rfl
      rw [hmul_gen, hmul_gen]
      exact hgen T1 T2
    · intro a u ih
      rw [(cartanMulFun lam1 lam2).map_smul_right,
          (cartanMulFun lam2 lam1).map_smul_left, hcast_smul, ih]
    · intro u v ihu ihv
      rw [(cartanMulFun lam1 lam2).map_add_right,
          (cartanMulFun lam2 lam1).map_add_left, hcast_add, ihu, ihv]
  · intro a u ih
    rw [(cartanMulFun lam1 lam2).map_smul_left,
        (cartanMulFun lam2 lam1).map_smul_right, hcast_smul, ih]
  · intro u v ihu ihv
    rw [(cartanMulFun lam1 lam2).map_add_left,
        (cartanMulFun lam2 lam1).map_add_right, hcast_add, ihu, ihv]

private theorem mergeCols_comm_sorted (l1 l2 : List Nat)
    (h1 : l1.Pairwise (· ≥ ·)) (h2 : l2.Pairwise (· ≥ ·)) :
    mergeCols l1 l2 = mergeCols l2 l1 := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons y ys => simp [mergeCols]
  | cons x xs ih =>
    induction l2 with
    | nil => simp [mergeCols]
    | cons y ys ihy =>
      have hxs : xs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp h1).2
      have hys : ys.Pairwise (· ≥ ·) := (List.pairwise_cons.mp h2).2
      have hx : ∀ z ∈ xs, x ≥ z := (List.pairwise_cons.mp h1).1
      have hy : ∀ z ∈ ys, y ≥ z := (List.pairwise_cons.mp h2).1
      simp only [mergeCols]
      by_cases hxy : y ≤ x
      · by_cases hyx : x ≤ y
        · have heq : x = y := Nat.le_antisymm hyx hxy
          subst heq
          rw [if_pos (Nat.le_refl _), if_pos (Nat.le_refl _)]
          congr 1
          rw [ih (x :: ys) hxs h2]
          -- Show mergeCols (x :: ys) xs = mergeCols ys (x :: xs)
          have hstep : ∀ (a : Nat) (u v : List Nat),
              (∀ z ∈ u, a ≥ z) → (∀ z ∈ v, a ≥ z) →
              u.Pairwise (· ≥ ·) → v.Pairwise (· ≥ ·) →
              mergeCols (a :: u) v = a :: mergeCols u v := by
            intro a u v _ hv _ _
            cases v with
            | nil => simp [mergeCols]; cases u <;> simp [mergeCols]
            | cons w ws =>
              simp only [mergeCols]
              rw [if_pos (hv w (List.mem_cons_self ..))]
          have hys_rec : mergeCols (x :: xs) ys = mergeCols ys (x :: xs) := ihy hys
          rw [hstep x ys xs hy hx hys hxs, ← hys_rec, hstep x xs ys hx hy hxs hys]
          exact congrArg (x :: ·) (ih ys hxs hys).symm
        · rw [if_pos hxy, if_neg hyx]
          congr 1
          exact ih (y :: ys) hxs h2
      · have hyx : x ≤ y := by omega
        rw [if_neg hxy, if_pos hyx]
        congr 1
        exact ihy hys

private theorem cartanDiff_assoc (lam1 lam2 nu : Partition)
    (x1 : SchurMod R V lam1) (x2 : SchurMod R V lam2)
    (φ : SchurDual R V (addPart (addPart lam1 lam2) nu))
    (h_eq : addPart (addPart lam1 lam2) nu = addPart lam1 (addPart lam2 nu)) :
    (cartanDiffFun lam2 nu).toFun x2 ((cartanDiffFun lam1 (addPart lam2 nu)).toFun x1 (h_eq ▸ φ) ()) () =
      (cartanDiffFun (addPart lam1 lam2) nu).toFun ((cartanMulFun lam1 lam2).toFun x1 x2) φ () := by
  apply schurDual_ext; intro T
  change (ofDualFun (addPart lam2 nu) (toDualFun (addPart lam2 nu)
      { toFun := fun y => (ofDualFun (addPart lam1 (addPart lam2 nu)) (h_eq ▸ φ)).toFun ((cartanMulFun lam1 (addPart lam2 nu)).toFun x1 y)
        map_add := fun y1 y2 => by rw [(cartanMulFun lam1 (addPart lam2 nu)).map_add_right, (ofDualFun _ _).map_add]
        map_smul := fun a y => by rw [(cartanMulFun lam1 (addPart lam2 nu)).map_smul_right, (ofDualFun _ _).map_smul] })).toFun
      ((cartanMulFun lam2 nu).toFun x2 (schurGen T)) = _
  rw [ofDual_toDual]
  have hcast : ∀ (p q : Partition) (hpq : p = q) (ψ : SchurDual R V p) (u : SchurMod R V p),
      (ofDualFun q (hpq ▸ ψ)).toFun (hpq ▸ u) = (ofDualFun p ψ).toFun u := by
    intro p q hpq ψ u; subst hpq; rfl
  change (ofDualFun (addPart lam1 (addPart lam2 nu)) (h_eq ▸ φ)).toFun
      ((cartanMulFun lam1 (addPart lam2 nu)).toFun x1 ((cartanMulFun lam2 nu).toFun x2 (schurGen T))) = _
  rw [← cartanMul_assoc lam1 lam2 nu h_eq x1 x2 (schurGen T), hcast _ _ h_eq]; rfl

private theorem cartanDiff_comm (lam1 lam2 nu : Partition)
    (x1 : SchurMod R V lam1) (x2 : SchurMod R V lam2)
    (φ : SchurDual R V (addPart lam1 (addPart lam2 nu)))
    (h_eq : addPart lam1 (addPart lam2 nu) = addPart lam2 (addPart lam1 nu)) :
    (cartanDiffFun lam2 nu).toFun x2 ((cartanDiffFun lam1 (addPart lam2 nu)).toFun x1 φ ()) () =
      (cartanDiffFun lam1 nu).toFun x1 ((cartanDiffFun lam2 (addPart lam1 nu)).toFun x2 (h_eq ▸ φ) ()) () := by
  have h12 : addPart lam1 lam2 = addPart lam2 lam1 := by
    cases lam1; cases lam2; simp only [addPart, Partition.mk.injEq]
    exact mergeCols_comm_sorted _ _ ‹_› ‹_›
  have hassoc1 : addPart (addPart lam1 lam2) nu = addPart lam1 (addPart lam2 nu) := by
    have hma : ∀ (a b c : List Nat), mergeCols (mergeCols a b) c = mergeCols a (mergeCols b c) := by
      intro a; induction a with
      | nil => intro b c; simp [mergeCols]
      | cons x xs ihx =>
        intro b; induction b with
        | nil => intro c; simp [mergeCols]
        | cons y ys ihy =>
          intro c; induction c with
          | nil =>
            have hnil : ∀ u : List Nat, mergeCols u [] = u := fun u => by cases u <;> simp [mergeCols]
            rw [hnil, hnil]
          | cons z zs ihz =>
            simp only [mergeCols]
            by_cases h1 : y ≤ x
            · rw [if_pos h1]
              by_cases h2 : z ≤ y
              · have hzx : z ≤ x := Nat.le_trans h2 h1
                rw [if_pos h2]
                simp only [mergeCols, if_pos hzx, if_pos h1]
                congr 1
                have hrec := ihx (y :: ys) (z :: zs)
                simp only [mergeCols, if_pos h2] at hrec
                exact hrec
              · rw [if_neg h2]
                by_cases h3 : z ≤ x
                · simp only [mergeCols, if_pos h3]
                  congr 1
                  have hrec := ihx (y :: ys) (z :: zs)
                  simp only [mergeCols, if_neg h2] at hrec
                  exact hrec
                · simp only [mergeCols, if_neg h3]
                  congr 1
                  have hrec := ihz
                  simp only [mergeCols, if_pos h1] at hrec
                  exact hrec
            · rw [if_neg h1]
              by_cases h2 : z ≤ y
              · rw [if_pos h2]
                simp only [mergeCols, if_pos h2, if_neg h1]
                congr 1; exact ihy (z :: zs)
              · have hnzx : ¬ z ≤ x := by omega
                rw [if_neg h2]
                simp only [mergeCols, if_neg h2, if_neg hnzx]
                congr 1
                have hrec := ihz
                simp only [mergeCols, if_neg h1] at hrec
                exact hrec
    cases lam1; cases lam2; cases nu; simp only [addPart, Partition.mk.injEq]; exact hma _ _ _
  have hassoc2 : addPart (addPart lam2 lam1) nu = addPart lam2 (addPart lam1 nu) := by
    rw [← h12]; exact hassoc1.trans h_eq
  let φ1 : SchurDual R V (addPart (addPart lam1 lam2) nu) := hassoc1.symm ▸ φ
  have hL := cartanDiff_assoc lam1 lam2 nu x1 x2 φ1 hassoc1
  have hrec_symm : ∀ {p q : Partition} (h : p = q) (ψ : SchurDual R V q), h ▸ (h.symm ▸ ψ) = ψ := by
    intro p q h ψ; subst h; rfl
  have hφ1 : hassoc1 ▸ φ1 = φ := hrec_symm hassoc1 φ
  rw [hφ1] at hL
  let φ2 : SchurDual R V (addPart (addPart lam2 lam1) nu) := hassoc2.symm ▸ (h_eq ▸ φ)
  have hR := cartanDiff_assoc lam2 lam1 nu x2 x1 φ2 hassoc2
  have hφ2 : hassoc2 ▸ φ2 = h_eq ▸ φ := hrec_symm hassoc2 (h_eq ▸ φ)
  rw [hφ2] at hR
  rw [hL, hR]
  have hcomm := cartanMul_comm lam1 lam2 h12 x1 x2
  have htr : ∀ (p q : Partition) (hpq : p = q) (u : SchurMod R V p)
      (ψ : SchurDual R V (addPart p nu)),
      (cartanDiffFun p nu).toFun u ψ () =
      (cartanDiffFun q nu).toFun (hpq ▸ u) (congrArg (fun t => addPart t nu) hpq ▸ ψ) () := by
    intro p q hpq u ψ; subst hpq; rfl
  rw [htr (addPart lam1 lam2) (addPart lam2 lam1) h12 ((cartanMulFun lam1 lam2).toFun x1 x2) φ1, hcomm]
  congr 1
  have hcast3 : ∀ {p q r s : Partition} (hpq : p = q) (hpr : p = r) (hqs : q = s) (hrs : r = s)
      (ψ : SchurDual R V r),
      hpq ▸ (hpr.symm ▸ ψ) = hqs.symm ▸ (hrs ▸ ψ) := by
    intro p q r s hpq hpr hqs hrs ψ; subst hpq; subst hpr; subst hqs; rfl
  exact hcast3 (congrArg (fun t => addPart t nu) h12) hassoc1 hassoc2 h_eq φ

private theorem cartanDiff_poly (e d : Nat) (v : Fin e → V.Carrier) (w : Fin d → V.Carrier)
    (φ : SchurDual R V (singleRow (e + d)))
    (h_eq : addPart (singleRow e) (singleRow d) = singleRow (e + d)) :
    ((cartanDiffFun (singleRow e) (singleRow d)).toFun
      (schurGen (fun c _ => v ⟨c.val, by simpa [singleRow] using c.isLt⟩))
      (h_eq.symm ▸ φ) ()).toFun
      (fun c _ => w ⟨c.val, by simpa [singleRow] using c.isLt⟩) =
      φ.toFun (fun c _ =>
        if h : c.val < e then v ⟨c.val, h⟩
        else w ⟨c.val - e, by have hc := c.isLt; simp [singleRow] at hc; omega⟩) := by
  dsimp [cartanDiffFun, toDiffFamily, toDualFun, cartanMulFun, schurGen, mergeTerms]
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, one_mul]
  change 1 * (h_eq.symm ▸ φ).toFun _ + 0 = _
  rw [one_mul, add_zero]
  have htr : ∀ (p q : Partition) (hpq : p = q) (ψ : SchurDual R V q) (T : Filling p V.Carrier),
      (hpq.symm ▸ ψ).toFun T = ψ.toFun (Eq.rec (motive := fun m _ => Filling m V.Carrier) T hpq) := by
    intro p q hpq ψ T; subst hpq; rfl
  rw [htr _ _ h_eq φ]
  congr 1; funext c r
  -- For replicate e 1 and replicate d 1, mergeSplit sends c < e to inl c and c ≥ e to inr (c - e)!
  have hms : ∀ (m k : Nat) (idx : Fin (mergeCols (List.replicate m 1) (List.replicate k 1)).length),
      match mergeSplit (List.replicate m 1) (List.replicate k 1) idx with
      | Sum.inl i => idx.val < m ∧ i.val = idx.val
      | Sum.inr j => m ≤ idx.val ∧ j.val = idx.val - m := by
    intro m; induction m with
    | zero =>
      intro k idx
      simp only [List.replicate_zero, mergeSplit]
      exact ⟨Nat.zero_le _, (Nat.sub_zero _).symm⟩
    | succ m' ih =>
      intro k idx
      cases k with
      | zero =>
        simp only [List.replicate_zero, List.replicate_succ, mergeSplit]
        have hlt : idx.val < m' + 1 := by
          have := idx.isLt; simp [mergeCols] at this; exact this
        exact ⟨hlt, trivial⟩
      | succ k' =>
        cases idx with
        | mk t ht =>
          cases t with
          | zero =>
            simp only [List.replicate_succ, mergeSplit, dif_pos (Nat.le_refl 1)]
            exact ⟨Nat.zero_lt_succ m', trivial⟩
          | succ t' =>
            have ht' : t' < (mergeCols (List.replicate m' 1) (List.replicate (k' + 1) 1)).length := by
              have hlen := mergeCols_length (List.replicate (m' + 1) 1) (List.replicate (k' + 1) 1)
              have hlen' := mergeCols_length (List.replicate m' 1) (List.replicate (k' + 1) 1)
              simp only [List.length_replicate] at hlen hlen'
              omega
            have hrec := ih (k' + 1) ⟨t', ht'⟩
            simp only [List.replicate_succ, mergeSplit, dif_pos (Nat.le_refl 1)]
            cases hs : mergeSplit (List.replicate m' 1) (List.replicate (k' + 1) 1) ⟨t', ht'⟩ with
            | inl i =>
              rw [hs] at hrec; dsimp only [List.replicate_succ] at hs ⊢; rw [hs]
              exact ⟨Nat.succ_lt_succ hrec.1, congrArg (· + 1) hrec.2⟩
            | inr j =>
              rw [hs] at hrec; dsimp only [List.replicate_succ] at hs ⊢; rw [hs]
              exact ⟨Nat.succ_le_succ hrec.1, by rw [hrec.2, Nat.succ_sub_succ]⟩
  have hcast_apply : ∀ {p q : Partition} (hpq : p = q) (T : Filling p V.Carrier)
      (c0 : Fin q.cols.length) (r0 : Fin (q.cols.get c0)),
      (Eq.rec (motive := fun m _ => Filling m V.Carrier) T hpq) c0 r0 =
        T ⟨c0.val, Nat.lt_of_lt_of_eq c0.isLt (congrArg (fun m : Partition => m.cols.length) hpq).symm⟩
          ⟨r0.val, by cases hpq; exact r0.isLt⟩ := by
    intro p q hpq T c0 r0; subst hpq; rfl
  rw [hcast_apply h_eq]
  have h_len : (singleRow (e + d)).cols.length = (mergeCols (List.replicate e 1) (List.replicate d 1)).length :=
    (congrArg (fun m : Partition => m.cols.length) h_eq).symm
  let idx : Fin (mergeCols (List.replicate e 1) (List.replicate d 1)).length :=
    ⟨c.val, Nat.lt_of_lt_of_eq c.isLt h_len⟩
  dsimp only [mergeFilling, singleRow]
  split
  · rename_i i hs
    have hspec := hms e d idx
    have heq : mergeSplit (List.replicate e 1) (List.replicate d 1) idx = Sum.inl i := hs
    rw [heq] at hspec
    rw [dif_pos hspec.1]
    exact congrArg v (Fin.ext (show (⟨i.val, _⟩ : Fin e).val = (⟨c.val, hspec.1⟩ : Fin e).val from hspec.2))
  · rename_i j hs
    have hspec := hms e d idx
    have heq : mergeSplit (List.replicate e 1) (List.replicate d 1) idx = Sum.inr j := hs
    rw [heq] at hspec
    rw [dif_neg (Nat.not_lt_of_ge hspec.1)]
    exact congrArg w (Fin.ext (show (⟨j.val, _⟩ : Fin d).val = (⟨c.val - e, _⟩ : Fin d).val from hspec.2))

private theorem cartanDiff_towber (lam : Partition) (T : Filling lam V.Carrier)
    (φ : SchurDual R V lam) (h_eq : addPart lam emptyPart = lam)
    (T0 : Filling emptyPart V.Carrier) :
    ((cartanDiffFun lam emptyPart).toFun (schurGen T) (h_eq.symm ▸ φ) ()).toFun T0 = φ.toFun T := by
  dsimp [cartanDiffFun, toDiffFamily, toDualFun, cartanMulFun, schurGen, mergeTerms]
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, one_mul]
  change 1 * (h_eq.symm ▸ φ).toFun _ + 0 = _
  rw [one_mul, add_zero]
  have htr : ∀ (p q : Partition) (hpq : p = q) (ψ : SchurDual R V q) (U : Filling p V.Carrier),
      (hpq.symm ▸ ψ).toFun U = ψ.toFun (Eq.rec (motive := fun m _ => Filling m V.Carrier) U hpq) := by
    intro p q hpq ψ U; subst hpq; rfl
  rw [htr _ _ h_eq φ]
  congr 1; funext c r
  have hcast_apply : ∀ {p q : Partition} (hpq : p = q) (U : Filling p V.Carrier)
      (c0 : Fin q.cols.length) (r0 : Fin (q.cols.get c0)),
      (Eq.rec (motive := fun m _ => Filling m V.Carrier) U hpq) c0 r0 =
        U ⟨c0.val, Nat.lt_of_lt_of_eq c0.isLt (congrArg (fun m : Partition => m.cols.length) hpq).symm⟩
          ⟨r0.val, by cases hpq; exact r0.isLt⟩ := by
    intro p q hpq U c0 r0; subst hpq; rfl
  rw [hcast_apply h_eq]
  have hsp_gen : ∀ (cs : List Nat) (idx : Fin (mergeCols cs []).length),
      mergeSplit cs [] idx = Sum.inl ⟨idx.val, by have := idx.isLt; cases cs <;> simp [mergeCols] at this ⊢; exact this⟩ := by
    intro cs idx; cases cs with
    | nil => exact Fin.elim0 ⟨idx.val, by have := idx.isLt; simp [mergeCols] at this⟩
    | cons x xs => simp only [mergeSplit]
  have hsp_empty : ∀ (idx : Fin (addPart lam emptyPart).cols.length),
      mergeSplit lam.cols emptyPart.cols idx = Sum.inl ⟨idx.val,
        Nat.lt_of_lt_of_eq idx.isLt (congrArg (fun m : Partition => m.cols.length) h_eq)⟩ :=
    fun idx => hsp_gen lam.cols idx
  dsimp only [mergeFilling]
  split
  · rename_i i hi
    rw [hsp_empty] at hi; cases hi; rfl
  · rename_i j hj
    rw [hsp_empty] at hj; cases hj

end CartanProduct

/-! ### Part 5: Explicit Two-Component Pieri Differentiation on `hook21 = (2, 1)` -/
section PieriHook21

variable {R : Type} [CommRing R] {V : RMod R}

private def hook21Filling (v1 v2 v3 : V.Carrier) : Filling hook21 V.Carrier :=
  fun c r => if c.val = 0 then (if r.val = 0 then v1 else v2) else v3

/-- Cartan Pieri component `(1) × (1,1) → (2,1)`: places `v` in column `1` and `(w1, w2)` in column `0`. -/
private def pieriMulTrue : SchurMulMap R V (singleRow 1) (singleCol 2) hook21 :=
  have h_eq : addPart (singleRow 1) (singleCol 2) = hook21 := by
    have hmk : ∀ (p q : Partition), p.cols = q.cols → p = q := by
      intro p q h; cases p; cases q; simp only [Partition.mk.injEq]; exact h
    exact hmk _ _ (by simp [addPart, singleRow, singleCol, hook21, mergeCols])
  h_eq ▸ cartanMulFun (singleRow 1) (singleCol 2)

/-- Non-Cartan Pieri component `(1) × (2) → (2,1)`:
`v ⊗ (w1 w2) ↦ [v, w1; w2] + [v, w2; w1]`. -/
private def pieriFalseTerm (T1 : Filling (singleRow 1) V.Carrier) (T2 : Filling (singleRow 2) V.Carrier) :
    List (R × Filling hook21 V.Carrier) :=
  let v := T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
  let w1 := T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩
  let w2 := T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩
  [(1, hook21Filling v w1 w2), (1, hook21Filling v w2 w1)]

private def pieriFalseTerms (l1 : List (R × Filling (singleRow 1) V.Carrier))
    (l2 : List (R × Filling (singleRow 2) V.Carrier)) :
    List (R × Filling hook21 V.Carrier) :=
  l1.flatMap (fun p1 => l2.flatMap (fun p2 => scaleTerms (p1.1 * p2.1) (pieriFalseTerm p1.2 p2.2)))

private theorem hook21Filling_update_00 (v1 v2 v3 w : V.Carrier) :
    hook21Filling w v2 v3 = updateBox (hook21Filling v1 v2 v3) ⟨0, by decide⟩ ⟨0, by decide⟩ w := by
  funext c r; dsimp [hook21Filling, updateBox]
  by_cases hc : c = ⟨0, by decide⟩
  · subst hc; simp only [↓reduceDIte, ↓reduceIte]
    by_cases hr : r = ⟨0, by decide⟩
    · subst hr; simp only [↓reduceIte]
    · have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
      rw [if_neg hr, if_neg hr0, if_neg hr0]
  · have hc0 : c.val ≠ 0 := fun h => hc (Fin.ext h)
    rw [dif_neg hc, if_neg hc0, if_neg hc0]

private theorem hook21Filling_update_01 (v1 v2 v3 w : V.Carrier) :
    hook21Filling v1 w v3 = updateBox (hook21Filling v1 v2 v3) ⟨0, by decide⟩ ⟨1, by decide⟩ w := by
  funext c r; dsimp [hook21Filling, updateBox]
  by_cases hc : c = ⟨0, by decide⟩
  · subst hc; simp only [↓reduceDIte, ↓reduceIte]
    by_cases hr : r = ⟨1, by decide⟩
    · subst hr; simp only [↓reduceIte]; rfl
    · have hr0 : r.val = 0 := by
        have hlt : r.val < 2 := r.isLt
        have : r.val ≠ 1 := fun h => hr (Fin.ext h); omega
      rw [if_neg hr, if_pos hr0, if_pos hr0]
  · have hc0 : c.val ≠ 0 := fun h => hc (Fin.ext h)
    rw [dif_neg hc, if_neg hc0, if_neg hc0]

private theorem hook21Filling_update_10 (v1 v2 v3 w : V.Carrier) :
    hook21Filling v1 v2 w = updateBox (hook21Filling v1 v2 v3) ⟨1, by decide⟩ ⟨0, by decide⟩ w := by
  funext c r; dsimp [hook21Filling, updateBox]
  by_cases hc : c = ⟨1, by decide⟩
  · subst hc; simp only [↓reduceDIte]
    have hr : r = ⟨0, by decide⟩ := Fin.ext (by have hlt : r.val < 1 := (by simpa [hook21] using r.isLt); dsimp only []; omega)
    rw [if_pos hr]; rfl
  · have hc0 : c.val = 0 := by
      have hlt : c.val < 2 := c.isLt
      have : c.val ≠ 1 := fun h => hc (Fin.ext h); omega
    rw [dif_neg hc, if_pos hc0, if_pos hc0]

private theorem pieriFalse_rel_right (T1 : Filling (singleRow 1) V.Carrier)
    {l2 l2' : List (R × Filling (singleRow 2) V.Carrier)}
    (h : SchurRel R V (singleRow 2) l2 l2') :
    SchurRel R V hook21
      (l2.flatMap (fun p2 => scaleTerms p2.1 (pieriFalseTerm T1 p2.2)))
      (l2'.flatMap (fun p2 => scaleTerms p2.1 (pieriFalseTerm T1 p2.2))) := by
  induction h with
  | refl _ => exact SchurRel.refl _
  | symm _ ih => exact SchurRel.symm ih
  | trans _ _ ih1 ih2 => exact SchurRel.trans ih1 ih2
  | append_congr _ _ ih1 ih2 =>
    rw [List.flatMap_append, List.flatMap_append]
    exact SchurRel.append_congr ih1 ih2
  | append_comm _ _ =>
    rw [List.flatMap_append, List.flatMap_append]
    exact SchurRel.append_comm _ _
  | term_zero T2 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, scaleTerms, pieriFalseTerm, List.map_cons, List.map_nil, zero_mul]
    exact SchurRel.trans (SchurRel.append_congr (SchurRel.term_zero _) (SchurRel.term_zero _)) (SchurRel.refl [])
  | term_add a b T2 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, scaleTerms, pieriFalseTerm, List.map_cons, List.map_nil, mul_one]
    have h1 := SchurRel.term_add (R := R) (V := V) (mu := hook21) a b
      (hook21Filling (T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
        (T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩) (T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩))
    have h2 := SchurRel.term_add (R := R) (V := V) (mu := hook21) a b
      (hook21Filling (T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
        (T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩) (T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩))
    have hstep := SchurRel.append_congr h1 h2
    -- Reorder [(a, A), (b, A), (a, B), (b, B)] ~ [(a, A), (a, B), (b, A), (b, B)]
    have hmid : SchurRel R V hook21
        ([(a, hook21Filling (T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
            (T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩) (T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩))] ++
          ([(b, hook21Filling (T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
            (T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩) (T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩))] ++
           [(a, hook21Filling (T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
            (T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩) (T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩))]) ++
          [(b, hook21Filling (T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
            (T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩) (T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩))])
        ([(a, hook21Filling (T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
            (T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩) (T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩))] ++
          ([(a, hook21Filling (T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
            (T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩) (T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩))] ++
           [(b, hook21Filling (T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
            (T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩) (T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩))]) ++
          [(b, hook21Filling (T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
            (T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩) (T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩))]) :=
      SchurRel.append_congr
        (SchurRel.append_congr (SchurRel.refl _) (SchurRel.append_comm _ _))
        (SchurRel.refl _)
    exact SchurRel.trans hstep hmid
  | scale_congr a _ ih =>
    have hsc : ∀ u : List (R × Filling (singleRow 2) V.Carrier),
        (scaleTerms a u).flatMap (fun p2 => scaleTerms p2.1 (pieriFalseTerm T1 p2.2)) =
        scaleTerms a (u.flatMap (fun p2 => scaleTerms p2.1 (pieriFalseTerm T1 p2.2))) := by
      intro u; induction u with
      | nil => rfl
      | cons p t iht =>
        simp only [scaleTerms, List.map_cons, List.flatMap_cons, List.map_append]
        congr 1
        dsimp [pieriFalseTerm]; simp [mul_assoc]
    rw [hsc, hsc]; exact SchurRel.scale_congr a ih
  | multi_add T2 c r v1 v2 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, scaleTerms, pieriFalseTerm, List.map_cons, List.map_nil, one_mul]
    have hc : c.val = 0 ∨ c.val = 1 := by have hlt : c.val < 2 := c.isLt; omega
    rcases hc with hc0 | hc1
    · have hcEq : c = ⟨0, by decide⟩ := Fin.ext hc0
      subst hcEq
      have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have hlt : r.val < 1 := r.isLt; omega)
      subst hrEq
      have hu0 : ∀ w : V.Carrier, updateBox T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩ w ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩ = w := fun _ => rfl
      have hu1 : ∀ w : V.Carrier, updateBox T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩ w ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩ =
          T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩ := fun _ => rfl
      rw [hu0, hu0, hu0, hu1, hu1, hu1]
      let v := T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
      let w2 := T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩
      have h1 : SchurRel R V hook21 [(1, hook21Filling v (V.add v1 v2) w2)]
          [(1, hook21Filling v v1 w2), (1, hook21Filling v v2 w2)] := by
        rw [hook21Filling_update_01 v V.zero w2 (V.add v1 v2),
            hook21Filling_update_01 v V.zero w2 v1, hook21Filling_update_01 v V.zero w2 v2]
        exact SchurRel.multi_add _ _ _ _ _
      have h2 : SchurRel R V hook21 [(1, hook21Filling v w2 (V.add v1 v2))]
          [(1, hook21Filling v w2 v1), (1, hook21Filling v w2 v2)] := by
        rw [hook21Filling_update_10 v w2 V.zero (V.add v1 v2),
            hook21Filling_update_10 v w2 V.zero v1, hook21Filling_update_10 v w2 V.zero v2]
        exact SchurRel.multi_add _ _ _ _ _
      have hstep := SchurRel.append_congr h1 h2
      have hmid : SchurRel R V hook21
          ([(1, hook21Filling v v1 w2)] ++ ([(1, hook21Filling v v2 w2)] ++ [(1, hook21Filling v w2 v1)]) ++ [(1, hook21Filling v w2 v2)])
          ([(1, hook21Filling v v1 w2)] ++ ([(1, hook21Filling v w2 v1)] ++ [(1, hook21Filling v v2 w2)]) ++ [(1, hook21Filling v w2 v2)]) :=
        SchurRel.append_congr (SchurRel.append_congr (SchurRel.refl _) (SchurRel.append_comm _ _)) (SchurRel.refl _)
      exact SchurRel.trans hstep hmid
    · have hcEq : c = ⟨1, by decide⟩ := Fin.ext hc1
      subst hcEq
      have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have hlt : r.val < 1 := (by simpa [singleRow] using r.isLt); dsimp only []; omega)
      subst hrEq
      have hu0 : ∀ w : V.Carrier, updateBox T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩ w ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩ =
          T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩ := fun _ => rfl
      have hu1 : ∀ w : V.Carrier, updateBox T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩ w ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩ = w := fun _ => rfl
      rw [hu0, hu0, hu0, hu1, hu1, hu1]
      let v := T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
      let w1 := T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩
      have h1 : SchurRel R V hook21 [(1, hook21Filling v w1 (V.add v1 v2))]
          [(1, hook21Filling v w1 v1), (1, hook21Filling v w1 v2)] := by
        rw [hook21Filling_update_10 v w1 V.zero (V.add v1 v2),
            hook21Filling_update_10 v w1 V.zero v1, hook21Filling_update_10 v w1 V.zero v2]
        exact SchurRel.multi_add _ _ _ _ _
      have h2 : SchurRel R V hook21 [(1, hook21Filling v (V.add v1 v2) w1)]
          [(1, hook21Filling v v1 w1), (1, hook21Filling v v2 w1)] := by
        rw [hook21Filling_update_01 v V.zero w1 (V.add v1 v2),
            hook21Filling_update_01 v V.zero w1 v1, hook21Filling_update_01 v V.zero w1 v2]
        exact SchurRel.multi_add _ _ _ _ _
      have hstep := SchurRel.append_congr h1 h2
      have hmid : SchurRel R V hook21
          ([(1, hook21Filling v w1 v1)] ++ ([(1, hook21Filling v w1 v2)] ++ [(1, hook21Filling v v1 w1)]) ++ [(1, hook21Filling v v2 w1)])
          ([(1, hook21Filling v w1 v1)] ++ ([(1, hook21Filling v v1 w1)] ++ [(1, hook21Filling v w1 v2)]) ++ [(1, hook21Filling v v2 w1)]) :=
        SchurRel.append_congr (SchurRel.append_congr (SchurRel.refl _) (SchurRel.append_comm _ _)) (SchurRel.refl _)
      exact SchurRel.trans hstep hmid
  | multi_smul T2 c r a v =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, scaleTerms, pieriFalseTerm, List.map_cons, List.map_nil, one_mul]
    have hc : c.val = 0 ∨ c.val = 1 := by have hlt : c.val < 2 := c.isLt; omega
    rcases hc with hc0 | hc1
    · have hcEq : c = ⟨0, by decide⟩ := Fin.ext hc0
      subst hcEq
      have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have hlt : r.val < 1 := r.isLt; omega)
      subst hrEq
      have hu0 : ∀ w : V.Carrier, updateBox T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩ w ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩ = w := fun _ => rfl
      have hu1 : ∀ w : V.Carrier, updateBox T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩ w ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩ =
          T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩ := fun _ => rfl
      rw [hu0, hu0, hu1, hu1]
      let v0 := T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
      let w2 := T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩
      have h1 : SchurRel R V hook21 [(1, hook21Filling v0 (V.smul a v) w2)] [(a, hook21Filling v0 v w2)] := by
        rw [hook21Filling_update_01 v0 V.zero w2 (V.smul a v), hook21Filling_update_01 v0 V.zero w2 v]
        exact SchurRel.multi_smul _ _ _ _ _
      have h2 : SchurRel R V hook21 [(1, hook21Filling v0 w2 (V.smul a v))] [(a, hook21Filling v0 w2 v)] := by
        rw [hook21Filling_update_10 v0 w2 V.zero (V.smul a v), hook21Filling_update_10 v0 w2 V.zero v]
        exact SchurRel.multi_smul _ _ _ _ _
      simp only [mul_one]; exact SchurRel.append_congr h1 h2
    · have hcEq : c = ⟨1, by decide⟩ := Fin.ext hc1
      subst hcEq
      have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have hlt : r.val < 1 := (by simpa [singleRow] using r.isLt); dsimp only []; omega)
      subst hrEq
      have hu0 : ∀ w : V.Carrier, updateBox T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩ w ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩ =
          T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩ := fun _ => rfl
      have hu1 : ∀ w : V.Carrier, updateBox T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩ w ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩ = w := fun _ => rfl
      rw [hu0, hu0, hu1, hu1]
      let v0 := T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
      let w1 := T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩
      have h1 : SchurRel R V hook21 [(1, hook21Filling v0 w1 (V.smul a v))] [(a, hook21Filling v0 w1 v)] := by
        rw [hook21Filling_update_10 v0 w1 V.zero (V.smul a v), hook21Filling_update_10 v0 w1 V.zero v]
        exact SchurRel.multi_smul _ _ _ _ _
      have h2 : SchurRel R V hook21 [(1, hook21Filling v0 (V.smul a v) w1)] [(a, hook21Filling v0 v w1)] := by
        rw [hook21Filling_update_01 v0 V.zero w1 (V.smul a v), hook21Filling_update_01 v0 V.zero w1 v]
        exact SchurRel.multi_smul _ _ _ _ _
      simp only [mul_one]; exact SchurRel.append_congr h1 h2
  | col_alt _ c r1 r2 hne _ =>
    exfalso; exact hne (singleRow_row_eq r1 r2)
  | exchange T2 c1 c2 hlt A hA =>
    have hc1 : c1 = ⟨0, by decide⟩ := Fin.ext (by have h2 : c2.val < 2 := (by simpa [singleRow] using c2.isLt); dsimp only []; omega)
    have hc2 : c2 = ⟨1, by decide⟩ := Fin.ext (by have h2 : c2.val < 2 := (by simpa [singleRow] using c2.isLt); dsimp only []; omega)
    subst hc1; subst hc2
    cases A with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_nil, subsetsOfSize, List.map_cons, List.map_nil, scaleTerms, pieriFalseTerm, exchangeFilling, one_mul, ↓reduceDIte]
      exact SchurRel.refl _
    | cons a rest =>
      cases rest with
      | nil =>
        have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have hlt : a.val < 1 := (by simpa [singleRow] using a.isLt); dsimp only []; omega)
        subst ha
        have hsub1 : subsetsOfSize ((singleRow 2).cols.get ⟨0, by decide⟩) 1 = [[⟨0, Nat.zero_lt_one⟩]] := rfl
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton, hsub1,
          List.map_cons, List.map_nil, scaleTerms, pieriFalseTerm, exchangeFilling, one_mul]
        exact SchurRel.append_comm
          [(1, hook21Filling (T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
            (T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩) (T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩))]
          [(1, hook21Filling (T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
            (T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩) (T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩))]
      | cons b rest' =>
        exfalso
        have hab : a < b := (List.pairwise_cons.mp hA).1 b (List.mem_cons_self ..)
        have ha : a.val < 1 := a.isLt; have hb : b.val < 1 := b.isLt; exact Nat.not_lt_of_le (by omega) hab

private theorem pieriFalse_rel_left
    {l1 l1' : List (R × Filling (singleRow 1) V.Carrier)}
    (h : SchurRel R V (singleRow 1) l1 l1')
    (T2 : Filling (singleRow 2) V.Carrier) :
    SchurRel R V hook21
      (l1.flatMap (fun p1 => scaleTerms p1.1 (pieriFalseTerm p1.2 T2)))
      (l1'.flatMap (fun p1 => scaleTerms p1.1 (pieriFalseTerm p1.2 T2))) := by
  induction h with
  | refl _ => exact SchurRel.refl _
  | symm _ ih => exact SchurRel.symm ih
  | trans _ _ ih1 ih2 => exact SchurRel.trans ih1 ih2
  | append_congr _ _ ih1 ih2 =>
    rw [List.flatMap_append, List.flatMap_append]
    exact SchurRel.append_congr ih1 ih2
  | append_comm _ _ =>
    rw [List.flatMap_append, List.flatMap_append]
    exact SchurRel.append_comm _ _
  | term_zero T1 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, scaleTerms, pieriFalseTerm, List.map_cons, List.map_nil, zero_mul]
    exact SchurRel.trans (SchurRel.append_congr (SchurRel.term_zero _) (SchurRel.term_zero _)) (SchurRel.refl [])
  | term_add a b T1 =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, scaleTerms, pieriFalseTerm, List.map_cons, List.map_nil, mul_one]
    let v := T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
    let w1 := T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩
    let w2 := T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩
    have hstep := SchurRel.append_congr
      (SchurRel.term_add (R := R) (V := V) (mu := hook21) a b (hook21Filling v w1 w2))
      (SchurRel.term_add (R := R) (V := V) (mu := hook21) a b (hook21Filling v w2 w1))
    have hmid : SchurRel R V hook21
        ([(a, hook21Filling v w1 w2)] ++ ([(b, hook21Filling v w1 w2)] ++ [(a, hook21Filling v w2 w1)]) ++ [(b, hook21Filling v w2 w1)])
        ([(a, hook21Filling v w1 w2)] ++ ([(a, hook21Filling v w2 w1)] ++ [(b, hook21Filling v w1 w2)]) ++ [(b, hook21Filling v w2 w1)]) :=
      SchurRel.append_congr (SchurRel.append_congr (SchurRel.refl _) (SchurRel.append_comm _ _)) (SchurRel.refl _)
    exact SchurRel.trans hstep hmid
  | scale_congr a _ ih =>
    have hsc : ∀ u : List (R × Filling (singleRow 1) V.Carrier),
        (scaleTerms a u).flatMap (fun p1 => scaleTerms p1.1 (pieriFalseTerm p1.2 T2)) =
        scaleTerms a (u.flatMap (fun p1 => scaleTerms p1.1 (pieriFalseTerm p1.2 T2))) := by
      intro u; induction u with
      | nil => rfl
      | cons p t iht =>
        simp only [scaleTerms, List.map_cons, List.flatMap_cons, List.map_append]
        congr 1; dsimp [pieriFalseTerm]; simp [mul_assoc]
    rw [hsc, hsc]; exact SchurRel.scale_congr a ih
  | multi_add T1 c r v1 v2 =>
    have hc : c = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have hlt : c.val < 1 := (by simpa [singleRow] using c.isLt); dsimp only []; omega)
    subst hc
    have hr : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have hlt : r.val < 1 := (by simpa [singleRow] using r.isLt); dsimp only []; omega)
    subst hr
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, scaleTerms, pieriFalseTerm, List.map_cons, List.map_nil, one_mul]
    have hu : ∀ w : V.Carrier, updateBox T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ w ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ = w := fun _ => rfl
    rw [hu, hu, hu]
    let w1 := T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩
    let w2 := T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩
    have h1 : SchurRel R V hook21 [(1, hook21Filling (V.add v1 v2) w1 w2)]
        [(1, hook21Filling v1 w1 w2), (1, hook21Filling v2 w1 w2)] := by
      rw [hook21Filling_update_00 V.zero w1 w2 (V.add v1 v2),
          hook21Filling_update_00 V.zero w1 w2 v1, hook21Filling_update_00 V.zero w1 w2 v2]
      exact SchurRel.multi_add _ _ _ _ _
    have h2 : SchurRel R V hook21 [(1, hook21Filling (V.add v1 v2) w2 w1)]
        [(1, hook21Filling v1 w2 w1), (1, hook21Filling v2 w2 w1)] := by
      rw [hook21Filling_update_00 V.zero w2 w1 (V.add v1 v2),
          hook21Filling_update_00 V.zero w2 w1 v1, hook21Filling_update_00 V.zero w2 w1 v2]
      exact SchurRel.multi_add _ _ _ _ _
    have hstep := SchurRel.append_congr h1 h2
    have hmid : SchurRel R V hook21
        ([(1, hook21Filling v1 w1 w2)] ++ ([(1, hook21Filling v2 w1 w2)] ++ [(1, hook21Filling v1 w2 w1)]) ++ [(1, hook21Filling v2 w2 w1)])
        ([(1, hook21Filling v1 w1 w2)] ++ ([(1, hook21Filling v1 w2 w1)] ++ [(1, hook21Filling v2 w1 w2)]) ++ [(1, hook21Filling v2 w2 w1)]) :=
      SchurRel.append_congr (SchurRel.append_congr (SchurRel.refl _) (SchurRel.append_comm _ _)) (SchurRel.refl _)
    exact SchurRel.trans hstep hmid
  | multi_smul T1 c r a v =>
    have hc : c = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have hlt : c.val < 1 := (by simpa [singleRow] using c.isLt); dsimp only []; omega)
    subst hc
    have hr : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have hlt : r.val < 1 := (by simpa [singleRow] using r.isLt); dsimp only []; omega)
    subst hr
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, scaleTerms, pieriFalseTerm, List.map_cons, List.map_nil, one_mul]
    have hu : ∀ w : V.Carrier, updateBox T1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ w ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ = w := fun _ => rfl
    rw [hu, hu]
    let w1 := T2 ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩
    let w2 := T2 ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩
    have h1 : SchurRel R V hook21 [(1, hook21Filling (V.smul a v) w1 w2)] [(a, hook21Filling v w1 w2)] := by
      rw [hook21Filling_update_00 V.zero w1 w2 (V.smul a v), hook21Filling_update_00 V.zero w1 w2 v]
      exact SchurRel.multi_smul _ _ _ _ _
    have h2 : SchurRel R V hook21 [(1, hook21Filling (V.smul a v) w2 w1)] [(a, hook21Filling v w2 w1)] := by
      rw [hook21Filling_update_00 V.zero w2 w1 (V.smul a v), hook21Filling_update_00 V.zero w2 w1 v]
      exact SchurRel.multi_smul _ _ _ _ _
    simp only [mul_one]; exact SchurRel.append_congr h1 h2
  | col_alt _ _ r1 r2 hne _ =>
    exfalso; exact hne (singleRow_row_eq r1 r2)
  | exchange _ c1 c2 hlt _ _ =>
    exfalso; have h2 : c2.val < 1 := c2.isLt; omega

private theorem pieriFalseTerms_swap
    (l1 : List (R × Filling (singleRow 1) V.Carrier))
    (l2 : List (R × Filling (singleRow 2) V.Carrier)) :
    SchurRel R V hook21 (pieriFalseTerms l1 l2)
      (l2.flatMap (fun p2 => scaleTerms p2.1 (l1.flatMap (fun p1 => scaleTerms p1.1 (pieriFalseTerm p1.2 p2.2))))) := by
  induction l2 with
  | nil =>
    have hnil : ∀ u : List (R × Filling (singleRow 1) V.Carrier), pieriFalseTerms u [] = [] := by
      intro u; induction u with | nil => rfl | cons _ t _ => simp [pieriFalseTerms]
    rw [hnil]; exact SchurRel.refl []
  | cons p2 t2 ih =>
    simp only [List.flatMap_cons]
    have hsplit : ∀ u : List (R × Filling (singleRow 1) V.Carrier),
        SchurRel R V hook21 (pieriFalseTerms u (p2 :: t2))
          (scaleTerms p2.1 (u.flatMap (fun p1 => scaleTerms p1.1 (pieriFalseTerm p1.2 p2.2))) ++
            pieriFalseTerms u t2) := by
      intro u; induction u with
      | nil => exact SchurRel.refl []
      | cons p1 t1 ihu =>
        change SchurRel R V hook21
          ((scaleTerms (p1.1 * p2.1) (pieriFalseTerm p1.2 p2.2) ++
            t2.flatMap (fun q => scaleTerms (p1.1 * q.1) (pieriFalseTerm p1.2 q.2))) ++
            pieriFalseTerms t1 (p2 :: t2))
          (scaleTerms p2.1 (scaleTerms p1.1 (pieriFalseTerm p1.2 p2.2) ++
            t1.flatMap (fun q => scaleTerms q.1 (pieriFalseTerm q.2 p2.2))) ++
            (t2.flatMap (fun q => scaleTerms (p1.1 * q.1) (pieriFalseTerm p1.2 q.2)) ++
              pieriFalseTerms t1 t2))
        have hsc : scaleTerms (p1.1 * p2.1) (pieriFalseTerm p1.2 p2.2) =
            scaleTerms p2.1 (scaleTerms p1.1 (pieriFalseTerm p1.2 p2.2)) := by
          dsimp [scaleTerms, pieriFalseTerm]; simp [mul_comm]
        have hsc_app : scaleTerms p2.1 (scaleTerms p1.1 (pieriFalseTerm p1.2 p2.2) ++
            t1.flatMap (fun q => scaleTerms q.1 (pieriFalseTerm q.2 p2.2))) =
            scaleTerms p2.1 (scaleTerms p1.1 (pieriFalseTerm p1.2 p2.2)) ++
            scaleTerms p2.1 (t1.flatMap (fun q => scaleTerms q.1 (pieriFalseTerm q.2 p2.2))) :=
          List.map_append ..
        rw [hsc, hsc_app]
        have hstep1 := SchurRel.append_congr (SchurRel.refl (scaleTerms p2.1 (scaleTerms p1.1 (pieriFalseTerm p1.2 p2.2))))
          (SchurRel.append_congr (SchurRel.refl (t2.flatMap (fun q => scaleTerms (p1.1 * q.1) (pieriFalseTerm p1.2 q.2)))) ihu)
        have hcomm : SchurRel R V hook21
            (t2.flatMap (fun q => scaleTerms (p1.1 * q.1) (pieriFalseTerm p1.2 q.2)) ++
              (scaleTerms p2.1 (t1.flatMap (fun q => scaleTerms q.1 (pieriFalseTerm q.2 p2.2))) ++ pieriFalseTerms t1 t2))
            (scaleTerms p2.1 (t1.flatMap (fun q => scaleTerms q.1 (pieriFalseTerm q.2 p2.2))) ++
              (t2.flatMap (fun q => scaleTerms (p1.1 * q.1) (pieriFalseTerm p1.2 q.2)) ++ pieriFalseTerms t1 t2)) := by
          rw [← List.append_assoc, ← List.append_assoc]
          exact SchurRel.append_congr (SchurRel.append_comm _ _) (SchurRel.refl _)
        have hstep2 := SchurRel.trans hstep1 (SchurRel.append_congr (SchurRel.refl _) hcomm)
        simpa [List.append_assoc] using hstep2
    exact SchurRel.trans (hsplit l1) (SchurRel.append_congr (SchurRel.refl _) ih)

private def pieriMulFalse : SchurMulMap R V (singleRow 1) (singleRow 2) hook21 where
  toFun := fun x y =>
    Quot.lift (fun l1 => Quot.lift (fun l2 => Quot.mk _ (pieriFalseTerms l1 l2))
      (fun _ _ h => Quot.sound (by
        induction l1 with
        | nil => exact SchurRel.refl []
        | cons p1 t1 ih =>
          simp only [pieriFalseTerms, List.flatMap_cons]
          have hsc : ∀ u : List (R × Filling (singleRow 2) V.Carrier),
              u.flatMap (fun p2 => scaleTerms (p1.1 * p2.1) (pieriFalseTerm p1.2 p2.2)) =
              scaleTerms p1.1 (u.flatMap (fun p2 => scaleTerms p2.1 (pieriFalseTerm p1.2 p2.2))) := by
            intro u; induction u with
            | nil => rfl
            | cons p2 t2 iht =>
              simp only [List.flatMap_cons, scaleTerms, List.map_append]
              congr 1; dsimp [pieriFalseTerm]; simp [mul_assoc]
          rw [hsc, hsc]
          exact SchurRel.append_congr (SchurRel.scale_congr p1.1 (pieriFalse_rel_right p1.2 h)) ih)) y)
      (fun _ _ h => by
        induction y using Quot.ind with
        | _ l2 =>
          apply Quot.sound
          refine SchurRel.trans (pieriFalseTerms_swap _ l2)
            (SchurRel.trans ?_ (SchurRel.symm (pieriFalseTerms_swap _ l2)))
          induction l2 with
          | nil => exact SchurRel.refl []
          | cons p2 t2 ih =>
            dsimp [List.flatMap]
            exact SchurRel.append_congr (SchurRel.scale_congr p2.1 (pieriFalse_rel_left h p2.2)) ih)
      x
  map_add_left := fun x1 x2 y => by
    induction x1 using Quot.ind with
    | _ l1 =>
      induction x2 using Quot.ind with
      | _ l1' =>
        induction y using Quot.ind with
        | _ l2 => dsimp [schurAdd, pieriFalseTerms]; rw [List.flatMap_append]
  map_smul_left := fun a x y => by
    induction x using Quot.ind with
    | _ l1 =>
      induction y using Quot.ind with
      | _ l2 =>
        dsimp [schurSmul, pieriFalseTerms, scaleTerms]
        congr 1
        have hrow : ∀ p1 : R × Filling (singleRow 1) V.Carrier,
            l2.flatMap (fun p2 => (pieriFalseTerm p1.2 p2.2).map (fun p => (a * p1.1 * p2.1 * p.1, p.2))) =
            (l2.flatMap (fun p2 => (pieriFalseTerm p1.2 p2.2).map (fun p => (p1.1 * p2.1 * p.1, p.2)))).map
              (fun p => (a * p.1, p.2)) := by
          intro p1; induction l2 with
          | nil => rfl
          | cons p2 t2 ih2 =>
            simp only [List.flatMap_cons, List.map_append]; rw [ih2]
            congr 1; dsimp [pieriFalseTerm]; simp [mul_assoc]
        induction l1 with
        | nil => rfl
        | cons p1 t1 ih =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append]; rw [hrow p1, ih]
  map_add_right := fun x y1 y2 => by
    induction x using Quot.ind with
    | _ l1 =>
      induction y1 using Quot.ind with
      | _ l2 =>
        induction y2 using Quot.ind with
        | _ l2' =>
          dsimp [schurAdd]
          apply Quot.sound
          refine SchurRel.trans (pieriFalseTerms_swap l1 (l2 ++ l2')) ?_
          rw [List.flatMap_append]
          exact SchurRel.append_congr
            (SchurRel.symm (pieriFalseTerms_swap l1 l2))
            (SchurRel.symm (pieriFalseTerms_swap l1 l2'))
  map_smul_right := fun a x y => by
    induction x using Quot.ind with
    | _ l1 =>
      induction y using Quot.ind with
      | _ l2 =>
        dsimp [schurSmul, pieriFalseTerms, scaleTerms]
        congr 1
        have hrow : ∀ p1 : R × Filling (singleRow 1) V.Carrier,
            (l2.map (fun p => (a * p.1, p.2))).flatMap
              (fun p2 => (pieriFalseTerm p1.2 p2.2).map (fun p => (p1.1 * p2.1 * p.1, p.2))) =
            (l2.flatMap (fun p2 => (pieriFalseTerm p1.2 p2.2).map (fun p => (p1.1 * p2.1 * p.1, p.2)))).map
              (fun p => (a * p.1, p.2)) := by
          intro p1; induction l2 with
          | nil => rfl
          | cons p2 t2 ih2 =>
            simp only [List.map_cons, List.flatMap_cons, List.map_append]; rw [ih2]
            congr 1; dsimp [pieriFalseTerm]
            simp only [List.map_cons, List.map_nil, mul_one]
            rw [← mul_assoc, mul_comm p1.1 a, mul_assoc]
        induction l1 with
        | nil => rfl
        | cons p1 t1 ih =>
          simp only [List.flatMap_cons, List.map_append]; rw [hrow p1, ih]
  equivariant := fun g x y => by
    induction x using Quot.ind with
    | _ l1 =>
      induction y using Quot.ind with
      | _ l2 =>
        dsimp [schurAct, pieriFalseTerms]
        congr 1
        have hhf : ∀ v1 v2 v3,
            (fun c r => g.toFun (hook21Filling v1 v2 v3 c r)) =
            hook21Filling (g.toFun v1) (g.toFun v2) (g.toFun v3) := by
          intro v1 v2 v3; funext c r; dsimp [hook21Filling]
          split
          · split <;> rfl
          · rfl
        have hrow : ∀ p1 : R × Filling (singleRow 1) V.Carrier,
            (l2.map (fun p => (p.1, fun c r => g.toFun (p.2 c r)))).flatMap
              (fun p2 => scaleTerms (p1.1 * p2.1) (pieriFalseTerm (fun c r => g.toFun (p1.2 c r)) p2.2)) =
            (l2.flatMap (fun p2 => scaleTerms (p1.1 * p2.1) (pieriFalseTerm p1.2 p2.2))).map
              (fun p => (p.1, fun c r => g.toFun (p.2 c r))) := by
          intro p1; induction l2 with
          | nil => rfl
          | cons p2 t2 ih2 =>
            simp only [List.map_cons, List.flatMap_cons, List.map_append]; rw [ih2]
            congr 1; dsimp [pieriFalseTerm, scaleTerms]
            simp only [List.map_cons, List.map_nil, ← hhf]; rfl
        induction l1 with
        | nil => rfl
        | cons p1 t1 ih =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append]
          exact congrArg₂ (· ++ ·) (hrow p1) ih

private def pieriDiffHook21 :
    SchurDiffFamily R V (singleRow 1) hook21 Bool
      (fun b => if b then singleCol 2 else singleRow 2) :=
  toDiffFamily (fun b => match b with | true => pieriMulTrue | false => pieriMulFalse)

private theorem pieriDiffHook21_true (v w1 w2 : V.Carrier) (φ : SchurDual R V hook21) :
    ((pieriDiffHook21.toFun (schurGen (fun _ _ => v)) φ true).toFun
      (fun _ r => if r.val = 0 then w1 else w2)) =
      φ.toFun (fun c r => if c.val = 0 then (if r.val = 0 then w1 else w2) else v) := by
  dsimp [pieriDiffHook21, toDiffFamily, toDualFun, pieriMulTrue]
  have h_eq : addPart (singleRow 1) (singleCol 2) = hook21 := by
    have hmk : ∀ (p q : Partition), p.cols = q.cols → p = q := by
      intro p q h; cases p; cases q; simp only [Partition.mk.injEq]; exact h
    exact hmk _ _ (by simp [addPart, singleRow, singleCol, hook21, mergeCols])
  have htr : ∀ (p q : Partition) (hpq : p = q) (ψ : SchurDual R V q)
      (m : SchurMulMap R V (singleRow 1) (singleCol 2) p)
      (x : SchurMod R V (singleRow 1)) (y : SchurMod R V (singleCol 2)),
      (ofDualFun q ψ).toFun ((hpq ▸ m).toFun x y) = (ofDualFun p (hpq.symm ▸ ψ)).toFun (m.toFun x y) := by
    intro p q hpq ψ m x y; subst hpq; rfl
  rw [htr _ _ h_eq φ (cartanMulFun (singleRow 1) (singleCol 2))]
  dsimp [cartanMulFun, schurGen, mergeTerms]
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, one_mul]
  change 1 * (h_eq.symm ▸ φ).toFun _ + 0 = _
  rw [one_mul, add_zero]
  have htr2 : ∀ (p q : Partition) (hpq : p = q) (ψ : SchurDual R V q) (T : Filling p V.Carrier),
      (hpq.symm ▸ ψ).toFun T = ψ.toFun (Eq.rec (motive := fun m _ => Filling m V.Carrier) T hpq) := by
    intro p q hpq ψ T; subst hpq; rfl
  rw [htr2 _ _ h_eq φ]
  congr 1; funext c r
  have hcast : ∀ {p q : Partition} (hpq : p = q) (U : Filling p V.Carrier)
      (c0 : Fin q.cols.length) (r0 : Fin (q.cols.get c0)),
      (Eq.rec (motive := fun m _ => Filling m V.Carrier) U hpq) c0 r0 =
        U ⟨c0.val, Nat.lt_of_lt_of_eq c0.isLt (congrArg (fun m : Partition => m.cols.length) hpq).symm⟩
          ⟨r0.val, by cases hpq; exact r0.isLt⟩ := by
    intro p q hpq U c0 r0; subst hpq; rfl
  rw [hcast h_eq]
  have hc : c.val = 0 ∨ c.val = 1 := by have hlt : c.val < 2 := c.isLt; omega
  rcases hc with hc0 | hc1
  · have hcEq : c = ⟨0, by decide⟩ := Fin.ext hc0
    subst hcEq
    have hms0 : mergeSplit (singleRow 1).cols (singleCol 2).cols ⟨0, by rw [mergeCols_length]; simp [singleRow, singleCol]⟩ = Sum.inr ⟨0, by simp [singleCol]⟩ := by
      simp [singleRow, singleCol, mergeSplit]
    dsimp only [mergeFilling]
    split
    · rename_i i hs; exact absurd (hms0.symm.trans hs) (fun h => by cases h)
    · rfl
  · have hcEq : c = ⟨1, by decide⟩ := Fin.ext hc1
    subst hcEq
    have hms1 : mergeSplit (singleRow 1).cols (singleCol 2).cols ⟨1, by rw [mergeCols_length]; simp [singleRow, singleCol]⟩ = Sum.inl ⟨0, by simp [singleRow]⟩ := by
      simp [singleRow, singleCol, mergeSplit]
    dsimp only [mergeFilling]
    split
    · rfl
    · rename_i j hs; exact absurd (hms1.symm.trans hs) (fun h => by cases h)

private theorem pieriDiffHook21_false (v w1 w2 : V.Carrier) (φ : SchurDual R V hook21) :
    ((pieriDiffHook21.toFun (schurGen (fun _ _ => v)) φ false).toFun
      (fun c _ => if c.val = 0 then w1 else w2)) =
      φ.toFun (fun c r => if c.val = 0 then (if r.val = 0 then v else w1) else w2) +
      φ.toFun (fun c r => if c.val = 0 then (if r.val = 0 then v else w2) else w1) := by
  dsimp [pieriDiffHook21, toDiffFamily, toDualFun, pieriMulFalse, schurGen, pieriFalseTerms, pieriFalseTerm, scaleTerms]
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, one_mul]
  simp only [ofDualFun, evalList, listRingSum, List.map_cons, List.map_nil, one_mul, add_zero]
  rfl

end PieriHook21

private theorem main_proof : type_of% @OMA.S_mo_436059.main := by
  intro R _ V
  refine ⟨toDualFun, ofDualFun, ofDual_toDual, toDual_ofDual,
    fun _ _ _ => rfl, toDual_linFormAct, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    exact ⟨toSymFun d, ofSymFun d, ofSym_toSym d, toSym_ofSym d⟩
  · intro d hd
    exact ⟨toAltFun hd, ofAltFun hd, ofAlt_toAlt hd, toAlt_ofAlt hd⟩
  · refine ⟨cartanMulFun, cartanDiffFun, ?_, cartanDiff_assoc, cartanDiff_comm, cartanDiff_poly, cartanDiff_towber⟩
    intro lam nu x f T
    exact (toDiffFamily_spec (fun _ : Unit => cartanMulFun lam nu)).1 () x f T
  · intro lam mu I nu m
    exact ⟨toDiffFamily m, toDiffFamily_spec m⟩
  · exact ⟨pieriDiffHook21, pieriDiffHook21_true, pieriDiffHook21_false⟩

end OMA.P_mo_436059

theorem OMA.solution : type_of% @OMA.S_mo_436059.main :=
  OMA.P_mo_436059.main_proof
