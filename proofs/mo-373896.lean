import OMAStatements.S_mo_373896
import Mathlib

-- Problem: mo-373896
-- Upstream: https://mathoverflow.net/questions/373896
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_373896
open OMA.S_mo_373896

theorem perm_iff {α : Type} {xs ys : List α} :
    ListPerm xs ys ↔ xs.Perm ys := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons x _ ih => exact .cons x ih
    | swap x y l => exact .swap x y l
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    induction h with
    | nil => exact .nil
    | cons x _ ih => exact .cons x ih
    | swap x y l => exact .swap x y l
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem count_eq {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    listCount x xs = xs.count x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y = x <;> simp [listCount, ih, h, Nat.add_comm]

theorem prod_perm {I : Type} [DecidableEq I] (S : PPAVSystem I) (Ls : List S.Obj) :
    (S.comps (ppavProdList S Ls)).Perm (Ls.flatMap S.comps) := by
  induction Ls with
  | nil => simp [ppavProdList, S.comps_triv]
  | cons A As ih =>
    rw [ppavProdList, List.flatMap_cons]
    exact (perm_iff.mp (S.comps_prod A _)).trans (ih.append_left _)

theorem prod_equiv {I : Type} [DecidableEq I] (S : PPAVSystem I) (Y : S.Obj)
    (Ds Cs : List S.Obj)
    (h : ppavIso S (S.prod Y (ppavProdList S Ds)) (ppavProdList S Cs)) :
    (S.comps Y ++ Ds.flatMap S.comps).Perm (Cs.flatMap S.comps) :=
  ((perm_iff.mp (S.comps_prod Y _)).trans
    ((prod_perm S Ds).append_left _)).symm.trans
      ((perm_iff.mp h).trans (prod_perm S Cs))

theorem irred_length {I : Type} [DecidableEq I] (S : PPAVSystem I) (Ls : List S.Obj)
    (h : ∀ A ∈ Ls, IsIrredPPAV S A) :
    (Ls.flatMap S.comps).length = Ls.length := by
  induction Ls with
  | nil => rfl
  | cons A As ih =>
    have ha : (S.comps A).length = 1 := h A (by simp)
    rw [List.flatMap_cons, List.length_append, ha, ih (fun X hx => h X (by simp [hx]))]
    simp [Nat.add_comm]

theorem split_factors {I : Type} [DecidableEq I] (S : PPAVSystem I)
    (xs : List I) (Ds Cs : List S.Obj)
    (hd : ∀ D ∈ Ds, IsIrredPPAV S D)
    (hc : ∀ C ∈ Cs, IsIrredPPAV S C)
    (h : (xs ++ Ds.flatMap S.comps).Perm (Cs.flatMap S.comps)) :
    ∃ rem canc : List S.Obj,
      Cs.Perm (rem ++ canc) ∧
      List.Forall₂ (ppavIso S) Ds canc ∧
      xs.Perm (rem.flatMap S.comps) := by
  induction Ds generalizing Cs with
  | nil =>
    refine ⟨Cs, [], by simp, .nil, ?_⟩
    simpa using h
  | cons D Ds ih =>
    obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp (hd D (by simp))
    have hm : i ∈ xs ++ (D :: Ds).flatMap S.comps := by simp [hi]
    obtain ⟨C, hC, hiC⟩ := List.mem_flatMap.mp (h.mem_iff.mp hm)
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp (hc C hC)
    have hij : i = j := by simpa [hj] using hiC
    subst j
    have hDC : ppavIso S D C := perm_iff.mpr (by simp [hi, hj])
    obtain ⟨pre, post, hCs⟩ := List.mem_iff_append.mp hC
    have hp : Cs.Perm (C :: (pre ++ post)) := hCs ▸ List.perm_middle
    have hf := hp.flatMap (f := S.comps) (g := S.comps) (fun A _ => List.Perm.refl (S.comps A))
    have hcons : (i :: (xs ++ Ds.flatMap S.comps)).Perm
        (i :: ((pre ++ post).flatMap S.comps)) := by
      have ht := h.trans hf
      rw [List.flatMap_cons, hi, List.singleton_append, List.flatMap_cons, hj,
        List.singleton_append] at ht
      exact List.perm_middle.symm.trans ht
    have hrest : ∀ A ∈ pre ++ post, IsIrredPPAV S A := by
      intro A ha
      apply hc A
      exact hp.mem_iff.mpr (by simp [ha])
    obtain ⟨rem, canc, hperm, hpair, hrem⟩ :=
      ih (pre ++ post) (fun A ha => hd A (by simp [ha])) hrest hcons.cons_inv
    refine ⟨rem, C :: canc, ?_, .cons hDC hpair, hrem⟩
    exact hp.trans ((hperm.cons C).trans List.perm_middle.symm)

theorem length_eqn {I : Type} [DecidableEq I] (S : PPAVSystem I)
    (xs : List I) (Ds Cs : List S.Obj)
    (hd : ∀ D ∈ Ds, IsIrredPPAV S D)
    (hc : ∀ C ∈ Cs, IsIrredPPAV S C)
    (h : (xs ++ Ds.flatMap S.comps).Perm (Cs.flatMap S.comps)) :
    xs.length + Ds.length = Cs.length := by
  simpa only [List.length_append, irred_length S Ds hd, irred_length S Cs hc] using h.length_eq

theorem sum_eq (xs : List Nat) : natListSum xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [natListSum, ih]

theorem dim_eq {I : Type} [DecidableEq I] (S : PPAVSystem I) {A B : S.Obj}
    (h : ppavIso S A B) : ppavDim S A = ppavDim S B := by
  simp only [ppavDim, sum_eq]
  exact ((perm_iff.mp h).map S.compDim).sum_eq

theorem dim_prod {I : Type} [DecidableEq I] (S : PPAVSystem I) (A B : S.Obj) :
    ppavDim S (S.prod A B) = ppavDim S A + ppavDim S B := by
  simp only [ppavDim, sum_eq]
  simpa only [List.map_append, List.sum_append] using
    ((perm_iff.mp (S.comps_prod A B)).map S.compDim).sum_eq

theorem dim_list {I : Type} [DecidableEq I] (S : PPAVSystem I) (Ls : List S.Obj) :
    ppavDim S (ppavProdList S Ls) = natListSum (Ls.map (ppavDim S)) := by
  induction Ls with
  | nil => simp [ppavProdList, ppavDim, S.comps_triv, natListSum]
  | cons A As ih => simp [ppavProdList, dim_prod, natListSum, ih]

theorem partOne : Part1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α _ xs ys
    simp only [perm_iff, count_eq, List.perm_iff_count]
  · intro α _ xs ys zs h
    exact perm_iff.mpr ((List.perm_append_right_iff zs).mp (perm_iff.mp h))
  · intro I _ S A B C h
    apply perm_iff.mpr
    exact (List.perm_append_right_iff _).mp
      ((perm_iff.mp (S.comps_prod A C)).symm.trans
        ((perm_iff.mp h).trans (perm_iff.mp (S.comps_prod B C))))
  · intro I _ S As Bs ha hb h
    have hp := (prod_perm S As).symm.trans ((perm_iff.mp h).trans (prod_perm S Bs))
    have he := length_eqn S [] As Bs ha hb (by simpa using hp)
    obtain ⟨rem, canc, hp', hf, hr⟩ := split_factors S [] As Bs ha hb (by simpa using hp)
    have hl := hp'.length_eq
    simp only [List.length_append] at hl
    have hz : rem.length = 0 := by simp at he; have := hf.length_eq; omega
    have hrnil := List.length_eq_zero_iff.mp hz
    refine ⟨by simpa using he, canc, perm_iff.mpr ?_, hf⟩
    simpa [hrnil] using hp'

theorem partTwo : Part2 := by
  constructor
  · intro I _ S Y Ds Cs hd hc h
    have hp := prod_equiv S Y Ds Cs h
    have hl := length_eqn S (S.comps Y) Ds Cs hd hc hp
    refine ⟨by omega, ?_, ?_⟩
    · intro hdY
      have hne : S.comps Y ≠ [] := by
        intro he
        simp [ppavDim, he, natListSum] at hdY
      have hpos : 0 < (S.comps Y).length := by
        cases he : S.comps Y with
        | nil => contradiction
        | cons => simp
      omega
    · obtain ⟨rem, canc, hperm, hpair, hrem⟩ :=
        split_factors S (S.comps Y) Ds Cs hd hc hp
      have hlen := hperm.length_eq
      simp only [List.length_append] at hlen
      have hlen' := hpair.length_eq
      exact ⟨rem, canc, perm_iff.mpr hperm, by omega, hpair,
        perm_iff.mpr (hrem.trans (prod_perm S rem).symm)⟩
  · intro I _ S Y Ds Cs hy hd hc h
    have hp := prod_equiv S Y Ds Cs h
    have hl := length_eqn S (S.comps Y) Ds Cs hd hc hp
    have hy' : (S.comps Y).length = 1 := hy
    obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hy'
    have hm : i ∈ S.comps Y ++ Ds.flatMap S.comps := by simp [hi]
    obtain ⟨C, hC, hiC⟩ := List.mem_flatMap.mp (hp.mem_iff.mp hm)
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp (hc C hC)
    have hij : i = j := by simpa [hj] using hiC
    subst j
    exact ⟨by omega, C, hC, perm_iff.mpr (by simp [hi, hj])⟩

theorem lower_bound (dims : List Nat) (h : natListSum dims = 5) :
    1 ≤ jacSingLowerBound dims := by
  cases dims with
  | nil => simp [natListSum] at h
  | cons g gs =>
    cases gs with
    | nil => simp [natListSum] at h; subst g; decide
    | cons g' gs' =>
      change 1 ≤ natListSum (g :: g' :: gs') - 2
      omega

theorem partThree : Part3 := by
  refine ⟨fun dims _ h => lower_bound dims h, ?_, ?_⟩
  · intro dims _ hlen hsum
    cases dims with
    | nil => simp at hlen
    | cons g gs =>
      cases gs with
      | nil => simp at hlen
      | cons g' gs' =>
        change 3 ≤ natListSum (g :: g' :: gs') - 2
        omega
  · intro I _ S Y Ds Cs singDim hd hc hdim hsing hiso hbound h
    obtain ⟨_, _, rem, canc, hp, _, _, hy⟩ := partTwo.1 S Y Ds Cs hd hc h
    have hr : ∀ C ∈ rem, IsIrredPPAV S C := by
      intro C hC
      apply hc
      exact (perm_iff.mp hp).mem_iff.mpr (by simp [hC])
    have he := dim_eq S hy
    rw [hdim, dim_list] at he
    have hb := lower_bound (rem.map (ppavDim S)) he.symm
    have hb' := hbound rem hr
    have hs := hiso Y _ hy
    omega

theorem norm_mul (x y : ZSqrtNeg5) :
    zsnNorm (zsnMul x y) = zsnNorm x * zsnNorm y := by
  simp only [zsnNorm, zsnMul]
  ring

theorem norm_nonneg (x : ZSqrtNeg5) : 0 ≤ zsnNorm x := by
  unfold zsnNorm
  nlinarith [sq_nonneg x.re, sq_nonneg x.im]

theorem unit_iff (x : ZSqrtNeg5) : zsnIsUnit x ↔ zsnNorm x = 1 := by
  constructor
  · rintro ⟨y, hy⟩
    have h := norm_mul x y
    rw [hy] at h
    have he : zsnNorm zsnOne = 1 := by decide
    rw [he] at h
    exact Int.eq_one_of_mul_eq_one_right (norm_nonneg x) h.symm
  · intro h
    refine ⟨⟨x.re, -x.im⟩, ?_⟩
    cases x with
    | mk a b =>
      simp only [zsnNorm] at h
      unfold zsnMul zsnOne
      congr 1 <;> nlinarith

theorem norm_ne (x : ZSqrtNeg5) : zsnNorm x ≠ 2 ∧ zsnNorm x ≠ 3 := by
  have hh : zsnNorm x ≤ 3 → zsnNorm x ≤ 1 := by
    intro h
    unfold zsnNorm at *
    have hb : x.im = 0 := by
      by_contra hne
      have hbig : 1 ≤ x.im ^ 2 := by
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have : x.im ≤ -1 := by omega
          nlinarith [sq_nonneg (x.im + 1)]
        · have : 1 ≤ x.im := by omega
          nlinarith [sq_nonneg (x.im - 1)]
      nlinarith [sq_nonneg x.re]
    rw [hb] at h ⊢
    simp only [mul_zero, add_zero] at h ⊢
    by_cases hz : x.re = 0
    · simp [hz]
    · have hsq : x.re ^ 2 ≤ 3 := by nlinarith
      have he := Int.sq_eq_one_of_sq_le_three hsq hz
      nlinarith
  constructor <;> intro h <;> have := hh (by omega) <;> omega

theorem irred_small (x : ZSqrtNeg5) (hlo : 2 ≤ zsnNorm x) (hhi : zsnNorm x ≤ 9) :
    zsnIsIrred x := by
  refine ⟨fun h => by have := (unit_iff x).mp h; omega, ?_⟩
  intro a b hab
  have hm := norm_mul a b
  rw [hab] at hm
  by_contra hn
  push Not at hn
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have ha' : zsnNorm a ≠ 1 := fun h => hn.1 ((unit_iff a).mpr h)
  have hb' : zsnNorm b ≠ 1 := fun h => hn.2 ((unit_iff b).mpr h)
  have hneA := norm_ne a
  have hneB := norm_ne b
  have hza : zsnNorm a ≠ 0 := by intro h; rw [h, zero_mul] at hm; omega
  have hzb : zsnNorm b ≠ 0 := by intro h; rw [h, mul_zero] at hm; omega
  have hA : 4 ≤ zsnNorm a := by omega
  have hB : 4 ≤ zsnNorm b := by omega
  nlinarith [mul_nonneg (show 0 ≤ zsnNorm a - 4 by omega)
    (show 0 ≤ zsnNorm b - 4 by omega)]

theorem assoc_norm {x y : ZSqrtNeg5} (h : zsnAssoc x y) :
    zsnNorm x = zsnNorm y := by
  obtain ⟨u, hu, he⟩ := h
  have hm := norm_mul u x
  rw [he, (unit_iff u).mp hu, one_mul] at hm
  exact hm.symm

theorem partFour : Part4 := by
  refine ⟨norm_mul, unit_iff, norm_ne, ?_⟩
  dsimp only
  refine ⟨rfl, irred_small _ (by decide) (by decide),
    irred_small _ (by decide) (by decide), irred_small _ (by decide) (by decide),
    irred_small _ (by decide) (by decide), ?_, ?_⟩
  · intro h
    have he := assoc_norm h
    exact (by decide : zsnNorm ⟨2, 0⟩ ≠ zsnNorm ⟨1, 1⟩) he
  · intro h
    have he := assoc_norm h
    exact (by decide : zsnNorm ⟨2, 0⟩ ≠ zsnNorm ⟨1, -1⟩) he

end OMA.Aux_mo_373896

theorem OMA.solution : type_of% @OMA.S_mo_373896.main := by
  exact ⟨OMA.Aux_mo_373896.partOne, OMA.Aux_mo_373896.partTwo,
    OMA.Aux_mo_373896.partThree, OMA.Aux_mo_373896.partFour⟩
