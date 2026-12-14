import OMAStatements.S_mo_348286
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

/-- predicate: a morphism is an eqToHom -/
def IsE (C : SmallCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop := ∃ h : X = Y, f = C.eqToHom h

theorem isE_eq (C : SmallCat) {X Y : C.Obj} {f g : C.Hom X Y} (hf : IsE C f) (hg : IsE C g) :
    f = g := by
  obtain ⟨h, rfl⟩ := hf; obtain ⟨h', rfl⟩ := hg; rfl

theorem isE_eqToHom (C : SmallCat) {X Y : C.Obj} (h : X = Y) : IsE C (C.eqToHom h) := ⟨h, rfl⟩

theorem isE_id (C : SmallCat) (X : C.Obj) : IsE C (C.id X) := ⟨rfl, rfl⟩

theorem isE_comp (C : SmallCat) {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : IsE C g) (hf : IsE C f) : IsE C (C.comp g f) := by
  obtain ⟨h, rfl⟩ := hg; obtain ⟨h', rfl⟩ := hf; subst h; subst h'
  exact ⟨rfl, C.id_comp _⟩

theorem isE_heq (C : SmallCat) {X Y X' Y' : C.Obj} {f : C.Hom X Y} {g : C.Hom X' Y'}
    (hX : X = X') (hY : Y = Y') (hfg : HEq f g) (hg : IsE C g) : IsE C f := by
  subst hX; subst hY; cases hfg; exact hg

theorem heq_mpr {α β : Sort _} (h : α = β) (b : β) : HEq (h.mpr b) b := by
  subst h; rfl

theorem drec_true {p : Prop} {motive : Decidable p → Sort _}
    (A : ∀ h : ¬p, motive (isFalse h)) (B : ∀ h : p, motive (isTrue h)) (d : Decidable p)
    (h : p) : HEq (@Decidable.rec p motive A B d) (B h) := by
  cases d with
  | isFalse h' => exact absurd h h'
  | isTrue h' => rfl

theorem drec_false {p : Prop} {motive : Decidable p → Sort _}
    (A : ∀ h : ¬p, motive (isFalse h)) (B : ∀ h : p, motive (isTrue h)) (d : Decidable p)
    (h : ¬p) : HEq (@Decidable.rec p motive A B d) (A h) := by
  cases d with
  | isFalse h' => rfl
  | isTrue h' => exact absurd h' h

theorem ibm_lt {C : SmallCat} (n : Nat) (hn : 2 ≤ n) (i : Fin n)
    {x y : Fin (2 * n - 1) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (2 * n - 1), C.Hom (x j) (y j)) (g : C.Hom v w) (j : Fin n)
    (h : j.val < i.val) :
    HEq (insertBlockMap n hn i f g j) (f ⟨j.val, by omega⟩) := by
  unfold insertBlockMap; simp only [id]
  exact (drec_true _ _ _ h).trans (heq_mpr _ _)

theorem ibm_eq {C : SmallCat} (n : Nat) (hn : 2 ≤ n) (i : Fin n)
    {x y : Fin (2 * n - 1) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (2 * n - 1), C.Hom (x j) (y j)) (g : C.Hom v w) (j : Fin n)
    (h : j.val = i.val) :
    HEq (insertBlockMap n hn i f g j) g := by
  unfold insertBlockMap; simp only [id]
  refine (drec_false _ _ _ (by omega)).trans ((heq_mpr _ _).trans ?_)
  exact (drec_true _ _ _ h).trans (heq_mpr _ _)

theorem ibm_gt {C : SmallCat} (n : Nat) (hn : 2 ≤ n) (i : Fin n)
    {x y : Fin (2 * n - 1) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (2 * n - 1), C.Hom (x j) (y j)) (g : C.Hom v w) (j : Fin n)
    (h : i.val < j.val) :
    HEq (insertBlockMap n hn i f g j) (f ⟨j.val + (n - 1), by omega⟩) := by
  unfold insertBlockMap; simp only [id]
  refine (drec_false _ _ _ (by omega)).trans ((heq_mpr _ _).trans ?_)
  exact (drec_false _ _ _ (by omega)).trans (heq_mpr _ _)

theorem isE_ibm {C : SmallCat} (n : Nat) (hn : 2 ≤ n) (i : Fin n)
    {x y : Fin (2 * n - 1) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (2 * n - 1), C.Hom (x j) (y j)) (g : C.Hom v w) (j : Fin n)
    (hf : ∀ k, IsE C (f k)) (hg : IsE C g) : IsE C (insertBlockMap n hn i f g j) := by
  rcases lt_trichotomy j.val i.val with h | h | h
  · exact isE_heq C (by unfold insertBlock; rw [dif_pos h]) (by unfold insertBlock; rw [dif_pos h])
      (ibm_lt n hn i f g j h) (hf _)
  · exact isE_heq C (by unfold insertBlock; rw [dif_neg (by omega), dif_pos h])
      (by unfold insertBlock; rw [dif_neg (by omega), dif_pos h])
      (ibm_eq n hn i f g j h) hg
  · exact isE_heq C (by unfold insertBlock; rw [dif_neg (by omega), dif_neg (by omega)])
      (by unfold insertBlock; rw [dif_neg (by omega), dif_neg (by omega)])
      (ibm_gt n hn i f g j h) (hf _)

theorem eqh_comm (C : SmallCat) {A B A1 B1 A2 B2 : C.Obj} (f : C.Hom A B) (a : C.Hom A1 B1)
    (b : C.Hom A2 B2) (p : B1 = B2) (q : A1 = A2) (hA1 : A1 = A) (hB1 : B1 = B)
    (hA2 : A2 = A) (hB2 : B2 = B) (ha : HEq a f) (hb : HEq b f) :
    C.comp (C.eqToHom p) a = C.comp b (C.eqToHom q) := by
  subst hA1 hB1; cases ha; subst hA2 hB2; cases hb
  show C.comp (C.id _) _ = C.comp _ (C.id _)
  rw [C.id_comp, C.comp_id]

theorem ib_slice0 (n : Nat) (hn : 2 ≤ n) (i : Fin n) {α : Type} (x : Fin (2 * n - 1) → α) :
    insertBlock n hn i x (sliceBlock n hn i x ⟨0, by omega⟩) ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
  unfold insertBlock sliceBlock
  by_cases h : 0 < i.val
  · rw [dif_pos h]
  · rw [dif_neg h, dif_pos (by simp only; omega)]; congr 1; ext; simp only; omega

theorem ibm_comp0 {C : SmallCat} (n : Nat) (hn : 2 ≤ n) (i : Fin n)
    {x y : Fin (2 * n - 1) → C.Obj}
    (f : ∀ j : Fin (2 * n - 1), C.Hom (x j) (y j)) :
    HEq (insertBlockMap n hn i f (f ⟨i.val + 0, by omega⟩) ⟨0, by omega⟩) (f ⟨0, by omega⟩) := by
  by_cases h : 0 < i.val
  · exact ibm_lt n hn i f _ ⟨0, by omega⟩ h
  · refine (ibm_eq n hn i f _ ⟨0, by omega⟩ (by simp only; omega)).trans ?_
    exact congr_arg_heq f (Fin.ext (by simp only; omega))

def projCat (C : SmallCat) (n : Nat) (hn : 2 ≤ n) : NArySemigroupalCat C n hn where
  tensor x := x ⟨0, by omega⟩
  tensorMap f := f ⟨0, by omega⟩
  tensor_id _ := rfl
  tensor_comp _ _ := rfl
  assoc i x := C.eqToIso ((ib_slice0 n hn ⟨i.val, by omega⟩ x).trans
    (ib_slice0 n hn ⟨i.val + 1, by omega⟩ x).symm)
  assoc_nat i {x y} f := eqh_comm C (f ⟨0, by omega⟩) _ _ _ _ (ib_slice0 n hn ⟨i.val, by omega⟩ x)
    (ib_slice0 n hn ⟨i.val, by omega⟩ y) (ib_slice0 n hn ⟨i.val + 1, by omega⟩ x)
    (ib_slice0 n hn ⟨i.val + 1, by omega⟩ y) (ibm_comp0 n hn ⟨i.val, by omega⟩ f)
    (ibm_comp0 n hn ⟨i.val + 1, by omega⟩ f)

theorem isE_assocChain {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (x : Fin (2 * n - 1) → C.Obj) :
    ∀ (r : Nat) (hr : r ≤ n - 1), IsE C ((projCat C n hn).assocChain x r hr).hom
  | 0, _ => isE_id C _
  | r + 1, hr => by
    rw [NArySemigroupalCat.assocChain]
    exact isE_comp C (isE_eqToHom C _) (isE_assocChain x r (by omega))

theorem isE_passoc {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (i : Fin (n - 1))
    (x : Fin (2 * n - 1) → C.Obj) : IsE C ((projCat C n hn).assoc i x).hom :=
  isE_eqToHom C _

theorem isE_ptm {C : SmallCat} {n : Nat} {hn : 2 ≤ n} {x y : Fin n → C.Obj}
    (f : ∀ i, C.Hom (x i) (y i)) (h : IsE C (f ⟨0, by omega⟩)) :
    IsE C ((projCat C n hn).tensorMap f) := h

theorem projCat_coherent (C : SmallCat) (n : Nat) (hn : 2 ≤ n) : (projCat C n hn).Coherent := by
  intro x t0 tMid outerTop innerTop left2 right2 midOuter hStart hTopMid hBot1 hBot2 hEnd
  refine isE_eq C ?_ ?_
  · exact isE_comp C (isE_passoc _ _) (isE_comp C (isE_eqToHom C _) (isE_passoc _ _))
  · refine isE_comp C (isE_eqToHom C _) (isE_comp C ?_ (isE_comp C (isE_eqToHom C _)
      (isE_comp C (isE_passoc _ _) (isE_comp C (isE_eqToHom C _)
        (isE_comp C ?_ (isE_eqToHom C _))))))
    · exact isE_ptm _ (isE_ibm n hn _ _ _ _ (fun _ => isE_id C _) (isE_assocChain _ _ _))
    · exact isE_ptm _ (isE_ibm n hn _ _ _ _ (fun _ => isE_id C _) (isE_passoc _ _))

theorem part2 : ∀ (C : SmallCat) (n : Nat) (hn : 2 ≤ n) (_U : UnbiasedNAryCat C n hn),
      ∃ M : NArySemigroupalCat C n hn, M.Coherent :=
  fun C n hn _ => ⟨projCat C n hn, projCat_coherent C n hn⟩

-- Part 5

abbrev ZC : SmallCat where
  Obj := ℤ
  Hom X Y := {z : ℤ // X = Y}
  id X := ⟨0, rfl⟩
  comp g f := ⟨g.1 + f.1, f.2.trans g.2⟩
  id_comp f := Subtype.ext (zero_add _)
  comp_id f := Subtype.ext (add_zero _)
  comp_assoc h g f := Subtype.ext (add_assoc _ _ _)

theorem zc_val_comp {X Y Z : ZC.Obj} (g : ZC.Hom Y Z) (f : ZC.Hom X Y) :
    (ZC.comp g f).1 = g.1 + f.1 := rfl

theorem zc_val_id (X : ZC.Obj) : (ZC.id X).1 = 0 := rfl

theorem zc_val_eqToHom {X Y : ZC.Obj} (h : X = Y) : (ZC.eqToHom h).1 = 0 := by
  subst h; rfl

theorem zc_val_heq {X Y X' Y' : ZC.Obj} (f : ZC.Hom X Y) (g : ZC.Hom X' Y')
    (hX : X = X') (hY : Y = Y') (h : HEq f g) : f.1 = g.1 := by
  subst hX hY; cases h; rfl

theorem zc_val_ibm (n : Nat) (hn : 2 ≤ n) (i : Fin n)
    {x y : Fin (2 * n - 1) → ZC.Obj} {v w : ZC.Obj}
    (f : ∀ j : Fin (2 * n - 1), ZC.Hom (x j) (y j)) (g : ZC.Hom v w) (j : Fin n) :
    (insertBlockMap n hn i f g j).1 = insertBlock n hn i (fun k => (f k).1) g.1 j := by
  rcases lt_trichotomy j.val i.val with h | h | h
  · rw [zc_val_heq _ _ (by unfold insertBlock; rw [dif_pos h]) (by unfold insertBlock; rw [dif_pos h])
      (ibm_lt n hn i f g j h)]
    unfold insertBlock; rw [dif_pos h]
  · rw [zc_val_heq _ _ (by unfold insertBlock; rw [dif_neg (by omega), dif_pos h])
      (by unfold insertBlock; rw [dif_neg (by omega), dif_pos h]) (ibm_eq n hn i f g j h)]
    unfold insertBlock; rw [dif_neg (by omega), dif_pos h]
  · rw [zc_val_heq _ _ (by unfold insertBlock; rw [dif_neg (by omega), dif_neg (by omega)])
      (by unfold insertBlock; rw [dif_neg (by omega), dif_neg (by omega)]) (ibm_gt n hn i f g j h)]
    unfold insertBlock; rw [dif_neg (by omega), dif_neg (by omega)]

theorem sam_i {C : SmallCat} {n : Nat} (i : Fin (n - 1))
    {x y : Fin n → C.Obj} (f : ∀ j : Fin n, C.Hom (x j) (y j)) (j : Fin n) (h : j.val = i.val) :
    HEq (swapAdjMap i f j) (f ⟨i.val + 1, by omega⟩) := by
  unfold swapAdjMap; simp only [id]
  exact (drec_true _ _ _ h).trans (heq_mpr _ _)

theorem sam_i1 {C : SmallCat} {n : Nat} (i : Fin (n - 1))
    {x y : Fin n → C.Obj} (f : ∀ j : Fin n, C.Hom (x j) (y j)) (j : Fin n) (h : j.val = i.val + 1) :
    HEq (swapAdjMap i f j) (f ⟨i.val, by omega⟩) := by
  unfold swapAdjMap; simp only [id]
  refine (drec_false _ _ _ (by omega)).trans ((heq_mpr _ _).trans ?_)
  exact (drec_true _ _ _ h).trans (heq_mpr _ _)

theorem sam_o {C : SmallCat} {n : Nat} (i : Fin (n - 1))
    {x y : Fin n → C.Obj} (f : ∀ j : Fin n, C.Hom (x j) (y j)) (j : Fin n)
    (h1 : j.val ≠ i.val) (h2 : j.val ≠ i.val + 1) :
    HEq (swapAdjMap i f j) (f j) := by
  unfold swapAdjMap; simp only [id]
  refine (drec_false _ _ _ h1).trans ((heq_mpr _ _).trans ?_)
  exact (drec_false _ _ _ h2).trans (heq_mpr _ _)

theorem zc_val_sam {n : Nat} (i : Fin (n - 1))
    {x y : Fin n → ZC.Obj} (f : ∀ j : Fin n, ZC.Hom (x j) (y j)) (j : Fin n) :
    (swapAdjMap i f j).1 = swapAdj i (fun k => (f k).1) j := by
  by_cases h1 : j.val = i.val
  · rw [zc_val_heq _ _ (by unfold swapAdj; rw [dif_pos h1]) (by unfold swapAdj; rw [dif_pos h1])
      (sam_i i f j h1)]
    unfold swapAdj; rw [dif_pos h1]
  · by_cases h2 : j.val = i.val + 1
    · rw [zc_val_heq _ _ (by unfold swapAdj; rw [dif_neg h1, dif_pos h2])
        (by unfold swapAdj; rw [dif_neg h1, dif_pos h2]) (sam_i1 i f j h2)]
      unfold swapAdj; rw [dif_neg h1, dif_pos h2]
    · rw [zc_val_heq _ _ (by unfold swapAdj; rw [dif_neg h1, dif_neg h2])
        (by unfold swapAdj; rw [dif_neg h1, dif_neg h2]) (sam_o i f j h1 h2)]
      unfold swapAdj; rw [dif_neg h1, dif_neg h2]

/-- extension of a finite tuple by zero -/
def ext {N : Nat} (x : Fin N → ℤ) (k : Nat) : ℤ := if h : k < N then x ⟨k, h⟩ else 0

theorem ext_lt {N : Nat} (x : Fin N → ℤ) (k : Nat) (h : k < N) : ext x k = x ⟨k, h⟩ := by
  unfold ext; rw [dif_pos h]

theorem sum_fin_ext {N : Nat} (x : Fin N → ℤ) : ∑ j : Fin N, x j = ∑ k ∈ Finset.range N, ext x k := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun j _ => (ext_lt x j.val j.isLt).symm)

theorem sum_ib (n : Nat) (hn : 2 ≤ n) (i : Fin n) (x : Fin (2 * n - 1) → ℤ) :
    ∑ j : Fin n, insertBlock n hn i x (∑ m : Fin n, sliceBlock n hn i x m) j = ∑ j : Fin (2 * n - 1), x j := by
  have hv : ∑ m : Fin n, sliceBlock n hn i x m = ∑ k ∈ Finset.Ico i.val (i.val + n), ext x k := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [ext_lt x _ (by omega)]; rfl
  rw [hv, sum_fin_ext, sum_fin_ext, Finset.range_eq_Ico, Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le i.val) (show i.val ≤ n by omega),
    Finset.sum_eq_sum_Ico_succ_bot (show i.val < n by omega)]
  rw [← Finset.sum_Ico_consecutive (ext x) (Nat.zero_le i.val) (show i.val ≤ 2 * n - 1 by omega),
    ← Finset.sum_Ico_consecutive (ext x) (show i.val ≤ i.val + n by omega)
      (show i.val + n ≤ 2 * n - 1 by omega)]
  have e1 : ∑ k ∈ Finset.Ico 0 i.val, ext (insertBlock n hn i x
      (∑ k ∈ Finset.Ico i.val (i.val + n), ext x k)) k = ∑ k ∈ Finset.Ico 0 i.val, ext x k := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    rw [ext_lt _ _ (by omega), ext_lt _ _ (by omega)]
    unfold insertBlock; rw [dif_pos (by simp only; omega)]
  have e2 : ext (insertBlock n hn i x (∑ k ∈ Finset.Ico i.val (i.val + n), ext x k)) i.val =
      ∑ k ∈ Finset.Ico i.val (i.val + n), ext x k := by
    rw [ext_lt _ _ (by omega)]
    unfold insertBlock; rw [dif_neg (by simp only; omega), dif_pos rfl]
  have e3 : ∑ k ∈ Finset.Ico (i.val + 1) n, ext (insertBlock n hn i x
      (∑ k ∈ Finset.Ico i.val (i.val + n), ext x k)) k =
      ∑ k ∈ Finset.Ico (i.val + n) (2 * n - 1), ext x k := by
    have : ∑ k ∈ Finset.Ico (i.val + n) (2 * n - 1), ext x k =
        ∑ k ∈ Finset.Ico (i.val + 1) n, ext x (k + (n - 1)) := by
      rw [Finset.sum_Ico_add']; congr 2 <;> omega
    rw [this]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    rw [ext_lt _ _ (by omega), ext_lt _ _ (by omega)]
    unfold insertBlock; rw [dif_neg (by simp only; omega), dif_neg (by simp only; omega)]
  rw [e1, e2, e3]

theorem sum_ib0 (n : Nat) (hn : 2 ≤ n) (i : Fin n) (v : ℤ) :
    ∑ j : Fin n, insertBlock n hn i (fun _ => (0 : ℤ)) v j = v := by
  rw [Finset.sum_eq_single i]
  · unfold insertBlock; rw [dif_neg (lt_irrefl _), dif_pos rfl]
  · intro j _ hj
    unfold insertBlock
    rw [dif_neg (fun h' => hj (Fin.ext h'))]
    split_ifs <;> rfl
  · intro h; exact absurd (Finset.mem_univ i) h

theorem sum_ib_eq (n : Nat) (hn : 2 ≤ n) (i : Fin n) (x : Fin (2 * n - 1) → ℤ) :
    ∑ j : Fin n, insertBlock n hn ⟨i.val, by omega⟩ x (∑ m : Fin n, sliceBlock n hn ⟨i.val, by omega⟩ x m) j =
      ∑ j : Fin n, insertBlock n hn i x (∑ m : Fin n, sliceBlock n hn i x m) j := rfl

def zTensor (n : Nat) (x : Fin n → ℤ) : ℤ := ∑ j : Fin n, x j

def zIso {X Y : ZC.Obj} (h : X = Y) : ZC.Iso X Y where
  hom := ⟨0, h⟩
  inv := ⟨0, h.symm⟩
  hom_inv := Subtype.ext (add_zero (0 : ℤ))
  inv_hom := Subtype.ext (add_zero (0 : ℤ))

def zTM (n : Nat) {x y : Fin n → ZC.Obj} (f : ∀ j, ZC.Hom (x j) (y j)) :
    ZC.Hom (zTensor n x) (zTensor n y) :=
  ⟨∑ j, (f j).1, congrArg (zTensor n) (funext fun j => (f j).2)⟩

def zNAry (n : Nat) (hn : 2 ≤ n) : NArySemigroupalCat ZC n hn where
  tensor x := zTensor n x
  tensorMap f := zTM n f
  tensor_id _ := Subtype.ext (by
    show (∑ _j : Fin n, (0 : ℤ)) = 0
    exact Finset.sum_const_zero)
  tensor_comp g f := Subtype.ext (by
    show (∑ j, ((g j).1 + (f j).1) : ℤ) = ∑ j, (g j).1 + ∑ j, (f j).1
    exact Finset.sum_add_distrib)
  assoc i x := zIso (by
    show zTensor n _ = zTensor n _
    unfold zTensor
    exact (sum_ib n hn ⟨i.val, by omega⟩ x).trans (sum_ib n hn ⟨i.val + 1, by omega⟩ x).symm)
  assoc_nat i {x y} f := Subtype.ext (by
    show (0 : ℤ) + ∑ j, (insertBlockMap (C := ZC) _ _ _ _ _ j).1 =
      ∑ j, (insertBlockMap (C := ZC) _ _ _ _ _ j).1 + 0
    rw [zero_add, add_zero]
    exact (Finset.sum_congr rfl (fun j _ => zc_val_ibm n hn _ f
      (zTM n (fun m => f ⟨i.val + m.val, by omega⟩)) j)).trans
      ((sum_ib n hn ⟨i.val, by omega⟩ (fun k => (f k).1)).trans
      ((sum_ib n hn ⟨i.val + 1, by omega⟩ (fun k => (f k).1)).symm.trans
      (Finset.sum_congr rfl (fun j _ => (zc_val_ibm n hn _ f
        (zTM n (fun m => f ⟨i.val + 1 + m.val, by omega⟩)) j).symm)))))

theorem zc_val_tm (n : Nat) (hn : 2 ≤ n) {x y : Fin n → ZC.Obj} (f : ∀ j, ZC.Hom (x j) (y j)) :
    ((zNAry n hn).tensorMap f).1 = ∑ j, (f j).1 := rfl

theorem zc_val_assoc (n : Nat) (hn : 2 ≤ n) (i : Fin (n - 1)) (x : Fin (2 * n - 1) → ZC.Obj) :
    ((zNAry n hn).assoc i x).hom.1 = 0 := rfl

theorem zc_val_assoc_inv (n : Nat) (hn : 2 ≤ n) (i : Fin (n - 1)) (x : Fin (2 * n - 1) → ZC.Obj) :
    ((zNAry n hn).assoc i x).inv.1 = 0 := rfl

theorem zc_val_chain (n : Nat) (hn : 2 ≤ n) (x : Fin (2 * n - 1) → ZC.Obj) :
    ∀ (r : Nat) (hr : r ≤ n - 1), ((zNAry n hn).assocChain x r hr).hom.1 = 0
  | 0, _ => rfl
  | r + 1, hr => by
    rw [NArySemigroupalCat.assocChain]
    show _ + _ = (0 : ℤ)
    rw [zc_val_assoc, zc_val_chain n hn x r (by omega)]; rfl

theorem zNAry_coherent (n : Nat) (hn : 2 ≤ n) : (zNAry n hn).Coherent := by
  intro x t0 tMid outerTop innerTop left2 right2 midOuter hStart hTopMid hBot1 hBot2 hEnd
  apply Subtype.ext
  simp only [zc_val_comp, zc_val_eqToHom, zc_val_assoc, zc_val_tm, zc_val_ibm, zc_val_id,
    zc_val_chain, sum_ib0]
  simp

theorem sum_swap {n : Nat} (i : Fin (n - 1)) (x : Fin n → ℤ) : ∑ j, swapAdj i x j = ∑ j, x j := by
  have : swapAdj i x = x ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ := by
    funext j
    simp only [Function.comp, Equiv.swap_apply_def]
    unfold swapAdj
    by_cases h1 : j.val = i.val
    · rw [dif_pos h1, if_pos (Fin.ext h1)]
    · by_cases h2 : j.val = i.val + 1
      · rw [dif_neg h1, dif_pos h2, if_neg (fun h => h1 (congrArg Fin.val h)), if_pos (Fin.ext h2)]
      · rw [dif_neg h1, dif_neg h2, if_neg (fun h => h1 (congrArg Fin.val h)),
          if_neg (fun h => h2 (congrArg Fin.val h))]
  rw [this]; exact Equiv.sum_comp _ _

def zBraid (n : Nat) (i : Fin (n - 1)) (x : Fin n → ℤ) :
    ZC.Iso (zTensor n x) (zTensor n (swapAdj i x)) where
  hom := ⟨x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩, by unfold zTensor; rw [sum_swap]⟩
  inv := ⟨-(x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩), by unfold zTensor; rw [sum_swap]⟩
  hom_inv := Subtype.ext (neg_add_cancel _)
  inv_hom := Subtype.ext (add_neg_cancel _)

theorem zc_val_braid (n : Nat) (i : Fin (n - 1)) (x : Fin n → ℤ) :
    (zBraid n i x).hom.1 = x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩ := rfl

theorem zc_val_slideR (n : Nat) (hn : 2 ≤ n) (x : Fin n → ℤ) :
    ∀ (r : Nat) (hr : r ≤ n - 1), (slideRightChain (zNAry n hn) (zBraid n) x r hr).hom.1 =
      ∑ k ∈ Finset.range r, ext x 0 * ext x (k + 1)
  | 0, _ => zc_val_eqToHom _
  | r + 1, hr => by
    show (ZC.eqToHom _).1 + ((zBraid n _ _).hom.1 + (slideRightChain (zNAry n hn) (zBraid n) x r _).hom.1) = _
    rw [zc_val_eqToHom, zc_val_braid, zc_val_slideR n hn x r (by omega), Finset.sum_range_succ,
      ext_lt x 0 (by omega), ext_lt x (r + 1) (by omega)]
    dsimp only
    split_ifs <;> first | omega | ring

theorem zc_val_slideL (n : Nat) (hn : 2 ≤ n) (x : Fin n → ℤ) :
    ∀ (r : Nat) (hr : r ≤ n - 1), (slideLeftChain (zNAry n hn) (zBraid n) x r hr).hom.1 =
      ∑ k ∈ Finset.range r, ext x 0 * ext x (k + 1)
  | 0, _ => zc_val_eqToHom _
  | r + 1, hr => by
    show (slideLeftChain (zNAry n hn) (zBraid n) x r _).hom.1 + ((ZC.eqToHom _).1 + (zBraid n _ _).hom.1) = _
    rw [zc_val_eqToHom, zc_val_braid, zc_val_slideL n hn x r (by omega), Finset.sum_range_succ,
      ext_lt x 0 (by omega), ext_lt x (r + 1) (by omega)]
    dsimp only
    split_ifs <;> first | omega | ring

theorem ztensor_range (N : Nat) {M : Nat} (x : Fin M → ℤ) (a : Nat) (h : a + N ≤ M) :
    zTensor N (fun m : Fin N => x ⟨a + m.val, by omega⟩) = ∑ k ∈ Finset.range N, ext x (a + k) := by
  unfold zTensor
  rw [← Fin.sum_univ_eq_sum_range (fun k => ext x (a + k))]
  exact Finset.sum_congr rfl (fun m _ => (ext_lt x _ (by omega)).symm)

def zBr (n : Nat) (hn : 2 ≤ n) : BraidedNAryCat ZC n hn where
  toNArySemigroupalCat := zNAry n hn
  coherent := zNAry_coherent n hn
  braid := zBraid n
  braid_nat i {x y} f := by
    obtain rfl : x = y := funext fun j => (f j).2
    apply Subtype.ext
    show (x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩ + ∑ j, (f j).1 : ℤ) =
      ∑ j, (swapAdjMap (C := ZC) i f j).1 + x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩
    rw [Finset.sum_congr rfl (fun j _ => zc_val_sam i f j), sum_swap]; ring
  braid_far_comm i j hij x := by
    apply Subtype.ext
    simp only [zc_val_comp, zc_val_eqToHom, zc_val_braid]
    unfold swapAdj
    dsimp only
    split_ifs <;> first | omega | ring
  braid_yang_baxter i hi x := by
    apply Subtype.ext
    simp only [zc_val_comp, zc_val_eqToHom, zc_val_braid]
    unfold swapAdj
    dsimp only
    split_ifs <;> first | omega | ring
  hexagon_right x := by
    apply Subtype.ext
    simp only [zc_val_comp, zc_val_eqToHom, zc_val_assoc, zc_val_assoc_inv, zc_val_tm, zc_val_braid,
      zc_val_slideR, zc_val_ibm, sum_ib0, zero_add, add_zero]
    have hA : insertBlock n hn ⟨1, by omega⟩ x ((zNAry n hn).tensor (sliceBlock n hn ⟨1, by omega⟩ x))
        ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
      unfold insertBlock; rw [dif_pos (by dsimp only; omega)]
    have hB : insertBlock n hn ⟨1, by omega⟩ x ((zNAry n hn).tensor (sliceBlock n hn ⟨1, by omega⟩ x))
        ⟨1, by omega⟩ = ∑ k ∈ Finset.range n, ext x (1 + k) := by
      unfold insertBlock; rw [dif_neg (by dsimp only; omega), dif_pos rfl]
      exact ztensor_range n x 1 (by omega)
    have hC : sliceBlock n hn ⟨1, by omega⟩ (hexMidTuple n hn x) ⟨n - 2, by omega⟩ = x ⟨0, by omega⟩ := by
      unfold sliceBlock hexMidTuple; rw [dif_neg (by dsimp only; omega), dif_pos (by dsimp only; omega)]
    have hD : sliceBlock n hn ⟨1, by omega⟩ (hexMidTuple n hn x) ⟨n - 2 + 1, by omega⟩ = ext x n := by
      unfold sliceBlock hexMidTuple
      rw [dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega), ext_lt x n (by omega)]
      congr 1; ext; dsimp only; omega
    have hE : ∀ k ∈ Finset.range (n - 1), ext (sliceBlock n hn ⟨0, by omega⟩ x) 0 *
        ext (sliceBlock n hn ⟨0, by omega⟩ x) (k + 1) = x ⟨0, by omega⟩ * ext x (1 + k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ext_lt _ _ (by omega), ext_lt _ _ (by omega), ext_lt x _ (by omega)]
      unfold sliceBlock
      congr 2 <;> ext <;> dsimp only <;> omega
    rw [hA, hB, hC, hD, Finset.sum_congr rfl hE]
    have h := Finset.sum_range_succ (fun k => ext x (1 + k)) (n - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), show 1 + (n - 1) = n by omega] at h
    rw [h, mul_add, Finset.mul_sum]; ring
  hexagon_left x := by
    apply Subtype.ext
    simp only [zc_val_comp, zc_val_eqToHom, zc_val_assoc, zc_val_assoc_inv, zc_val_tm, zc_val_braid,
      zc_val_slideL, zc_val_ibm, sum_ib0, zero_add, add_zero]
    have hA : insertBlock n hn ⟨0, by omega⟩ (hexRhsTuple n hn x)
        ((zNAry n hn).tensor (sliceBlock n hn ⟨0, by omega⟩ (hexRhsTuple n hn x))) ⟨0, by omega⟩ =
        ∑ k ∈ Finset.range n, ext x (1 + k) := by
      unfold insertBlock; rw [dif_neg (by dsimp only; omega), dif_pos rfl]
      refine Eq.trans ?_ (ztensor_range n x 1 (by omega))
      show zTensor n _ = zTensor n _
      congr 1; funext m
      unfold sliceBlock hexRhsTuple; rw [dif_pos (by dsimp only; omega)]
      congr 1; ext; dsimp only; omega
    have hB : insertBlock n hn ⟨0, by omega⟩ (hexRhsTuple n hn x)
        ((zNAry n hn).tensor (sliceBlock n hn ⟨0, by omega⟩ (hexRhsTuple n hn x))) ⟨1, by omega⟩ =
        x ⟨0, by omega⟩ := by
      unfold insertBlock; rw [dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega)]
      unfold hexRhsTuple; rw [dif_neg (by dsimp only; omega), dif_pos (by dsimp only; omega)]
    have hC : sliceBlock n hn ⟨1, by omega⟩ (hexRhsTuple n hn x) ⟨n - 2, by omega⟩ = ext x n := by
      unfold sliceBlock hexRhsTuple
      rw [dif_pos (by dsimp only; omega), ext_lt x n (by omega)]
      congr 1; ext; dsimp only; omega
    have hD : sliceBlock n hn ⟨1, by omega⟩ (hexRhsTuple n hn x) ⟨n - 2 + 1, by omega⟩ = x ⟨0, by omega⟩ := by
      unfold sliceBlock hexRhsTuple
      rw [dif_neg (by dsimp only; omega), dif_pos (by dsimp only; omega)]
    have hE : ∀ k ∈ Finset.range (n - 1), ext (sliceBlock n hn ⟨0, by omega⟩ x) 0 *
        ext (sliceBlock n hn ⟨0, by omega⟩ x) (k + 1) = ext x (1 + k) * x ⟨0, by omega⟩ := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ext_lt _ _ (by omega), ext_lt _ _ (by omega), ext_lt x _ (by omega), mul_comm]
      unfold sliceBlock
      congr 2 <;> ext <;> dsimp only <;> omega
    rw [hA, hB, hC, hD, Finset.sum_congr rfl hE]
    have h := Finset.sum_range_succ (fun k => ext x (1 + k)) (n - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), show 1 + (n - 1) = n by omega] at h
    rw [h, add_mul, Finset.sum_mul]

theorem part5 : ∀ (n : Nat) (hn : 2 ≤ n),
      ∃ (C : SmallCat) (B : BraidedNAryCat C n hn) (x : Fin n → C.Obj),
        C.comp (B.braid ⟨0, by omega⟩ (swapAdj ⟨0, by omega⟩ x)).hom
          (B.braid ⟨0, by omega⟩ x).hom ≠
        C.eqToHom (congrArg B.tensor (Eq.symm (by
          funext j; dsimp only [swapAdj]
          by_cases h1 : j.val = 0
          · rw [dif_pos h1, dif_neg (by omega), dif_pos rfl]; congr 1; exact Fin.ext h1.symm
          · by_cases h2 : j.val = 1
            · rw [dif_neg h1, dif_pos h2, dif_pos rfl]; congr 1; exact Fin.ext h2.symm
            · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]))) := by
  intro n hn
  refine ⟨ZC, zBr n hn, fun _ => 1, fun h => ?_⟩
  have h' := congrArg Subtype.val h
  rw [zc_val_eqToHom, zc_val_comp] at h'
  change (swapAdj (n := n) ⟨0, by omega⟩ (fun _ => (1 : ℤ))) ⟨0, by omega⟩ *
    (swapAdj (n := n) ⟨0, by omega⟩ (fun _ => (1 : ℤ))) ⟨0 + 1, by omega⟩ + 1 * 1 = 0 at h'
  unfold swapAdj at h'
  split_ifs at h' <;> norm_num at h'

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

def toN2 {C : SmallCat} (M : SemigroupalCat C) : NArySemigroupalCat C 2 (Nat.le_refl 2) where
  tensor x := M.tensor (x 0) (x 1)
  tensorMap f := M.tensorMap (f 0) (f 1)
  tensor_id x := M.tensor_id _ _
  tensor_comp g f := M.tensor_comp _ _ _ _
  assoc i x := match i with
    | ⟨0, _⟩ => M.assoc (x 0) (x 1) (x 2)
  assoc_nat i {x y} f := match i with
    | ⟨0, _⟩ => M.assoc_nat (f 0) (f 1) (f 2)

theorem toN2_coherent {C : SmallCat} (M : SemigroupalCat C) : (toN2 M).Coherent := by
  intro x t0 tMid outerTop innerTop left2 right2 midOuter hStart hTopMid hBot1 hBot2 hEnd
  have h := M.pentagon (x 0) (x 1) (x 2) (x 3)
  change C.comp (M.assoc _ _ _).hom (C.comp (C.id _) (M.assoc _ _ _).hom) =
    C.comp (C.id _) (C.comp (M.tensorMap (C.id _) (C.comp (M.assoc _ _ _).hom (C.id _)))
      (C.comp (C.id _) (C.comp (M.assoc _ _ _).hom (C.comp (C.id _)
        (C.comp (M.tensorMap (M.assoc _ _ _).hom (C.id _)) (C.id _))))))
  simp only [C.id_comp, C.comp_id]
  exact h

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem part1a : ∀ (C : SmallCat) (M : SemigroupalCat C),
      ∃ N : NArySemigroupalCat C 2 (Nat.le_refl 2),
        N.Coherent ∧
        ∀ X Y : C.Obj, N.tensor (fun i => if i.val = 0 then X else Y) = M.tensor X Y :=
  fun _ M => ⟨toN2 M, toN2_coherent M, fun _ _ => rfl⟩

def toB2 {C : SmallCat} (B : BraidedSemigroupalCat C) : BraidedNAryCat C 2 (Nat.le_refl 2) where
  toNArySemigroupalCat := toN2 B.toSemigroupalCat
  coherent := toN2_coherent B.toSemigroupalCat
  braid i x := match i with
    | ⟨0, _⟩ => B.braid (x 0) (x 1)
  braid_nat i {x y} f := match i with
    | ⟨0, _⟩ => B.braid_nat (f 0) (f 1)
  braid_far_comm i j hij x := absurd hij (by have := j.isLt; omega)
  braid_yang_baxter i hi x := absurd hi (by omega)
  hexagon_right x := by
    have h := B.hexagon_right (x 0) (x 1) (x 2)
    change _ = C.comp (C.id _) (C.comp (B.assoc _ _ _).inv (C.comp (C.id _)
      (C.comp (B.tensorMap (C.id _) (C.comp (C.id _) (B.braid _ _).hom))
        (C.comp (B.assoc _ _ _).hom (C.comp (C.id _)
          (C.comp (B.tensorMap (C.comp (C.id _) (C.comp (C.id _) (C.comp (B.braid _ _).hom (C.id _)))) (C.id _))
            (B.assoc _ _ _).inv))))))
    simp only [C.id_comp, C.comp_id]
    exact h
  hexagon_left x := by
    have h := B.hexagon_left (x 0) (x 1) (x 2)
    change _ = C.comp (C.id _) (C.comp (B.assoc _ _ _).hom (C.comp (C.id _)
      (C.comp (B.tensorMap (C.comp (C.comp (C.id _) (C.comp (C.id _) (B.braid _ _).hom)) (C.id _)) (C.id _))
        (C.comp (B.assoc _ _ _).inv (C.comp (C.id _)
          (C.comp (B.tensorMap (C.id _) (C.comp (C.id _) (B.braid _ _).hom))
            (B.assoc _ _ _).hom))))))
    simp only [C.id_comp, C.comp_id]
    exact h

theorem part4a : ∀ (C : SmallCat) (B : BraidedSemigroupalCat C),
      ∃ N : BraidedNAryCat C 2 (Nat.le_refl 2),
        ∀ X Y : C.Obj, N.tensor (fun i => if i.val = 0 then X else Y) = B.tensor X Y :=
  fun _ B => ⟨toB2 B, fun _ _ => rfl⟩

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem hc (C : SmallCat) {A B Z A' B' Z' : C.Obj} {g : C.Hom B Z} {f : C.Hom A B}
    {g' : C.Hom B' Z'} {f' : C.Hom A' B'} (hA : A = A') (hB : B = B') (hZ : Z = Z')
    (hg : HEq g g') (hf : HEq f f') : HEq (C.comp g f) (C.comp g' f') := by
  subst hA hB hZ; cases hg; cases hf; rfl

theorem heL (C : SmallCat) {A B B' : C.Obj} (h : B = B') (f : C.Hom A B) :
    HEq (C.comp (C.eqToHom h) f) f := by
  subst h; exact heq_of_eq (C.id_comp f)

theorem heR (C : SmallCat) {A A' B : C.Obj} (h : A' = A) (f : C.Hom A B) :
    HEq (C.comp f (C.eqToHom h)) f := by
  subst h; exact heq_of_eq (C.comp_id f)

theorem hidL (C : SmallCat) {A B : C.Obj} (f : C.Hom A B) : HEq (C.comp (C.id B) f) f :=
  heq_of_eq (C.id_comp f)

theorem hidR (C : SmallCat) {A B : C.Obj} (f : C.Hom A B) : HEq (C.comp f (C.id A)) f :=
  heq_of_eq (C.comp_id f)

theorem hid (C : SmallCat) {X Y : C.Obj} (h : X = Y) : HEq (C.id X) (C.id Y) := by
  subst h; rfl

theorem htm {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (N : NArySemigroupalCat C n hn)
    {x y x' y' : Fin n → C.Obj} {f : ∀ i, C.Hom (x i) (y i)} {f' : ∀ i, C.Hom (x' i) (y' i)}
    (hx : x = x') (hy : y = y') (h : ∀ i, HEq (f i) (f' i)) :
    HEq (N.tensorMap f) (N.tensorMap f') := by
  subst hx hy
  have : f = f' := funext fun i => eq_of_heq (h i)
  subst this; rfl

theorem hah {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (N : NArySemigroupalCat C n hn)
    (i : Fin (n - 1)) {t t' : Fin (2 * n - 1) → C.Obj} (h : t = t') :
    HEq (N.assoc i t).hom (N.assoc i t').hom := by subst h; rfl

theorem hai {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (N : NArySemigroupalCat C n hn)
    (i : Fin (n - 1)) {t t' : Fin (2 * n - 1) → C.Obj} (h : t = t') :
    HEq (N.assoc i t).inv (N.assoc i t').inv := by subst h; rfl

def pr {α : Type} (X Y : α) : Fin 2 → α := fun i => if i.val = 0 then X else Y

def tr {α : Type} (X Y Z : α) : Fin 3 → α :=
  fun i => if i.val = 0 then X else if i.val = 1 then Y else Z

def qd {α : Type} (W X Y Z : α) : Fin 4 → α :=
  fun i => if i.val = 0 then W else if i.val = 1 then X else if i.val = 2 then Y else Z

def pmap {C : SmallCat} {X1 X2 Y1 Y2 : C.Obj} (f : C.Hom X1 Y1) (g : C.Hom X2 Y2) :
    ∀ i : Fin 2, C.Hom (pr X1 X2 i) (pr Y1 Y2 i) := fun i =>
  match i with
  | ⟨0, _⟩ => f
  | ⟨1, _⟩ => g

theorem pmap_id {C : SmallCat} (X Y : C.Obj) :
    pmap (C.id X) (C.id Y) = fun i => C.id (pr X Y i) := by
  funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

theorem pmap_comp {C : SmallCat} {X1 X2 Y1 Y2 Z1 Z2 : C.Obj}
    (g₁ : C.Hom Y1 Z1) (g₂ : C.Hom Y2 Z2) (f₁ : C.Hom X1 Y1) (f₂ : C.Hom X2 Y2) :
    pmap (C.comp g₁ f₁) (C.comp g₂ f₂) = fun i => C.comp (pmap g₁ g₂ i) (pmap f₁ f₂ i) := by
  funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

def tmap {C : SmallCat} {X1 X2 X3 Y1 Y2 Y3 : C.Obj} (f₁ : C.Hom X1 Y1) (f₂ : C.Hom X2 Y2)
    (f₃ : C.Hom X3 Y3) : ∀ j : Fin 3, C.Hom (tr X1 X2 X3 j) (tr Y1 Y2 Y3 j) := fun j =>
  match j with
  | ⟨0, _⟩ => f₁
  | ⟨1, _⟩ => f₂
  | ⟨2, _⟩ => f₃

theorem fA {C : SmallCat} (N : NArySemigroupalCat C 2 (Nat.le_refl 2)) (X Y Z : C.Obj) :
    pr (N.tensor (pr X Y)) Z =
      insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (tr X Y Z)
        (N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (tr X Y Z))) := by
  funext j; fin_cases j
  · show N.tensor _ = N.tensor _
    congr 1; funext k; fin_cases k <;> rfl
  · rfl

theorem fB {C : SmallCat} (N : NArySemigroupalCat C 2 (Nat.le_refl 2)) (X Y Z : C.Obj) :
    insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (tr X Y Z)
        (N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (tr X Y Z))) =
      pr X (N.tensor (pr Y Z)) := by
  funext j; fin_cases j
  · rfl
  · show N.tensor _ = N.tensor _
    congr 1; funext k; fin_cases k <;> rfl

theorem obA {C : SmallCat} (N : NArySemigroupalCat C 2 (Nat.le_refl 2)) (X Y Z : C.Obj) :
    N.tensor (pr (N.tensor (pr X Y)) Z) =
      N.tensor (insertBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (tr X Y Z)
        (N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨0, by omega⟩ (tr X Y Z)))) := by
  congr 1; funext j; fin_cases j
  · show N.tensor _ = N.tensor _
    congr 1; funext k; fin_cases k <;> rfl
  · rfl

theorem obB {C : SmallCat} (N : NArySemigroupalCat C 2 (Nat.le_refl 2)) (X Y Z : C.Obj) :
    N.tensor (insertBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (tr X Y Z)
        (N.tensor (sliceBlock 2 (Nat.le_refl 2) ⟨1, by omega⟩ (tr X Y Z)))) =
      N.tensor (pr X (N.tensor (pr Y Z))) := by
  congr 1; funext j; fin_cases j
  · rfl
  · show N.tensor _ = N.tensor _
    congr 1; funext k; fin_cases k <;> rfl

def ofN2 {C : SmallCat} (N : NArySemigroupalCat C 2 (Nat.le_refl 2)) (hN : N.Coherent) :
    SemigroupalCat C where
  tensor X Y := N.tensor (pr X Y)
  tensorMap f g := N.tensorMap (pmap f g)
  tensor_id X Y := by rw [pmap_id]; exact N.tensor_id _
  tensor_comp g₁ g₂ f₁ f₂ := by rw [pmap_comp]; exact N.tensor_comp _ _
  assoc X Y Z := C.isoTrans (C.eqToIso (obA N X Y Z))
    (C.isoTrans (N.assoc ⟨0, by omega⟩ (tr X Y Z)) (C.eqToIso (obB N X Y Z)))
  assoc_nat {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    have key := N.assoc_nat ⟨0, by omega⟩ (tmap f₁ f₂ f₃)
    refine eq_of_heq ((?_ : HEq _ _).trans ((heq_of_eq key).trans ?_))
    · refine hc C (obA N _ _ _) (obA N _ _ _) (obB N _ _ _).symm ?_ ?_
      · exact ((heR C _ _).trans (heL C _ _))
      · refine htm N (fA N _ _ _) (fA N _ _ _) ?_
        intro i; fin_cases i
        · refine HEq.symm ((ibm_eq 2 _ _ _ _ _ rfl).trans ?_)
          refine htm N ?_ ?_ ?_
          · funext k; fin_cases k <;> rfl
          · funext k; fin_cases k <;> rfl
          · intro k; fin_cases k <;> rfl
        · exact HEq.symm (ibm_gt 2 _ _ _ _ _ (by decide))
    · refine hc C (obA N _ _ _).symm (obB N _ _ _) (obB N _ _ _) ?_ ?_
      · refine htm N (fB N _ _ _) (fB N _ _ _) ?_
        intro i; fin_cases i
        · exact ibm_lt 2 _ _ _ _ _ (by decide)
        · refine (ibm_eq 2 _ _ _ _ _ rfl).trans ?_
          refine htm N ?_ ?_ ?_
          · funext k; fin_cases k <;> rfl
          · funext k; fin_cases k <;> rfl
          · intro k; fin_cases k <;> rfl
      · exact ((heR C _ _).trans (heL C _ _)).symm
  pentagon W X Y Z := by
    have Coh := hN (qd W X Y Z)
    dsimp only at Coh
    refine eq_of_heq ((?_ : HEq _ _).trans ((heq_of_eq Coh).trans ?_))
    · refine hc C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) ?_ ?_
      · exact ((heR C _ _).trans (heL C _ _)).trans (hah N _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))))
      · exact ((heR C _ _).trans (heL C _ _)).trans ((hah N _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))).trans (heL C _ _).symm)
    · refine (heL C _ _).trans ?_
      refine hc C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) ?_ ?_
      · refine htm N (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))) (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))) ?_
        intro i; fin_cases i
        · exact (ibm_lt 2 _ _ _ _ _ (by decide)).trans (hid C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))))
        · refine (ibm_eq 2 _ _ _ _ _ rfl).trans ?_
          refine (hidR C _).trans ((hah N _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))).trans ((heR C _ _).trans (heL C _ _)).symm)
      · refine (heL C _ _).trans ?_
        refine hc C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) ?_ ?_
        · exact (hah N _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))).trans ((heR C _ _).trans (heL C _ _)).symm
        · refine (heL C _ _).trans ((heR C _ _).trans ?_)
          refine htm N (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))) (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))) ?_
          intro i; fin_cases i
          · refine (ibm_eq 2 _ _ _ _ _ rfl).trans ?_
            exact (hah N _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))).trans ((heR C _ _).trans (heL C _ _)).symm
          · exact (ibm_gt 2 _ _ _ _ _ (by decide)).trans (hid C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))))

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem part1b : ∀ (C : SmallCat) (N : NArySemigroupalCat C 2 (Nat.le_refl 2)), N.Coherent →
      ∃ M : SemigroupalCat C,
        ∀ X Y : C.Obj, M.tensor X Y = N.tensor (fun i => if i.val = 0 then X else Y) :=
  fun _ N hN => ⟨ofN2 N hN, fun _ _ => rfl⟩

theorem hbh {C : SmallCat} (N : BraidedNAryCat C 2 (Nat.le_refl 2))
    (i : Fin (2 - 1)) {t t' : Fin 2 → C.Obj} (h : t = t') :
    HEq (N.braid i t).hom (N.braid i t').hom := by subst h; rfl

theorem fS {C : SmallCat} (X Y : C.Obj) :
    swapAdj (n := 2) ⟨0, by omega⟩ (pr X Y) = pr Y X := by
  funext j; fin_cases j <;> rfl

def ofB2 {C : SmallCat} (N : BraidedNAryCat C 2 (Nat.le_refl 2)) : BraidedSemigroupalCat C where
  toSemigroupalCat := ofN2 N.toNArySemigroupalCat N.coherent
  braid X Y := C.isoTrans (N.braid ⟨0, by omega⟩ (pr X Y)) (C.eqToIso (congrArg N.tensor (fS X Y)))
  braid_nat {X₁ X₂ Y₁ Y₂} f₁ f₂ := by
    have key := N.braid_nat ⟨0, by omega⟩ (pmap f₁ f₂)
    refine eq_of_heq ((?_ : HEq _ _).trans ((heq_of_eq key).trans ?_))
    · exact hc C rfl rfl (congrArg N.tensor (fS _ _)).symm (heL C _ _) HEq.rfl
    · refine hc C rfl (congrArg N.tensor (fS _ _)) (congrArg N.tensor (fS _ _)) ?_ (heL C _ _).symm
      refine htm N.toNArySemigroupalCat (fS _ _) (fS _ _) ?_
      intro i; fin_cases i
      · exact sam_i _ _ _ rfl
      · exact sam_i1 _ _ _ rfl
  hexagon_right X Y Z := by
    have Hx := N.hexagon_right (tr X Y Z)
    refine eq_of_heq ((?_ : HEq _ _).trans ((heq_of_eq Hx).trans ?_))
    · exact (heL C _ _).trans (hbh N _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))))
    · refine (heL C _ _).trans ?_
      refine hc C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) ?_ ?_
      · exact (hai N.toNArySemigroupalCat _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))).trans ((heL C _ _).trans (heR C _ _)).symm
      · refine (heL C _ _).trans ?_
        refine hc C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) ?_ ?_
        · refine htm N.toNArySemigroupalCat (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))) (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))) ?_
          intro i; fin_cases i
          · exact (ibm_lt 2 _ _ _ _ _ (by decide)).trans (hid C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))))
          · refine (ibm_eq 2 _ _ _ _ _ rfl).trans ?_
            exact (heL C _ _).trans ((hbh N _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))).trans (heL C _ _).symm)
        · refine hc C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) ?_ ?_
          · exact (hah N.toNArySemigroupalCat _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))).trans ((heR C _ _).trans (heL C _ _)).symm
          · refine (heL C _ _).trans ?_
            refine hc C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) ?_ ?_
            · refine htm N.toNArySemigroupalCat (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))) (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))) ?_
              intro i; fin_cases i
              · refine (ibm_eq 2 _ _ _ _ _ rfl).trans ?_
                refine (heL C _ _).trans ((heL C _ _).trans ((heR C _ _).trans ?_))
                exact (hbh N _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))).trans (heL C _ _).symm
              · exact (ibm_gt 2 _ _ _ _ _ (by decide)).trans (hid C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))))
            · exact (hai N.toNArySemigroupalCat _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))).trans ((heL C _ _).trans (heR C _ _)).symm
  hexagon_left X Y Z := by
    have Hx := N.hexagon_left (tr X Y Z)
    refine eq_of_heq ((?_ : HEq _ _).trans ((heq_of_eq Hx).trans ?_))
    · exact (heL C _ _).trans (hbh N _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))))
    · refine (heL C _ _).trans ?_
      refine hc C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) ?_ ?_
      · exact (hah N.toNArySemigroupalCat _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))).trans ((heR C _ _).trans (heL C _ _)).symm
      · refine (heL C _ _).trans ?_
        refine hc C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) ?_ ?_
        · refine htm N.toNArySemigroupalCat (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))) (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))) ?_
          intro i; fin_cases i
          · refine (ibm_eq 2 _ _ _ _ _ rfl).trans ?_
            refine (heR C _ _).trans ((heL C _ _).trans ((heL C _ _).trans ?_))
            exact (hbh N _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))).trans (heL C _ _).symm
          · exact (ibm_gt 2 _ _ _ _ _ (by decide)).trans (hid C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))))
        · refine hc C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) ?_ ?_
          · exact (hai N.toNArySemigroupalCat _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))).trans ((heL C _ _).trans (heR C _ _)).symm
          · refine (heL C _ _).trans ?_
            refine hc C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))) ?_ ?_
            · refine htm N.toNArySemigroupalCat (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))) (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl))) ?_
              intro i; fin_cases i
              · exact (ibm_lt 2 _ _ _ _ _ (by decide)).trans (hid C (by first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))))
              · refine (ibm_eq 2 _ _ _ _ _ rfl).trans ?_
                exact (heL C _ _).trans ((hbh N _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))).trans (heL C _ _).symm)
            · exact (hah N.toNArySemigroupalCat _ (by funext j; fin_cases j <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext k; fin_cases k <;> first | rfl | (show N.tensor _ = N.tensor _; congr 1; funext l; fin_cases l <;> rfl)))).trans ((heR C _ _).trans (heL C _ _)).symm

theorem part4b : ∀ (C : SmallCat) (N : BraidedNAryCat C 2 (Nat.le_refl 2)),
      ∃ B : BraidedSemigroupalCat C,
        ∀ X Y : C.Obj, B.tensor X Y = N.tensor (fun i => if i.val = 0 then X else Y) :=
  fun _ N => ⟨ofB2 N, fun _ _ => rfl⟩

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem arity_add (n k₁ k₂ : Nat) : arity n (k₁ + k₂) = arity n k₁ + k₂ * (n - 1) := by
  unfold arity; rw [Nat.add_mul]; omega

theorem ofFn_splice {α : Type} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → α) (v : α) :
    List.ofFn (spliceAt n k₁ k₂ i x v) =
      (List.ofFn x).take i.val ++ v :: (List.ofFn x).drop (i.val + arity n k₂) := by
  have hi := i.isLt
  have ha := arity_add n k₁ k₂
  have hk : arity n k₂ = k₂ * (n - 1) + 1 := rfl
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_take, List.length_cons,
      List.length_drop]
    omega
  · intro j h1 h2
    simp only [List.length_ofFn] at h1
    rw [List.getElem_ofFn]
    unfold spliceAt
    by_cases hj : j < i.val
    · rw [dif_pos hj, List.getElem_append_left (by simp; omega)]
      simp
    · rw [dif_neg hj, List.getElem_append_right (by simp; omega)]
      by_cases hj2 : j = i.val
      · rw [dif_pos hj2]
        have : j - min i.val (arity n (k₁ + k₂)) = 0 := by omega
        simp only [List.length_take, List.length_ofFn, this, List.getElem_cons_zero]
      · rw [dif_neg hj2]
        have : j - min i.val (arity n (k₁ + k₂)) = (j - i.val - 1) + 1 := by omega
        simp only [List.length_take, List.length_ofFn, this, List.getElem_cons_succ,
          List.getElem_drop, List.getElem_ofFn]
        congr 1; ext; simp only; omega

theorem ofFn_sub {α : Type} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → α) :
    List.ofFn (subBlock n k₁ k₂ i x) = ((List.ofFn x).drop i.val).take (arity n k₂) := by
  have hi := i.isLt
  have ha := arity_add n k₁ k₂
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, List.length_drop]
    have hk : arity n k₂ = k₂ * (n - 1) + 1 := rfl
    omega
  · intro j h1 h2
    simp [subBlock]

structure Wd (C : SmallCat) (n : Nat) where
  m : Nat
  l : List C.Obj
  h : l.length = arity n m

theorem Wd.ext' {C : SmallCat} {n : Nat} {a b : Wd C n} (h1 : a.m = b.m) (h2 : a.l = b.l) :
    a = b := by
  cases a; cases b; simp only at h1 h2; subst h1 h2; rfl

theorem len_flat {C : SmallCat} {n : Nat} (L : List (Wd C n)) :
    (L.map Wd.l).flatten.length = (L.map Wd.m).sum * (n - 1) + L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, ih, List.sum_cons,
      List.length_cons, a.h, arity, Nat.add_mul]
    omega

def sprod {C : SmallCat} (n k : Nat) (x : Fin (arity n k) → Wd C n) : Wd C n where
  m := k + ((List.ofFn x).map Wd.m).sum
  l := ((List.ofFn x).map Wd.l).flatten
  h := by
    rw [len_flat, List.length_ofFn]; unfold arity; rw [Nat.add_mul]; omega

theorem sprod_strict {C : SmallCat} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → Wd C n) :
    sprod n k₁ (spliceAt n k₁ k₂ i x (sprod n k₂ (subBlock n k₁ k₂ i x))) = sprod n (k₁ + k₂) x := by
  have hL : List.ofFn x = (List.ofFn x).take i.val ++ ((List.ofFn x).drop i.val).take (arity n k₂) ++
      (List.ofFn x).drop (i.val + arity n k₂) := by
    rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
  apply Wd.ext'
  · simp only [sprod, ofFn_splice, ofFn_sub, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons]
    conv_rhs => rw [hL]
    simp only [List.map_append, List.sum_append]
    omega
  · simp only [sprod, ofFn_splice, ofFn_sub, List.map_append, List.map_cons, List.flatten_append,
      List.flatten_cons]
    conv_rhs => rw [hL]
    simp only [List.map_append, List.flatten_append, List.append_assoc]

theorem sprod_unit {C : SmallCat} (n : Nat) (w : Wd C n) : sprod n 0 (fun _ => w) = w := by
  apply Wd.ext'
  · simp [sprod, arity]
  · simp [sprod, arity]

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

def PL {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K : Nat)
    (L : List C.Obj) (h : L.length = arity n K) : C.Obj :=
  U.prod K (fun i => L[i.val]'(by rw [h]; exact i.isLt))

theorem PL_congr {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn)
    {K K' : Nat} {L L' : List C.Obj} (hK : K = K') (hL : L = L') (h : L.length = arity n K)
    (h' : L'.length = arity n K') : PL U K L h = PL U K' L' h' := by
  subst hK hL; rfl

theorem hpm {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) {k : Nat}
    {x y x' y' : Fin (arity n k) → C.Obj} {f : ∀ i, C.Hom (x i) (y i)}
    {f' : ∀ i, C.Hom (x' i) (y' i)} (hx : x = x') (hy : y = y') (h : ∀ i, HEq (f i) (f' i)) :
    HEq (U.prodMap k f) (U.prodMap k f') := by
  subst hx hy
  have : f = f' := funext fun i => eq_of_heq (h i)
  subst this; rfl

theorem eqToHom_self (C : SmallCat) {X : C.Obj} (h : X = X) : C.eqToHom h = C.id X := rfl

theorem eqToHom_trans (C : SmallCat) {X Y Z : C.Obj} (h1 : X = Y) (h2 : Y = Z) :
    C.comp (C.eqToHom h2) (C.eqToHom h1) = C.eqToHom (h1.trans h2) := by
  subst h1 h2; exact C.id_comp _

theorem heq_eqToHom_id (C : SmallCat) {X Y Z : C.Obj} (h : X = Y) (h' : Z = Z) (hXZ : X = Z) :
    HEq (C.eqToHom h) (C.id Z) := by
  subst h hXZ; rfl

def pmFam {C : SmallCat} (A Cc : List C.Obj) {X Y : C.Obj} (g : C.Hom X Y) (j : Nat)
    (h1 : j < (A ++ X :: Cc).length) (h2 : j < (A ++ Y :: Cc).length) :
    C.Hom ((A ++ X :: Cc)[j]) ((A ++ Y :: Cc)[j]) :=
  if hj : j = A.length then
    C.comp (C.eqToHom (by subst hj; simp)) (C.comp g (C.eqToHom (by subst hj; simp)))
  else C.eqToHom (by
    rcases Nat.lt_or_gt_of_ne hj with h | h
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [List.length_append, List.length_cons] at h1
      rw [List.getElem_cons, List.getElem_cons, dif_neg (by omega), dif_neg (by omega)])

theorem pmFam_at {C : SmallCat} (A Cc : List C.Obj) {X Y : C.Obj} (g : C.Hom X Y) (j : Nat)
    (h1 : j < (A ++ X :: Cc).length) (h2 : j < (A ++ Y :: Cc).length) (hj : j = A.length) :
    HEq (pmFam A Cc g j h1 h2) g := by
  unfold pmFam; rw [dif_pos hj]
  exact (heL C _ _).trans (heR C _ _)

theorem pmFam_ne {C : SmallCat} (A Cc : List C.Obj) {X Y : C.Obj} (g : C.Hom X Y) (j : Nat)
    (h1 : j < (A ++ X :: Cc).length) (h2 : j < (A ++ Y :: Cc).length) (hj : j ≠ A.length) :
    IsE C (pmFam A Cc g j h1 h2) := by
  unfold pmFam; rw [dif_neg hj]; exact isE_eqToHom C _

theorem len_mid {α : Type} (A Cc : List α) (X Y : α) :
    (A ++ X :: Cc).length = (A ++ Y :: Cc).length := by simp

def PMat {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K : Nat)
    (A Cc : List C.Obj) {X Y : C.Obj} (g : C.Hom X Y) (h1 : (A ++ X :: Cc).length = arity n K)
    (h2 : (A ++ Y :: Cc).length = arity n K) :
    C.Hom (PL U K (A ++ X :: Cc) h1) (PL U K (A ++ Y :: Cc) h2) :=
  U.prodMap K (fun i => pmFam A Cc g i.val (by rw [h1]; exact i.isLt) (by rw [h2]; exact i.isLt))

theorem PMat_comp {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K : Nat)
    (A Cc : List C.Obj) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y)
    (h1 : (A ++ X :: Cc).length = arity n K) (h2 : (A ++ Y :: Cc).length = arity n K)
    (h3 : (A ++ Z :: Cc).length = arity n K) :
    C.comp (PMat U K A Cc g h2 h3) (PMat U K A Cc f h1 h2) = PMat U K A Cc (C.comp g f) h1 h3 := by
  unfold PMat
  refine (U.prod_comp K _ _).symm.trans ?_
  congr 1; funext i
  unfold pmFam
  by_cases hj : i.val = A.length
  · rw [dif_pos hj, dif_pos hj, dif_pos hj]
    simp only [C.comp_assoc]; congr 2
    rw [← C.comp_assoc (C.eqToHom _), eqToHom_trans, eqToHom_self, C.id_comp]
  · rw [dif_neg hj, dif_neg hj, dif_neg hj, eqToHom_trans]

theorem PMat_id {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K : Nat)
    (A Cc : List C.Obj) (X : C.Obj) (h1 : (A ++ X :: Cc).length = arity n K) :
    PMat U K A Cc (C.id X) h1 h1 = C.id _ := by
  unfold PMat
  have : (fun i : Fin (arity n K) => pmFam A Cc (C.id X) i.val (by rw [h1]; exact i.isLt)
      (by rw [h1]; exact i.isLt)) = fun i => C.id _ := by
    funext i; unfold pmFam
    by_cases hj : i.val = A.length
    · rw [dif_pos hj, C.id_comp, eqToHom_trans]; rfl
    · rw [dif_neg hj]; rfl
  rw [this]; exact U.prod_id K _

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem CL_hA {C : SmallCat} {n : Nat} (K : Nat) (A Cc : List C.Obj) (V : C.Obj)
    (h1 : (A ++ V :: Cc).length = arity n K) : A.length < arity n K := by
  rw [← h1]; simp

theorem CL_hz {C : SmallCat} {n : Nat} (K k2 : Nat) (A B Cc : List C.Obj)
    (h2 : (A ++ B ++ Cc).length = arity n (K + k2)) (j : Fin (arity n (K + k2))) :
    j.val < (A ++ B ++ Cc).length := by rw [h2]; exact j.isLt

theorem CL_e1 {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K k2 : Nat)
    (A B Cc : List C.Obj) (hB : B.length = arity n k2)
    (h1 : (A ++ PL U k2 B hB :: Cc).length = arity n K)
    (h2 : (A ++ B ++ Cc).length = arity n (K + k2)) :
    PL U K (A ++ PL U k2 B hB :: Cc) h1 =
      U.prod K (spliceAt n K k2 ⟨A.length, CL_hA K A Cc _ h1⟩
        (fun j => (A ++ B ++ Cc)[j.val]'(CL_hz K k2 A B Cc h2 j))
        (U.prod k2 (subBlock n K k2 ⟨A.length, CL_hA K A Cc _ h1⟩
          (fun j => (A ++ B ++ Cc)[j.val]'(CL_hz K k2 A B Cc h2 j))))) := by
  have hl1 : A.length + 1 + Cc.length = arity n K := by rw [← h1]; simp; omega
  have hl2 : A.length + B.length + Cc.length = arity n (K + k2) := by rw [← h2]; simp; omega
  have hk : arity n k2 = k2 * (n - 1) + 1 := rfl
  have ha := arity_add n K k2
  refine congrArg (U.prod K) ?_
  funext j
  have hj := j.isLt
  unfold spliceAt
  dsimp only
  by_cases c1 : j.val < A.length
  · rw [dif_pos c1]
    rw [List.getElem_append_left (by first | omega | (simp only [List.length_append, List.length_cons]; omega)), List.getElem_append_left (by first | omega | (simp only [List.length_append, List.length_cons]; omega)),
      List.getElem_append_left (by first | omega | (simp only [List.length_append, List.length_cons]; omega))]
  · by_cases c2 : j.val = A.length
    · rw [dif_neg c1, dif_pos c2]
      rw [List.getElem_append_right (by first | omega | (simp only [List.length_append, List.length_cons]; omega))]
      simp only [c2, Nat.sub_self, List.getElem_cons_zero]
      refine congrArg (U.prod k2) ?_
      funext m
      have hm := m.isLt
      unfold subBlock; dsimp only
      rw [List.getElem_append_left (by first | omega | (simp only [List.length_append, List.length_cons]; omega)), List.getElem_append_right (by omega)]
      congr 1; simp
    · rw [dif_neg c1, dif_neg c2]
      rw [List.getElem_append_right (by first | omega | (simp only [List.length_append, List.length_cons]; omega)), List.getElem_append_right (by first | omega | (simp only [List.length_append, List.length_cons]; omega))]
      obtain ⟨t, ht⟩ : ∃ t, j.val - A.length = t + 1 := ⟨j.val - A.length - 1, by omega⟩
      simp only [ht, List.getElem_cons_succ, List.length_append]
      congr 1; omega

def CL {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K k2 : Nat)
    (A B Cc : List C.Obj) (hB : B.length = arity n k2)
    (h1 : (A ++ PL U k2 B hB :: Cc).length = arity n K)
    (h2 : (A ++ B ++ Cc).length = arity n (K + k2)) :
    C.Iso (PL U K (A ++ PL U k2 B hB :: Cc) h1) (PL U (K + k2) (A ++ B ++ Cc) h2) :=
  C.isoTrans (C.eqToIso (CL_e1 U K k2 A B Cc hB h1 h2))
    (U.compIso K k2 ⟨A.length, CL_hA K A Cc _ h1⟩
      (fun j => (A ++ B ++ Cc)[j.val]'(CL_hz K k2 A B Cc h2 j)))

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

def lt {α : Type} (n : Nat) (L : List α) (k : Nat) (h : L.length = arity n k) :
    Fin (arity n k) → α := fun j => L[j.val]'(by rw [h]; exact j.isLt)

theorem lt_heq {α : Type} (n : Nat) {L L' : List α} {k k' : Nat} (hL : L = L') (hk : k = k')
    (h : L.length = arity n k) (h' : L'.length = arity n k') : HEq (lt n L k h) (lt n L' k' h') := by
  subst hL hk; rfl

theorem spl_lt {α : Type} (n K k2 : Nat) (A B Cc : List α) (v : α) (p : Fin (arity n K))
    (hp : p.val = A.length) (hB : B.length = arity n k2)
    (h2 : (A ++ B ++ Cc).length = arity n (K + k2)) (h1 : (A ++ v :: Cc).length = arity n K) :
    spliceAt n K k2 p (lt n (A ++ B ++ Cc) (K + k2) h2) v = lt n (A ++ v :: Cc) K h1 := by
  have hl1 : A.length + 1 + Cc.length = arity n K := by rw [← h1]; simp; omega
  have hk : arity n k2 = k2 * (n - 1) + 1 := rfl
  have ha := arity_add n K k2
  funext j
  have hj := j.isLt
  unfold spliceAt lt
  dsimp only
  by_cases c1 : j.val < p.val
  · rw [dif_pos c1]
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
  · by_cases c2 : j.val = p.val
    · rw [dif_neg c1, dif_pos c2]
      rw [List.getElem_append_right (by omega)]
      simp only [c2, hp, Nat.sub_self, List.getElem_cons_zero]
    · rw [dif_neg c1, dif_neg c2]
      rw [List.getElem_append_right (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      obtain ⟨t, ht⟩ : ∃ t, j.val - A.length = t + 1 := ⟨j.val - A.length - 1, by omega⟩
      simp only [ht, List.getElem_cons_succ, List.length_append]
      congr 1; omega

theorem sub_lt {α : Type} (n K k2 : Nat) (A B Cc : List α) (p : Fin (arity n K))
    (hp : p.val = A.length) (hB : B.length = arity n k2)
    (h2 : (A ++ B ++ Cc).length = arity n (K + k2)) :
    subBlock n K k2 p (lt n (A ++ B ++ Cc) (K + k2) h2) = lt n B k2 hB := by
  funext m
  have hm := m.isLt
  unfold subBlock lt; dsimp only
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  congr 1; omega

theorem spl_lt2 {α : Type} (n K k2 : Nat) (x : Fin (arity n (K + k2)) → α) (L A B Cc : List α)
    (h2 : L.length = arity n (K + k2)) (hx : x = lt n L (K + k2) h2) (hL : L = A ++ B ++ Cc)
    (v : α) (p : Fin (arity n K)) (hp : p.val = A.length) (hB : B.length = arity n k2)
    (h1 : (A ++ v :: Cc).length = arity n K) :
    spliceAt n K k2 p x v = lt n (A ++ v :: Cc) K h1 := by
  subst hx hL; exact spl_lt n K k2 A B Cc v p hp hB h2 h1

theorem sub_lt2 {α : Type} (n K k2 : Nat) (x : Fin (arity n (K + k2)) → α) (L A B Cc : List α)
    (h2 : L.length = arity n (K + k2)) (hx : x = lt n L (K + k2) h2) (hL : L = A ++ B ++ Cc)
    (p : Fin (arity n K)) (hp : p.val = A.length) (hB : B.length = arity n k2) :
    subBlock n K k2 p x = lt n B k2 hB := by
  subst hx hL; exact sub_lt n K k2 A B Cc p hp hB h2

theorem lt_re {α : Type} (n : Nat) (L : List α) (k k' : Nat) (h : L.length = arity n k)
    (h' : L.length = arity n k') (p : ∀ m : Fin (arity n k'), m.val < arity n k) :
    (fun m : Fin (arity n k') => lt n L k h ⟨m.val, p m⟩) = lt n L k' h' := rfl

theorem PL_eq {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K : Nat)
    (L : List C.Obj) (h : L.length = arity n K) : PL U K L h = U.prod K (lt n L K h) := rfl

theorem flt_heq {α : Type} (n : Nat) {L L' : List α} {k k' : Nat} (hL : L = L') (hk : k = k')
    (p : ∀ i : Fin (arity n k), i.val < L.length) (h' : L'.length = arity n k') :
    HEq (fun i : Fin (arity n k) => L[i.val]'(p i)) (lt n L' k' h') := by
  subst hL hk; rfl

theorem lt_congr {α : Type} (n : Nat) {L L' : List α} {k : Nat} (hL : L = L')
    (h : L.length = arity n k) (h' : L'.length = arity n k) : lt n L k h = lt n L' k h' := by
  subst hL; rfl

theorem hci {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn)
    {k1 k2 k1' k2' : Nat} {i : Fin (arity n k1)} {i' : Fin (arity n k1')}
    {x : Fin (arity n (k1 + k2)) → C.Obj} {x' : Fin (arity n (k1' + k2')) → C.Obj}
    (h1 : k1 = k1') (h2 : k2 = k2') (hi : i.val = i'.val) (hx : HEq x x') :
    HEq (U.compIso k1 k2 i x).hom (U.compIso k1' k2' i' x').hom := by
  subst h1 h2
  have : i = i' := Fin.ext hi
  subst this; cases hx; rfl

theorem hprod {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn)
    {k k' : Nat} {x : Fin (arity n k) → C.Obj} {x' : Fin (arity n k') → C.Obj}
    (h : k = k') (hx : HEq x x') : U.prod k x = U.prod k' x' := by
  subst h; cases hx; rfl

theorem CL_heq {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K k2 : Nat)
    (A B Cc : List C.Obj) (hB : B.length = arity n k2)
    (h1 : (A ++ PL U k2 B hB :: Cc).length = arity n K)
    (h2 : (A ++ B ++ Cc).length = arity n (K + k2)) :
    HEq (CL U K k2 A B Cc hB h1 h2).hom
      (U.compIso K k2 ⟨A.length, CL_hA K A Cc _ h1⟩ (lt n (A ++ B ++ Cc) (K + k2) h2)).hom :=
  heR C _ _

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem LP {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K k2 k3 : Nat)
    (A B1 M B2 E : List C.Obj) (hB1 : B1.length = arity n k2) (hB2 : B2.length = arity n k3)
    (hK : (A ++ PL U k2 B1 hB1 :: (M ++ PL U k3 B2 hB2 :: E)).length = arity n K) :
    HEq (C.comp (CL U (K + k2) k3 (A ++ B1 ++ M) B2 E hB2 (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)).hom
          (C.comp (C.eqToHom (PL_congr U rfl (by simp <;> omega) _ _))
            (CL U K k2 A B1 (M ++ PL U k3 B2 hB2 :: E) hB1 hK (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)).hom))
      (C.comp (CL U (K + k3) k2 A B1 (M ++ B2 ++ E) hB1 (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)).hom
          (C.comp (C.eqToHom (PL_congr U rfl (by simp <;> omega) _ _))
            (CL U K k3 (A ++ PL U k2 B1 hB1 :: M) B2 E hB2 (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)).hom)) := by
  have hl : A.length + 1 + M.length + 1 + E.length = arity n K := by
    rw [← hK]; simp; omega
  have hk2 : arity n k2 = k2 * (n - 1) + 1 := rfl
  have hk3 : arity n k3 = k3 * (n - 1) + 1 := rfl
  have a12 := arity_add n K k2
  have a13 := arity_add n K k3
  have a123 := arity_add n (K + k2) k3
  have a132 := arity_add n (K + k3) k2
  have hX : (A ++ B1 ++ M ++ B2 ++ E).length = arity n (K + k2 + k3) := by
    simp only [List.length_append]; omega
  have ax := U.comp_assoc_parallel K k2 k3 ⟨A.length, by omega⟩ ⟨A.length + 1 + M.length, by omega⟩
    (by simp only; omega) (lt n (A ++ B1 ++ M ++ B2 ++ E) (K + k2 + k3) hX)
  dsimp only at ax
  have hX2 : (A ++ B1 ++ M ++ B2 ++ E).length = arity n (K + k3 + k2) := by
    simp only [List.length_append]; omega
  refine HEq.trans ?_ ((heq_of_eq ax).trans ?_)
  · refine hc C ?_ ?_ rfl ?_ ?_
    · refine hprod U rfl ?_
      rw [sub_lt2 n (K + k3) k2 (fun m : Fin (arity n (K + k3 + k2)) => lt n (A ++ B1 ++ M ++ B2 ++ E) (K + k2 + k3) hX ⟨m.val, by have := m.isLt; rw [show K + k2 + k3 = K + k3 + k2 by omega]; exact this⟩) (A ++ B1 ++ M ++ B2 ++ E) A B1 (M ++ B2 ++ E) hX2 rfl (by simp <;> omega) _ rfl hB1]
      rw [spl_lt2 n (K + k3) k2 (fun m : Fin (arity n (K + k3 + k2)) => lt n (A ++ B1 ++ M ++ B2 ++ E) (K + k2 + k3) hX ⟨m.val, by have := m.isLt; rw [show K + k2 + k3 = K + k3 + k2 by omega]; exact this⟩) (A ++ B1 ++ M ++ B2 ++ E) A B1 (M ++ B2 ++ E) hX2 rfl (by simp <;> omega) _ _ rfl hB1 (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      rw [sub_lt2 n K k3 _ (A ++ U.prod k2 (lt n B1 k2 hB1) :: (M ++ B2 ++ E)) (A ++ U.prod k2 (lt n B1 k2 hB1) :: M) B2 E (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) rfl (by simp <;> omega) _ (by simp <;> omega) hB2]
      rw [spl_lt2 n K k3 _ (A ++ U.prod k2 (lt n B1 k2 hB1) :: (M ++ B2 ++ E)) (A ++ U.prod k2 (lt n B1 k2 hB1) :: M) B2 E (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) rfl (by simp <;> omega) _ _ (by simp <;> omega) hB2 (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      first | exact flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm | exact lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm
    · refine hprod U rfl ?_
      rw [sub_lt2 n (K + k2) k3 _ (A ++ B1 ++ M ++ B2 ++ E) (A ++ B1 ++ M) B2 E hX rfl rfl _ (by simp; omega) hB2]
      rw [spl_lt2 n (K + k2) k3 _ (A ++ B1 ++ M ++ B2 ++ E) (A ++ B1 ++ M) B2 E hX rfl rfl _ _ (by simp; omega) hB2 (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      first | exact flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm | exact lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm
    · exact (CL_heq U _ _ _ _ _ _ _ _).trans (hci U rfl rfl (by simp; omega) HEq.rfl)
    · refine (heL C _ _).trans ((CL_heq U _ _ _ _ _ _ _ _).trans ((hci U rfl rfl rfl ?_).trans (heR C _ _).symm))
      rw [sub_lt2 n (K + k2) k3 _ (A ++ B1 ++ M ++ B2 ++ E) (A ++ B1 ++ M) B2 E hX rfl rfl _ (by simp; omega) hB2]
      rw [spl_lt2 n (K + k2) k3 _ (A ++ B1 ++ M ++ B2 ++ E) (A ++ B1 ++ M) B2 E hX rfl rfl _ _ (by simp; omega) hB2 (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      first | exact flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm | exact lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm
  · refine (heL C _ _).trans ?_
    refine hc C ?_ ?_ ?_ ?_ ?_
    · refine hprod U rfl ?_
      rw [sub_lt2 n (K + k3) k2 (fun m : Fin (arity n (K + k3 + k2)) => lt n (A ++ B1 ++ M ++ B2 ++ E) (K + k2 + k3) hX ⟨m.val, by have := m.isLt; rw [show K + k2 + k3 = K + k3 + k2 by omega]; exact this⟩) (A ++ B1 ++ M ++ B2 ++ E) A B1 (M ++ B2 ++ E) hX2 rfl (by simp <;> omega) _ rfl hB1]
      rw [spl_lt2 n (K + k3) k2 (fun m : Fin (arity n (K + k3 + k2)) => lt n (A ++ B1 ++ M ++ B2 ++ E) (K + k2 + k3) hX ⟨m.val, by have := m.isLt; rw [show K + k2 + k3 = K + k3 + k2 by omega]; exact this⟩) (A ++ B1 ++ M ++ B2 ++ E) A B1 (M ++ B2 ++ E) hX2 rfl (by simp <;> omega) _ _ rfl hB1 (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      rw [sub_lt2 n K k3 _ (A ++ U.prod k2 (lt n B1 k2 hB1) :: (M ++ B2 ++ E)) (A ++ U.prod k2 (lt n B1 k2 hB1) :: M) B2 E (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) rfl (by simp <;> omega) _ (by simp <;> omega) hB2]
      rw [spl_lt2 n K k3 _ (A ++ U.prod k2 (lt n B1 k2 hB1) :: (M ++ B2 ++ E)) (A ++ U.prod k2 (lt n B1 k2 hB1) :: M) B2 E (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) rfl (by simp <;> omega) _ _ (by simp <;> omega) hB2 (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      first | exact flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm | exact lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm
    · refine hprod U rfl ?_
      rw [sub_lt2 n (K + k3) k2 (fun m : Fin (arity n (K + k3 + k2)) => lt n (A ++ B1 ++ M ++ B2 ++ E) (K + k2 + k3) hX ⟨m.val, by have := m.isLt; rw [show K + k2 + k3 = K + k3 + k2 by omega]; exact this⟩) (A ++ B1 ++ M ++ B2 ++ E) A B1 (M ++ B2 ++ E) hX2 rfl (by simp <;> omega) _ rfl hB1]
      rw [spl_lt2 n (K + k3) k2 (fun m : Fin (arity n (K + k3 + k2)) => lt n (A ++ B1 ++ M ++ B2 ++ E) (K + k2 + k3) hX ⟨m.val, by have := m.isLt; rw [show K + k2 + k3 = K + k3 + k2 by omega]; exact this⟩) (A ++ B1 ++ M ++ B2 ++ E) A B1 (M ++ B2 ++ E) hX2 rfl (by simp <;> omega) _ _ rfl hB1 (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      first | exact flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm | exact lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm
    · exact hprod U rfl (lt_heq n (by simp <;> omega) rfl hX2 (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega))
    · exact (hci U rfl rfl rfl (lt_heq n (by simp <;> omega) rfl hX2 (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega))).trans (CL_heq U _ _ _ _ _ _ _ _).symm
    · refine (hci U rfl rfl (by simp <;> omega) ?_).trans ((CL_heq U _ _ _ _ _ _ _ _).symm.trans (heL C _ _).symm)
      rw [sub_lt2 n (K + k3) k2 (fun m : Fin (arity n (K + k3 + k2)) => lt n (A ++ B1 ++ M ++ B2 ++ E) (K + k2 + k3) hX ⟨m.val, by have := m.isLt; rw [show K + k2 + k3 = K + k3 + k2 by omega]; exact this⟩) (A ++ B1 ++ M ++ B2 ++ E) A B1 (M ++ B2 ++ E) hX2 rfl (by simp <;> omega) _ rfl hB1]
      rw [spl_lt2 n (K + k3) k2 (fun m : Fin (arity n (K + k3 + k2)) => lt n (A ++ B1 ++ M ++ B2 ++ E) (K + k2 + k3) hX ⟨m.val, by have := m.isLt; rw [show K + k2 + k3 = K + k3 + k2 by omega]; exact this⟩) (A ++ B1 ++ M ++ B2 ++ E) A B1 (M ++ B2 ++ E) hX2 rfl (by simp <;> omega) _ _ rfl hB1 (by have e1 : B1.length = k2 * (n - 1) + 1 := hB1; have e2 : B2.length = k3 * (n - 1) + 1 := hB2; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      first | exact flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm | exact lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem sm_lt {C : SmallCat} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    {x y : Fin (arity n (k₁ + k₂)) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (arity n (k₁ + k₂)), C.Hom (x j) (y j)) (g : C.Hom v w) (j : Fin (arity n k₁))
    (h : j.val < i.val) :
    HEq (spliceAtMap n k₁ k₂ i f g j)
      (f ⟨j.val, by have := i.isLt; rw [arity_add]; omega⟩) := by
  unfold spliceAtMap; simp only [id]
  exact (drec_true _ _ _ h).trans (heq_mpr _ _)

theorem sm_eq {C : SmallCat} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    {x y : Fin (arity n (k₁ + k₂)) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (arity n (k₁ + k₂)), C.Hom (x j) (y j)) (g : C.Hom v w) (j : Fin (arity n k₁))
    (h : j.val = i.val) :
    HEq (spliceAtMap n k₁ k₂ i f g j) g := by
  unfold spliceAtMap; simp only [id]
  refine (drec_false _ _ _ (by omega)).trans ((heq_mpr _ _).trans ?_)
  exact (drec_true _ _ _ h).trans (heq_mpr _ _)

theorem sm_gt {C : SmallCat} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    {x y : Fin (arity n (k₁ + k₂)) → C.Obj} {v w : C.Obj}
    (f : ∀ j : Fin (arity n (k₁ + k₂)), C.Hom (x j) (y j)) (g : C.Hom v w) (j : Fin (arity n k₁))
    (h : i.val < j.val) :
    HEq (spliceAtMap n k₁ k₂ i f g j)
      (f ⟨j.val + k₂ * (n - 1), by have := j.isLt; rw [arity_add]; omega⟩) := by
  unfold spliceAtMap; simp only [id]
  refine (drec_false _ _ _ (by omega)).trans ((heq_mpr _ _).trans ?_)
  exact (drec_false _ _ _ (by omega)).trans (heq_mpr _ _)

theorem spliceAt_lt {α : Type} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → α) (v : α) (j : Fin (arity n k₁)) (h : j.val < i.val) :
    spliceAt n k₁ k₂ i x v j = x ⟨j.val, by have := i.isLt; rw [arity_add]; omega⟩ := by
  unfold spliceAt; rw [dif_pos h]

theorem spliceAt_gt {α : Type} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → α) (v : α) (j : Fin (arity n k₁)) (h : i.val < j.val) :
    spliceAt n k₁ k₂ i x v j = x ⟨j.val + k₂ * (n - 1), by have := j.isLt; rw [arity_add]; omega⟩ := by
  unfold spliceAt; rw [dif_neg (by omega), dif_neg (by omega)]

theorem isE_heq2 (C : SmallCat) {X Y X' Y' : C.Obj} {f : C.Hom X Y} {g : C.Hom X' Y'}
    (hf : IsE C f) (hg : IsE C g) (hX : X = X') (hY : Y = Y') : HEq f g := by
  subst hX hY; exact heq_of_eq (isE_eq C hf hg)

theorem isE_sm_ne {C : SmallCat} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    {x : Fin (arity n (k₁ + k₂)) → C.Obj} {v w : C.Obj}
    (g : C.Hom v w) (j : Fin (arity n k₁)) (h : j.val ≠ i.val) :
    IsE C (spliceAtMap n k₁ k₂ i (fun m => C.id (x m)) g j) := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact isE_heq C (spliceAt_lt n k₁ k₂ i x v j h) (spliceAt_lt n k₁ k₂ i x w j h)
      (sm_lt n k₁ k₂ i _ g j h) (isE_id C _)
  · exact isE_heq C (spliceAt_gt n k₁ k₂ i x v j h) (spliceAt_gt n k₁ k₂ i x w j h)
      (sm_gt n k₁ k₂ i _ g j h) (isE_id C _)

theorem PMat_heq {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K k2 : Nat)
    (Q R : List C.Obj) {X Y : C.Obj} (g : C.Hom X Y) (h1 : (Q ++ X :: R).length = arity n K)
    (h2 : (Q ++ Y :: R).length = arity n K) (x : Fin (arity n (K + k2)) → C.Obj) {v w : C.Obj}
    (g' : C.Hom v w) (p : Fin (arity n K)) (hp : p.val = Q.length)
    (hx : lt n (Q ++ X :: R) K h1 = spliceAt n K k2 p x v)
    (hy : lt n (Q ++ Y :: R) K h2 = spliceAt n K k2 p x w) (hg : HEq g g') :
    HEq (PMat U K Q R g h1 h2) (U.prodMap K (spliceAtMap n K k2 p (fun m => C.id (x m)) g')) := by
  unfold PMat
  refine hpm U hx hy ?_
  intro j
  by_cases hj : j.val = Q.length
  · exact (pmFam_at Q R g _ _ _ hj).trans (hg.trans (sm_eq n K k2 p _ g' j (by omega)).symm)
  · exact isE_heq2 C (pmFam_ne Q R g _ _ _ hj) (isE_sm_ne n K k2 p g' j (by omega))
      (congrFun hx j) (congrFun hy j)

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem LN {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K k2 k3 : Nat)
    (Q Pre Lw Rs R : List C.Obj) (hw : Lw.length = arity n k3)
    (hBi : (Pre ++ PL U k3 Lw hw :: Rs).length = arity n k2)
    (hK : (Q ++ PL U k2 (Pre ++ PL U k3 Lw hw :: Rs) hBi :: R).length = arity n K) :
    HEq (C.comp (CL U K (k2 + k3) Q (Pre ++ Lw ++ Rs) R (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)).hom
          (PMat U K Q R (CL U k2 k3 Pre Lw Rs hw hBi (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)).hom hK (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)))
      (C.comp (CL U (K + k2) k3 (Q ++ Pre) Lw (Rs ++ R) hw (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)).hom
          (C.comp (C.eqToHom (PL_congr U rfl (by simp) _ _))
            (CL U K k2 Q (Pre ++ PL U k3 Lw hw :: Rs) R hBi hK (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)).hom)) := by
  have hl : Q.length + 1 + R.length = arity n K := by rw [← hK]; simp; omega
  have hl2 : Pre.length + 1 + Rs.length = arity n k2 := by rw [← hBi]; simp; omega
  have hk3 : arity n k3 = k3 * (n - 1) + 1 := rfl
  have hk2 : arity n k2 = k2 * (n - 1) + 1 := rfl
  have a23 := arity_add n k2 k3
  have a1_23 := arity_add n K (k2 + k3)
  have a12 := arity_add n K k2
  have a12_3 := arity_add n (K + k2) k3
  have hX : (Q ++ Pre ++ Lw ++ Rs ++ R).length = arity n (K + (k2 + k3)) := by
    simp only [List.length_append]; rw [Nat.add_mul] at a1_23; omega
  have ax := U.comp_assoc_nested K k2 k3 ⟨Q.length, by omega⟩ ⟨Pre.length, by omega⟩
    (lt n (Q ++ Pre ++ Lw ++ Rs ++ R) (K + (k2 + k3)) hX)
  dsimp only at ax
  have hX' : (Q ++ Pre ++ Lw ++ Rs ++ R).length = arity n (K + k2 + k3) := by
    rw [hX, show K + (k2 + k3) = K + k2 + k3 by omega]
  refine HEq.trans ?_ ((heq_of_eq ax).trans ?_)
  · refine hc C ?_ ?_ ?_ ?_ ?_
    · refine hprod U rfl ?_
      rw [sub_lt2 n (K + k2) k3 (fun m : Fin (arity n (K + k2 + k3)) => lt n (Q ++ Pre ++ Lw ++ Rs ++ R) (K + (k2 + k3)) hX ⟨m.val, by have := m.isLt; rw [show K + (k2 + k3) = K + k2 + k3 by omega]; exact this⟩) (Q ++ Pre ++ Lw ++ Rs ++ R) (Q ++ Pre) Lw (Rs ++ R) hX' rfl (by simp <;> omega) _ (by simp <;> omega) hw]
      rw [spl_lt2 n (K + k2) k3 (fun m : Fin (arity n (K + k2 + k3)) => lt n (Q ++ Pre ++ Lw ++ Rs ++ R) (K + (k2 + k3)) hX ⟨m.val, by have := m.isLt; rw [show K + (k2 + k3) = K + k2 + k3 by omega]; exact this⟩) (Q ++ Pre ++ Lw ++ Rs ++ R) (Q ++ Pre) Lw (Rs ++ R) hX' rfl (by simp <;> omega) _ _ (by simp <;> omega) hw (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      rw [sub_lt2 n K k2 _ (Q ++ Pre ++ U.prod k3 (lt n Lw k3 hw) :: (Rs ++ R)) Q (Pre ++ U.prod k3 (lt n Lw k3 hw) :: Rs) R (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) rfl (by simp <;> omega) _ rfl (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      rw [spl_lt2 n K k2 _ (Q ++ Pre ++ U.prod k3 (lt n Lw k3 hw) :: (Rs ++ R)) Q (Pre ++ U.prod k3 (lt n Lw k3 hw) :: Rs) R (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) rfl (by simp <;> omega) _ _ rfl (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      first | exact flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm | exact lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm
    · refine hprod U rfl ?_
      rw [sub_lt2 n K (k2 + k3) _ (Q ++ Pre ++ Lw ++ Rs ++ R) Q (Pre ++ Lw ++ Rs) R hX rfl (by simp <;> omega) _ rfl (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      rw [spl_lt2 n K (k2 + k3) _ (Q ++ Pre ++ Lw ++ Rs ++ R) Q (Pre ++ Lw ++ Rs) R hX rfl (by simp <;> omega) _ _ rfl (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      first | exact flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm | exact lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm
    · refine hprod U rfl ?_
      first | exact flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm | exact lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm
    · exact (CL_heq U _ _ _ _ _ _ _ _).trans (hci U rfl rfl rfl (lt_heq n (by simp <;> omega) rfl _ _))
    · refine (PMat_heq U K (k2 + k3) Q R _ hK _ _ _ ⟨Q.length, by omega⟩ rfl ?_ ?_ ?_).trans (heR C _ _).symm
      · rw [sub_lt2 n K (k2 + k3) _ (Q ++ Pre ++ Lw ++ Rs ++ R) Q (Pre ++ Lw ++ Rs) R hX rfl (by simp <;> omega) _ rfl (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
        rw [sub_lt2 n k2 k3 _ (Pre ++ Lw ++ Rs) Pre Lw Rs (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) rfl rfl _ rfl hw]
        rw [spl_lt2 n k2 k3 _ (Pre ++ Lw ++ Rs) Pre Lw Rs (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) rfl rfl _ _ rfl hw (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
        rw [spl_lt2 n K (k2 + k3) _ (Q ++ Pre ++ Lw ++ Rs ++ R) Q (Pre ++ Lw ++ Rs) R hX rfl (by simp <;> omega) _ _ rfl (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
        rfl
      · rw [sub_lt2 n K (k2 + k3) _ (Q ++ Pre ++ Lw ++ Rs ++ R) Q (Pre ++ Lw ++ Rs) R hX rfl (by simp <;> omega) _ rfl (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
        rw [spl_lt2 n K (k2 + k3) _ (Q ++ Pre ++ Lw ++ Rs ++ R) Q (Pre ++ Lw ++ Rs) R hX rfl (by simp <;> omega) _ _ rfl (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
        rfl
      · refine (CL_heq U _ _ _ _ _ _ _ _).trans (hci U rfl rfl rfl ?_)
        rw [sub_lt2 n K (k2 + k3) _ (Q ++ Pre ++ Lw ++ Rs ++ R) Q (Pre ++ Lw ++ Rs) R hX rfl (by simp <;> omega) _ rfl (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
  · refine (heL C _ _).trans ?_
    refine hc C ?_ ?_ ?_ ?_ ?_
    · refine hprod U rfl ?_
      rw [sub_lt2 n (K + k2) k3 (fun m : Fin (arity n (K + k2 + k3)) => lt n (Q ++ Pre ++ Lw ++ Rs ++ R) (K + (k2 + k3)) hX ⟨m.val, by have := m.isLt; rw [show K + (k2 + k3) = K + k2 + k3 by omega]; exact this⟩) (Q ++ Pre ++ Lw ++ Rs ++ R) (Q ++ Pre) Lw (Rs ++ R) hX' rfl (by simp <;> omega) _ (by simp <;> omega) hw]
      rw [spl_lt2 n (K + k2) k3 (fun m : Fin (arity n (K + k2 + k3)) => lt n (Q ++ Pre ++ Lw ++ Rs ++ R) (K + (k2 + k3)) hX ⟨m.val, by have := m.isLt; rw [show K + (k2 + k3) = K + k2 + k3 by omega]; exact this⟩) (Q ++ Pre ++ Lw ++ Rs ++ R) (Q ++ Pre) Lw (Rs ++ R) hX' rfl (by simp <;> omega) _ _ (by simp <;> omega) hw (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      rw [sub_lt2 n K k2 _ (Q ++ Pre ++ U.prod k3 (lt n Lw k3 hw) :: (Rs ++ R)) Q (Pre ++ U.prod k3 (lt n Lw k3 hw) :: Rs) R (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) rfl (by simp <;> omega) _ rfl (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      rw [spl_lt2 n K k2 _ (Q ++ Pre ++ U.prod k3 (lt n Lw k3 hw) :: (Rs ++ R)) Q (Pre ++ U.prod k3 (lt n Lw k3 hw) :: Rs) R (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) rfl (by simp <;> omega) _ _ rfl (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      first | exact flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm | exact lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm
    · refine hprod U rfl ?_
      rw [sub_lt2 n (K + k2) k3 (fun m : Fin (arity n (K + k2 + k3)) => lt n (Q ++ Pre ++ Lw ++ Rs ++ R) (K + (k2 + k3)) hX ⟨m.val, by have := m.isLt; rw [show K + (k2 + k3) = K + k2 + k3 by omega]; exact this⟩) (Q ++ Pre ++ Lw ++ Rs ++ R) (Q ++ Pre) Lw (Rs ++ R) hX' rfl (by simp <;> omega) _ (by simp <;> omega) hw]
      rw [spl_lt2 n (K + k2) k3 (fun m : Fin (arity n (K + k2 + k3)) => lt n (Q ++ Pre ++ Lw ++ Rs ++ R) (K + (k2 + k3)) hX ⟨m.val, by have := m.isLt; rw [show K + (k2 + k3) = K + k2 + k3 by omega]; exact this⟩) (Q ++ Pre ++ Lw ++ Rs ++ R) (Q ++ Pre) Lw (Rs ++ R) hX' rfl (by simp <;> omega) _ _ (by simp <;> omega) hw (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      first | exact flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm | exact lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm
    · exact hprod U rfl (lt_heq n (by simp <;> omega) rfl hX' (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega))
    · exact (hci U rfl rfl (by simp <;> omega) (lt_heq n (by simp <;> omega) rfl hX' (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega))).trans (CL_heq U _ _ _ _ _ _ _ _).symm
    · refine (hci U rfl rfl rfl ?_).trans ((CL_heq U _ _ _ _ _ _ _ _).symm.trans (heL C _ _).symm)
      rw [sub_lt2 n (K + k2) k3 (fun m : Fin (arity n (K + k2 + k3)) => lt n (Q ++ Pre ++ Lw ++ Rs ++ R) (K + (k2 + k3)) hX ⟨m.val, by have := m.isLt; rw [show K + (k2 + k3) = K + k2 + k3 by omega]; exact this⟩) (Q ++ Pre ++ Lw ++ Rs ++ R) (Q ++ Pre) Lw (Rs ++ R) hX' rfl (by simp <;> omega) _ (by simp <;> omega) hw]
      rw [spl_lt2 n (K + k2) k3 (fun m : Fin (arity n (K + k2 + k3)) => lt n (Q ++ Pre ++ Lw ++ Rs ++ R) (K + (k2 + k3)) hX ⟨m.val, by have := m.isLt; rw [show K + (k2 + k3) = K + k2 + k3 by omega]; exact this⟩) (Q ++ Pre ++ Lw ++ Rs ++ R) (Q ++ Pre) Lw (Rs ++ R) hX' rfl (by simp <;> omega) _ _ (by simp <;> omega) hw (by have e1 : Lw.length = k3 * (n - 1) + 1 := hw; have e2 := hBi; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
      first | exact flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (flt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm | exact lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _ | exact (lt_heq n (by simp [PL_eq] <;> exact congrArg (U.prod _) (lt_congr n (by simp) _ _)) rfl _ _).symm

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

def smap {C : SmallCat} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    {x y : Fin (arity n (k₁ + k₂)) → C.Obj} (f : ∀ j : Fin (arity n (k₁ + k₂)), C.Hom (x j) (y j)) :
    ∀ m : Fin (arity n k₂), C.Hom (subBlock n k₁ k₂ i x m) (subBlock n k₁ k₂ i y m) :=
  fun m => f ⟨i.val + m.val, by
    have hi := i.isLt; have hm := m.isLt; unfold arity at hi hm ⊢; rw [Nat.add_mul]; omega⟩

theorem comp_nat' {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn)
    (k₁ k₂ : Nat) (i : Fin (arity n k₁)) {x y : Fin (arity n (k₁ + k₂)) → C.Obj}
    (f : ∀ j : Fin (arity n (k₁ + k₂)), C.Hom (x j) (y j)) :
    C.comp (U.compIso k₁ k₂ i y).hom
      (U.prodMap k₁ (spliceAtMap n k₁ k₂ i f (U.prodMap k₂ (smap n k₁ k₂ i f)))) =
    C.comp (U.prodMap (k₁ + k₂) f) (U.compIso k₁ k₂ i x).hom := U.comp_nat k₁ k₂ i f

theorem isE_pm {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k : Nat)
    {x y : Fin (arity n k) → C.Obj} (f : ∀ i, C.Hom (x i) (y i)) (hf : ∀ i, IsE C (f i)) :
    IsE C (U.prodMap k f) := by
  have hxy : x = y := funext fun i => (hf i).1
  subst hxy
  have : f = fun i => C.id (x i) := funext fun i => by
    obtain ⟨h, e⟩ := hf i; rw [e]; rfl
  subst this; rw [U.prod_id]; exact isE_id C _

theorem spliceAt_eq {α : Type} (n k₁ k₂ : Nat) (i : Fin (arity n k₁))
    (x : Fin (arity n (k₁ + k₂)) → α) (v : α) (j : Fin (arity n k₁)) (h : j.val = i.val) :
    spliceAt n k₁ k₂ i x v j = v := by
  unfold spliceAt; rw [dif_neg (by omega), dif_pos h]

theorem LNat {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K k2 : Nat)
    (A B M E : List C.Obj) {X Y : C.Obj} (g : C.Hom X Y) (hB : B.length = arity n k2)
    (hK : (A ++ PL U k2 B hB :: M ++ X :: E).length = arity n K) :
    HEq (C.comp (CL U K k2 A B (M ++ Y :: E) hB (by have e1 : B.length = k2 * (n - 1) + 1 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) (by have e1 : B.length = k2 * (n - 1) + 1 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)).hom
          (C.comp (C.eqToHom (PL_congr U rfl (by simp) _ _))
            (PMat U K (A ++ PL U k2 B hB :: M) E g hK (by have e1 : B.length = k2 * (n - 1) + 1 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega))))
      (C.comp (PMat U (K + k2) (A ++ B ++ M) E g (by have e1 : B.length = k2 * (n - 1) + 1 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) (by have e1 : B.length = k2 * (n - 1) + 1 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega))
          (C.comp (C.eqToHom (PL_congr U rfl (by simp) _ _))
            (CL U K k2 A B (M ++ X :: E) hB (by have e1 : B.length = k2 * (n - 1) + 1 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) (by have e1 : B.length = k2 * (n - 1) + 1 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)).hom)) := by
  have hl : A.length + 1 + M.length + 1 + E.length = arity n K := by rw [← hK]; simp; omega
  have hk2 : arity n k2 = k2 * (n - 1) + 1 := rfl
  have a12 := arity_add n K k2
  have h1 : (A ++ B ++ M ++ X :: E).length = arity n (K + k2) := by simp; omega
  have h2 : (A ++ B ++ M ++ Y :: E).length = arity n (K + k2) := by simp; omega
  let F : ∀ j : Fin (arity n (K + k2)),
      C.Hom (lt n (A ++ B ++ M ++ X :: E) (K + k2) h1 j) (lt n (A ++ B ++ M ++ Y :: E) (K + k2) h2 j) :=
    fun j => pmFam (A ++ B ++ M) E g j.val (by rw [h1]; exact j.isLt) (by rw [h2]; exact j.isLt)
  have ax := comp_nat' U K k2 ⟨A.length, by omega⟩ F
  have hx : lt n (A ++ PL U k2 B hB :: M ++ X :: E) K hK = spliceAt n K k2 ⟨A.length, by omega⟩
      (lt n (A ++ B ++ M ++ X :: E) (K + k2) h1)
      (U.prod k2 (subBlock n K k2 ⟨A.length, by omega⟩ (lt n (A ++ B ++ M ++ X :: E) (K + k2) h1))) := by
    rw [sub_lt2 n K k2 _ (A ++ B ++ M ++ X :: E) A B (M ++ X :: E) h1 rfl (by simp) _ rfl hB]
    rw [spl_lt2 n K k2 _ (A ++ B ++ M ++ X :: E) A B (M ++ X :: E) h1 rfl (by simp) _ _ rfl hB (by have e1 : B.length = k2 * (n - 1) + 1 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
    exact lt_congr n (by simp [PL_eq]) _ _
  have hy : lt n (A ++ PL U k2 B hB :: M ++ Y :: E) K (by have e1 : B.length = k2 * (n - 1) + 1 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) = spliceAt n K k2 ⟨A.length, by omega⟩
      (lt n (A ++ B ++ M ++ Y :: E) (K + k2) h2)
      (U.prod k2 (subBlock n K k2 ⟨A.length, by omega⟩ (lt n (A ++ B ++ M ++ Y :: E) (K + k2) h2))) := by
    rw [sub_lt2 n K k2 _ (A ++ B ++ M ++ Y :: E) A B (M ++ Y :: E) h2 rfl (by simp) _ rfl hB]
    rw [spl_lt2 n K k2 _ (A ++ B ++ M ++ Y :: E) A B (M ++ Y :: E) h2 rfl (by simp) _ _ rfl hB (by have e1 : B.length = k2 * (n - 1) + 1 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
    exact lt_congr n (by simp [PL_eq]) _ _
  have hyC : lt n (A ++ PL U k2 B hB :: (M ++ Y :: E)) K (by have e1 : B.length = k2 * (n - 1) + 1 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) = spliceAt n K k2 ⟨A.length, by omega⟩
      (lt n (A ++ B ++ M ++ Y :: E) (K + k2) h2)
      (U.prod k2 (subBlock n K k2 ⟨A.length, by omega⟩ (lt n (A ++ B ++ M ++ Y :: E) (K + k2) h2))) := by
    rw [sub_lt2 n K k2 _ (A ++ B ++ M ++ Y :: E) A B (M ++ Y :: E) h2 rfl (by simp) _ rfl hB]
    rw [spl_lt2 n K k2 _ (A ++ B ++ M ++ Y :: E) A B (M ++ Y :: E) h2 rfl (by simp) _ _ rfl hB (by have e1 : B.length = k2 * (n - 1) + 1 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
    exact lt_congr n (by simp [PL_eq]) _ _
  have hxC : lt n (A ++ PL U k2 B hB :: (M ++ X :: E)) K (by have e1 : B.length = k2 * (n - 1) + 1 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega) = spliceAt n K k2 ⟨A.length, by omega⟩
      (lt n (A ++ B ++ M ++ X :: E) (K + k2) h1)
      (U.prod k2 (subBlock n K k2 ⟨A.length, by omega⟩ (lt n (A ++ B ++ M ++ X :: E) (K + k2) h1))) := by
    rw [sub_lt2 n K k2 _ (A ++ B ++ M ++ X :: E) A B (M ++ X :: E) h1 rfl (by simp) _ rfl hB]
    rw [spl_lt2 n K k2 _ (A ++ B ++ M ++ X :: E) A B (M ++ X :: E) h1 rfl (by simp) _ _ rfl hB (by have e1 : B.length = k2 * (n - 1) + 1 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, arity, Nat.add_mul] at *; omega)]
    exact lt_congr n (by simp [PL_eq]) _ _
  have hq : (A ++ B ++ M).length = A.length + 1 + M.length + k2 * (n - 1) := by simp; omega
  refine HEq.trans ?_ ((heq_of_eq ax).trans ?_)
  · refine hc C (hprod U rfl (heq_of_eq hx)) (hprod U rfl (heq_of_eq hyC)) ?_ ?_ ?_
    · exact hprod U rfl (flt_heq n (by simp) rfl _ _)
    · exact (CL_heq U _ _ _ _ _ _ _ _).trans (hci U rfl rfl rfl (lt_heq n (by simp) rfl _ _))
    · refine (heL C _ _).trans ?_
      unfold PMat
      refine hpm U hx hy ?_
      intro j
      by_cases hj : j.val = A.length + 1 + M.length
      · refine (pmFam_at _ _ g _ _ _ (by simp; omega)).trans ?_
        refine HEq.symm ((sm_gt n K k2 _ F _ j (by simp only; omega)).trans ?_)
        exact pmFam_at _ _ g _ _ _ (by simp only; omega)
      · refine isE_heq2 C (pmFam_ne _ _ g _ _ _ (by simp; omega)) ?_ (congrFun hx j) (congrFun hy j)
        rcases lt_trichotomy j.val A.length with c | c | c
        · exact isE_heq C (spliceAt_lt n K k2 _ _ _ j c) (spliceAt_lt n K k2 _ _ _ j c)
            (sm_lt n K k2 _ F _ j c) (pmFam_ne _ _ g _ _ _ (by simp; omega))
        · refine isE_heq C (spliceAt_eq n K k2 _ _ _ j c) (spliceAt_eq n K k2 _ _ _ j c)
            (sm_eq n K k2 _ F _ j c) (isE_pm U k2 _ fun m => ?_)
          exact pmFam_ne _ _ g _ _ _ (by have := m.isLt; simp only; omega)
        · exact isE_heq C (spliceAt_gt n K k2 _ _ _ j c) (spliceAt_gt n K k2 _ _ _ j c)
            (sm_gt n K k2 _ F _ j c) (pmFam_ne _ _ g _ _ _ (by simp only; omega))
  · refine hc C (hprod U rfl (heq_of_eq hxC)).symm rfl rfl HEq.rfl ?_
    exact (hci U rfl rfl rfl (lt_heq n (by simp) rfl _ _)).trans
      ((CL_heq U _ _ _ _ _ _ _ _).symm.trans (heL C _ _).symm)

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

def ev {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (w : Wd C n) : C.Obj :=
  PL U w.m w.l w.h

theorem FIh {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K : Nat)
    (Pre : List C.Obj) (Ws : List (Wd C n)) (Suf : List C.Obj)
    (h : (Pre ++ Ws.map (ev U) ++ Suf).length = arity n K) :
    (Pre ++ (Ws.map Wd.l).flatten ++ Suf).length = arity n (K + (Ws.map Wd.m).sum) := by
  have := len_flat Ws
  simp only [List.length_append, List.length_map] at h ⊢
  rw [this, arity_add]; omega

theorem FIh1 {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K : Nat)
    (Pre : List C.Obj) (w : Wd C n) (Ws : List (Wd C n)) (Suf : List C.Obj)
    (h : (Pre ++ (w :: Ws).map (ev U) ++ Suf).length = arity n K) :
    (Pre ++ PL U w.m w.l w.h :: (Ws.map (ev U) ++ Suf)).length = arity n K := by
  rw [← h]; simp

theorem FIh2 {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K : Nat)
    (Pre : List C.Obj) (w : Wd C n) (Ws : List (Wd C n)) (Suf : List C.Obj)
    (h : (Pre ++ (w :: Ws).map (ev U) ++ Suf).length = arity n K) :
    (Pre ++ w.l ++ (Ws.map (ev U) ++ Suf)).length = arity n (K + w.m) := by
  have := w.h
  simp only [List.length_append, List.length_map, List.length_cons, List.map_cons] at h ⊢
  rw [arity_add, ← h, this]; unfold arity; omega

theorem FIh3 {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K : Nat)
    (Pre : List C.Obj) (w : Wd C n) (Ws : List (Wd C n)) (Suf : List C.Obj)
    (h : (Pre ++ (w :: Ws).map (ev U) ++ Suf).length = arity n K) :
    (Pre ++ w.l ++ Ws.map (ev U) ++ Suf).length = arity n (K + w.m) := by
  rw [← FIh2 U K Pre w Ws Suf h]; simp

def FI {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) :
    (K : Nat) → (Pre : List C.Obj) → (Ws : List (Wd C n)) → (Suf : List C.Obj) →
    (h : (Pre ++ Ws.map (ev U) ++ Suf).length = arity n K) →
    C.Iso (PL U K (Pre ++ Ws.map (ev U) ++ Suf) h)
      (PL U (K + (Ws.map Wd.m).sum) (Pre ++ (Ws.map Wd.l).flatten ++ Suf) (FIh U K Pre Ws Suf h))
  | K, Pre, [], Suf, h => C.eqToIso (PL_congr U (by simp) (by simp) h (FIh U K Pre [] Suf h))
  | K, Pre, w :: Ws, Suf, h =>
    C.isoTrans (C.eqToIso (PL_congr U rfl (by simp [ev]) h (FIh1 U K Pre w Ws Suf h)))
      (C.isoTrans (CL U K w.m Pre w.l (Ws.map (ev U) ++ Suf) w.h (FIh1 U K Pre w Ws Suf h)
          (FIh2 U K Pre w Ws Suf h))
        (C.isoTrans (C.eqToIso (PL_congr U rfl (by simp) _ (FIh3 U K Pre w Ws Suf h)))
          (C.isoTrans (FI U (K + w.m) (Pre ++ w.l) Ws Suf (FIh3 U K Pre w Ws Suf h))
            (C.eqToIso (PL_congr U (by simp; omega) (by simp) _ _)))))

theorem FI_nil {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K : Nat)
    (Pre Suf : List C.Obj) (h : (Pre ++ ([] : List (Wd C n)).map (ev U) ++ Suf).length = arity n K) :
    IsE C (FI U K Pre [] Suf h).hom := ⟨PL_congr U (by simp) (by simp) h (FIh U K Pre [] Suf h), rfl⟩

theorem FI_cons {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K : Nat)
    (Pre : List C.Obj) (w : Wd C n) (Ws : List (Wd C n)) (Suf : List C.Obj)
    (h : (Pre ++ (w :: Ws).map (ev U) ++ Suf).length = arity n K) :
    HEq (FI U K Pre (w :: Ws) Suf h).hom
      (C.comp (FI U (K + w.m) (Pre ++ w.l) Ws Suf (FIh3 U K Pre w Ws Suf h)).hom
        (C.comp (C.eqToHom (PL_congr U rfl (by simp) _ _))
          (CL U K w.m Pre w.l (Ws.map (ev U) ++ Suf) w.h (FIh1 U K Pre w Ws Suf h)
            (FIh2 U K Pre w Ws Suf h)).hom)) := by
  show HEq (C.comp (C.comp (C.comp (C.comp _ _) _) _) _) _
  refine (heR C _ _).trans ?_
  rw [C.comp_assoc, C.comp_assoc]
  exact heL C _ _

theorem FI_cong {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) {K K' : Nat}
    {Pre Pre' : List C.Obj} (Ws : List (Wd C n)) {Suf Suf' : List C.Obj} (hK : K = K')
    (hP : Pre = Pre') (hS : Suf = Suf') (h : (Pre ++ Ws.map (ev U) ++ Suf).length = arity n K)
    (h' : (Pre' ++ Ws.map (ev U) ++ Suf').length = arity n K') :
    HEq (FI U K Pre Ws Suf h).hom (FI U K' Pre' Ws Suf' h').hom := by
  subst hK hP hS; rfl

theorem CL_cong {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) {K K' k2 : Nat}
    {A A' Cc Cc' : List C.Obj} (B : List C.Obj) (hB : B.length = arity n k2) (hK : K = K')
    (hA : A = A') (hC : Cc = Cc') (h1 : (A ++ PL U k2 B hB :: Cc).length = arity n K)
    (h2 : (A ++ B ++ Cc).length = arity n (K + k2))
    (h1' : (A' ++ PL U k2 B hB :: Cc').length = arity n K')
    (h2' : (A' ++ B ++ Cc').length = arity n (K' + k2)) :
    HEq (CL U K k2 A B Cc hB h1 h2).hom (CL U K' k2 A' B Cc' hB h1' h2').hom := by
  subst hK hA hC; rfl

theorem heRE (C : SmallCat) {A A' B : C.Obj} {e : C.Hom A' A} (he : IsE C e) (f : C.Hom A B) :
    HEq (C.comp f e) f := by
  obtain ⟨h, rfl⟩ := he; exact heR C h f

theorem heLE (C : SmallCat) {A B B' : C.Obj} {e : C.Hom B B'} (he : IsE C e) (f : C.Hom A B) :
    HEq (C.comp e f) f := by
  obtain ⟨h, rfl⟩ := he; exact heL C h f

theorem hEE (C : SmallCat) {A B A' B' : C.Obj} {e : C.Hom A B} {e' : C.Hom A' B'}
    (he : IsE C e) (he' : IsE C e') (hA : A = A') : HEq e e' := by
  obtain ⟨h, rfl⟩ := he; obtain ⟨h', rfl⟩ := he'; subst hA h h'; rfl

theorem hcg (C : SmallCat) {A B B' Z Z' : C.Obj} (f : C.Hom A B) {g : C.Hom B Z} {g' : C.Hom B' Z'}
    (hB : B = B') (hZ : Z = Z') (hg : HEq g g') :
    HEq (C.comp g f) (C.comp g' (C.comp (C.eqToHom hB) f)) := by
  subst hB hZ; cases hg; exact heq_of_eq (congrArg _ (C.id_comp f).symm)

theorem hcf (C : SmallCat) {A A' B B' Z : C.Obj} (g : C.Hom B Z) {f : C.Hom A B} {f' : C.Hom A' B'}
    (hA : A = A') (hB : B' = B) (hf : HEq f f') :
    HEq (C.comp g f) (C.comp (C.comp g (C.eqToHom hB)) f') := by
  subst hA hB; cases hf
  show HEq _ (C.comp (C.comp g (C.id _)) _)
  rw [C.comp_id]

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem Fapp {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn)
    (Ws1 : List (Wd C n)) : ∀ (K : Nat) (Pre : List C.Obj) (Ws2 : List (Wd C n)) (Suf : List C.Obj)
    (h : (Pre ++ (Ws1 ++ Ws2).map (ev U) ++ Suf).length = arity n K),
    HEq (FI U K Pre (Ws1 ++ Ws2) Suf h).hom
      (C.comp (FI U (K + (Ws1.map Wd.m).sum) (Pre ++ (Ws1.map Wd.l).flatten) Ws2 Suf
          (by have := FIh U K Pre Ws1 (Ws2.map (ev U) ++ Suf) (by rw [← h]; simp)
              rw [← this]; simp)).hom
        (C.comp (C.eqToHom (PL_congr U rfl (by simp) _ _))
          (FI U K Pre Ws1 (Ws2.map (ev U) ++ Suf) (by rw [← h]; simp)).hom)) := by
  induction Ws1 with
  | nil =>
    intro K Pre Ws2 Suf h
    refine HEq.trans ?_ (heRE C (isE_comp C (isE_eqToHom C _) (FI_nil U _ _ _ _)) _).symm
    exact FI_cong U Ws2 (by simp) (by simp) rfl _ _
  | cons w Ws1 ih =>
    intro K Pre Ws2 Suf h
    have IH := ih (K + w.m) (Pre ++ w.l) Ws2 Suf (FIh3 U K Pre w (Ws1 ++ Ws2) Suf h)
    refine (FI_cons U K Pre w (Ws1 ++ Ws2) Suf h).trans ?_
    refine HEq.trans (hcg C _ ?_ ?_ IH) ?_
    rotate_left 2
    simp only [C.comp_assoc]
    refine hc C ?_ ?_ ?_ (FI_cong U Ws2 (by simp; omega) (by simp) rfl _ _) ?_
    all_goals first
      | rfl
      | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev]) _ _
      | skip
    refine (heL C _ _).trans (HEq.trans ?_ (heL C _ _).symm)
    refine HEq.trans ?_ (FI_cons U K Pre w Ws1 _ _).symm
    refine hc C ?_ ?_ ?_ HEq.rfl ?_
    all_goals first
      | rfl
      | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev]) _ _
      | (refine (heL C _ _).trans ((heL C _ _).trans ((CL_cong U _ _ rfl rfl ?_ _ _ _ _).trans (heL C _ _).symm)); simp)


end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem eqToHom_trans_assoc (C : SmallCat) {X Y Z W : C.Obj} (h1 : X = Y) (h2 : Y = Z)
    (f : C.Hom W X) :
    C.comp (C.eqToHom h2) (C.comp (C.eqToHom h1) f) = C.comp (C.eqToHom (h1.trans h2)) f := by
  rw [← C.comp_assoc, eqToHom_trans]

theorem hcg3 (C : SmallCat) {A B B1 B2 B' Z Z' : C.Obj} (g1 : C.Hom B2 Z) (g2 : C.Hom B1 B2)
    (g3 : C.Hom B B1) (X : C.Hom A B) {g' : C.Hom B' Z'} (hB : B = B') (hZ : Z = Z')
    (hg : HEq (C.comp g1 (C.comp g2 g3)) g') :
    HEq (C.comp g1 (C.comp g2 (C.comp g3 X))) (C.comp g' (C.comp (C.eqToHom hB) X)) := by
  rw [← C.comp_assoc g2, ← C.comp_assoc g1]; exact hcg C X hB hZ hg

theorem FPar {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn)
    (Ws : List (Wd C n)) : ∀ (K : Nat) (Pre S1 S2 Bk : List C.Obj) (k2 : Nat)
    (hBk : Bk.length = arity n k2)
    (h : (Pre ++ Ws.map (ev U) ++ (S1 ++ PL U k2 Bk hBk :: S2)).length = arity n K),
    HEq (C.comp (FI U (K + k2) Pre Ws (S1 ++ Bk ++ S2) (by have e0 := len_flat Ws; have e1 : Bk.length = k2 * (n - 1) + 1 := hBk; have e2 := h; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega)).hom
          (C.comp (C.eqToHom (PL_congr U rfl (by simp) _ _))
            (CL U K k2 (Pre ++ Ws.map (ev U) ++ S1) Bk S2 hBk (by have e0 := len_flat Ws; have e1 : Bk.length = k2 * (n - 1) + 1 := hBk; have e2 := h; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega) (by have e0 := len_flat Ws; have e1 : Bk.length = k2 * (n - 1) + 1 := hBk; have e2 := h; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega)).hom))
      (C.comp (CL U (K + (Ws.map Wd.m).sum) k2 (Pre ++ (Ws.map Wd.l).flatten ++ S1) Bk S2 hBk (by have e0 := len_flat Ws; have e1 : Bk.length = k2 * (n - 1) + 1 := hBk; have e2 := h; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega) (by have e0 := len_flat Ws; have e1 : Bk.length = k2 * (n - 1) + 1 := hBk; have e2 := h; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega)).hom
          (C.comp (C.eqToHom (PL_congr U rfl (by simp) _ _))
            (FI U K Pre Ws (S1 ++ PL U k2 Bk hBk :: S2) h).hom)) := by
  induction Ws with
  | nil =>
    intro K Pre S1 S2 Bk k2 hBk h
    rw [← C.comp_assoc]
    refine (heLE C (isE_comp C (FI_nil U _ _ _ _) (isE_eqToHom C _)) _).trans ?_
    refine HEq.trans ?_ (heRE C (isE_comp C (isE_eqToHom C _) (FI_nil U _ _ _ _)) _).symm
    exact CL_cong U _ _ (by simp) (by simp) rfl _ _ _ _
  | cons w Ws ih =>
    intro K Pre S1 S2 Bk k2 hBk h
    have hK' : (Pre ++ PL U w.m w.l w.h :: (Ws.map (ev U) ++ S1 ++ PL U k2 Bk hBk :: S2)).length = arity n K := by
      rw [← h]; simp
    have h'' : (Pre ++ w.l ++ Ws.map (ev U) ++ (S1 ++ PL U k2 Bk hBk :: S2)).length = arity n (K + w.m) := by
      rw [← FIh3 U K Pre w Ws (S1 ++ PL U k2 Bk hBk :: S2) h]
    have IH := ih (K + w.m) (Pre ++ w.l) S1 S2 Bk k2 hBk h''
    have LPi := LP U K w.m k2 Pre w.l (Ws.map (ev U) ++ S1) Bk S2 w.h hBk hK'
    refine HEq.trans (hcg C _ ?_ ?_ (FI_cons U (K + k2) Pre w Ws (S1 ++ Bk ++ S2) _)) ?_
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev]) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip
    simp only [C.comp_assoc, eqToHom_trans_assoc]
    refine HEq.trans (hcf C _ ?_ ?_ (hcf C _ ?_ ?_ (HEq.trans (hc C ?_ ?_ ?_ (CL_cong U _ _ ?_ rfl ?_ _ _ _ _)
      ((heL C _ _).trans ((CL_cong U _ _ rfl ?_ rfl _ _ _ _).trans (heL C _ _).symm))) LPi.symm))) ?_
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev]) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip
    simp only [C.comp_assoc, eqToHom_trans_assoc]
    refine HEq.trans (hcg3 C _ _ _ _ ?_ ?_ (HEq.trans (hc C ?_ ?_ ?_ (FI_cong U Ws ?_ rfl rfl _ _)
      ((heL C _ _).trans ((CL_cong U _ _ rfl ?_ rfl _ _ _ _).trans (heL C _ _).symm))) IH)) ?_
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev]) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip
    simp only [C.comp_assoc, eqToHom_trans_assoc]
    refine hc C ?_ ?_ ?_ (CL_cong U _ _ ?_ ?_ rfl _ _ _ _) ?_
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev]) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip
    refine (heL C _ _).trans (HEq.trans ?_ (heL C _ _).symm)
    refine HEq.trans ?_ (FI_cons U K Pre w Ws _ _).symm
    refine hc C ?_ ?_ ?_ HEq.rfl ?_
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev]) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip
    refine (heL C _ _).trans ((CL_cong U _ _ rfl rfl ?_ _ _ _ _).trans (heL C _ _).symm)
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev]) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem CL_cong2 {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn)
    {K K' k2 k2' : Nat} {A A' B B' Cc Cc' : List C.Obj} (hB : B.length = arity n k2)
    (hB' : B'.length = arity n k2') (hK : K = K') (hk : k2 = k2') (hA : A = A') (hBB : B = B')
    (hC : Cc = Cc') (h1 : (A ++ PL U k2 B hB :: Cc).length = arity n K)
    (h2 : (A ++ B ++ Cc).length = arity n (K + k2))
    (h1' : (A' ++ PL U k2' B' hB' :: Cc').length = arity n K')
    (h2' : (A' ++ B' ++ Cc').length = arity n (K' + k2')) :
    HEq (CL U K k2 A B Cc hB h1 h2).hom (CL U K' k2' A' B' Cc' hB' h1' h2').hom := by
  subst hK hk hA hBB hC; rfl

theorem isE_PMat {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K : Nat)
    (Q R : List C.Obj) {X Y : C.Obj} (g : C.Hom X Y) (hg : IsE C g)
    (h1 : (Q ++ X :: R).length = arity n K) (h2 : (Q ++ Y :: R).length = arity n K) :
    IsE C (PMat U K Q R g h1 h2) := by
  obtain ⟨h, rfl⟩ := hg; subst h; rw [eqToHom_self, PMat_id]; exact isE_id C _

theorem PMat_chain {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K : Nat)
    (Q R : List C.Obj) {X X' Y1 Y1' Z Z' : C.Obj} (a : C.Hom Y1 Z) (b : C.Hom X' Y1')
    (hY : Y1' = Y1) (g : C.Hom X Z') (hX : X' = X) (hZ : Z = Z')
    (h1 : (Q ++ X :: R).length = arity n K) (h1' : (Q ++ X' :: R).length = arity n K)
    (h2 : (Q ++ Y1 :: R).length = arity n K) (h2' : (Q ++ Y1' :: R).length = arity n K)
    (h3 : (Q ++ Z :: R).length = arity n K) (h3' : (Q ++ Z' :: R).length = arity n K)
    (e : PL U K (Q ++ Y1' :: R) h2' = PL U K (Q ++ Y1 :: R) h2)
    (hg : HEq (C.comp a (C.comp (C.eqToHom hY) b)) g) :
    HEq (C.comp (PMat U K Q R a h2 h3) (C.comp (C.eqToHom e) (PMat U K Q R b h1' h2')))
      (PMat U K Q R g h1 h3') := by
  subst hY hZ hX
  have hg' := eq_of_heq hg
  subst hg'
  show HEq _ (PMat U K Q R (C.comp a (C.comp (C.id _) b)) h1 h3')
  rw [C.id_comp, ← PMat_comp U K Q R a b h1 h2 h3]
  show HEq (C.comp _ (C.comp (C.id _) _)) _
  rw [C.id_comp]

theorem FNest {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn)
    (Ws : List (Wd C n)) : ∀ (K k2 : Nat) (Q Pre Suf R : List C.Obj)
    (hB : (Pre ++ Ws.map (ev U) ++ Suf).length = arity n k2)
    (hK : (Q ++ PL U k2 (Pre ++ Ws.map (ev U) ++ Suf) hB :: R).length = arity n K),
    HEq (C.comp (FI U (K + k2) (Q ++ Pre) Ws (Suf ++ R) (by have e0 := len_flat Ws; have e2 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega)).hom
          (C.comp (C.eqToHom (PL_congr U rfl (by simp) _ _))
            (CL U K k2 Q (Pre ++ Ws.map (ev U) ++ Suf) R hB hK (by have e0 := len_flat Ws; have e2 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega)).hom))
      (C.comp (CL U K (k2 + (Ws.map Wd.m).sum) Q (Pre ++ (Ws.map Wd.l).flatten ++ Suf) R
          (FIh U k2 Pre Ws Suf hB) (by have e0 := len_flat Ws; have e2 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega) (by have e0 := len_flat Ws; have e2 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega)).hom
        (PMat U K Q R (FI U k2 Pre Ws Suf hB).hom hK (by have e0 := len_flat Ws; have e2 := hB; have e3 := hK; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega))) := by
  induction Ws with
  | nil =>
    intro K k2 Q Pre Suf R hB hK
    rw [← C.comp_assoc]
    refine (heLE C (isE_comp C (FI_nil U _ _ _ _) (isE_eqToHom C _)) _).trans ?_
    refine HEq.trans ?_ (heRE C (isE_PMat U _ _ _ _ (FI_nil U _ _ _ _) _ _) _).symm
    exact CL_cong2 U _ _ rfl (by simp) rfl (by simp) rfl _ _ _ _
  | cons w Ws ih =>
    intro K k2 Q Pre Suf R hB hK
    have hB' : (Pre ++ w.l ++ Ws.map (ev U) ++ Suf).length = arity n (k2 + w.m) :=
      FIh3 U k2 Pre w Ws Suf hB
    have hK2 : (Q ++ PL U (k2 + w.m) (Pre ++ w.l ++ Ws.map (ev U) ++ Suf) hB' :: R).length = arity n K := by
      rw [← hK]; simp
    have hBi : (Pre ++ PL U w.m w.l w.h :: (Ws.map (ev U) ++ Suf)).length = arity n k2 := by
      rw [← hB]; simp
    have hKi : (Q ++ PL U k2 (Pre ++ PL U w.m w.l w.h :: (Ws.map (ev U) ++ Suf)) hBi :: R).length = arity n K := by
      rw [← hK]; simp
    have IH := ih K (k2 + w.m) Q (Pre ++ w.l) Suf R hB' hK2
    have LNi := LN U K k2 w.m Q Pre w.l (Ws.map (ev U) ++ Suf) R w.h hBi hKi
    refine HEq.trans (hcg C _ ?_ ?_ (FI_cons U (K + k2) (Q ++ Pre) w Ws (Suf ++ R) _)) ?_
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev] <;> exact PL_congr U (by omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip
    simp only [C.comp_assoc, eqToHom_trans_assoc]
    refine HEq.trans (hcf C _ ?_ ?_ (hcf C _ ?_ ?_ (HEq.trans (hc C ?_ ?_ ?_ (CL_cong2 U _ _ ?_ rfl ?_ rfl ?_ _ _ _ _)
      ((heL C _ _).trans ((CL_cong2 U _ _ rfl rfl rfl ?_ rfl _ _ _ _).trans (heL C _ _).symm))) LNi.symm))) ?_
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev] <;> exact PL_congr U (by omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip
    simp only [C.comp_assoc, eqToHom_trans_assoc]
    refine HEq.trans (hcg3 C _ _ _ _ ?_ ?_ (HEq.trans (hc C ?_ ?_ ?_ (FI_cong U Ws ?_ ?_ rfl _ _)
      ((heL C _ _).trans ((CL_cong2 U _ _ rfl rfl rfl ?_ rfl _ _ _ _).trans (heL C _ _).symm))) IH)) ?_
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev] <;> exact PL_congr U (by omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip
    simp only [C.comp_assoc, eqToHom_trans_assoc]
    refine hc C ?_ ?_ ?_ (CL_cong2 U _ _ rfl ?_ rfl ?_ rfl _ _ _ _) ?_
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev] <;> exact PL_congr U (by omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip
    refine PMat_chain U K Q R _ _ ?_ _ ?_ ?_ _ _ _ _ _ _ _ (FI_cons U k2 Pre w Ws Suf hB).symm
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev] <;> exact PL_congr U (by omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem PMat_cong2 {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn)
    {K K' : Nat} {Q Q' R R' : List C.Obj} {X Y : C.Obj} (g : C.Hom X Y) (hK : K = K')
    (hQ : Q = Q') (hR : R = R') (h1 : (Q ++ X :: R).length = arity n K)
    (h2 : (Q ++ Y :: R).length = arity n K) (h1' : (Q' ++ X :: R').length = arity n K')
    (h2' : (Q' ++ Y :: R').length = arity n K') :
    HEq (PMat U K Q R g h1 h2) (PMat U K' Q' R' g h1' h2') := by
  subst hK hQ hR; rfl

theorem FNat {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn)
    (Ws : List (Wd C n)) : ∀ (K : Nat) (Pre S1 S2 : List C.Obj) {X Y : C.Obj} (g : C.Hom X Y)
    (h : (Pre ++ Ws.map (ev U) ++ (S1 ++ X :: S2)).length = arity n K),
    HEq (C.comp (FI U K Pre Ws (S1 ++ Y :: S2) (by have e0 := len_flat Ws; have e2 := h; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega)).hom
          (C.comp (C.eqToHom (PL_congr U rfl (by simp) _ _))
            (PMat U K (Pre ++ Ws.map (ev U) ++ S1) S2 g (by have e0 := len_flat Ws; have e2 := h; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega) (by have e0 := len_flat Ws; have e2 := h; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega))))
      (C.comp (PMat U (K + (Ws.map Wd.m).sum) (Pre ++ (Ws.map Wd.l).flatten ++ S1) S2 g (by have e0 := len_flat Ws; have e2 := h; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega) (by have e0 := len_flat Ws; have e2 := h; simp only [List.length_append, List.length_cons, List.length_map, arity, Nat.add_mul] at *; omega))
          (C.comp (C.eqToHom (PL_congr U rfl (by simp) _ _)) (FI U K Pre Ws (S1 ++ X :: S2) h).hom)) := by
  induction Ws with
  | nil =>
    intro K Pre S1 S2 X Y g h
    rw [← C.comp_assoc]
    refine (heLE C (isE_comp C (FI_nil U _ _ _ _) (isE_eqToHom C _)) _).trans ?_
    refine HEq.trans ?_ (heRE C (isE_comp C (isE_eqToHom C _) (FI_nil U _ _ _ _)) _).symm
    exact PMat_cong2 U g (by simp) (by simp) rfl _ _ _ _
  | cons w Ws ih =>
    intro K Pre S1 S2 X Y g h
    have h'' : (Pre ++ w.l ++ Ws.map (ev U) ++ (S1 ++ X :: S2)).length = arity n (K + w.m) :=
      FIh3 U K Pre w Ws (S1 ++ X :: S2) h
    have hKn : (Pre ++ PL U w.m w.l w.h :: (Ws.map (ev U) ++ S1) ++ X :: S2).length = arity n K := by
      rw [← h]; simp
    have IH := ih (K + w.m) (Pre ++ w.l) S1 S2 g h''
    have LNi := LNat U K w.m Pre w.l (Ws.map (ev U) ++ S1) S2 g w.h hKn
    refine HEq.trans (hcg C _ ?_ ?_ (FI_cons U K Pre w Ws (S1 ++ Y :: S2) _)) ?_
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev] <;> exact PL_congr U (by omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip
    simp only [C.comp_assoc, eqToHom_trans_assoc]
    refine HEq.trans (hcf C _ ?_ ?_ (hcf C _ ?_ ?_ (HEq.trans (hc C ?_ ?_ ?_ (CL_cong2 U _ _ rfl rfl rfl rfl ?_ _ _ _ _)
      ((heL C _ _).trans ((PMat_cong2 U g rfl ?_ rfl _ _ _ _).trans (heL C _ _).symm))) LNi))) ?_
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev] <;> exact PL_congr U (by omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip
    simp only [C.comp_assoc, eqToHom_trans_assoc]
    refine HEq.trans (hcg3 C _ _ _ _ ?_ ?_ (HEq.trans (hc C ?_ ?_ ?_ (FI_cong U Ws rfl rfl ?_ _ _)
      ((heL C _ _).trans ((PMat_cong2 U g rfl ?_ rfl _ _ _ _).trans (heL C _ _).symm))) IH)) ?_
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev] <;> exact PL_congr U (by omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip
    simp only [C.comp_assoc, eqToHom_trans_assoc]
    refine hc C ?_ ?_ ?_ (PMat_cong2 U g ?_ ?_ rfl _ _ _ _) ?_
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev] <;> exact PL_congr U (by omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip
    refine (heL C _ _).trans (HEq.trans ?_ (heL C _ _).symm)
    refine HEq.trans (hc C ?_ ?_ ?_ HEq.rfl ((heL C _ _).trans ((CL_cong2 U _ _ rfl rfl rfl rfl ?_ _ _ _ _).trans
      (heL C _ _).symm))) (FI_cons U K Pre w Ws _ _).symm
    all_goals first | rfl | exact PL_congr U (by first | omega | (simp; omega) | simp) (by simp [ev] <;> exact PL_congr U (by omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [ev]; done) | skip

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

def mkW {C : SmallCat} {n : Nat} (k2 : Nat) (Bw : List (Wd C n)) (hB : Bw.length = arity n k2) :
    Wd C n where
  m := k2 + (Bw.map Wd.m).sum
  l := (Bw.map Wd.l).flatten
  h := by rw [len_flat, hB]; unfold arity; rw [Nat.add_mul]; omega

theorem PMat_cong3 {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn)
    {K K' : Nat} {Q Q' R R' : List C.Obj} {X Y X' Y' : C.Obj} {g : C.Hom X Y} {g' : C.Hom X' Y'}
    (hX : X = X') (hY : Y = Y') (hg : HEq g g') (hK : K = K')
    (hQ : Q = Q') (hR : R = R') (h1 : (Q ++ X :: R).length = arity n K)
    (h2 : (Q ++ Y :: R).length = arity n K) (h1' : (Q' ++ X' :: R').length = arity n K')
    (h2' : (Q' ++ Y' :: R').length = arity n K') :
    HEq (PMat U K Q R g h1 h2) (PMat U K' Q' R' g' h1' h2') := by
  subst hX hY hK hQ hR; cases hg; rfl

theorem RL {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (K k2 : Nat)
    (Aw Bw Cw : List (Wd C n)) (hB : Bw.length = arity n k2)
    (hBe : (Bw.map (ev U)).length = arity n k2)
    (hK : (Aw.map (ev U) ++ PL U k2 (Bw.map (ev U)) hBe :: Cw.map (ev U)).length = arity n K) :
    HEq (C.comp (FI U (K + k2) [] (Aw ++ Bw ++ Cw) [] (by have e0 := len_flat Aw; have e1 := len_flat Bw; have e4 := len_flat Cw; have e2 := hK; have e3 : Bw.length = k2 * (n - 1) + 1 := hB; simp only [List.length_append, List.length_cons, List.length_map, List.length_nil, List.map_append, List.map_cons, List.sum_append, List.sum_cons, mkW, arity, Nat.add_mul] at *; omega)).hom
          (C.comp (C.eqToHom (PL_congr U rfl (by simp) _ _))
            (CL U K k2 (Aw.map (ev U)) (Bw.map (ev U)) (Cw.map (ev U)) hBe hK (by have e0 := len_flat Aw; have e1 := len_flat Bw; have e4 := len_flat Cw; have e2 := hK; have e3 : Bw.length = k2 * (n - 1) + 1 := hB; simp only [List.length_append, List.length_cons, List.length_map, List.length_nil, List.map_append, List.map_cons, List.sum_append, List.sum_cons, mkW, arity, Nat.add_mul] at *; omega)).hom))
      (C.comp (FI U K [] (Aw ++ mkW k2 Bw hB :: Cw) [] (by have e0 := len_flat Aw; have e1 := len_flat Bw; have e4 := len_flat Cw; have e2 := hK; have e3 : Bw.length = k2 * (n - 1) + 1 := hB; simp only [List.length_append, List.length_cons, List.length_map, List.length_nil, List.map_append, List.map_cons, List.sum_append, List.sum_cons, mkW, arity, Nat.add_mul] at *; omega)).hom
          (C.comp (C.eqToHom (PL_congr U rfl (by simp [ev]) _ _))
            (PMat U K (Aw.map (ev U)) (Cw.map (ev U))
              (C.comp (C.eqToHom (PL_congr U rfl (by simp [mkW]) _ (mkW k2 Bw hB).h))
                (C.comp (FI U k2 [] Bw [] (by simpa using hBe)).hom
                  (C.eqToHom (PL_congr U rfl (by simp) hBe _)))) hK (by have e0 := len_flat Aw; have e1 := len_flat Bw; have e4 := len_flat Cw; have e2 := hK; have e3 : Bw.length = k2 * (n - 1) + 1 := hB; simp only [List.length_append, List.length_cons, List.length_map, List.length_nil, List.map_append, List.map_cons, List.sum_append, List.sum_cons, mkW, arity, Nat.add_mul] at *; omega)))) := by
  have hpar : ([] ++ Aw.map (ev U) ++ ([] ++ PL U k2 (Bw.map (ev U)) hBe :: (Cw.map (ev U) ++ []))).length = arity n K := by
    rw [← hK]; simp
  -- step a
  refine HEq.trans (hcg C _ ?_ ?_ (Fapp U (Aw ++ Bw) (K + k2) [] Cw [] _)) ?_
  all_goals first | rfl | exact PL_congr U (by first | rfl | omega | (simp; omega) | (simp [mkW]; omega) | simp) (by simp [ev, mkW] <;> exact PL_congr U (by simp [mkW]; omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [mkW]; omega) | (simp [ev]; done) | (simp [ev, mkW]; done) | skip
  simp only [C.comp_assoc, eqToHom_trans_assoc]
  -- step b
  refine HEq.trans (hcf C _ ?_ ?_ (hcf C _ ?_ ?_ (hcg C _ ?_ ?_ (Fapp U Aw (K + k2) [] Bw (Cw.map (ev U) ++ []) _)))) ?_
  all_goals first | rfl | exact PL_congr U (by first | rfl | omega | (simp; omega) | (simp [mkW]; omega) | simp) (by simp [ev, mkW] <;> exact PL_congr U (by simp [mkW]; omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [mkW]; omega) | (simp [ev]; done) | (simp [ev, mkW]; done) | skip
  simp only [C.comp_assoc, eqToHom_trans_assoc]
  -- step c
  refine HEq.trans (hcf C _ ?_ ?_ (hcf C _ ?_ ?_ (hcf C _ ?_ ?_ (hcf C _ ?_ ?_
    (HEq.trans (hc C ?_ ?_ ?_ (FI_cong U Aw rfl rfl ?_ _ _)
      ((heL C _ _).trans ((CL_cong2 U _ _ rfl rfl ?_ rfl ?_ _ _ _ _).trans (heL C _ _).symm)))
      (FPar U Aw K [] [] (Cw.map (ev U) ++ []) (Bw.map (ev U)) k2 hBe hpar)))))) ?_
  all_goals first | rfl | exact PL_congr U (by first | rfl | omega | (simp; omega) | (simp [mkW]; omega) | simp) (by simp [ev, mkW] <;> exact PL_congr U (by simp [mkW]; omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [mkW]; omega) | (simp [ev]; done) | (simp [ev, mkW]; done) | skip
  simp only [C.comp_assoc, eqToHom_trans_assoc]
  -- step d
  refine HEq.trans (hcf C _ ?_ ?_ (hcf C _ ?_ ?_ (hcg3 C _ _ _ _ ?_ ?_
    (HEq.trans (hc C ?_ ?_ ?_ (FI_cong U Bw ?_ ?_ ?_ _ _)
      ((heL C _ _).trans ((CL_cong2 U _ _ rfl rfl rfl ?_ rfl _ _ _ _).trans (heL C _ _).symm)))
      (FNest U Bw (K + (Aw.map Wd.m).sum) k2 ([] ++ (Aw.map Wd.l).flatten ++ []) [] [] (Cw.map (ev U) ++ [])
        (by simpa using hBe) (by have e0 := len_flat Aw; have e1 := len_flat Bw; have e4 := len_flat Cw; have e2 := hK; have e3 : Bw.length = k2 * (n - 1) + 1 := hB; simp only [List.length_append, List.length_cons, List.length_map, List.length_nil, List.map_append, List.map_cons, List.sum_append, List.sum_cons, mkW, arity, Nat.add_mul] at *; omega)))))) ?_
  all_goals first | rfl | exact PL_congr U (by first | rfl | omega | (simp; omega) | (simp [mkW]; omega) | simp) (by simp [ev, mkW] <;> exact PL_congr U (by simp [mkW]; omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [mkW]; omega) | (simp [ev]; done) | (simp [ev, mkW]; done) | skip
  simp only [C.comp_assoc, eqToHom_trans_assoc]
  -- step e
  refine HEq.trans (hcf C _ ?_ ?_ (hcf C _ ?_ ?_ (hcf C _ ?_ ?_
    (HEq.trans (hc C ?_ ?_ ?_ (PMat_cong3 U ?_ ?_ ((heL C _ _).trans (heR C _ _)).symm ?_ ?_ ?_ _ _ _ _)
      ((heL C _ _).trans ((FI_cong U Aw rfl rfl ?_ _ _).trans (heL C _ _).symm)))
      (FNat U Aw K [] [] (Cw.map (ev U) ++ []) (C.comp (C.eqToHom (PL_congr U rfl (by simp [mkW]) _ (mkW k2 Bw hB).h)) (C.comp (FI U k2 [] Bw [] (by simpa using hBe)).hom (C.eqToHom (PL_congr U rfl (by simp) hBe _)))) (by have e0 := len_flat Aw; have e1 := len_flat Bw; have e4 := len_flat Cw; have e2 := hK; have e3 : Bw.length = k2 * (n - 1) + 1 := hB; simp only [List.length_append, List.length_cons, List.length_map, List.length_nil, List.map_append, List.map_cons, List.sum_append, List.sum_cons, mkW, arity, Nat.add_mul] at *; omega)).symm)))) ?_
  all_goals first | rfl | exact PL_congr U (by first | rfl | omega | (simp; omega) | (simp [mkW]; omega) | simp) (by simp [ev, mkW] <;> exact PL_congr U (by simp [mkW]; omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [mkW]; omega) | (simp [ev]; done) | (simp [ev, mkW]; done) | skip
  simp only [C.comp_assoc, eqToHom_trans_assoc]
  symm
  -- step f
  refine HEq.trans (hcg C _ ?_ ?_ (Fapp U Aw K [] (mkW k2 Bw hB :: Cw) [] _)) ?_
  all_goals first | rfl | exact PL_congr U (by first | rfl | omega | (simp; omega) | (simp [mkW]; omega) | simp) (by simp [ev, mkW] <;> exact PL_congr U (by simp [mkW]; omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [mkW]; omega) | (simp [ev]; done) | (simp [ev, mkW]; done) | skip
  simp only [C.comp_assoc, eqToHom_trans_assoc]
  -- step g
  refine HEq.trans (hcg C _ ?_ ?_ (FI_cons U (K + (Aw.map Wd.m).sum) ([] ++ (Aw.map Wd.l).flatten) (mkW k2 Bw hB) Cw [] _)) ?_
  all_goals first | rfl | exact PL_congr U (by first | rfl | omega | (simp; omega) | (simp [mkW]; omega) | simp) (by simp [ev, mkW] <;> exact PL_congr U (by simp [mkW]; omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [mkW]; omega) | (simp [ev]; done) | (simp [ev, mkW]; done) | skip
  simp only [C.comp_assoc, eqToHom_trans_assoc]
  refine hc C ?_ ?_ ?_ (FI_cong U Cw ?_ ?_ ?_ _ _) ?_
  all_goals first | rfl | exact PL_congr U (by first | rfl | omega | (simp; omega) | (simp [mkW]; omega) | simp) (by simp [ev, mkW] <;> exact PL_congr U (by simp [mkW]; omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [mkW]; omega) | (simp [ev]; done) | (simp [ev, mkW]; done) | skip
  refine (heL C _ _).trans (HEq.trans ?_ (heL C _ _).symm)
  refine hc C ?_ ?_ ?_ (CL_cong2 U _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _) ?_
  all_goals first | rfl | exact PL_congr U (by first | rfl | omega | (simp; omega) | (simp [mkW]; omega) | simp) (by simp [ev, mkW] <;> exact PL_congr U (by simp [mkW]; omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [mkW]; omega) | (simp [ev]; done) | (simp [ev, mkW]; done) | skip
  refine (heL C _ _).trans (HEq.trans ?_ (heL C _ _).symm)
  refine (hc C ?_ ?_ ?_ (FI_cong U Aw rfl rfl ?_ _ _) ((heL C _ _).trans ((PMat_cong2 U _ rfl ?_ ?_ _ _ _ _).trans (heL C _ _).symm)))
  all_goals first | rfl | exact PL_congr U (by first | rfl | omega | (simp; omega) | (simp [mkW]; omega) | simp) (by simp [ev, mkW] <;> exact PL_congr U (by simp [mkW]; omega) (by simp) _ _) _ _ | omega | (simp; omega) | (simp [mkW]; omega) | (simp [ev]; done) | (simp [ev, mkW]; done) | skip

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem FI_congW {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) {K K' : Nat}
    {Pre Pre' : List C.Obj} {Ws Ws' : List (Wd C n)} {Suf Suf' : List C.Obj} (hK : K = K')
    (hP : Pre = Pre') (hW : Ws = Ws') (hS : Suf = Suf')
    (h : (Pre ++ Ws.map (ev U) ++ Suf).length = arity n K)
    (h' : (Pre' ++ Ws'.map (ev U) ++ Suf').length = arity n K') :
    HEq (FI U K Pre Ws Suf h).hom (FI U K' Pre' Ws' Suf' h').hom := by
  subst hK hP hW hS; rfl

theorem lofm {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k : Nat)
    (x : Fin (arity n k) → Wd C n) : ([] ++ (List.ofFn x).map (ev U) ++ []).length = arity n k := by
  simp

theorem Phi_e1 {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k : Nat)
    (x : Fin (arity n k) → Wd C n) :
    U.prod k (fun j => ev U (x j)) = PL U k ([] ++ (List.ofFn x).map (ev U) ++ []) (lofm U k x) := by
  unfold PL; congr 1; funext j; simp

theorem Phi_e2 {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k : Nat)
    (x : Fin (arity n k) → Wd C n) :
    PL U (k + ((List.ofFn x).map Wd.m).sum) ([] ++ ((List.ofFn x).map Wd.l).flatten ++ [])
      (FIh U k [] (List.ofFn x) [] (lofm U k x)) = ev U (sprod n k x) :=
  PL_congr U rfl (by simp [sprod]) _ _

def Phi {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k : Nat)
    (x : Fin (arity n k) → Wd C n) : C.Iso (U.prod k (fun j => ev U (x j))) (ev U (sprod n k x)) :=
  C.isoTrans (C.eqToIso (Phi_e1 U k x))
    (C.isoTrans (FI U k [] (List.ofFn x) [] (lofm U k x)) (C.eqToIso (Phi_e2 U k x)))

theorem Phi_heq {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k : Nat)
    (x : Fin (arity n k) → Wd C n) :
    HEq (Phi U k x).hom (FI U k [] (List.ofFn x) [] (lofm U k x)).hom :=
  (heR C _ _).trans (heL C _ _)

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem hunit {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) {X Y : C.Obj}
    (h : X = Y) : HEq (U.unitIso X).hom (U.unitIso Y).hom := by subst h; rfl

theorem Phi0 {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (w : Wd C n) :
    HEq (Phi U 0 (fun _ => w)).hom (U.unitIso (ev U w)).hom := by
  refine (Phi_heq U 0 _).trans ?_
  refine (FI_congW U (Ws' := [w]) rfl rfl ?_ rfl _ (by simp [arity])).trans ?_
  · apply List.ext_getElem
    · simp [arity]
    · intro j h1 h2; simp
  refine (FI_cons U 0 [] w [] [] _).trans ?_
  refine (heLE C (FI_nil U _ _ _ _) _).trans ?_
  refine (heL C _ _).trans ?_
  refine (CL_heq U _ _ _ _ _ _ _ _).trans ?_
  refine HEq.trans (heq_of_eq (U.comp_unit_left w.m _)) ?_
  refine (heL C _ _).trans ((heR C _ _).trans (hunit U ?_))
  unfold ev PL; congr 1; funext j; simp [subBlock, lt]

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem ev_splice {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k1 k2 : Nat)
    (i : Fin (arity n k1)) (x : Fin (arity n (k1 + k2)) → Wd C n) (v : Wd C n) :
    spliceAt n k1 k2 i (fun j => ev U (x j)) (ev U v) = (fun j => ev U (spliceAt n k1 k2 i x v j)) := by
  funext j; unfold spliceAt; split_ifs <;> rfl

theorem hL3 {α : Type} (L : List α) (a b : Nat) : L = L.take a ++ (L.drop a).take b ++ L.drop (a + b) := by
  rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem domE {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k1 k2 : Nat)
    (i : Fin (arity n k1)) (x : Fin (arity n (k1 + k2)) → Wd C n) (A B Cc : List C.Obj)
    (hB : B.length = arity n k2) (hK : (A ++ PL U k2 B hB :: Cc).length = arity n k1)
    (hL : (List.ofFn x).map (ev U) = A ++ B ++ Cc) (hp : i.val = A.length) :
    U.prod k1 (spliceAt n k1 k2 i (fun j => ev U (x j)) (U.prod k2 (subBlock n k1 k2 i (fun j => ev U (x j))))) =
      PL U k1 (A ++ PL U k2 B hB :: Cc) hK := by
  have h2 : ((List.ofFn x).map (ev U)).length = arity n (k1 + k2) := by simp
  have hx : (fun j => ev U (x j)) = lt n ((List.ofFn x).map (ev U)) (k1 + k2) h2 := by
    funext j; simp [lt]
  rw [PL_eq, ← spl_lt2 n k1 k2 (fun j => ev U (x j)) ((List.ofFn x).map (ev U)) A B Cc h2 hx hL
    (PL U k2 B hB) i hp hB hK]
  rw [sub_lt2 n k1 k2 (fun j => ev U (x j)) ((List.ofFn x).map (ev U)) A B Cc h2 hx hL i hp hB]
  rfl

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem RF {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k1 k2 : Nat)
    (i : Fin (arity n k1)) (x : Fin (arity n (k1 + k2)) → Wd C n) :
    HEq (C.comp (Phi U (k1 + k2) x).hom (U.compIso k1 k2 i (fun j => ev U (x j))).hom)
      (C.comp (Phi U k1 (spliceAt n k1 k2 i x (sprod n k2 (subBlock n k1 k2 i x)))).hom
        (C.comp (C.eqToHom (congrArg (U.prod k1) (ev_splice U k1 k2 i x _)))
          (U.prodMap k1 (spliceAtMap n k1 k2 i (fun j => C.id (ev U (x j)))
            (Phi U k2 (subBlock n k1 k2 i x)).hom)))) := by
  have hi := i.isLt
  have ha := arity_add n k1 k2
  have hk : arity n k2 = k2 * (n - 1) + 1 := rfl
  have hL := hL3 (List.ofFn x) i.val (arity n k2)
  have hB : (((List.ofFn x).drop i.val).take (arity n k2)).length = arity n k2 := by
    simp; omega
  have hBe : ((((List.ofFn x).drop i.val).take (arity n k2)).map (ev U)).length = arity n k2 := by
    simp; omega
  have hK : (((List.ofFn x).take i.val).map (ev U) ++
      PL U k2 ((((List.ofFn x).drop i.val).take (arity n k2)).map (ev U)) hBe ::
      ((List.ofFn x).drop (i.val + arity n k2)).map (ev U)).length = arity n k1 := by
    simp; omega
  have hLe : (List.ofFn x).map (ev U) = ((List.ofFn x).take i.val).map (ev U) ++
      (((List.ofFn x).drop i.val).take (arity n k2)).map (ev U) ++
      ((List.ofFn x).drop (i.val + arity n k2)).map (ev U) := by
    conv_lhs => rw [hL]
    simp
  have hp : i.val = (((List.ofFn x).take i.val).map (ev U)).length := by simp; omega
  have hS : sprod n k2 (subBlock n k1 k2 i x) =
      mkW k2 (((List.ofFn x).drop i.val).take (arity n k2)) hB := by
    apply Wd.ext' <;> simp [sprod, mkW, ofFn_sub]
  have hW' : List.ofFn (spliceAt n k1 k2 i x (sprod n k2 (subBlock n k1 k2 i x))) =
      (List.ofFn x).take i.val ++ mkW k2 (((List.ofFn x).drop i.val).take (arity n k2)) hB ::
        (List.ofFn x).drop (i.val + arity n k2) := by
    rw [ofFn_splice, hS]
  refine HEq.trans ?g1 (HEq.trans (RL U k1 k2 ((List.ofFn x).take i.val)
    (((List.ofFn x).drop i.val).take (arity n k2)) ((List.ofFn x).drop (i.val + arity n k2)) hB hBe hK) ?g2)
  · refine hc C ?_ ?_ ?_ ((Phi_heq U _ x).trans (FI_congW U rfl rfl hL rfl _ _)) ?_
    · exact domE U k1 k2 i x _ _ _ hBe hK hLe hp
    · refine (Phi_e1 U _ x).trans (PL_congr U rfl ?_ _ _); rw [← hL]
    · refine (Phi_e2 U _ x).symm.trans (PL_congr U ?_ ?_ _ _) <;> rw [← hL]
    · refine HEq.symm ((heL C _ _).trans ((CL_heq U _ _ _ _ _ _ _ _).trans (hci U rfl rfl hp.symm ?_)))
      refine heq_of_eq ?_
      funext j; simp only [lt]; rw [List.getElem_of_eq hLe.symm]; simp
  · have h2 : ((List.ofFn x).map (ev U)).length = arity n (k1 + k2) := by simp
    have hx0 : (fun j => ev U (x j)) = lt n ((List.ofFn x).map (ev U)) (k1 + k2) h2 := by
      funext j; simp [lt]
    refine hc C ?_ ?_ ?_ ((FI_congW U rfl rfl hW'.symm rfl _ _).trans (Phi_heq U k1 _).symm) ?_
    · exact (domE U k1 k2 i x _ _ _ hBe hK hLe hp).symm
    · refine (PL_congr U rfl ?_ _ _).trans (Phi_e1 U k1 _).symm; rw [hW']
    · refine (PL_congr U ?_ ?_ _ _).trans (Phi_e2 U k1 _) <;> rw [hW']
    · refine (heL C _ _).trans ((PMat_heq U k1 k2 _ _ _ hK _ (fun j => ev U (x j))
        (Phi U k2 (subBlock n k1 k2 i x)).hom i hp ?_ ?_ ?_).trans (heL C _ _).symm)
      · exact (spl_lt2 n k1 k2 (fun j => ev U (x j)) _ _ _ _ h2 hx0 hLe _ i hp hBe hK).symm.trans
          (congrArg (spliceAt n k1 k2 i (fun j => ev U (x j)))
            (congrArg (U.prod k2) (sub_lt2 n k1 k2 (fun j => ev U (x j)) _ _ _ _ h2 hx0 hLe i hp hBe)).symm)
      · exact (spl_lt2 n k1 k2 (fun j => ev U (x j)) _ _ _ _ h2 hx0 hLe _ i hp hBe _).symm.trans
          (congrArg (spliceAt n k1 k2 i (fun j => ev U (x j))) (congrArg (ev U) hS.symm))
      · exact (heL C _ _).trans ((heR C _ _).trans ((FI_congW U rfl rfl (ofFn_sub n k1 k2 i x).symm rfl _ _).trans (Phi_heq U k2 _).symm))

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

def DC {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) : SmallCat where
  Obj := Wd C n
  Hom a b := C.Hom (ev U a) (ev U b)
  id a := C.id (ev U a)
  comp g f := C.comp g f
  id_comp f := C.id_comp f
  comp_id f := C.comp_id f
  comp_assoc h g f := C.comp_assoc h g f

theorem DC_eqToHom {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn)
    {a b : Wd C n} (h : a = b) : (DC U).eqToHom h = C.eqToHom (congrArg (ev U) h) := by
  subst h; rfl

theorem sam_comp2 {C : SmallCat} (n k1 k2 : Nat) (i : Fin (arity n k1))
    {x y z : Fin (arity n (k1 + k2)) → C.Obj} {u v w : C.Obj}
    (f : ∀ j, C.Hom (y j) (z j)) (f' : ∀ j, C.Hom (x j) (y j)) (g : C.Hom v w) (g' : C.Hom u v)
    (j : Fin (arity n k1)) :
    C.comp (spliceAtMap n k1 k2 i f g j) (spliceAtMap n k1 k2 i f' g' j) =
      spliceAtMap n k1 k2 i (fun m => C.comp (f m) (f' m)) (C.comp g g') j := by
  apply eq_of_heq
  rcases Nat.lt_trichotomy j.val i.val with h | h | h
  · refine HEq.trans (hc C ?_ ?_ ?_ (sm_lt n k1 k2 i f g j h) (sm_lt n k1 k2 i f' g' j h))
      (sm_lt n k1 k2 i (fun m => C.comp (f m) (f' m)) (C.comp g g') j h).symm
    all_goals exact spliceAt_lt _ _ _ _ _ _ _ h
  · refine HEq.trans (hc C ?_ ?_ ?_ (sm_eq n k1 k2 i f g j h) (sm_eq n k1 k2 i f' g' j h))
      (sm_eq n k1 k2 i _ _ j h).symm
    all_goals exact spliceAt_eq _ _ _ _ _ _ _ h
  · refine HEq.trans (hc C ?_ ?_ ?_ (sm_gt n k1 k2 i f g j h) (sm_gt n k1 k2 i f' g' j h))
      (sm_gt n k1 k2 i (fun m => C.comp (f m) (f' m)) (C.comp g g') j h).symm
    all_goals exact spliceAt_gt _ _ _ _ _ _ _ h

theorem sam_id {C : SmallCat} (n k1 k2 : Nat) (i : Fin (arity n k1))
    (x : Fin (arity n (k1 + k2)) → C.Obj) (v : C.Obj) (j : Fin (arity n k1)) :
    spliceAtMap n k1 k2 i (fun m => C.id (x m)) (C.id v) j = C.id (spliceAt n k1 k2 i x v j) := by
  apply eq_of_heq
  rcases Nat.lt_trichotomy j.val i.val with h | h | h
  · exact (sm_lt n k1 k2 i _ _ j h).trans (hid C (spliceAt_lt _ _ _ _ _ _ _ h).symm)
  · exact (sm_eq n k1 k2 i _ _ j h).trans (hid C (spliceAt_eq _ _ _ _ _ _ _ h).symm)
  · exact (sm_gt n k1 k2 i _ _ j h).trans (hid C (spliceAt_gt _ _ _ _ _ _ _ h).symm)

theorem isE_sam {C : SmallCat} (n k1 k2 : Nat) (i : Fin (arity n k1))
    {x : Fin (arity n (k1 + k2)) → C.Obj} {v w : C.Obj} (g : C.Hom v w) (hg : IsE C g)
    (j : Fin (arity n k1)) : IsE C (spliceAtMap n k1 k2 i (fun m => C.id (x m)) g j) := by
  by_cases h : j.val = i.val
  · exact isE_heq C (spliceAt_eq _ _ _ _ _ _ _ h) (spliceAt_eq _ _ _ _ _ _ _ h)
      (sm_eq n k1 k2 i _ g j h) hg
  · exact isE_sm_ne n k1 k2 i g j h

theorem samDC {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k1 k2 : Nat)
    (i : Fin (arity n k1)) {x y : Fin (arity n (k1 + k2)) → Wd C n} {v w : Wd C n}
    (f : ∀ j, (DC U).Hom (x j) (y j)) (g : (DC U).Hom v w) (j : Fin (arity n k1)) :
    HEq (spliceAtMap (C := DC U) n k1 k2 i f g j)
      (spliceAtMap (C := C) n k1 k2 i (x := fun m => ev U (x m)) (y := fun m => ev U (y m))
        (v := ev U v) (w := ev U w) f g j) := by
  rcases Nat.lt_trichotomy j.val i.val with h | h | h
  · exact (sm_lt (C := DC U) n k1 k2 i f g j h).trans
      (sm_lt (C := C) n k1 k2 i (x := fun m => ev U (x m)) (y := fun m => ev U (y m)) (v := ev U v) (w := ev U w) f g j h).symm
  · exact (sm_eq (C := DC U) n k1 k2 i f g j h).trans
      (sm_eq (C := C) n k1 k2 i (x := fun m => ev U (x m)) (y := fun m => ev U (y m)) (v := ev U v) (w := ev U w) f g j h).symm
  · exact (sm_gt (C := DC U) n k1 k2 i f g j h).trans
      (sm_gt (C := C) n k1 k2 i (x := fun m => ev U (x m)) (y := fun m => ev U (y m)) (v := ev U v) (w := ev U w) f g j h).symm

def MIso {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k1 k2 : Nat)
    (i : Fin (arity n k1)) (X : Fin (arity n (k1 + k2)) → C.Obj) {v w : C.Obj} (e : C.Iso v w) :
    C.Iso (U.prod k1 (spliceAt n k1 k2 i X v)) (U.prod k1 (spliceAt n k1 k2 i X w)) where
  hom := U.prodMap k1 (spliceAtMap n k1 k2 i (fun m => C.id (X m)) e.hom)
  inv := U.prodMap k1 (spliceAtMap n k1 k2 i (fun m => C.id (X m)) e.inv)
  hom_inv := by
    rw [← U.prod_comp]; simp only [sam_comp2, C.id_comp, e.hom_inv, sam_id]; exact U.prod_id _ _
  inv_hom := by
    rw [← U.prod_comp]; simp only [sam_comp2, C.id_comp, e.inv_hom, sam_id]; exact U.prod_id _ _

theorem absAlg (C : SmallCat) {Ax Ay Bx By Bx' By' Zx Zy Zx' Zy' : C.Obj}
    (Tx : C.Iso Ax Zx) (Ty : C.Iso Ay Zy) (Px : C.Iso Bx Zx') (Py : C.Iso By Zy')
    (Mx : C.Iso Ax Bx') (My : C.Iso Ay By')
    (hBx : Bx' = Bx) (hBy : By' = By) (hZx : Zx' = Zx) (hZy : Zy' = Zy)
    (Rx : HEq Tx.hom (C.comp Px.hom (C.comp (C.eqToHom hBx) Mx.hom)))
    (Ry : HEq Ty.hom (C.comp Py.hom (C.comp (C.eqToHom hBy) My.hom)))
    (N : C.Hom Ax Ay) (G : C.Hom Zx Zy) (hN : C.comp Ty.hom N = C.comp G Tx.hom)
    (Q : C.Hom Bx By) (hQ : HEq Q (C.comp My.hom (C.comp N Mx.inv))) :
    HEq (C.comp Py.hom (C.comp Q Px.inv)) G := by
  subst hBx hBy hZx hZy
  have rx := eq_of_heq Rx
  have ry := eq_of_heq Ry
  have q := eq_of_heq hQ
  rw [eqToHom_self, C.id_comp] at rx ry
  subst q
  apply heq_of_eq
  have h1 : C.comp Py.hom (C.comp My.hom N) = C.comp G (C.comp Px.hom Mx.hom) := by
    rw [← rx, ← C.comp_assoc, ← ry, hN]
  calc C.comp Py.hom (C.comp (C.comp My.hom (C.comp N Mx.inv)) Px.inv)
      = C.comp (C.comp Py.hom (C.comp My.hom N)) (C.comp Mx.inv Px.inv) := by
        simp only [C.comp_assoc]
    _ = G := by
        rw [h1]; simp only [C.comp_assoc]
        rw [← C.comp_assoc Mx.hom, Mx.inv_hom, C.id_comp, Px.inv_hom, C.comp_id]

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem iso_inv_heq (C : SmallCat) {X Y X' Y' : C.Obj} (e : C.Iso X Y) (e' : C.Iso X' Y')
    (hX : X = X') (hY : Y = Y') (h : HEq e.hom e'.hom) : HEq e.inv e'.inv := by
  subst hX hY
  have hh := eq_of_heq h
  apply heq_of_eq
  calc e.inv = C.comp e.inv (C.comp e'.hom e'.inv) := by rw [e'.inv_hom, C.comp_id]
    _ = C.comp (C.comp e.inv e.hom) e'.inv := by rw [hh, C.comp_assoc]
    _ = e'.inv := by rw [e.hom_inv, C.id_comp]

def SpM {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k : Nat)
    {x y : Fin (arity n k) → Wd C n} (f : ∀ i, (DC U).Hom (x i) (y i)) :
    (DC U).Hom (sprod n k x) (sprod n k y) :=
  C.comp (Phi U k y).hom (C.comp (U.prodMap k f) (Phi U k x).inv)

theorem isE_SpM {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k : Nat)
    {x y : Fin (arity n k) → Wd C n} (f : ∀ i, (DC U).Hom (x i) (y i))
    (hf : ∀ i, IsE (DC U) (f i)) : IsE (DC U) (SpM U k f) := by
  have hxy : x = y := funext fun i => (hf i).1
  subst hxy
  have : f = fun i => (DC U).id (x i) := funext fun i => by
    obtain ⟨h, e⟩ := hf i; rw [e]; rfl
  subst this
  unfold SpM
  show IsE (DC U) (C.comp (Phi U k x).hom (C.comp (U.prodMap k (fun i => C.id (ev U (x i)))) (Phi U k x).inv))
  rw [U.prod_id, C.id_comp, (Phi U k x).inv_hom]
  exact isE_id (DC U) _

theorem SU_unit_nat {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn)
    {X Y : Wd C n} (f : C.Hom (ev U X) (ev U Y)) :
    C.comp (C.eqToHom (congrArg (ev U) (sprod_unit n Y)))
      (C.comp (Phi U 0 (fun _ => Y)).hom (C.comp (U.prodMap 0 (fun _ => f)) (Phi U 0 (fun _ => X)).inv)) =
    C.comp f (C.eqToHom (congrArg (ev U) (sprod_unit n X))) := by
  apply eq_of_heq
  refine (heL C _ _).trans (HEq.trans ?_ (heR C _ _).symm)
  have hi := iso_inv_heq C (Phi U 0 (fun _ => X)) (U.unitIso (ev U X)) rfl
    (congrArg (ev U) (sprod_unit n X)) (Phi0 U X)
  refine (hc C (congrArg (ev U) (sprod_unit n X)) rfl (congrArg (ev U) (sprod_unit n Y)) (Phi0 U Y)
    (hc C (congrArg (ev U) (sprod_unit n X)) rfl rfl HEq.rfl hi)).trans ?_
  apply heq_of_eq
  rw [← C.comp_assoc, U.unit_nat, C.comp_assoc, (U.unitIso _).inv_hom, C.comp_id]

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

theorem SU_comp_nat {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn)
    (k1 k2 : Nat) (i : Fin (arity n k1)) {x y : Fin (arity n (k1 + k2)) → Wd C n}
    (f : ∀ j, (DC U).Hom (x j) (y j)) :
    (DC U).comp ((DC U).eqToHom (sprod_strict n k1 k2 i y))
      (SpM U k1 (spliceAtMap n k1 k2 i f (SpM U k2 (smap (C := DC U) n k1 k2 i f)))) =
    (DC U).comp (SpM U (k1 + k2) f) ((DC U).eqToHom (sprod_strict n k1 k2 i x)) := by
  have hN : C.comp (C.isoTrans (U.compIso k1 k2 i (fun j => ev U (y j))) (Phi U (k1 + k2) y)).hom
      (U.prodMap k1 (spliceAtMap (C := C) n k1 k2 i (x := fun j => ev U (x j)) (y := fun j => ev U (y j)) f
        (U.prodMap k2 (smap (C := C) n k1 k2 i (x := fun j => ev U (x j)) (y := fun j => ev U (y j)) f)))) =
      C.comp (C.comp (Phi U (k1 + k2) y).hom (C.comp (U.prodMap (k1 + k2) f) (Phi U (k1 + k2) x).inv))
        (C.isoTrans (U.compIso k1 k2 i (fun j => ev U (x j))) (Phi U (k1 + k2) x)).hom := by
    show C.comp (C.comp (Phi U (k1 + k2) y).hom (U.compIso k1 k2 i (fun j => ev U (y j))).hom) _ =
      C.comp _ (C.comp (Phi U (k1 + k2) x).hom (U.compIso k1 k2 i (fun j => ev U (x j))).hom)
    rw [C.comp_assoc, comp_nat' U k1 k2 i (x := fun j => ev U (x j)) (y := fun j => ev U (y j)) f]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (Phi U (k1 + k2) x).inv, (Phi U _ x).hom_inv, C.id_comp]
  have hQ : HEq (U.prodMap k1 (spliceAtMap (C := DC U) n k1 k2 i f (SpM U k2 (smap (C := DC U) n k1 k2 i f))))
      (C.comp (MIso U k1 k2 i (fun j => ev U (y j)) (Phi U k2 (subBlock n k1 k2 i y))).hom
        (C.comp (U.prodMap k1 (spliceAtMap (C := C) n k1 k2 i (x := fun j => ev U (x j)) (y := fun j => ev U (y j)) f
          (U.prodMap k2 (smap (C := C) n k1 k2 i (x := fun j => ev U (x j)) (y := fun j => ev U (y j)) f))))
          (MIso U k1 k2 i (fun j => ev U (x j)) (Phi U k2 (subBlock n k1 k2 i x))).inv)) := by
    refine (hpm U (ev_splice U k1 k2 i x _).symm (ev_splice U k1 k2 i y _).symm
      (fun j => samDC U k1 k2 i f _ j)).trans (heq_of_eq ?_)
    unfold SpM MIso
    dsimp only
    refine Eq.trans ?_ (congrArg (C.comp _) (U.prod_comp k1 _ _))
    refine Eq.trans ?_ (U.prod_comp k1 _ _)
    congr 1; funext j
    refine Eq.trans ?_ (congrArg (C.comp _) (sam_comp2 n k1 k2 i _ _ _ _ j)).symm
    refine Eq.trans ?_ (sam_comp2 n k1 k2 i _ _ _ _ j).symm
    simp only [C.id_comp, C.comp_id]
    congr 1; funext m; exact (C.comp_id _).symm
  apply eq_of_heq
  rw [DC_eqToHom, DC_eqToHom]
  refine (heL C _ _).trans (HEq.trans ?_ (heR C _ _).symm)
  exact absAlg C (C.isoTrans (U.compIso k1 k2 i (fun j => ev U (x j))) (Phi U (k1 + k2) x))
    (C.isoTrans (U.compIso k1 k2 i (fun j => ev U (y j))) (Phi U (k1 + k2) y))
    (Phi U k1 _) (Phi U k1 _)
    (MIso U k1 k2 i (fun j => ev U (x j)) (Phi U k2 (subBlock n k1 k2 i x)))
    (MIso U k1 k2 i (fun j => ev U (y j)) (Phi U k2 (subBlock n k1 k2 i y)))
    (congrArg (U.prod k1) (ev_splice U k1 k2 i x _)) (congrArg (U.prod k1) (ev_splice U k1 k2 i y _))
    (congrArg (ev U) (sprod_strict n k1 k2 i x)) (congrArg (ev U) (sprod_strict n k1 k2 i y))
    (RF U k1 k2 i x) (RF U k1 k2 i y) _ _ hN _ hQ

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

def SU {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) :
    UnbiasedNAryCat (DC U) n hn where
  prod k x := sprod n k x
  prodMap := fun k {x y : Fin (arity n k) → Wd C n} f => SpM U k f
  prod_id := fun k (x : Fin (arity n k) → Wd C n) => by
    unfold SpM
    show C.comp _ (C.comp (U.prodMap k (fun i => C.id (ev U (x i)))) _) = C.id _
    rw [U.prod_id, C.id_comp]; exact (Phi U k x).inv_hom
  prod_comp := fun k {x y z : Fin (arity n k) → Wd C n} (g : ∀ i, C.Hom (ev U (y i)) (ev U (z i))) (f : ∀ i, C.Hom (ev U (x i)) (ev U (y i))) => by
    unfold SpM
    show C.comp _ (C.comp (U.prodMap k (fun i => C.comp (g i) (f i))) _) =
      C.comp (C.comp _ (C.comp _ _)) (C.comp _ (C.comp _ _))
    rw [U.prod_comp]; simp only [C.comp_assoc]
    rw [← C.comp_assoc (Phi U k _).inv (Phi U k _).hom, (Phi U k _).hom_inv, C.id_comp]
  unitIso X := (DC U).eqToIso (sprod_unit n X)
  unit_nat := fun {X Y : Wd C n} f => by
    have := SU_unit_nat U f
    show (DC U).comp ((DC U).eqToHom _) (SpM U 0 fun _ => f) = (DC U).comp f ((DC U).eqToHom _)
    rw [DC_eqToHom, DC_eqToHom]
    exact this
  compIso k1 k2 i x := (DC U).eqToIso (sprod_strict n k1 k2 i x)
  comp_nat := fun k1 k2 i {x y} f => SU_comp_nat U k1 k2 i f
  comp_unit_left k x := isE_eq (DC U) (isE_eqToHom _ _)
    (isE_comp _ (isE_eqToHom _ _) (isE_comp _ (isE_eqToHom _ _) (isE_eqToHom _ _)))
  comp_unit_right k i x := isE_eq (DC U) (isE_eqToHom _ _)
    (isE_comp _ (isE_eqToHom _ _) (isE_SpM U k _ (isE_sam n k 0 i _
      (isE_comp _ (isE_eqToHom _ _) (isE_eqToHom _ _)))))
  comp_assoc_nested := by
    intros
    exact isE_eq (DC U) (isE_comp _ (isE_eqToHom _ _) (isE_comp _ (isE_SpM U _ _
      (isE_sam _ _ _ _ _ (isE_eqToHom _ _))) (isE_eqToHom _ _)))
      (isE_comp _ (isE_eqToHom _ _) (isE_comp _ (isE_eqToHom _ _) (isE_eqToHom _ _)))
  comp_assoc_parallel := by
    intros
    exact isE_eq (DC U) (isE_comp _ (isE_eqToHom _ _) (isE_comp _ (isE_eqToHom _ _) (isE_eqToHom _ _)))
      (isE_comp _ (isE_eqToHom _ _) (isE_comp _ (isE_eqToHom _ _) (isE_eqToHom _ _)))

theorem SU_strict {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) :
    (SU U).IsStrict :=
  ⟨fun X => ⟨sprod_unit n X, rfl⟩, fun k1 k2 i x => ⟨sprod_strict n k1 k2 i x, rfl⟩⟩

end OMA.S_mo_348286.Pf

namespace OMA.S_mo_348286.Pf

open OMA.S_mo_348286

def sing {C : SmallCat} (n : Nat) (X : C.Obj) : Wd C n := ⟨0, [X], by simp [arity]⟩

theorem eps_e {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (X : C.Obj) :
    ev U (sing n X) = U.prod 0 (fun _ => X) := by
  unfold ev PL; congr 1; funext j; simp [sing]

def eps {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (X : C.Obj) :
    C.Iso (ev U (sing n X)) X :=
  C.isoTrans (C.eqToIso (eps_e U X)) (U.unitIso X)

def isoS {C : SmallCat} {X Y : C.Obj} (e : C.Iso X Y) : C.Iso Y X :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

def pIso {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k : Nat)
    {x y : Fin (arity n k) → C.Obj} (e : ∀ i, C.Iso (x i) (y i)) : C.Iso (U.prod k x) (U.prod k y) where
  hom := U.prodMap k (fun i => (e i).hom)
  inv := U.prodMap k (fun i => (e i).inv)
  hom_inv := by rw [← U.prod_comp]; simp only [SmallCat.Iso.hom_inv]; exact U.prod_id _ _
  inv_hom := by rw [← U.prod_comp]; simp only [SmallCat.Iso.inv_hom]; exact U.prod_id _ _

def CE {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) : CatEquiv C (DC U) where
  toObj X := sing n X
  toMap := fun {X Y} f => C.comp (eps U Y).inv (C.comp f (eps U X).hom)
  to_id X := by
    show C.comp (eps U X).inv (C.comp (C.id X) (eps U X).hom) = C.id _
    rw [C.id_comp]; exact (eps U X).hom_inv
  to_comp := fun {X Y Z} g f => by
    show C.comp (eps U Z).inv (C.comp (C.comp g f) (eps U X).hom) =
      C.comp (C.comp (eps U Z).inv (C.comp g (eps U Y).hom)) (C.comp (eps U Y).inv (C.comp f (eps U X).hom))
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (eps U Y).hom (eps U Y).inv, (eps U Y).inv_hom, C.id_comp]
  invObj w := ev U w
  invMap := fun {a b} g => g
  inv_id _ := rfl
  inv_comp _ _ := rfl
  unitIso X := isoS (eps U X)
  unit_nat := fun {X Y} f => by
    show C.comp (eps U Y).inv f = C.comp (C.comp (eps U Y).inv (C.comp f (eps U X).hom)) (eps U X).inv
    simp only [C.comp_assoc]
    rw [(eps U X).inv_hom, C.comp_id]
  counitIso w := ⟨(eps U (ev U w)).hom, (eps U (ev U w)).inv, (eps U (ev U w)).hom_inv,
    (eps U (ev U w)).inv_hom⟩
  counit_nat := fun {a b} f => by
    show C.comp (eps U (ev U b)).hom (C.comp (eps U (ev U b)).inv (C.comp f (eps U (ev U a)).hom)) =
      C.comp f (eps U (ev U a)).hom
    rw [← C.comp_assoc, (eps U (ev U b)).inv_hom, C.id_comp]

theorem PN {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) (k : Nat)
    {x y : Fin (arity n k) → C.Obj} (f : ∀ i, C.Hom (x i) (y i)) :
    C.comp (C.comp (C.comp (eps U (U.prod k y)).inv (U.prodMap k (fun i => (eps U (y i)).hom)))
        (Phi U k (fun i => sing n (y i))).inv)
      (C.comp (Phi U k (fun i => sing n (y i))).hom
        (C.comp (U.prodMap k (fun i => C.comp (eps U (y i)).inv (C.comp (f i) (eps U (x i)).hom)))
          (Phi U k (fun i => sing n (x i))).inv)) =
    C.comp (C.comp (eps U (U.prod k y)).inv (C.comp (U.prodMap k f) (eps U (U.prod k x)).hom))
      (C.comp (C.comp (eps U (U.prod k x)).inv (U.prodMap k (fun i => (eps U (x i)).hom)))
        (Phi U k (fun i => sing n (x i))).inv) := by
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (Phi U k _).inv (Phi U k _).hom, (Phi U k _).hom_inv, C.id_comp,
    ← C.comp_assoc (eps U _).hom (eps U _).inv, (eps U _).inv_hom, C.id_comp,
    ← C.comp_assoc (U.prodMap k _) (U.prodMap k _), ← U.prod_comp,
    ← C.comp_assoc (U.prodMap k f) (U.prodMap k _), ← U.prod_comp]
  congr 3; funext i
  rw [← C.comp_assoc, (eps U (y i)).inv_hom, C.id_comp]

def toDC {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) {a b : Wd C n}
    (e : C.Iso (ev U a) (ev U b)) : (DC U).Iso a b := ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩

def SE {C : SmallCat} {n : Nat} {hn : 2 ≤ n} (U : UnbiasedNAryCat C n hn) :
    StrongNAryEquiv U (SU U) where
  equiv := CE U
  prodIso k x := toDC U (C.isoTrans (isoS (Phi U k (fun i => sing n (x i))))
    (C.isoTrans (pIso U k (fun i => eps U (x i))) (isoS (eps U (U.prod k x)))))
  prodIso_nat := fun k {x y} f => PN U k f

theorem part3 : ∀ (C : SmallCat) (n : Nat) (hn : 2 ≤ n) (U : UnbiasedNAryCat C n hn),
    ∃ (D : SmallCat) (S : UnbiasedNAryCat D n hn), S.IsStrict ∧ Nonempty (StrongNAryEquiv U S) :=
  fun _ _ _ U => ⟨DC U, SU U, SU_strict U, ⟨SE U⟩⟩

end OMA.S_mo_348286.Pf

theorem OMA.solution : type_of% @OMA.S_mo_348286.main :=
  ⟨OMA.S_mo_348286.Pf.part1a, OMA.S_mo_348286.Pf.part1b, OMA.S_mo_348286.Pf.part2, OMA.S_mo_348286.Pf.part3,
    OMA.S_mo_348286.Pf.part4a, OMA.S_mo_348286.Pf.part4b, OMA.S_mo_348286.Pf.part5⟩
